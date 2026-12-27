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
private def s799132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426228) (lf 57349) (lf 57349)) (lf 92370051022980) (lf 9445602264933595480224) (lf 4722875450107657584688)) (node (lf 110511187370117) (lf 4094009381) (lf 14832738501) (lf 3326217)) (node (lf 204807) (lf 106114751733905) (lf 1810589) (lf 3342673)) (node (lf 6375612447) (lf 12953559227) (lf 66527500755017) (lf 92369446043676))) (node (node (node (lf 1409359877) (lf 15772074038) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 5302198343) (lf 8255135803)) (node (lf 9961593105864873598982) (lf 8707709976289488437388) (lf 16040845519) (lf 3244321)) (node (lf 119307280490633) (lf 33538661834773) (lf 1144036915530023070) (lf 3211631)) (node (lf 35736342749201) (lf 69823216705591) (lf 132506789159081) (lf 100066161770526))) (node (node (node (lf 4764803079) (lf 1925315) (lf 4764803079) (lf 4764803079)) (lf 97318121824393) (lf 468414498119122952) (lf 572024230268092478)) (node (lf 2951623176328392572936) (lf 12819226791) (lf 16174948557) (lf 3178801)) (node (lf 102815008792731) (lf 12349530278) (lf 59930162520101) (lf 10939924496)) (node (lf 106113677910161) (lf 140200551866551) (lf 13429720636300764741676) (lf 12215148598))) (node (node (node (lf 22541666230281) (lf 17046683748) (lf 22541666230281) (lf 22541666230281)) (lf 483375) (lf 1486246157188972620) (lf 17249067201)) (node (lf 3556941843) (lf 62126769446957) (lf 6376104027) (lf 3227973)) (node (lf 51131384569877) (lf 4501284810151336230938) (lf 131407277777095) (lf 92369177608216)) (node (lf 417827) (lf 292768064666468384) (lf 132507192058063) (lf 1335416)))) (node (node (node (node (lf 286739) (lf 15435874356) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 1630403) (lf 141303419314353)) (node (lf 110512261243017) (lf 7315365933) (lf 6376005711) (lf 3244303)) (node (lf 253959) (lf 7084346957107568115856) (lf 6376087583) (lf 3293533)) (node (lf 4228112399) (lf 12953559197) (lf 62129454227529) (lf 13087506460))) (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 6912794631) (lf 15906611389)) (node (lf 113810124972175) (lf 3288719375) (lf 62127843434569) (lf 3326245)) (node (lf 972865490711117960) (lf 32988906012692) (lf 14966988961) (lf 3342703)) (node (lf 35736342700049) (lf 96111964126363120197550110) (lf 1925227) (lf 10604019742))) (node (node (node (lf 11208302727) (lf 13422592072) (lf 11208302727) (lf 11208302727)) (lf 101716705222793) (lf 8560262142083443769540) (lf 1153061708313116862)) (node (lf 2951695242168969035784) (lf 16040583343) (lf 16174948497) (lf 3309875)) (node (lf 120409073901723) (lf 101717107875993) (lf 486445941139456068) (lf 105562780467216)) (node (lf 106113677893785) (lf 140200551833759) (lf 1080994218401956012) (lf 13422362659))) (node (node (node (lf 79790579942186610048679940) (lf 15436021862) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10994736881380318609442) (lf 1925339) (lf 3162371)) (node (lf 1677893637) (lf 62126769446929) (lf 8255135771) (lf 3211591)) (node (lf 3394471143134332092428) (lf 1548349) (lf 1071984270166769830) (lf 13087473688)) (node (lf 1351717) (lf 576496490592469024) (lf 140203773452495) (lf 100066832859176)))) (node (node (node (node (lf 1597573) (lf 983092) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 4899512325) (lf 9445818464106941382832)) (node (lf 9887797121271134789636) (lf 11879686285) (lf 7449862223) (lf 3162391)) (node (lf 1253401) (lf 8855301943827497287824) (lf 12913288357382577569822) (lf 3342687)) (node (lf 122606218076303) (lf 35738356244535) (lf 57731139051561) (lf 10469859356))) (node (node (node (lf 11074084997) (lf 12885778496) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 127007486173319) (lf 70927023824959)) (node (lf 1187857) (lf 7449468967) (lf 12396576851988690042896) (lf 3309863)) (node (lf 7969822190145161560200) (lf 4228309043) (lf 999920078052524192) (lf 3219847)) (node (lf 10625612834976674545680) (lf 140200686117051) (lf 1007723) (lf 131951999451166))) (node (node (node (lf 891803995215036551) (lf 131954818023496) (lf 891803995215036551) (lf 891803995215036551)) (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 70927023808577)) (node (lf 7674638256168252833928) (lf 26941189333009) (lf 6174572564) (lf 3309885)) (node (lf 18143888236565) (lf 105565532782744) (lf 1892455) (lf 15771762704)) (node (lf 106113677861009) (lf 35738356260913) (lf 69826572574799) (lf 15436374118))) (node (node (node (lf 84122371432583) (lf 983147) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 6241787981) (lf 3252619)) (node (lf 3556941829) (lf 106114751783057) (lf 1810525) (lf 3162443)) (node (lf 8117414157133615939732) (lf 35738221977645) (lf 1908841) (lf 10201423896)) (node (lf 55528894308389) (lf 106115691323553) (lf 9372022478413690945710) (lf 11275108392)))) (node (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 11953940561512800755716) (lf 811059)) (node (lf 112711552966797) (lf 15906218149) (lf 14966989007) (lf 3244315)) (node (lf 18143619751945) (lf 3557187603) (lf 14966972575) (lf 3178861)) (node (lf 999903581619609742) (lf 69823350956087) (lf 66527500509225) (lf 139648446742556))) (node (node (node (lf 13221798021) (lf 139650862661696) (lf 13221798021) (lf 13221798021)) (lf 468396903785332744) (lf 44535120453701) (lf 576530579479969886)) (node (lf 18143082815497) (lf 4058562945784431820814) (lf 16174948559) (lf 3244331)) (node (lf 10404368998033204142098) (lf 105015777091751) (lf 1153042465383121056) (lf 3342721)) (node (lf 10805829789) (lf 106115691307167) (lf 62129722662989) (lf 11275624488))) (node (node (node (lf 13745036271621) (lf 876644) (lf 13745036271621) (lf 13745036271621)) (lf 8560118009301034123400) (lf 876621) (lf 17249067249)) (node (lf 10403094675) (lf 35737416605737) (lf 770118) (lf 3244351)) (node (lf 51131384569883) (lf 4094124059) (lf 495453140528414790) (lf 85772107743256)) (node (lf 7084274890716363292816) (lf 35738221944865) (lf 110620845065368920025317422) (lf 1925283))) (node (node (node (lf 110512261111943) (lf 16107110512) (lf 110512261111943) (lf 110512261111943)) (lf 1417261) (lf 5167947789) (lf 3326211)) (node (lf 83572884127876) (lf 132503030833321) (lf 1810651) (lf 3293515)) (node (lf 1302559) (lf 11658630518499585654812) (lf 57731273498665) (lf 139648178307096)) (node (lf 55528894275589) (lf 141300197728433) (lf 62129722499121) (lf 131952670539816))))) (node (node (node (node (node (lf 155653) (lf 1597492) (lf 155653) (lf 155653)) (lf 94569074278532) (lf 9445602264933327044768) (lf 4722875449008145956912)) (node (lf 92919001391241) (lf 3020201997) (lf 15906480269) (lf 3178765)) (node (lf 450585) (lf 132504104607913) (lf 14832738461) (lf 3178845)) (node (lf 52231030448159) (lf 12685107357) (lf 66527500754985) (lf 10469408796))) (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 6912811079) (lf 13946306040904549089338)) (node (lf 87420906365063) (lf 1433647) (lf 16040714383) (lf 3326241)) (node (lf 119309428007061) (lf 29140480991253) (lf 14967054545) (lf 3244399)) (node (lf 18143888220177) (lf 69823216705567) (lf 131957033582792) (lf 105563719991326))) (node (node (node (lf 319495) (lf 16107724912) (lf 319495) (lf 319495)) (lf 128104984289447) (lf 468418346611163144) (lf 140754603065566)) (node (lf 2951695233922430500872) (lf 11745419407) (lf 16174948553) (lf 3244337)) (node (lf 120407194837147) (lf 12752183462) (lf 55531981545509) (lf 92368640737296)) (node (lf 10805829777) (lf 140200551866527) (lf 16175177933) (lf 12885426211))) (node (node (node (lf 40133852274697) (lf 15435915366) (lf 40133852274697) (lf 40133852274697)) (lf 876591) (lf 1794253) (lf 2105585)) (node (lf 29139004497941) (lf 35737416572945) (lf 8255152219) (lf 3260741)) (node (lf 51131384569869) (lf 12819341499) (lf 131407277777063) (lf 10200973336)) (node (lf 811043) (lf 576496490592567344) (lf 132507192058031) (lf 17046683683)))) (node (node (node (node (lf 1161947396767268868) (lf 876596) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 30239321546759) (lf 1613893) (lf 9445818464107210014928)) (node (lf 24740957921293) (lf 3984766962290204639244) (lf 6375989319) (lf 3293455)) (node (lf 450591) (lf 8855301943827497320616) (lf 8523604047) (lf 3342685)) (node (lf 3468267126628559306766) (lf 12684992669) (lf 62129454227497) (lf 109961632350236))) (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 12027736546106405347334) (lf 140753327849660)) (node (lf 96217938911367) (lf 7449485359) (lf 62127843418185) (lf 3162407)) (node (lf 972878685320454292) (lf 29140413874196) (lf 17248788697) (lf 3252619)) (node (lf 10625473221738958618640) (lf 96114251527134608856891438) (lf 893035) (lf 126454441230366))) (node (node (node (lf 13355786375) (lf 126457259802696) (lf 13355786375) (lf 13355786375)) (lf 128105521225897) (lf 7969930299079227113608) (lf 140203706269886)) (node (lf 7674566190327676371080) (lf 16040452239) (lf 8855378520966094717072) (lf 3178813)) (node (lf 981886983818403986) (lf 106115288604825) (lf 486445941139456036) (lf 13087408144)) (node (lf 10805813401) (lf 140200551768223) (lf 1957999) (lf 13423108168))) (node (node (node (lf 79791760533807327459983364) (lf 139653412798566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433773) (lf 1053962173398220994) (lf 3187075)) (node (lf 3556974613) (lf 91882494649641645491191824) (lf 549490837760466970) (lf 3227975)) (node (lf 86322065875085) (lf 35738222026805) (lf 127558852591782) (lf 109961363914776)) (node (lf 29140078370853) (lf 576496490458251296) (lf 140203773452463) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 17046683700) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 6778626117) (lf 9445818463007429755056)) (node (lf 86321394720901) (lf 15906250925) (lf 6375989263) (lf 3211543)) (node (lf 2214797333) (lf 8855301943827363070096) (lf 17114587355) (lf 3228003)) (node (lf 855771900802187406) (lf 35738356244511) (lf 66528037642313) (lf 15771861020))) (node (node (node (lf 13221568645) (lf 15772155968) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 927851487757353094) (lf 69827243663455)) (node (lf 9346855575561) (lf 4228243471) (lf 12396716465226540220432) (lf 3326247)) (node (lf 32437673631771) (lf 3691405351) (lf 1153043565163249824) (lf 3277179)) (node (lf 88521357631641) (lf 106115691372719) (lf 1941739) (lf 10604183582))) (node (node (node (lf 1122313) (lf 13422755912) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 70927023743041)) (node (lf 1204243) (lf 62125695688745) (lf 753684) (lf 3326269)) (node (lf 15944730714125) (lf 1531963) (lf 61029808365639) (lf 131951059927056)) (node (lf 10805780625) (lf 35738356260897) (lf 69826572574767) (lf 876579))) (node (node (node (lf 110510650499207) (lf 1925240) (lf 110510650499207) (lf 110510650499207)) (lf 1925295) (lf 7315529805) (lf 3260675)) (node (lf 83417800140907063963435012) (lf 132504104607919) (lf 6241869853) (lf 3195211)) (node (lf 8117414157133615939724) (lf 35738221977629) (lf 62129454243941) (lf 15771828248)) (node (lf 55528088969221) (lf 141300197744817) (lf 1974385) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 12214632502) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 112163609419970) (lf 8188084274)) (node (lf 918828891648401540) (lf 12684992653) (lf 16040730831) (lf 3277083)) (node (lf 17593863929864) (lf 3959873587) (lf 17114587295) (lf 3244397)) (node (lf 1318945) (lf 35738356146207) (lf 132506789404873) (lf 10940039198))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (lf 468400752277372936) (lf 40136939708425) (lf 576530579479969854)) (node (lf 26939175837705) (lf 11879702695) (lf 14027448465) (lf 3260715)) (node (lf 10404369013426366930962) (lf 104465954168998) (lf 6913040483) (lf 83572547584016)) (node (lf 88521357598865) (lf 140200686117039) (lf 62129722662957) (lf 426019))) (node (node (node (lf 40133315338245) (lf 1925220) (lf 40133315338245) (lf 40133315338245)) (lf 8560118009301034107016) (lf 745551) (lf 2105599)) (node (lf 1220629) (lf 26941055115281) (lf 14564270233) (lf 3326271)) (node (lf 51129505521685) (lf 8254890043) (lf 495453140528414758) (lf 86871619387416)) (node (lf 1335331) (lf 70922862567473) (lf 110621361578709332567638062) (lf 16107044899))) (node (node (node (lf 84122371432581) (lf 139654083887216) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 7315628109) (lf 3350935)) (node (lf 85771907383428) (lf 106114751766673) (lf 14832853149) (lf 3342667)) (node (lf 2214846491) (lf 11658617006051033448476) (lf 66528037642343) (lf 86871887822876)) (node (lf 88253503491431971867082756) (lf 141300197695665) (lf 4722875450107926216784) (lf 11275272232))))) (node (node (node (node (node (lf 155655) (lf 13422362676) (lf 155655) (lf 155655)) (lf 1368103) (lf 9445602263833815416992) (lf 132507192107217)) (node (lf 110511187435657) (lf 7315234853) (lf 1695823) (lf 3244301)) (node (lf 253971) (lf 132503030800529) (lf 1826911) (lf 3244381)) (node (lf 2080595983) (lf 106115557073053) (lf 57731273269289) (lf 100066027552796))) (node (node (node (lf 4630618117) (lf 12214796342) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 4899528711) (lf 2105533)) (node (lf 113809185431687) (lf 3288719399) (lf 8781650092566125265038) (lf 3178789)) (node (lf 119309428007049) (lf 33538661720085) (lf 17248805081) (lf 3285391)) (node (lf 35736342732825) (lf 69823216672815) (lf 128108541313192) (lf 13087522846))) (node (node (node (lf 581639) (lf 1597560) (lf 581639) (lf 581639)) (lf 101716168335497) (lf 468418346611146760) (lf 140754603065534)) (node (lf 2951695242168969052172) (lf 16040452263) (lf 14027399313) (lf 3227955)) (node (lf 120409073885339) (lf 106115288719529) (lf 57731139018789) (lf 9664102416)) (node (lf 12953329823) (lf 105015642808479) (lf 16175177901) (lf 12886237248))) (node (node (node (lf 40134926016521) (lf 15772467302) (lf 40134926016521) (lf 40134926016521)) (lf 483363) (lf 1925325) (lf 17248952513)) (node (lf 1946361877) (lf 62126769446953) (lf 6241869851) (lf 3293509)) (node (lf 2213753419977885646860) (lf 12819325083) (lf 130857454854342) (lf 100065759117336)) (node (lf 1351843) (lf 576496490592567328) (lf 140203907735759) (lf 17046986878)))) (node (node (node (node (lf 1106053) (lf 1925172) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 5167980613) (lf 9445818464107210014896)) (node (lf 42333143965709) (lf 11879686309) (lf 7449731143) (lf 3178773)) (node (lf 450567) (lf 8855234388183685070992) (lf 6375989279) (lf 3211615)) (node (lf 122606352326811) (lf 864795044787617948) (lf 66527500738633) (lf 10469802012))) (node (node (node (lf 9463472261) (lf 12885721152) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 127007486189767) (lf 2089087)) (node (lf 927837190414786694) (lf 4228243495) (lf 62127843385361) (lf 3211559)) (node (lf 972878684850651272) (lf 32988905898004) (lf 17248755921) (lf 3162491)) (node (lf 10625612834976808796184) (lf 106115691405495) (lf 909419) (lf 10604077086))) (node (node (node (lf 11208351879) (lf 13422649416) (lf 11208351879) (lf 11208351879)) (lf 128104984289417) (lf 8560226109437932765320) (lf 2105473)) (node (lf 7674638256168252850316) (lf 1450033) (lf 6241689621) (lf 3244349)) (node (lf 981886983952621714) (lf 105565532897448) (lf 468429893160960036) (lf 109960827043856)) (node (lf 10805813393) (lf 7084410014100092207262) (lf 69826572574823) (lf 819235))) (node (node (node (lf 79791760605864921497911300) (lf 16107044971) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1417379) (lf 1679437) (lf 3195139)) (node (lf 1946329093) (lf 106114751783081) (lf 14967087323) (lf 3293511)) (node (lf 121506572230805) (lf 35738222026781) (lf 1071984270166769830) (lf 10201366552)) (node (lf 55528357437477) (lf 106115691421873) (lf 8855513644349823500462) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 5167947781) (lf 1007715)) (node (lf 95118293082253) (lf 12684992677) (lf 4058707078566841466894) (lf 3277079)) (node (lf 1677893641) (lf 3691421747) (lf 14967070879) (lf 3309923)) (node (lf 999887088878043278) (lf 69823350956091) (lf 66528037642281) (lf 131951865233436))) (node (node (node (lf 11074183301) (lf 131954281152576) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 1035941177349128326) (lf 69827243663423)) (node (lf 26939175854089) (lf 7449600047) (lf 14027448521) (lf 3162411)) (node (lf 50031738740763) (lf 4228309031) (lf 1153043565163184288) (lf 3309947)) (node (lf 88521357631633) (lf 106115691372703) (lf 1958123) (lf 139648580960286))) (node (node (node (lf 22541666164743) (lf 139651399532616) (lf 22541666164743) (lf 22541666164743)) (lf 8560081976655523119240) (lf 647245) (lf 70926621089857)) (node (lf 172051) (lf 35737416622097) (lf 557076) (lf 3162431)) (node (lf 33537051025429) (lf 4228358203) (lf 56631493189671) (lf 9664659472)) (node (lf 12953329817) (lf 35738356162593) (lf 69826438291503) (lf 1925155))) (node (node (node (lf 92919001325703) (lf 17046683755) (lf 92919001325703) (lf 92919001325703)) (lf 1925307) (lf 6241755205) (lf 3293443)) (node (lf 86321931657363) (lf 106114751766697) (lf 6241755165) (lf 3244363)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 66527500755045) (lf 131951596797976)) (node (lf 29140078338053) (lf 106115557171377) (lf 62129856946225) (lf 11275165736)))) (node (node (node (node (lf 873787397950718084) (lf 126456051843126) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 112163408068740) (lf 8523833435)) (node (lf 25840603766799) (lf 15906349229) (lf 14966972615) (lf 3178785)) (node (lf 119307817394325) (lf 92484965266054652776169490) (lf 140202699612319) (lf 3309933)) (node (lf 35736342749213) (lf 69823350956079) (lf 132506789404841) (lf 92369580261406))) (node (node (node (lf 73735) (lf 1597540) (lf 73735) (lf 73735)) (lf 468400752277356552) (lf 44535120453641) (lf 576530579479838782)) (node (lf 26940249612297) (lf 12819243183) (lf 14027432137) (lf 3309867)) (node (lf 10404369013426501148690) (lf 104465954168998) (lf 13060772241828668530722) (lf 85771570872336)) (node (lf 106113677910169) (lf 140200686117023) (lf 13429734148749317144652) (lf 1335348))) (node (node (node (lf 22541666164741) (lf 16107044964) (lf 22541666164741) (lf 22541666164741)) (lf 385069) (lf 876623) (lf 17249067201)) (node (lf 1677893651) (lf 62125695672361) (lf 14564262040) (lf 3350935)) (node (lf 51131384602653) (lf 8254906427) (lf 468430992672604198) (lf 10200834072)) (node (lf 303139) (lf 70922862567457) (lf 110621361574202983892762670) (lf 16107462768))) (node (node (node (lf 110510650499205) (lf 17046683768) (lf 110510650499205) (lf 110510650499205)) (lf 4094042157) (lf 6241755149) (lf 3178761)) (node (lf 204819) (lf 132504104607917) (lf 1810637) (lf 3211601)) (node (lf 2214846479) (lf 11658630518499183001628) (lf 62129454243913) (lf 10469269532)) (node (lf 88255274378863047984037892) (lf 9445602264933595545776) (lf 4722875450107926216752) (lf 139649252048936))))) (node (node (node (node (node (lf 286727) (lf 819252) (lf 286727) (lf 286727)) (lf 30239724216359) (lf 1614019) (lf 132507057856689)) (node (lf 110512261177481) (lf 4094009357) (lf 5436465223) (lf 3211535)) (node (lf 450579) (lf 132504104607889) (lf 8523604059) (lf 3277149)) (node (lf 4228112411) (lf 12953559213) (lf 66528037642341) (lf 105563585773596))) (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 6912860231) (lf 1810621)) (node (lf 96217938927759) (lf 4228259887) (lf 1712209) (lf 3309861)) (node (lf 828750302635262088) (lf 32988906012708) (lf 17248805073) (lf 3309935)) (node (lf 35736342732817) (lf 69823216607263) (lf 131957033337000) (lf 109961766567966))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 4765048839) (lf 4765048839)) (lf 128105521160359) (lf 128107668906121) (lf 140754602934462)) (node (lf 2951695242168969052168) (lf 12819226767) (lf 132505178546321) (lf 3277107)) (node (lf 102815008776339) (lf 106115288719513) (lf 59930162274341) (lf 100065222246416)) (node (lf 88521223381137) (lf 140200551833775) (lf 15906480301) (lf 1597603))) (node (node (node (lf 40134926082057) (lf 131956831289446) (lf 40134926082057) (lf 40134926082057)) (lf 876603) (lf 1925327) (lf 2105537)) (node (lf 29138736029701) (lf 62125695639569) (lf 8255168603) (lf 3342661)) (node (lf 3394471143134332141580) (lf 104466222637210) (lf 130857454854310) (lf 105563317338136)) (node (lf 1368227) (lf 4722659250934311682080) (lf 140203907735727) (lf 11274715176)))) (node (node (node (node (lf 1335429) (lf 16107044916) (lf 1335429) (lf 1335429)) (lf 56627600613383) (lf 6778593349) (lf 9445818464107209818288)) (node (lf 9887797121270329483268) (lf 12685025453) (lf 5302181903) (lf 3227925)) (node (lf 10256632915856673882118) (lf 8855301943827497320592) (lf 8523603999) (lf 3318163)) (node (lf 105014032031887) (lf 1564735) (lf 66527500738601) (lf 126454307012636))) (node (node (node (lf 10000343173) (lf 126456722931776) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 127007083520135) (lf 70927023824991)) (node (lf 927837191354310790) (lf 3154436111) (lf 12396716465226540220488) (lf 3227943)) (node (lf 972878685320454280) (lf 1499191) (lf 1153043565163249872) (lf 3187075)) (node (lf 10625612834976808796176) (lf 106115691405471) (lf 876643) (lf 15771877406))) (node (node (node (lf 13356032135) (lf 15772221512) (lf 13356032135) (lf 13356032135)) (lf 128105521160329) (lf 8560262138234951729288) (lf 70927023808625)) (node (lf 7674638256168252850312) (lf 35737416622121) (lf 753732) (lf 3277117)) (node (lf 1286173) (lf 101717040758936) (lf 486445941139210276) (lf 9664495632)) (node (lf 12953329821) (lf 1581121) (lf 62129856897071) (lf 1335396))) (node (node (node (lf 79791760605869319544422404) (lf 16108052592) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1925293) (lf 5436448837) (lf 3227907)) (node (lf 3557007381) (lf 132503030849705) (lf 122060556427418) (lf 3342663)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 130857387475110) (lf 126454038577176)) (node (lf 29139809902597) (lf 106115691389105) (lf 9372026984762365821102) (lf 109962437656616)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 88859811120682653817520134) (lf 6778560517) (lf 1007667)) (node (lf 95118293049477) (lf 11611185293) (lf 14027448519) (lf 3293463)) (node (lf 2214797321) (lf 3959857203) (lf 17114587343) (lf 3342691)) (node (lf 999903581619609754) (lf 35738356211759) (lf 62129453998121) (lf 10469965852))) (node (node (node (lf 13221666949) (lf 12885884992) (lf 13221666949) (lf 13221666949)) (lf 468400752277372964) (lf 1646665) (lf 69826438225983)) (node (lf 44531361898505) (lf 7449468943) (lf 132505178595529) (lf 3195179)) (node (lf 10404224882845128286226) (lf 34088551858214) (lf 1153043564894748832) (lf 3342715)) (node (lf 106113677910173) (lf 140200686117047) (lf 1941613) (lf 11274616867))) (node (node (node (lf 40134925950983) (lf 15435874404) (lf 40134925950983) (lf 40134925950983)) (lf 8560118005452542083208) (lf 745549) (lf 1729453183866896448)) (node (lf 417811) (lf 62126769446959) (lf 778311) (lf 3211583)) (node (lf 51129237069845) (lf 4094124083) (lf 61029808136231) (lf 139647641436176)) (node (lf 12953329809) (lf 70922862583857) (lf 110621361578709332567834702) (lf 1335403))) (node (node (node (lf 110511187370119) (lf 17047576702) (lf 110511187370119) (lf 110511187370119)) (lf 1053944579064430754) (lf 7315497029) (lf 3318163)) (node (lf 86321931657349) (lf 97318390276241) (lf 1567303803656044572) (lf 3260747)) (node (lf 8117414157133615890572) (lf 33538661785629) (lf 57731273498697) (lf 10201530392)) (node (lf 55528894341157) (lf 106115557171361) (lf 70926084186161) (lf 15771959336)))) (node (node (node (node (lf 1089541) (lf 12214689846) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 1630279) (lf 8523833403)) (node (lf 9961593105863934074886) (lf 15906218125) (lf 16040714439) (lf 3211553)) (node (lf 101715094446217) (lf 33538661834789) (lf 140202699514015) (lf 3342701)) (node (lf 35736342749209) (lf 69823350956063) (lf 128108608430249) (lf 10603626526))) (node (node (node (lf 2617319431) (lf 15436636262) (lf 2617319431) (lf 2617319431)) (lf 101716705222823) (lf 468418346611163204) (lf 576530578674532414)) (node (lf 44532435656713) (lf 16040468655) (lf 132505178579145) (lf 3326251)) (node (lf 87421711769747) (lf 12752191671) (lf 59930162520133) (lf 86871082516496)) (node (lf 10805829785) (lf 105015911309471) (lf 13429734148749316948012) (lf 12214255651))) (node (node (node (lf 40134925950981) (lf 983140) (lf 40134925950981) (lf 40134925950981)) (lf 483373) (lf 876635) (lf 17249067249)) (node (lf 1946329107) (lf 35737416605713) (lf 1794139) (lf 3178821)) (node (lf 33537050976269) (lf 8254873627) (lf 495453140528185382) (lf 10939990040)) (node (lf 319523) (lf 70922862469153) (lf 140203907735783) (lf 983075))) (node (node (lf 92919001325701) (lf 7315267629) (lf 15906513101) (lf 3211529)) (node (lf 253977) (lf 132503030833297) (lf 14832738461) (lf 3293521)) (node (lf 4228128799) (lf 106115557187741) (lf 62129454243881) (lf 10940022812)) (node (lf 88255274414894044026257412) (lf 9445602264933595545760) (lf 4169459615997977296944) (lf 12214255668))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1362311c5b10c45 0x15ec411487f8846 0xeec13b4881903a 0x3ac19443b18762) (w 0x191416283429107 0xe0c1c58277078e 0x81c19b48858c56 0x1ae40fe8269074a)) (q (w 0x19bc33586710d4a 0x2b2443c00b0cd2 0x173431d48898596 0x6fc097488b8ca6) (w 0xebc1dc8276911b 0xee629d8558875f 0x1ddc447c4db10a5 0x1ecc0e288369123))) (q (q (w 0x1a1c39886f29127 0x225600080a108c2 0x225e41b834b0ff5 0x18f244cc4c30a5d) (w 0x15ec300489b8ca2 0x227e2ef8644913b 0x2052450c3c9067d 0x1fa2451c7eb0692)) (q (w 0x228e45183470696 0x1d943b083450ecd 0x8842b548a59146 0x20e44508814914f) (w 0x225e44b87769153 0x2152455c4db1055 0x136c3d348ad89b6 0x22c61cc863c915f)))) (q (q (q (w 0x43a459c1c90ef5 0xbd413b46938d26 0x1e1c1a58780916b 0x1e8c1a5879c916f) (w 0xacc15783369173 0x6560d981949177 0x1e2a45ec4c30a71 0xc5419548bf89b6)) (q (w 0x19de33b86969183 0x1a5e400834b0fcd 0x118435e870f0df1 0x123c26c48c384d2) (w 0x6f41de8402918b 0x9a433d86be918f 0x23261de81988d7f 0x4a2465c6190a99))) (q (q (w 0x6cc3ce48cd8366 0x1f9c1a487fe919f 0x1e041a4878491a3 0x2356146827691a7) (w 0x21163f088450039 0x235e3fa8349103d 0x18aa46cc3491049 0x1db246dc5030b86)) (q (w 0x9da46ec7750b0e 0x75440048df8782 0x7940f3825691c3 0x23962db862a91c7) (w 0x14da35ec6bd04d1 0x962473c1bf0a36 0xc3a474c59f0446 0x8841a048eb851a))))) (q (q (q (q (w 0x13b4240846a91db 0x23be29b8539093a 0x96412b83c711d5 0x167c11088eb8676) (w 0x171417c861291e3 0x71428d88c891e7 0x1e6c3d2801c9193 0x168418182588f4b)) (q (w 0x7241c4840491eb 0x23e60f8832c91ef 0xcda47dc0850251 0xe7c1f448fd8732) (w 0x2406032873a91ff 0x1ae4481c72b0cdd 0x240c37a49058016 0x1bd2481c4610016))) (q (q (w 0xc5419b49078e56 0xe0c1c582769213 0x24360f8854c9217 0x8da33cc67b0cf1) (w 0x243e2c5867b83e2 0x134a488c3991211 0xeb41ff491381de 0x20b4207882a922b)) (q (w 0x100c1c283ae922f 0x133a0dbc1b7080a 0x3943c14919881e 0x19c4337800a9237) (w 0x1e34207878a8cdf 0x24760a081968ce3 0x201448fc40f100d 0x206c20788189243)))) (q (q (q (w 0x87610e82769247 0x9a2482c90504d1 0x186419b46b98d72 0x1bd637a8460924b) (w 0x249e28e814309dd 0xcaa494c2e5121d 0x3ac48d492b81d6 0x24b61c4877a9237)) (q (w 0x2a497c6170c79 0x1912334c66b0cd2 0x784495466b876e 0x39c08d493183ba) (w 0x24d609f81709267 0x24de40a82210fd5 0x136203dc07b0195 0x24ee2828939883e))) (q (q (w 0x1ea49ec053024d 0x224098407b8126 0x143c1cf863c8263 0xcac30c854a927f) (w 0x250e16180ae9283 0x18e24a2c0670475 0x17ac13b49478b9a 0x252e20784d49293)) (q (w 0x1d324a6c50f10f9 0x9da4a7c06700c2 0x203a4a8c37f070a 0x146c32349538bbe) (w 0x255e48b84d492ab 0x22a607f88a90f45 0x17ba4acc04f0681 0x13c4297495b893e)))))) (q (q (q (q (q (w 0x257e024812e92bb 0x100c20283b312a1 0x9dc4a8891492c3 0x25864b082fd05e6) (w 0x258e27e84bd0a71 0xeba4b2c43d0c01 0x259e1ff840505fa 0x25a621b892109a9)) (q (w 0xbe097802f0255 0xffc20282fb075d 0xecc17e827692d7 0x25b61ff8405075a) (w 0xd9a4b7c3ad04ed 0xedc19e49718282 0x25d62e5856492e7 0x23524bbc14102e1))) (q (q (w 0xafc32248d5857a 0x25ee1d8840312f3 0x2a4bec47f0a71 0x19422246798cf2) (w 0x16542c7885c92ff 0x237e1e388de9303 0x18024c1c65307cd 0x156a4c2c4ad0b9a)) (q (w 0xe7c4c149878a76 0x26261c7833a9307 0x263631f898b840a 0xf1419d82c30331) (w 0xaee15d833a8587 0x15724c7c8df067d 0x264e21189918a76 0x265639d82e70ee9)))) (q (q (q (w 0x265e261859b08a1 0x26660e283af0805 0x266e1c3838104ed 0x266a4bac41f12e9) (w 0xaec201497992f2 0x10bc4cb42bb8766 0x23fe32888fe932f 0x106423089070dc1)) (q (w 0x194432a887a8dc3 0x9dc1e18646920f 0x1eac085881c933b 0x22262518888933f) (w 0x17c24a1c04d1285 0x102421a45f18b6a 0x17b62da85ec886b 0x106a219c4090865))) (q (q (w 0x101c20e441b880e 0x8a60f38228883b 0x17ba115c1e70455 0x16cc2e445ef8b6a) (w 0x8060f282008b93 0x2352101c1e50405 0x16d44ad48d583ca 0x16f62d585bc92b7)) (q (w 0x16fa2e0c5ab0b81 0x77c10b45bf8b56 0x84e0ef8212842f 0x85210cc1df0431) (w 0x78418e421583be 0x7ee0ee81fa863b 0x17722edc5ad0bb5 0x16b42eb45dd8b5a))))) (q (q (q (q (w 0x17662d685d88baf 0x7f229ec5af0a79 0x7740ff41fd83ba 0x23a603c88e883ff) (w 0x264a03dc1c700f5 0x101c47741c78aee 0x22a608188a8880f 0x2312477c1c112d5)) (q (w 0xfe44bc48c58a16 0x25ae2be898487f3 0x2a443c1dd110d 0x19b400546758cea) (w 0x2e339800a8cdb 0x9a2339c6b504d1 0x1aec13446b58d6e 0x1ade362831c84d3))) (q (q (w 0xc7235dc6c70639 0x1bc4230431d8d92 0x1b1e37984608d8b 0x1182364c6f708c1) (w 0x1bec23046f18df2 0x1bce389853c88c3 0x14f237bc7170a79 0x1ccc311453d8e2a)) (q (w 0x1bee39b86228df3 0x188a389c7350c45 0x1cbc36a46238e5a 0x1a4639786908dab) (w 0x19ca355c72f0d55 0x1cbc36246738e5e 0x188e39786228d8b 0x1ad2336c7310cd9)))) (q (q (q (w 0x1cc436346b58e62 0x1a3e395868e8d8f 0x1baa357c72b0d5d 0x1cac35b46eb8e56) (w 0x1bce39586f28d6f 0x2a371c7250dc5 0x1c94134400b8e4a 0x1b2639286c884d3)) (q (w 0x1b92345c70f0d15 0x1c3c37646e58e1e 0x1bfe38786fe8ddb 0x19d2384c70f0e11) (w 0x1c3c37846758e1e 0x1b6e36e86da8de3 0x1aca354c6dd0d51 0x1b7434046b38dba))) (q (q (w 0x1b4e36e86d28d03 0x72351c6dd0d45 0x102400e46dd9082 0x1c3e3f6801c8813) (w 0x7238ac83d0039 0x20a400e47179076 0x1cae423801c8e4b 0x72396c8430039)) (q (w 0x20fc00e472f902e 0x1cce3b4801c8e63 0x7239ac8030039 0x1e2400e47378e96) (w 0x6e00d846a803b 0x11aa3a5c7c708d5 0x5c23540118022 0x11ae3ec874a802f))))))) (q (q (q (q (q (q (w 0x1bda36ec7d90db9 0x78c29e46f783c6 0x1bce0f186f28a7b 0x1c52387c7b90e1d) (w 0x1f2c38b47158f9e 0x1c963e287248e2f 0x1cb2395c7e50e55 0x1f04397472d8fba)) (q (w 0x1cc63e887308e5f 0x1cd2399c75f0e65 0x1d0439b47358f7a 0x763bf801c8e6f) (w 0x25021fcc3ed07f1 0x7c42a7474183e2 0x7c446583268e97 0x1e2603b89968ed3))) (q (q (w 0x16643e3c58f1091 0xc6418b89048fdb 0x5c00d88449007 0x5a40bc8730022) (w 0x261a414c5130a2e 0x80a41dc5cd131a 0x167c4748257051a 0xc54194483d8446)) (q (w 0x19441cf83e4907f 0x210e1b983ea9083 0x1142423c0ef09a9 0x2102465c4c30b42) (w 0x108c404484186e6 0x177c30648e9900a 0xb241e649418b3a 0x1bc24bcc6430c8e)))) (q (q (q (w 0x20224c2c50d0a12 0x21524c6c80f0b9a 0x208a4c9c861081e 0xba41f449978216) (w 0x161c40349a18caa 0x161c43d49a3901e 0x161c41149a590c2 0x163443049a79036)) (q (w 0x16343d349a990aa 0x164c42449ab8f52 0x163440c49ad8b0e 0x161c43349af9036) (w 0x163440348678aea 0xf0446a49b1900a 0x167412c8257067a 0x12b430148d58442))) (q (q (w 0x8842b349b38b26 0x100a4dbc5df136b 0xeee4cd83f90776 0xffc17882fb12dd) (w 0xecc20143f9880a 0xfe44cd82f112df 0xeee1dd83fe87f3 0x26e6104820f1209)) (q (w 0xbc617d82f104ed 0x8ea17dc20d130d 0x16b42fe49bb866a 0x77411b49bd8b56) (w 0xbc43aa49bf83be 0x17024e0c7e110e6 0xcfa4e1c6f10e3a 0x162c42f49c5876a))))) (q (q (q (q (w 0x86411b49c78b2a 0x13c447249c98a86 0x209c1de87a09397 0xed41db87b4939b) (w 0x9a436749cd939a 0x6c392437b86f6 0xcda4e7c011002e 0x103c22249d18c2e)) (q (w 0x1caa4eac06713a7 0x275e43b8011002e 0x2766049807d01a1 0xea24edc65d0c8d) (w 0x277e36d89dd8c3e 0x278629d85cd0ab1 0x1f321d1c3a30c79 0x278e0ee81e30a96))) (q (q (w 0x5ca4f2c5cd0bf5 0xc6c30d414d829a 0xa9c155863a93cf 0xa9c155863e93d3) (w 0x1b1438c85be93d7 0x16ac13f84730e33 0x1c662d5871893db 0x27be2e283af0801)) (q (w 0xa9c15289d113d1 0x27c6014854e93a3 0x191a4f9c27f0b7d 0x177c32149f58792) (w 0x27e62d7854a93ef 0x15724fdc6190ab9 0xa944c349fd808a 0x3a408d49ff8556)))) (q (q (q (w 0x14ec2a54a0180ba 0x27f602189fc9407 0x27c2502c47313e5 0x199441149f183e6) (w 0x11ec2a74a07902a 0xea431d4a0988ea 0x28362e283ae9417 0x1c7a4f7c9ef0c55)) (q (w 0x283e2d589f30d7e 0x28462d885ad0c71 0x284e1ca861f1135 0x285632c865d1069) (w 0x285441c866510f5 0x285e23d8548942b 0x110a50cc53b13f9 0x16ac4fc4a1b80ce))) (q (q (w 0x287629d861a93f3 0x4400d80170e29 0x287e23784ce8e2b 0x28860f9805d0479) (w 0x1e9c332830713dd 0x21443e5884f0e9a 0x288e1c7863c93df 0x273a512c08f02cd)) (q (w 0xe6c1f449cf9066 0x16ac2d78548944f 0x28ae30f863a9453 0xd0a516c5e50c85) (w 0xef43234a2f840a 0x28ce39485d89463 0x28362008a0d0c25 0x28d616782d90d79)))))) (q (q (q (q (q (w 0x28de2f182250acd 0x140c27dc4fb102d 0x131c0e08a0c8a07 0x15720e0c665060e) (w 0x14ec2bc82fb091a 0x5c39744c7841a 0x21dc00d89d6941b 0xbf4179827693af)) (q (w 0x16d4321887685e7 0x6c00b872c9473 0xb141144a3b90de 0x112a51ec56b0aca) (w 0xb545134a3f883a 0xe5c1088336944f 0x28c04987249483 0x332392c0cf01a2))) (q (q (w 0xfaa066c0cf005a 0x16744db4a4385be 0x2c34a810e936f 0x146425a8536948b) (w 0x26ce17489b2948f 0xeea524c2930619 0x292431543bb876e 0xbcc4b74a49880a)) (q (w 0x292e4b683811336 0x1fe2526c40f0881 0xeea527c7f10b0e 0x197432243bb8cba) (w 0x292e3328a4a94a3 0x25ee1c2897b12a1 0x1062529c5cd0c7d 0x24f252ac6690dbe)))) (q (q (q (w 0x24f626a844501b6 0xcea52bc3cb0c8d 0x40433c4a59840a 0x125252dc46101fa) (w 0x12562e88421118a 0x184a462c40f0a99 0x75c1fc4a5d8986 0xfe6174860083af)) (q (w 0x297e29d85730a95 0x134a530c4c30a6d 0x78419b4a6389c2 0x3ac26a4a6583be) (w 0xb2e165819894cf 0xef44aa4a698c92 0x29b6264853494d7 0x10b42b24a6f8cc6))) (q (q (w 0x14c2538c5e9085b 0x3bc1944a73896a 0x29de1c4862a94eb 0x23da518c65d1461) (w 0xb40944a798606 0x23ea016c0f702ee 0x20c0934a7b8376 0xe3c20141bb8376)) (q (w 0x6e42994a7d859a 0x1d41a5825894ff 0x49c06d84d49503 0x25f64be862a9507) (w 0x2a1633381d50a65 0x4a2543c4c30a69 0xe641f14a8981b6 0x2a3617286009517))))) (q (q (q (q (w 0x4a2547c4b70c21 0xd241a04a9180ee 0x130c2294a938442 0x2a5e1108256952b) (w 0x14d254cc077025d 0xd1c5254a9b894e 0x288e511833a953b 0x4b254fc3230c35)) (q (w 0x2102019c033006e 0x2240974841833a 0x28b2551c4db1543 0x1abc10c4a2d8a2e) (w 0x12cc37f86b0954b 0x2aa646f8644954f 0x29041c880d51209 0xbb445a4a41866e))) (q (q (w 0x178c177860c85db 0x107245ac62b1216 0x10cc2b44037806e 0x11ec27084609557) (w 0x15b62ef856c955b 0x2abe07080f10cf1 0x4400b801b0e65 0x12f400b47338ee6)) (q (w 0xd8c13b4ab1896a 0x21bc0088a3a86c7 0x200e40183289477 0xc5418c802b1489) (w 0x29162668329065a 0x2ace35e810d0ce9 0xedc330897b07fd 0x121c215497b868e)))) (q (q (q (w 0x2ade3788712956b 0x23160f181dd1189 0x33a10fc21f0681 0xcfa55cc4c903a6) (w 0xb944df4abb871e 0x6f41ff4abd8b2a 0x29961c78a64957f 0x49a560c1a30235)) (q (w 0x17945474ac380ea 0x24c649887ba951f 0x1efa562c58f0f99 0xd1c2008a6594ca) (w 0x1f0c3be88f70392 0xb341b483db01de 0x2b144df83270656 0x1d743dd81e103ba))) (q (q (w 0xbb24dfc64d1262 0x76c47b81c9122a 0x23944f141db8faa 0xda4077877d0a02) (w 0x7740f083270656 0xffa3eac64d0f76 0xd2c1c481db14ca 0x22f626d88bc83b7)) (q (w 0x16342c387c90fb6 0x3bc26984f10f9a 0x1eec0ea81db0efa 0x136c54a41db8c9a) (w 0x1f342c687c90112 0x23962b884d50816 0x22f43e4858d0f99 0x3bc3be81cb0a02)))))))) (q (q (q (q (q (q (q (w 0x1f0c32a87db11ca 0x26fc3db87d503b6 0x24c43ae87bb0c9a 0x1f562c688c483b7) (w 0x1f0c3be8373064d 0x7740f081d50396 0x1f543e448c58f76 0x231445e87c98f9a)) (q (w 0x3bc3be47cd8cc6 0x1eec278850109a6 0x774077832a8fab 0xffa472c7bb03c2) (w 0x1f0c3338389068e 0x18fc1c7810f073e 0x188c36285d10a16 0x1efc27b87030d22))) (q (q (w 0x135446084e308ea 0x774004800709a6 0x1f6c46287d304ca 0x1d740ed87d50f9a) (w 0x78c0f0861b1262 0x1e472877d0f76 0x5dc241829f0b91 0xda40edc62b0013)) (q (w 0x1eec0ee81e1064e 0x4c626d813083bb 0x2af43db83490f92 0x1f0c3f189110f7e) (w 0x36c0ee86670cb6 0x1f6c472877d000e 0x77c46287d50f9a 0x1f7c498875d0f76)))) (q (q (q (w 0x7761a58abe800f 0x6fc0efc51b0a65 0x78e044812883c3 0x186a132c4990a71) (w 0xda44e544998c3a 0x17142ef8aa88c47 0x1d762e2862a8d23 0x1df62e184c10c25)) (q (w 0x25f23dbc2cd11ed 0xe2446d47bb89fa 0x1f0e1a389608f7f 0x281201bc481006d) (w 0x196444f44818bf2 0x1efe33287be8f93 0x26423c4c4db0f11 0x15d44c347cd8aea))) (q (q (w 0x1f562ba8a188fa7 0x2b0a3edc5ab1559 0x15cc4f047df8692 0x227e2ba8a028fc7) (w 0x289a462c5f913d9 0x3441e48e58342 0x24562c889d4907b 0x75a498c5ab1385)) (q (w 0x7244bd41d78cce 0x6d60da872492c3 0x22d224ac50b0929 0x9ac18947258b3a) (w 0x15e417d43118622 0xc4e03c883c85f7 0x125241ec471143d 0x163c42b44958952))))) (q (q (q (q (w 0x7c446044a98b06 0x243629d890c916b 0x24064a789010ed5 0x1c6430e8a9f09a9) (w 0x1f8c21f8473050a 0x15d429d85490a9a 0x2464311874a929f 0x24124bdc58d0ed2)) (q (w 0xa9c1aa80d513fa 0x242411b832b064e 0x2416003820d062a 0x241411b827d064d) (w 0xcaa482c20d062a 0x16b418a89050042 0x8342bc823905f6 0x1bdc30d49058a76))) (q (q (w 0x7e60fc832a92fb 0x190a4c8c00714a9 0x197c53649bf8cb6 0x171417f86129387) (w 0x184e280878685ff 0x13724eac4a70885 0x278629985350986 0x18e433a85d30d79)) (q (w 0xcac30b8319062e 0x278e00385bb0a8e 0xd5e1aa8357066d 0xaac15389250ab5) (w 0x27b62118558924b 0x216c38a49fd8a76 0x1734021855e8e2b 0x1bc433c853d084a)))) (q (q (q (w 0x280e003849508c2 0x28161c4850103b5 0x193432a882d0396 0x18641954a198be6) (w 0x4d40c48360943f 0x163c3fe41358c42 0x4c00680fa944f 0x3f421389028027)) (q (w 0x144207dc00709b2 0x21d4481c6c70e1a 0x173432785fc94ab 0x29b615885dc94cb) (w 0x1c334868d01e5 0x2a7e13d81fe8d1b 0x26b442e858d10a1 0x25262da8948935b))) (q (q (w 0x6c39b4aad8ade 0x1cde3a880170022 0x1a32132c2650a65 0x2af60818107021a) (w 0x2afe26084ff0a69 0x2b161da83450675 0x2b1e15282b10c01 0x2b2625a85170a69)) (q (w 0x24c2565c0eb0e81 0x2b362fd860104fe 0xd8a521c1a91485 0x5bc0b882c70536) (w 0x230a0b7c197032a 0x15342a584770b76 0x1cc51f4195800e 0x141c31c429b801a)))))) (q (q (q (q (q (w 0x1bbc21542c78c3a 0x28fe27884d286c7 0x142c4614acf8a62 0x220a568c0070a0e) (w 0x196c4fa4883862e 0x26e600389b895a7 0x2a334c0070cd1 0x1c336400b800e)) (q (w 0x19e600386788cdb 0x19d2337c0070cdd 0x1c35e4675800e 0x1afe00386be8d7b) (w 0x19ca35cc0070d71 0x1c35a4673800e 0x9a600382688d6b 0x28d2461c0071185))) (q (q (w 0x1c1bd4a35800e 0x283e0038a0e86f7 0x290252dc00714b5 0x1c5224a41800e) (w 0x200e0038802948b 0x2aca557c007155d 0x3dc4224007800e 0x1ac410a4ab381ea)) (q (w 0x27c0c54ad58cea 0x2b66043873a95af 0x24342a584770b7d 0x19f256dc1f10a76) (w 0x19d43534add8cd2 0x1abc1094adf83fa 0x142c31f4ae18d72 0x134c2718ab695c7)))) (q (q (q (w 0x12fc3054ab78c36 0x19e423044bf8b86 0xfac1c88a3495cb 0x36c2694ae787ca) (w 0x2bae085875a95d3 0xedc1de8aed8eca 0x5d40c6817695df 0x964018825282eb)) (q (w 0xa7c14e81768063 0x8760f3821c831b 0x9c56f4af18ad2 0x1002579c3270652) (w 0x136214ec29d0526 0x1bda57ac50b0842 0x2bde2118425155e 0xe32349c66d0d25))) (q (q (w 0x1a321c6c26b04e2 0xaac2ec4af981aa 0x2bf61b98a7495f7 0x134257fc40d15c9) (w 0x1346280879301de 0x1fda580c2210add 0x163c581c86f0606 0x4ac3b94b058b0e)) (q (w 0x18aa583c0db01d6 0x2c262d984d309e2 0xfc41f68b0707e6 0x130c3054b0787de) (w 0x159a585c5b30b6a 0x164c5814b0d840a 0x12c2194b0f8b32 0x2c16582885a9623))))) (q (q (q (q (w 0x8dc589c1f110b5 0x16d42b38205162b 0x2c660938772962f 0x13c426980eb01b6) (w 0x1fdc58b84470c56 0x90458c44478b66 0x134c2b380eb01b6 0x167c2d9862b09e2)) (q (w 0xfbc16684470b6a 0x2c1c58283ed07e2 0x1342223c3f310e6 0x18ac2788715081e) (w 0x16cc234846708ca 0x111c42783f307da 0x49c06d88c0888f 0x14c48484d18462))) (q (q (w 0x2c6e0f8823c9633 0x16d42b3804f0ac9 0x89c4ac856e809f 0x111c40649598b6a) (w 0x1bd4375842a888f 0x2c1e583880c8dd7 0x2c5258ec20d1211 0x42c4104b158ae2)) (q (w 0x2c7e1de83b70f5e 0xfb41f980db1611 0x2c860868ae49613 0x2084208840d020e) (w 0x1ebc02983b50882 0x1364283850f024e 0x108c58f887715ea 0xfbc2d484db109e)))) (q (q (q (w 0x2c1c223886507e2 0x160c58143f19612 0x21cc1f88b038af6 0x134a1f8c44710ca) (w 0x13c4406844781d6 0xfcc583c5b30c56 0x11a41f8873307da 0x19121f6c46508ce)) (q (w 0x191443b43f18b6a 0x16d41f6864487e7 0x83411d4b098cba 0x1ae430f89e6963f) (w 0x15742ea84290cde 0x7cc0f68107130e 0x14ec2d4820d046e 0xcfc410455d8af2))) (q (q (w 0xfb4166855d13cf 0x2c2443b87f710b6 0x2c8e08188208abb 0x18ac278811509a5) (w 0x83441083470e66 0xb340f88237047a 0x16cc234846708ca 0xfd41fd87f70af2)) (q (w 0x1576406885b0aba 0x107c226840b14cd 0x12b4427885b0fc6 0x1734327889d094e) (w 0x1ccc406887307e6 0xd2c1fd824b0492 0x1cdc1f685b5059a 0x119423484670602))))))) (q (q (q (q (q (q (w 0x9262ae830310de 0x261c102833d1645 0x11a423383ed0e2a 0x2c0c2e6824908ca) (w 0x21dc2ae830310de 0x189c29c43f39612 0x213c0ea84db07fe 0xb3444e84a7095a)) (q (w 0x119c180873707da 0x1734124846508d2 0x1574181886f0c9e 0xfcc3b98b0910ee) (w 0x1cca124c8730cce 0x119423384691646 0x81420f856887e7 0x1fdc58b880c8abb))) (q (q (w 0x40c41085670442 0x219458285b5059a 0x11a439988730492 0x1a313c46508ce) (w 0x19e41b14b038742 0x1c54487880c86c7 0x19c427859b10de 0x81412187f70476)) (q (w 0x11a42338465059a 0xd0c2b8824910ca 0x119c234873307da 0xfce1f9862708ca) (w 0x189e11b81f11019 0x213c38a80651635 0x119c23285710b36 0x15742214b0588d2)))) (q (q (q (w 0x213c58780650476 0x2c143058b0b094e 0xc0c39b87f7101a 0x21cc327886f060e) (w 0xb34326864510ee 0x11a423384650b6a 0x92443283ed0b66 0x2c262da85668abb)) (q (w 0x13c1148347067d 0x88c2198564809f 0x119c2da824910ca 0x3410182568447) (w 0x88c2b48aab0096 0x219423385b504de 0x88e1f9834b0492 0x3640a580f70db9))) (q (q (w 0x1ebc0de8193024e 0x2c2411088210216 0x88c0448313015a 0x9d413983010696) (w 0x92443283f307da 0x13a0a5c46708d2 0x16d40a5856704e6 0xfcc124886507da)) (q (w 0x19fc070866c809f 0x8f4010843700d6 0x15c40f888b50b4e 0x82c42d85f30fee) (w 0xe94581414b8fee 0xcdc08381eb03de 0x16a40a58193846e 0x2c418a87f70ae2))))) (q (q (q (q (w 0x9bc16685f3061a 0x1cda0a5c11104e6 0x21bc111c307160a 0x191441088770296) (w 0x16d416683fb068e 0xfb4234846708ca 0x13c1f9824910ca 0xb34111414b8fee)) (q (w 0x2194234846708ca 0x16a40c942238492 0x13440c9c3150ae2 0xc340e88053059a) (w 0x9bc02787f70446 0x7460a583f304e6 0x221c29e861f0c35 0x7ac0f781070cea))) (q (q (w 0x82c0e8823d03e2 0x9242d482cd0326 0x13c3fb83150ae2 0x64c52888768327) (w 0x21da0c9c3ed0b6a 0xcec41041d18c96 0xfb40a581930417 0x81458a87f68297)) (q (w 0x52e027814b059a 0x10fc06d85470655 0x16d42b7841f024e 0x7542568865062a) (w 0x934121824b07e6 0x167c42784ad0c06 0xb342b883010e6e 0x1c54181886f0aba)))) (q (q (q (w 0x1194234804f0296 0x82c124886508ce 0x13c0a5824b0486 0x1592027c80d07da) (w 0x167c185414b9276 0x13c139826f0b36 0x1324331860a8327 0xc2418585b30b6a)) (q (w 0x13c105c27304de 0x926526885a8447 0x11c4270848915c9 0x133c26c843f01aa) (w 0x95e2d4840f09aa 0x10cc01d824900be 0x213c3fb8467083e 0x814313405f90b6))) (q (q (w 0xb342da805f0ade 0x216c0c985710fee 0x1944545405f8446 0x9262da89b48447) (w 0x2422186c92f066d 0x742189c5b5161a 0x7462da838f0732 0x20cc0e883131019)) (q (w 0x2a0c3b94313809e 0x66c2078441022e 0x15c42da856f083e 0x213c1258243049a) (w 0xc4c42d83e90326 0x20cc0e882cd00be 0x194451c4117809e 0x13c41981170c9a)))))) (q (q (q (q (q (w 0x2564219411790e6 0x9242b781930496 0x16d408b88210442 0x24ec08bc05f08ce) (w 0x1ab414086b48327 0x185430e8215032a 0x22c402185d10ba6 0xc341118a130c7e)) (q (w 0x154416685a90732 0x15c408b8505045a 0x1674437865510b6 0x17c439804f1066) (w 0x6562da8b00822f 0x15a4556811710ed 0x9d43ec85b504de 0x45e02f81951042))) (q (q (w 0x16d408b82430ac9 0x223202fc19300be 0x156208bc08909b6 0x222c31f861509ae) (w 0xc14437857b0b9a 0x219402788330ea2 0xd2419d419380be 0x9361c7834283a3)) (q (w 0x13c41983991042 0x21dc32d86448627 0xc4e2da838f0626 0x21dc18780b10325) (w 0x1404315865b0cc6 0xf8c1b483730f26 0x16cc139826f0626 0x20340278833059a)))) (q (q (q (w 0xa04144854a8627 0x136428289be87db 0x2c2c42784230b6a 0x194432a887710de) (w 0x13c41983130c9a 0xfce439805f10ca 0xfee10689fb11f9 0x82e02783f30415)) (q (w 0x1aa1f9c40f1219 0x146c325446995ba 0x15761e4895489a3 0x182e2da838f0c89) (w 0x20841e480ff0f5d 0x134a325c3f10206 0x22f427887379512 0x1dcc0e984db010a))) (q (q (w 0xc2418585a50c96 0x13c02f827304de 0x196c10583130b4b 0x110402d82568c97) (w 0x108c0e3840f0086 0x1684182884f0ea2 0x1694325865510de 0x82c2b8804f1066)) (q (w 0x216c02f88650cb6 0x26e411b405b90e6 0x1e4c280862a84af 0xf8c325c36906e6) (w 0x203416685b3071e 0x13c41988730ca2 0x82c304805b10ee 0x26240c946098686))))) (q (q (q (q (w 0xc3c18580b10496 0x82c139826f0c12 0x13c41988730ca2 0xc4a0c9c05b10ee) (w 0x16c43b88730ca2 0xc32125c04f1066 0x8341cc83fb09ae 0x208412587f70627)) (q (w 0x219410585710326 0x20cc439865100be 0x16e02d8877009e 0x12602482410455) (w 0x1ca20c9c65f0b49 0xa6c115420b8d7e 0x1f3420f88cb0612 0x2194027846504de))) (q (q (w 0x17c02d8049040a 0x216c115c4c304e6 0x213c0e3885a8483 0x81402f88650482) (w 0x261c42d424180b6 0x814120886f0b9a 0x90602f886500b6 0x904125c57510b5)) (q (w 0x2192120c05f10ca 0x1dca125c05f0496 0x102c20d84db14ce 0x108c427430988ca) (w 0x279a20dc4db07f7 0xb341f4838f0732 0x106c3b981a9047e 0xc143a882410f9a)))) (q (q (q (w 0x216c4c385cd10de 0x1944125805b040a 0x17c432804f1066 0x81431387f6847f) (w 0x16c11f824b059a 0x90c228423f90b6 0x8ac187830b098a 0x9cc024804f04de)) (q (w 0x17c43287cd083e 0xfec115c05b040a 0x81442d87cd0836 0x137402f886500b6) (w 0x90c0c9830a8483 0x21dc02d827304de 0x2c2a0c9c04f047e 0xc2440642438cbe))) (q (q (w 0x90c18784c5089a 0x216c3e6841f0326 0x124102826f0482 0x17c432827300b6) (w 0x126027823f10ee 0x81411583fb0f99 0x12402f886500b6 0x190a024c87310b6)) (q (w 0x20c3a8404f8a36 0x17e075894a80b7 0x110a0c9c5b50cd5 0x64c591422b8846) (w 0x213c48a87f6847f 0x1dcc2cd859d10b6 0x16d430784a70c1a 0x90602485b310de))))))))) (q (q (q (q (q (q (q (q (w 0x213c3a880630455 0x90443284c30992 0x18343078571094e 0x21bc02485b30b6a) (w 0x28c36e422b8ee6 0x199411540a381a6 0x8f2115c86f1066 0x19e2120c1ed05b2)) (q (w 0x17402a80cf0146 0x1532051c04900a6 0x1f320f9c1f3082e 0x1182107c20f0852) (w 0x13243a842438a16 0x198c437424b8352 0xc940af837a860b 0x3241aa8281073a))) (q (q (w 0xfac1f4811b047a 0xb8c43985a90ca2 0x2c1c1b483e082bf 0xb8c0af88770c16) (w 0x130c26487511202 0x129c30685710fee 0xc14307822b0496 0x21bc02485b30b6a)) (q (w 0x18c4e9415f8ee6 0x216c25384c90ea2 0x183c2b885a1109e 0x21bc0af83050c1a) (w 0x1dcc02485b30b6a 0x8ae1ca8a2a82bf 0x82425886fd0d6a 0x1f8c3e985bb090e)))) (q (q (q (w 0x299444e847310b6 0x193c2ca85a90b9a 0x57c3fb82e510e6 0x19ba125c7730352) (w 0xc162d486f50202 0xc262dc883d0c05 0x150400286b70c35 0x8ec11e821903e2)) (q (w 0x151c11b40058d5e 0x15408c821909aa 0x187445886af000a 0x174c2e886b91186) (w 0x180c30085bb0b72 0x1dcc50982e50b52 0x21cc0af864f0b2a 0x18e415886be800b))) (q (q (w 0x28c30e82410476 0x12c437e87010d8e 0x27640cf87af0b52 0x66c0d287930092) (w 0x6a43a8884f098a 0x136202ac8731426 0x20f402a40a3890e 0x193c2ca80050146)) (q (w 0x1dcc0af82e510e6 0xc2407e8304800b 0x2884002850b0a0e 0x193c2ca824b10b6) (w 0x57c3fb82e510e6 0x2c4c40640058ee6 0x1dcc0028067047a 0x1fdc17288730b2a))))) (q (q (q (q (w 0x2964487400582be 0x16a40a7837b06a2 0x57c3fb82e5079e 0x4661b8880c80ab) (w 0xdcc3c9405580aa 0x208442d880d00aa 0xd541c78399073a 0x193c00283eb07d2)) (q (w 0x57c3fb82e510e6 0x38c589832c800b 0x2c1c1b483890f26 0x14c202ac667101a) (w 0x15441940e3898a 0x163b987f7000a 0x19540cfc2e507c5 0xfc4419838f0497))) (q (q (w 0x196c583836900aa 0x21cc3b987f702be 0x1342002c00510ee 0x3fc41087af0792) (w 0x19e202ac5b50206 0xd0a182c0fd0202 0x173443283098442 0xc3e002815f0c02)) (q (w 0x1364432841f0329 0x57c30e894706f7 0x7d419643c9800a 0x16a44618a5b01ce) (w 0x21942cf824881cf 0x11cc2558a65109e 0xc3c05180e703eb 0x140af83d3101a)))) (q (q (q (w 0xf241ca839d071e 0xe6441088730ee6 0x230c2dc885a81cf 0x180c30082890ba2) (w 0x230a187c15f0b52 0xc3c051811903ea 0x16a41e480e707d6 0xe74439800502be)) (q (w 0x39e1cc8821072a 0x15c42bd824910c9 0xe6441080e703eb 0x39e002815f10e6) (w 0x21dc124c65b0c15 0x17341bd40e781ce 0x57c081863f1042 0x21da187c773000a))) (q (q (w 0x39c187805580aa 0xd144e240e78ee6 0x40c07f88210f5e 0x1dcc073830f9066) (w 0x7d443940e7800a 0x18aa0fac00502be 0xca427883c986d2 0x2b842ad43fb89a6)) (q (w 0x17344a386150202 0x57c2d48a1306f6 0x40c41081f5045a 0x1544398773000a) (w 0x1dcc0af82e105ae 0x39c0028773061e 0x21dc11f883280ab 0x154326864f0caa)))))) (q (q (q (q (q (w 0x1560af877310e6 0x2032073c6610325 0xd14201419381d6 0x694419866703eb) (w 0x143b980490336 0x4040118678800b 0x13dc002811b01fa 0x141c36484610e0e)) (q (w 0x1dcc02a85a90a16 0x196c1f8400588ea 0x1dcc0c9800510ee 0x8fe16b8ad0800b) (w 0xf941f4811906da 0xed427b8833034a 0x143c36487af0e0e 0x57c3b985a90a16))) (q (q (w 0x26fa187c38f00aa 0xc3c002437b8b6a 0x64c26a84d308ea 0xdec43b85070ee6) (w 0x1dcc59180550a0a 0x19343278a38800b 0x14140af8873000a 0x654432400580aa)) (q (w 0x14cc26284dc80ab 0x11c4301415f8a6a 0xc3e521806c8327 0x11461ce83950d79) (w 0x216a0fac3b503e9 0x20341a182051252 0x141a487f71066 0x110c211886488cb)))) (q (q (q (w 0x1d441718065160a 0x129c26184c9109e 0x16d4331860d0c1e 0x2192239c0490b66) (w 0x243c1f982050ace 0x136c427885b0b4e 0x21bc3fb80050b6a 0x21bc1c7846489a3)) (q (w 0x1fdc419880d08e6 0x1f6a232c0050692 0x24bc33c863b0922 0xcac20b86170632) (w 0x36c3a084d309aa 0x14c01f84d10252 0x216c48781f1047a 0x11cc43782e508ca))) (q (q (w 0x194400283490fee 0x1196439880d1066 0x203411682e509a1 0x262444544d18be6) (w 0x27b42af8615040a 0x136c42785cd0836 0x13443fb4541800a 0x10cc2a08865032a)) (q (w 0x119e002846709b6 0x7dc1f1823f125d 0x13d419f885b071e 0x2bf4269832d062e) (w 0x36c07a879306e6 0x119c017812b0dba 0x20cc32880050b52 0x253a11fc873101a))))) (q (q (q (q (w 0x103c4f681c70aae 0x213c432853b15ea 0x1fdc261859d10b6 0x198c239860d0c1e) (w 0x203402485b30b6a 0x80c128446790e6 0x21943fb822700ea 0x124137854109a2)) (q (w 0x2192006c00d000a 0x1fdc171896b0ade 0x12c03880750ea2 0x2a64097895f109e) (w 0x142da823f001a 0x119443988330ca2 0x36419846710de 0x1ebc3a882e911fd))) (q (q (w 0x140cd81bf03a6 0x12b4563404b90e6 0x4641b581ab0d72 0x4442d4822307d2) (w 0x136c42789110732 0x194418a800515fa 0x222a11fc873101a 0xb8410a86b90c3e)) (q (w 0x1a74356823f05ae 0x16a4334866d0cde 0x8fe40689110732 0x8fc078841109a9) (w 0x42c00284db109e 0x8fe4068107021a 0x1e4c28080f51269 0x9be002836906e6)))) (q (q (q (w 0x36c174805b0251 0x21cc002883f0446 0x186c30e84f680b7 0x19a42a184750e06) (w 0x7e446084d309aa 0x1d4466885b01b6 0x1e4c280802d0dba 0x16c1b4837304de)) (q (w 0x12c002822d047e 0x42c3d7846710de 0x203418a8107021a 0x7bc0f8888680b7) (w 0x88c11e811906d6 0x1fdc1a682e51632 0xe64086810700b6 0x12c0068821062a))) (q (q (w 0x142d4846710de 0x36439880d1066 0x1142025c09b02ed 0x1941f1823d03d6) (w 0x1234230405b85c6 0x13cc32086790233 0x136430b802b08ea 0x414194832d09a6)) (q (w 0x16a428784d50212 0x1e4c1b487af01de 0x23dc202838f076a 0x203402483470806) (w 0x8fe333800503aa 0x9be333850114ed 0xfee18a85b307f5 0x1196137879301de))))))) (q (q (q (q (q (q (w 0x16cc333823f1042 0x84a006c00d101a 0x106c02a423f8d66 0x159202ac005083e) (w 0x106c02a88650b4e 0x148c26c860f083e 0x16cc2da837b0a0a 0x196c00284db0092)) (q (w 0xf3428d89be80ab 0x16d432d83f100aa 0x3443b827504e6 0xef408587ae80ab) (w 0x39c330882107e2 0x156006887700aa 0x21ba139c5b30c95 0x92e43984730496))) (q (q (w 0x21bc0cd865507c9 0x213c04488cb025e 0xd240ca88650846 0x107c139824b0fee) (w 0x9241bd850509b2 0x20cc43980050cb6 0x77c3d74195901a 0x1e4c08581cb0a02)) (q (w 0x1432d83fb01de 0x3443b81951042 0x1192002c055101a 0x198407388210b66) (w 0x3443b880d000a 0x3613d8326800b 0x14439858710b5 0x21bc331860c80ab)))) (q (q (q (w 0x1242d985b500aa 0x1da2002c0050ae2 0x18542ad4049881e 0x39e2e6894700ab) (w 0x133a0cac10d0cdd 0xad42ad41df8826 0x28bc11b4249855a 0x9ce24686008497)) (q (w 0x19b43748ab50856 0x9d626c80fd0202 0x1b141bdc70309ed 0x104023823a879b) (w 0x13cc36340478856 0x9d402387590dd2 0x9ca13ac9bd09b2 0x9d626c8275090e))) (q (q (w 0xfc624884890c01 0x11421fdc1a91341 0x2be220dc3eb06ea 0x2b42232c4d9008a) (w 0x18042fe883d0b76 0x26f41ca839d0c6e 0x186c2e989c8872b 0x1acc06b861d058e)) (q (w 0x1ba4377866d0d8e 0x9ca233c045008e 0x13644de84670146 0x11ce28d8ad28147) (w 0x1bbc0238ab504e5 0x11e26c80450cf2 0x11a139c45b09ed 0xa0435e44d1820e))))) (q (q (q (q (w 0x8f433a82ad06aa 0x4041f483eb0476 0x133a089c113022a 0x138426745239322) (w 0x150637384610832 0x133a2d2c45115c5 0x186a2d4c413142e 0x16ce2d882670d76)) (q (w 0x261c3e6848d0bb5 0x1ca44f9889f045e 0x186a2dac9ff0e3e 0x8c44c3460989c6) (w 0x13da305c5ad13f2 0x13641828a630e16 0x183e26984d508ea 0x1ec2313c4c30899))) (q (q (w 0x195448388230aba 0x116c215455d8c9a 0x1bbc385864b89ee 0x46c0808305034a) (w 0x19ae20f862700a6 0x1bbc385864b0c1d 0x46c0808305034a 0x192e26984d508ea)) (q (w 0x270a35bc4730ff9 0x2bec51546bb8a36 0x1d462d785b28dbb 0x1b7639186dd0d71) (w 0xbec08385ad15c9 0x236c28c89ce8e47 0x20e23b9c83513c2 0x1e4e40a87a308e6)))) (q (q (q (w 0x8e411e82a50431 0x1c0c24586c48f5f 0x11d453184f70c1e 0x76a3e6c4d309aa) (w 0x73c333850113c2 0x7fc12f831c8fa7 0x1a9c27187af0c36 0x19c2108a5b0d5a)) (q (w 0x264433686750dee 0x40407e8103060a 0x2b3212fc47509b2 0xb6435c47d98c9e) (w 0x1ebc11e82a50d5e 0x97c011802b0472 0x40c3288a111426 0x1d4412f47f78202))) (q (q (w 0x40407e81030016 0x20360d284f684bf 0x7fc11d825d0431 0x44a0ffc7af153e) (w 0x19d43288a13146a 0x2642410c0fd0202 0x40407e825f0846 0x1eba12fc47509b2)) (q (w 0x1c4c30d48338d66 0x1ab435381fe909f 0x8e20ffc66d0cea 0x1a9c1068b1f153e) (w 0x8ea42dc67506c6 0x2642432c239153e 0x46a437c0230876 0x251c1b148738046)))))) (q (q (q (q (q (w 0x222e174860290ef 0xde2446c64f13c9 0x7c4196831707da 0x155c33d489d9002) (w 0x194451a831d058e 0x2b6a466c45f1426 0x23f60f8832d06e2 0x23fe3cf88a11025)) (q (w 0x23f41b889b91251 0x23f60f8832d062e 0x233447e88ff0ffd 0xd8c29d861b113a) (w 0x13dc22d845f09c6 0x103c44ec6750da2 0x11d407f81010206 0x1c7c38584d309aa))) (q (q (w 0x53c07e84d9060a 0x23f6158823a919b 0x251410283411035 0x186c18b882d146a) (w 0x1c2c27b845f09c6 0x19d429e814f060a 0x40407e89910846 0x97c081847509b2)) (q (w 0x233646684d509a6 0x185c19f838f0c81 0x7c43c9848d1256 0x20c4400881508c2) (w 0x182c23048ff89b2 0x106c1f4460b86c6 0x284c3288a350837 0x1e7c23988129203)))) (q (q (q (w 0xdcc19649158ffe 0x245449dc1f1126b 0x46c305845d1202 0x227427988ff034a) (w 0x134c23a80ff0206 0x1c7c38581010cea 0x103c07e84d9060a 0x114444d489d89aa)) (q (w 0x13dc23984e30f32 0x1e143c887870ef6 0x6944188a5a91ff 0x23fc26c842109e6) (w 0x46c21187af03d6 0x227412f886f1322 0x19d438586ad119a 0x3f408183050cda))) (q (q (w 0x11d426c80ff0202 0x1b3a44ec4d309aa 0xc5c13e837904d2 0x20c4400892b065a) (w 0x1b3e2ab863e84d3 0xf6419689150fee 0x40c26c83df07aa 0x57419643df81fe)) (q (w 0xf7c40082690fef 0x8f415284d509a6 0x8c0158a010472 0x9a626a889d082e) (w 0x202c40088211229 0xd4413480eb01d2 0x9a608880ff0206 0x2784179851908d5))))) (q (q (q (q (w 0xc7440783530f7e 0x14ec166861b14ca 0x9bc1b184010b6e 0x116c26f84e30712) (w 0x13c433a84f70f06 0x199c0e287ff076a 0x193c2fd43df800a 0x227600d87349043)) (q (w 0x11343be807d00e6 0x208440783070b36 0x1d1426285350a2a 0x46c3d781a30a8e) (w 0x202433381c50816 0x27ac4ee4073800a 0x193c300863f0c72 0x1314226859b101e))) (q (q (w 0x1cc02980610e8a 0x2ad44048485091a 0xf7c27980fb08c2 0x202c3cf89151242) (w 0x107c07f81030222 0xc1438586ef079e 0x40433686d70d5a 0x102c27884d901fa)) (q (w 0x135420784d308ea 0xf7e326862a80e7 0x13cc16980fb04ea 0x16fc1bc86bd029e) (w 0x16dc144831706d2 0x7c4495832d0b56 0x44420780731596 0x1b44182871f079e)))) (q (q (q (w 0x13c408080fd0cea 0x1ce26984d508ea 0xb4411d82af0185 0x138c30d83170d7a) (w 0x13dc04881af08be 0x11cc320887484eb 0x16b43d6881f0752 0x296c44185b104c6)) (q (w 0x7ac13a84f302ba 0x10e4210853d0f5e 0x21bc4c8811b0846 0x3fc081807304be) (w 0xc143858675079e 0x19b436b86ad0d3e 0x136407e86690d06 0x134c26a84750202))) (q (q (w 0xbcc007809a80e7 0x50424181db060e 0xa74200817102ee 0x199c280826f0712) (w 0x1e7c3ff83b5039e 0x36c075891b000a 0x1ce07f810300e6 0x1c2412fc45f09ed)) (q (w 0xde436586d10ce6 0xcb418b815d04fa 0xa941e788071256 0x105c0158239047a) (w 0x280426984d508ea 0x9a403980e900ba 0x24542858a5a80e7 0x11d4531880b04d3)))))))) (q (q (q (q (q (q (q (w 0x3fc08184d509a6 0x129c0cd853084eb 0x19c50d84dd0236 0x3f426b8991086e) (w 0x13c408085050222 0x19e26984d508ea 0x9a640580ff04d1 0x16fc16983df07e1)) (q (w 0x19d435e871f08c2 0xc5c1b483ed060a 0x14fc495832d0632 0x2b2c0f885ab0b6e) (w 0x13c4531810104ea 0x19c26984d508ea 0x14ec36e406780e6 0x44c2d482cf05ca))) (q (q (w 0x1944285845104d2 0x19bc48a82410a0e 0x40407f81150cea 0x40c075880b01ba) (w 0x9d633a831c8227 0x200414ec3890fa5 0x36c28281110226 0x3ac40380eb1236)) (q (w 0x2272033c06700e6 0x201a089c011002e 0x3a426a83df882e 0x20c4568444d80ce) (w 0x1b4608883511152 0x124435685590f5d 0x8f415288c30d6a 0xed41a146dd8472)))) (q (q (q (w 0x1b4436e881f0f5a 0x186418b83d904fa 0xa94226892b065a 0x135c11c823d040a) (w 0x40c0c084750056 0x280426984d514c6 0x19c00080e900ba 0x1084230405d80e6)) (q (w 0x40407e83051322 0xdc40fb832c80cf 0x18fc271811880e7 0x19d432884511136) (w 0x105c03983050233 0x40407e847501d6 0x138c55d889a8303 0x1fa423a87f500ce))) (q (q (w 0xf4c497444d8206 0x1134015892b065a 0x19440c0886f0236 0x1fac1a884730ffa) (w 0x134c26a84750fea 0x3f426c87e701d6 0x1e7408187e90202 0x113602e811101fe)) (q (w 0x29943fc897105e5 0xe2420085b7059a 0xd8c3c0866704de 0x134c3dc845b09e6) (w 0x71408080fd09b2 0x40c3f4844d076a 0x103c20b80ff0f3a 0x1743f380eb09aa))))) (q (q (q (q (w 0x166c0e046d1800a 0x208415187f91336 0x220c0fb85470d7a 0x68c0ae8743065a) (w 0x1fbc07587b90fea 0x189a2a3c005081e 0x193c4f146dd8b36 0x14c36e87f91042)) (q (w 0x123427b85470236 0x3ec23087f3156a 0x11d420587f50da2 0x1e7426c841f09a6) (w 0x3f433a844d01fe 0x1bbc20787ef0202 0x135420b83050e16 0x1adc02e87e701d6))) (q (q (w 0x3fc3ce81030fd2 0x113602e87f100ba 0x1c0c011880d1265 0x142c23086c5060a) (w 0x40c3f484730ffa 0x1fd43f580ff0f3a 0x298c26984d508ea 0x1743f380eb089a)) (q (w 0x1c3c02683428a8f 0xcb40ae8781027e 0x7c011802b1266 0x40c3f480eb060a) (w 0x1ff2026c0ff0f3a 0x134230850b13b6 0x7141da81970332 0x40c07f87e90f3a)))) (q (q (q (w 0x11342828a630a8e 0x134c26a84750fea 0x13602e87e701d6 0x1c9c51a80a30bb1) (w 0x186c29d842b0dda 0x24fc1ce869301ae 0x194444d82c71162 0x116c26c80451426)) (q (w 0x11d402684e31002 0x1142226c40f082e 0x57403583e30482 0x1a0451a8901034e) (w 0x194450984610de2 0x193c45e88348a8f 0x151c1bd46818c9a 0x198c45e437b8d8a))) (q (q (w 0x28e17280a28a8f 0x203c35bc1bf0a8d 0xe641cf80a30f3e 0xdec246842715c6) (w 0x1d8c49088010ca2 0x11d4278804d089a 0x105c26c804509a6 0x2272051c4d5081e)) (q (w 0x258c558837b8022 0x196c0e582650a72 0x2484409878309b6 0x13426f84f30ec6) (w 0x1d6a226c00509e2 0x414368c76508e6 0x1343b14727820e 0x1e9c23988548fa7)))))) (q (q (q (q (q (w 0x130c224480d9032 0x227626d84498b36 0x20e43d1865b03c1 0x177c02741e19156) (w 0x233632a8a8c809f 0x202422488ff901e 0x107c243848d084e 0x41c0828914928b)) (q (w 0x136c4a284610cf2 0x11d420589211002 0x113420b84d9008a 0x1f4c26984d50146) (w 0x21ac224887a8147 0x103c20588ad1326 0x17342688466889b 0x13643278601091a))) (q (q (w 0xdea233c40f082e 0x119c40988290a26 0x129c262874505ce 0x258c407853904ca) (w 0x136c2a38667150a 0x1343b1892111c2 0x28c1bdc005079e 0x1354269847509e2)) (q (w 0x16cc39183628147 0x16bc30d80d70016 0x28c2d8845d08be 0x135423a8417081e) (w 0x28e26c804509a6 0xb1c21585530c35 0x1bda06bc45b09c6 0x117e11c85551066)))) (q (q (q (w 0x10ac30d86ed0a79 0x8e2233c45b09c6 0x108c10689910056 0x108457244d190de) (w 0x136c53d45b38822 0x28e05188068fa7 0x25ca414c2e70961 0x146c5424833868e)) (q (w 0x2014409879f09b6 0x253e3288a10928b 0x256632a82e51379 0x230a08cc6790231) (w 0x152a104c4270412 0xd8419b8615045e 0x28d41ea83d90636 0x25ce1ad861a92bf))) (q (q (w 0xccc2a186bd07c6 0x8ec11e8207066a 0x257e12085bf12be 0x2626073898b14a5) (w 0xeb41d981e704ed 0x262e002833f0682 0x3b427984f515c9 0x84013823c936b)) (q (w 0xb641058afa937b 0x26d423289bd05ca 0x18fc186848d0562 0x11406a83130732) (w 0x82e5098a1109b2 0x43c3d7839f0d9d 0x28d435c86770d5e 0x26f411c82cf05b2))))) (q (q (q (q (w 0x11406a8021004e 0x27160df86ba8d9f 0x1aee3d386bb0e99 0x27262d885af0c35) (w 0x1aee32f88bd0d75 0x274e0df81d30e7d 0x1ae40f684270ded 0x272411b861b136a)) (q (w 0xe5c19883350e26 0x5840ad83e10722 0x19d4337867909e6 0x277602280d501da) (w 0x279e243848d0bf5 0x1cda480c19d1201 0x133c029843b1156 0x193c2ec49fb89b2))) (q (q (w 0x116c30e863d0c82 0x285e20684609403 0x2802168c2d10d71 0x21942d98207066a) (w 0x1ca4207840d0846 0x11433a86a70cf2 0xdc419646a789b2 0x7c43b6486583d6)) (q (w 0x46450dc3190656 0x8f41e8892e9443 0x8c015832b065a 0x11d44328a211457) (w 0x1dc426c804509aa 0x1ae2510c6510ec6 0xc941b882370562 0x28d41cf83e30c7e)))) (q (q (q (w 0x38433786750d26 0x28842694a3981e2 0x1dc426c80451472 0x28863288a130ec6) (w 0x219423a8a2b0231 0x88a521c65109aa 0x19d435c8a3506e2 0x28ac26a42238cde)) (q (w 0x2444103822301e2 0x284c3288a21020e 0x1343b887630ece 0x2402510c4d9008a) (w 0x1b3c57c86930cea 0x194450980d5008a 0xd8c02986a68d9f 0x6fc2468029024e))) (q (q (w 0xd343cf863f099e 0x42c1cc83130416 0x35432886cf065e 0x28c405880101b6) (w 0x82e26c8045009a 0xc4e0f5827d0659 0x1ae21d1c61f0745 0x1182367c31313d6)) (q (w 0x18fc31e848d0c3a 0x18641f6886e9203 0x7ac195832d047a 0x1b3c48083a70d72) (w 0x9fc11e46cf8746 0x7c43a08adb00a6 0x112420c844b105e 0x255c21b84db0986))))))) (q (q (q (q (q (w 0x290c367864f106a 0x135423a840b083e 0x1c7c373866f09a6 0x28ae26c80450cf2) (w 0x1a4a4a7c94f1061 0x253c26c80451456 0xf4435f89009457 0x12341e64a4d859e)) (q (w 0x194444d863f0c3a 0x108c10c823a94a3 0x1b9435784190876 0x29441ce84510d72) (w 0x284c3288afd149a 0xca40f881eb105a 0x11451583190656 0x135423a894f09b2))) (q (q (w 0xe8450046e589a6 0x134444385b304c2 0x7c40f587291322 0xc5408388c10cf2) (w 0x135423a84d9008a 0x253c37284d189a6 0x105c521882c8dcb 0x134c26a86e50006)) (q (w 0xe4a784d9008a 0x1a04415897b1059 0x20b2372c5010c9a 0xa241bc4a2b83e2) (w 0x24ba521c54f0ed2 0xde435c8327074e 0x290c4164a4d8d9a 0x133437283a31456)))) (q (q (q (w 0x3bc3c381cb0d9a 0x140434089168dcb 0x20ac2a388348d03 0x1ebc11e842305ba) (w 0x1a041d18a2b149a 0x140437284cf13f6 0x136402287870396 0x28e2340c0ef129e)) (q (w 0x1a4c3408a130ca2 0x19b4356866f129e 0x3c426c804501c2 0x2bdc24c46818006) (w 0x384207840d0b66 0x153c240823c8dcb 0x138c30d8af703e2 0x133c222847109ee))) (q (q (w 0x49c45580530dca 0x36c3c381cb0256 0x2abc38f870b01de 0x244410382229457) (w 0xc541a68a2b1426 0x253c26c8045065e 0x1a0410580e101e2 0x134510820b0006)) (q (w 0xa420781fe8007 0x1e0c3db89bc83ff 0x7fc26789b508ca 0x14c40284210846) (w 0xd1c095812709b6 0x1d8c26c80450ffe 0x199c06a80db1016 0x83424685d88417))))) (q (q (q (w 0xc6c30f83370c82 0x44a111c2610742 0x136c4b18a4709f2 0x202c209892106f6) (w 0x82c085879f0cce 0x28c1e7876311c2 0x1a9a089c005009a 0x216a340c4d90876)) (q (w 0x136c22a873700a6 0x44c34088050832 0x133401486790dce 0x35440584d9008a) (w 0xf3c3b188e10416 0x1a0602680030146 0x1d1432782e7008d 0x136c2a38a7b101e))) (q (q (w 0x26d42108427100a 0x1d8c26c804515f2 0x13c406a80db1016 0x4fc00a87348d4f) (w 0x10040c68171075e 0x1e0c166826f0712 0x1a9c00f80ed137a 0x1e7c34084cf09e2)) (w 0x36c333820b0216 0x134051876311c2 0x7e0028003079e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,58034638019534646904864809),(2,235),(3,32038674289823494663454724),(4,72544293924463971663061140),(5,220453289377796),(6,270245118056210477),(8,1053962173398220933),(9,10470203527),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(15,50779570441801883388903465),(22,66498889919009148548358277),(23,972878685320454277),(24,8560118009301034123397),(25,972885833756647557),(27,14832672917),(35,21269940102366225853290260648450736132),(36,3837377671030152536105),(37,4462635249165255850931743397904516),(38,92367097757721),(39,1153061708514517151),(42,554003234286264358),(45,549917575168297609997635298364366264803345),(46,756671264831381529),(47,55530236583961),(51,262473514794747229884674940932),(57,454899300049461268),(61,7674552683927042113669),(81,50779349004306304832184340),(102,7674638256168252850309),(107,6612382481827327892586517643018246),(113,8191345279405808418961),(115,38690312209626795227201574),(125,262474421636748946586841694212),(137,3914921037931815700619293767401513),(139,905324691513925785),(140,1416262034386462024636532474002288240335306756),(152,7416419872882147139732),(154,3357577669831729340431),(165,130857454854367),(166,4462669911486872350414054800638092),(175,9445732885813584396433),(183,38884422116383384638206448489983058068),(186,67405731857672160349945996),(192,172883549119458496580172857546069890211865),(198,8744747577974843482260),(201,38689795678274732551675952),(202,218256749248516),(207,4722875425365827223593),(218,4219216619733235869011128433573952),(219,633896029395834128106291191965),(221,6789163014883583885457),(224,4888640140543552128204156771229841),(227,56631627423782),(232,855784545857093785),(235,8633945522391504666769),(237,77380107883386930619195540),(238,77378373754336013704224921),(239,6778749005),(240,66498004317648926129258526),(241,7969898756287098986644),(249,468429893160738821),(250,77378373722804219242872991),(252,454892702778163205),(253,10773132750418941878276),(254,10773348923201055662084),(255,141574413776843411592553894498010027589638),(256,11275640964),(257,11544076420),(260,2150190460838805019490860472279079),(261,3914901225752883254598973088006165),(263,544992186538991623),(265,10846928735012546469894),(266,10847144907794660253702),(267,10847144912192706764806),(268,10847144912193109417990),(270,8634116660276118233255),(271,101167352062087),(273,906210496284165175614990901289),(276,819750800968704134),(277,576530578674294843),(287,15089679871965743341574),(288,3837377666631099293704),(289,15053115179580162523212),(292,468430992672546863),(293,7010586963919264620580),(294,12282282047),(299,17614380569782094377957894817226833924),(303,1567311500438765596),(306,1153042465383112864),(308,28715308972083972602535940),(311,15839273117),(313,1567303802917847068),(314,17531416866987303042596868),(333,65289669023569476798521479),(334,999905230685667476),(349,9445602261634725044384),(353,8191183131675536392351),(355,70377267904603),(357,8818543570815791923359),(360,119687567112827634096349201),(374,8633945523490613698722),(376,8633945523490613641361),(377,8892384591956164354210),(381,495452590638030889),(383,9445818460806795600017),(386,27447730180),(388,127006345191593),(390,4722938491703528972326),(391,359359448576938017874865097664651769987076),(392,1080969475564830864),(393,238717721305751572),(398,14905230450026009223186),(427,33539064520742),(433,30830486416546749686530052),(445,2453344697741873855582722044765784651541676073),(454,105565801275548),(458,2596462900193384082651471843680304),(465,576530577600503839),(471,8633945526239057166495),(472,9408893426020367302818),(476,495453140528439366),(477,77077654945955001392185504),(484,140753327849533),(486,3911128627875028762652),(495,4630937605),(502,468429893160902701),(504,4722875446808518713392),(505,3837386693623442481193),(508,38689795687281930933903377),(509,4464621008333893214225),(515,77379886504454645328945312),(516,896305396087570564),(525,1000294242054765342272159744029),(526,13691822212),(534,1071984270166843593),(537,113263121064070),(538,126457663250566),(547,6174449689),(548,8892371093802672767172),(550,628933387430315305480571625541),(552,14905541226988472623148),(559,2109618216711164516482955071258630),(560,1837526928123871308),(562,3468222088432792543236),(563,252569994591212206672040050694),(564,21761550277852453192908804),(565,119860593524899),(569,17114259615),(576,200118431785009),(586,69826572312649),(588,69825565777970),(596,126451958226985),(607,9445818464106941358281),(611,463926292258414633),(616,21103948867122305202515446313223618564),(637,995408781038035064),(641,121509860581496),(657,30226540033588447231918084),(670,222108194734179),(672,1010191112280866791583379947524),(675,1085488469965537433),(686,8855018186257331568670),(694,9408924972660920205478),(722,1000294242054783379212738240556),(724,57181383442509),(729,262470491963675848448988561414),(730,67793183668256112895965507194083221545),(734,1639371844329701452),(735,1639371844329504812),(736,1639370194458083372),(740,131957301805228),(747,13503584177088541540430),(748,13503521126143398363182),(749,13503584177088541343790),(750,13503584176538181550126),(758,1080995317645164718),(759,1144046262788145326),(760,1144045712428351662),(772,53882311630898),(773,37269451528177379639825180368474950196830201233412),(775,315267368756609028),(777,121508920295452),(785,140744803983421),(787,8892375589155761586312),(805,30830265024067379147112452),(820,213856219611140),(821,22016455572359345917094735391572655431249400332292),(822,216055242866692),(823,218254266122244),(824,109961632325660),(825,1751958533056086060),(826,222652312633348),(827,3318039),(828,224851335888900),(829,3837377660034230853670),(837,3318031),(838,15717068780756244143063044),(839,3252501),(840,633902378027513258656293904546),(841,1992383481144800231428),(843,833250047998459944),(849,3350817),(852,3350821),(853,3186983),(855,3252519),(857,3350823),(858,1769972931565568044),(859,1085488469965529241),(860,1783483730447679532),(861,631422265933463774096383000592),(862,1819512527466643500),(863,1842030525603495980),(866,1751958535203831884),(867,1769972933713313868),(868,1806001730732277836),(871,20490887633031430736557092595083486530333320037035417008226310),(872,1148501471487311896),(873,3350845),(874,3187007),(877,3350847),(878,8892371085556134215816),(880,262473514794756239832910438404),(881,3285317),(882,2576128485017606600862543424692230),(885,262474119257666047147497807878),(886,3318087),(888,1824016129241759820),(889,218259904036963),(890,1783483732595425356),(891,224307217989731),(892,1801509128435875898),(893,1837537925454839866),(895,3318097),(900,3318109),(903,756685010740740136),(905,1819523526945357882),(906,119860593524836),(907,900800198816596040),(908,4132561614353581309996),(913,2089338280267766676190562627928068),(914,5192893616969020655765086629281949),(915,140197933285395),(917,1143994578694602878),(918,1080944183911415920),(919,819735405523927094),(920,1035908187637710950),(921,981897982155882520),(922,80273342496820),(928,3984965149811403989012),(933,3984965149812410720297),(936,1801498678444589074),(942,1153054010523484333),(948,3837377668281373466665),(953,348485701918965791169567387300171285921856),(958,1153054011328929968),(964,1085494517279432839),(969,864760401983094814),(978,711649014467035166),(983,727940178934492589958258294790),(989,1153040265621504160),(991,132504910045341),(993,5192893616363044896739059303686297),(995,900786452974600233),(996,140203907670206),(998,3911137600985865814020),(1001,905310946544746641),(1002,66527366520839),(1004,21103948884455279510377755906578956364),(1005,1837528577726980174),(1007,6752269527285920596103),(1009,572019281996062790),(1014,109959283810345),(1019,3431333108283651366932),(1025,262461424171356899302904479748),(1030,900789199538929694),(1035,119860593524856),(1040,38387859393797552289415248),(1044,831929861542903520504553283625),(1049,1148524020133839001),(1053,3732416491816598016813702543351902),(1054,663629),(1055,32989040254996),(1056,4686017966014822866973),(1057,4722659245985703919645),(1058,80273342496888),(1059,4563836957),(1063,14905536718992476422194),(1074,292763115857453076),(1075,1080990362527146085),(1079,30225949715258441121996806),(1081,310765968152494085),(1083,174245675832687353339747211923330470821892),(1087,6912983113),(1088,8855473083358559150134),(1089,32989308690457),(1090,633902377843032299420513484957),(1091,172881056695165467609009314812748277792772),(1092,131401304367238),(1093,38689795678274731679162385),(1094,38387859393796452509343824),(1095,119307280253000),(1096,119305065267224),(1097,88518739623966),(1098,262470492037476321796196261893),(1099,833231906056503320),(1100,9445818455310043119817),(1101,4686022500403527557182),(1102,8892371085556134215833),(1103,544994935452770340),(1104,140200082071711),(1105,833250047998476328),(1106,833201119059836952),(1107,1044962120432017577),(1108,864792291981131801),(1109,977386682523910208),(1110,1144033612632408136),(1111,977367990826237982),(1112,4722938507098839326775),(1113,7121168378863580069916),(1114,454893802491289620),(1115,6825997952931338715164),(1116,6826006960130593456158),(1117,30239925592079),(1118,9445818454209255964825),(1119,977366891314610204),(1120,30240126828564),(1121,32039854985043497118449708),(1122,490941842843090993),(1123,77380661164109754017243289),(1124,140200685854862),(1125,8892303531561723437192),(1126,36574175502956329878167593),(1127,6198831174628346757150),(1128,833250047327371304),(1129,6825997952930667626524),(1130,631422266450292380783674204296),(1131,833250050884157480),(1132,833258850064728118),(1133,1153054009516851357),(1134,1080947481573662744),(1135,9408893424920318804130),(1136,88520954216500),(1137,1044936279962443912),(1138,576496489585696785),(1139,9445881502405485650073),(1140,126457259548724),(1141,42374010718411283306694617917121757320),(1142,127005942538409),(1143,633896029395852146902847185041),(1144,42374010715938123606370406758729515144),(1145,9445818460806795600041),(1146,72845197092194933510815880),(1147,9445602261634255134873),(1148,454896551270359060),(1149,7969898751338826858641),(1150,4095645585116200509448),(1151,594247792921777989046289989673),(1152,1010197762369048400416150708286),(1153,38085074455495893286748190),(1154,3800484172986658922532),(1155,1144046255405473857),(1156,34088551882790),(1157,1053946228331790493),(1158,3837386693623106936873),(1159,4169419053361002782758),(1160,571992890495377446),(1161,6174449693),(1162,69272856854558),(1163,109964048244800),(1164,6778749001),(1165,10469187605),(1166,8191210155471317229725),(1167,4899512372),(1168,13422338100),(1169,109963377156150),(1170,3837386668333064380454),(1171,1148538865956675741),(1172,4169419059958408093734),(1173,29140413874201),(1174,869298642534776860),(1175,576530577600528435),(1176,4021840617514677665836),(1177,238708374114467845),(1178,292763115253374996),(1179,8523260544995784310824),(1180,1630302),(1181,3726535066004918345748),(1182,55616491349484452054638660),(1183,576530579479601183),(1184,77380661380311127124476073),(1185,113260906135695),(1186,66498041211137073548263454),(1187,4722938507100114706526),(1188,9408915964908889538722),(1189,6778593300),(1190,139646030569503),(1192,8633945525139679756445),(1193,1148549312122060852),(1194,140754602672287),(1195,109964048203796),(1196,4464621031426456297513),(1197,1144046262788087982),(1198,1153043564894748765),(1199,2476785182869684565497495227869878096892608589544292565000),(1200,77077654945954450227044505),(1201,1153040265621610656),(1202,316946806270213574362648674313),(1203,5192893616363044919269152202686623),(1204,4899373076),(1205,38690312209626243457744913),(1206,5192893616363044919269153611989152),(1207,77378373727311667630825632),(1208,855787295844065437),(1209,53880163885106),(1210,127558851878983),(1211,66497856896837421320347796),(1212,77380661294718541928775838),(1213,77375717022305803995357225),(1214,1837535725022380082),(1215,3837283095438514528273),(1216,131949516365865),(1217,38387564029692099004989471),(1218,1824016129577287711),(1219,495453140528439334),(1220,455617247536205812599328923742),(1221,106115221610668),(1222,1080990362929848372),(1223,9408893421072028106914),(1224,30225949719762040749342724),(1225,139651399532613),(1226,8855121781692070961176),(1227,131953610063903),(1228,633896029395834128106962305183),(1229,1053948428361777314),(1230,633902377769191254640641196191),(1231,126456052301926),(1232,4464621008333893271569),(1233,131949516365876),(1234,1144046255204147305),(1235,1080963974248079414),(1236,1144024264971591785),(1237,900806795013726238),(1238,131954818097257),(1239,900819989153259574),(1240,109959283810356),(1241,38690090848700107722334225),(1242,32039965665482098369249286),(1243,1148550411634270377),(1244,262474420308376188456381071364),(1245,3837206524347902402568),(1246,468400752277233669),(1247,17114710238),(1248,869296994543140880),(1249,9408924967162623557777),(1250,9408924966059018231953),(1251,7584161833),(1252,876594),(1253,140750105714781),(1254,869299739899117598),(1255,981897982156210240),(1256,576530574983176239),(1257,88520953937936),(1258,941309501624598536),(1259,1144034165945630846),(1260,62871559003799854209179781),(1261,140202632290494),(1262,20937450534489512910662396465415168021),(1263,1012673340068401136490722476062),(1264,9445818455310042661016),(1265,1427420574925912203380277274337106486844506116),(1266,38690312209628994317639760),(1267,4722875449008145948743),(1268,576530579479470127),(1269,576530577600421935),(1270,495453140528414793),(1271,4462625347156689138193445266112528),(1272,3984965149810598518789),(1273,1639371844329504817),(1274,1153061707239055519),(1275,1153061708514517214),(1276,58830852235300),(1277,58034342988708213651144713),(1278,495453140528439369),(1279,468430992873758767),(1280,906210496616242610385313054766),(1281,172882219891470141118145841943729028612100),(1282,9445813935763470131348),(1283,1157525167309062198),(1284,468429892825489444),(1285,52839409295353319636297390390228926494),(1286,579421832443704358700487573558),(1287,33853944681723146380099628),(1288,70377267880030),(1289,572023679438299195),(1290,141295700803648),(1291,15053020595190753730629),(1292,47455983790164421701935204),(1293,5608048911729553473555),(1294,67077122334770),(1295,54429382639636),(1297,55617339958271835143880798),(1298,44531004028663239178086170507977293828),(1299,9371702663459204046949),(1300,58830852235332),(1302,140754603090127),(1303,12752183335),(1304,140202632290463),(1305,15053047628335000698926),(1306,14905446628855839596585),(1307,1085495069048758447),(1309,1080983771162443888),(1310,8560329690579020873862),(1311,1810452),(1312,17614360193288141120020833650325110788),(1313,52506615454187398789449212973820444700),(1314,28110071226967416943869958),(1315,9445705857071746121887),(1316,42540164188174139226991829797588697232),(1317,72846414577303799280713888),(1318,4415721794984571503772964364022609404156436508),(1319,1080956277666684968),(1320,21103948867119282851167507082258137116),(1321,4722938502151641219134),(1322,76771438552926975259410462),(1323,1153061707238989983),(1325,3911115110478942248964),(1326,9445818463007429697712),(1327,508966138433806372),(1328,9445818455309774561440),(1329,6376087572),(1330,38387859393796452509343792),(1332,77380661294717441678770335),(1333,140754602696863),(1334,13503584176538181550119),(1335,1085489570752233617),(1336,1148545463832142025),(1337,8191345279406211408032),(1338,32988906012701),(1340,77380144655275689680019609),(1341,7969898750789071044753),(1342,9445602261633180622897),(1343,9445732885817342550173),(1344,70124818773587398310961287),(1346,999920078052401305),(1347,9445818455310042996896),(1350,38689795687281930933903401),(1351,77380661380308926490812592),(1352,7969898751338826858631),(1353,127005875314841),(1354,8892375597402300121224),(1355,70126220762173494038659208),(1356,7969898764533436194951),(1357,1153043565162790993),(1358,72846414577303248115597465),(1360,7969898764534040232089),(1361,905324691513933977),(1362,14647174191377277050886),(1363,10884083451182356987920),(1364,77380661366799225509478562),(1367,224853684822022),(1368,1053962173599522951),(1369,707149264137011320),(1370,12027736547755672788998),(1371,311992930050048777951050612756),(1372,8892123361184792559752),(1373,12349530175),(1374,247726568686919684),(1375,9445818455309036028061),(1376,130618134431408136),(1377,6789163015433339699335),(1378,869295344739205279),(1379,4722875446807511818279),(1380,9445881504604442140832),(1382,2596428236965589722786455387488332),(1383,999917878492004372),(1384,38387305910391852656607276),(1386,30829305680793252013326340),(1387,44863351597381040143491275976083636230),(1388,7416352309540343185424),(1389,901254202360092743365554438185),(1391,30224768984008543076139012),(1392,262460819745340580137078677510),(1394,32039854985043494433767428),(1395,1000294241279817440843327152160),(1396,1220700),(1397,86871619592216),(1398,100066162573336),(1399,1148524020670595096),(1400,589330189420618157237992784041),(1401,247606143699950350403966746630),(1402,8523472969),(1403,3689794711241959579669),(1404,1918587497650908610564),(1406,35737685082141),(1407,262470492037462823640892489732),(1416,113263121064073),(1422,463904850171043881),(1423,3837386668332997222408),(1424,32039854985043496916893700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s799132,get4 s799132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s799132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb4340c2890b7d 0x1db4353c1f10e82 0x1a4c38f86cf0c9e 0x136402286790cde) (w 0x134c26a84750ee2 0x1cdc20b876c8e6f 0x134239bc4d51436 0x1cdc46084d183de)) (q (w 0x14c36e47378ee2 0x76c3b5876f0f5e 0x13340f88919113e 0x1db40f8854f0816) (w 0xe240e780db0cce 0x3c433686ad0a02 0x1d6413785b701c2 0xebc1ff47b781de))) (q (q (w 0xcbc085834f0eb6 0xe24280818d0f6e 0x3bc3ac81cf04de 0x1343af873701b6) (w 0x199c26c8045083e 0xaac47e4737800a 0xc5c35c83a70c82 0x1bdc27181eb0c36)) (q (w 0x21bc21185b30f5e 0x1b3c32786a71322 0x19bc26984d508ea 0x19b435686790e3e) (w 0x21b2367c4d9008a 0x28441a3864f1496 0x1ede00287d7103e 0x136402286cf0d25)))) (q (q (q (w 0x1f3c1a3896c8d9f 0x754002881b10ba 0xed41ff485b8cce 0xda440d87a9068e) (w 0x414195832903e2 0x1edc33386cf0632 0x251c10c46cf83aa 0x1ad442d86ad0c9e)) (q (w 0xc5c1b4827d054a 0xcb411e82390c2e 0x7bc20b80230656 0x136402287b70d9e) (w 0x1342367c4d503aa 0x1b3c18a88c11392 0x1b3e26d892289a3 0x7540938129068e))) (q (q (w 0x27cc32782c690b7 0x109c44f855708c2 0x14c3d7823d0472 0x23f638f841310b6) (w 0x133c3a586230ed1 0x199c0f888fd0c47 0x1f3c54e885c91fb 0x7544a7c0051036)) (q (w 0x11dc1b1888d12db 0x1b9420c845508de 0x2abc37380e101e2 0xe9c2e9863e9423) (w 0x25b432783a30d72 0x1edc47e866f03d6 0x3c433686ad03aa 0x11406d8aaf01c2))))) (q (q (q (q (w 0x108c3d743a789b2 0x193c43b4a1b8876 0x286c20c896d08aa 0x23f43738a110c2e) (w 0x19b435681d50f6e 0x36c55780e101e2 0x13da43bc4d9008a 0x155c53282c708f6)) (q (w 0x97416e82370432 0x25b432783a3149a 0x23f41d38877099e 0x7541e787b70d26) (w 0x1c2c33780ef01b6 0x3c433686ad155e 0x134407084d9008a 0xe9e06284688747))) (q (q (w 0x9f414387b7847a 0xe8430f8640850f 0x1234247828706f2 0x19bc3668ab506c6) (w 0x21dc207897a90ef 0xc540f88905064e 0x7ac143832691fb 0xe941d086b90142)) (q (w 0x11542378363163a 0x2abc37386e50832 0x384078866f0d12 0x18f2508c3151392) (w 0xe8430f82230c9e 0xc540f588868447 0xebc18384009443 0x1f3c3d485c90e9e)))) (q (q (q (w 0x21dc27b806508da 0x8dc19a820d1402 0x9e412e827d047a 0xc9c1b483790c56) (w 0x133c27882231442 0x6b44e488fd1422 0x1b341d1810b062a 0x1bbc38587290d42)) (q (w 0x3c40708aaf0cde 0x1cdc0ea84d101de 0x1364022804d0cce 0x1400f8003079e) (w 0x7e0f88a208007 0x824111c4f306f1 0x19cc35786cb0f5e 0xe8e15283130d72))) (q (q (w 0x1ae410486af0f5d 0xd5431e44d18472 0x1a4444245c98c3e 0x1f3c3c6885710ba) (w 0x248c348c00510c2 0x8ec15885fe8e6f 0x177c2b2487785a6 0x1af443b873691fb)) (q (w 0x13cc30d85c1062e 0x16cc21c853d09c6 0x21bc4c884370846 0x11d427881f103d6) (w 0x19e438f86750c9a 0x5740ac818a9403 0x1af41bc82af055a 0xfb432a85f7121e)))))) (q (q (q (q (q (w 0xc5c4c887410d4e 0xcac1968a1b0c32 0x1c7c36686ad1402 0x19e4337866d0cea) (w 0x134c26a84750d26 0x1ea20acc4d9008a 0x243e40d886108e6 0xc64082832b03e2)) (q (w 0x134436582229403 0xc4c15283db0ce6 0xcb411c823d062e 0x5640f780230656) (w 0x1364500804508ea 0x21620acc4d309aa 0x564111c5ab0e82 0x28d41cd83e282b3))) (q (q (w 0x186c18b831f0d72 0x108c2d9853d09c6 0x1a4c33786751322 0x11423a81ef03e2) (w 0x286c234823c8627 0x1ae43568a3511ca 0x1a4c337866d0cea 0x2b5c0874a21808a)) (q (w 0x1a2c33b845b09ca 0xb8c1e883d909a2 0x8e411e82a5146a 0xcb418b8a210046) (w 0x11d443283130656 0x285439b4313808a 0x170418b86b910ee 0x14f427184f30c36)))) (q (q (q (w 0x10dc21185b30872 0x19d443789910e3e 0x7c40f586790cde 0xf4623a84f103de) (w 0x13cc11b8209008d 0x16fc35c837905a6 0x286c4c8874107da 0x19b438f86cd0d5a)) (q (w 0x135423a86790cde 0xcb426c804509a6 0x11e19583170c32 0x8c11c83a30479) (w 0xcac1968317008e 0x135423a831307a2 0x56426c804509a6 0x1b8c2108418808f))) (q (q (w 0x13dc38187070d8a 0x12bc062415988ea 0x1ae11d85fd00d6 0x11a189c53d0c35) (w 0x13405182231402 0x6841f040478006 0x1ae411d839b08d2 0x88e33a866f146a)) (q (w 0x1554111839306c1 0x139430d8af70a7a 0x3c4070867509c6 0xc9419181eb03e2) (w 0x1934348881a8747 0xf4607784230caa 0x2172111c9b90445 0xfb63b688490a8e))))) (q (q (q (q (w 0x1dd426284db0a71 0xfb2268c75310a2 0xfb63b6878d0396 0xfb2345c1cb1179) (w 0x13c407781f107a2 0x138c37d46918caa 0x1b8e193861b06d6 0xfb21e8c4f107a1)) (q (w 0x13c407783d10caa 0x153c340876887a3 0x1c7c34883d11412 0x19542668045155e) (w 0x97e22c825e87a3 0x11142ee82350bfd 0x1bec23d847104c2 0x186c271865709ee))) (q (q (w 0x3bc210842315ee 0x133439c87290e16 0x28643c646818646 0xe2440a46918eda) (w 0xd1c0954a018f0a 0x209c45681d51433 0x4aa515c7791072 0x29361a38a3989b6)) (q (w 0x191455483b70f89 0x1f1446f4a59800a 0x195a532c005076e 0x299e06d86918d22) (w 0x29de557873901de 0x2a0e16e82d30d71 0xb42544c47b0b81 0x258441842d185b6)))) (q (q (q (w 0x1dc440f88750f22 0xf2216dc0050fae 0x7c42a787690b6e 0x13c426683d114ee) (w 0x1e321e4c0450c9a 0x193439b83d18a02 0x3bc21b84230caa 0x29de280878a8e6f)) (q (w 0x3bc39b83d107d9 0xfb632a83c9099e 0xc8451a828b0445 0x95a39bc675062e) (w 0x13aa545c37106d6 0xf843058a9d830e 0x11a410c81a1084e 0x16fc11e823704ba))) (q (q (w 0xc5c190854b146a 0x19d434986170c32 0x11433686ad0e3e 0x312305c1f113f2) (w 0x1ae42348ab5055e 0x8f411b8adb0122 0xf6c1ee837106d6 0x104c4fc860b064e)) (q (w 0x19541f681f1081e 0x2abc38f86ef01de 0x384022866f0d0a 0x13641e484cf01e2) (w 0x170443b86b887bb 0x1bd430d86210cae 0x10ec21c8af7081a 0xfb619181eb0842))))))) (q (q (q (q (q (q (w 0x114557873914cd 0x182e07783dd09b2 0xd4243bc1b115ad 0xd0c1a083b713f6) (w 0x1d9442d881494cf 0x2a7e0e5878690b7 0x92c1db8a670ece 0x8dc102823d009a)) (q (w 0x27ee4fd87668497 0xb4415284690471 0x195a533c66f0d72 0xf740228aaf0e72) (w 0x134001804709b2 0xd6c50e82189557 0x92c42d4a1d84c2 0x3bc556c23d00a6))) (q (q (w 0x133c2078a2b03e2 0x134001804701b6 0x2b4e23487ae9597 0x2b2c2fb82e714be) (w 0x182c0f8840f1556 0x1ab41e484cf07ba 0x38426c80450cda 0x11c001804d01e2)) (q (w 0xf840c381668793 0x61e1e4880682cf 0x62c404838f0f91 0x204c407848f084e) (w 0x3540018157136a 0x1ae20abc4d9008a 0x8ea1c9c3930736 0x62c04e82af08d2)))) (q (q (q (w 0xf841b681550d72 0xf763378393033a 0x28d417181331449 0x246420983dd07b6) (w 0x1a143a88157099e 0x19bc33a800b033a 0x9c0f68af90d26 0x35432a83c9009a)) (q (w 0x61c26c8045008e 0xb8c55c87448267 0x8e411b8053059a 0x177c2b782051286) (w 0x11cc29d8a2d1012 0x1d8c3ff880f0a9a 0xc02684cd1026 0x19541e4864d008e))) (q (q (w 0x4cc0c384d9083e 0xdd4045816682af 0x35411e83dd08d2 0x16d4569408b833a) (w 0x19b4356808b05c6 0x104c57c86930cf2 0x55c26789190052 0x1140c3813313f2)) (q (w 0x13432a80d509b2 0x22e1e480470006 0x4ce211843b03fd 0x20043b188e10415) (w 0x11c04583c902af 0x22ac224408b809a 0x1d9c41a882b105e 0x248444e880882cf))))) (q (q (q (q (w 0x1d8c0c3c40b101e 0x11c026815683ff 0x11c411a844482af 0xe8c1c984f707c6) (w 0x1c2c07781eb064a 0x862105c4cd155e 0x28d411b83e30736 0x1b8c10cc3170642)) (q (w 0x2bdc2118aaf0416 0x3bc557870b04be 0x176c02a83608417 0x28d40bd836300ab) (w 0xf9422a822f059e 0xe8c1c984f707c6 0x19bc0f58323064a 0x1ca406a80f10cea))) (q (q (w 0x114557870b04be 0x115413943a381de 0x186c19083ea84e7 0x8dc23485550342) (w 0xc5c1b043c9847a 0xb6451a839306d6 0x19bc27184e50792 0x28d412b44498cea)) (q (w 0x1cdc193837106d6 0x112427b847d08f6 0x9cc1b1825f0cea 0xe8c1c9819e84af) (w 0x82c12b81eb064a 0x19bc34980ef04be 0x1ab4557870b0cea 0x35402280f10cda)))) (q (q (q (w 0x10f45638928833f 0xdac12b85bf0d72 0x1da450487af06e2 0x7c4514874b121a) (w 0x1a4c07784cd033e 0x2abc38f870b0cde 0x114078866d0d5a 0x28d41f1419f81aa)) (q (w 0x186c2d983930c42 0x7ac19183251392 0x19bc57b840d1436 0x3c433686ad0cea) (w 0xb940bd80548417 0xf8c1f28261045e 0xc8c19283930446 0x15606a866f03d6))) (q (q (w 0x88e1b8836b1441 0xd8c02a8737064e 0x115422c847708f2 0x3c4349820b1322) (w 0x114557872901aa 0x86451a83c880ab 0x88c1938617062e 0x1540f8891913f2)) (q (w 0x19d4349819f099e 0x114078866d0d5a 0x19443b405581aa 0x9841ae8471088a) (w 0x138c37d835f09ee 0xabc0c5419f8e16 0xa9c0c5420b855a 0x86610582370552)))))) (q (q (q (q (q (w 0x86610c83ab15ad 0x6c410c84e50275 0xc5c19187af00ca 0x108c57b819f0c36) (w 0x1b6455784d90842 0x19bc35086990d12 0x3bc078866d0d5a 0x5fc15c419f899a)) (q (w 0x8ec234809d00d6 0x62a111c66d0cfe 0xb4415482a70362 0x1a8435c822304af) (w 0x88e33786850122 0x12bc12fc0c105d5 0xaa441485fa8553 0x5fc03582350553))) (q (q (w 0x88c130813506c2 0x139430d85550aa6 0x13dc2e0809109c6 0x19fc33786c30d0a) (w 0x11413983630cda 0xae40bf80c4826b 0x95c11d8469013a 0x1ae409d861b0aa6)) (q (w 0x1a8434c86fb1372 0x8ea04ec0450cde 0x6140bd8223874e 0x11430d83610aaa) (w 0x6c40be80c2855f 0x62c064809e82fb 0xd7c2ad823102fa 0x1a8434482af0c2a)))) (q (q (q (w 0x98402283630cde 0x11a42aa823a813f 0x6241ae80c50c36 0x180c2ed809f02fe) (w 0x27e130804506c6 0xd742ed82e710ed 0x98430d855b06be 0x5fc0bd83608193)) (q (w 0x6240c2836082f7 0x17ec175817b0182 0x8d406486150aa6 0x274130809f045e) (w 0x11f423d8471013b 0xc8c192813508ae 0x1ca438f870103d6 0x19bc36186a10d12))) (q (q (w 0x114385827306c6 0x299c11b409f81aa 0x16f414540c99372 0x2fc05c81358c02) (w 0x2cc05b81348173 0x11a42ab80b90316 0x862059c23d046e 0x2cc05bc2d10362)) (q (w 0xc84064825d0756 0x1a8434486d9062e 0x2ce1b182db0cde 0x2d416883550315) (w 0x15542348237017a 0x2cc193861b08be 0x19bc27b84e309ca 0x2ce139836305b6))))) (q (q (q (q (w 0x4ec06480b70515 0x1a2436c83170642 0xb6c33786a10d32 0x186c2aa8236816f) (w 0x2e61bc86fb04fa 0x2d605e80b50315 0x117c2aa8469046e 0xd6c1aa83590c36)) (q (w 0x2dc19380b9017b 0x2cc22b847d08f6 0x1a4c1398363013e 0x19bc366871f0e16) (w 0x27e16d804501aa 0x27a059c17d0415 0x3c43498aaf033e 0x136402a804501aa))) (q (q (w 0x2cc11d409f81de 0x13a431086b904ae 0x7ac19180910c36 0x2bdc2068a1b0b66) (w 0x1a4c077843b0872 0x1ab433786a10d0a 0x35402280f10cda 0xc8c192809c8167)) (q (w 0x1a84344872903d6 0x1141b1866f0d86 0x1b3405c409d81aa 0x2dc19380bd0cde) (w 0x11dc23c8363013a 0x264422a845708de 0x2abc04f84cf0166 0x35402280f10d26)))) (q (q (q (w 0x3bc26c805505b6 0x9841aa8876813b 0x13dc521806509ca 0x246402487af1412) (w 0x1a242108423081e 0x1960f886cd0d42 0x1334486827306c5 0x2abc38580f101de)) (q (w 0x216c168824a813f 0x7c43d7805308d2 0x27c26780db1456 0x1ab402a82db00ca) (w 0x19bc557870b0cda 0x27407780f10d26 0x35426c80450006 0x2ce045804d008e))) (q (q (w 0x227c064827f1559 0x133c06d8a2b03e2 0x15416d8065013e 0x2abc385866d0d5a) (w 0x3bc07886930cde 0x13640228003013a 0x22c026804701aa 0x2d423440b38166)) (q (w 0xd541ac867b0472 0x2cc18b8327143a 0x15404e81f100ca 0x19bc336870b0d5a) (w 0x3bc0788aaf0d26 0x11c06a8003009a 0x15604584d9008a 0xb8c1728471154d)))))))) (q (q (q (q (q (q (q (w 0x9c4de84450f5e 0x202c4da84650042 0x10842118133099e 0x28d41b683e480cb) (w 0x19d433783dd0726 0xdd41f5409d833a 0x6743a8809d05b2 0x35423286930016)) (q (w 0x23ea04ec4d9008a 0x20143a284db03a6 0x2744de82e30ec6 0x35406d804d00ca) (w 0x22c26c8045008e 0x17ec175404780aa 0x188430d40658182 0x11c02a81568117))) (q (q (w 0x16cc29e8608808f 0x134c26a81f108ea 0x108c18a89c91182 0x2424118844480ab) (w 0x13dc1c88471013b 0x2bdc30d84e30df6 0x1334385831503e2 0x8dc10386b88167)) (q (w 0xf6c1b8836b016b 0xae205bc315064e 0x28d41cb82071176 0x10342d98621000e) (w 0x2cc57b84cf0c36 0x108421185d700aa 0x19e439486751392 0x7ac0f8831515fa)))) (q (q (q (w 0x135423a89908173 0x83452040bd89a6 0x11541398522817f 0x2fc099c3630193) (w 0x7c40f580b9017a 0x272432a8afd016e 0x19e4385866f062a 0x4d60f88680816f)) (q (w 0x138c09dc35b0df5 0x186c4bd8af682af 0x133409a832702ae 0x1ae209ac64d062a) (w 0x186c103827d06b6 0x14f411c823d064e 0x133c48c843b07da 0x27242118055026a))) (q (q (w 0x1c7c33a866f062a 0x4d605b86790e72 0x5ee46081f10179 0x4a20bec1e10ecd) (w 0x5fe3bc88ad03aa 0x4a42008389117d 0x6dc3ad418583aa 0x143af8759069e)) (q (w 0x14cc28d892c8313 0x6142008403024a 0x1ce4348412583aa 0x14040be41858cf2) (w 0x7c40c2418b8f0e 0x5ec07780db016e 0x134083810d026a 0xd5c5418236830b))))) (q (q (q (q (w 0x67c1068132833f 0x1ce4385866f0cae 0x4ce18a89c90cf2 0x1e620cfc1db0ef5) (w 0x10040cf83bd03b6 0x6de280877a8363 0x6dc1de85010f31 0x6240ea84010362)) (q (w 0x186c29f85ff059a 0x62c1bc85f306b6 0x6261b4864d0cae 0x2ad4246848f050e) (w 0x27c48284cf06c6 0x6b40c283270266 0x4d40bd80db01de 0x1ce435086cd016e))) (q (q (w 0x13433c866f0dde 0x4340858107065e 0x7bc46040b7862a 0x15405e413381e2) (w 0x4d60998675116a 0x133c1f1843b1375 0x2e419280b305ca 0x4d407781330cf2)) (q (w 0x2d2059c107021a 0xc9c1b8836b146a 0x272405980b5862a 0x4cc33a866f062a) (w 0x2422059c107021a 0xd7404e40b98462 0x138c27b86fb08e2 0x276077870b099a)))) (q (q (q (w 0x81c48482a70475 0x10342308621000e 0x7ac04e84cf0876 0x10ec11e409d8842) (w 0x55c1bc84cf04fa 0xc5404e832706b6 0x285c267409d81de 0x2bdc04e861a82f7)) (q (w 0x27636683151392 0x11120c2c9650479 0x17740c282330902 0x290c2df826106ae) (w 0x1243a58a090512 0x2740f8840f1232 0x1c7c21084230166 0x19bc36686790e52))) (q (q (w 0x43409a80ef0266 0x1c2c064409d820e 0x24403540b38cf2 0x11f4238822280d7) (w 0x22ec15a806b0193 0x19bc34286790e02 0x1aa0c2c66d0cfe 0xd74064861b0aa6)) (q (w 0x27240c280070142 0x1a2434286790e02 0x834336867f0cde 0x244154406b86c6) (w 0x11f423880648193 0xd7430d85530192 0x249411a80070142 0x1c044e48a8900d6)))))) (q (q (q (q (q (w 0x1a2434286790e3e 0x6b41b1820d0d86 0x282032c66f0d42 0x154c2fd406b8566) (w 0x3041ae82eb0c36 0x88c4928235000e 0x2644237847708f2 0x2fc0d68065099e)) (q (w 0x1a8418a89c903d6 0x2c74035820d0d86 0x1a2407780b306c6 0xd5c53340658cde) (w 0x8dc193818584fa 0x2cc1b1820d00ca 0x19607783151392 0x17ec3db823304bd))) (q (q (w 0xd5c1ad861b0a7e 0xa1c048837904c2 0x6b4209848d091e 0x2d42678363156a) (w 0x7c404f8905064e 0x19d418a89c900ca 0x1a8434286790dde 0x3bc33786cd0d86)) (q (w 0x4cc05b8135013a 0x4340858107009a 0x1364001880700cb 0x28a44da409d808e) (w 0x27404fc40f1232 0x119408681070842 0x136403280a3009a 0x195a05bc0470006)))) (q (q (q (w 0x1e7a09ac2e305ce 0x6c6400881314d6 0xcc4275815507c1 0x55605f81a70c2e) (w 0x173c35c831b0115 0x11840aa86570117 0x16a423481ed136a 0x14ec58f82370b5a)) (q (w 0x19bc1b1820d05f6 0x1ae20f0c6790e72 0xc6c19883330572 0x134435d87628417) (w 0x13f40c387328433 0x107c10c818789f2 0x8d626c8427090a 0x8d4125c44d0ef1))) (q (q (w 0x69c26c8427083e 0xd741ad83e10336 0x43433c810b0df6 0xf8211ac45b020e) (w 0xcd40d386b906da 0x8f411b8469040e 0x82c11a861b0a86 0x123422e864d0cde)) (q (w 0x2dc04e81e1091e 0x133c32a8107021a 0x194051846513ba 0x11c026800309b2) (w 0xcd40d383e083c3 0xdd4120823708d2 0x43408381e103da 0x194051804d08ca))))) (q (q (q (q (w 0x2dc023800309b2 0x44c4fd41e1813a 0xc26c8065009a 0x5f2105c047099e) (w 0x194085804d06f6 0x5f6001804709b2 0x19408581e10361 0x1934023800309b2)) (q (w 0xd8c2ed82fa83c3 0x1d8a11ac6790e52 0x92c0c3821913a6 0x13642138485083e) (w 0xc6c19b822f0a9e 0x115422e89f3146a 0x19541eb82cf046a 0x19d426c80650216))) (q (q (w 0x27405b864d0e3e 0x19e439c81e1026a 0x11c083804d021a 0xd7430d40b78006) (w 0x8bc2a18135866e 0x44c4e741878636 0x136403284f909fa 0x202c0be8003008e)) (q (w 0x11c00184d900ca 0x42c05b81b08227 0x11c00184d900ca 0x27fc11a40b78c9a) (w 0x1984535417d86c6 0x27e210809e83c3 0x88c30b815309d5 0x12bc15a82b7066e)))) (q (q (q (w 0x83433c8701046a 0x66c045836305f6 0x11a40f681550416 0x2c7c39182370b5a) (w 0xd8c10682fb0a76 0x434232809f0cde 0x28c266804d020e 0xc02384d900ca)) (q (w 0x7fa045c09d0826 0x121c24684270c02 0x19405b841f0116 0x13402384d90006) (w 0x180450a81b08117 0x27744da8487091a 0x42c04584cf1452 0x28c232809d016e))) (q (q (w 0x43426c800300ca 0x22e0268047020e 0x17d435c8187113d 0xbec4ff82dd0b5a) (w 0x54e337836302fa 0xdb41f2815112bd 0xb9451a84690722 0x19e438f867505c6)) (q (w 0x54c242845d0226 0x27404f80b70826 0xc03280a308ca 0x11c083810d09b2) (w 0x1d8a045c08b009a 0x56c5738801128a 0x133c51484f102c2 0x2dc33a810b0116))))))) (q (q (q (q (q (q (w 0x28c232809d013e 0x43426c800300ca 0x22e0268047020e 0x204c3cf89c5101d) (w 0x12cc171837c813f 0x139436986ff06c2 0x283c462871f0e3a 0x11142fc827f0b7e)) (q (w 0x1d1205bc4cf0842 0x13c417182e5013e 0x19841de8124813f 0x27c0c588130f3e) (w 0x13c416680db0ec6 0x27c45048615016e 0xcd4199809d03e6 0x3b411c84cf040e))) (q (q (w 0x840148027137a 0x136403280a30116 0xc02680470216 0x20b44a7876c8007) (w 0x21ec0e487c2808f 0x1de43f28799104e 0x24d427b4065800a 0x1b2433c870703de)) (q (w 0x1434082810908c2 0x28d2045c859121e 0x298c045409d862e 0x22e26a84d308ea) (w 0x21743d4865913e9 0x242c315409f9036 0x26fc29a85e70c0a 0x21743c683d10396)))) (q (q (q (w 0x1432d876d0f9e 0x2de28087908147 0x44e20684250b65 0x49607785050145) (w 0x5463d389f51031 0x54e2308109155d 0x136c5304155881a 0x1434284815482fb)) (q (w 0xc092808a82ab 0x9ca045c861009a 0x1c641b9871d0e12 0x21941968a090b7e) (w 0x7c4269874114c6 0x61e280868a824b 0x61c0d8c1bf0ef5 0x54a0a8c15102fa))) (q (q (w 0x1d6a0a9c50d0a12 0x54c0a8876513ea 0x3bc282840f0826 0x208c4fa87b083db) (w 0x188c20981ed02a6 0x7c44fc85050cb6 0x19644fb87aa83db 0x82e01e823883ff)) (q (w 0x13400181ed0249 0x188c0c389928433 0x10c10542238cc6 0x21ec11187988417) (w 0x49407782190ef2 0x22e001804d0116 0xdcc57e809d07c5 0x1b24228870709ee))))) (q (q (q (q (w 0x11d442c809d8de2 0x86626984d510ca 0x110c192805b0965 0x1bf408980570416) (w 0x1bc436386e1155e 0x16e07080f108c2 0xf8c1f282e30355 0x88e0f5832508a2)) (q (w 0x8be331817d1091 0x8bc0d8c1cb0361 0x14040dc8a86845f 0x1d643ad876b0cc6) (w 0x16c2068235845e 0x29bc3a7423781de 0x25fc11a423993a6 0xc282804d0472))) (q (q (w 0x278211ac4cf09e2 0x1d6c33182398372 0xf3423882350eb2 0x216411b84cf09e2) (w 0x864077850f0a0a 0xc283850b0ca2 0x29ca11ac04d0116 0x28ec11bc85109b6)) (q (w 0x21b402d846d081a 0x16e07787950396 0x66414883c50615 0x12ec05480cf0196) (w 0x11144bf80530ea6 0x11b42388a3b046e 0x50c02d84cf079a 0x1ec428081cb02de)))) (q (q (q (w 0x1dd43ee88230f2a 0xf3c282823510da 0x86407780db0a1e 0xc283850b0ca2) (w 0x16e002804d0116 0x6662308a0903bd 0x82c07880e10cf2 0x16c0f8812513f2)) (q (w 0xc04585070a16 0x11c0ea882c80b7 0x19441c408b8eda 0x1a9c337871a80cb) (w 0xcac50484170632 0x4960f884d309aa 0x3bc50a81ed00c9 0x22c0f8820b024a))) (q (q (w 0x196026800300b6 0x194283850b0331 0x27e41058125155e 0x13402d808b03e2) (w 0x60c1f1405b8006 0x2741b988430a22 0x11d4363870d079a 0x134c26a8a6310ca)) (q (w 0x195417283f112b2 0x11bc23b860280cb 0x3c41f881550dc2 0x11ec0c9408b8a12) (w 0x22c267809d879a 0x22e07783f10a12 0x2761f884e10139 0x496172808b121d)))))) (q (q (q (q (q (w 0x11dc498837107c5 0xfc454686030c6e 0x88c105418385ca 0x118437886a3155e) (w 0x133c283818308de 0x3bc045809d024a 0x19544ac83f100ca 0x16c001804d05ca)) (q (w 0x22e1db89da80cb 0x1414430881b105a 0x60e2808532824b 0x64e32d86671071) (w 0x49603281250005 0x98c2d686d51415 0xf3438185b104ce 0x15c221419989ee))) (q (q (w 0x186c18c86790226 0x2b3431985cd0de6 0x7b625381df8822 0x6fc29985351156) (w 0x20c43d184610dea 0x141c28785050ece 0x7b445742198a16 0x11842828a850a6a)) (q (w 0x75428585070dea 0x79c4cd41ed8a1e 0xed41ff82bb0676 0x140ea834703da) (w 0x9444a80c283db 0x1cec4ca85d30046 0x10dc2628acd0dc2 0x14cc29a84dd094e)))) (q (q (q (w 0x14140f6875b038a 0x142c283850f0be6 0x17ec0ea8a9a83db 0x8d62d585ad0ee2) (w 0x136c25381df1031 0x1d940ea8a850a6a 0x8d423086f503da 0x142c28385050432)) (q (w 0x77c333882c83bf 0x134c26a84f108ea 0x193c0018065009a 0x2b420efc05b024a) (w 0x8ec30d82d30c3e 0x15c02181eb0646 0x280c2308aaf0416 0x3c428585070dc2))) (q (q (w 0x22ac539404381c2 0x11b420689cf1056 0x6fc41885050086 0x10220f6c50f0f46) (w 0x6d425280cd00e2 0x1d242e584bb0152 0xb3417389cf0bf6 0x274236847b08e2)) (q (w 0x4fc0f684cf0332 0x184c0df816f0286 0x1f1441887a30f0e 0x141c28785050ece) (w 0x1407780db0a16 0x2dc333823480e3 0x100c1da877a816f 0x754333834711ee))))) (q (q (q (q (w 0x6d626d8a84819b 0x3343c288190a02 0x11bc23b8603059a 0x143c2828043081a) (w 0x24c506404381de 0x5dc25d8143027e 0x1d1c333853502e2 0x3343d08a010f0a)) (q (w 0x27423682cd05ce 0x10c26784f10332 0x1c405b876d03aa 0x1340ef80db01de) (w 0x141c28780650a0a 0x49432780030a16 0x19e2021c00500b6 0x105c3ed805b8632))) (q (q (w 0x134c26a87410656 0x1434349406583e2 0xcac03284170632 0x1a4a032c1f109aa) (w 0x3c44fc841302a6 0x7c4105806501c2 0x282427084f680e3 0x1c2c03884cf016f)) (q (w 0x82c03280ef155e 0xc026804303e2 0x1c0c08386688087 0x14f2032c47509ee) (w 0x81c30d84910abe 0x1c37c805508c2 0x19d405e8679003e 0x4cc1b781070016)))) (q (q (q (w 0xca4531810d1392 0x134c26a8475062a 0x19ba003c8c103d6 0x1c032401f820e) (w 0x4cc26984d514c6 0x2e42214007821a 0x122c24480b30722 0x139c38885110df6)) (q (w 0x154328822280ab 0x7ac05f86f70c36 0x3bc4e4810b016a 0x1a743378675155e) (w 0x43400380e10cd2 0x1bea02ac133062a 0x157c37b861b06ba 0x186a032c3151212))) (q (q (w 0x8c437b83270276 0x2cc2218065041a 0x144424584890922 0x2182032c711062a) (w 0xe3c2e581930c92 0x14f41068b1d0abe 0x139c2a0861b15ee 0x1414032845b08ae)) (q (w 0x38433a8aaf01de 0x1c618a89c90216 0x221c1d0861f06c1 0x2e618a81eb064a) (w 0x83458e86370abd 0x9740508286817f 0x1bdc30d835b06f2 0x2e419380bf817e))))))))) (q (q (q (q (q (q (q (q (w 0x4e4230840d08de 0x1c450885070a16 0xc544e4810b035a 0x1b2c34e8aaf01de) (w 0x1a1c005869b0cd2 0x192038c0e10cda 0x38455780ef0216 0x135c21f80be80cb)) (q (w 0x6b409c80b9064e 0x9cc23880650a1e 0x1c426784e109ee 0x1c2c07789c900aa) (w 0x19a4365869d155e 0x19b4343800b0d36 0x4cc001800701c2 0x1340218315021a))) (q (q (w 0x1edc11980c8800f 0x195c25782870122 0x15633486c10d06 0x1b2c14381890bf5) (w 0x196334869d035a 0x2bbc0db81d5033d 0x19340bf8647077a 0xb9c11e85fd00a6)) (q (w 0x1542f980650962 0xcbc1038a6d0142 0xda418a81f1120a 0x62c209866d0d0e) (w 0x19a434e81ad081e 0x7c40c2867a80ab 0x186c29f805480e3 0x1c04282846109ce)))) (q (q (q (w 0x1c420987390e52 0x15618a89c9081e 0x30429f806505d5 0x1edc1ad82330c36) (w 0x1244143809106f2 0x81c02a84890926 0x104c08581ad00e2 0xc544e4832f081e)) (q (w 0x1ce407780db03e2 0x1b0434e8683155e 0x15607086690d96 0x154032c5070485) (w 0x272405b84cf0826 0x1c2c07781f1062a 0x19d433780b5155e 0x7c4460832701c2))) (q (q (w 0x4cc4e4810d000e 0xc0268043062a 0x20ac0e5817c800f 0x191a021c7670f0e) (w 0x14340874055876e 0x2abc00584610d2a 0x1102005c0e101e2 0x1dd202bc42500ae)) (q (w 0x198c407407193c2 0xb8c0d3841a8123 0x1c40340a18ca2 0x18cc2e68312816b) (w 0x1c3408485108173 0x15440040bf8d8e 0x1d1202ac8130ffe 0x6fc0be40c992fe))))) (q (q (q (q (w 0x3363bd87950f16 0x26d2092c1bf1471 0x197402a413381be 0xfa202ac8131002) (w 0x17ac4df413982ba 0x54e01084448277 0x56e0b0815b07c9 0x26fc2ef85e91475)) (q (w 0x1e7c0f0880082c3 0x61600283b082ff 0x22120c4c00504ed 0x14203418b800a) (w 0x67e00283ae8333 0x25420efc0051215 0x144b341e1800a 0x7b600288de83d7))) (q (q (w 0x2662105c00511dd 0x144cd4219800a 0x8c6002899c8447 0x2352119c005131d) (w 0x140084235800a 0x8de00282f08023 0x6a00bc005002d 0x140e0401b800a)) (q (w 0x8ee00282f28383 0xeea120c0051495 0x140eb4243800a 0x92e002896083af) (w 0xbb212bc0051551 0x14392425d800a 0x98e0028ab084bf 0x2bc20b7c00502dd)))) (q (q (q (w 0x1410e4267800a 0x2d611680b4800b 0xf34346847102a5 0x4d210ec0570266) (w 0xaac2ee41358636 0x2004518881284ef 0xc6c4b942878f3e 0xa2e06a86928513)) (q (w 0x1d6a153c9c30e89 0x1cd2154c1d5038a 0xb9430142ab8022 0xace419872e855f) (w 0x240c15bc1090cdd 0x14ec3d742cf8dea 0x4010802703e6 0x238415340f381e6))) (q (q (w 0x1abc07942a78ec6 0x10c41a40f38d1e 0xb4628280548087 0x1d8c3ff8a4d1241) (w 0xb4428788010552 0x8b402e80070006 0xb4e26784d301b6 0x1bd2143c505050d)) (q (w 0x104c143850d0a12 0x133c20b8107032a 0xc00382d3016a 0x142c5904195845a) (w 0x104c08381950a0e 0xc16984cf082e 0xb420cac0b5045a 0xa1e1168003000e)))))) (q (q (q (q (q (w 0xffc19d81e70445 0x199c1a383b50576 0xaa43b187ff0f3e 0x174143850f1002) (w 0xa1e1168003000e 0x76a168c13309a9 0x36c09987830712 0x25fc4b4850d054e)) (q (w 0x20140bf892100ae 0x2a1429a84db094e 0x1d8c0ea88130326 0x13c4001850500ba) (w 0x5fe1168007032a 0x83c2d481f30e45 0x7ce05a853b098e 0x8b4003817f1001))) (q (q (w 0x25a4083821c82ff 0x2a1426d88051242 0x141402e80070ec6 0xa1c0ca84e109e2) (w 0x8b4001817f0a16 0x5fe11680071002 0x1cba0cac6d10ef1 0x98c107c0110036)) (q (w 0x1e840df88e7148e 0x130c47f421d89b6 0x37c1674287894e 0xa1c29b81cb0f06) (w 0x142426d89bf0b96 0x2454402865b0a1a 0x17400387631026 0x246426980030a0a)))) (q (q (q (w 0x5fc2678413082e 0x1d8a153c0b5045a 0xb3e116805d000e 0x28439a80d301e5) (w 0x4a43a280770102 0x20140df84db14f6 0x1bd437882cf0f3e 0xa9c28785070a16)) (q (w 0x246426780db0826 0x174003800309a6 0x34e116817f016a 0x2022079c1090265) (w 0x20f429d88cd12a6 0x14ba153c5cb0b52 0x25a2143c4db050e 0x201449080570266))) (q (q (w 0x172c15383cd050e 0x245432d850d137e 0x17400387631026 0x13c40bf80b50a0a) (w 0x8b400180d309c2 0xe5409c83e280af 0x8b405a800305ca 0x32440241398ca2)) (q (w 0x244407818714de 0x104c41e847b055e 0x32627883cd0f06 0x203c0508a6f0e89) (w 0x32427a81390de2 0x19443b1879f037e 0x138402b850f0a16 0x17400380d309e2))))) (q (q (q (q (w 0x5fc05a80030a0a 0x42c4814057845a 0x12f425a89d68143 0x34e26d81828193) (w 0x4400d80170e61 0x4e627c84fd02c2 0x21ec0df866302f9 0x20120b0c7b510aa)) (q (w 0x1c1a6879f024a 0x246402b832f079e 0x134c16780b501b6 0x15c085822d02fe) (w 0x60e0858056824b 0x129c2e585df11fd 0x196c0df8535137e 0x1d8c409879f1012))) (q (q (w 0x13c427081f30306 0x1414003805d024a 0x15c116817f0006 0x105c2098b2080bb) (w 0xc2858507016a 0x15c116805d020e 0x2af40138a08824b 0x133c26a815b079a)) (q (w 0x142c3288399024a 0x5fc02b805d0a0e 0x2d411680070006 0x8b4003880a8007) (w 0x1343b040038006 0x16742b640078006 0x111c3b340578442 0x111c3bc405d9002)))) (q (q (q (w 0x543d240b59026 0x122c244843e824b 0x5fe0868aae82b7 0x2a520c1c9190e2d) (w 0x4b20f9c0890b42 0x14ba096c4db0112 0x16842618a95006e 0x73c0e2877a806f)) (q (w 0x6c00b82aa850f 0x101417a8184854f 0x79c15942ab87fe 0xabe00c800f002a) (w 0xace22a84570a21 0x1d8c06d829d1235 0xa743ac42cf8a0a 0x36c16780eb01de))) (q (q (w 0xffa167c4d30a0a 0xb4e3da89cd038a 0x1db416cc0eb100d 0xb761c0825c85b7) (w 0x6e008801b0e1d 0x14dc27c84b504c6 0x1fbc26d8a8512c6 0xb9e00181d51232)) (q (w 0x6160c2825d0805 0x197415583870702 0x54098818285d7 0x7541758019001e) (w 0xb9c269834b01b6 0x60e282865d059e 0x772173c1bd1165 0x743d28389077a))))))) (q (q (q (q (q (q (w 0xbac00c800f002a 0x761a5865d05ce 0xbaa173c0030fe1 0xb9c1a581d50f9e) (w 0x9720c1c2cf0306 0x23dc1ff817106ca 0x3bc3cc83890a02 0xd2c3f280db1026)) (q (w 0x972173c1d50326 0xbb620283ff075a 0xe04111825d12dd 0xb9c26942f185da) (w 0xc16781830ffa 0x76a02ec05d0307 0x14d431589bf0c0a 0x25e45328646859f))) (q (q (w 0xe0c1c581df14ae 0x1e1c30981cb059e 0x141406d880101de 0x23b42f642f38f8a) (w 0x14d4315849b0c0a 0x20e417984d285f7 0x1760c1819300ba 0x60e3ff80eb0ec9)) (q (w 0xbce3ad80eb0f3d 0x78a185c0830e99 0x9ec1f141e389b6 0x1af2189c32715e6) (w 0x240a18dc36b06e2 0x354337432181fe 0x2fe01486f5017e 0x232a198cae90259)))) (q (q (q (w 0x282199c4db0112 0x4c219ac50d0a12 0x1dec3c58337837e 0x7ce26d81f286ab) (w 0x29a201bc4db006d 0x3ac40743578796 0x3bc3b143598eea 0x11aa1adc91b0eb2)) (q (w 0x13740ef84b5097a 0x249c29981db0a6a 0xb24280865b0372 0x6e44f089bf0c8e) (w 0x1414209833505e6 0xd6c280865b01b6 0x2d40c184cf05b6 0x1b3c299435d89a6))) (q (q (w 0x1e140e5850106bf 0x14143ff80ef0cb6 0xdee1ae84d3099e 0x34e32d81cb01a5) (w 0x34c3f7437d9242 0x85409a86b881a7 0xee416b82e10a7e 0x122424883f10bf6)) (q (w 0xac42fe43958916 0x1ae41cb82d71212 0x150c193836b06e2 0x240c273861b0a7e) (w 0x8521cac315072a 0x4d424584910772 0x139c389890304c2 0xe5209ac6b10c36))))) (q (q (q (q (w 0x29dc16742618caa 0xc9c1b4865b03c6 0x246406981350a86 0x53c06d85050006) (w 0x19d40bf87110566 0x3842678029021a 0xc5408581cb09a6 0x77a09ac35d06f6)) (q (w 0x196c1cac2cf06ae 0x4d43e783d10f52 0x53c1be810b0396 0x134c26780db0a0a) (w 0x78a09ac37b06ba 0x104c19a879f037e 0xcd63f38921100e 0x246432d82610199))) (q (q (w 0x42c3c682b30d62 0x38438886750cde 0xcd40bf810d01de 0x36c2828003026a) (w 0x17426984cf0052 0x8c2066c37b06ba 0x9840b0413586ae 0x1ac433785051232)) (q (w 0x38426780290cea 0x42c159886109a6 0x204c0bf810d0e22 0x134c1ae80cd104e) (w 0x1ec2066c05d0006 0x3fc3b1416183fe 0xcbc130c91503ff 0x7b40ef875c8567)))) (q (q (q (w 0xd6407585010ebe 0xf1c15984d306b6 0x1d1219ac65b0c8e 0x77c1fd82cf039a) (w 0x196c28087bd0ec6 0x7344d0873a86b3 0x77c167835d8336 0xf1c1ac80eb0ebe)) (q (w 0x140432d8647071e 0xcd426980db06b6 0xd6649084ce866b 0xd641bdc5a114b9) (w 0x203c0f685c505f2 0x196c00187e70f7a 0x1e04096878a86fb 0x5541d1c1cb11a6))) (q (q (w 0x3bc06d832f0362 0x54448c809e874f 0x4c204fc65b0f62 0x5463fc88510692) (w 0x104c1dc84290015 0x177c0be884b0146 0x27c284815502a2 0x133c06d80ef074e)) (q (w 0x191c2e5837d09a6 0xc32d89f50c86 0x33419a8111065e 0x213a04fc50500ba) (w 0x14fc1b68985063a 0x17f41f3846f1262 0x1d1406f82e90c02 0x66c0e581d30f06)))))) (q (q (q (q (q (w 0x195426784d3066a 0x2454284850d013e 0xe3c4df85cb065e 0x196c32381ed04f2) (w 0x3343de850500ba 0x201420680be82a3 0x143428481510262 0xc3f3891511a2)) (q (w 0x14140668335065e 0x17426784d301b6 0x6400787a4817f 0x1f7c16781df02a3) (w 0x6c43ce877b036e 0x196c32383c708e6 0x74c4d0873c863b 0x1e021b6c19b0396))) (q (q (w 0x3c38b40d381a6 0xb3c0ef837d8032 0x1f7c0988a770f16 0x5541b680d30692) (w 0x191c1c783c7063a 0x133c05f80ef0cb6 0xcd404f84d301b6 0x33402e85050006)) (q (w 0x1fc09f872a80bb 0x5543da812702de 0x14043ef813110aa 0x36c07787990396) (w 0x204c1a484d3099e 0x1743fe87e5016a 0x1762828003019a 0x1c3a04fc8cf0f01)))) (q (q (q (w 0x14c409482630102 0x44387408189b6 0x40c3b14011802e 0xdfc1c28184816b) (w 0x232a05fc6610556 0x42c3cf40cd89b6 0xd5c3cf4155837e 0xb3a0c2c65b0216)) (q (w 0x282155c65b03be 0x56a050c4f509c2 0x20143c180a1123e 0x196c0aa853309b6) (w 0x2d402e84f10a0a 0xaac06d89688143 0x20140c280a106ff 0x196c0aa853309b6))) (q (q (w 0x1742788505016a 0xd1405f40a18f7a 0x174270832082ab 0x3dc10f8734830b) (w 0x248210fc34901ea 0x1f9c07984d5025a 0xc860e587830006 0x3cc4b4837b1009)) (q (w 0x1f9c40785c505f2 0x14ba079c65b0006 0xc8408e8601094e 0x1d14079865505d2) (w 0x14140e581d30f06 0x3ce286865b09e2 0xf1c4df81df05f5 0x4761a4865b0c8e))))) (q (q (q (q (w 0x135421f84250265 0x248408e878305f7 0x14d426d84a7100a 0xacc1a480f30a66) (w 0x143432385cb03da 0x15448a865b137e 0x1f9c3de80a10ffe 0x17427885050006)) (q (w 0xbbc17c818880ab 0x1354015801e8143 0x43418a817f0656 0x3ce1578242803f) (w 0xc64194836b156d 0x135420b853b0cde 0xace00e8786855f 0x230a190c2e90139))) (q (q (w 0xf9418b827b0736 0x3bc57e832d07d6 0x13521bdc19d06e6 0x144423a8711155e) (w 0x1c121c2c4e11206 0xe14139870b003e 0xe9e085801f821a 0xeae0dc81cf0f45)) (q (w 0xc5c061827d06f1 0xcb436986a3035e 0x94385811b0656 0x124c13980230056) (w 0x41c284d50912 0x15402e80eb0f9a 0x19cc10b82b8804b 0xf641e983710d56)))) (q (q (q (w 0x124438183170ab2 0x287c196848b0926 0xf3427b811b0656 0x11d4011802b0002) (w 0x3ac26a80250f9a 0x1742708003032a 0x73c0aa400180aa 0x1d7c3ac87650ece)) (q (w 0x1cec4d08774804b 0x18ac0cd81cd0b8a 0x7b406d81df0556 0x191c26a838f078e) (w 0x941e684750cb6 0x3fc3af87590eca 0x13c428280010a1a 0x6003805d09c2))) (q (q (w 0x2052012c1c50f41 0x1e4a0aac7a11462 0x20720aac1550116 0x19240ec85df08e6) (w 0x19342ae838f13c2 0xb54058884307c2 0x5941418803011e 0x19bc3428699027a)) (q (w 0xcb430c802b0ab2 0xdcc57e81a51106 0x40407e8155079e 0x1354481848b0922) (w 0x13842788505032a 0x13d402a80ef029e 0x1d9a0d7c05d0002 0xee20e6c7650116)))))))) (q (q (q (q (w 0x1db43b782af0852 0x172c32a877513ee 0x1bd432d89bf06f6 0x6bc28680ff039a) (w 0x141400080ef09ea 0x602a805d09c2 0x1fa43c280bf1029 0x92c3f541af8f82)) (q (w 0x6ba0e6c7b90f02 0x6be45187850396 0x20aa0ecc1d5153d 0x47210bc8ab1542) (w 0x76404587870f8a 0x141400181af039a 0x736000805d09e2 0xe8c4db89fd0f1d))) (q (q (w 0x36c4d080a30f2a 0x191c26a85cb071e 0xf3423a865b137e 0x1e143c0873d0a1a) (w 0x66c0e581d30362 0x44427085050006 0x10fc02083848147 0x2072020c15b088a)) (q (w 0x36c21182ab0276 0x206449184d5087e 0x14cc29a84db094e 0x13c428287c10cb6) (w 0x17400081cd0146 0x38e26d80e282b7 0x1354194841100b5 0x143423081090016)))) (q (q (q (w 0x3dc092811c80b7 0x11cc18e879d01ea 0x191c1e382aa824b 0x472125c7b90cb6) (w 0x26dc26542af86fa 0x47429a849b0fa2 0x1a4058865b137e 0x111433684230cfe)) (q (w 0x4c41578109087e 0x38412583490fbe 0x11d426a80db01e2 0x14341e6846d08e2) (w 0x1414001815b024a 0x28c08884e109e2 0x17402a8001039a 0x94417b84ca8163))) (q (q (w 0x7a43c7822113ee 0x111450489fd00a6 0xf3423684750f1a 0x136c45f84a70a1a) (w 0x1dec2e5849b03da 0x26fc32385330a6a 0x1dfc469865b08e6 0x28c05887850f02)) (w 0x13c42828003039a 0x28e000805d09c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,631395363865813796518007398454),(1,8121024553),(2,1040433780048076967),(3,92369178271848),(4,72544293924463971663061140),(5,2150170653798176376842518299582470),(6,270245118056210477),(8,8043708269822064345128),(9,10470203527),(11,119860593524871),(13,8043708269822064246824),(14,9408708765238954278940),(15,311992929939435855957996060700),(18,869294794445602846),(22,66498889919009148548358277),(23,972878685320454277),(24,8560118009301034123397),(25,972885833756647557),(27,633898146086006167327271461000),(32,20937491126550655666329570046873346078),(33,633892402581157479716994908184),(35,5903462561725198811160),(36,3837377671030152536105),(37,4462635249165255850931743397904516),(38,92367097757721),(39,1153061708514517151),(42,77073670124933020702728244),(43,9408924972108949676201),(45,17614197995914661580101726403356254232),(46,4649124500410815209564),(47,55530236583961),(50,1837538474069844044),(51,262473514794747229884674940932),(53,9961593115210722435078),(56,77379443800584883375308824),(57,454899300049461268),(61,7674552683927042113669),(64,36890539552946830690262018119471087656),(69,140202632290487),(72,17247895604),(78,316946806122639633869076561948),(79,6198831172421740118044),(80,1085469776657326242),(81,631387505663451305596749791260),(89,30226060400203943018283012),(90,10200997940),(91,105180383684155865194332188),(92,122106193763040056371306546),(94,3689673084911405285380),(95,77076142272400312816107677),(100,1144034166146932862),(102,8892235975916099149960),(105,77077212111490191798370332),(107,6612382481827327892586517643018246),(113,8191345271156719689873),(115,38690312209626795227201574),(121,77076142272408009263226934),(125,262474421636748946586841694212),(137,3911115107729827995666),(139,905324691513925785),(140,1416262034386462024636532474002288240335306756),(142,5172564160806291015281594799988889),(150,905324691513876628),(152,7416419872882147139732),(153,3911128621274670211078),(154,77380661294707545201705119),(156,9408839398219007787110),(157,140203236507823),(165,130857454854367),(166,4462669911486872350414054800638092),(168,89620801962014),(169,3837283095438514364421),(170,9408839345982675533854),(171,1837537925454864445),(172,262473514905490744721715462148),(175,9445732885813584396433),(176,9408839363578083196958),(179,490283500006225889232272490520),(183,4503239674595355770091976782979220),(186,67405731857672160349945996),(189,15053020596291070705737),(190,9445818455308767592601),(191,224853819301909),(192,172883549119458496580172857546069890211865),(193,100065759117333),(194,311997463817137342026823073817),(195,1153054009248161945),(196,102266259734690),(197,77380661357784329673261213),(198,8744747577974843482260),(201,17248010304),(202,684616416216989720),(204,9445705857621368021152),(207,869299742987010207),(215,77075736304361371148288028),(216,88520953937948),(218,999920077045768345),(219,121506638315548),(221,6789163014883583885457),(224,596757224049551356717799039121),(227,56631627423782),(232,855784545857093785),(235,869295895434510481),(236,88520954216476),(237,77380107883386930619195540),(238,77378373754336013704224921),(239,103915527094429),(240,869298643609600157),(241,905316444572688532),(245,633898145016036472503902929055),(246,1148522920622260386),(249,1085478024269602969),(250,77378373722804219242872991),(252,454892702778163205),(253,10773132750418941878276),(254,10773348923201055662084),(255,10200973343),(256,11275640964),(257,11544076420),(260,2150190460838805019490860472279079),(261,77378373745326614956466321),(263,8043708269823003770934),(265,10846928735012546469894),(266,10847144907794660253702),(267,58035228504517633724973120),(268,77378373727307819071586463),(270,5192928273848847518373649328816158),(271,6752269525636653162548),(273,106115557081250),(276,819750800968704134),(277,576530578674294843),(279,72845971675255858218123292),(280,77380661294708645384437919),(281,1148519072331563170),(282,77077913371508819166044296),(283,869296994543485073),(284,77380144785899869411975320),(285,1085473625552068770),(287,15089679871965743341574),(288,8892199939423438389408),(289,9408708773487305834656),(292,468430992672546863),(294,12282282047),(299,9445881514498435940514),(302,869296994543542434),(303,633898146602650137418580377757),(304,83571339870260),(305,119860794826887),(306,1153042465383112864),(307,71939646596761015184359593),(308,28715308972083972602535940),(311,15839273117),(313,191321265004572),(314,17531416866987303042596868),(315,13503584176538181550129),(323,106113676853276),(324,53880163885111),(325,1992383481145001558020),(333,65289669023569476798521479),(334,999905230685667476),(339,119860593524788),(340,106113676853272),(341,631416523535883659956295278740),(345,77075256702575182520500252),(347,218255138635780),(349,9445602261634725044384),(353,8191183131675536392351),(355,70377267904603),(357,8818543570815791923359),(359,633902377326460397368133263508),(360,3911128621277287522310),(361,633902074024950220046303936542),(364,6711091221),(365,10201366549),(366,869298643810984098),(371,76773910749933862602145813),(373,9408708773486366310560),(374,633883637721715641268915421344),(376,77378373727311667160957088),(377,86871619387413),(381,262474723831265327203175923741),(383,9445818460806795600017),(386,27447730180),(388,127006345191593),(389,7379458821942680289296),(390,4722938491703528972326),(391,359359448576938017874865097664651769987076),(392,1080969475564830864),(393,21269676334469964804654777294580236294),(397,14905446628856040955950),(400,2596428235756663880655476336328721),(408,905324691513876572),(409,1085478024403820697),(410,631416522170725499516159230017),(411,7416419872882080030868),(426,455613017328971942354569379868),(427,9445881505701805949087),(428,13422526516),(429,10470227989),(430,398664148596667518802010292248),(431,633892403614490448203130380342),(433,30830486416546749686530052),(438,48664909488173061086101532),(445,2596410899759451290597491264970781),(447,5172564160805958942361970922823732),(450,311992929939435868602379780102),(454,105565801275548),(457,14610298723676822274079),(458,5192928275058363458146157517316244),(467,38085074455497541010497564),(469,88521222651934),(486,3911128627875028762652),(488,14831878172),(495,4630937605),(505,3837386693623442481193),(508,38689795687281930933903377),(526,13691822212),(534,1071984270166843593),(537,113263121064070),(538,126457663250566),(547,6174449689),(552,14905541226988472623148),(560,1837526928123871308),(563,252569994591212206672040050694),(565,119860593524899),(569,17114259615),(586,69826572312649),(588,69825565777970),(596,126451958226985),(607,9445818464106941358281),(616,633897843780579608448899153936),(637,995408781038035064),(641,121509860581496),(670,222108194734179),(675,1085488469965537433),(686,8855018186257331568670),(694,9408924972660920205478),(722,1000294242054783379212738240556),(724,57181383442509),(735,1639371844329504812),(740,576530577600520251),(748,13503521126143398363182),(750,13503584176538181550126),(758,1080995317645164718),(759,1144046262788145326),(760,1144045712428351662),(775,315267368756609028),(777,121508920295452),(787,8892375589155761586312),(805,30830265024067379147112452),(820,213856219611140),(821,22016455572359345917094735391572655431249400332292),(822,216055242866692),(823,218254266122244),(824,109961632325660),(826,222652312633348),(827,3318039),(828,224851335888900),(829,3837377660034230853670),(841,1992383481144800231428),(843,833250047998459944),(852,3350821),(855,3252519),(857,3350823),(858,1769972931565568044),(859,1085488469965529241),(860,1783483730447679532),(862,1819512527466643500),(863,1842030525603495980),(866,1751958535203831884),(867,1769972933713313868),(868,1806001730732277836),(877,3350847),(878,8892371085556134215816),(880,262473514794756239832910438404),(882,2576128485017606600862543424692230),(885,262474119257666047147497807878),(886,3318087),(888,1824016129241759820),(890,1783483732595425356),(891,224307217989731),(893,1837537925454839866),(900,3318109),(903,756685010740740136),(906,119860593524836),(907,900800198816596040),(915,140197933285395),(918,1080944183911415920),(921,981897982155882520),(922,80273342496820),(928,3984965149811403989012),(933,3984965149812410720297),(948,3837377668281373466665),(953,348485701918965791169567387300171285921856),(958,1153054011328929968),(964,1085494517279432839),(969,864760401983094814),(989,1153040265621504160),(991,132504910045341),(995,900786452974600233),(996,140203907670206),(998,3911137600985865814020),(1001,905310946544746641),(1002,66527366520839),(1004,21103948884455279510377755906578956364),(1005,1837528577726980174),(1007,6752269527285920596103),(1009,572019281996062790),(1014,109959283810345),(1019,3431333108283651366932),(1030,900789199538929694),(1035,119860593524856),(1040,38387859393797552289415248),(1053,3732416491816598016813702543351902),(1055,32989040254996),(1056,4686017966014822866973),(1057,4722659245985703919645),(1058,80273342496888),(1059,4563836957),(1075,1080990362527146085),(1079,30225949715258441121996806),(1081,310765968152494085),(1087,6912983113),(1088,8855473083358559150134),(1092,131401304367238),(1093,38689795678274731679162385),(1094,38387859393796452509343824),(1095,119307280253000),(1096,119305065267224),(1097,88518739623966),(1099,833231906056503320),(1100,9445818455310043119817),(1101,4686022500403527557182),(1103,544994935452770340),(1104,140200082071711),(1105,833250047998476328),(1106,833201119059836952),(1107,1044962120432017577),(1108,864792291981131801),(1109,977386682523910208),(1110,1144033612632408136),(1111,977367990826237982),(1112,4722938507098839326775),(1114,454893802491289620),(1115,6825997952931338715164),(1116,6826006960130593456158),(1117,30239925592079),(1118,9445818454209255964825),(1120,30240126828564),(1121,32039854985043497118449708),(1123,77380661164109754017243289),(1124,140200685854862),(1128,833250047327371304),(1129,6825997952930667626524),(1131,833250050884157480),(1132,833258850064728118),(1133,1153054009516851357),(1134,1080947481573662744),(1136,88520954216500),(1137,1044936279962443912),(1138,576496489585696785),(1140,126457259548724),(1141,42374010718411283306694617917121757320),(1142,127005942538409),(1144,42374010715938123606370406758729515144),(1145,9445818460806795600041),(1146,72845197092194933510815880),(1147,9445602261634255134873),(1148,454896551270359060),(1149,7969898751338826858641),(1150,1148550411701772486),(1152,1010197762369048400416150708286),(1153,38085074455495893286748190),(1155,1144046255405473857),(1156,34088551882790),(1159,69275943878686),(1160,571992890495377446),(1161,6174449693),(1162,69272856854558),(1163,109964048244800),(1164,6778749001),(1165,10469187605),(1166,8191210155471317229725),(1168,13422338100),(1169,109963377156150),(1172,4169419059958408093734),(1173,29140413874201),(1175,576530577600528435),(1177,238708374114467845),(1178,292763115253374996),(1179,8523260544995784310824),(1180,1630302),(1181,3726535066004918345748),(1182,55616491349484452054638660),(1183,576530579479601183),(1184,77380661380311127124476073),(1187,4722938507100114706526),(1188,9408915964908889538722),(1189,6778593300),(1190,139646030569503),(1194,140754602672287),(1195,109964048203796),(1197,1144046262788087982),(1198,1153043564894748765),(1201,1153040265621610656),(1205,38690312209626243457744913),(1206,869278848239042614),(1208,855787295844065437),(1210,127558851878983),(1211,66497856896837421320347796),(1214,1837535725022380082),(1216,131949516365865),(1217,38387564029692099004989471),(1219,495453140528439334),(1220,455617247536205812599328923742),(1221,106115221610668),(1222,1080990362929848372),(1224,30225949719762040749342724),(1225,139651399532613),(1227,131953610063903),(1231,126456052301926),(1232,4464621008333893271569),(1233,131949516365876),(1234,1144046255204147305),(1235,1080963974248079414),(1236,1144024264971591785),(1237,900806795013726238),(1238,131954818097257),(1239,900819989153259574),(1240,109959283810356),(1241,38690090848700107722334225),(1247,17114710238),(1248,869296994543140880),(1251,7584161833),(1252,876594),(1253,140750105714781),(1254,869299739899117598),(1255,981897982156210240),(1256,576530574983176239),(1257,88520953937936),(1258,941309501624598536),(1259,1144034165945630846),(1260,62871559003799854209179781),(1263,1012673340068401136490722476062),(1264,9445818455310042661016),(1265,1427420574925912203380277274337106486844506116),(1266,38690312209628994317639760),(1267,4722875449008145948743),(1268,576530579479470127),(1269,576530577600421935),(1270,495453140528414793),(1271,4462625347156689138193445266112528),(1274,1153061707239055519),(1275,1153061708514517214),(1278,495453140528439369),(1279,468430992873758767),(1280,851280389426561052),(1282,9445813935763470131348),(1283,1157525167309062198),(1284,468429892825489444),(1289,572023679438299195),(1292,7969862735186661417108),(1297,55617339958271835143880798),(1299,9371702663459204046949),(1303,12752183335),(1305,15053047628335000698926),(1307,1085495069048758447),(1310,8560329690579020873862),(1311,1810452),(1314,28110071226967416943869958),(1315,9445705857071746121887),(1316,42540164188174139226991829797588697232),(1319,1080956277666684968),(1320,21103948867119282851167507082258137116),(1321,4722938502151641219134),(1322,76771438552926975259410462),(1324,9445881514498435940416),(1325,3911115110478942248964),(1326,9445818463007429697712),(1327,508966138433806372),(1334,13503584176538181550119),(1336,1148545463832142025),(1338,32988906012701),(1339,121509457231900),(1340,77380144655275689680019609),(1342,9445602261633180622897),(1343,9445732885817342550173),(1344,70124818773587398310961287),(1346,999920078052401305),(1349,144297005627672252234122056335389779705860),(1351,77380661380308926490812592),(1352,7969898751338826858631),(1353,127005875314841),(1355,70126220762173494038659208),(1356,7969898764533436194951),(1358,4501428942933745721375),(1360,7969898764534040232089),(1361,905324691513933977),(1362,14647174191377277050886),(1367,224853684822022),(1369,707149264137011320),(1370,12027736547755672788998),(1372,8892123361184792559752),(1373,12349530175),(1374,247726568686919684),(1375,9445818455309036028061),(1376,130618134431408136),(1377,6789163015433339699335),(1378,869295344739205279),(1380,9445881504604442140832),(1383,999917878492004372),(1384,38387305910391852656607276),(1386,30829305680793252013326340),(1388,7416352309540343185424),(1391,30224768984008543076139012),(1392,262460819745340580137078677510),(1394,32039854985043494433767428),(1397,86871619592216),(1398,100066162573336),(1399,1148524020670595096),(1401,247606143699950350403966746630),(1402,8523472969),(1404,1918587497650908610564),(1406,35737685082141),(1407,262470492037462823640892489732),(1416,113263121064073),(1422,463904850171043881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s799132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c25a8a930bd9 0x754455882b0a5e 0x496549882e8163 0x2c40adc43712ad) (w 0x196c3218647078e 0x141400187eb102a 0x28c02a80ef09e2 0x2c600081d500ba)) (q (w 0x1fbc3fc84db1131 0x14341bd805b0caa 0x1414001879d0cb6 0x5820e6c3730222) (w 0x191c2ac838f1342 0x274c32d848b0922 0x6fc0cd85051206 0x22401b812c82c3))) (q (q (w 0x1d1c3a687530692 0x230c1cd83e105aa 0x193432a86e100e6 0x584286837b00b6) (w 0x186418b802b039a 0xdcc4238afd065a 0x66c0df81d30162 0x44427084f10a0a)) (q (w 0x13d402a80ef0002 0x1e7201bc05d0146 0x2052058c7e908e6 0x1e4a0b0c7c105d6) (w 0x228c058816101e6 0x1fa404587ea8497 0x129c48b82fa855f 0x14cc29a84db1156)))) (q (q (q (w 0xabc0b0865b0116 0xc451824b0a1a 0x28c00084f10a0a 0x732045c03700ba) (w 0x73600187e908e6 0x1eaa125c65b06bd 0x122c248855911da 0xadc37a42af9206)) (q (w 0xd2445082af0a1a 0xc6401581cd0496 0x211c57e832d0c32 0x13d401b808b06e6) (w 0x141400080a301de 0x15402e84e109e2 0xc0400a88888003 0xef446380bf0c92))) (q (q (w 0x1e9c1a586611192 0xe9c02e40379056 0x7f2045c0550002 0x1bec352861b0a86) (w 0xddc08386790cd2 0xca426a802b06de 0xc5404580ef1182 0xc02a8001021a)) (q (w 0x622000c05d09c2 0x215202ac3c5077e 0xbb2045c8ad1542 0x28e1a281cf0712) (w 0x71405fc2dd03e9 0x64c07f87b505a6 0x1ff441c81cd868a 0x1de441387e50006))))) (q (q (q (q (w 0x105c43041cf8002 0x135400087cd03eb 0x2ec047424b81d6 0xe3c0b283e10506) (w 0x1a1434c8343027a 0x8c435866f0442 0xc5c08d832d0ab2 0x2bf40d283730c32)) (q (w 0x124408080fd0496 0x135423a81850916 0x73c40980eb01fe 0x1ff402e84e10ef2) (w 0x23e00088270006 0x64c05dc1d505e1 0x209c1a487e51072 0x22b444c8854830b))) (q (q (w 0xdec02d864d120e 0x1e6428684f506e6 0x14140df81cb0f6a 0x204c08884e109e2) (w 0xc3fe808f030a 0x14ca0e7c05d0002 0xdec02d864d115a 0x22a02dc4f506e6)) (q (w 0x295423884750082 0x92e413834909c2 0x22c23884751279 0x16c4138349079a) (w 0x138427885050496 0x23c0c288130222 0x17400080030ffa 0x264c020405b839e)))) (q (q (q (w 0x209c1a4808b086e 0x16c2868489039e 0xc3fe808f1026 0x21aa020c05d0002) (w 0x40c3bc405b91da 0x1ed2047c0410002 0x23c02081bf0216 0x120c04d41858002)) (q (w 0x136c23f84ca839f 0x14d4105862b03d6 0x64c1b4834b150a 0x2bf424283291072) (w 0x1ed400f838501de 0x204c08683150216 0x1f94020808f030a 0x17427880010ffa))) (q (q (w 0x2002000c0030a0a 0x8ca00fc7ff068a 0x1061db83fd05ea 0x3ea02ec9cd067d) (w 0x174454408f8056 0x105c07d882e80bb 0x616415882d0b3e 0x190a0f5c0f10515)) (q (w 0x82e21a849d093e 0x1fac3c081c90485 0x44445287b90fd2 0x92e2e2818a8487) (w 0x19e42a181570c35 0x147428f89ce82af 0xca40fc8156855f 0x92a0abc4d50656)))))) (q (q (q (q (q (w 0x28bc4c341f98cb2 0x95c3e485cb0fe6 0x19640fc87f103da 0xa54315424b8f72) (w 0x168417c85c504b6 0x3fc01242958cb2 0xae609f816e856f 0xb4e0f383410f81)) (q (w 0x3fc3d0851b0471 0x8e632f87650f0a 0x23f2130c0b504c1 0x23b447442dd8b3a) (w 0x23443ff821f025a 0x4fc39a421f8fce 0x49c0b7807f00ea 0xcc41ac42f78f7a))) (q (q (w 0xbee00187e711a2 0x6fc06d81e306b1 0xbec085879f09a6 0xbee13080030fce) (w 0xc0626185a10c21 0xb4214ac0890529 0xb4627984210226 0x14a425a85ed0c85)) (q (w 0xc76227844b0b3e 0x4bc198c4d50816 0x22409684db01b6 0x87c3c182d1100a) (w 0x8cc13584d9083e 0x23443f387bd0ffe 0x71c402421f8006 0xd0410282951012)))) (q (q (q (w 0x171417c88071282 0x8cc0848105043e 0x1f9c46887ff122a 0x13c432d87bd0006) (w 0x71e000826105f6 0x2014168837f0f05 0x14cc1ab84d909b6 0x4343cf851b037e)) (q (w 0x196c0e3810b020e 0x98417d84f10f7a 0xac05e41c78002 0x134c1958157043f) (w 0x7dc193426189aa 0x1af217dc371052b 0xfe2193caf306d6 0x3fc02e4359895a))) (q (q (w 0x205415b816080bb 0xe1c02042b78eca 0x8cc02e87670cc2 0x1e82020c2d3056e) (w 0x55428d87a3068a 0xc02088a501fe 0x9742004041800e 0x134a02ec1e10282)) (q (w 0x1d641ad826105a2 0x146c0cb835700ba 0x1d6c1548aef09b2 0x1d9c330810b020e) (w 0x40c18a810d0ebe 0x1c0e380010082 0x17ec17484b08083 0x19542fe891913ce))))) (q (q (q (q (w 0x95c3ba82db0b96 0x1ccc23685c70b86 0x1d7c19a85170a26 0x1dd202ec5b70cb6) (w 0x7e40c6839306ba 0x140432d818b04f2 0xd8435e41558ebe 0xb5c19283230726)) (q (w 0x19542fe854f05c2 0x1dd416d84e309ca 0x1ccc23685c309ee 0x191c2e585170a26) (w 0x13340aa81ed04ae 0x196c0c585b700ba 0x19bc380870b0a02 0xd6c0f5875f0cea))) (q (q (w 0x3bc0788aaf0306 0x11406d80eb01aa 0x71c020800109b2 0x8842ad876e80bb) (w 0x95c1a185cb040a 0x55630c875f03da 0x1af41c982d707c5 0x152c33a866f063e)) (q (w 0x1dd43b68655082e 0xc5c0aa827903f2 0x1d7c0c585b70c32 0x134c0ab876c83f3) (w 0x8842cf856c856f 0x109c32a876f0eea 0x19bc1c986f507ca 0x674196876b0056)))) (q (q (q (w 0x1d641b984f305a2 0xadc0aa81f904f2 0x1d940ca865b0e4e 0x1364022841f000e) (w 0x134c23a84f10002 0x71c020805d09aa 0x1d1c2db888a82ab 0x137425384c50c56)) (q (w 0x4d429985350716 0x8e40dc88230aba 0x146c32d87c10f0a 0x157442141358f42) (w 0x207403686dd05aa 0x3ec039867f0d7a 0x14c437866d0cea 0xcb440c811b0056))) (q (q (w 0x13cc16881a5062e 0xc09a8afd06e6 0x13c426c8045083e 0x135420584d308ea) (w 0x1eaa09ac0fd01fe 0x172c10282210ab6 0x18640f682570686 0xb5c2e785fc832b)) (q (w 0x105c1b186750d7a 0x15743d8890f13ce 0xc5c0ca85c504f2 0x16dc3cd84d504c2) (w 0x654207890e832b 0x11cc3bd879b0316 0x136402280070cb6 0x3fc26984f109aa))))))) (q (q (q (q (q (q (w 0x1740aa813501fa 0x65600081c70082 0x91c11086271095 0x15741c7833f0686) (w 0x1b416a884307c2 0x3ec039867f0d7a 0x14c437866d0cea 0xc5c196811b0056)) (q (w 0xdcc27982d1034a 0x3f409a819515fa 0x11d4205815501fe 0xc02e84d309aa) (w 0x1364022841f000e 0x17600081c70082 0x196c036c5010729 0x6e428d875f01b6))) (q (q (w 0x1d6c18a8afd0eb2 0x40c0e380410216 0xc5408382b700ba 0x1364022805d0206) (w 0x5a020c1c70002 0xa44056817709fe 0x50c2008189046e 0x192425181e10282)) (q (w 0xef44648357032e 0x1e743c086610a36 0xda02ec7b90fd6 0x7643c587a70a36) (w 0x2b6476882e806f 0x1e1c0c5818d0465 0x3cc32d86130f8a 0x4d60ec88a3035e)))) (q (q (q (w 0x146c309813b0555 0x743e287a3105e 0xdc21182b303b2 0x42c02e84d903c6) (w 0x36c07781d9026a 0x1040e380010006 0xedc17a8402803b 0x171c11940378cc2)) (q (w 0x145c28989cf0316 0x184c3e28787023a 0x6bc12180f30cb6 0x3ca02ec8a303b2) (w 0x228c3f587e903aa 0x9ac066833081e7 0x2240ea87c50466 0x167c47540cd89b6))) (q (q (w 0x3341058937046a 0x228c044812d0026 0x75440a81d30006 0x3cc0ea865b12ae) (w 0x56c10b40cd8006 0x5841698233006e 0x1740a780f3019a 0x2b7a01bc0031146)) (q (w 0x1354015828102ae 0x41c460832909a6 0x7401b8315021a 0x7602081c70006) (w 0xfac1f282df0725 0x136c47d40378342 0x1e043f787430396 0x72c0e9873c80bb))))) (q (q (q (q (w 0x30e06181aa819b 0x108c1a989490fe5 0xb5c170805d0d7a 0x19542e585fd05d2) (w 0x16dc0c687f904ae 0x14040e5818b0496 0x1ee43f487810cb6 0x1e3c02b879481e7)) (q (w 0x1e2c1c9842306da 0x1dfc119812d04f2 0x107c0e588d30f0a 0x239418d803680af) (w 0x142f5856e806f 0x76c1c181df0716 0x111423884b30be6 0x4d63e0811100d2))) (q (q (w 0xdc32a82dd1045 0x206c4918919026a 0x14042118421103a 0xc3c288190cb6) (w 0x19d407780db083e 0x19fc55787010cde 0x4d607080f10cda 0x196c280818d0315)) (q (w 0x108c476878e8277 0xb4c119813b0f16 0x15c0f181350692 0x36c001828b01e6) (w 0x3c4337867501de 0x15e08880e1008a 0x1b632d851b00d9 0x3ce3dc879d0f02)))) (q (q (q (w 0x177453683971211 0x177c17c860c826b 0x1f2c15541558b3a 0x196c3d3851b06ae) (w 0xd943e441618a02 0x77c0c4817103b6 0x1af41c88908832b 0x17140ed4197842a)) (q (w 0xa8c0ef81950c56 0x1eac3d482fb032e 0x140432d831500da 0xf941ac81aa832b) (w 0xda4396838f0caa 0x146c16789f70c8e 0x3c00a81510fa2 0x108409a81950032))) (q (q (w 0x196c28081610846 0x1a7c55787290cea 0x114078866d0d5a 0x3cc0f180e10222) (w 0x42c0d880db0006 0x400e84d900ae 0x58602081c701de 0x65c0d582a507d1)) (q (w 0x9e432a83591212 0x25541188795071e 0xd5c3c7813513ee 0x196c28d84230842) (w 0x5843bf877b0f16 0x42c0d880f303c6 0x1ca434f86ad00ae 0x3c4557866d0cea)))))) (q (q (q (q (q (w 0xc06d80e101de 0x426c80450222 0x15e0e38041003a 0x123c35e82d5018d) (w 0x1bd4039806f090e 0x19d433780bd0cfe 0xc5c196802b0cda 0x2bf41b984f305a2)) (q (w 0x2c43c08743020a 0x13542698475008a 0x1e540f98670818f 0x234c3c28abb06da) (w 0x72c26a840b0006 0x1d4c0f9874c81e7 0xf941f0865505aa 0x2f403986bd0726))) (q (q (w 0x44c01586750cde 0xc6418b832d148a 0x3cc57e837309e6 0x66c0e581d3018e) (w 0x134c02281110006 0x6a079c4d50816 0x136c4b1801b802e 0x196c06987ef0a2e)) (q (w 0x180c390827681a7 0x104421c866d0bf6 0xf3426f80d30846 0x1fe42db865513ce) (w 0x1143c0824b0316 0x1354269847509e2 0xc32d87b900ae 0x10400e800109b2)))) (q (q (q (w 0x131426d844a81a7 0xb4406387ef010a 0x414069814f033a 0x44400187e90162) (w 0x102c2698045083e 0x136402b80f309aa 0x71c020801d0002 0x144c1a4821c8163)) (q (w 0x136c29987bb025e 0xda432d880d0112 0x31e2788111148a 0x144c1a48017041d) (w 0x2b24299812f12c6 0x5e32d808909b6 0xa7c28980f50299 0x62c08e813b0716))) (q (q (w 0x31c0bc833f0782 0xb4c119865b09aa 0x13c400b88190692 0x13c400b878b09a6) (w 0x23b442b40c789a6 0x103c491834901a7 0x11406384370846 0x23b442540c789aa)) (q (w 0x1bd440c84270692 0x44c015866f002e 0xdcc2798319065a 0x3cc05880c715fa) (w 0x10400084d9008a 0x1354269847509e2 0x5e0e3801d00ae 0x106015837115bd))))) (q (q (q (q (w 0x41c460832902ae 0x134c26a8017062a 0x7426c804500ae 0x5e0008003038e) (w 0x209a00ec3ad0311 0x1ff43bc8103039a 0x5c41c87e50006 0x2c600b881280af)) (q (w 0x88a063c41715c9 0x103c56f40f38576 0xca426a802b0502 0xc5408681071182) (w 0x64c17382f1104e 0xd2c05881d50116 0xc3fe883900ae 0x3ea02bc0170fca))) (q (q (w 0x46c23a84f30046 0x1e6407284d509a6 0x1802097c19b0372 0x12c444f85bf0b9e) (w 0xfa41f181a9063e 0x1cc35e89ff0492 0x2f433a87010e3e 0x111c26a8475060a)) (q (w 0x3ac13083170c32 0x109c058810101fa 0x15c00b877909b2 0x10dc4c9414d8002) (w 0x146446d89d682af 0x241c151853503be 0x53403986bd0c9a 0x3240fa80bd0cea)))) (q (q (q (w 0x1f943cc83cd09be 0xc5c42a847509e2 0x3ac26a815704c2 0x4bc26c842701fa) (w 0x3fc3da80b1088e 0x5c3bc80570202 0x23c19640c98002 0x404064837309e6)) (q (w 0x135422384750002 0x5c3bc80b101d6 0x12142f7408f80ae 0xf1420b83630cd6) (w 0x167c1a188610ad2 0x2154047886b0442 0x135423a840b02ae 0x107c05880eb088e))) (q (q (w 0x40407e87b509b2 0x1de4081882701fe 0x5c00187fd0002 0x78c3fe408f80ae) (w 0x1ed40d980db0006 0x3bc3cc808f0216 0xfa2058c0171026 0xbec0cb839705ae)) (q (w 0x1184271861b0a7a 0x6ac03484450956 0x622064c31506b2 0xa8c097c1df12ee) (w 0x218417d8197029b 0x1ff4331825f0b8a 0x140443583150fca 0x21ec48380c882c3)))))))) (q (q (q (q (q (q (q (w 0x4d44c984cf02c2 0x2c442a84230842 0xc08587b50366 0x1e6406d808f0222) (w 0x2abc394867501de 0x19b4356869f0cfe 0x15c26c804501e2 0x5c40980e10002)) (q (w 0x2154211805a8163 0x2c44138349025a 0x23c00187fd01b6 0x16e000801709b2) (w 0x1d5c058c2e91085 0x74c43d89070f32 0x22c199819b0396 0xc3fe88270692))) (q (q (w 0x204c26c841f011e 0x5c42a800100ae 0xc54083826080af 0x204c26c804500ae) (w 0x55c02d8001002e 0x600b805b09aa 0xbb200bc0030fcd 0x31c3b64057817e)) (q (w 0x22e33380a280b7 0x15e33381c500ad 0x1ffc02b80ff0f3d 0x20043b18103003e) (w 0x5ea00fc0170f7a 0x3b406f81330cf2 0x101417a819e811f 0x97410c40a383ba)))) (q (q (q (w 0x28c05fc3870702 0x72064c6670147 0x42c3ff401d8766 0x199c3cf82f101bf) (w 0x37c3cf40ed8192 0x200447080ec81bf 0x5c00f86970f7a 0xac410a40178006)) (q (w 0x3b626d8a98803f 0x1102099c4db1521 0x8620884d50042 0x4d60df85010571) (w 0x54a0abc41115fd 0x10ac2ec84d50956 0x19b43768729082a 0x1ab435886b30d8e))) (q (q (w 0x12342ab82b1042a 0x41c31f830d0c3a 0x11400183991162 0x54e000865109b2) (w 0x58606e80e90cf1 0x20620bcc1a510e5 0x6415c417b8262 0xf422041938e2e)) (q (w 0x1540e84195884a 0x13540478abc832f 0x43408381570042 0x6be23884448357) (w 0xe7431a8213130d 0x7365518818838f 0x16a20e8c6f70931 0x71c27541dd8a76))))) (q (q (q (q (w 0xdd4187864a838f 0x19fc06b84f701f6 0x46434986ef0e16 0x194433c866d04ea) (w 0x78626c80451426 0x109c4a3861d0799 0x1f9c46882f683eb 0x201c0fd80b683f3)) (q (w 0x1a94048809d05c2 0x58429986690e16 0x1d8c26e80dd01d2 0x23c3c181b903f2) (w 0x14140018437032a 0x143c3cf850b0a0e 0x133c27884d501b6 0x23e00080170ca2))) (q (q (w 0x203a05bc8d1066d 0x80a048c09113c2 0x9544ec80d1052e 0x8842cf8087098a) (w 0xb34174898d0e8a 0x2442f9809d0bf6 0x6e41e6847b08e2 0x2dc3b1835b01ca)) (q (w 0x36c278808f100a 0x5c32884d5099e 0x14143ff80030fce 0x143c3cf850b0a0e) (w 0x2a8c490408f8002 0x143c3cf88d1037e 0x23c00187e70002 0x9a42098806813b)))) (q (q (q (w 0x23c00085070052 0x9a205bc09d0ec6 0x134c23a83cd02f2 0x23c04e8763016e) (w 0x400b85070a16 0xe3c30a889a811f 0x201c013833b0a9a 0xb444748af90442)) (q (w 0x1143ff87e7086e 0x135406a84cf09b2 0x4440008017011e 0x2012013c00311a2) (w 0x1f9c4688027025a 0x9e26a80db0006 0x296c16385cb0add 0x111447484710442))) (q (q (w 0x27626c841f086e 0x2de28a8519054d 0x11c405b888d0121 0x35c07d846d08f6) (w 0x6e4139809d06c6 0x1e7c13a86ef0e16 0x3a4072811502c2 0x9c3b1835b01fe)) (q (w 0x135426780d509e2 0x284c3ff80030fce 0x194404784d9008a 0x4b2013c001002e) (w 0x27600187e701b6 0x20ec16384a70fb1 0x136c407898d0896 0x23b440480890666)))))) (q (q (q (q (q (w 0x109c04e84d308ea 0x107c46888ed1012 0x194426c89210816 0x1f9c3ff8001002e) (w 0x27604780270006 0x248421b83df03c1 0x11d426680fd01fe 0xd8c0e3846081a3)) (q (w 0x202206ac66d0d5a 0xe3c06a84270612 0x4dc0b084131202 0x114014866f0d32) (w 0x10dc06884d301ca 0x1f9c3ff84d91242 0x3f407f8003004e 0x23c509809d0ec6))) (q (q (w 0x35600080170ca2 0x11dc05b89e50121 0x10641b1846d08de 0x6e437380d50166) (w 0xd6c07281610a02 0x1e7c06884d30052 0x2743b180ff01fa 0x1140138921086e)) (q (w 0x5c328808f09b2 0x13da013c0030002 0x1d1438389a1034e 0x130c26286c9101e) (w 0x134c26a8acf08ea 0x136c0df81e301b6 0x40c0d58763100a 0x1414283850b09ae)))) (q (q (q (w 0xe6408581530f3e 0xc00b87e7004e 0x7ac26a40178002 0x10fa013c017032a) (w 0xc843ba4029894e 0x1a433386630ece 0x11c433f8533088a 0xbcc005866d0372)) (q (w 0x38407780f106b6 0xc0ca84d501d6 0x141c2878505002e 0x10dc26e84f10002) (w 0xbcc0dc8070811f 0x1354048c0eb06b6 0x23c04ec64d0c9e 0x42878505002e))) (q (q (w 0x32440a408f89e2 0x44401340b39146 0x133c000850f011e 0x49c03f8192804f) (w 0xd2409883550f4e 0x36c07781b10fbe 0x2de0f38ac4811f 0x1352068c21700ae)) (q (w 0x143c2828017011e 0x356000802709e2 0x36c07781b1024d 0x35606a84ce81bb) (w 0x3ac3ba86630121 0x8842cf856681d3 0x17ec2e585cd0ede 0xf3423d847101d2))))) (q (q (q (q (w 0x135407580ef0ed6 0x141c2878505002e 0x3ee27880010a16 0x3ea08ac0570ecd) (w 0x143c2828017013a 0x13c406a80270002 0xc84451409d899e 0x135406d80ef02f6)) (q (w 0x1d1c261864d1046 0x13c407185310a66 0x133c40c84db0a0a 0x60c26a40d5837e) (w 0x2743d080d501f7 0x143c00b8003004e 0x12e429a40278002 0x26cc3fc409d8cc6))) (q (q (w 0x228c3288011013a 0x11140298069024e 0x1f6c23684710cfe 0x654557800b0cda) (w 0x5bc0a180810fde 0x3c427887810572 0x133c06d80e101de 0x1c3ce81bf09aa)) (q (w 0xc013804d0f72 0x141c2878505002e 0x622013c0010a16 0x12ca06ac055123a) (w 0x69c31b84430bfa 0xa0c0b283e3007a 0x44c09e828504f6 0xc6418b81fd02ae)))) (q (q (q (w 0x19441b98afd065a 0x133428780170006 0x1b2434d86c70dfa 0x141c23a84610d52) (w 0x103c20880010a16 0x245c3e78056826f 0x11d420783cd026e 0x9c000850b0a0e)) (q (w 0x4f61a481bf1546 0x1b8433787d51095 0xcb418c802b11da 0x133400b837315fa) (w 0xf3406884750dea 0xd240df8aa3027a 0x141c013850b08ea 0x199c17840d18002))) (q (q (w 0x4dc3d1813d83aa 0x142c1e6879b0692 0x4287850708ea 0x2b444f483e282c3) (w 0x1b840b2c07308a2 0xcb430b83170056 0x1e8c327837315fa 0x22bc0f98a850f62)) (q (w 0x3441e681610f4e 0x13c426684750de2 0x141c2878505002e 0x9c20580010a16) (w 0x6fc331853481a3 0x4d439641618a02 0x6fc3ef81610fba 0x1d3a0b0c07f0f1a))))))) (q (q (q (q (q (q (w 0x110c2538161095a 0x3740dd811300a6 0x134c06d80e101de 0x5862078349002e) (w 0x5820bcc055067d 0x9c068850f0a0a 0x23a0b0c0010a0e 0x58426980ef14ee)) (q (w 0x141400b81bf1546 0x3441a480010a1e 0x14d433187b0811f 0x110c39f84a7095a) (w 0x44c0db80530106 0x134c07080ef01ba 0x6c409887a7002e 0x23c26980db01de))) (q (q (w 0x143c282801701a2 0xd2401380010a0e 0x1d1c0d380b0811f 0x20640f980e31046) (w 0x141400b8651026e 0x143c3d081bf0816 0x142c1e684f1011e 0x4013850708ea)) (q (w 0x6fc3e080b28163 0x34621b89228167 0x20620b0c08f004e 0x134c06d816103c6) (w 0x1e840df80b30162 0x42878003011e 0xac0b28418811f 0x2bf41968617062e)))) (q (q (q (w 0x5c328813706e6 0x1b1436f86f1099a 0x4283850b08ea 0x2ce3af81148163) (w 0x8c01587f71265 0x11842668017060a 0x4285850708ea 0x1d6c45280b28047)) (q (w 0x11d41e680b10046 0x142c283850f0006 0x45604780270002 0x1374298803d13a9) (w 0xb6a09bc4370226 0xf1416541618826 0x167c453856712b6 0x1dac3ea876f0442))) (q (q (w 0x18b400581370dc2 0x384013850b0a0e 0x17cc3ad81b901e2 0x134c1ad850101d2) (w 0x143c0478115088e 0x58400b85050002 0x23c013811509a6 0x3a623a83cc8017)) (q (w 0x2c3b284470046 0x142c2838017011e 0xffa005c0270002 0xb0c1da86670446) (w 0x6fc3dc88a30fd6 0x2c41e640238fd2 0x4285850708ea 0x29c0ef8176811f))))) (q (q (q (q (w 0x12b43a1807b0126 0x129c29a86630ff2 0xec387803d0886 0x2043f781570226) (w 0x140409a816f0286 0x36c07080ef0f02 0x6fc011808f09a6 0x2c3dc80070f3a)) (q (w 0x143c283850b004e 0x5c00080030a0a 0x75419f81cc8017 0x49c222830a8047) (w 0x240403480cd08e2 0x4b4088839f006e 0x1e3c045882e804f 0x20aa01dc22103ce))) (q (q (w 0xcec01d84230046 0x25b2011c349071e 0x1114215882b0b9a 0x240430a84710b52) (w 0x14c011863f0c7a 0x9cc01381d9024e 0x19e433f86e90e06 0x19b433486750cde)) (q (w 0x3c4022812d0516 0x136406d80e101de 0x5c000800309aa 0x8e1a481110016) (w 0x1f14417825f1069 0x193c328864d0f0e 0x1ee47687d0807b 0x1ec05d86510249)))) (q (q (q (w 0x20632683490846 0x2a8c10b87cb05e1 0xccc41a40938692 0x20404981d51056) (w 0x194432784d9083e 0x401180818c9a 0x63404d40238016 0x280413781770906)) (q (w 0x9c03f8083102a 0x1e140e584f1024e 0x240403481ae804f 0x228c1cf8037014f) (w 0x19fc0f18819004e 0x19d433786790396 0x11434987850cda 0x36c07080ef01e2))) (q (q (w 0x400184d509b2 0x8c088800b002e 0x20742ce8568804f 0xb2426c841f0846) (w 0x100c40c82230582 0x7541818547080a 0x193c45288151046 0xc013864d0ca2)) (q (w 0x444278800b0002 0xc9a011c0230f82 0xc4c21583710baa 0x1a423885a9088a) (w 0x185c30a863f1202 0x9cc49f839f006e 0x19fc37487030ece 0x19d433786790116)))))) (q (q (q (q (q (w 0x1d7c349866d0cd2 0x3bc078835b008a 0x135426c80eb01c2 0x2c00b80010006) (w 0x22c3b340278046 0x2c6075835b0ebe 0x4013865109aa 0x8c07d8023002e)) (q (w 0xc6435f897c8047 0x1874522869306e2 0x29440ac839f073a 0x1044509804508ea) (w 0x2912013c423081e 0x35a066c84106e6 0x1bb4378810f0632 0x212c22884270cee))) (q (q (w 0x29141108aa306e2 0xe3c1cf833b0362 0x11d40668a51004e 0x136402283490222) (w 0xec30e8a2281f7 0x4f40ad410f82b2 0xd24266842300f6 0x24c3338216822b)) (q (w 0x20ec41640938692 0xccc4768835105e 0x45404981d51056 0x426c841f01f6) (w 0xd24011800b002e 0x904045879481f7 0x4963288956822b 0x4de41581f31069)))) (q (q (q (w 0x2c000808101f5 0xc1451982c68103 0x29440138159073a 0x108c207841108ea) (w 0x13cc03380cc81f7 0x103c208804508ea 0xcb41428602827b 0x46c08c83d307aa)) (q (w 0x294401380fb01fa 0x10e457a843b027a 0x11d426680010822 0x5c00584d9008a) (w 0xac1e9832c804f 0x3f443780bd0236 0x11423a84cd0302 0x145428c873281f7))) (q (q (w 0xda403888db0233 0x1d6c52286630372 0xe7c07d87750eb2 0x11423a84f114a2) (w 0x33407d892e80e3 0x10aa09ec04515fa 0x1c24073815984e6 0xdc42288ae10dda)) (q (w 0xe7c1ce80fb148a 0x9c09e8a5100e2 0x5c00080031426 0x2c26c804508ea) (w 0x296c08282a880e3 0x1ec27982d105e2 0x255c1a28667021e 0x10442078af50846))))) (q (q (q (q (w 0x11423a84cd086e 0xafc25f40fb89b2 0x273c087c1df0efa 0x278428a85190ee6) (w 0x198c1d585a10f46 0x20d43c3882b01fe 0x262a09ec7c50ece 0x3fc3ac415b84da)) (q (w 0x56c08a808b050e 0xd8a08ac13d068a 0x20b420b89e313ce 0x5c000876701fa) (w 0x1afa0adc4d9008a 0x6242e9861f04f2 0xecc31f863d1202 0xcec03d838f075a))) (q (q (w 0x7d401d815b068a 0x13342788001022a 0x1d2201dc4d908ea 0x14c043811b0346) (w 0x20d441581850c4e 0x136420f840b0ece 0x414213805a810f 0x2cc476875b0ede)) (q (w 0x54202dc345008a 0x5600a81e7158a 0x168408d80530c4d 0xbc43d387b10336) (w 0x3fc333801500ae 0x102c043834500b6 0x21e26c8045083e 0x251c23082ad13bd)))) (q (q (q (w 0x3fc529842701ce 0x1334000876702b6 0x2c26c802308ea 0xea407f876e8167) (w 0x1ad419d86d70442 0x27ac13f861f071e 0x279c30086390c7e 0x26243758487091a)) (q (w 0x13cc04380b3068a 0x11403880fb0076 0x1334005800109b2 0xee040802308ea) (w 0x2ce3af808b0eb1 0x3fc03d828705e1 0xd14059860f0846 0x1db403384d880f7))) (q (q (w 0x103c092807b09e6 0x11d426684370822 0x94a033c0010c9a 0x21a018c0310406) (w 0x13c409e807b89e6 0x1362043c475099a 0x11d405984f300b6 0x19443278067010e)) (q (w 0x8c04080010076 0x1ec3bd405b8016 0x3fc00a808b00ae 0x19c043834500b6) (w 0x20401d86510c9e 0x11d4266800b0002 0x199453c40158046 0xee41588510f16))))))))) (q (q (q (q (q (q (q (w 0x16e00a80d10045 0x92410986af0de9 0x294c073853b09e6 0x207440d842703ea) (w 0x107c022844f0b3e 0x7cc411864f09b2 0x2c000800309b6 0x22401184750816)) (q (w 0x16e00a805b1032 0x20545038a791045 0x1ee156823e80cf 0xad4040c3170751) (w 0x240437b86d90c36 0xc14337861d058e 0x104420781130846 0x21e08080fd01fe))) (q (q (w 0x145428c8079041d 0x16844f0877d0c4e 0x1e60e286670606 0x12343008a7d0c7d) (w 0x1b6c040408b890e 0x1bbc31e82b508ce 0x10ac30e82c7082e 0x16dc4f386eb06c6)) (q (w 0x43c281f504de 0x2c26c8475002e 0xda41944081902a 0x18e42db86170c56) (w 0x39a059c48d13ce 0x1bac2308a5300f6 0x208c04084f30166 0x199c043881900f2)))) (q (q (q (w 0x40018071102a 0x11d4266840b09e2 0x1e8408080fd0046 0x1d9426c841f01fe) (w 0x2c00b801500b6 0x208c03c892280e3 0x1c4328864f102a 0x8c20584f10002)) (q (w 0x136420f80ff0f42 0x2c00a805b0eca 0x240430b8a9c802b 0x103457a86e502ae) (w 0x11455780e1099e 0xc2a011c4d309b2 0x72c0498127006e 0x19bc33a80230f16))) (q (q (w 0x4b426c804503d6 0xd24223800b0002 0x3c407780e101b6 0x16e00b801509a6) (w 0x4c401d840f008d 0x16c328864f03b2 0x133c26980db01de 0x5c00a84470002)) (q (w 0x19d401b405b8692 0x58448040718cde 0x2abc0f580b1073e 0x134c26784d9008a) (w 0x54223800b0002 0x134a03cc05b002e 0x16c03c86510162 0x16e00b80150002))))) (q (q (q (q (w 0x206403cc1cb03c5 0x136402281eb0046 0x134c06d80ef0f0a 0x16c3b2800b0002) (w 0x1ee00b8015088e 0x228c03389130f09 0x1d9403d86510c9e 0xc00a844700b6)) (q (w 0x29a00ac0170002 0x19b41cf80370cfe 0x2abc0f5866f0cea 0x9c26a80e101e2) (w 0x11402680170002 0x2c001801509b2 0xaec1118a48804f 0x7540eb86670482))) (q (q (w 0x1ee401387eb1146 0xc00a87e9000e 0x1c402e402789e2 0x36c07080f103d6) (w 0x56202dc4d5108e 0x11440fa86ed0e12 0x29142a383710ff2 0x29443c0839f0396)) (q (w 0x402d8475019a 0x114003804d002e 0x1fbc278800b09b2 0x16e00a8003004e) (w 0x1fe44c4808b0dd5 0x11d427986670a8e 0x36c07a84d50f02 0x3b4095802f0e1e)))) (q (q (q (w 0x16c3f588a303aa 0x13c401387ef09b6 0x1143f480070002 0x2c001801509b2) (w 0xdc50c87ea804f 0x72c3f7805d09b6 0x1e0433786750046 0x38407780f103d6)) (q (w 0x401384d301b6 0x1fa4003804d002e 0xc00a84d9008a 0x754120400b8016) (w 0x193c3f588a30ff2 0x1c3f4800b0ca2 0x400180150f72 0x1184238843e8017))) (q (q (w 0x84083867902ae 0x141c005810d09ae 0xfa200ac0010a16 0xe644e888bb0186) (w 0xc4c1b883268047 0x8c10a81dd004f 0x1a8433e86ad00de 0x19b433a847108fa)) (q (w 0x3c41e6866f0cd2 0x2bf41cc891109aa 0x141c085808f062a 0x43400a81070a16) (w 0x2c00b80030002 0x6ec03f809a805f 0xd2c0c6817701ba 0x1e9c415826f0712)))))) (q (q (q (q (q (w 0xf340f1846d0f16 0x13c406d80ef0362 0x11d40158ae4806f 0xdc022c4d50656) (w 0x142c00a8107005e 0x42c08683150a0e 0x44400580170002 0x16ec0fb854e806f)) (q (w 0x186c2ec86b90dee 0x187416383a50742 0x1ca418a83cd1202 0x242400f863e80b7) (w 0x31413e800c80bb 0xe941d0806b0d72 0x11f4222806900ba 0x1ab40d6805b08e2))) (q (q (w 0x19b434486a10cfa 0x3c40bf866f0cd2 0x42c18a800309aa 0x42118af502a6) (w 0x41c08684d905a2 0x742006c00b002e 0x104420781570cf2 0x2bd4211800d00b7)) (q (w 0x136408683150002 0x360058017020e 0x1fc38b80190191 0x20ac1a580dd1586) (w 0x3bc0d881e30f4e 0x240200cc4d501b6 0x19e433786b9074a 0x19e2e4802b0502)))) (q (q (q (w 0x133423a8a450656 0x41c006801900d3 0x44401b84d902a6 0x4085810d062a) (w 0xd6a00cc00b002e 0x11401bc0db053a 0x40c01781070ece 0x428285070a16)) (q (w 0x5c005810d062a 0xdc2368118808b 0x1c2c06b8273079a 0x1354077817f0dde) (w 0x1d6c26c810d062a 0x1d9c08380690216 0x40c26c8153001a 0x43418a8019008a))) (q (q (w 0x2c00b80010216 0x2c081800c8033 0xca423a8066801b 0x11618a84d50656) (w 0xc541cc8023004d 0x9e05c88208047 0x78c09b834b0075 0xdc3b3403b8362)) (q (w 0x11dc01180270076 0x1bc209847908de 0x141c285815708c2 0x42c18a80030a0a) (w 0x133c20584470002 0x19d40bf80ef01b6 0x19a433e866f0d42 0x134c070810d01e2))))) (q (q (q (q (w 0x8e00b800b0032 0x6340bb800f039d 0x9bc1c480c90376 0x1e9c415834b14ee) (w 0x3e0d881e30f16 0x14540ba84830e65 0x140413783890a32 0x1d6c3b3835b006e)) (q (w 0x1b94007c0db001e 0x3bc01184d902a6 0x6422384cf09a6 0x4085810d062a) (w 0x1faa00cc00b002e 0x5401787ef036a 0x1414003804d09e2 0x1fe200ac0190006))) (q (q (w 0x11bc23b822f004e 0x55c33a84610826 0x38407780f102fe 0x142c00a84cf09a6) (w 0xc5400185050a0e 0x5c000810b021a 0x5600c80070016 0x136c099802d0e1d)) (q (w 0x1e041c48171027e 0x1143f780db01de 0x136408684f1001a 0x54c3f581bd020e) (w 0x4085879d002a 0x1c001800b002e 0x634025400d8032 0x199c2808963005a)))) (q (q (q (w 0x6f426d87d304de 0x1e043f780238712 0x134c06d80ef0dca 0x54c3f5800d099e) (w 0x1c3ce801509b2 0x43418a80030032 0x2c00b80010216 0x19e42388460801b)) (q (w 0x560ab8021087e 0x11d401585431321 0x1fe200cc4d50656 0x3c3f7809f117a) (w 0x5400c80ef0122 0x42c086800309e2 0x141432786510c9a 0x18bc30d850b0a0e))) (q (q (w 0x426b8103020e 0x5c0058315001a 0x1c011879c802b 0x3c3f787810086) (w 0x134c0ab80db01de 0x41c0818015099e 0xc28285070a16 0x2c00b810b021a)) (q (w 0x3432786510c9a 0x7c32040158002 0xe8435c401f9212 0x18540fb801f074a) (w 0x16dc41685490a9e 0xa52010c651007a 0xe841ff86b906d2 0x7c37b838f074a))))))) (q (q (q (q (q (q (w 0x11c41e6861d0c36 0xd2c06e8053088a 0x19bc33686ad0042 0xc078817f099a) (w 0x2bd4278864d062a 0x136416881b10846 0x3400a8107021a 0x2c00b80010216)) (q (w 0x14543df8732803f 0xd6c3ba80910a32 0x1002010c75b0ece 0x5c40cf81410476) (w 0x1e041c4826f0b8a 0x1ee43ce87eb0ff2 0x36c01081b1003e 0x108c168805b09aa))) (q (q (w 0x43418a800315ea 0x193c328864d0216 0x13640818001001a 0x2c00b8015020e) (w 0x3bc007401f89e2 0x9541a58ad8801f 0x134418185a1080a 0x58c15480c113de)) (q (w 0x1bc102816702ba 0x84445d8ab509ee 0x1bbc385867d1212 0x19a430e86310d72) (w 0x186c14486790cde 0x7a401583690502 0xca400c840b08ea 0xc5400784d50656)))) (q (q (q (w 0x66278841f0c9a 0x1fe43f781bd1179 0x64003879d0fd6 0x43400184f1003e) (w 0x193c328864d0216 0x13640818001001a 0x2c00b8015020e 0x1fe40c387ee8033)) (q (w 0x1b940078781000e 0x6426784d301de 0x193c00a810309b2 0x42c006864d0ca2) (w 0x5c0058315021a 0x202c000c0030002 0x8842ad8862800f 0x2e2d785ad040a))) (q (q (w 0x186c18a881f0682 0x1fd400385af0b62 0x18ea006c0010006 0x16b42398875049a) (w 0x1dc407f87ad0016 0xc5440f800d11ae 0xc3fa85af0c36 0x2e00085b1000e)) (q (w 0x2132007c3151391 0x27b43b8840b03e6 0x1eb443180ff09aa 0x21d443689f513ee) (w 0x16bc2d686510caa 0x2c32680030fea 0x4003800f103e 0x5e09d8232802b))))) (q (q (q (q (w 0x543d6851b10e9 0x20c407580ff0ca2 0x3446b83450ee2 0x1c005800f103e) (w 0x600180010fea 0x2340b440039022 0x12e427d400789ea 0x2e29b8533157e)) (q (w 0x3633184c90a71 0xf32007c519102d 0x146404e40158826 0x7e28e88168033) (w 0x2b0c093807f1089 0x8e23185208043 0x130c297841d093a 0x9e33181f30666))) (q (q (w 0x7cc01384fd0839 0xbe1748982804f 0x135201bc2630a61 0x50c40b403b882e) (w 0x10e2808a7e807b 0x116213850b09b1 0x662025c30310f1 0x7cc19981d50986)) (q (w 0x7e28f801e809b 0xa9a033c3c30141 0x15a2034c4f909fa 0x149415c406b8b96) (w 0x1f8409580210a56 0x36c07587770372 0x3bc03c87968043 0xdc422406f81b6)))) (q (q (q (w 0x6fc07b816d0286 0x6640f9403781b2 0x2472038c4c30666 0x12e440b407b8786) (w 0x1f840b785350286 0xd0a040c1cb157e 0x22440264087878a 0x14e2026c8530eee)) (q (w 0x146440b85030982 0x205a005c00b0a2a 0x17344fe408b8a26 0x7940f38252811b) (w 0x3bc0108796811f 0x24647688688043 0x198c43e8879011a 0x23600088530cb6))) (q (q (w 0xc08580210f65 0x8620784d50002 0x2092049c10b0f65 0x4429808d0042) (w 0xba010c00110be 0x74c3cb875506e6 0x1ecc551819b0396 0x443c8003022e)) (q (w 0x199c3318837005f 0xac26a408d8002 0x21f2015c32b017a 0x236000808d0cb6) (w 0x8204dc1070055 0x860008777011a 0xba43aa80a9019d 0x50c40b83e3059a)))))) (q (q (q (q (q (w 0x4a40b783250a5a 0xf3406d846d1412 0x19343f0891909aa 0x2360a7840f037e) (w 0xc282850b0a0e 0x236408587b30732 0x196c43e866310f2 0x1ddc010822d112e)) (q (w 0x246204ec0010a02 0x18740a7808d04e6 0x4a438585251162 0x4344a580db155e) (w 0x6fc1cc8003013a 0x21e446c810b0f66 0x225c32d887d0cc6 0x19343bb8021045a))) (q (q (w 0x21a2046c0010a02 0x25ac31f8b1100d6 0x4d417485050a32 0x20c12288450eaa) (w 0x93c03f811f00ea 0x198c43c87e1011a 0x1ecc11688970732 0x236432d887d0216)) (q (w 0x214c010864d0eee 0x211c3cb406b8002 0x214c001840f00d6 0xe6402e406b8002) (w 0x3c402ec66d0d5a 0xc083810d045a 0x1ac42f407590fe 0x54269406b8002)))) (q (q (q (w 0x31a00acafd09aa 0xc5400a407f8826 0x26a041c5070a16 0x1bc041808d821a) (w 0x421b8003062a 0x294c116805c8107 0x43400184d5082e 0x1bc0158399020e)) (q (w 0x21e4041810d020e 0x193432d866310fa 0x236418a822d112e 0x1ac21b80030042) (w 0x19e2010c0010eee 0x199c41b403b8076 0xc6403f84d480bb 0xc0758015802a))) (q (q (w 0x8402e806b8202 0x196c43e85070a16 0x3a4269407f8002 0x104495408389aa) (w 0x217a020c0eb0652 0x169203fc00100fe 0x3a427b85d10e12 0x1c2c57e84f68137)) (q (w 0x13542698417060a 0x40400a845501d6 0x18e204ec00301d6 0x542e8809d0c2e) (w 0x56080800301d6 0x19d403984510c79 0x3f407584d5082e 0xc00a861d0202))))) (q (q (q (q (w 0x198c43c885f002b 0x196c43e8667106e 0x4326802100fe 0xbac4a687b28043) (w 0x20dc44b81d50192 0x1ce3bb87e1045a 0x72c20780290a69 0x1bc3cb88530a02)) (q (w 0x135c282800101de 0x41401d84608053 0x1c284850d0212 0x1e5c3aa87b306e6) (w 0x66c0e581d3037e 0x252c429403b8002 0xa41a4807f9546 0x205a04ec0010eee))) (q (q (w 0x258c2998a4709f2 0x103c04fc8531122 0x209408587b309aa 0x1cc014803b013a) (w 0x43bb80210006 0x21fc43440298a0a 0xba039c8ed0077 0x22444b1402f83e6)) (q (w 0xc0c0ed409d90a6 0x1e5c47b85010712 0x2860ea80db01de 0x1d2039c34900e5) (w 0x97c01d40758ca6 0x20428a88170b86 0x1ecc03a88790032 0x21f403988250216)))) (q (q (q (w 0x36c01480210fc2 0x3bc3cb81cb0a02 0xc3bb806f10a6 0x236400b40298002) (w 0x1b43d9810b104a 0x28200bc1cb0fc2 0x5c0148837112e 0x8b406d80ef0f2e)) (q (w 0x43bb80210006 0x1354205802e8053 0x21f41a4894b10a6 0x145440b402f8002) (w 0x274021803b948e 0x135420788531122 0x1e5a036c777037e 0x1ecc036806f95fa))) (w 0xbc41283150216 0x43bb80210006 0x2f8052 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,852020),(2,1040433780048076967),(3,2841068820923045543953),(4,72544293924463971663061140),(5,77380144758845286298919032),(6,1085488470972170385),(7,1004422577362559096),(8,8043708269822064345128),(9,10470203527),(10,2596462900193457883141866045055001),(11,9408600672250828587128),(12,1085488470368190623),(13,981897982156013608),(14,869299743725289634),(15,1148540514217484408),(16,141298586435688),(17,1144036914724708510),(18,869294794445602846),(19,628946385707503717343495921796),(20,6235476935655712555029),(21,30225802060230612926742534),(22,66498889919009148548358277),(23,76773025022464608306733080),(24,8560118009301235474598),(25,972885833756647557),(27,4503229782862031325795965790756984),(29,633892705698470501003008663672),(30,7600977380114030616696),(32,2028411815737588573684171788140550),(33,1153043564894347421),(34,8523669583),(35,5903462561725198811160),(36,3837377671030152536105),(37,869292046203945072),(38,77380144655267440053780504),(39,1153061708514517151),(42,860288145685758111),(43,7121271975399979761823),(45,2576128493782577065508831477514246),(46,17247961152),(47,55530236583961),(50,1837538474069844044),(51,77077913191360984840945823),(52,14832746548),(53,32040371597468050339143705),(55,702627516929974322),(56,77380144758867826958401689),(60,905316444371361940),(61,9408839379524223492253),(63,55616823422429916937625620),(64,5192893612737263453986011789557880),(65,477431043759243284),(67,100617059352735),(69,1148540514352070776),(70,3689673104155207942164),(71,1044936280432255139),(72,828762948092493926),(73,10604183607),(77,174245675650128335444543467751370509352988),(78,9445656291631885254680),(79,77379443530368353829453848),(81,633883637574074123139352354969),(86,7084378487252560166976),(90,10200997940),(91,869295344739180703),(93,77378373727311667160957081),(95,77378373749830215053623455),(100,58337459959422391000752281),(105,828762948092346468),(106,549700692219197857197966221469),(111,12215107636),(113,8191345271156719689873),(121,77378373749830215993147552),(135,633898146454959080794574045341),(139,905324691513925785),(142,5172564160806291015281594799988889),(150,905324691513876628),(151,544746211905130189792035971220),(152,7416419872882147139732),(156,9408839398219007787110),(165,130857454854367),(166,544745607073276493254112739375),(170,77380661380311127124451497),(175,9445732885813584396433),(183,4503239674595355770091976782979220),(188,828762948294164639),(190,9445818455308767592601),(195,1153054009248161945),(196,102266259734690),(197,77380661357784329673261213),(203,55314702688530248192221337),(207,869299742987010207),(216,88520953937948),(224,596757224049551356717799039121),(237,77380107883386930619195540),(239,103915527094429),(241,905316444572688532),(246,1148522920622260386),(249,1085478024269602969),(250,21270224078384806941773152747262631964),(255,10200973343),(256,11275640964),(257,11544076420),(260,2150190460838805019490860472279079),(261,1153061707776057478),(271,30225802132281060139089926),(273,106115557081250),(276,819750800968704134),(277,576530578674294843),(281,1148519072331563170),(282,77077913371508819166044296),(285,1085473625552068770),(288,8892199939423438389408),(299,9445881514498435940514),(302,869296994543542434),(303,633898146602650137418580377757),(306,1153042465383112864),(307,71939646596761015184359593),(311,15839273117),(323,106113676853276),(333,65289669023569476798521479),(340,106113676853272),(343,9408843892471847182400),(349,9445602261634725044384),(355,70377267904603),(364,6711091221),(365,10201366549),(374,633883637721715641268915421344),(376,77378373727311667160957088),(383,9445818460806795600017),(384,9445818464104860745897),(386,27447730180),(388,127006345191593),(392,1080969475564830864),(393,21269676334469964804654777294580236294),(397,14905446628856040955950),(398,348491517737719786509144821975774645198984),(409,1085478024403820697),(427,9445881505701805949087),(429,10470227989),(454,105565801275548),(457,14610298723676822274079),(486,3911128627875028762652),(488,14831878172),(505,3837386693623442481193),(534,1071984270166843593),(537,113263121064070),(547,6174449689),(552,14905541226988472623148),(560,1837526928123871308),(565,119860593524899),(569,17114259615),(586,69826572312649),(596,126451958226985),(607,9445818464106941358281),(641,121509860581496),(759,1144046262788145326),(760,1144045712428351662),(821,22016455572359345917094735391572655431249400332292),(826,222652312633348),(829,3837377660034230853670),(859,1085488469965529241),(880,262473514794756239832910438404),(900,3318109),(906,119860593524836),(928,3984965149811403989012),(933,3984965149812410720297),(948,3837377668281373466665),(958,1153054011328929968),(964,1085494517279432839),(991,132504910045341),(995,900786452974600233),(996,140203907670206),(1009,572019281996062790),(1014,109959283810345),(1035,119860593524856),(1055,32989040254996),(1056,4686017966014822866973),(1058,80273342496888),(1075,1080990362527146085),(1081,310765968152494085),(1088,8855473083358559150134),(1095,119307280253000),(1096,119305065267224),(1097,88518739623966),(1099,833231906056503320),(1106,833201119059836952),(1107,1044962120432017577),(1114,454893802491289620),(1115,6825997952931338715164),(1116,6826006960130593456158),(1118,9445818454209255964825),(1120,30240126828564),(1129,6825997952930667626524),(1132,833258850064728118),(1133,1153054009516851357),(1134,1080947481573662744),(1137,1044936279962443912),(1142,127005942538409),(1144,42374010715938123606370406758729515144),(1145,9445818460806795600041),(1146,72845197092194933510815880),(1147,9445602261634255134873),(1148,454896551270359060),(1159,69275943878686),(1160,571992890495377446),(1161,6174449693),(1164,6778749001),(1165,10469187605),(1172,4169419059958408093734),(1173,29140413874201),(1175,576530577600528435),(1178,292763115253374996),(1179,8523260544995784310824),(1180,1630302),(1181,3726535066004918345748),(1183,576530579479601183),(1189,6778593300),(1197,1144046262788087982),(1198,1153043564894748765),(1208,855787295844065437),(1210,127558851878983),(1216,131949516365865),(1224,30225949719762040749342724),(1227,131953610063903),(1231,126456052301926),(1233,131949516365876),(1234,1144046255204147305),(1235,1080963974248079414),(1236,1144024264971591785),(1237,900806795013726238),(1238,131954818097257),(1239,900819989153259574),(1240,109959283810356),(1247,17114710238),(1248,869296994543140880),(1251,7584161833),(1253,140750105714781),(1264,9445818455310042661016),(1275,1153061708514517214),(1282,9445813935763470131348),(1284,468429892825489444),(1299,9371702663459204046949),(1307,1085495069048758447),(1310,8560329690579020873862),(1311,1810452),(1315,9445705857071746121887),(1319,1080956277666684968),(1321,4722938502151641219134),(1324,9445881514498435940416),(1326,9445818463007429697712),(1327,508966138433806372),(1336,1148545463832142025),(1338,32988906012701),(1339,121509457231900),(1344,70124818773587398310961287),(1349,144297005627672252234122056335389779705860),(1351,77380661380308926490812592),(1353,127005875314841),(1355,70126220762173494038659208),(1361,905324691513933977),(1362,14647174191377277050886),(1369,707149264137011320),(1372,8892123361184792559752),(1376,130618134431408136),(1377,6789163015433339699335),(1380,9445881504604442140832),(1386,30829305680793252013326340),(1397,86871619592216),(1398,100066162573336),(1402,8523472969),(1406,35737685082141),(1422,463904850171043881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s799132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x145c28985c7102d 0x14040e5811d0316 0x1b63f083490466 0x1ddc1a4802900fd) (w 0x23c410540738002 0x4b40f9831d0026 0x103c42988910112 0x1cc0e984d50816)) (q (w 0xd24119826b00da 0x43bb80210fc2 0x4e01783cf0052 0x9444df85630b45) (w 0xa642e2829304b6 0x18ac26d81210312 0x77c021807b0246 0xd5c3f08501002e))) (q (q (w 0x1ecc03781bf0a36 0x4c41283150216 0x1ddc0108003005e 0x42c41240138002) (w 0x32417887b3002f 0x4c41b889703aa 0x1ddc01087e1045a 0x12fc00f40138002)) (q (w 0x28a00fc9f70bbe 0x42c3d98029837a 0x1ddc0df809e805f 0x10c04e803a8087) (w 0x1ddc0df88531122 0x4009885e8077 0x142c283806a8027 0x43c46d40438026)))) (q (q (q (w 0x137428a85a1102e 0x1f8400c800b13c2 0x52005c1b90a02 0x2c43c80158ca6) (w 0x84239887d0086 0x10e00080130222 0x10c035c0ff0f65 0xc12021c0010026)) (q (w 0x1c230811b00b2 0x1e0d2837301d6 0x57a02cc5070a16 0x1643aa81c3147e) (w 0x1e5c07581110a0a 0x1b602a830880b3 0x168425f88f30be2 0x14e431584dd071a))) (q (q (w 0x145440b84c10b86 0x11cc3f089e10032 0x5240c4406f947e 0x1541a184ef0436) (w 0xbbc18485f080e7 0x1d62d084bf0efa 0x1d440b851500e5 0x1684479805508e6)) (q (w 0x1a039c7e10986 0x13c42798073090a 0x1d5402f8853088e 0x5443c806f0386) (w 0x84239887d00b2 0xc1e780eb0222 0x4c00080430f2e 0xe009800100d6))))) (q (q (q (q (w 0x209200ac0550685 0xcb2001c0010006 0x217a010c4d5043e 0x4c08180010006) (w 0xd1402b806a8007 0xc41b80130fc2 0x40c41240438002 0x4009804300bf)) (q (w 0x171400e83fc8027 0x1e62021c3450606 0x67c1ff407381de 0x22d418a802a80eb) (w 0x1914250864680f7 0x1d60e2807480ff 0x184204fc9710311 0x127451e40a18bc2))) (q (q (w 0x13e43c4817d102e 0xd1c0ea88bd09fa 0x1ecc00c803c8147 0x1efc28081710216) (w 0x3bc3cb83890392 0x28c429894b01b6 0x1ddc4088347104a 0x24a01ec0010026)) (q (w 0x181c2e28401033e 0x7241c487e104de 0x214c4a580ef0f2e 0x2094408803d0b36) (w 0xf60008777068e 0xd1c412803b0125 0x1e5a051c0010eee 0x252c06d80ef140a)))) (q (q (q (w 0x1ddc40881d50146 0x4434803d0002 0xf6000885f0cce 0x244a051c01d067d) (w 0x9bc315879709e2 0xffc202801d0526 0x29e00081d50fc2 0x1ecc085882501e6)) (q (w 0x1ddc0ea87e10076 0xd9411d40a98002 0x14041ff81db02e2 0x3bc3cb838911ee) (w 0x2044054894b01b6 0x43f0877703aa 0x6f43d9403d807a 0x401e885e8153))) (q (q (w 0x271c43c403d8cce 0x2ce1a380168163 0x7543f08241002d 0x199c01d87b30166) (w 0x271c3fd40b98eee 0x2cc05c88791546 0x199c0ea803b0f66 0x2ce4298777007a)) (q (w 0x225c05ec59110bd 0xbc05e87fa8183 0x3043f08241104a 0x217a017c77703aa) (w 0x30643c80bd8b12 0xf40598667005e 0x1d842c7876c805f 0x67c11184008167)))))) (q (q (q (q (q (w 0x130c18088f30bc6 0x2294085875b0552 0x30e181822d0ebe 0xe1c3b2819f15d5) (w 0x1d7c20282410806 0x10c0858764818b 0x297418085e30446 0xc0c06180c50552)) (q (w 0x1dac05988dd0ebe 0xf401785710ede 0x7600e833c8187 0xf442c785010f01) (w 0x67c2e28a5c818b 0x22e2064c7a9018f 0x1004064858f018e 0x291c38a40c78ae2))) (q (q (w 0x52426d88bd09fa 0x291c00840c98f52 0x52426d88bd09fa 0x3242c788b9028e) (w 0x31c1f7823b06ce 0x291c23540118216 0x136c45e84fd09f2 0x42c15480110f36)) (q (w 0x31e2c7881a8023 0x461a38011114a 0x30a064c7ed0fdd 0xf401780c90022) (w 0x15c426186108023 0x22f43148a5c819b 0x15c400883f707ea 0xf401780c90186)))) (q (q (q (w 0x11c08587a88023 0x1fa2023c1d500ea 0x1d4120879d0216 0xbf4023858f03aa) (w 0x75420240478be6 0x33e2c787ce80eb 0x11c03a40d18f72 0xbc06880110186)) (q (w 0x178c0664011807a 0xe0411180478476 0xf406480d10022 0x26045274011805e) (w 0xbc01e8011019b 0xd2c18180748023 0xe04002803081af 0xd2c18180d7070e))) (q (q (w 0x1ec42c387a881b3 0x15c404488e30052 0x42c4d340dd8696 0x22447182ed01ba) (w 0x3760ea834b0ae2 0x1e9c176810b1031 0x3743e5802903aa 0x30c00880d90696)) (q (w 0x37601e8571005e 0x39e471825d04b1 0x1407380891359 0x36406e83870702) (w 0xf42b880110696 0x1fca008c0c3005e 0x2ec40e40d98952 0xd2c01487ab0216))))) (q (q (q (q (w 0xf400887d101b2 0x2182008c0c3005e 0x22447140bb944e 0x163c3f340c38f96) (w 0xd2c04740dd900e 0xd2c03a40e98ebe 0x1fc44d683030eda 0x1d621b85990b1a)) (q (w 0x125c3b68a810865 0x88c2f1861104ce 0xe1c002830301d2 0x28c4cb40e98702) (w 0x1f741a580290f62 0x215c1c380e90eea 0x164c2c687f100ea 0x15c400884370b32))) (q (q (w 0x46333802f007a 0x207a017c58f10b1 0x22447a82210216 0x1f5c1a580290f5a) (w 0x21b42c38858807b 0xbc3fa803d00eb 0x21c400088630ee2 0x1d2017c011109a)) (q (w 0x21c4000802f0cca 0x163442c402f8022 0x444388001005e 0xbe01d87b28023) (w 0xe3c08580a907fd 0xb3433d403d963a 0x42c3d981bd0802 0x8344088b1d071e)))) (q (q (q (w 0x1ddc42f8347104a 0x1d643880130ff6 0x4c3fd803d0eed 0x29a01ec07510e2) (w 0xf4412877700ea 0x15e442f403d9022 0x21e42b9885e80eb 0xf403a87fb009a)) (q (w 0x217201ec05d0022 0x1363b687f101ae 0x15d4026866510b9 0xf400085830af6) (w 0x20fc412403d8022 0x1360778777068e 0x176086810700f5 0x17441281d50575))) (q (q (w 0x1fec02680ef0eee 0x88c1b488710026 0x20441c487970fc2 0xda4026405d807a) (w 0xf440883890f2e 0x15fc05c8878809b 0x39c10d801680f7 0x1fec01480890f66)) (q (w 0x214c3f0877700f6 0x4402e804d0ae2 0xf43f082230702 0x22dc3ac404d8cce) (w 0xda4452831514ea 0x39c162830080bb 0xbc440c407b8112 0x1ec3d381d50216))))))) (q (q (q (q (q (q (w 0x15c411d87f10052 0x42c440407b8002 0xa407387b10436 0x1ec42887f90112) (w 0x42b883810446 0xa406187b88053 0xe242a8805d0eda 0x15ec2c18571007a)) (q (w 0x4402680010aea 0x1340008575100e 0xfca014c6670022 0x12a01ec85f0b0a) (w 0x225c00984050afa 0x440ea803d0ff6 0x20443bb88710052 0x12e4a5885e807b))) (q (q (w 0xe243cb881101de 0xf63338029007a 0xa401e85810001 0xed403540118022) (w 0x134c4e587408053 0x13600880eb007b 0x217a02ec0ff1125 0x2b043cb404d809a)) (q (w 0x18407f87b30282 0x8ec183875506ce 0x1ee3f080eb07de 0xd3c03d80290801) (w 0x1740588111045a 0x2092026c011009a 0x1741ff81030052 0x17a014c011009a)))) (q (q (q (w 0x174178404d868a 0x1f840268103104a 0xa403dc7fb0022 0x8941a140299022) (w 0x8b41118869069e 0x44407f87b3033e 0x2b02051c7e1070e 0x28c20189c100c2)) (q (w 0x17407f87b3033e 0x246c3f08381070e 0x4401483890f2e 0x40c00e882480bb) (w 0x1743fd8005009a 0x4401483870702 0x27a002c8690fc2 0x1200ec343044a))) (q (q (w 0xf442f40058cce 0x4440880eb00ea 0x15e1a280568053 0x14333802900f5) (w 0x204447c885e800b 0x441c4891b06d2 0x2fc3d94029800a 0x1f8400880ff009a)) (q (w 0x199c00280290ff6 0x74560878c800b 0x10043a782fd00c2 0x1ea40e283b50382) (w 0x163c2b884a910ba 0x3fc40d87c70b2a 0x33c2c780eb0206 0x8b406e40298002))))) (q (q (q (q (w 0x206a014c0010052 0x11c42e404d8206 0x16542c7822d01b2 0x42c187c7019e) (w 0x33c01483810446 0x40c3ff40298002 0x642e1801a80bb 0xd9c0a48a3f0c56)) (q (w 0x7141da84010476 0x40c3f480ff0f3a 0x67a00dc0eb0052 0x1e8420084c311e6) (w 0x2972012c303004a 0x15c407f80250086 0x9600081030606 0x212c4d7834511d9))) (q (q (w 0x960008103004a 0x15c452e80430099 0x15d442483030002 0x6e000801b004a) (w 0x15c012c0ff0f61 0x1340818822809b 0x6e014801b0ff2 0xc0c52e804300b9)) (q (w 0x6c3f38805101e 0x6e01480010ae2 0x23c1a281030f81 0x6c3dc87dd0606) (w 0x6e01480010ae2 0x10e26a88731321 0x13608189a70001 0xa1c02184f509a5)))) (q (q (q (w 0x66c08080fd01fe 0xb64026834505e2 0x42c385f30fe2 0x400d85870f9e) (w 0x151426a401b8052 0x2dc3e0404d9182 0x1202bc79b0206 0x1f7200dc0110036)) (q (w 0x15d42c387d113ee 0x33402387f280bb 0xc02023c5750fde 0x151419640758bc6) (w 0x1d440e407b89aa 0x86c0184075935e 0x40c03a4031868a 0x42b880310aea))) (q (q (w 0x23e08189a680eb 0x42b8803100ea 0x11e000804704ba 0x97408180311035) (w 0x15c411180470fe2 0xc61c083870002 0xc43dc80ff00ad 0x44002801b0052)) (q (w 0x15ec42b401b8cce 0xd14069402990ba 0x16643f885811036 0x1408180010b1a) (w 0x20b2002c01b0022 0x61c3c340118b1e 0x20043b3882b01de 0x134000401b800a)))))) (q (q (q (q (q (w 0x2004416801b0063 0x20b200dc005106e 0x6c023c8350b0e 0x6e00288370002) (w 0x20b400085750159 0x6c45288150fd6 0x1441b80010022 0x15c449c856a8037)) (q (w 0x20dc0008575105e 0x543d14057800a 0x130c47980570a1e 0x20bc0818815126e) (w 0x1fac2b887c50aea 0x20ac41b80010022 0x14416801b000a 0x1441b8001008e))) (q (q (w 0x15e2c6882c8037 0x1441b80010036 0x205445282348037 0x12fc15787a30216) (w 0x20e42b889f70bbe 0x1fac3b380890036 0x402b882b0022 0x20b202bc005106e)) (q (w 0x402b882f0aea 0x55202bc005106e 0x40c40a8a590b8a 0x1fac2ba882f0bbe) (w 0x400d88390022 0x20b402b8005106e 0x20dc0008047000a 0x12dc0504011800a)))) (q (q (q (w 0x161c33188348037 0x1400888370002 0x95a002c005105a 0x15400e40118b8a) (w 0x11e2cd8852803b 0x1560f880eb0659 0x15e2e2828f0c19 0x1ecc02b8257002d)) (q (w 0x5e3f085df003e 0x1d5405780851571 0xf8416682e30036 0x1e5c1c6839f033a) (w 0xec0c387890f66 0x1ddc1b48047079e 0x50c04c88168037 0x7e281817102ee))) (q (q (w 0x13b411480110c55 0x159c21788170582 0x5c5388565097e 0x19644fb85df0f92) (w 0x51427740118fc2 0x15e2f0842c802f 0x6243d98515002d 0x18ac40b85c501fe)) (q (w 0x61c28088db0eee 0x3bc49a40178fc2 0x1451b80170f2e 0x214c02b881103e2) (w 0x40c0174017808e 0x5e00b88250216 0x5c1b480550035 0x21f44088853000a))))) (q (q (q (q (w 0x6e49c8564802f 0x217c0088663002d 0x1a2008c04710a6 0x5e0df88bd148e) (w 0x1e5a017c5790079 0x3ac0778777030e 0xbe429802f007b 0x198c017836911f1)) (q (w 0x204442f801110d2 0x214c4088663007a 0xda43b440118ff6 0x1d2a017c40f0b22) (w 0x1644017862b0b6e 0x1e5c2808663081e 0x1fec42f894b01de 0x46a008c0111022))) (q (q (w 0x2442017c0610352 0xf633a831b040e 0x10ca023c225010d 0x17bc2b38565044e) (w 0x142c283808280ab 0x1862cb8a0880af 0x1a61cd8aa50725 0x196c01d847300bd)) (q (w 0x274564808a80bf 0x1ddc44881cb0a66 0x196c429850101fe 0x1d643e805f0f66) (w 0x12f422985610895 0x1fc3228513102e 0x1e5a03fc65b0c8e 0x140f88075126a)))) (q (q (q (w 0x1d640887fb10be 0x8f41b8803f00d1 0xb941f583e91252 0x2a2a01fc58b03e2) (w 0x2740454069864a 0x72c280853304ca 0x1ddc3cb88910cb6 0x21f403a80eb01de)) (q (w 0x63c06540759022 0x4fc07c807d067e 0xe2c04a817702e6 0x70c262850102f2) (w 0x20e49d879680fb 0xd44017875500fa 0x214c3f083cf0eee 0x20443fd88b5104a))) (q (q (w 0xa7c0b9402f800a 0x2ac29380d5006e 0x89c20580510896 0x2acc26a8077085e) (w 0x260df87e10012 0x1dc0c880cb0621 0x26455981730542 0x146428a8817003e)) (q (w 0xde28081bf0a4e 0x205c00f816b09dd 0xc4425e84b50542 0x7401b80e30a62) (w 0x2428081bf0fc2 0x14040df802d0402 0x223c42983cf0c4a 0x44401d88b5104a)))))))) (q (q (q (q (q (q (q (w 0x20443fd8005005e 0x20443fd80830022 0x194c01f4009800a 0xa6c0528022803f) (w 0x2acc217822700a2 0x131407180850252 0x21c400f81a10eaa 0x1ecc41285510c5a)) (q (w 0xdcc3cb85010396 0x3fc3bb8891065a 0x7c445a80090f66 0x1403a887910a6) (w 0x217c00888110ff6 0xb1c11582088013 0x297c2dd85b90fc6 0xb9443881f10cf6))) (q (q (w 0x15fc40880050ca6 0x2443485cd0ff6 0x7e03a801110f2 0x114438482c709ed) (w 0x134c23a8a530ca6 0xdcc1b8805709aa 0x8e2e680050ca6 0x134c23a81f509b1)) (q (w 0x14329805709aa 0xcb40f786e0805b 0x134c23a84f3008a 0x8c016887109aa) (w 0x21c40048869003e 0x21e403a88110ff6 0x14c11e40098022 0x3ac3bb80db0252)))) (q (q (q (w 0x1e5c07587770396 0xb940f8858b01de 0x4443c87fb10be 0x240758891000a) (w 0x7e02580099022 0x196c28081cb03b5 0x1e5c075877701b6 0x204443e836901de)) (q (w 0x21a2011c011003e 0x10c42b5402d80d2 0x15404b8845044e 0x1f8409f8047003a) (w 0xf3430e893e803b 0x743d9891900c2 0x10dc43885a710be 0x5dc24a862d064a))) (q (q (w 0x3ac3bb81cb02e2 0x21e4329850106d2 0x1e5c06d80050ff6 0x43401e401d81de) (w 0x209400e802c805f 0xb944388023005e 0x1fec0048597000a 0x384078801110f2)) (q (w 0x61a008c811003e 0xd2408b401d8cc6 0xb61a482328047 0x5ba017c4db00e1) (w 0x136c00b40378366 0x9e26d8026802f 0x46a00bc663002d 0x1a01dc1a900c6))))) (q (q (q (q (w 0x70c3aa844709e6 0x16426c842700de 0x21c40818825079e 0x1ecc005879710d2) (w 0x1400f866301fe 0x1aa003c8110eee 0x543d9400b80be 0x20943f0822101fe)) (q (w 0x21f201ec7770206 0x23cc01e80070016 0xc2b884c30cc6 0x7c21b8871000a) (w 0x145400740078eee 0x159c023895a8017 0x40c4128221114e 0x15cc434857100be))) (q (q (w 0x21e443880050006 0x10dc003885f00d6 0x214a003c777003e 0x242003c0070096) (w 0x217c1a4800f8aee 0xc003802310a6 0xf64388005003e 0x21c400f804d0005)) (q (w 0x2044002803d104a 0x2a3c0338648807b 0xf442f403f8bca 0x11649c8332807b) (w 0x11443c85730121 0x209446c894b10a6 0x21c400f8003000e 0xf43d9887d0a1e)))) (q (q (q (w 0x1ecc085885f000a 0x3c4294045807a 0x130c4798232808f 0x1f8442f80470cb6) (w 0x11e46c88250ae2 0x7b4101803900fd 0x88454b8259051a 0x15c43f0857310d2)) (q (w 0x236404484db10be 0xe60238879104a 0x21e401c80bd10a5 0x1ecc022810b008e) (w 0x7c003803d0006 0x18fa001c00510e2 0xcc013400792ea 0x3943c0401f83e6))) (q (q (w 0x3bc40240278ec2 0x1cc40940338f16 0x2024077878e8073 0x201c077878c807b) (w 0x442c88048808b 0x217c40887fb0012 0x3e007885e8013 0x1e5c06d807910a5)) (q (w 0x3ac3bb800901de 0x170c12f40118006 0x2042bb800b10d2 0x14043f0866310be) (w 0x36c08587b30182 0x3bc3cb88710026 0x3ac3bb800911b2 0x214a005c0110006)))))) (q (q (q (q (q (w 0x3e0e58131001e 0x4bc13885e304cd 0x15dc434825f0b8a 0x64561885f0866) (w 0x214c28085710fc2 0x24c33181cb0262 0x21c4009800f104a 0x2407787970016)) (q (w 0xc075877701b6 0x3c0608852801f 0x1e5c0e5800b0262 0x4c075877701de) (w 0xc06d800910e2 0x163c3d440039022 0x15d43f940098f3a 0xd42005c4a90fe2))) (q (q (w 0xd0a007c005079e 0x8942f18611057a 0x9a008c0010ae2 0x3943b685010b1e) (w 0x4e27880c509a6 0x1f242ef83390acd 0x16342cc87f0804f 0x13c435b87a8808f)) (q (w 0x1143c684d31082 0x37402380c9003a 0x11600180050002 0x126077837300f5) (w 0x1142c7801d11a6 0xcbc06e80270176 0x2c00780050ae2 0xc00080470192)))) (q (q (q (w 0x33400283cf069a 0x6a007c0030002 0x27dc28285df0ae2 0xc000800b0cb2) (w 0x9e06387e88037 0x5e40d482ff0e9d 0x3f423a87a90086 0x40426a84d301fe)) (q (w 0x15c42c782db0eda 0x130c331800f01a2 0x1400080470192 0x6e406a400f8006) (w 0x1e0400885050b8a 0xda41b984d90c56 0x1514209832d0cd6 0x134c004840b082e))) (q (q (w 0x1fc407580ff09aa 0x15c4009800f0ec2 0x198c005855101a2 0x37402380c90986) (w 0x2e00180050002 0x1142c780490f01 0x32406e800b003a 0x6c05d8005008e)) (q (w 0x2ca005c0030002 0xc5457e80c50d6e 0x2402380c90206 0x1400580270216) (w 0x406e80030002 0x1c26c40098006 0x332003c39f0a1e 0x2600180010012))))) (q (q (q (q (w 0x2e2ef814b13ed 0xe4075801d0ef1 0x1b4413400f9026 0x130c479800f0062) (w 0x21843f289a91026 0xc00480010ae2 0x46331804f0cc6 0x3fc20581f30ef1)) (q (w 0x26a43da800f09aa 0x2c00180090002 0x42b886630022 0x136c00f400b8006) (w 0x15d4435400f8692 0x15d4404401190c2 0x42c40d4013900e 0x3ac00e876e8037))) (q (q (w 0x20744258031007a 0xc000858d0aea 0x3fc016876e803b 0x212c3d584c311e6) (w 0x15c42c685750fa2 0x196400480030002 0x3fc016876c803f 0x160442484c311e6)) (q (w 0x7c42b87cf121e 0x19640048571065e 0x7e00180010022 0x1dba00dc01b0f51) (w 0x4e429a81bf0206 0x207442584c3007e 0x15c42c6857500ba 0x17cc00480030002)))) (q (q (q (w 0x9e28d84730cb2 0x1db4016c1bf005d 0x206c2c088490206 0x24239802710ae) (w 0x400580110cb2 0x2c00f40118006 0x15d44cf401f8022 0x7c00d80030002)) (q (w 0x192005c00b0022 0x105c33584d9060a 0x1354269840b08ea 0x42c6857101d6) (w 0x443eb80148023 0x1d7c036401b8aa2 0x130c01188f30036 0x88433180010ae2))) (q (q (w 0x6e00180050012 0xda431585c500d9 0x134c2a284f1065a 0xc004800109aa) (w 0x97c2e28196803f 0x3ac0198a770ed6 0x6c3e5801f01de 0xc000858d0cc6)) (q (w 0x1b200dc0090442 0x1ef44d884c311e6 0x2400085710036 0x6e33180030016) (w 0x7e081881f0021 0x2b5428081b90299 0x41c06d80f106b6 0x1d944888031021a))))))) (q (q (q (q (q (w 0xc0028009045a 0x23cc00f802d0ebe 0x42b880050986 0x9e33180090006) (w 0x97c15185c5025d 0xcc56a81bf14ee 0x1dac06d80ef01e2 0x2444018810d020e)) (q (w 0x9c3e589af0206 0x198c2a88009045a 0x2c00d80010b1a 0x2d2013c003000a) (w 0x9c4d887ff002e 0x5e00180010036 0x15c426188f30029 0x5c3e786630002))) (q (q (w 0x5600482210006 0x1d3c27881c30019 0x3ac26e803b09a6 0x1db2006c8490222) (w 0x54006801b9526 0x1400b88070012 0x135406d8036801b 0x2bd402d85150286)) (q (w 0x236c00c88490e2a 0xf443c681bf005a 0xc4c57e876d06d2 0xc540868103020e) (w 0x201c006881b0732 0x8b400b88590f9e 0x1400586510012 0x3633185510006)))) (q (q (q (w 0x5607f87ad0021 0x42b880070eb5 0x3c00180050ca2 0x240018005002a) (w 0x26aa00ac5510c5a 0x19442b88015000e 0x1e0018001000a 0x26c43cf800f03fd)) (q (w 0x240018001000e 0x1e006800b0c5a 0x1364267850512b9 0xccc0f9841f0816) (w 0x130c00f8aed09b6 0x26bc08589aa802b 0x37c00ac001002a 0x140058009000e))) (q (q (w 0x3433185510006 0x3fc00d881a800f 0x3400387a90216 0x8c3b740078012) (w 0x74431884b0022 0x2c004858d0aea 0x40038013000a 0x1414497400d8006)) (q (w 0x840cd83d313c2 0x40407e80430082 0x1354269847509e2 0x212401682db0eda) (w 0x8b400688570b02 0x400380130012 0xc002800b0ca2 0x3c3b7400d8cc6))))) (q (q (q (q (w 0x54431884b0022 0x24000858d0aea 0x198c00180050c5a 0x206c007876c8023) (w 0x160408580ff1092 0x3400888570f52 0x2c31680070026 0x1e00480030002)) (q (w 0xa2005c0eb1345 0x161c012400d90ce 0x3fc487400f8002 0xcbc4d28473001e) (w 0xc003800111ba 0x46283892e801f 0xdc41b983d30136 0x3f401080430056))) (q (q (w 0x10dc42c885d0202 0x134c23a8001135a 0x13da009c65109aa 0xd0c385838f0022) (w 0x24ac1968373060a 0x19440098545082e 0x240068221001e 0x237426a84d308ea)) (q (w 0xc00280070002 0xc00080071346 0x400388dd011e 0x2c46e40058006) (w 0xc0008007000a 0x80c01a812c800b 0x15c454b8259051a 0x3411089ad0112)))) (q (q (w 0x40028349000e 0x232005c0090006 0x268c18a84370062 0x1c00589a7135a) (w 0x32005c0030002 0x78a006c0011526 0x344d3810b0362 0x26b400489a301de)) (q (w 0x140018001000e 0xb01b6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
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
  have good : Claims4 f s799132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4035 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z933 u90 90) u114 114),Z1656,(R Z2884 u184 184)⟩,⟨Z182,(R u21 Z1081 21),(R u101 Z1936 101),Z3359⟩,⟨(R u43 (R u11 Z521 11) 43),Z1225,(R u126 (R u112 Z2371 112) 126),Z3696⟩,⟨(R u11 Z731 11),(R u126 Z1530 126),Z2655,Z3943⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,(R u43 Z1770 43),(R u57 Z3124 57)⟩,⟨(R Z326 u5 5),Z1128,(R u101 Z1998 101),Z3471⟩,⟨Z606,Z1294,(R Z2434 u107 107),Z3820⟩,⟨Z785,Z1566,Z2692,Z3965⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4094,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1021,(R (R Z1842 u44 44) u164 164),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z375 u136 136),(R u85 Z1166 85),(R u112 Z2051 112),Z3545⟩,⟨Z647,(R (R (R Z1391 u75 75) u89 89) u123 123),Z2548,Z3899⟩,⟨Z811,Z1592,(R Z2778 u62 62),Z3986⟩⟩,⟨⟨⟨Z158,(R Z4147 u114 114),Z158,Z158⟩,(R u21 Z1050 21),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u112 Z3300 112)⟩,⟨(R u42 Z469 42),Z1197,(R u37 Z2278 37),Z3635⟩,⟨Z690,(R Z1470 u157 157),Z2626,Z3922⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1627 u28 28) u160 160),Z2838,(R Z4012 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4043 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,Z943,(R u101 (R u65 Z1698 65) 101),Z2903⟩,⟨Z187,(R u21 Z1085 21),(R u37 Z1960 37),Z3385⟩,⟨(R u43 (R u11 Z530 11) 43),Z1229,(R u43 Z2395 43),Z3747⟩,⟨(R u11 Z741 11),(R u126 Z1542 126),Z2659,Z3948⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,Z983,(R u43 Z1785 43),(R u126 Z3204 126)⟩,⟨Z335,(R u21 Z1132 21),Z2017,Z3496⟩,⟨(R Z613 u75 75),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u112 Z2470 112),Z3825⟩,⟨Z794,Z1574,Z2700,(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4106 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,Z1865,(R Z3261 u125 125)⟩,⟨(R Z379 u136 136),(R u85 Z1170 85),(R u112 Z2057 112),Z3560⟩,⟨Z660,Z1428,(R (R Z2562 u58 58) u178 178),Z3903⟩,⟨Z815,Z1598,(R Z2802 u114 114),Z3993⟩⟩,⟨⟨⟨Z162,(R Z4151 u124 124),Z162,Z162⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),Z3317⟩,⟨(R u42 Z474 42),Z1202,(R u37 Z2296 37),Z3644⟩,⟨(R Z697 u142 142),Z1500,(R Z2643 u113 113),Z3927⟩,⟨Z883,(R (R Z1631 u28 28) u160 160),Z2849,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4047 u90 90) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R u42 Z1727 42),Z2910⟩,⟨(R Z272 u5 5),(R u85 Z1105 85),(R u37 Z1972 37),Z3422⟩,⟨Z565,Z1233,(R Z2406 u48 48),Z3757⟩,⟨Z765,Z1554,Z2663,Z3955⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,Z1810,Z3215⟩,⟨Z353,(R u21 Z1142 21),(R Z2033 u48 48),Z3505⟩,⟨Z617,(R u11 Z1353 11),(R u112 Z2483 112),Z3868⟩,⟨(R Z803 u48 48),Z1583,(R u37 (R u21 Z2720 21) 37),Z3977⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4110,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1036,Z1869,Z3271⟩,⟨Z405,Z1188,(R (R (R u42 (R Z2139 u41 41) 42) u44 44) u170 170),Z3603⟩,⟨Z672,(R (R Z1446 u90 90) u124 124),Z2594,Z3913⟩,⟨Z820,Z1608,Z2814,Z4004⟩⟩,⟨⟨⟨Z172,(R Z4156 u124 124),Z172,Z172⟩,(R u85 Z1066 85),(R u37 Z1907 37),Z3322⟩,⟨(R u42 Z479 42),Z1216,Z2329,Z3661⟩,⟨Z720,Z1511,Z2647,Z3934⟩,⟨Z898,Z1640,Z2858,(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R Z1735 u33 33),(R u57 Z2927 57)⟩,⟨Z293,(R u85 Z1109 85),(R u101 Z1986 101),Z3445⟩,⟨Z576,(R u57 Z1245 57),(R u112 Z2417 112),Z3810⟩,⟨(R Z775 u75 75),Z1560,Z2667,Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1013 u28 28) u148 148),Z1819,(R (R Z3232 u59 59) u191 191)⟩,⟨Z364,(R Z1154 u151 151),(R u112 Z2045 112),Z3521⟩,⟨(R Z640 u5 5),Z1372,(R u112 Z2487 112),Z3892⟩,⟨(R u112 Z807 112),Z1587,Z2765,Z3982⟩⟩,⟨⟨⟨Z152,(R Z4142 u114 114),Z152,Z152⟩,Z1040,(R u37 Z1876 37),(R u126 Z3292 126)⟩,⟨(R u65 Z437 65),Z1193,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3609⟩,⟨Z681,(R u21 Z1455 21),(R (R Z2615 u59 59) u179 179),Z3918⟩,⟨Z824,Z1620,Z2829,Z4008⟩⟩,⟨⟨⟨Z177,(R Z4162 u124 124),Z177,Z177⟩,Z1076,(R u37 Z1912 37),Z3327⟩,⟨(R (R Z509 u90 90) u106 106),Z1221,(R u126 (R u112 Z2358 112) 126),Z3668⟩,⟨Z724,(R Z1524 u62 62),Z2651,Z3939⟩,⟨Z903,Z1647,Z2875,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4037 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z934 u90 90) u114 114),Z1657,(R Z2885 u184 184)⟩,⟨Z184,(R u21 Z1082 21),(R u101 Z1941 101),Z3372⟩,⟨(R u43 (R u11 Z522 11) 43),Z1226,(R u126 Z2375 126),Z3742⟩,⟨Z734,(R u126 Z1536 126),Z2656,(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4061,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,(R u43 Z1773 43),(R Z3129 u62 62)⟩,⟨Z331,Z1129,(R u101 Z2000 101),Z3475⟩,⟨Z607,Z1296,(R u112 Z2466 112),Z3821⟩,⟨Z788,Z1569,(R (R Z2694 u114 114) u124 124),Z3966⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4096,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1022,(R (R Z1843 u44 44) u164 164),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z376 u136 136),(R u85 Z1167 85),(R u112 Z2054 112),Z3547⟩,⟨Z648,(R (R (R Z1393 u75 75) u89 89) u123 123),Z2551,Z3900⟩,⟨(R u112 Z812 112),Z1595,(R u126 Z2793 126),Z3987⟩⟩,⟨⟨⟨Z159,Z4148,Z159,Z159⟩,(R u21 Z1052 21),(R u101 Z1891 101),(R u126 (R u112 Z3304 112) 126)⟩,⟨Z471,Z1199,(R u37 Z2284 37),Z3637⟩,⟨Z691,(R u85 Z1475 85),Z2627,(R Z3923 u90 90)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1628 u28 28) u160 160),Z2839,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z4044 u90 90),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z944,Z1712,Z2906⟩,⟨Z261,(R Z1102 u150 150),(R u37 Z1969 37),Z3388⟩,⟨(R u43 (R u11 Z531 11) 43),Z1230,(R u43 Z2399 43),Z3749⟩,⟨(R Z748 u143 143),(R u126 Z1546 126),Z2660,Z3949⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4067,(R u1 Z45 1),(R u1 Z45 1)⟩,Z985,(R Z1788 u33 33),(R u126 (R Z3208 u125 125) 126)⟩,⟨Z343,(R u21 Z1133 21),Z2023,Z3498⟩,⟨(R Z614 u75 75),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u112 Z2473 112),Z3854⟩,⟨(R Z799 u48 48),Z1575,(R u37 (R u21 Z2710 21) 37),Z3974⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1033,Z1866,(R (R Z3263 u123 123) u125 125)⟩,⟨Z401,(R u85 Z1171 85),Z2060,Z3598⟩,⟨(R Z669 u69 69),Z1437,(R (R Z2563 u58 58) u178 178),Z3905⟩,⟨(R u112 Z816 112),Z1599,Z2806,Z3994⟩⟩,⟨⟨⟨Z163,Z4153,Z163,Z163⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),Z3318⟩,⟨(R u42 Z475 42),Z1206,(R (R Z2299 u41 41) u173 173),Z3645⟩,⟨Z702,Z1501,(R (R Z2644 u113 113) u123 123),Z3928⟩,⟨Z894,(R (R Z1632 u28 28) u160 160),Z2850,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4049 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,(R u42 Z1729 42),Z2911⟩,⟨Z284,(R u85 Z1106 85),(R u37 Z1973 37),Z3424⟩,⟨(R u11 Z566 11),Z1234,(R u112 Z2411 112),Z3769⟩,⟨(R Z771 u75 75),Z1556,Z2664,Z3956⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,Z995,(R Z1813 u107 107),Z3225⟩,⟨Z354,(R u21 Z1143 21),(R Z2035 u48 48),Z3506⟩,⟨Z621,(R u11 Z1355 11),(R u112 Z2484 112),Z3870⟩,⟨Z804,Z1584,(R u101 (R u85 Z2736 85) 101),(R Z3978 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4111 u124 124),Z141,Z141⟩,Z1037,Z1870,Z3273⟩,⟨Z406,Z1189,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3604⟩,⟨Z676,Z1447,Z2606,Z3914⟩,⟨(R u112 Z821 112),Z1609,Z2815,Z4005⟩⟩,⟨⟨⟨Z174,(R Z4157 u124 124),Z174,Z174⟩,(R u85 Z1068 85),(R u37 Z1908 37),Z3323⟩,⟨Z480,Z1217,(R u42 Z2336 42),Z3663⟩,⟨Z721,Z1512,Z2648,Z3935⟩,⟨Z899,Z1641,Z2859,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4057 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,(R (R Z1759 u106 106) u114 114),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨(R Z296 u69 69),(R u85 Z1110 85),(R u101 Z1987 101),Z3446⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u57 Z1248 57),(R u112 Z2418 112),Z3813⟩,⟨Z777,Z1561,Z2679,Z3962⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,(R (R Z1014 u28 28) u148 148),Z1822,(R (R Z3233 u59 59) u191 191)⟩,⟨Z365,(R u85 Z1156 85),(R u112 Z2046 112),Z3522⟩,⟨(R Z643 u5 5),(R (R Z1388 u75 75) u89 89),(R u57 Z2490 57),Z3895⟩,⟨Z808,Z1588,Z2766,(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z154,(R Z4143 u114 114),Z154,Z154⟩,Z1041,(R u37 Z1879 37),(R u126 (R u112 Z3293 112) 126)⟩,⟨Z459,Z1194,(R u112 Z2267 112),Z3612⟩,⟨Z684,(R u21 Z1456 21),(R (R Z2616 u59 59) u179 179),Z3919⟩,⟨Z830,Z1621,Z2830,Z4009⟩⟩,⟨⟨⟨Z178,Z4164,Z178,Z178⟩,(R u21 Z1077 21),(R u37 Z1913 37),Z3328⟩,⟨(R (R Z510 u90 90) u106 106),Z1222,(R u126 Z2365 126),Z3670⟩,⟨(R u11 Z725 11),(R Z1525 u62 62),Z2652,Z3940⟩,⟨Z904,Z1650,(R Z2880 u184 184),(R Z4031 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4038 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,Z936,Z1658,Z2888⟩,⟨Z185,(R u21 Z1083 21),Z1958,Z3375⟩,⟨(R u43 (R u11 Z525 11) 43),Z1227,Z2382,Z3745⟩,⟨(R u11 Z735 11),Z1540,Z2657,Z3945⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4062 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z980,(R u43 Z1774 43),(R u126 (R u122 Z3197 122) 126)⟩,⟨Z333,(R u21 Z1130 21),Z2009,Z3488⟩,⟨Z611,Z1305,(R u112 Z2467 112),Z3823⟩,⟨Z789,Z1571,(R (R Z2697 u114 114) u124 124),Z3968⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R Z4098 u124 124),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1023,(R (R Z1844 u44 44) u164 164),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z377 u136 136),(R u85 Z1168 85),(R u112 Z2055 112),Z3557⟩,⟨Z654,Z1425,Z2557,(R Z3901 u90 90)⟩,⟨(R u112 Z813 112),Z1596,(R u126 Z2794 126),Z3988⟩⟩,⟨⟨⟨Z160,Z4149,Z160,Z160⟩,(R u21 Z1053 21),(R u101 Z1892 101),(R u126 Z3305 126)⟩,⟨(R u42 Z472 42),Z1200,(R u37 Z2285 37),Z3639⟩,⟨(R Z692 u142 142),(R u85 Z1487 85),(R (R Z2641 u113 113) u123 123),Z3924⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1629 u28 28) u160 160),Z2840,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4045 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u42 Z1723 42),Z2907⟩,⟨Z262,(R u85 Z1103 85),(R u37 Z1970 37),Z3412⟩,⟨(R u43 (R u11 Z532 11) 43),Z1231,(R u43 Z2400 43),Z3752⟩,⟨Z754,(R Z1547 u90 90),Z2661,(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4071 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,Z1797,Z3211⟩,⟨(R Z349 u69 69),(R u21 Z1140 21),Z2030,Z3500⟩,⟨(R Z615 u75 75),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 Z2478 112),Z3865⟩,⟨(R Z800 u48 48),Z1580,(R u37 (R u21 Z2716 21) 37),Z3975⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1034,Z1867,Z3264⟩,⟨Z403,Z1182,(R u42 Z2135 42),Z3601⟩,⟨(R Z670 u69 69),(R (R Z1442 u90 90) u124 124),(R (R Z2565 u58 58) u178 178),Z3906⟩,⟨(R u112 Z818 112),Z1600,Z2811,(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z164,Z4154,Z164,Z164⟩,(R u85 Z1061 85),Z1905,Z3319⟩,⟨(R u42 Z477 42),Z1213,(R u101 Z2304 101),Z3649⟩,⟨Z704,Z1503,(R Z2645 u123 123),(R Z3932 u114 114)⟩,⟨Z896,Z1634,Z2855,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,Z959,(R u42 Z1730 42),(R u57 Z2923 57)⟩,⟨Z287,(R u85 Z1107 85),(R Z1983 u167 167),Z3427⟩,⟨(R u11 Z567 11),(R u57 Z1239 57),(R u112 Z2412 112),Z3773⟩,⟨(R Z772 u75 75),Z1557,Z2665,Z3957⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4075,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,(R Z1817 u107 107),Z3226⟩,⟨Z359,(R u21 Z1144 21),(R u112 Z2042 112),Z3517⟩,⟨Z634,(R u11 Z1358 11),(R u112 Z2485 112),Z3871⟩,⟨Z805,Z1585,(R u101 (R u85 Z2742 85) 101),Z3980⟩⟩,⟨⟨⟨Z149,Z4113,Z149,Z149⟩,Z1038,(R u37 Z1873 37),Z3282⟩,⟨(R u11 (R u1 Z408 1) 11),Z1190,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3606⟩,⟨Z677,(R u21 Z1449 21),Z2610,(R Z3915 u124 124)⟩,⟨(R u112 Z822 112),Z1614,Z2824,Z4006⟩⟩,⟨⟨⟨Z175,Z4160,Z175,Z175⟩,(R u85 Z1073 85),(R u37 Z1910 37),Z3325⟩,⟨Z486,Z1219,(R u42 Z2347 42),Z3665⟩,⟨Z722,Z1514,Z2649,Z3936⟩,⟨Z900,Z1643,Z2863,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4058,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R (R Z1763 u106 106) u114 114),(R u57 Z3117 57)⟩,⟨Z308,(R u85 Z1111 85),(R u101 Z1995 101),Z3469⟩,⟨Z604,Z1256,Z2424,Z3816⟩,⟨Z780,Z1562,Z2680,Z3963⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R Z4088 u114 114),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R (R Z1015 u28 28) u148 148),Z1825,(R (R Z3234 u59 59) u191 191)⟩,⟨Z370,(R u85 Z1157 85),(R u112 Z2048 112),Z3524⟩,⟨(R Z644 u5 5),(R (R Z1389 u89 89) u123 123),(R Z2511 u33 33),Z3896⟩,⟨Z809,Z1589,(R Z2774 u62 62),(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z155,(R Z4144 u114 114),Z155,Z155⟩,(R u21 Z1044 21),(R u37 Z1880 37),(R u126 Z3294 126)⟩,⟨(R u42 Z463 42),Z1195,(R (R (R Z2273 u106 106) u107 107) u124 124),Z3613⟩,⟨Z687,(R u21 Z1462 21),(R (R Z2618 u59 59) u179 179),Z3920⟩,⟨(R u21 (R u1 Z836 1) 21),Z1622,Z2832,Z4010⟩⟩,⟨⟨⟨Z180,(R Z4166 u124 124),Z180,Z180⟩,(R u21 Z1078 21),(R u37 Z1914 37),Z3351⟩,⟨(R u43 (R u11 Z516 11) 43),Z1223,(R u126 (R u112 Z2369 112) 126),Z3690⟩,⟨(R u11 Z729 11),(R Z1526 u62 62),Z2653,Z3941⟩,⟨Z906,Z1654,(R Z2881 u184 184),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4042 u90 90) u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,Z941,(R u101 (R u65 Z1692 65) 101),Z2898⟩,⟨Z186,(R u21 Z1084 21),(R u37 Z1959 37),Z3384⟩,⟨(R u43 (R u11 Z528 11) 43),Z1228,(R u43 Z2394 43),Z3746⟩,⟨(R u11 Z736 11),(R u126 Z1541 126),Z2658,Z3946⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4064,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,(R u43 Z1782 43),(R u126 (R u122 Z3203 122) 126)⟩,⟨Z334,(R u21 Z1131 21),Z2011,Z3495⟩,⟨(R Z612 u75 75),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u112 Z2469 112),Z3824⟩,⟨Z791,Z1573,(R (R Z2699 u114 114) u124 124),Z3969⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1024,Z1864,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z378 u136 136),(R u85 Z1169 85),Z2056,Z3559⟩,⟨Z656,Z1426,Z2560,Z3902⟩,⟨Z814,Z1597,(R u126 Z2799 126),Z3992⟩⟩,⟨⟨⟨Z161,Z4150,Z161,Z161⟩,(R u21 Z1057 21),(R u101 Z1896 101),(R u126 (R u112 Z3306 112) 126)⟩,⟨Z473,Z1201,(R u37 Z2290 37),Z3641⟩,⟨(R Z695 u142 142),(R (R Z1496 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3925⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1630 u160 160),Z2841,(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z946,(R u42 Z1726 42),Z2909⟩,⟨(R Z270 u5 5),(R u85 Z1104 85),(R u37 Z1971 37),Z3415⟩,⟨(R u11 Z533 11),Z1232,(R u43 Z2401 43),Z3756⟩,⟨Z764,Z1553,Z2662,Z3954⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,Z990,Z1801,Z3214⟩,⟨(R Z352 u69 69),(R u21 Z1141 21),(R Z2032 u48 48),Z3501⟩,⟨(R Z616 u75 75),Z1341,(R u112 Z2482 112),Z3866⟩,⟨(R Z801 u48 48),Z1582,(R u37 (R u21 Z2719 21) 37),Z3976⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1035,Z1868,Z3269⟩,⟨Z404,Z1187,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3602⟩,⟨Z671,(R (R Z1444 u90 90) u124 124),(R (R Z2567 u58 58) u178 178),(R Z3910 u114 114)⟩,⟨(R u112 Z819 112),Z1606,Z2813,(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z165,Z4155,Z165,Z165⟩,(R u85 Z1064 85),(R u37 Z1906 37),Z3321⟩,⟨(R u42 Z478 42),Z1215,(R (R Z2325 u105 105) u125 125),Z3651⟩,⟨Z719,Z1506,(R (R Z2646 u113 113) u123 123),Z3933⟩,⟨Z897,Z1637,Z2856,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,Z960,(R u42 Z1732 42),(R u57 Z2925 57)⟩,⟨Z290,(R u85 Z1108 85),(R u101 Z1985 101),Z3428⟩,⟨(R u11 Z570 11),(R u57 Z1242 57),(R u112 Z2416 112),Z3774⟩,⟨(R Z773 u75 75),Z1558,Z2666,(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4076 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1011 u28 28) u148 148),Z1818,Z3231⟩,⟨Z360,(R u21 Z1145 21),Z2043,Z3519⟩,⟨(R Z639 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u112 Z2486 112),Z3872⟩,⟨Z806,Z1586,Z2753,Z3981⟩⟩,⟨⟨⟨Z151,(R Z4141 u114 114),Z151,Z151⟩,Z1039,(R u37 Z1875 37),(R (R Z3288 u48 48) u62 62)⟩,⟨(R u11 (R u1 Z420 1) 11),Z1191,(R u43 (R u11 Z2188 11) 43),Z3608⟩,⟨Z678,(R u21 Z1452 21),Z2613,Z3917⟩,⟨(R u112 Z823 112),Z1615,Z2827,Z4007⟩⟩,⟨⟨⟨Z176,Z4161,Z176,Z176⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),Z3326⟩,⟨Z496,Z1220,(R (R Z2353 u48 48) u62 62),Z3666⟩,⟨Z723,Z1517,Z2650,(R Z3937 u124 124)⟩,⟨Z901,Z1644,Z2874,Z4029⟩⟩⟩,⟨⟨⟨⟨Z35,Z4059,Z35,Z35⟩,Z970,Z1765,(R u57 Z3118 57)⟩,⟨(R Z323 u5 5),(R u85 Z1112 85),(R u101 Z1996 101),Z3470⟩,⟨Z605,Z1293,Z2428,Z3817⟩,⟨Z783,Z1563,Z2683,(R Z3964 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1020,(R (R Z1839 u44 44) u164 164),(R (R Z3236 u59 59) u191 191)⟩,⟨Z371,(R u85 Z1159 85),Z2049,Z3525⟩,⟨Z645,(R (R (R Z1390 u75 75) u89 89) u123 123),Z2547,Z3897⟩,⟨(R u112 Z810 112),Z1591,(R Z2777 u62 62),Z3985⟩⟩,⟨⟨⟨Z157,(R (R Z4145 u114 114) u124 124),Z157,Z157⟩,(R u21 Z1046 21),(R u37 Z1885 37),(R u112 Z3298 112)⟩,⟨(R u42 Z466 42),Z1196,Z2276,Z3632⟩,⟨Z688,(R u21 Z1467 21),(R (R Z2619 u59 59) u179 179),Z3921⟩,⟨(R u21 (R u1 Z842 1) 21),Z1626,Z2837,(R Z4011 u124 124)⟩⟩,⟨⟨Z181,(R u21 Z1080 21),(R u101 Z1934 101),Z3352⟩,⟨(R u43 (R u11 Z519 11) 43),Z1224,(R u112 Z2370 112),Z3694⟩,⟨(R u11 Z730 11),Z1529,Z2654,Z3942⟩,⟨Z908,Z1655,(R Z2882 u184 184),(R Z4034 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
