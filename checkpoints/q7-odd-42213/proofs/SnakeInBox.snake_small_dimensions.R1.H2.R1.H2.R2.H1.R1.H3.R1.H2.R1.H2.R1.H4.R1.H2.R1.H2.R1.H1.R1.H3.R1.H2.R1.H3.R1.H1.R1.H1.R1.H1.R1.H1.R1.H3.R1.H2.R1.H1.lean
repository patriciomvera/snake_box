import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1562534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10603487262) (lf 57349) (lf 57349)) (lf 10805813393) (lf 47834058006599) (lf 2056403)) (node (node (lf 92919001325703) (lf 12080513076) (lf 92919001325703) (lf 92919001325703)) (lf 97318121824421) (lf 14027448463) (lf 3391773)) (node (node (lf 46732801122309) (lf 15301738596) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 1761433) (lf 3490125)) (node (lf 50029859676187) (lf 68723570810909) (lf 16040648871) (lf 3473789))) (node (node (node (lf 2483101701) (lf 11274616867) (lf 2483101701) (lf 2483101701)) (lf 55528088969221) (lf 12101424440460528091144) (lf 138004414546106)) (node (node (lf 95118293082253) (lf 13423370312) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430754) (lf 53331750363153) (lf 3424553)) (node (lf 1237015) (lf 1387141674136125476) (lf 9224371956933029675162) (lf 3440987)) (node (lf 10478020865789331144716) (lf 69823216672815) (lf 1941739) (lf 100065222246416))) (node (node (node (lf 1543577607) (lf 15302156388) (lf 1543577607) (lf 1543577607)) (lf 6641602578041397330052) (lf 1794255) (lf 3227907)) (node (node (lf 7674638247921714299016) (lf 116561655005256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218125) (lf 14698569875) (lf 3522869)) (node (lf 100615582834835) (lf 11437260579116744491030) (lf 69825364418639) (lf 3424613)) (node (lf 52231030431771) (lf 1548449) (lf 1957999) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 11275075624) (lf 13356032135) (lf 13356032135)) (lf 100617059360903) (lf 15906611405) (lf 3211535)) (node (node (lf 14161240211) (lf 14228111444) (lf 14161240211) (lf 14161240211)) (lf 12819226767) (lf 1761367) (lf 3227973)) (node (lf 18143619768341) (lf 8254890043) (lf 59930162520133) (lf 3441009)) (node (lf 53328528793629) (lf 55530236715013) (lf 13577312605488510992432) (lf 10940022812)))) (node (node (node (node (lf 1204357) (lf 100066161770526) (lf 1204357) (lf 1204357)) (lf 319523) (lf 13893181639) (lf 1728691)) (node (node (lf 110510650499205) (lf 13087719478) (lf 110510650499205) (lf 110510650499205)) (lf 96768366002340) (lf 16040845519) (lf 3211553)) (node (node (lf 99516339626131) (lf 1925232) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 117661972889752) (lf 3391829)) (node (lf 87421711769747) (lf 12685107381) (lf 15973531814) (lf 3383707))) (node (node (node (lf 4630814725) (lf 12214255651) (lf 4630814725) (lf 4630814725)) (lf 88255274378863047984037892) (lf 13490512069) (lf 208915598884924)) (node (node (lf 9961593105863934074886) (lf 14362894422) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315267629) (lf 114912791199944) (lf 3162411)) (node (lf 17044108140551) (lf 1387141674136010772) (lf 121510666272924) (lf 3375457)) (node (lf 103914386137229) (lf 11732696719070832476190) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 1335408) (lf 2617434119) (lf 2617434119)) (lf 8412526040113556504708) (lf 5436448837) (lf 3326211)) (node (node (lf 1204243) (lf 13422649416) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 186922681647172) (lf 3473719)) (node (lf 100615582834823) (lf 11437512784544503480342) (lf 122610245099679) (lf 3228009)) (node (lf 88521357615255) (lf 581699) (lf 13503584176538449985582) (lf 109961363914776))) (node (node (node (lf 40133852209159) (lf 11275305000) (lf 40133852209159) (lf 40133852209159)) (lf 6715398561535624495238) (lf 5436465223) (lf 3178773)) (node (node (lf 29138736029715) (lf 15772336214) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 12618104422856248672326) (lf 3342663)) (node (lf 10330320810210796666888) (lf 12685107379) (lf 13134568226422340206628) (lf 3359091)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 1007735) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 117658348077086) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 13893165191) (lf 7986667575)) (node (node (lf 110512261243017) (lf 12214599734) (lf 110512261243017) (lf 110512261243017)) (lf 483375) (lf 1712209) (lf 3309861)) (node (node (lf 99516339658901) (lf 1925246) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 8255135771) (lf 3539285)) (node (lf 102815008776339) (lf 12685058205) (lf 57731139051561) (lf 3506559))) (node (node (node (lf 11074084997) (lf 13423108168) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 13490495625) (lf 14093884496544902529118)) (node (node (lf 113810124972175) (lf 15302418532) (lf 113810124972175) (lf 113810124972175)) (lf 7315234829) (lf 5839167571) (lf 3309867)) (node (lf 47830433718279) (lf 103366241173668) (lf 53332690034719) (lf 3490145)) (node (lf 8117288054694580748428) (lf 12819292319) (lf 68727060930605) (lf 9664593936))) (node (node (node (lf 10134560903) (lf 1335422) (lf 10134560903) (lf 10134560903)) (lf 10846892702916925472774) (lf 7315496973) (lf 3457285)) (node (node (lf 10134659219) (lf 13422805064) (lf 10134659219) (lf 10134659219)) (lf 4228243471) (lf 186922681532436) (lf 3244349)) (node (lf 118209782145171) (lf 104465887019174) (lf 193520556818512) (lf 3162479)) (node (lf 122606218043535) (lf 1630403) (lf 62129856946257) (lf 125354526933016))) (node (node (node (lf 40134925950981) (lf 13087703092) (lf 40134925950981) (lf 40134925950981)) (lf 57727112241161) (lf 7449731143) (lf 3424537)) (node (node (lf 15944596496389) (lf 15301640288) (lf 15944596496389) (lf 15944596496389)) (lf 11216124826914795126800) (lf 12618104422856248573974) (lf 3457353)) (node (lf 1261025489527668744) (lf 16845889723) (lf 130307497435301) (lf 3252619)) (node (lf 10625756950164884652048) (lf 125907571875973) (lf 1007715) (lf 117658213859356)))) (node (node (node (node (lf 873787397950718084) (lf 15771877406) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 57729259987013) (lf 8389615675)) (node (node (lf 9887797121270329483268) (lf 12214730806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433763) (lf 53331750395977) (lf 3309863)) (node (lf 117110136348821) (lf 6863008549520194945170) (lf 14967070931) (lf 3473751)) (node (lf 33537051025429) (lf 34638576148511) (lf 893035) (lf 86871082516496))) (node (node (node (lf 11074183301) (lf 14362632278) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 1695949) (lf 14093884494345342271550)) (node (node (lf 927837191354310790) (lf 1015875) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 5839151123) (lf 3391797)) (node (lf 47830836371463) (lf 103366241058964) (lf 69825498701903) (lf 3309923)) (node (lf 8117414157133615890572) (lf 1564861) (lf 110016382146554406048989228) (lf 86871619387416))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 11745435815) (lf 15906513101) (lf 3383707)) (node (node (lf 10403111059) (lf 14227955796) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 14832804037) (lf 3350935)) (node (lf 118209782145159) (lf 855784546461073558) (lf 1859683) (lf 3309935)) (node (lf 8191210140627843104910) (lf 46734412161093) (lf 62129722695761) (lf 10201563160))) (node (node (node (lf 40134926082057) (lf 12080382004) (lf 40134926082057) (lf 40134926082057)) (lf 89464347790445215167578120) (lf 100949364644900102929432590) (lf 3195163)) (node (node (lf 46730922074117) (lf 1015904) (lf 46730922074117) (lf 46730922074117)) (lf 11879686313) (lf 122609976533143) (lf 3195211)) (node (lf 10268876937) (lf 1548349) (lf 129757741613220) (lf 3375485)) (node (lf 88521357598865) (lf 7822338331541218279556) (lf 811059) (lf 15771861020))))) (node (node (node (node (node (lf 155655) (lf 10940039198) (lf 155655) (lf 155655)) (lf 10805780625) (lf 47833655336967) (lf 2056371)) (node (node (lf 110512261111943) (lf 12080611380) (lf 110512261111943) (lf 110512261111943)) (lf 92919941079177) (lf 14966972615) (lf 3490077)) (node (node (lf 83417800140907063963435012) (lf 15301836900) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691421747) (lf 1745097) (lf 3359055)) (node (lf 10404224882845128286226) (lf 68723570745373) (lf 15973761222) (lf 3506557))) (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 12101532526851584983048) (lf 68727732019261)) (node (node (lf 112710479126669) (lf 14227767363) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 62127843385361) (lf 3457321)) (node (lf 17044108140563) (lf 1387141674136125460) (lf 121510733455517) (lf 3490139)) (node (lf 10478020867438799912972) (lf 69823216672799) (lf 1958123) (lf 13087408144))) (node (node (node (lf 2617319431) (lf 1925155) (lf 2617319431) (lf 2617319431)) (lf 8412526040113757855906) (lf 1925327) (lf 3252619)) (node (node (lf 7674638256168252850316) (lf 117661166649416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 3359031)) (node (lf 87421443301511) (lf 11437512784544503578662) (lf 52232641437727) (lf 3457381)) (node (lf 52231030431767) (lf 1450145) (lf 69826572574799) (lf 100065759117336))) (node (node (node (lf 7305658333200028598407) (lf 125355600674856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12282355879) (lf 14832738445) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 14362083414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 52232641470535) (lf 3211591)) (node (lf 13745439023113) (lf 4228341787) (lf 59930162520101) (lf 3457393)) (node (lf 53328528793625) (lf 55531042086981) (lf 111225344864161882050265136) (lf 92369446043676)))) (node (node (node (node (lf 1335429) (lf 13087522846) (lf 1335429) (lf 1335429)) (lf 417827) (lf 14430052551) (lf 137454121795762)) (node (node (lf 92919001325701) (lf 109963377180726) (lf 92919001325701) (lf 92919001325701)) (lf 92919873962120) (lf 14966972559) (lf 3293473)) (node (node (lf 117108525670547) (lf 1015915) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 1794139) (lf 3424597)) (node (lf 102815008792731) (lf 12685107357) (lf 130857051930790) (lf 3408255))) (node (node (node (lf 78582687194285503361908741) (lf 12215148598) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88255274414894044026257412) (lf 14027399367) (lf 1711436586065690684)) (node (node (lf 9961593105864873607183) (lf 786499) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 4094009381) (lf 114912791167120) (lf 3195179)) (node (lf 30238650343447) (lf 103915996995749) (lf 1826911) (lf 3408225)) (node (lf 121508719730837) (lf 12819325111) (lf 68727060930661) (lf 9664462864))) (node (node (node (lf 4764917767) (lf 1015843) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 7315529805) (lf 3350935)) (node (node (lf 1543675923) (lf 15772221512) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 186922681647124) (lf 3506487)) (node (lf 118209782161559) (lf 93696104730988573316399126) (lf 122609976598687) (lf 3178861)) (node (lf 87421577519247) (lf 680003) (lf 16040714415) (lf 116558433779736))) (node (node (node (lf 40134925950983) (lf 11275321384) (lf 40134925950983) (lf 40134925950983)) (lf 1384489) (lf 6376005711) (lf 3227925)) (node (node (lf 46730922074131) (lf 14362214486) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 12617996332616565440534) (lf 3375433)) (node (lf 1261025489527685140) (lf 16845873339) (lf 13134550210374361710628) (lf 3391859)) (node (lf 53328528777233) (lf 97926681115943859833552900) (lf 974947) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 10603986974) (lf 1597575) (lf 1597575)) (lf 1466531) (lf 14430036103) (lf 2056315)) (node (node (lf 7379382255801213173892) (lf 125356540198966) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736881380318609442) (lf 53331750412361) (lf 3326245)) (node (node (lf 99516071190661) (lf 1015920) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 12765696389844703002650) (lf 3359063)) (node (lf 981886983818403986) (lf 12684992669) (lf 62129453998121) (lf 3539327))) (node (node (node (lf 13221568645) (lf 14227767331) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 936859236700815496) (lf 14093884496544902529086)) (node (node (lf 96217938911367) (lf 1925187) (lf 96217938911367) (lf 96217938911367)) (lf 11879686309) (lf 6107603027) (lf 3326251)) (node (lf 47832447000599) (lf 103366241173652) (lf 53332690001999) (lf 3514795)) (node (lf 8117414157133615939732) (lf 12819226783) (lf 62129722466349) (lf 9664692240))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 10846928735012479320070) (lf 12249124497688531337228) (lf 3482023)) (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14832804051) (lf 3277117)) (node (lf 100615985488007) (lf 104465887019158) (lf 193520556818464) (lf 3211631)) (node (lf 7010483411371519295630) (lf 1728707) (lf 62129856946225) (lf 10201423896))) (node (node (node (lf 22541666230281) (lf 109963242962996) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 5302181903) (lf 3473689)) (node (node (lf 29139004497941) (lf 876640) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 14430134471) (lf 3490121)) (node (lf 10268893333) (lf 12550824091) (lf 129757741859012) (lf 3449251)) (node (lf 88521357631641) (lf 125908377247941) (lf 1007699) (lf 10469769244)))) (node (node (node (node (lf 1089541) (lf 10604118046) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 44535120437257) (lf 8523833435)) (node (node (lf 9887797121271134814221) (lf 12214829110) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1532079) (lf 62127843418185) (lf 3326247)) (node (lf 117110136283269) (lf 1482805) (lf 16846151899) (lf 3490135)) (node (lf 18143888187405) (lf 69823216705591) (lf 909419) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 786467) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 1794253) (lf 3162371)) (node (node (lf 97316511015053) (lf 1597564) (lf 97316511015053) (lf 97316511015053)) (lf 11611185293) (lf 14698586323) (lf 3424565)) (node (lf 47832447049751) (lf 1499191) (lf 69825498701855) (lf 3342691)) (node (lf 1302559) (lf 1564849) (lf 130307497500845) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 109962437656616) (lf 13355835527) (lf 13355835527)) (lf 100616656707719) (lf 14832738501) (lf 3408135)) (node (node (lf 12013723795) (lf 15772319828) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 14832803989) (lf 3547567)) (node (lf 7895918115861830975622) (lf 1531963) (lf 13060772240729089523746) (lf 3342703)) (node (lf 8191210140627843072142) (lf 55530505183301) (lf 62129722695729) (lf 10201579544))) (node (node (node (lf 84122371432583) (lf 125356405981236) (lf 84122371432583) (lf 84122371432583)) (lf 10920940888539839889416) (lf 14027448519) (lf 3244315)) (node (node (lf 46732801155093) (lf 1032288) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 999917328870719638) (lf 3244363)) (node (lf 720660063086346376) (lf 68723570860085) (lf 16040878279) (lf 3391869)) (node (lf 10805829785) (lf 8412634141899923931268) (lf 679987) (lf 10469900316))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369580261406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 12027628456416746422278) (lf 1859795)) (node (node (lf 84122371432581) (lf 12080627764) (lf 84122371432581) (lf 84122371432581)) (lf 97318121808009) (lf 16040714439) (lf 3522845)) (node (node (lf 86321931657363) (lf 15301853284) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 1745049) (lf 3293521)) (node (lf 10404369013426501156891) (lf 11658617006051033448476) (lf 15973761190) (lf 3539325))) (node (node (node (lf 2483200005) (lf 12080021539) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 12101532530700077023240) (lf 208915598884972)) (node (node (lf 95118293049477) (lf 14228676692) (lf 95118293049477) (lf 95118293049477)) (lf 3288703013) (lf 62128917192721) (lf 3506473)) (node (lf 30238247673875) (lf 1387137825643986964) (lf 121510330736797) (lf 3211615)) (node (lf 86322065875085) (lf 69823216607263) (lf 1925347) (lf 109960827043856))) (node (node (node (lf 4764803079) (lf 1335403) (lf 4764803079) (lf 4764803079)) (lf 8412490009117514285188) (lf 1053962173398220994) (lf 3260675)) (node (node (lf 7674638256168252850312) (lf 13422559304) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 1744981) (lf 3408183)) (node (lf 100615985504407) (lf 11437512784544503578646) (lf 69825364418591) (lf 3506533)) (node (lf 86441664369572614550798358) (lf 104466222547104) (lf 69826572574767) (lf 10201096216))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 11745419399) (lf 15906480269) (lf 3358995)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 16040452239) (lf 65427317907527) (lf 3227975)) (node (lf 18143619768329) (lf 8254873627) (lf 59930162274341) (lf 3482023)) (node (lf 53328528793617) (lf 55531042021381) (lf 13577312605488242360368) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 109961766567966) (lf 1597573) (lf 1597573)) (lf 811043) (lf 13490512007) (lf 8523800663)) (node (node (lf 92919001391241) (lf 116560447045686) (lf 92919001391241) (lf 92919001391241)) (lf 96768366002312) (lf 16040714383) (lf 3178789)) (node (node (lf 117110136283283) (lf 1925244) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 6376087635) (lf 3473749)) (node (lf 120407194837147) (lf 103916399665309) (lf 62129454227529) (lf 3441023))) (node (node (node (lf 9463472261) (lf 1597475) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 13490512009) (lf 208915598770236)) (node (node (lf 87420906365063) (lf 1597536) (lf 87420906365063) (lf 87420906365063)) (lf 7315234853) (lf 114912656949392) (lf 3244331)) (node (lf 47830836387863) (lf 99517816152213) (lf 53332690034775) (lf 3440993)) (node (lf 121508719730829) (lf 12819325087) (lf 62129722662989) (lf 125353990062096))) (node (node (node (lf 4765048839) (lf 1335420) (lf 4765048839) (lf 4765048839)) (lf 30239724216359) (lf 7315497029) (lf 3416479)) (node (node (lf 5570224147) (lf 13422690376) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 1531270608053633044) (lf 3522871)) (node (lf 100615985488019) (lf 105015642841255) (lf 122610177982670) (lf 3195245)) (node (lf 105014032031887) (lf 811075) (lf 131407344681134) (lf 117657945423896))) (node (node (node (lf 22541666164741) (lf 100067638165556) (lf 22541666164741) (lf 22541666164741)) (lf 22542605918217) (lf 7449747535) (lf 3375385)) (node (node (lf 46731190509587) (lf 14362312790) (lf 46731190509587) (lf 46731190509587)) (lf 62125695672361) (lf 12618104422856248672278) (lf 3408201)) (node (lf 1261021641035644936) (lf 12819325107) (lf 13134568224772871192612) (lf 3424627)) (node (lf 53328528744465) (lf 125907840344261) (lf 974931) (lf 109961632350236)))) (node (node (node (node (lf 1335443) (lf 125354929586206) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 7896134315035445444742) (lf 8523849851)) (node (node (lf 7379454313395251101828) (lf 12214689846) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433773) (lf 62127843434569) (lf 3211559)) (node (node (lf 99516339626117) (lf 1032304) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 14967087323) (lf 3408215)) (node (lf 981886983952621714) (lf 103915996946589) (lf 1621353596925313064) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 14228414548) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 745549) (lf 14093884496544902398014)) (node (node (lf 113811198828687) (lf 917571) (lf 113811198828687) (lf 113811198828687)) (lf 12685025453) (lf 5704933395) (lf 3178801)) (node (lf 47830836371475) (lf 99517749035156) (lf 69825498701911) (lf 3539297)) (node (lf 8117414157133615939724) (lf 105015911309471) (lf 68726792429645) (lf 9664708624))) (node (node (node (lf 13355786375) (lf 100066832859176) (lf 13355786375) (lf 13355786375)) (lf 100617059377319) (lf 14027432133) (lf 3514795)) (node (node (lf 12013707411) (lf 14227865684) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 14295916741) (lf 3309885)) (node (lf 118208171532423) (lf 100617260679318) (lf 1585320401457250336) (lf 3244399)) (node (lf 8191075032088930599054) (lf 1859779) (lf 62129856913489) (lf 15771828248))) (node (node (node (lf 40133852274697) (lf 116560312827956) (lf 40133852274697) (lf 40133852274697)) (lf 10920688686960707141640) (lf 7449862223) (lf 3490073)) (node (node (lf 46731190542357) (lf 1925216) (lf 46731190542357) (lf 46731190542357)) (lf 97318524493969) (lf 14967038151) (lf 3539273)) (node (lf 10805780631) (lf 16845856923) (lf 129757741858980) (lf 3187075)) (node (lf 88521357631633) (lf 125907840311429) (lf 1007667) (lf 125354795368476)))) (node (node (node (node (lf 872488965) (lf 10604216350) (lf 872488965) (lf 872488965)) (lf 29139809902597) (lf 57729796874249) (lf 8523833403)) (node (node (lf 86321394720901) (lf 12214845494) (lf 86321394720901) (lf 86321394720901)) (lf 1925295) (lf 62128917192781) (lf 3375401)) (node (lf 7822122132367603810436) (lf 33538661834773) (lf 14967070875) (lf 3539287)) (node (lf 33537319477269) (lf 69823216705567) (lf 876643) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 1335392) (lf 13221798021) (lf 13221798021)) (lf 125905692565637) (lf 1925325) (lf 3187075)) (node (node (lf 6493974569610265067656) (lf 1032259) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218149) (lf 14295916691) (lf 3473717)) (node (lf 47832446984199) (lf 34638307680279) (lf 69825364451415) (lf 3375461)) (node (lf 34636831121431) (lf 1564833) (lf 130307833233612) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 116559507521576) (lf 11208417415) (lf 11208417415)) (lf 12282306727) (lf 15906480325) (lf 3244301)) (node (node (lf 14161207443) (lf 14227996756) (lf 14161207443) (lf 14161207443)) (lf 11745419407) (lf 14295802005) (lf 3178821)) (node (lf 7896026202252887867526) (lf 4228358203) (lf 1876195) (lf 3375473)) (node (lf 8191210140077751713934) (lf 55531042054213) (lf 62129722499121) (lf 86871887822876))) (node (node (node (lf 92918464454791) (lf 12080472116) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331929608) (lf 14966989007) (lf 3277083)) (node (node (lf 46731190509573) (lf 15301697636) (lf 46731190509573) (lf 46731190509573)) (lf 11879686289) (lf 1761493) (lf 3293515)) (node (lf 1269787) (lf 68723570860061) (lf 16040878247) (lf 3416479)) (node (lf 10805829777) (lf 8412670172895966150788) (lf 13651140118577370775602) (lf 10469998620))))) (node (node (node (node (node (lf 1106053) (lf 98966650126366) (lf 1106053) (lf 1106053)) (lf 303139) (lf 12027664488512300269574) (lf 1859763)) (node (node (lf 92918464454789) (lf 12214362166) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 13893165199) (lf 3522847)) (node (node (lf 99516071190675) (lf 917611) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 1646745) (lf 3375445)) (node (lf 10404369013426501148690) (lf 11658900734477227884572) (lf 15168225446) (lf 3359103))) (node (node (node (lf 4630683653) (lf 12080930868) (lf 4630683653) (lf 4630683653)) (lf 88253503491431971867082756) (lf 12101532530700077006856) (lf 1711436586065690684)) (node (node (lf 918828891648401540) (lf 14362001475) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094042157) (lf 101553901283135817486237712) (lf 3522857)) (node (lf 47830433718291) (lf 11363464594523139899412) (lf 121510666338508) (lf 3318163)) (node (lf 103914386186381) (lf 11732412989545260630046) (lf 2056427) (lf 116557896908816))) (node (node (node (lf 1543626759) (lf 917539) (lf 1543626759) (lf 1543626759)) (lf 8412526037914533249156) (lf 1679437) (lf 3293443)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 46734814781461) (lf 3424567)) (node (lf 118208171548823) (lf 11437512780695877238806) (lf 105785658228184424664121374) (lf 3539301)) (node (lf 86441664369572614550798350) (lf 565315) (lf 13503521126143666798638) (lf 13087473688))) (node (node (node (lf 22541666164743) (lf 11275206696) (lf 22541666164743) (lf 22541666164743)) (lf 12282290311) (lf 1695823) (lf 3522835)) (node (node (lf 15944596496403) (lf 14362173526) (lf 15944596496403) (lf 15944596496403)) (lf 8781505959783715618958) (lf 52232641372183) (lf 3293511)) (node (lf 18143619751945) (lf 12819341499) (lf 13134568226422340206660) (lf 3539313)) (node (lf 18143888220177) (lf 97926090784102505085681668) (lf 13577312604388730732592) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 116558836432926) (lf 1204359) (lf 1204359)) (lf 1351843) (lf 14430101703) (lf 8523800631)) (node (node (lf 110512261177481) (lf 117659958689846) (lf 110512261177481) (lf 110512261177481)) (lf 96768365985928) (lf 8781650092566125265038) (lf 3227941)) (node (node (lf 86321931657349) (lf 1032299) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 6376087579) (lf 3490133)) (node (lf 120407060603027) (lf 12685058221) (lf 62129454227497) (lf 3473791))) (node (node (node (lf 10000343173) (lf 13422362659) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 14027399365) (lf 69826438225983)) (node (node (lf 96217938927759) (lf 15301640259) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 1728595) (lf 3260715)) (node (lf 30238247673863) (lf 103915996881045) (lf 69825498701915) (lf 3473761)) (node (lf 6936696433977169445004) (lf 12819292335) (lf 68727060930637) (lf 9664552976))) (node (node (node (lf 79187223900077411688054791) (lf 1032227) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 30239321546759) (lf 5167947789) (lf 3449251)) (node (node (lf 82814444134824463330082835) (lf 13422788680) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 1531270608053633044) (lf 3178813)) (node (lf 118208171532435) (lf 100617327796375) (lf 53332689952801) (lf 3309933)) (node (lf 122606218076303) (lf 1614019) (lf 62129856946281) (lf 10201333784))) (node (node (node (lf 40133852209157) (lf 12080144436) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663433) (lf 6375989319) (lf 3408153)) (node (node (lf 46732801122323) (lf 14362329174) (lf 46732801122323) (lf 46732801122323)) (lf 62125695639569) (lf 12618104419007622332438) (lf 3424585)) (node (lf 1261025489527685128) (lf 12819325083) (lf 13134568226422339960868) (lf 3506547)) (node (lf 10625473221738958618640) (lf 125908377215173) (lf 974899) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 10604077086) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 1646665) (lf 8389615707)) (node (node (lf 7379454317793297612932) (lf 15772074038) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1532077) (lf 62128917192783) (lf 3227943)) (node (node (lf 117108525670533) (lf 1032316) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 14832853147) (lf 3424599)) (node (lf 1286173) (lf 1564735) (lf 1621357445551554600) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 14362001443) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 12175328519692063703106) (lf 14093884496544365527102)) (node (node (lf 927837190414786694) (lf 1597552) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 6107619411) (lf 3375413)) (node (lf 47832446984211) (lf 846776247694688404) (lf 53332690001951) (lf 3228003)) (node (lf 8117414155484147122316) (lf 105015642808479) (lf 68726792429613) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 11274838056) (lf 10134610055) (lf 10134610055)) (lf 96218610196615) (lf 14832771277) (lf 3547567)) (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 14295916693) (lf 3277119)) (node (lf 118209782210711) (lf 104465886920854) (lf 193520556703776) (lf 3285391)) (node (lf 8191210140627843104918) (lf 1613893) (lf 62129856716849) (lf 10201464856))) (node (node (node (lf 40134926016521) (lf 117659824472116) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331929636) (lf 7449731087) (lf 3522841)) (node (node (lf 29138736029701) (lf 917600) (lf 29138736029701) (lf 29138736029701)) (lf 11879702673) (lf 14430036119) (lf 3162443)) (node (lf 10268893321) (lf 9224227824150620029082) (lf 125909249589412) (lf 3219847)) (node (lf 10805829789) (lf 125908377182341) (lf 811091) (lf 10469859356)))) (node (node (node (node (lf 1409359877) (lf 10604232734) (lf 1409359877) (lf 1409359877)) (lf 55528894308389) (lf 12101532530700077023300) (lf 16846119099)) (node (node (lf 95117487743109) (lf 13422362691) (lf 95117487743109) (lf 95117487743109)) (lf 1532067) (lf 62128917192777) (lf 3408169)) (node (lf 7822230218758660702340) (lf 33538661720085) (lf 14698569883) (lf 3391835)) (node (lf 10478020867438799962132) (lf 34638307647519) (lf 1007723) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 15301640227) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 1695939) (lf 3195139)) (node (node (lf 7674566190327676371080) (lf 1597566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 14430134419) (lf 3506485)) (node (lf 87421443301523) (lf 34638307581975) (lf 52232909938719) (lf 3391845)) (node (lf 52231030448159) (lf 1548465) (lf 130307833036972) (lf 92369177608216))) (node (node (node (lf 13355901063) (lf 117659019165736) (lf 13355901063) (lf 13355901063)) (lf 11342766215) (lf 13758931085) (lf 3293453)) (node (node (lf 12013756563) (lf 14228095060) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 990909030104334484) (lf 3195205)) (node (lf 1253401) (lf 4094124083) (lf 1876069) (lf 3408241)) (node (lf 1318945) (lf 46734143692805) (lf 13577312605488510992464) (lf 10469269532))) (node (node (node (lf 110510650499207) (lf 15772057652) (lf 110510650499207) (lf 110510650499207)) (lf 10920940892388331913224) (lf 16040730831) (lf 3293467)) (node (node (lf 46732801187861) (lf 15772450916) (lf 46732801187861) (lf 46732801187861)) (lf 11879653521) (lf 1761481) (lf 3342667)) (node (lf 32437673631771) (lf 68723570810925) (lf 15235342503) (lf 3441021)) (node (lf 10805813401) (lf 1630279) (lf 2056419) (lf 10470015004))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c448cc7730e59 0xce248ec5531237 0x8e608a8239072a 0xce248fc30d06a5) (w 0x18d2490c1150466 0x183c1d189238c2a 0x249e25884ec924b 0x24a615c82bb035d)) (q (w 0x24ae31285f30991 0x193c329877f0e1a 0x16342b787410e86 0x18d2496c5ab07ba) (w 0x1cfa497c5ed0be6 0x24ce3af89318efa 0x13ae27885ed09d5 0x5bc33686590e26))) (q (q (w 0x13aa49ac53709e3 0x3ec19149378a6e 0xe4419949398606 0x24f63c487129277) (w 0x1b0a49fc4eb0dd6 0x250e33689418f12 0x2516181816b068a 0x14ec492494781f6)) (q (w 0x252e3be877a9293 0x253e312894d8e56 0x254e2da89518aa6 0x2556033806d0009) (w 0xa4c1d0824d0685 0x190c34686ad0452 0x1431d86410c7a 0xb9405b49578c1e)))) (q (q (q (w 0x256e303858492b3 0x19b24aec13302d5 0x17d41a2495f927a 0x1e3436589618c6a) (w 0x1c5c38d864f0caa 0x17bc2fd84ec92c7 0x259e181834492cb 0x624b4c4b10995)) (q (w 0x1e1a4b5c1070226 0x25be3bc896d8f12 0x18342a286290c6a 0x4240d749718c2a) (w 0x252c3af49738312 0x25de2ef862512eb 0x24da4bcc0f30645 0xecc1504937825a))) (q (q (w 0x140c43a497b875a 0x141c460497d90e6 0x1f2a4c0c50512ff 0x260e4c087c90a06) (w 0x1f3c4c2c5071189 0x1a063be8680930f 0x262638987890e0d 0x204a4c5c7770df1)) (q (w 0x1e24394498d83f6 0x15544c8c787131f 0x19643b485fc9327 0x265e3b986ba932b) (w 0x1c224ccc5f70ad5 0x2676395899b8efa 0x13a44cfc98f0e25 0x268e12e85869343))))) (q (q (q (q (w 0x61a4d2c7330e61 0xc921b2c51106ca 0x1c2a288c64d0d72 0x17cc31849a78ee6) (w 0x1b3a4d5c4e91353 0x1e0c31449ad8eea 0x8d447f82a0935f 0x18a4d8c20f045a)) (q (w 0x1ddc33c49b384be 0x26d60ff87dc8cf3 0xa824dbc1f303a5 0xbe415049b9845a) (w 0x26f628388729377 0x1d724dfc1f303a9 0x195434149c18f12 0x270e39485548d07))) (q (q (w 0x10dc35887270df9 0xc4419949c58526 0x624e4c10d138f 0x11dc4d549cb821a) (w 0x8b419c447388e6 0xa4c32586b288ef 0x26ae09d87e68d67 0x96e1d8825b06ad)) (q (w 0x1ae24e6c72b0aad 0x1ccc35f49cf8efa 0x133419289d18e1e 0x141c28088c293a7) (w 0x1d0c3b2870c93ab 0x27662b584cd13af 0x16224edc99d0aad 0x16ac3e849dd84ba)))) (q (q (q (w 0x133e2fd84ce93bf 0x1c3a4f0c9db09a1 0x7cc40949e38e66 0x83c108828a93cb) (w 0x27a630d863493cf 0x1e1a358c6b10525 0x97c14649c19382 0xbe4116828e93d7)) (q (w 0x27be49784ec93db 0x624f8c2f30519 0x62401c8031016 0x22fc44e81490282) (w 0x103c20488c29017 0x265e4cb877e93e7 0x3cc1c086290646 0x27de3b9877e93eb))) (q (q (w 0x23b24e5c11b1395 0x3143d449f98702 0x27f62ba88e493f7 0xa7414d851b0c41) (w 0x27fe4a087788a37 0x280616d82d50789 0x280e08781050031 0x16a42d585750fa1)) (q (w 0x1ae43be869e940b 0x18a44cb8320940f 0x282e22e85be9413 0x120c28ec51d0a99) (w 0x15da506c1db03a6 0xe0450443ef87de 0x10dc4c58752941f 0x3143ca498b8b8e)))))) (q (q (q (q (q (w 0x1dcc38b4a1183be 0x1bba50ac78d1427 0x28663968a178ee6 0x28762aa8a1b884a) (w 0x1b1e3c687730d8d 0x284250fc6350686 0x10942aa806500ee 0x1092508c6eb0e52)) (q (w 0x1cb403b864f0dde 0x7f42aa8a218f2a 0x1ee4511c1db03be 0x1e1c27589490242) (w 0x164c50886590e26 0x96413187bf0f86 0x127c29a82db05aa 0xe741d28292944b))) (q (q (w 0x289e03b8794873b 0x1bac508842505fa 0x28ae3b886409453 0xe74516c0050d5a) (w 0x13ac31a80cd0272 0x1964389878709d2 0xa8400d82a31452 0xc5418987b90032)) (q (w 0xffc1e883531446 0x1f143e987bb0faa 0x277a511c5350c1a 0xf5c2f389df8ae6) (w 0x28a420f82e90b7e 0x1f54375875d1422 0x28462c987d9093e 0x18d409083971445)))) (q (q (q (w 0x1964389878709d6 0x9ac2c982691422 0x1834030821107fe 0x1f6430a849f0a6a) (w 0x288e2b987d09423 0x107c2d485ab07ae 0x193c3bd86ef0c4a 0x28a6395872d0c9a)) (q (w 0x1ee40ed81df0aaa 0x18d44a48121072e 0x1834389878709d6 0x28be30a849f0a6a) (w 0x1964518c7290aa1 0x127c29a8a2f1467 0x15dc15e85be945f 0xaf41474a358ae6))) (q (q (w 0x28c251bc5bf056e 0x18843054a39893e 0x77406f81911477 0x252409083970f72) (w 0x1c4c3c384eb0c6a 0xfdc00c8a390cb2 0x16343e88a3509aa 0x1efc12e87c3145e)) (q (w 0x1f6430a8a251422 0x110421c87d50422 0x1054243847b0906 0x15fc28187c907a2) (w 0x14d430683ff00c2 0x1a8226ac4fd0f9a 0x28963b08a118ee6 0x10dc0028a2b0df5))))) (q (q (q (q (w 0x19643bc86249457 0x28e64d28554945f 0x182c1a983710c41 0x13543eb4a3d862a) (w 0x253e4a7855089ab 0x28fe326877b0c51 0x155c520c94d0c51 0x26e64dc83349487)) (q (w 0x291632c86c3068d 0xc82523c3f71469 0x17c42b44a498606 0x293618683349497) (w 0x13a226ac4d50fb5 0x29463068a4f8a6a 0xf5c1ee85a91445 0x1c1c3bc84c90c4a))) (q (q (w 0x185427487130cb2 0x288e258860d0a6a 0x294e384877d0dd9 0x288c3ed4a55883e) (w 0x15fc1ff87cb0fb2 0x21c1474a2389aa 0x296618782a094af 0x76a52dc3030685)) (q (w 0x87c2b54a5d83be 0x29864c8863494bf 0x1922531c9410dd5 0xadc50546498c96) (w 0x8d42ba828f0aee 0x3940ef89e08c97 0xdd41b580e3078a 0x13dc18b860b06e2)))) (q (q (q (w 0x8dc505c01909e6 0x117415085770502 0x8441e88a370b76 0x282c1504a6580c2) (w 0x15d41408231046e 0x18410883d114ca 0x1f5a505c7cb0faa 0x299e50587d10b1a)) (q (w 0x17cc3128a050fad 0x1934384877b0992 0x19414184210dda 0x1f2c3ec83ff14ce) (w 0x19340ef89cc94cf 0xdac312877b078a 0xc5c305861306e2 0x16a4150801909e6))) (q (q (w 0x15cc1408231046e 0xf5c1ee87d10aee 0x8441e88a67139b 0x1f2c3ec87d500c2) (w 0x8441e889cc94cf 0x27363ec87d500c2 0x16ac1418a0b0fa1 0x13242f98625140a)) (q (w 0x1bb432687090ef6 0xffc3eb89cd083e 0x159a141c7cb0fb2 0x1c2439f84c90bee) (w 0x299c141473f8c9a 0xa0c24f87d68507 0x13543e6857f04b2 0x273608480188507))))))) (q (q (q (q (q (q (w 0x1542505c4f703b5 0x14ec533c791134a 0x28842ab4a699292 0x1ee450581df03fa) (w 0x98c3e187db14d2 0x1f341ff82dd05b6 0x1f5c2c9849f0fb2 0x288651182830f7e)) (q (w 0x28142d5823d0fa1 0x1f4411e8576940b 0x1bb420f83d707ba 0x2814312877b0c9a) (w 0xc5418980190542 0x1f563ea83ff07a2 0x1ee429d8a290aa1 0x13dc3ea83530762))) (q (q (w 0x1f641ff87db0c2a 0x288413487d7093e 0x18410887d70b26 0x13543e587cd0afe) (w 0x1f5651182830f7e 0x18c2502c93d0ef1 0x1e342a886250ba2 0x196432787290ef2)) (q (w 0x185427487130e2e 0x1f64510c60d0a6a 0x277a511c4b10fb6 0x1ccc38d49df8b52) (w 0x572535c6cb1453 0x4244e34a6d81b2 0x29be4908019138f 0xa82538c21f04ed)))) (q (q (q (w 0x288c3eb4a738626 0x1f543e4840b0f9a 0x1f561ff84d50f96 0x1f6c53ac6150c49) (w 0x164c20f83d713be 0xffc3ec82830f7e 0x105c20a84e10afe 0x1dec030848307a2)) (q (w 0x193c377872b0c9a 0x1f5c24f85510e5a 0x1f32141c7d50a56 0xa0c3e4840b1446) (w 0xffc26a87cb0fae 0x135607f84ca8507 0x287a3eac1f71415 0x1854307853b0746))) (q (q (w 0x288e4a6855693bf 0x16442b54a778c4a 0x26842a94a79843e 0x29ee4ce85529343) (w 0x29f6327877f0c49 0x2a062658a7f8e16 0x2262541c61109d1 0x2a0a542c8930b56)) (q (w 0x17b41a14a838962 0x1b0c07d83030996 0x193c38587790cb2 0x127c2ab4a878efe) (w 0x2a2e52085529513 0x2a3640d893711d5 0x24dc547c99f0aa5 0x16ac4fe4a9183c6))))) (q (q (q (q (w 0x283440449fd8b52 0x1554090813303be 0x1c4c396893709d6 0x1bac37786590c9e) (w 0x127c03c8593084a 0x29ac1a34a9387fe 0xc0c54bc4eb152b 0x14d45494a998266)) (q (w 0x183429a8a989527 0x24d609689349533 0x1a9454dc7330de5 0x19da54ec27d084a) (w 0x12942aa46778cae 0x2a8605c80c4953f 0xf74447840b1115 0x2a8e26584d10962))) (q (q (w 0x1f92552c3dd0991 0x269c3bf4aa781ea 0x2aae31284d11553 0x15d42bb85a907ae) (w 0x2abe2f984ca955b 0x19543bf870f0c52 0x2ac635d86bf0c9e 0x2322551caa31125)) (q (w 0xa4c1ee88e70816 0x190c34686ad0452 0x1431d86410c7a 0x2a1c1a383a1025e) (w 0xdec10380291546 0x12d4191832506fe 0xf1c2f685fb0962 0x1aec38584d10996)))) (q (q (q (w 0x1dfc32c864f0d86 0x12559c0fb0ef2 0x24e255ac6430c82 0x1c2c2654ab786f2) (w 0xc8c3bf85fb0c9e 0x108255ccab10c52 0x239255dc4d114a6 0x16ac10b857914a2)) (q (w 0x1afc31283250b52 0x193c32a87130efe 0x1c1c385870f0cb2 0x239255ec6150996) (w 0x2afe2d485ab0ae6 0x85c10f8aad11c9 0x193c35d83251583 0x12c455f86250efe))) (q (q (w 0x293a55ec615157a 0x12c430684cb1312 0xc942fd84ca9587 0x108a562c6b90e12) (w 0xde43144ac78b22 0x2b2e55f88ea9593 0x2b3646385ab1199 0x2b1a567c07302dd)) (q (w 0xf7443d4ac780f2 0x1acc3ad4ad190e6 0x224c1ee888a95a7 0x2b5e226862495ab) (w 0x2b663f180790fd9 0x8441318a7306a5 0x216c1ee886295b7 0x2b7e56a825d15bb)))))) (q (q (q (q (q (w 0xfe421d843d1479 0x15cc2ba803d0032 0x2b8e186833095c3 0x182a350c9190d41) (w 0x2b6c189891986e2 0x2b9613182110542 0x1b32353c6570d4d 0xc4400c46cd8cae)) (q (w 0x2ba6199892115cf 0x214a575c2590541 0x21cc43d85670b22 0x1c2c3a084d101f6) (w 0x2bb6312877f0c9e 0x2bbe43d85ab1101 0x16ac4668a7910cd 0x108c2c9890095e3))) (q (q (w 0x218c579c8c700f2 0x194c376874315e2 0x1344384870d0c9a 0x2bb65768aef01f6) (w 0x220403c85930845 0x3ec376887310a6 0xaf43bd8aad0c9a 0x16842d48ae50c4a)) (q (w 0x17dc57684f715c2 0x8441ff83d1095e 0x102c30a857f00c2 0x2b82578c25d098a) (w 0x2bd61e884f709e6 0x2bde43185ab10cd 0x2bdc192856315e5 0x2bb457785f901f6)))) (q (q (q (w 0x1afc31285a915ea 0x193c32a86ed0efe 0x1c24385870f0c9a 0x8441ff8af10992) (w 0x102c30a857f00c2 0x18ca2b1c25d098a 0x174c1e28aed872e 0x9f42f681df05d2)) (q (w 0x1cb435284cb0aae 0x193c32a87870e12 0x1bbc37986590c9a 0x164c21286eb0dda) (w 0x16ac4638079093e 0xf7446645d38c2a 0x10922e9c5d31202 0x1e4578c49f0b26))) (q (q (w 0x87c463890115e7 0x1c2c26585fb064a 0x193432786ed0d76 0x174c312877b0efe) (w 0x2b7c07d8ab906f2 0x2b7e30a824b15a2 0xaf427b84f315c9 0x2b7c2b985770b42)) (q (w 0xffc19d856307ae 0x6d22b1c40b0afe 0x1f9c40482a10316 0x7a40f183791402) (w 0x17ec2ab832703be 0x132c2308465093e 0x222c07d8a351132 0x85c2d0821110da))))) (q (q (q (q (w 0x2b7e2b98577057a 0x2be607d83030649 0x1f9416e818b0541 0x77c0f481db03ae) (w 0x22044bd8a890422 0x201c4398afb8422 0x1c2c56f894915f2 0x193c3c3872b0d76)) (q (w 0x1dec3bf86590c9a 0x85c15e86250ef2 0x15cc2bb85a10b52 0x21c1fc46bb8c2a) (w 0x8c42ba828f08ba 0x7b4134879f05f2 0x84457d8557052a 0x21cc440849f10fe))) (q (q (w 0x17ec0b18346810f 0x1bbc26484d10842 0x193432786c30e12 0x1ca4395872d0cb2) (w 0x127c5348807010e 0xffc1e888731102 0xf5c26280610496 0x1b02043c60f0d76)) (q (w 0x1c4457c86578cae 0x3ec55684d1042e 0x1aec1eb8615010e 0x215417f80c6810f) (w 0x1e422a845f0f42 0xfe40ef81ed00ca 0x127c01e89e11576 0x222c07d8899155a)))) (q (q (q (w 0x1aec1eb808710da 0xffc1e884f509ee 0x29f2043c4c50c2a 0x1aee551870b150a) (w 0x21fe1e583cd0bf9 0xa453ec49f1575 0x841128901118e 0x190c320887f000a)) (q (w 0x166410382930d5a 0x2be41d0812f024a 0x1afc1a183470c4a 0x195436187690efe) (w 0x1c2c38786590c9e 0xdfc181860f0e0e 0x3ec30a8ab906f6 0xf941ef88c68ed3))) (q (q (w 0x9a41358ab290ff 0x7dc2d58a010c4a 0x231c3f6880d119a 0xde4030824b0422) (w 0x2a8e07d86151572 0x1eb456fc2ff0789 0x5c41a181ed072e 0x287a57dc66f0d8a)) (q (w 0xa4c21b83a10a72 0x2bf630786a90dee 0x2bec1a381650aad 0x2b1432686c50e56) (w 0x2bf431e868d0452 0x127c500826904d6 0x1fd440a890103ee 0xf741ec883f11fa)))))))) (q (q (q (q (q (q (q (w 0xf1c259887f1546 0xffc3b484d10996 0x27d430780610422 0xde4125830313be) (w 0x185455c837b06fe 0x28b4149468d81f6 0x3ec34686ba8ed3 0x1bb420f468d8c2a)) (q (w 0x1dec2c6849f0c9a 0x2bbc56886251102 0x21c346887310f6 0x18542bf83ff0ac6) (w 0x2b8a043c2830816 0x247c57283b90476 0xcc22e83f88ac7 0x8d432585750aee))) (q (q (w 0xa6c57a82688d1b 0xc4421d860b0c42 0xf400c83f9097e 0x8441e885730aea) (w 0x10ec51a4a2d80c2 0x844134829b0c42 0x2a8c0a88ae49547 0x6425f83110c16)) (q (w 0x8442bb823b047e 0x9a414a85be9547 0x13440728aef949a 0x2a8c1eb857108ba) (w 0x18943bf864f0e16 0xf442d085a90d1a 0x13142bf80610422 0x15c604386150816)))) (q (q (q (w 0x8d41fc843d1459 0x10f62b98575007a 0x15fc1e880870ae2 0x155a2b8c40b098a) (w 0xf4421e4a2d9432 0x1e45788914887b 0x1bb4468886b1547 0x184c312877b0c9a)) (q (w 0x6425f83110c16 0x8441ff83d1047e 0x2bba57dc5a900c2 0x15dc22e83f90076) (w 0x10f42d0868d15f6 0x10f6030821107a2 0x19342bb82171589 0x2bc453e86ed07ae))) (q (q (w 0x221403c80fb122a 0x2b1253ec8d110d6 0x2ac41914aef81f6 0x2aec0328a649563) (w 0xffc2ba857707ae 0xdc40ef83c494cb 0xc5c395860b0aae 0x2b1400c82a10c9a)) (q (w 0x8dc140823106f2 0x13cc5328ab1042e 0x245407d8303093e 0x24444688885113a) (w 0x10f453e825d04b2 0x8441ff83d10ae2 0x1314141857f00c2 0x2954268443d8816))))) (q (q (q (q (w 0x24142c6849f07ba 0x21c2b8c8d1122a 0xa0c1ff831b01f6 0xa4a532c43d0816) (w 0x2aa426546ad8d5a 0x17a42f68a80958b 0x132c2f9862495f7 0x2a0257ec7070ef2)) (q (w 0x222a57fc5f50bf6 0x159a580c85b04ba 0xffc2b84b038be2 0x164448045718816) (w 0x1e45788423160b 0x2bc41ee8900960f 0x2bdc5668079160e 0x193c376877f0c4a))) (q (q (w 0x2c26384870b0c9a 0x18a431283790ba5 0x2bc4376864d0ef6 0x185403c83dd1202) (w 0x28040ef81708ba7 0x2c2e1088ae304d2 0xe443f681e902e1 0x1bec21b4b0b9616)) (q (w 0x19042e18643161b 0x2c2c13989550bc2 0x1d7c3a08569042e 0x1dfc326864f0cde) (w 0x163c1f186250ef6 0x20bc46388cd159a 0xf1c12585d31192 0x12d425985f709a2)))) (q (q (q (w 0x2b7430a8b090996 0x9ce30a8b0909a2 0x2da2e9c39114dd 0x7741e2895583fa) (w 0x26c414080d3075a 0x26c618883310666 0xc3c01789ed0541 0x6411983310672)) (q (w 0x1dec31483791362 0x7a42ab872b0c9a 0x127c53488150fea 0x18541ee88ff1202) (w 0xa824d8c2110ba6 0x27b41e28add8712 0x5a41a58065072e 0x190c3208005025e))) (q (q (w 0x1e9437d82ff03fa 0x129429784b5086e 0x155c2a984cb092e 0x19bc395870b101a) (w 0x1e1c326864f1292 0x19643bd877f0d86 0xf8c57e8aff0c4a 0x231c4668acd03d2)) (q (w 0x1fb446488cb105e 0x92c1e3887f1362 0x8442e9860f0c2a 0xcc404f8ae68c87) (w 0xf144bd822d0586 0x12843d882ff03fa 0x1fec40d81e913c2 0x1fd204fc5d31212)))))) (q (q (q (q (q (w 0x127c2d589e103d2 0xde42d48acd013e 0x1dfc4a486290c4a 0x1c2c32c864f0f0e) (w 0x174c32184d10e0e 0x9cc12e82590d76 0x185404384f509ee 0x8441ff83d10ae2)) (q (w 0x103c205828300c2 0x252c376409f887a 0x16ac1ee841f0c4a 0x1fec3f6858d093e) (w 0x277c40d42738fea 0x277c40645719132 0x29a440a46439116 0x190c496849f1126))) (q (q (w 0xb7416d87d50ae2 0x85c180830d04d2 0xe442e983390666 0xffc1e884f504e6) (w 0x1854030824b0422 0xe541c682a084e7 0x21a1cacae9071b 0x39421e840b04e6)) (q (w 0x21e141809f01ea 0xce4199823315cd 0x180c1b589b884e7 0x174c3ff45718b4e) (w 0x180e030821107a2 0x1dec26485f30c51 0x1d8a35dc64d0e12 0x179c39787638eca)))) (q (q (q (w 0x286420f47d58aae 0x127c1ee858d0aae 0x18942d589149213 0x1c243bd84c90be6) (w 0x1e421186ed0c9a 0x241443583dd0b22 0x102c1ff860311a2 0x27c043888501ea)) (q (w 0x21e141843d14ca 0x220c1ee80fb13c1 0x163420f409f9206 0x17b4266443d87ba) (w 0x193436187090686 0x180e37586ed0cb2 0x28da290c18d0a41 0x15dc22e83f90066))) (q (q (w 0x1df433749b18aea 0x29960b889b98d72 0x1a7a573c9310dd9 0xe41994ae99262) (w 0x25e01880969613 0xc92585c2b90665 0xe8c4a34b0f81f6 0x1bc24a3c60f0256)) (q (w 0x2c4e3398b118eca 0xc62553c0fb154d 0x28416140df81be 0x2c5e50c8554962b) (w 0x134258cc1e3128d 0x1e7258dc64d0e12 0x203258ec07900ea 0x2c7e0ef81e303b6))))) (q (q (q (q (w 0x2c86307812b0691 0x19ba591c21d12ad 0x18ec0024b259336 0x7f4505463b8c7a) (w 0x282e58c881c8c7b 0x1ff448181e91211 0xffc1e885d30d1a 0x242648688cf098a)) (q (w 0x77204fc49f013d 0x25ec0c881d712aa 0x8dc11880190542 0x251c40e809f1362) (w 0x15fc030821107a2 0x102c467840f098a 0x226c48b8913121a 0x75a04fc88304b2))) (q (q (w 0x8c400c897b0312 0xf120c8c9b1046e 0x19341cb86b9156e 0xf7421e86ed0c06) (w 0x1ecc17f81911206 0x78c0f687fd103a 0xc0c04f81df03d2 0xf44484888301f6)) (q (w 0x184125821107fe 0x127c48684c50afe 0x226c20588cf1226 0x2c8204fc4f709ea) (w 0x18f440e81918746 0x1a9413e82ef0f66 0x1bcc32c86550d86 0x2bc416e82db0dd6)))) (q (q (q (w 0x21a4134859300f2 0x8441ff84f5013e 0x233c48b80610496 0x27e44d89130816) (w 0xf12301c21f1645 0x207415f86b98762 0x240c0ef81e315c2 0x131407d821f02e2)) (q (w 0x2b8a484c8cf00f2 0x2b944848883071e 0x85c17484f709e6 0x19cc352827b04fa) (w 0x1bc437986530caa 0x21a42c9807915e2 0x2434489809f04ba 0xf442058087119e))) (q (q (w 0x184125821107fe 0x245a043c2830afe 0x2804134409f9586 0x1ff41c885d30ca7) (w 0x242610881df03d2 0xccc4aac3910ff9 0x24240b580e501ea 0x19b436583470602)) (q (w 0x1c4c38d86590caa 0x226c308813309de 0x18412583ff07a2 0xe343fe49098962) (w 0x243407280f50666 0xccc01c89cc921b 0x2736186838d15c6 0xc3448683ff013d))))))) (q (q (q (q (q (q (w 0x23b4141821104c6 0x23b41418909010e 0x24f435b4909810e 0x1a8e3b286a2921b) (w 0x3ec04f4ab78ce6 0xa0c1ff89091106 0x154a04fc08711da 0x2a54277490983d2)) (q (w 0x1844099830315c3 0x87c57f8b0e9643 0x3ec48289150b56 0x2c3a593c86b1647) (w 0x2b0c44e4b298cae 0x2cae25880fb1642 0x2cb60908397123d 0x5aa548c5371521))) (q (q (w 0x484597c4cb164a 0x1ffc48f81e901ea 0x221440f89cd0762 0x2c942654b319222) (w 0x8441318b309667 0x17d456483329663 0x132c1a380e50602 0x195438387790d96)) (q (w 0x13bc389871b0cb2 0x221444e86110266 0x18412583d11662 0x2b261ff8a910962) (w 0x171c1c289ad0ea1 0x1664169846d0ba2 0x248c31882af06ba 0x1e342a886290c4a)))) (q (q (q (w 0x196432787290ef2 0x294407a87130e2e 0x185430685351586 0x1d4625883ff1592) (w 0x26b6103820b161d 0x29f2564cb2315ed 0x16a456485730852 0x97418d857f07fe)) (q (w 0xc54260860a9593 0x10241f68019088a 0x29f42bb83f10b42 0x8441ff83d10aea) (w 0x2c9c12e857f00c2 0x18945878613042e 0x1dfc35f8ac915fe 0x1c2c387864f0caa))) (q (q (w 0x2cac56184cb04ba 0x12c43a8831b01f6 0x2af2260c24b07fe 0x14242148acb15fe) (w 0x15fc1ff825d10be 0x23ac47780fb098a 0x1c2e14180870982 0x48432686c5068d)) (q (w 0xb6c5608a0d15de 0x844134885f05ba 0x185407d80610496 0x23bc447860f0606) (w 0x2ab414083c48ea3 0x18945438ab3072e 0x9ac28484291596 0x277c40881f70ea2))))) (q (q (q (q (w 0x1fc4385888f0606 0x185455c837913f2 0x15fc12580fb11de 0xa0c04384c1098a) (w 0x7f425287a88e17 0x25ec39583c50aae 0xcc4408864d0502 0xe2418789df0ef6)) (q (w 0x185457f862503d2 0x23ac56587f10542 0x8442e989ed11de 0x10a421688e90496) (w 0x1841e882590a12 0x1c2c43b84c50afe 0xa0c043809f0982 0x1d461eb8aca8ba7))) (q (q (w 0x7f40b880730f51 0x19bc0908a0d03be 0x1b0c408864d068e 0x189432c89df0ef6) (w 0x10a455f8afd15fe 0x23ac28486150c1e 0x217c16e82db11de 0x84444785d304d2)) (q (w 0x13142bf80610496 0xa0c043809f0982 0xef41dd8aa08ba7 0x1cc48f87a90762) (w 0x19bc0b581710242 0x17cc565862493f3 0x1934384877b0996 0x7a4204842913f2)))) (q (q (q (w 0x1fc4284842b085a 0x97413189cd10be 0x18410883d10ba6 0x21dc47484c50afe) (w 0x21c04f84c10e16 0x98c4e645d38506 0xe5413449cd8422 0x277c40843958422)) (q (w 0xc0450088ef03ee 0xe444fcc24b0666 0x2a1e097816e94fb 0x27344478a7d0729) (w 0x174c07280f50fe2 0x1304474870b10ee 0x21c141806107a2 0x7f41e24087813e))) (q (q (w 0x13063b98670813f 0x174e29a8a8f14a1 0x207a338c4b114a1 0xd02385c8ef126e) (w 0x10521a0c3490bde 0xf4446983498a06 0x29f64dc83248bdf 0x2a3e205850311a5)) (q (w 0x4bc1cd82ed0c05 0xd0c13e827b024a 0x195436186a5068e 0x2bc437586f30cb2) (w 0xc0c03c85930c1e 0x13ac596892e8c07 0x14d4389878714a2 0x2ace24f88ea9543)))))) (q (q (q (q (q (w 0xc4426f80330031 0xad419a828f0c12 0x2af64e58273045a 0x182c11984bd0031) (w 0x2af452c89cb066a 0x110422183950a52 0x13f428184150872 0x97412c82730ae2)) (q (w 0x84403089cb0afe 0x174c435457187a2 0xa841b5860b095e 0xccc3f182b903d2) (w 0x9a418689cd149a 0x18410883ff07a2 0x189a52cc8650afe 0x8fc32c877915ee))) (q (q (w 0x294400c86150e26 0x182c25784bd10d6 0xcd431083ff07a2 0x219443483d11396) (w 0xf040ed486586f2 0x193c3c68949100a 0x21ac29a84eb0e2e 0xffc432831102ba)) (q (w 0x120c243844110d2 0x215409983d1082a 0x1ca42a9415d90be 0x1c4c0f6865910cb) (w 0x14d406084eb0f3a 0x25c00c886b006a 0x57419983390622 0xb5413188550266)))) (q (q (q (w 0x11ec52c829b05b6 0x13f442f8415090e 0x272c141857f07fe 0x140c1e8821100c2) (w 0x17ec1a3415d8ae2 0xfdc2bb4a5989de 0x190e32188d0957b 0x2a344ef8a931021)) (q (w 0x1bac32c87130e16 0x2a361ff8643160e 0x233c4898a93122d 0xf5c5468abf91da) (w 0x14a40c981d909be 0x6455e83910782 0xcd418086090622 0x120c22084391396))) (q (q (w 0x206a546c3d1082a 0x2a4c52889630746 0x183c1ff81330a6a 0x2b2624f8a689583) (w 0x2b0656088eb1022 0x1ffc40f81e91269 0xffc03c8ac111de 0x20341d18970926b)) (q (w 0x2afc49a88d113e6 0xe441e0819303b2 0xde430584af097a 0xf4420a84830882) (w 0x98c2818a8d0656 0x57414d82dd05b6 0x92c030857f0506 0x1c4c52c49358422))))) (q (q (q (q (w 0x24d252cc6110d86 0x1054220829b0c42 0x18414e850307a2 0x223c549889c853b) (w 0xa0c14e888b1132 0x98c16d82dd02ba 0x206a14ec4fd0a06 0xffc548881f1526)) (q (w 0x24d44fc888e926b 0x137c29481f70c86 0xc4455f8019007a 0xccc19c83010c12) (w 0x105421c8441078a 0x98c281829d09fa 0x92c16e82db05aa 0x84403089cb0506))) (q (q (w 0x5ba0aec15d07a2 0x110c56e429d80f2 0xae427e8503082a 0x9a41868a4d0666) (w 0xf444e5857102ba 0x29620aec0610422 0xe3453745298266 0x1e9a2b8c21104b2)) (q (w 0x174c0ef81ed018a 0x195436583470bf6 0x13ac215842d0e36 0x138409985350a12) (w 0x2302321c60f07fe 0x1bac3218a8f15e6 0x2374470824b07fe 0x96442e82d505ba)))) (q (q (q (w 0x21c0ae8263111a 0xbbc54e46438506 0x1e9c24f859300f2 0x2a3c27a863d1182) (w 0x237412583ff11a6 0x96442e82db05ba 0x1e1c4a4880f0506 0x237c47086430cb2)) (q (w 0x21c0ae8263111a 0x223432186590a52 0xa0c12583ff04c6 0x2192294c15d010e) (w 0x2a843f7865903d2 0x1841ff83d1139a 0x238429a88db0506 0x29da31ec08702ba))) (q (q (w 0x235c3f785ab03d2 0x237c46d868d0ae2 0x18922b8c8c1093e 0x16ac321c64d0ef6) (w 0x158c57888d70dda 0x15c442e826900f2 0x2a3c27b84f31182 0x8441ff83d111a6)) (q (w 0x236c141857f00c2 0x237c46e88e10c2a 0x158e294808702ba 0x235c38985ab145d) (w 0x10b4099864b09d6 0x18f4284888d04d2 0x14a42b184e10a6a 0x237c470861511ba))))))))) (q (q (q (q (q (q (q (q (w 0x8441ff815d11b6 0x21c141857f00c2 0x14a654c88e082bb 0x235c2b984290a11) (w 0x237c27085a90b56 0x237c31280870afe 0x121c05b4563810e 0x7dc1e28a0d05fa)) (q (w 0x27d456d87ef0726 0x293c27585fb0242 0xec4470860d0a6a 0x223427088db00c2) (w 0x21d412588df0a52 0xa0c49b880f02ba 0x1964389808707fe 0x23822b1c5630ef2))) (q (q (w 0x21c46f85630c2a 0x15c607b81708ac7 0x223446e82630ac5 0xa0c12583ff0a52) (w 0x14a6043815d10ea 0x235c57a85a90c49 0x1dec352827b043e 0x180c3268655111a)) (q (w 0x238437686f30c2a 0x20cc1ff8af10b26 0x1e446f88d91146 0x164413d45639182) (w 0x158c46e4603843e 0x15fc030824b0422 0x102c0ae88750506 0x158e043852911a6)))) (q (q (q (w 0x1fbc4ef81f7101d 0xdc44fa88e1078a 0xc5c305861306d6 0x8c400c82a109e6) (w 0xf444d882370502 0xc0c46d80610422 0x18f612588df111a 0x1fbc1cb81f70789)) (q (w 0x27d41a1880f06f2 0x185430789df0c52 0x237c12e888d0606 0x179c17488e10496) (w 0x193c361877b0ec2 0x1bb437786590c9a 0x237446b85ab0dd6 0x7340da465591be))) (q (q (w 0x31c05e84a908ae 0xde41e2897b0142 0x7dc14782171412 0x27d440782ff0fde) (w 0x1e9c470861513be 0x1954212806500ea 0x127c31e88d70b1a 0x964446830311ba)) (q (w 0x23042b1885d04ba 0x14a4469840b081e 0xffc46d88df10ea 0xa0c2bf824b0422) (w 0x13f40e6c15d010e 0x23b454c889a8a53 0x17be03085ee8ac7 0xd1c1cb81211419))))) (q (q (q (q (w 0x85c4fe463d8686 0x27ea32ac3210c4e 0x1094174806500ea 0x1a362d5858d0bce) (w 0x64379c1890365 0x28d452384d909ba 0x19541bc868d11ca 0x1adc375875d0ef2)) (q (w 0x127c31e86c30cb2 0x10e4243847b13e6 0x1fc40fb88eb0bde 0x277c4fa88e91022) (w 0xf441818a990c1e 0x21c2bf80610422 0x14a42b18615039a 0x21e1ff824b0506))) (q (q (w 0x21543d082ff0189 0x164c032807503be 0x127c20f84210aaa 0x102451a888b07ae) (w 0xffc21c848708f6 0xd2439486eb112e 0xa0c2bf806107a2 0x121c1a445ef839a)) (q (w 0x27d43f381f7141a 0x20242fd8121072e 0x24dc52884eb1246 0xffc1e887130f0e) (w 0x223c29a860d0c2a 0x1841e883488c7b 0x17bc54286248693 0x18431e86590ef2)))) (q (q (q (w 0xa0c2b18615039a 0x223c29a83ff0496 0x21c44c8529010e 0x14a605080c2810f) (w 0x158e19185f50c51 0x22721a4c4fd0691 0x2acc4f945ef810e 0x263c2ab463d881e)) (q (w 0x2344099849f14b2 0xd24207840911de 0x734141824b07fe 0x10840b383248cab) (w 0x28d42ba83d7042e 0x18942d485ab120a 0x196435b86eb0ef2 0x4cc24f85f314b2))) (q (q (w 0x102447788d11642 0x19541a48439081e 0xc0c48b8911122a 0x92c1ff80870bde) (w 0x21e0e682830afe 0xa8405282fd0185 0x7640a6818b0032 0x1ed40b3c3b1141a)) (q (w 0x8441e887ff103e 0x109458f434980c2 0x4840b285cf072e 0x13ac31889230c4a) (w 0x1c4c3c3877b0dde 0x1cb432c864d0c9e 0x18542a887290e56 0x1e922f7c5350c1a)))))) (q (q (q (q (q (w 0x8443f6880d02ce 0x120c23d84870886 0x193603083d1082a 0x1fc440881670f51) (w 0x59e030821107a2 0xa841c980a50371 0x76400c818b022e 0xec45064655829a)) (q (w 0xffc24f85ee8d1b 0x7b41a481670c9a 0x120c0ef81e903c6 0x1054221848708f6) (w 0x182a2f7c06107a2 0xd3c32a862109a6 0xec40ec868d0316 0x78c2f787fb1036))) (q (q (w 0x110410881df03d2 0x105424184870886 0x13c2269c06107a2 0x219c466853500f2) (w 0x15522f7c8eb122a 0x1f5232ac4eb133e 0x1dee2c982ef0b56 0x6ec4358349120a)) (q (w 0x14d432a4349893e 0x59c3bd88e4912f 0x127c1a4889710be 0x1a3409081bb07fe) (w 0x1934252889682cf 0xffc0b389f311a2 0x11ec221826304ba 0x1a3409081bb0906)))) (q (q (q (w 0x1841e88415090e 0x67c340866e82cf 0x59c079838102d6 0x48400c8a470bde) (w 0x764346817d01b2 0x15fc10883ff0762 0x121c221843904ba 0x1841e884150906)) (q (w 0x127c548880c82cf 0x217a0bec3ff0c7a 0x1c2c44b89f315e6 0x196432787130dde) (w 0x5f42ab87290e5a 0x2c4c0b7417d87fe 0x193603c8af30693 0x1a064f9812d1019))) (q (q (w 0x207c5798535162d 0x1c2e24f812d100a 0x2044579853b162d 0x127c38588ef10be) (w 0x5f61ff817d0d02 0x23ac40d812d0bdd 0x174a0bec3ff02fa 0x1fec30a89f50bf6)) (q (w 0x2bca2f7c8eb122a 0x193c3f687e30dde 0x154c2fd872d13ea 0x1a0629a86150ba6) (w 0x2344579849f1459 0xc041a9470b90d6 0x1fc432689f50242 0x185434089f310be))))) (q (q (q (q (w 0x59c0fb85ef0e16 0x1054269817d0762 0xffc1e884fd0a06 0x734141857f00c2) (w 0x59e043826304ba 0x4840ef83b103b5 0x24dc2758555103a 0x196432787130e5a)) (q (w 0x127c57986eb0dde 0x233c29a84870906 0x13f428188ed082a 0x59c48b88691226) (w 0xa0c03083ff07a2 0x59e043825d039a 0x18820bec72b0aa9 0x18042d38ae5052e))) (q (q (w 0x217c29a886a89a7 0x12f418a860a8bdf 0x42c0c480e28c03 0x4840ed88068c9b) (w 0x13ac49b81df072e 0x1e3438c85550c6a 0x1bc43b987650e5a 0x183424f8af30dde)) (q (w 0x221444086150a6a 0x21dc441887310a6 0x57414183ff02ce 0x102420784870906) (w 0x76453681da82cf 0x77c0f18397100e 0x127c275889712c6 0x4cc44288810a6a)))) (q (q (q (w 0x21cc43b886d0c22 0xffc0b3825d010e 0x120c0ae828300c2 0x21e204840f090e) (w 0x21c1e884fd0829 0x7342818061039a 0x1e0c35f8562810f 0x59e282808682bb)) (q (w 0x14d43388a330e25 0x233c24f88df122e 0x141c476891307fe 0x7360b380870a02) (w 0x244a141c0e10985 0x127c48945638b26 0x1966261860a8c9f 0x1ff2340c0ff1585))) (q (q (w 0x1e2434e46f183e6 0x140404346c38d86 0x1c660c681b28e17 0x13523bdc61115c1) (w 0x2ac249ac4b113b6 0x29e249bc38101fe 0x129c106883307ba 0x1d3438282930b72)) (q (w 0x1d643bb87270d56 0x11b42e885c70ea6 0xabc1bd81e5074a 0x18d431885990896) (w 0x189431485530aa2 0x1de4394873d0f1a 0x1c4c38b87890ee6 0x14ec30a860d09d6))))))) (q (q (q (q (q (q (w 0xe040f08a8a894f 0x1d362d586248e0b 0x28340c4834d0cb1 0x19661e881f3137e) (w 0x1fc41c080ff1571 0x110424384d30cb2 0x14042838811082a 0x21c2bf806107a2)) (q (w 0x182a3acc1cd098a 0xdbc06f86210506 0xa0e1e88a0d03aa 0x1054220848703f6) (w 0x140428388e906df 0xc6c03083d10422 0x1404408498f898a 0x14ac29a8759131e))) (q (q (w 0x73430a80870afe 0x26fe28384149363 0x20444c789cb8906 0x263e03083d10a02) (w 0x17f42e3820d15a5 0xdec18e846d05a6 0x248c2cc82af0ba2 0x189431485510c62)) (q (w 0x1de4394878d0ede 0x1c6c3c487730e66 0x19c456187130e2e 0x11b630a860d0962) (w 0x120c38dc501137d 0x26c4236898f0eb2 0x15fc03083d107fe 0x1d660e68615010e)))) (q (q (q (w 0xe0454581df0d19 0x121c26986590fde 0x141c20a84410906 0xf44282880f0a02) (w 0x734043857f00c2 0x1404283836e8d1b 0x84428288db101e 0xdbe18d806107a2)) (q (w 0x120c03083d10e35 0x21c2bf868d06de 0xdbe3ac81cd0c2a 0x59c346c50111a5) (w 0x21c3ac836f0a6a 0xc6618c8a3a86df 0xc0c3078535152d 0x5140a3888d11a6))) (q (q (w 0x4841ff824b101e 0xdd41b9860a8e37 0x7641b6891886eb 0x4fc261831906ea) (w 0xdb629a846c8633 0xdb440881450631 0x5d420a8441090e 0x59c38d85010a0e)) (q (w 0x1841e883ff0422 0xc6c0e680870afe 0x13e44e5416786de 0x26fa0bac06107a2) (w 0x59c2218819028e 0x1841e8836f02ea 0x110c4df4147810e 0xc0c4ef416787a2))))) (q (q (q (q (w 0x223c236888c82eb 0xffc125850502ea 0x51c29d81cd010e 0x1bbc0328af082eb) (w 0x280c0ff877302f6 0x154409087ef0e5a 0x11b430a84a70e0a 0x2b6a18cc49f0a76)) (q (w 0xe5c1ce81210546 0x1e44389892309d6 0x1cc439487330f12 0xdfc313436f8c1a) (w 0x127c46e439d8b62 0x13e629d81bd0aaa 0x1bec21b84990aa1 0x6c00286410ee2))) (q (q (w 0x12bc25b8a3d0032 0x1e343b9871714a2 0x14ec30a84f90c6a 0x20cc45188d90c1a) (w 0x4d609c81350242 0x1d4c1d283190b8d 0x1e443bb86311246 0x1cc41b787330d56)) (q (w 0x217446084a7026a 0x183423688d91066 0x18542bf83ff0422 0x59c0a3853b039a) (w 0x119c220850504ba 0x21c0ba8507082a 0x107a09ac06107a2 0x1e0c37786250ea2)))) (q (q (q (w 0x1cc439687330ee6 0x23ac31e85930aa2 0x105409a88c310be 0xffc0ba825d0a0e) (w 0x21c2bf806107a2 0x51c29d81cd0c2a 0xa0a09ac0870a02 0x4ec3ff881f03e6)) (q (w 0x92c3bd89370242 0x244418d83ff0422 0xc0c47088ef0962 0x1ccc0ae4147913a) (w 0xe0426a80ff0e1e 0x51426986590ffe 0x238447784b10afe 0x484032817a82bb))) (q (q (w 0x25a42758af101ca 0x1dcc38487130dde 0x1ca4396877d0f12 0x59e24f85510e56) (w 0x77c0ff89350ffd 0x14dc48a849f02ce 0x974435815d103e 0x11042418487028e)) (q (w 0x141c47788d1082a 0x4d428288e10a02 0x15fc03083d107fe 0x75209ac1cd010e) (w 0x4fc0c941478312 0x1d320aec1db03b2 0x288444041678f06 0x21dc43a84b1110a)))))) (q (q (q (q (q (w 0x1c2c09a81cd07fe 0x29d209ac0870a0a 0x127c51a88d1159a 0x1ca4264855107ae) (w 0xcca0bac7790e0e 0xa0e186891f0772 0x2a0c275889d0242 0x5d43c4871314a2)) (q (w 0x9cc13441758962 0x84416d83b10772 0xe5218cc06107a2 0xdd40c983911402) (w 0x4fc0a2836f8986 0x7ec18c81d903b6 0x5d429a8537103e 0x8444b5850507fe))) (q (q (w 0x120c22084390886 0xf442838415090e 0xc34329417580c2 0x18a41bc82730666) (w 0x1c4c0ef87890ef2 0x245430a8a510ba6 0x25ac1ff84b102ea 0x5d61e880610422)) (q (w 0x7640ed813f06dd 0x29a440881fb0632 0x184108896b111e 0xe3c56e431987a2) (w 0xc34131833306df 0x5d4477863d0632 0x8444b585050afe 0x121c24184410886)))) (q (q (q (w 0x21c09a8507082a 0x734030870b07a2 0x225c09d880e82eb 0x9a450081df03f6) (w 0x9cc199830d111a 0x184108896b07fe 0x574407427387a2 0xa84131888d14d2)) (q (w 0xe441c483c10772 0x237424f8273071e 0x5d446988e11182 0x110c28281cd0422) (w 0x105424384830882 0xf4404381350a0e 0x2a2a043c0610e16 0x18544a7413583d6))) (q (q (w 0x127c0bac5ab02bb 0x2374139c535039b 0x234c46088d711c2 0x18c44e085e08633) (w 0x15d21c4c5c505d6 0x23ea1cac57708ba 0x2aa426443a5810e 0xb0a221c3dd0c5a)) (q (w 0x1e2439e446d8b52 0x134e0a28352894f 0xc9427cc5f90ad1 0x1dcc36087410c7b) (w 0x19063c2877f0db6 0x3fc4b48aa90c51 0xb7405c46538702 0x103c20485088173))))) (q (q (q (q (w 0x164c03c827c8813 0x1b0605780c48cb3 0x5fe0bf81811389 0x17920c0c4a70f0d) (w 0x1bee31884a79382 0x56a382c55d0b0d 0x109a384c009000e 0x27dc3a0470b94a6)) (q (w 0x1c4e2b786270e1f 0x1c5e1868b0915c5 0x1c6e49389890995 0x1cc603c80730f49) (w 0x1d461c583930541 0x1b7a3accb3302d1 0x2b1431446df8eee 0x206607a86150f0f))) (q (q (w 0xa5c18782450661 0x17c0308354912f 0x246624285cc9223 0x1d824b5c55d0b09) (w 0x151449249898ee6 0x1d063b98740931f 0x1d124d8c70f0ad1 0x275c2b349bf8e66)) (q (w 0x1bee30a86fa9397 0x189a4b8c38112e1 0x16ac38949cd8b56 0x106c2b749d787ba) (w 0x1d0e3b2874293b7 0x179c377c9890ddd 0x262603b84a3084e 0x161a4efc3910671)))) (q (q (q (w 0xd424f9c24b07fe 0x62c1bb49f784c6 0x263c50a892693f3 0x263e308813b0a8a) (w 0x179a4fdc0550b0d 0x1b024bac62512ea 0x29fc26446c1877e 0x280e303833093fb)) (q (w 0x128c2134a218aea 0x28ce3038334945f 0x25d2324c6490009 0x27dc1b749758c2a) (w 0x28f613383549477 0x293e48a82ef0f69 0xcd252cc0ad0189 0xb7c1a84a6d847e))) (q (q (w 0x247c16d835494df 0x2c2c19a42db861a 0x285650a84ec94eb 0x29e63ca82ef0fad) (w 0x29fe3d982ef1225 0x2a363d382ef11b9 0x19d2547c26306dd 0x16405e49bf937e)) (q (w 0xbbc3d64a9180a6 0x1741a84a939202 0x2a662ae8582952f 0x1a1a38dc4b10e35) (w 0xf7448146878db6 0x15144914a9d919e 0xd415d82449543 0x256624689589567)))))))) (q (q (q (q (q (q (w 0x2aca05cc0590171 0x169c3104ab3841e 0x10561e884148b4f 0xff2261c3d30985) (w 0xf3c1fc43fd879e 0xfee1e783fa87f3 0x1732134c21104d1 0x16842de45cd8b46)) (q (w 0x16fe2d085be8b7b 0x902122c20f0489 0x83c1234241841e 0x9261078248848f) (w 0x37a121c20f0485 0x168c48c40df86e6 0x1886088893a86e7 0x94a2dcc5990b71))) (q (q (w 0x82412842538412 0xfae1e383ea84a3 0x101a1f4c3c707d1 0xf2420244078792) (w 0x89e1038226880b 0x17221f3c3c707cd 0x166c2e345c98b36 0x156e2ce855a8b8f)) (q (w 0x8aa114c2070451 0x54c12d422b840e 0x246604189ea84b7 0x2a82405c8511015) (w 0x183c4b1493b8c1a 0x16862d08a3692c7 0x11ca14fc29f112d 0x183c50f44738a82)))) (q (q (q (w 0x26261778988912f 0x255a4ebc58d13ad 0x191c0024957840e 0x18fe31f80048c8f) (w 0xaa002c6450009 0x196c027402b8ca2 0x191633280ce809f 0xa4a067c667019d)) (q (w 0x1aac14946518d52 0xa4e35782928cb7 0x10da332c6f7086d 0x1bf421b46678df2) (w 0x10de37f84368d53 0x11e2229c70108a5 0x1c7c28944798e06 0x1abe39185128d57))) (q (q (w 0x156a289c7210a25 0x1cec2ad46f78e6e 0x156e39c855a8df3 0x17f237ec76b0bf9) (w 0x1dbc2fe46ff8eda 0x19163c486448bfb 0x1aaa23cc78908f1 0x1df437e46ab8efa)) (q (w 0xae3b2802a8dfb 0x19d237fc7730dfd 0x1ccc22946758e66 0x1abe39986ae88a7) (w 0x33a342c6db0d09 0x1dd432840cf8db6 0x19963ba86648ca3 0x196a31fc7770c7d))))) (q (q (q (q (w 0x1ddc333465b8eee 0x19ae3b8866a8ccf 0x1a5a347c7710d1d 0x1dc437046978ee2) (w 0x1b863b886e48db7 0x1bda372c7710e91 0x1d5c00246f78ee2 0xa4e3ab8292800b)) (q (w 0x19fa32fc7270cbd 0x1c9c345467f8e4e 0x1b9e39386e68d17 0x1aa2323c7270c8d) (w 0x1b6434946a98e4e 0x1a6e36c869a8d27 0x6221fc43f0031 0xf3c00c43d387a6))) (q (q (w 0x1b664168018879f 0x621e8c3d10031 0x216400c43d587aa 0x1c0e45880188e03) (w 0x6238fc8a10031 0x22ec00c4721914a 0x1c9e45f80188e47 0x62399c8b70031)) (q (w 0x222400c47379152 0x1cee3e380188e73 0x623a4c8ad0031 0x1e8c00c475790e2) (w 0x663f580188ecb 0x111200bc0170889 0x4c222400d801a 0x37e10980de8027)))) (q (q (q (w 0xf52222c2050db1 0x83437c43d5842a 0x156e106855a8db3 0x1c0237bc20d0ded) (w 0x210438146f99046 0x1c0e418871e8e03 0x1c8a38fc8350e41 0x21443934721909a)) (q (w 0x1c9e42487328e47 0x1ce2399c8390e6d 0x1ef439d47379056 0x1cee41e87488e73) (w 0x1d923a4c8270ead 0x1f8400c47578f36 0x1d9656d83568033 0x2622239c60d08e5))) (q (q (w 0x87c31e476b8b26 0x1db610f856e8c7b 0xf3a3b7c9310ad1 0xc823b8c1490282) (w 0x1dfc32b874109f2 0x163c2d586270f0a 0x1b341a24773843e 0x27123bbc7930eeb)) (q (w 0x15ac2cc82a9089a 0x100c55a42a98ad2 0x1df627684eb0972 0x14fe2a1853f0d51) (w 0x150e48283dd11a1 0x1d223c4c963124d 0x16123cdc1490282 0x28942f347a384ba)))))) (q (q (q (q (q (w 0xbbc03984a504fe 0x1fae3a185688f8f 0x1dcc19085f10d7a 0x17d42d5821f0b1e) (w 0xe419847738ee6 0xa7e14f830f1047 0x252c2b485f10c49 0x12cc515482d9262)) (q (w 0x3d42684859896a 0x222624f842690e3 0x2222450c0f513c1 0x1fbc3f68ad907ba) (w 0x22a659284d0914b 0x22c607a88ad82e2 0x15aa45bca2d084d 0x3942fb8339042e))) (q (q (w 0x266c49884d10992 0x11ac03388589177 0x5c4268801d089e 0x132c0d185530aae) (w 0xe443f881e901ea 0x19dc34289a7134a 0x18b43c2877f0f06 0x229c41b88ed0b56)) (q (w 0x13ea235c37911ce 0x133c19146858a56 0x2ac2267c9cf1336 0xcca45fcab90bea) (w 0xa8214fc30f053e 0x2ad24c4c2fd05ee 0xe5c1e24a1f824a 0x27a629789e89457)))) (q (q (q (w 0x28b624b849d086d 0x28de13e833f02d9 0x175e2a785d70c71 0x2a860b6826f0681) (w 0x154a558c0f102e1 0xc243b445318a62 0x93c07587689573 0x9f451b821b0442)) (q (w 0x53c071476984fe 0x4240c48311097e 0x2afe14f8988946f 0x2b063d082010fcd) (w 0x17d426581610689 0x183c2a78635125e 0x3ac0978648958b 0x2b2e0b8816f01f2))) (q (q (w 0x2b4e09280eb02d5 0x2b2c03680670c91 0x28b42ab4acb95a6 0x26442a94ad39596) (w 0x2b6e29789e915b3 0x49456ec30b0689 0x2b961d8835295c3 0x2bc61868aef82ae)) (q (w 0x207a57ac52f0aa5 0x5aa57fc89d0762 0x132a583c0eb0246 0x1ca44cd896d125e) (w 0xcda584c5530e56 0x18e2585c0e5042e 0x191a589c3a30a76 0x2740634b1781ce))))) (q (q (q (q (w 0x1e41ee8426963f 0x2c8e12783469643 0xd1407c824f1571 0x2a865708aa10682) (w 0x2ae604e8089018d 0x2b4592c0a10179 0x2cae578888a964f 0x2162596caf11125)) (q (w 0x132c26883e307ca 0x12742ab4b31825e 0x19c094816e966b 0x8342b4883e966f) (w 0x4bc50f4b39840e 0x2cee10b8ae2943f 0x2cf610081f70f31 0x258259fc12b0689))) (q (q (w 0x1cd439486cd12da 0x14e40b08b3092c3 0xbb417585511542 0x16ac2b345d78bae) (w 0xf1c1e68aa19172 0x2a8445745d78bae 0x2732550c3c7079a 0x237c46b8b318c2a)) (q (w 0x1b3e36783849683 0x185c1b086b31459 0xd8631686250aae 0x1b3a5a1c5ab1059) (w 0xa4c36b4b458cca 0x18921d4c35d0752 0xd861b08b478b3e 0xd861b085dd0aad)))) (q (w 0xdf42eec6190c51 0xb2416586329693 0xf2c1e384c89697 0x5bc024827a969b) (w 0x2d3e353867700ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(21,128450877253388956818538501),(39,125730867955240634914242567),(67,13356032097),(75,7379454324941129851014),(79,855787295105867921),(92,113260906135695),(103,130869245464505973024653331),(111,100067639189659),(154,37783433305411991768375313),(163,67101286662874168734933134),(174,4686036004055785652304),(179,1927609368179515493),(186,38388006967745193425223760),(190,1873550777608962080),(191,17613853160286055090968586459025743899),(192,3137893),(200,11437553313091718209561),(230,38388006967745193425223753),(275,10773132750418941878276),(276,10773348923201055662084),(277,10773348927599370608644),(284,99517413433477),(288,810742502202318980),(289,1026919682631073957),(290,1026915284316102788),(291,1026919682362613892),(292,1026919682631049348),(296,1324083581899038726),(297,1324087980348203014),(301,100616656642183),(308,819750800968704134),(313,38388006967745193425166409),(321,100617461874836),(329,14794766160564486242338),(334,10330505466592283009046),(335,1026924081684324520),(340,3969674219586581375372662935562599130225475618),(365,100617462079638),(396,68916667879370491201069140),(416,1396149973036613654),(420,1481701871268839432),(432,517287686287222004986960786316634238500896),(434,1270082716897075218),(438,38388006895679902000398389),(439,1053946228801650850),(441,16040648878),(442,124258908332187),(452,2576168112700828905866535981408297),(454,8633927506343123763357),(458,125909249663140),(462,14020088513050473570349),(466,13356032126),(468,311992928758700115104102629406),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(499,11953868503918762827780),(500,11953940561512800755716),(501,11953940565911115702276),(503,1031448573777617060),(508,954875284611965060),(509,1026932878649892996),(510,1026937276964839556),(514,1468216364308684806),(515,1468220762757849094),(516,116562125709464),(522,963883583378350214),(539,15053020595190753755202),(542,99136086627470547662479430),(543,932334193106534532),(545,37782916814587380084842556),(546,80273342496803),(553,15827792847988184350732),(565,35560682710830039868277937018549641241),(566,6936768500367971418221),(569,14094852773211485626383),(571,846776247359185044),(572,124825649582289029129879566),(595,14130714927699528908848),(608,3449113),(609,981902380739747986),(615,15384967400829514850324),(617,855784546461016217),(618,1531270608053510173),(629,1540282755446259734),(632,28412966809682178847457288),(636,13134568226422339821604),(648,1878030185027371028),(649,15495814512753716641818),(653,16846151855),(654,122609909481627),(656,75566055071195379098968221),(660,62870636653085369849487502),(664,1585320401255530527),(671,122407650373614628820762655),(673,1026930674659663941),(685,222108060508226),(689,68176767950889),(696,10330415389651463372805),(720,130305819484296),(723,16846110906),(732,13429734148748914294828),(734,15906668748),(735,15906472108),(739,1648379043718479918),(740,1648386740299874350),(742,16040706222),(745,4685909891720340357152),(747,707801770824329189401128705849801546088387956938624892623250835398860929566515225),(750,208915598377019),(759,963862685744357416),(766,15790962431127678763058),(768,1126024165952250003),(769,89464237222577360865640456),(784,99517748977817),(797,14351864145614343290884),(798,881506399244266231986032812052),(799,14499438098204019703812),(800,115154169283443240294711316),(801,229256563998828),(802,124824616366432827151122451),(803,14942159955973048942596),(804,15089733908562725355524),(805,8634107675067700027528),(806,64383048328718116948459667),(807,68176231145545),(808,14352044302795457003554),(809,4612235505416387600413),(810,29319919505397767626555414),(811,3547445),(812,89464679944432381115809817),(813,14499618255385133416482),(815,3318029),(818,14352044320389790793794),(819,14499618272979467206722),(821,3252501),(824,12618144956902162473030),(826,3514649),(827,3547417),(828,3219739),(831,3318043),(832,38386973832974677473402909),(833,3514653),(834,968389381894357087),(835,3547423),(837,3318049),(838,116558500905044),(839,3252517),(841,3350821),(843,3252519),(845,3350823),(848,2892073),(849,3481897),(851,3547433),(852,14942340130748496445506),(853,15385134048311459332122),(854,14610298719827390726178),(855,15827855906080488570906),(856,14905446625006743552034),(857,15089914065743839068194),(860,846777347072065695),(861,1878069769795043388),(864,62871116277438485686788232),(865,2548009),(867,3137847),(870,3547447),(871,14314948152665208881180),(876,224307083763778),(877,3252549),(879,3219781),(880,3252551),(882,3252585),(883,3318087),(887,3023177),(888,725166961449730076),(889,66497856775239681491239059),(891,218259769811010),(892,756685010740740136),(893,2576175540341064627155384631164976),(894,15385134061506068627506),(895,15532708014095745040434),(896,1026900988382969956),(897,900800198816596040),(898,15369552038),(900,963857191877664901),(901,12581147876616525348872),(903,3121509),(905,309521886043808464727020372004),(907,103366375415941),(908,66499000599473590939918484),(909,4353854987594887249940),(911,954843394345042004),(912,80273342496892),(913,80273342496894),(915,80273342496880),(920,900799093062967305),(921,963850593599782998),(923,819735405523927094),(924,684627416702812184),(925,80273342496864),(927,15385071003414905397316),(928,3449189),(929,3481957),(932,810728206269186100),(934,1711436586065731685),(936,1053946228331790493),(939,657604719426961424),(940,25692699076967891776733192),(945,3481969),(946,1053946778691666070),(948,14865893383729547592453264246503357985593183609520435979558920),(949,4169450589554852831249),(950,107598382910851808959569961),(951,15385071003414905503780),(952,7268841412844082880644),(953,4612194980714644938793),(954,15975411826677053276182),(955,14130737419306098114582),(957,26297162157928486757777430),(958,65969876167093161302309371872576454660),(963,4612235504316674703380),(964,314472436758544967143413702678),(973,6752319063033396625460),(977,130857051807913),(995,279807093712985176152765308945),(1002,34156139369260888378179616),(1013,15680218908594258329636),(1025,711649014467035166),(1029,689133764974985270),(1036,38388006841633956014825497),(1041,846776247694565509),(1046,15385147566807795408932),(1068,2150145892881844370974053398265860),(1074,226505905651744),(1080,1531270607113789465),(1087,1026930671908069381),(1092,99136086640987943144554504),(1099,38387896201690914952200230),(1104,29319587432472643843104793),(1106,446485693999057480070389805960482951233561),(1108,154487088513044),(1110,3136252754899148898312),(1112,3136252754899417374728),(1115,31435650338658765123092488),(1117,126037453485805520191922244),(1119,562996686692458516),(1156,1585320401456832537),(1158,2810165),(1160,109413689344135),(1164,110512731136135),(1165,2892057),(1166,154487894032416),(1167,104465887043734),(1168,846776247090651269),(1169,14093884498194169839678),(1170,14093884498192558907423),(1171,12618104422856248696854),(1172,6383316631413488566420),(1173,14021056788619290386500),(1174,4612194980716322824228),(1175,1720444882952806462),(1176,3416421),(1177,3023205),(1178,29319661241973535297241117),(1179,562996686222671901),(1180,11363577188362450542617),(1181,14093884498192089202719),(1182,3383639),(1183,1481735960290443286),(1184,3383607),(1185,2547993),(1186,292172589650934328110566522900),(1187,38386530966984125631946777),(1188,14093884498192760234015),(1189,3416445),(1190,3121505),(1191,4612235516962065334352),(1192,4612235516962065334304),(1193,37783433323428041827393568),(1194,103915996545052),(1195,28318010464902690997973752619012672195767316824068),(1196,131401304367238),(1197,15973376166),(1198,10330568524683647590420),(1199,2810137),(1200,106692389585462184131354646),(1201,12655038443398636167190),(1202,1540282755446104086),(1203,11437512784544503603222),(1204,186922815889428),(1205,15973785766),(1206,3383679),(1207,3137917),(1208,38388006850630159683543069),(1209,56826191963905616159858828),(1210,38388006967749042185568304),(1211,37783433377478385121165392),(1212,11363464594523139842073),(1213,1053947327709200543),(1214,98961684234292),(1215,116558500888648),(1216,10268344392),(1217,5637734424),(1218,10268442696),(1219,6443040792),(1220,1053944579265675409),(1221,277332120402534598015944507438),(1222,88520954478622),(1223,4686035992510107934751),(1224,3137889),(1225,1724931989905735712),(1226,15237560108916392214578),(1227,3121461),(1228,13134550210373355077668),(1229,3416405),(1230,2892117),(1231,2892119),(1232,35666890770368059538980896),(1233,124258102993065),(1234,3514721),(1235,3449173),(1236,14093884494345342271571),(1237,6715317452202982998039),(1238,1387155418031349785),(1239,235303877951548),(1240,14056905430107817787428),(1241,7305671843998910709895),(1242,725166411693146140),(1243,57429843203460139597349006),(1244,2531609),(1245,8633913993345218453666),(1246,98966314745908),(1247,2924825),(1248,3137905),(1249,1855536379099480096),(1250,2150158270771006118241827568320546),(1251,103366241001619),(1252,117110606307475),(1253,12581165904211053658180),(1254,14020088513050473963580),(1255,3416373),(1256,2793781),(1257,25692699239112873404039188),(1258,10268360776),(1259,309521886228262385869476298788),(1260,257522057164249056065618214932),(1261,881445952805698026144964837385),(1262,130855172759721),(1263,99516809453716),(1264,3579051200253008281620),(1265,3514709),(1266,725165861937872926),(1267,11342733448),(1268,14093884494344469831742),(1269,96768365756551),(1270,99517413531784),(1271,945889557857612051978509598742),(1272,96218610188424),(1273,15167184935),(1274,4612235486722340921369),(1275,104465887019183),(1276,75564874335441879278280861),(1277,124255955132551),(1278,4612235516961259929668),(1279,3121463),(1280,103365838430368),(1281,124807187701924),(1282,3121495),(1283,2531625),(1284,4612235490570833117220),(1285,391227440384182357521179516953),(1286,64684874009295898050478222),(1287,4612235486722340978717),(1288,3449129),(1289,3449175),(1290,14130737436900431904790),(1291,3449161),(1292,2892105),(1293,13023869734385554604040),(1294,257520848090832965900962103304),(1295,119988322814686348131360772),(1296,1062975418758766756),(1297,209463475306528),(1298,3023145),(1299,5608458756888971116553),(1300,3514711),(1301,103365905481791),(1302,123314603042287727034376258),(1303,99136086640974748669059080),(1304,226505905651792),(1305,124806717800596),(1306,1053968222054351044),(1307,968373436358566035),(1308,1932097572764778528),(1309,70729171061484763385053346),(1310,100617260548231),(1311,229256563998780),(1312,194072191909948),(1313,4612235510913610252320),(1314,15237542059880044871702),(1315,8634107675069847797893),(1316,1387141674270367780),(1317,13134635782615975370788),(1318,100617461989524),(1319,79173293318185),(1320,12618144956902162448454),(1321,2793801),(1322,12581147876616525365316),(1323,792726454156796037),(1324,62870636594538024132477063),(1325,11437512784544503603238),(1326,8191210140077483212833),(1327,107598235323386771133603881),(1328,13023973340269748404286),(1329,2695479),(1330,1391629878721413128),(1331,210562987049040),(1332,4686035998007330529311),(1333,2810167),(1334,1031423832416747653),(1335,1076464776828567727),(1336,89464348029142593159110694),(1337,8633900483645847994530),(1338,99517749108884),(1339,4612235516962065219616),(1340,684626311486185496),(1341,187473242865696),(1342,1265540635704983572),(1343,79173159100457),(1344,4612235516961259929620),(1345,12617996332616766767159),(1346,1026920778988101686),(1347,10330424396850718113799),(1348,1585329197751541792),(1349,4612235510914549776416),(1350,954842291477291049),(1351,8633927507443105194146),(1352,6494006103054195196039),(1353,1026899886588960809),(1354,12654997889560707645462),(1355,855784546460950663),(1356,15973785798),(1357,3514697),(1358,1026930674525446213),(1359,12987016787982039646225),(1360,1603406819253616707),(1361,99136566224795467860221977),(1362,1531279404348096585),(1363,810733700538114069),(1364,3121493),(1365,4612235516961259814932),(1366,69219341839917903522734100),(1367,186925231808532),(1368,10330320812410021150725),(1369,125355601207437),(1370,14647012050793696116740),(1371,2433305),(1372,62871559003799854209179781),(1373,25692625474663923759349768),(1374,1031448573777313925),(1375,579424854094067023081148530833),(1376,819743646491574288),(1377,4685909891720541683732),(1378,520007955132876274318218566942222497095705),(1379,99135643779503741924089881),(1380,38388006967742992791035935),(1381,8296198800007641901097490684575769),(1382,1026930674592751688),(1383,10330361346455935041553),(1384,8412616116498780954676),(1385,32156158279432902574545803394469979527235915481113),(1386,8412616117598292582454),(1387,1711436586065436741),(1388,210562987048992),(1389,4686004472810677190688),(1390,11437512784544503349267),(1391,855787294636114065),(1392,11437512784544503373843),(1393,103366375415972),(1394,100617260621974),(1395,2924873),(1396,2924841),(1397,8633913990596103823522),(1398,14094172729670101811310),(1399,118209782366367),(1400,118209782390943),(1401,99136086609449551411879961),(1402,1585336894333083680),(1403,1026913082406707240),(1404,11363577185613537116185),(1405,563015381611618324),(1406,1855551773201834004),(1407,105011816611870),(1408,900811739527299112),(1409,13134635782615975370820),(1410,1026882294738657321),(1411,10330559504839942021139),(1412,38386973864499874327953428),(1413,846776247693647893),(1414,14610298737421724516418),(1415,11363577184513824161817),(1416,3481929),(1417,115457101777677044089806879),(1418,71333560125763489279221905),(1419,1002751380351690879196421210116),(1420,38386973823950984403214361),(1421,229253879201812),(1422,756683907134595081),(1423,62870636594536924620849285),(1424,812120101569144593535388164121),(1425,93696104699460626541625351),(1426,53199119357155448965939336),(1427,435807185773826451725500874887),(1428,15975263202941212065817),(1429,7933000771137054507062),(1430,8412683671047913635894),(1431,3136315805293932101652),(1432,14020097521898996146236),(1433,154487088627732),(1434,1585329197751574560),(1435,10330361346456337719303),(1436,1603406818918072355),(1437,103366375415845),(1438,88521222373392),(1439,93696104730988573316341785),(1440,114856365533520330727522364),(1441,15385147569556574478372),(1442,17614096554156082120650568836170743836),(1443,208915598770283),(1444,208915598368797),(1445,14093884496544902029359),(1446,22817710147),(1447,130870057080718317827858439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562534,get4 s1562534 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562534 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc617886510d69 0x2b1a35ac30d0665 0x15a2563c3c9078e 0x5443904b518b3a) (w 0xb1c1a04b5382b2 0xb241a14b558592 0xd0e2cc8b468593 0x2d1e104820704f5)) (q (w 0x2d5e03680f902e1 0x132c26883e310b1 0x11241f34b59969a 0x167c2cd863096b7) (w 0x2d462cc8b5096bb 0x10925afcb030c4d 0xf41e74b618926 0x2d3c585817096c7))) (q (q (w 0x2a1a585c67700ce 0x3342654a8780ce 0x4c38040cd81d6 0x1c825a7c00d002e) (w 0x2adc13f4b658236 0x7dc0ca4b6782e2 0x2d8e1078b6296d3 0x20322b2c5650c49)) (q (w 0x14e431a4b2b9656 0x16642ce856696d7 0x2dbe30e863296db 0x1d3e354874f0b71) (w 0x109a5b8c75b0b8d 0x155a50cc5551432 0x92c13d4a1b9436 0x18e42f4863696e7)))) (q (q (q (w 0x109a31cc96d0c6f 0x1ad25bac6731622 0x101a5bbc3910232 0x2c3433b86e1150e) (w 0x22dc2ab83db0e6a 0x14e403c85911436 0xf7445844078a5e 0x2dee387856696f3)) (q (w 0x2df62da84490c4a 0x1ac25bfc8bb0e55 0x17043184b818742 0x2e1636389489707) (w 0x250c57041918322 0x10dc55a8acb170f 0x1c5c1224b89961a 0x2adc13d4b8b95c6))) (q (q (w 0x2c1c5ab8ab4971b 0xf5c2114b37966e 0x2e4630a8a8a971f 0x14bc5864b938a76) (w 0x2e1c0b74b958a72 0x2c225c3ca1f156a 0x12cc2644b9781ea 0x2d1c574856a9733)) (q (w 0x1ca2574c207041a 0x28742aa84710c72 0x2e1c5c48b950926 0x183c56d887f07b2) (w 0x18e64b6892288e3 0x5ba56dc5931609 0x48413e8ab7956e 0xc341a8891f0496))))) (q (q (q (q (w 0x2e1e1ee8a18960b 0x2e26109820f0661 0x13f44708543116d 0x23442c9849f00f2) (w 0xffc27d4b9b922a 0x5bc21186090242 0x39433786ed0666 0x2e761ee88ad1176)) (q (w 0x154c569853b1655 0x1e0c33b89a515ea 0x185456686250f0a 0x232444f88c1119e) (w 0x15525cfc8cd105e 0x2e8e0b88ba19236 0x203c5d2c0e50a76 0x161a5d3caf10d6a))) (q (q (w 0x2a445d4c4fb0c0a 0x1c7c5d5c1550826 0x28dc4bd82390142 0x2eb610088db106a) (w 0x101e30a8407129d 0x236403c8ba7111a 0x237c2d5849f1146 0xde45214ba791ba)) (q (w 0x237c24f8615174e 0x1ad25d3c8dd11ae 0x2cb440a849f174a 0x2e965ce89011126) (w 0x2e7656d80791739 0x1b64238833d1329 0x5c45658a87098e 0x1cd4394867702de)))) (q (q (q (w 0x127c30a88b70aae 0x20fc45789011206 0x2e943078b9d11fa 0x131e5cf8adb00f2) (w 0x1f843fc830d1475 0xd823fcc3910fce 0x252c39682eb05da 0x1304582883f1202)) (q (w 0x2b541ee8a9d0cde 0x3d44588171078e 0xd8656d80790ff2 0x16ac203c49f080d) (w 0x25543fd87f70fd2 0xe4403c83dd1162 0x127c30a8a428983 0xd8426089011206))) (q (q (w 0x2e9c26383790772 0xd865cd84fd173e 0x13064808b790ff5 0x13f450c83dd11c1) (w 0x24142c9849f00f2 0x5ba263c91511a2 0x14ac26347e99742 0xe445bf8552898f)) (q (w 0x130646e84c107ba 0x28641ee817511bd 0x11c20bac4c1093e 0x1b4444983850736) (w 0x39407a8ab50d6a 0x5bc0b880cb0096 0x1cd42d883790cee 0x28744a88a8b10fe)))))) (q (q (q (q (q (w 0x127c30a8a190aaa 0x22bc48088d71206 0x2b6c0ba88fd107e 0xc6c27e8b9f00f2) (w 0x5d61b084c70a56 0x86c2db82a70e25 0xe6c1d0876905e2 0x19bc34f878b0c6a)) (q (w 0x1aea153c60f0c2a 0x1cfa178c8bb06f2 0x1bb459043618b56 0x164c24f85431176) (w 0x234448288e10722 0x25d2238c7ff122a 0x26941cb85d7158a 0x19dc4b689a70e82))) (q (q (w 0x1dfc3c183c50d9a 0x189455f87850ef2 0x2b3430a83910c1e 0x1fb459587a50b1e) (w 0x20c446588c1119e 0x231c466882f1192 0x78c0f481df04d6 0x2eb41e244c183da)) (q (w 0x236c40787a7157e 0x2262263c3911712 0x206c48982a715e2 0x2b1c24f854f120e) (w 0x22ec57486ed1642 0x1e40f681e307ba 0x2845d58700854f 0x2afc1e2897b0472)))) (q (q (q (w 0x23fc40a87ad146e 0xe445c484c7054e 0x13f423884c115b6 0x77c0f481e303da) (w 0x1bb2263c17504d6 0x1ff445283dd06c2 0x153e3f787fb0fea 0x237446b81cd11bd)) (q (w 0x1ca41cb8638839b 0x2afc2a8860f078a 0x20543d6849f165a 0xa9c47f89011206) (w 0x131c5c4852b039a 0x130456d854f0722 0x77c13584fd08e2 0x5d40f681e303d2))) (q (q (w 0x736498856682eb 0xa9e3f083911711 0x1892238c60f12c1 0xb7c13444c18c2e) (w 0x132a263c5870b06 0xcca2a7c553133a 0x264431845d79046 0x185431846398aa6)) (q (w 0x1c4e57a8ad28da3 0xcca0bac4ff02e9 0x9ea39fc119071a 0x127c53b46c38d86) (w 0x2d5c5ac47699186 0x14e433b8b0b134e 0x254407287850efe 0x234c23586b50c4a))))) (q (q (q (q (w 0x239c41b87690a06 0x18542d5830d0b1e 0xe4455f86b888d7 0x7b43f888110f52) (w 0x23a40ef81e903c6 0x9ac477846b1072 0x23b40ba88e511d6 0x101c461446b82ea)) (q (w 0x23ac2d588e7114e 0x5d4235888f11ca 0x140c38988d2880f 0x1e143c18677134a) (w 0x239c45388370c4a 0x223c20386150b56 0x5d447288eb08d6 0x11ae23f85cc880f))) (q (q (w 0x1cfc10b892d11a5 0x11ac2c586071406 0x2f403f80551186 0x1ccc0568a910186) (w 0x25ec11c80a112e6 0xe4455f83c50766 0x7b43f888110f52 0x101c0ef81e903c6)) (q (w 0x20e4474826b11de 0x23b40ba88eb11ca 0x16d42b3407f82ea 0xf8c495417587b6) (w 0xf8e4a5899b0b6a 0x101e047824b0519 0x1342389c25506a1 0x161239fc3e501f2)))) (q (q (q (w 0x3742614769874a 0x1fde0f489508fc3 0x1fe60f684a10aa9 0x75c0ea82e1016d) (w 0x208e186835485c3 0x27ea452c5b50c55 0x267c27648bb80a6 0x28fc3c548cb8aa6)) (q (w 0x236e1c089230c2a 0x13541c085f31515 0x23a62a9872b1336 0x2c324b0c0af03a5) (w 0x1b741f449fb8802 0x288c3164a1d8c76 0xcd453a82449477 0x29de1c983c4947f))) (q (q (w 0xce255fc95b06a1 0x12bc3424ac5848a 0x160c0438584958f 0x15d2569c5c11597) (w 0x2140bd4ae98aba 0x15742b94af1821e 0x248a585c5a9160b 0xb8c5374b218c1a)) (q (w 0x2cae27f885a94df 0x247a596c2670e09 0x21c254bc30d152e 0x17437c487187ba) (w 0x1be61a9835101a2 0x2b2a530ca610aa5 0x2de62e08b578aba 0x11e25bfc5c30c61))))))) (q (q (q (q (q (q (w 0x24f42e1840108e6 0x2de4318447392da 0x2e6e394896d08f3 0x1c6a4e0c9c10bbd) (w 0x26241e24b9d8c1a 0xd405e4b9f83fa 0x2de43194ba58062 0x182404384fa974f)) (q (w 0x2eae0ab835306ae 0x2cea5d6c6eb0849 0xf742684b3b86f2 0x14b425b88ca975f) (w 0x2ece09984ee9763 0x22c25dac55d0c15 0x22a40b548b183d2 0xccc1888b629153))) (q (q (w 0xf245d94bb78672 0xc8a5dcc6110796 0x78446549d193a2 0x8d419c4bbb8a6e) (w 0x2efe15e8240977b 0x297a3bac7750e39 0x1d1a52fc3cd078e 0x2f0e1928bc18cae)) (q (w 0x5ea5e2c303167d 0x2f120fcc1f9011a 0xc0c2fe4bc58746 0x185430783cd0796) (w 0x2f2632b8324978f 0x297e52f821f1785 0x13344f18bc71179 0x2f0e1e383cb01f6)))) (q (q (q (w 0x160c13284890b99 0xfe42bb4bc78b0e 0x2f362e085889797 0x163420f8ae71541) (w 0x2f3e1e383c9115e 0xa325e8c07502dd 0xc0c37e4bd38102 0x2f5e16085be97ab)) (q (w 0x16fa5ecc55d0aed 0x16345504bdb857e 0x140c5ab889f115e 0x2d3431888a30b82) (w 0x28a44cd89310f22 0xf2c1e484e90e2a 0x22ac29a88870c22 0x2a8645c88bd0c2a))) (q (q (w 0x1574032864b10ad 0x2c44437842115e6 0x1f145e7870d1786 0x13f44518501169a) (w 0xf1c45983c9113e 0x2a8445388ab110e 0x108655088a709fe 0x108424f84ff113d)) (q (w 0x108655088a71156 0x22e242bc9930c6d 0x6ba210c8b50842 0x14dc2a94887813a) (w 0x22e612f828a9167 0x15ca4c9c25d06a9 0x1814550c577177e 0x2f0e12e828a977f))))) (q (q (q (q (w 0x2f762ae82370aed 0x22f25a6cb4d1145 0x22ac1e583c914a2 0x266c2828b4c94a3) (w 0x229a528ca510e2a 0xcd2453ca510a02 0x94a528c235020e 0xaec1204b4d8d2e)) (q (w 0x2f8626e857697bf 0x26ca5f1c965068d 0x17324d9c413015a 0xbcc4dd4be585b2) (w 0x13540f08a7a9377 0xe6c1d089c494f7 0x2fa630a895097cf 0x268a5f5c03d0481))) (q (q (w 0x185431c4bed8aba 0x3bc080864897df 0x18444b2834497e3 0x2fce49e89410266) (w 0x2fd630a83810c51 0x15525fbc37f0c51 0x8a25fcc4a103ca 0x191c347813d1646)) (q (w 0x18b25fdc6b10d5a 0x273c1bf8321055a 0x11a42024bfd9296 0x2ffe514892688d3) (w 0x183429a89951461 0x20dc419849f0962 0x141c2808505105e 0x300630a820d0416)))) (q (q (q (w 0x183429a8bff0bf9 0x2ffe106820b0962 0x212c601cc01108d 0xd42602c84f1076) (w 0xffc2754c0784ba 0xccc06884449813 0x127c50d4c0b8e2e 0x210c1028a8e981b)) (q (w 0x2a3e186805d1816 0x15140f18ad91641 0x11140ac88371076 0x200438b833301a2) (w 0xebc1d8884f06de 0x8145478351072e 0x1116425830d1086 0xdba389c3af0e25))) (q (q (w 0x81422282db1086 0x1d0c3c086249003 0x16ac2c78a8f9672 0xd5412e8821108e) (w 0x8ec41f884f0c2a 0x81448f83ab0542 0xcc4421844505b6 0x816425830d1002)) (q (w 0x1eea222c5ab0ad1 0x212c42782051806 0x16ac54742059076 0xf742b54801907e) (w 0x2a3e032828e9087 0x13b24b5c26312d5 0x1cc0b849a99352 0x2ce6099834695b3)))))) (q (q (q (q (q (w 0x213a4d9c07d1365 0x300e10288290c1e 0x1a12605c45d07f1 0x2bcc2a8812107fe) (w 0x2a6c4d284af068e 0x1a7435286fd1282 0x164c03c8b470d3e 0x127c106820b0412)) (q (w 0xde42d48a20968f 0x2ab2510c6290c4a 0xe445de8a0301ca 0x269454481e90fbe) (w 0x208411a8a210f06 0x211c496883f168e 0x13f43dd882f1066 0x20a4103850109fe))) (q (q (w 0x213c30a8c03040a 0x1bf23efc83b1096 0x836106820b0962 0x20cc2828b390f75) (w 0x1b344278615041a 0x82c10487930f16 0x300c42582051052 0x18c2510c7df106e)) (q (w 0x2d1e30a8b398a6a 0x28846018c0f909e 0x212c3ef88371076 0x213c30a88009443) (w 0x212c51085c116ae 0x140c4194a219076 0x18542c68bff105e 0x1e4c366834697ff)))) (q (q (q (w 0x4cc5ff883f08f2 0x82c1048c010f76 0x288460182051052 0x20dc29a884b0c2a) (w 0x211c427883b0fbe 0x15dc22e85a0840b 0x79c0b847df8aea 0x2ffe28288329443)) (q (w 0x1614600c4850829 0x524040817a9807 0x2e6e5cd85509823 0x17042ef4c139002) (w 0x13ac0b08554982b 0x1e441ff8a13134a 0x208423c8bed0f1a 0x304c2c68593107e))) (q (q (w 0x211c427849f0a6a 0x304e29a8c129043 0x20ea60bc49f109e 0x273c10383251042) (w 0x81e1058205104a 0x81c410c503105d 0x81e5ff87bb1066 0x20bc41d8c17108d)) (q (w 0x14d423c4c178a06 0x211c2c6883f109e 0x1e4c60b88211076 0x20a409983470d9a) (w 0x8245ff87bb040e 0x22ca103c8330416 0x1854427420983c6 0x2086522869c8417))))) (q (q (q (q (w 0x1052103c20b040d 0xe5c55f482984be 0x304a459c5c104ba 0x20bc41d849f0c2a) (w 0x213c42388330a06 0x2d5c2e08c0e957f 0x20ec423858d107e 0x20bc55f82070f16)) (q (w 0x2002103c8330a06 0x2d1c23c85510baa 0x1e2c39586150a6a 0x832400c83b109e) (w 0x211c10388010416 0x82e1898350840f 0x1eea106c2ff0519 0x81441289ad180a))) (q (q (w 0x81e103884a9003 0x27e2417c61b0df9 0x1834427483b8626 0xf5c5824207840e) (w 0x81c27e8836935b 0x3ec4d684d0957f 0x16ac41f85010f76 0x212c30a86250b52)) (q (w 0x211c1038837109e 0x8144128abf1066 0x195c3c286bf13c6 0x2afc4008832840b) (w 0x1942134205840a 0x6342d3860a840f 0x1f1206fc37501be 0xf342ad47bb914e)))) (q (q (q (w 0x1bde1e686f68ab7 0x2f5a1e6c3cd0db1 0x2ee43dd46d988ca 0x20060aa89b28f8b) (w 0x2eca412c60f1625 0x7a445048338c22 0x11ce2a08472906f 0x26a241fc61117c5)) (q (w 0x7a45cb48478c1a 0x12b421c84aa9097 0x12b61888a508957 0x11ca427c60d168d) (w 0x3c458b4473892a 0x289c3e448a1840a 0x1bdc35647318e62 0x18c415782d306ba))) (q (q (w 0x1e441a186251642 0x1c54514894b0dfa 0x183c1858137124e 0x1ab237bc2050962) (w 0x18c415782d306ba 0x1e441a186251642 0x13bc38a8a291296 0x19ac31d8403027a)) (q (w 0x183c19d84210cd2 0xd745c0466b840a 0xd0c3128b21055e 0x1c54514894b0f22) (w 0xabc35648a7840a 0x1e2c3bc8b5d0c4a 0xd741d086fd132a 0x26a6102860f067a)))))))) (q (q (q (q (q (q (q (w 0x10dc08181990d5d 0x252c37e8343063a 0x26a431a878b0f22 0x229c2748401079a) (w 0x4cc55a86470c92 0x183c19d8421027a 0x60a335c2050cd6 0x170c35485130332)) (q (w 0xe84328874b0b72 0x2c8431882af06ba 0x1e4433f83430c4a 0x28a450988a71296) (w 0x1bdc33589270e2a 0x12c4307833b0842 0xf641ef83dd131e 0xf344ca4183840a))) (q (q (w 0x100c09b833d0c92 0x25b427484ed1642 0x183c19d8421127a 0x60c26545b9840a) (w 0x16e43bc87070c52 0x60e25883dd07be 0x1d6c1e685ab0b8d 0xe8415785fd0d66)) (q (w 0x18a4200833d06ba 0x2c843188b5d0c4a 0x25b43c184e909da 0x132438389e3127a) (w 0x814258860f0306 0x16e611283248307 0x12c41ee870b0991 0x1abe1028a1c8cd7)))) (q (q (q (w 0x1bde4a0893d107d 0x1c2e1928bc10ad5 0x1d2e0b5895f124d 0x1e1e2fa85fb0f0d) (w 0x20fe24f85ab1475 0x2d3a453c13302d9 0x49c27648ff91fe 0x2a24416872a92bf)) (q (w 0x1c942a349a98b56 0x16b42b345478cce 0x64a392c5f707b6 0x64e0ed81dd03e6) (w 0xd1a4d6c6af0991 0x40a4d9c1370616 0x40e102863b0cd2 0x23ba115c2a50455))) (q (q (w 0x207a152c53b0a6e 0xa9615288110a6a 0x1f72334ca4b1399 0x1e5a3ccc79903d6) (w 0x1e663cc81e103ca 0x287625284a11199 0x267e2a8899f124d 0x1792286c50d0aa1)) (q (w 0x2dfa513c2c7059e 0x18f2525c5f30bda 0x129c31b463d9262 0x4b42a28846894f) (w 0x2afe374840494a3 0x81429e85411389 0x2c5e30284de9627 0xaa20bfc20502fd))))) (q (q (q (q (w 0x81431d42a9840a 0x1610280048c77 0x216231fc2050c7d 0x8143244859840a) (w 0x2ad61028ab48c93 0x1ac2323c2050c8d 0x81435946b1840a 0x1ab610286ac8d67)) (q (w 0x196a328c2050ca1 0x814149465b840a 0x1df6102877c8527 0x27125a3c20516b1) (w 0x81459b49c5840a 0xea610283a8966f 0x2f9a50fc205143d 0x8145f84b4f840a))) (q (q (w 0x8161028bfa96b3 0x13f45bfc5050f99 0x27141ed85669703 0x234c28087ca972f) (w 0x1f5c28288dc9767 0x191c34c82509773 0x71402381c69783 0x71632386b0808f)) (q (w 0xd525d9cb811765 0x15743d14bd792b6 0x239410f885e8f47 0x2f9e0ca81b697c7) (w 0x1a4611486470d21 0x1d2a253c49f094d 0x40a5f8c6110266 0x32c02586fd063a)))) (q (q (q (w 0x249c013819d0ac2 0x1324314862509d2 0x266c4a58a130996 0x2fbc427878b0f1a) (w 0x14d425887bb0c2a 0x192421b40cb8c1a 0x124c200841e8207 0x158610f8324883f)) (q (w 0xa225fdc5b51389 0x1fba5ffc28d0062 0xafc0dc4c0581e6 0x8445754c0f8582) (w 0xc8c012869095d7 0x104c2c340258642 0x14b4586469184be 0x9545394c138a66))) (q (q (w 0x40a539c35706a6 0x87c4964c1787b2 0x17fc30383769833 0x1844099834486ef) (w 0x9a42c54c1b8606 0x15602a8414983b 0x1b8658686e10809 0x60e30a85350305)) (q (w 0x132260fc0fb02d9 0x16c44e24c219336 0x309609986f69847 0x2afa613c13309d5) (w 0xec1fc4abf8c92 0x15d45f585729853 0x30b609b84ec9857 0x3c02f805b0325)))))) (q (q (q (q (q (w 0x30c602e8268985f 0x34e01d80d307a1 0x15a2619c14506ad 0x7e261ac2ab055e) (w 0x9fa61bc105027e 0x2b2c47a4c3980f2 0x1a622d1c5a50b46 0x21c1ab45a58c8e)) (q (w 0xd744e248f58762 0x30f629a85509877 0x25943bb4c3f893e 0x2a924b2c9630eef) (w 0x310e3128c419552 0x309a622c21f0641 0xc141904c278a6a 0x3ec1ee84ce988f))) (q (q (w 0xc540a6864c899f 0xf942b5464d897a 0x12642ab4c498442 0x313612583509897) (w 0x2ad2627c079084d 0x2ad2628c6ad049e 0xdec3134c5380da 0x125c4e24c558c32)) (q (w 0x31662e286ac98af 0x316e128865b0d29 0x2ad24ccc3dd1331 0x4c40b64c5d8202) (w 0x4243804c5f80ce 0xb1c1294c61822a 0x9fa631c27b04fe 0x177c4834c6580e6)))) (q (q (q (w 0x31a60fb881298cf 0x8ae13d822b04f9 0x1b4a635c18b03a5 0x1ab21c3c3870526) (w 0x99c2c346d3969a 0xebc10882a0969b 0x168c1a983550756 0x167c2ce899498db)) (q (w 0x31c61ec843698df 0x255a639c61b086d 0x31d610f83030432 0x156a63bc0ad00c5) (w 0x1ab263cc4010d52 0x311a63dc2ed05d6 0x1a6c1294c4786f6 0x132234dc401086e))) (q (q (w 0xd45ef4c7198e2 0x84c108835097bf 0x100c035842298fb 0x2b7609b8adc98ff) (w 0x25ea150c5a30541 0x168c523497b8b46 0x1d962d18764948f 0xe32325c5a30c95)) (q (w 0x168c51a438d8b46 0xdbe2d1836e946b 0x323a8c5a30ea1 0x168c4c4400d8b46) (w 0x4e2d180129313 0x2e7a00bc5a3002d 0x168c4dd4b9f8b46 0x29ce2d18a729377))))) (q (q (q (q (w 0x26522d1c5a315d5 0x4fc3904aeb8612 0x2bae30c8aea9903 0x1ad2641c98d0f9d) (w 0x7fc3f94c858722 0x32260a98356990f 0x151a328c6510d9d 0x151e5a789c50732)) (q (w 0x1e5a367c1f70ff5 0x1fca3cbc1fd03ee 0xe443ff4c8b98d2 0x323e0328758991b) (w 0xf12648c25506dd 0x32564bd8c939376 0x1ffc116830f03ee 0x39407a83390666))) (q (q (w 0x7ec4da4c9790a2 0x21b407d87c2936b 0x326e2fa83209933 0x21e264ec08d0f49) (w 0x13ba64fc7cf01f6 0x83c19a4ca18806 0x3fc3e042138426 0x1f423dbcaa70f6e)) (q (w 0x3282651c87b01f6 0x16ac2b74ca1827a 0x329611a8bd88adf 0x1cea653c0af0179) (w 0xa82654c105021e 0xed41504cab8316 0x62c64943b5876e 0x29de17c8a769927)))) (q (q (q (w 0x18a656c22d15c5 0x15a2657c2570166 0x11642194cb1842e 0x1aae30b86aa9967) (w 0x32d64c983150e91 0xa82143c051050d 0xc344c94cb78756 0x32ee16682509973)) (q (w 0x154a56ec9b315ba 0x75a65ec53502c2 0x325265fc1d900ae 0x25ec65f4c958316) (w 0x181c1a84cbf992a 0x330e64a81b29983 0xf1423182ff014d 0x32544bd8cc3035e))) (q (q (w 0x118e3248c70814f 0x31c6040814302f5 0x3b607e80ed08c5 0x3f61d8825d1865) (w 0xf12231c3af196d 0x305a142c339050a 0x54c39d4c1787be 0x17143194c33829a)) (q (w 0x330e0458702996f 0x1e8a417c3cd105d 0x324a662cbed06e6 0x17142f04c938ea2) (w 0x33261e686fc998f 0x332e5ff82490511 0x20ba114c2ab0451 0xf7c1ee8c170c92))))))) (q (q (q (q (q (q (w 0x83c5268826905f 0x300e6018586999b 0x1f6a667c3730b09 0x1f3a668c7ff01ea) (w 0x249a669c7f301ea 0x183451489a5197a 0x204c6198c6c997b 0x3246648835099ab)) (q (w 0x293453a823319a9 0xc3407285350a8a 0x640f08b9299ab 0x50439d88030e42) (w 0x293411981450292 0x66186833306f2 0xc3459083971921 0x1f6407a89549007))) (q (q (w 0x28a43c880191006 0x32141418121124e 0x33341868cd50666 0x21e200cc60d01ca) (w 0x2e45ff48038a6a 0x27405e80c70902 0x1ca45fc879f05fe 0x249c0458807127a)) (q (w 0x7fc090879b028a 0x5ec0458cb48173 0x141c43988790172 0x200c30681ff1822) (w 0x1e6e15786508173 0x18a4312835d05a6 0x2e4e30a89230da2 0x32f43c187911106)))) (q (q (q (w 0x200c05c87c110f2 0x2e630680e5032e 0x3b209ac3790269 0x12c200899b0d56) (w 0x2684465872b0332 0x201c0f085531516 0x1834437861501fa 0x141c43988830962)) (q (w 0x1f943db880310f2 0xdba00cc0190172 0xc3419980b98e26 0x6444280e501db) (w 0x32b200cc0e5199a 0x3f61db83b5071a 0x3f416b828702b5 0xc341c6825506a2))) (q (q (w 0xa1e1da8c0681fb 0x3f6084832f01f9 0x118a1dbc4310a11 0xa1c0ad46ab845a) (w 0xc342708463152e 0x138407e8ae3045a 0x2b8a07ec1090222 0x247c16d838d0d56)) (q (w 0x65c64282a701fa 0x2e618680b881fb 0x2e438b81730239 0x2e626280ed01a2) (w 0x2e463e83b91711 0xa3205cc0fd1972 0xb8c1b940ed80aa 0x181c1ab895b1346))))) (q (q (q (q (w 0x14d438d40fd86aa 0x97407e812110f2 0x6405c88850c1a 0x18a40ce8b928033) (w 0x1c54514894b0f22 0x14d438d89271196 0x29a05cc6150962 0x4761c8892108ee)) (q (w 0x25a20b9c2570519 0x47212bc6c51336 0x1f459342878222 0x11cc2008bac854f) (w 0xee6620862885b7 0x2fea23bc3111985 0xb1430b86190b6e 0xde41c683b90886))) (q (q (w 0x1d32355c1110672 0x226454288039606 0x278c3a187830abe 0x222c56a8aa50e1a) (w 0x157c00c84b11136 0x2b5608889de9343 0x271c1bc89d711ed 0x27944098c710e76)) (q (w 0x263c30a81110306 0xa1a4ebc233042e 0x2b544eb880d03e6 0x44410989a1131e) (w 0x1aac376841e83e7 0x12c41ee88fb0d76 0x444109833906f2 0xa1e00c842111a2)))) (q (q (q (w 0x2344355c92d1229 0x7ce0f98287042e 0x278c3c1874d11ed 0x18542588183154a) (w 0x31c423b817a850f 0x2b345404477866a 0x12c423b89d781ca 0x11de0fd86150abe)) (q (w 0x5ec3d281350509 0x25ec4eb81fb03f2 0x48423b820f045a 0x231440685350172) (w 0x18544c782870fda 0x4d6308855f0962 0xa3c040808d0ead 0x6c010866b0942))) (q (q (w 0x1a4c1508227056a 0x15ac4e28437058a 0x185c30c85b70b6a 0xc441dc84430be2) (w 0xce419a8379061e 0x64210826b0426 0x12c4552870d0e86 0xf7417886ed083e)) (q (w 0x89e04088b88043 0x278c3c1874d0e4e 0x97c3934285954a 0x159c2d581790516) (w 0x41c08982850be2 0x2a9438687430042 0x1aaa010c3dd0962 0x234447d8021042e)))))) (q (q (q (q (q (w 0x864d081f3026a 0x4d604580810e41 0x1cac48b8c3f1225 0x23e455281f39336) (w 0x862588021119e 0xa16380813f1029 0x15d4143c45d0b7d 0xafc14342f18aee)) (q (w 0x2ef451985770aea 0x89c39b4287846a 0x8d425682870226 0x60c48243b99126) (w 0xa1c221c8c711e2 0x19ae605857488ef 0x2ab414783bf1405 0x1a4e30a873b0102))) (q (q (w 0x280c0408caf06dd 0x203409083ff042a 0x2e45618aad0e06 0x18544c786930306) (w 0x89c39140818c22 0x41c08984430102 0x841dc847701ca 0x8d422140818032)) (q (w 0x8400c83b90102 0x44c45c87208103 0x8d42568135050e 0x141c01080811206) (w 0x2064ce8aa48043 0x4d612c82f50511 0x8427084c50a11 0xa1e5a58cc6844f)))) (q (q (q (w 0x302a17ac04d157d 0xee62bb85750076 0x25b44ca833d1641 0x15643eb874d0ef2) (w 0x14d430884b11596 0x2e406585c10c2a 0x1f4400c87c30c22 0x32e01087cf0fb2)) (q (w 0x1f6a19ec0831171 0x10ca065c0210196 0xff6235843907fa 0x10342c482d917ca) (w 0x110e041825f1232 0x11de5408cbd0f05 0x12c444c8a850e9a 0x224429a86151126))) (q (q (w 0x8b415044ad9136 0x1a4e1998339061e 0x322c08e438d871a 0x20f407280f519a6) (w 0x16ac54046ab9026 0x18544c786ab11ee 0x1aae25888f911e2 0x5ca05cc60d0171)) (q (w 0xc4417987210106 0x1ff41998921071a 0x39407a821312aa 0x1aac29a80b90e36) (w 0x6430684ad0266 0x8606582270042 0x22720b9c2fb054d 0x1c8a153c0190042))))) (q (q (q (q (w 0xe4449089c70886 0x78c46542fb8ffe 0x325c152881f095b 0x12c427087ff0722) (w 0x1aae099861101ea 0x2454022849d0dc1 0xbec0f487590aae 0x266c3958417098a)) (q (w 0x1c6c29685330996 0x24f441986110266 0x23ec35584cb0e0e 0x6421082270042) (w 0x8625882a70196 0x3294065c4310c95 0x16bc61142a78aba 0x84153822685f7))) (q (q (w 0x21e40c188848043 0x21cc441801910da 0x17342c142278042 0xa9e601841504b2) (w 0x59a325c9cb0991 0x132432589e30be2 0x141c11341678b56 0x12b629b84ac844f)) (q (w 0x2212355c55d1469 0x1f0409988790172 0x844368883044e 0x2dd40b740198032) (w 0x2e61fc8a348043 0xee2113c8290b09 0x192a39bcbbd1406 0x1a40b6464b87ba)))) (q (q (q (w 0x20a60a18c808eaf 0x15e207ec25d01f9 0x40a45cc23707e2 0x278c4b441038806) (w 0x97460149a18d7e 0x275e1da8a729397 0x249c1a3846f05e9 0x249a17ac4b109de)) (q (w 0x1d0465849e5940a 0x2a16283888a94e7 0x5aa21ec6ed0879 0x92c1a34ac39372) (w 0x5340a9872095ab 0x2c9e610878a9607 0x1e4449d88b30da1 0x18342a289271452))) (q (q (w 0x4840a2881311f6 0xefc65f48b381fa 0xf740b34b4b85f2 0x1f7a5c9c4b116eb) (w 0x23c43efc2370aba 0x1cec04588f71726 0x263c4098143027e 0x261c459889111f6)) (q (w 0x294c2644b9382be 0xa9a529c4b1145e 0x23c42ae8a350872 0x1eac52983d707ba) (w 0x5ec0fc8c7100ca 0x105c4c7881309c2 0x2f1a153c8fb11ee 0x32541bb89b700b6))))))))) (q (q (q (q (q (q (q (q (w 0x26ec1df83bb1696 0x5e412f828d05f2 0x204c41e82a71952 0x194c3f9898f131a) (w 0x2e4c44888fb0c2a 0x57c4c380191166 0x3ec2a2871a82f3 0x3ec4d08938854f)) (q (w 0x2d3c3668c1a9167 0x1c442a0853d0b5e 0x1506265871b1502 0x138426284170a11) (w 0x16ac45c88f0931b 0x204c6198a810b52 0x22cc1bf85409173 0x263446288b91122))) (q (q (w 0x23dc3068615054e 0x22ac64f87cf11f6 0x6418d84b10242 0xe0440c454182f2) (w 0xa9e09682a69033 0x22e61d88a7713ad 0x75c0e9848b016d 0xbcc17f8083192a)) (q (w 0x85c1e2828b05f2 0xd1c57c83970496 0x95c4d083791836 0x4cc4c688c51166) (w 0x322c45c88910606 0x206415387f31026 0x327c3e788fb0c1a 0x12c40bc8541107a)))) (q (q (q (w 0x20e47c80190636 0x2ae20bcc3791455 0xb341d442a785fe 0x132240cc3470a83) (w 0x14b42738c1714aa 0x2c7a41ec4b10a66 0x1fec3d888b385fe 0x77c0f284910116)) (q (w 0x267c40d872701fe 0x5240a0871b1196 0x3f42588121028a 0x643eb89150a6a) (w 0x1f2415387948e4f 0x77c248849f094a 0x1c6c465899f0f6e 0x53439c87db0a6a))) (q (q (w 0x484258825b028a 0x1e9404588b2854f 0x50428387ed0e06 0x174431241418292) (w 0x1f6c381c615109e 0x12944a587910282 0x28a40ef8491093e 0x232c4cf80ff0e2a)) (q (w 0xa9c152871b124e 0xc6c25884e10242 0x5ec2838c9c8283 0x2fbc2e18abe854f) (w 0x20340f281390ba6 0x4e62588507054e 0x185442785d11501 0x50407e47958962))))) (q (q (q (q (w 0x50604180190e4e 0x60c393c5071199 0x22ce3eb8899122a 0x24140b385070a85) (w 0x4fc391808b0fbe 0x138429a82a50286 0x1c0c468413f8962 0x127c283894b0f22)) (q (w 0x249c4cf87151452 0x1ac209fc121027e 0x12945fe81ef0d16 0x267c1d0839b0e2a) (w 0x59e3c489271196 0xc0c4c78535126e 0x48409f87c30fb6 0x20c0a088b30962))) (q (q (w 0x51c391413f8032 0x31c43ff808b12b2 0x39407f817b03f2 0x265431183268117) (w 0x16bc2ba8c79042e 0x1d8c27785df0b52 0x1c1c3868657127a 0x170404584cb0e22)) (q (w 0x2dd44828b570aba 0x22e00c84b1093e 0x22c09b813d1079 0xc0c28388d1093e) (w 0x14b4152889d03f6 0x64270852b0a6a 0x127c25282a68117 0x232c4cf80e503be)))) (q (q (q (w 0x213a0a3c4b10e36 0x1ca45ab896d0b82 0x60c5ba8c3f1126 0x266c4d641f98962) (w 0x253c39585af0b56 0xa9c50e85438aa2 0xa9e28380e50202 0x25b439587950aa1)) (q (w 0x12c426587071336 0x2a1409e82a68c47 0xa9e07784b103f6 0x4e40ff89ab1369) (w 0x3bc07f8101054e 0x18540fc862301ca 0xf5c5854139828e 0x13240fcc5df028f))) (q (q (w 0x2d5c4cd87630b82 0x1544482872b0e5e 0x141c468849f16ea 0x64258808b0272) (w 0x12c40b3408b8106 0xc0c49b8535131e 0x7bc23485d28273 0x1a242a184b1094a)) (q (w 0x4f45ac863f0dd2 0x24dc07781010272 0x60c30a85350c46 0x1f0c3ed8303131e) (w 0x504459813f0116 0x1eec04180190962 0x4e661f88ce8117 0x506489813f8a0e)))))) (q (q (q (q (q (w 0x5020b3c507119d 0x484493893d0e52 0x22c48b85350fb2 0x1ca461f41418106) (w 0x20bc26441ef927a 0x10042a8872b1336 0x249c2748ca1026e 0x1eec258849f03de)) (q (w 0x226c0b383030a6a 0x244c3ec814101fa 0x20c00c808b122e 0x4cc45c88988117) (w 0x1c6c36787fb0242 0x245440d853517ea 0x132c4f187831092 0x188a09bc4b101f6))) (q (q (w 0x12942ab41418a6a 0xedc2bc42a783da 0x24141938217051e 0x18a42d485ab0bea) (w 0x2bfc1e283790c5a 0x5e449c43278676 0x7f4193889d1836 0x207c15387b505fe)) (q (w 0x1e0c10481370282 0x278c36686570e56 0x131426587111336 0x3ec0af84b109c2) (w 0x3ec090871a826f 0x22c09b89170a6a 0x22e20bcc0830032 0x5e407e420983ee)))) (q (q (q (w 0xd1c17f840682f3 0x7b436688cf0f66 0x249c5f8871d03de 0x5e444d83030266) (w 0x4dc48b89130a6a 0x20c00c808b01f6 0x26ec1dd820a8117 0x1d640f1881e826f)) (q (w 0x1c8c3ed814d01f6 0x2ffc03280511016 0x9740908137051a 0x1844428889d01fa) (w 0x12c4041808b0c1a 0x26742a840838032 0x7ac49a408b8996 0x7ae34b8c1282f3))) (q (q (w 0xa320f7cbff0491 0xc9e12e89a3085a 0x249a1dbc3ff1799 0x10542c544078eea) (w 0x150e0f28a9e88d3 0xe1a2bcc3790371 0x23c14742ab8556 0x188e3ae85de870f)) (q (w 0x184409d8a151049 0x2e0c56546e98a6a 0x1dd610e8c748e07 0x1efa3caca9509d9) (w 0x25ec0eb47df8a0e 0x93c201877a9017 0x92c1ff877a904b 0x1542417c5850b06))))) (q (q (q (q (w 0x1dc51740818102 0x212660084c6907b 0x2b62459c1ed159d 0x7b454f891b03da) (w 0x9fc34b8c7a9173 0xf1c60b493598c6 0x15141d1840692b3 0x267e0c48928880f)) (q (w 0x184e2ff86130e05 0x1c0e32b87750649 0x101a3bac9b902d9 0x5f2203c3030276) (w 0x5f629b899b094a 0x26861f8823f0aed 0x1e442a885d50c61 0x175649e8a290e52))) (q (q (w 0xa324d5c05d0b0d 0x2f724dac9e71376 0x1cac2a849e787e2 0xba41258278942b) (w 0x25aa517c3c506ae 0x333c2c34a5385b2 0x29de05880be94ab 0x8a657c82291271)) (q (w 0xca254acbd510f9 0x8d439b4acf9372 0xede12583b68e6f 0x29da160c2c1035d) (w 0x11ac15085cd0142 0x6045a84a7783ea 0x19c0b7418196ba 0x94e2d2825295b3)))) (q (q (q (w 0xc822d2c50f0309 0x147c2614b0b8432 0x4f44124b1f81c2 0x2cc1728468904b) (w 0x163439240b3816a 0x11a630889b2816b 0x1aba392c3cb10b1 0xf2455f43c7878e)) (q (w 0x21663088ca08d5f 0x20f2109c2130719 0x14ec2a1438d8b26 0x1a4e5c486928a87) (w 0xbea370c3c90dc1 0x183420342fb8b32 0x2ce16e80b2880f 0x324a16ec1f71929))) (q (q (w 0xc56e483d83ee 0xb6e24a82da9367 0x26a23cac6110f29 0x100c34d49a98b1a) (w 0x29e0fb80a68d37 0x8123c4c60d0f11 0x1c944d642058c22 0xbd63e282f4935b)) (q (w 0x4720b9c1f502e5 0x18444d9411d83ee 0x12b609684ac8f8b 0xbd234dc3c90d35) (w 0x1e445342f58c22 0x26ce1ee84cc914f 0x26ca55fc2d90541 0x2de42534add9336))))))) (q (q (q (q (q (q (w 0x170c35744a78a6a 0x2dd6522866c9697 0x2e0e20682650e09 0x33125c4c1530e45) (w 0x164443d4b9385c6 0x2b0c1924bad90a6 0x18f2093c307024e 0xffc5c7463d939e)) (q (w 0x155448d816a9587 0x2e8a5c7c537025a 0x28b25d1c079093e 0x12dc4e246498c92) (w 0x27408b81b8977b 0x2f5623786ae979b 0x2c40ed847d0189 0x272c02f89a297bb))) (q (q (w 0x2fe616b82a09397 0x24f44b685c1108d 0x15541ff87290b12 0x2af25fdc5350caa) (w 0x268a600c55d046e 0x1e8a605c3d507a2 0x126c22947a39726 0x144a229c5ad07b6)) (q (w 0x144e29e84b70c36 0x1df425b80b51619 0x14d423985ad89da 0x19e40c2461b927a) (w 0xe5c660858a830b 0x211c49783ff0b82 0x24f44b684ed09d6 0x2e4e25c8bc08cf3)))) (q (q (q (w 0x309c37b83b7108d 0x1bce08586f2876f 0x1bdc27683a11725 0x1084308893d17e6) (w 0x2832423c1330676 0xeda5c9c05f00b6 0x14d4099893d12da 0x304665581d8876f)) (q (w 0x305e23f847d05ce 0x2a22610c50311a1 0x114370491b9236 0x10941ed8102808b) (w 0x17c1ab4103884e 0x2b660988ad89847 0x81610f82190409 0x211c613c04d09d5))) (q (q (w 0x1bde49e81330dee 0x231a423c53510c9 0x219656d88cd0b1e 0x313a4f7c60d13dd) (w 0xc0c1024adb8b26 0x300a102c33b0842 0x460088211042a 0x2fe01b8033017d)) (q (w 0x3162619c4b709d9 0x126c2f385e50b66 0x30b224dcb0d18f6 0x93452d45b38972) (w 0x123403145e58742 0x2c8a031c4110b16 0x1acc5b8413d827a 0x2c8e23187648823))))) (q (q (q (q (w 0x5aa5b8c3031889 0x14740ed4c2d96ea 0x14760578bdd03a6 0xcc25eec1331165) (w 0x2b3c0b84331845a 0xd261a48424959f 0x1ed256acad50b0d 0xf842b54c4185fe)) (q (w 0x2f42110c5910442 0x29f44534c4583ce 0x2a633180a894fb 0x27ba331c0e502d9) (w 0xe8c09d89630eee 0x25760f4895c8eef 0xf261e483cb09d1 0x2e7a1e5c26706a1))) (q (q (w 0xf8444444e98626 0x1b4558407180e2 0x27be5ae890e92c7 0x2ac631882d30b8d) (w 0xe5c5aec30f173d 0x16b620085ac98b3 0x319e2cc859b18cd 0x139e1ff84e715a9)) (q (w 0x221456ac1190239 0x31c640f88510ffe 0x2e22373c6e70d31 0x2bfc56f4b89829a) (w 0x11542b94adf8f6a 0x82a22ac4a908b2 0xd62105c9b50756 0x12e44af4aff82a6)))) (q (q (q (w 0x31d642c8ab492bf 0x27a632c2ef18c9 0x16b4275409f85fe 0x2bfe1338afe8b5b) (w 0x18d23bbc5450eed 0xd8230ec61d0736 0x149a1b0c58d07ba 0x127c63345178a2e)) (q (w 0x17ec4ec4c79920e 0x87c2c883dd0e16 0x2db61ee8b6c98fb 0x6fe0df81c302d5) (w 0xe5c40b815706a5 0x70e4f786330a76 0x70a4f7c93116a1 0x25420e1c59b0b3e))) (q (q (w 0x55c40b81e30a76 0x2bea640c59f0b32 0x13f414188d901ca 0x25b457e4afb8b32) (w 0xa0c0e188d901ca 0x2bec186859909fa 0x239c479890b1902 0x2fa448541c38fa6)) (q (w 0x55c40b81e315f7 0x166457d4c818b32 0x242c1bc88be95f7 0xec41a98313173e) (w 0x78c0f688170f5e 0x3ec4228c8115f6 0x182457247af90fa 0x14ec40b815709f6)))))) (q (q (q (q (q (w 0x13f446c87af0a56 0x205c0ab88f48f5f 0x242a422c53b102f 0x21142cf859912a2) (w 0x21140f18816908b 0x3ec0b547af8f5e 0x23cc0e187ae902f 0x239c48785010fa6)) (q (w 0xe0454541c3912a 0x93462847af83d2 0x2662288098908b 0x11462d5858f0bc1) (w 0x3dc4228a1f068d 0x9a22f0c30301d2 0x1862c2858300c2 0x3fc19189970c55))) (q (q (w 0x183c5e248f58702 0x3fc4e884d49517 0x6642d8865093a3 0x144c31484cb0c4a) (w 0x1e9a0ccc6150962 0xb1c13f451380ee 0x2bee10f80790c06 0x2f165ff80930519)) (q (w 0x314629c85c30c6d 0x7e0b7801f02d5 0x1c92585c37f1615 0x134426580410046) (w 0x203a020c16b02e2 0x1d440dc4c8195ca 0x1d941718bd69923 0x1b423b2c29504c6)))) (q (q (q (w 0x16ac4b688d716f2 0x127c61f894f0e52 0x14d4306815f1306 0x1a3446f88e10c2a) (w 0x237a346c8dd11aa 0x235427084170632 0x325601985a09927 0x217a64bc36f0d25)) (q (w 0x2eb46274c9d80fe 0x21d4568887310a6 0x31f42fb89b2975b 0x84410a85869943) (w 0x32b641c840b1957 0xfba62ec0ef18b9 0xe521f7c215041e 0x2852657c215041e))) (q (q (w 0x2dba658c49f06c2 0x3ec6504b6f8736 0x32d61d082fa9943 0x24ae1ec85af1255) (w 0xa6410a821114a9 0x8562f887ea8423 0x273c49884f90b71 0x24344194299844a)) (q (w 0x1b642bc862689f3 0x3e432345798b52 0x93c11547eb81d6 0x160c16f85cc8457) (w 0x19c629490d8b0e 0x9ec183830518f6 0xc1610f856114e2 0xc1e186836f0665))))) (q (q (q (q (w 0x10fc1e883d51219 0x1e460f4a718422 0x314e0578750983f 0x132c54082150e19) (w 0xdfc1118c9a842b 0xd8421e4c9b873a 0x17cc277443d893e 0xc421945e98bd2)) (q (w 0x15cc15e84590482 0x17c43254cb9946a 0x32fe312864b8be6 0x29c2660c0e90c7d) (w 0x13e449c4cc3801a 0xe044e844f98962 0x331e258891713a3 0x7ae3e281eb0b65))) (q (q (w 0x49e074821f024d 0x266c49889990991 0x266628288e08f8b 0x275e4288b8913ad) (w 0x245447d89a9122d 0x333e24f8914999b 0x31c60f181e918e1 0x27aa666cccd11a1)) (q (w 0x85c66649eb80fa 0x33362818235120a 0x334e33b87350aad 0x238447d8c711999) (w 0x33364cc87db110a 0x333c0998cd302dd 0x234447d88ef00f2 0x333e435850309fa)))) (q (q (q (w 0xed43518b7306a1 0x5bc270815b0ce6 0x91403f8009000e 0x85c428855f0b22) (w 0x21ac03c832b0572 0xc1a0adc7db0242 0x56c4828b5714de 0xa0c28188d10656)) (q (w 0x333c44e832f10a2 0x32320adc8fb0fb6 0x1f6c0ad88fb03d2 0xcae5c6895c82b7) (w 0xcbe1258267113a 0xaa25c6cb8906a9 0x161c2ac8bb11692 0x10043828905122e))) (q (q (w 0x252c5888aa307fe 0x19bc339824d1262 0x4cc308832b16ce 0xcbc5c6889d12ba) (w 0x234403c88fb117a 0x164c48a42a990d6 0x1ffc39182a90657 0x464086811b065a)) (q (w 0x2344435821701ca 0xaa627e88ef0a06 0xcbe281832b11a1 0x9fc1cb8b9f149d) (w 0x19cc4a086a3068a 0x4cc308816f0cda 0xc04187830d113a 0xcbc03c88510666)))))))) (q (q (q (q (q (q (q (w 0x234427e88ef042e 0x1f6c154886b0a06 0x9fe55b827e8553 0xb8c53b88bb012d) (w 0x181c1878acb173e 0x1ffc3da81190666 0x214415481e903da 0xaa63ed88fb0a06)) (q (w 0x78c197c0790fd1 0x245424f886b025a 0xaa440f82a511f6 0x13f446888fb11de) (w 0x23ba154c7db0a06 0x56c15447e989fa 0x23844428999199a 0xaa6361834682b7))) (q (q (w 0x2c12361c30314f9 0x13741238241057a 0x2f24ccc31b0072 0x29de10080c70902) (w 0x1ed40f689a91229 0x148c292800d14ee 0x140c46887db042e 0x2b3a006c0310566)) (q (w 0x1ffc07981e90702 0x90c1238917001a 0xc6c10b89051566 0x140c468807911f6) (w 0x245a006c86b0fb6 0x19bc4e783290702 0x1e407981e902e2 0x26e40b743298fb6)))) (q (q (q (w 0x1aaa53bc1331492 0x3419487ff0a4a 0x234447d821709b2 0x82006c86b0a06) (w 0x207c250812d0656 0x77c10081f70f6a 0x2fac15c82bb0372 0x23bc47d86ab07ae)) (q (w 0x140c468807909fa 0x1d4253ec86b0fb6 0x8045e680c705ee 0xd42d487c70f6a) (w 0x2efc2b984550062 0x164c47d821710a2 0x2c5c468886b122a 0x29f421c83f309be))) (q (q (w 0x2da253ec5030fb6 0x6dc0dc84df0a3e 0xa5c15c8009007a 0x29f45598243048e) (w 0xc6c10b83290ffe 0x140c46888fb10d6 0x36282800d1332 0x1e14121c5e90c49)) (q (w 0xca635b8657127a 0x147e29984930ca9 0x19b44a0881912cd 0x184453b816f06fe) (w 0x227403a83030266 0x23bc281813711a2 0xbfc14084fd0f6a 0x1f6c10b890f10a2))))) (q (q (q (q (w 0x26a446842818376 0x8c440cc9050a06 0x85c42883c512f6 0x26660fb891511f6) (w 0x292435f89a51511 0xc41464a779842 0x29dc44e89d704aa 0x26641bc82b90ea2)) (q (w 0x23ec10b88510502 0x8dc40c4255922a 0x29da140c21713ae 0xa0448a48198702) (w 0xc54572428191f6 0xa041178b890e46 0x1ffc40c889d04b6 0x245447d821704aa))) (q (q (w 0x2e240578ba484ab 0x227456f82090ea2 0x1ed417f81bb10a2 0x2bc3a8809e8413) (w 0xd411780bd12f6 0x267a01ac2ff0062 0x5ce0b987230216 0x76406d851b1769)) (q (w 0x1c8c25e818903a6 0xd1c12589b500fa 0x1adc09986111282 0x13f452480af11de) (w 0x27c1bc838b0ea2 0xd40b9897b0492 0x1ffc3da82090606 0x9540ef81e903da)))) (q (q (q (w 0x85c428891711f6 0x3428287db0636 0x2f0203ec8e102b6 0x309400f895f073e) (w 0x22f444e861117e6 0x7e49e87db025a 0x24142ac858d0889 0x24c400f8bed1346)) (q (w 0x1ca41ff84030cee 0x155432a87350e56 0x78c135812d0a6e 0x23443f4849f0fb6) (w 0x85c47d89150a06 0x14140068917103e 0x36470815b00fa 0x180a00fc9ab098d))) (q (q (w 0x1ed203ec079156e 0x25ec1e2415b8182 0x34406c81ae82e7 0x8261bd884481b3) (w 0xfaa12ac46f0dc1 0xb5463b425b8892 0xa060568a0d0a3a 0x19c03c844f078d)) (q (w 0x5c40d184d1019a 0x1a0c4f1816b12c6 0x2a62066c0f50cea 0x2e4216ac55d0ed2) (w 0x1544f8439f8a6a 0x122448685cd010e 0x30944f984ea878f 0x1d32222c133127a)))))) (q (q (q (q (q (w 0x113e30a892512de 0x73228dc64b1885 0x177c4bb875f0be2 0x14ec22741cd8b56) (w 0x1d941b98bd6889f 0xbe4124465589ee 0x1c8e2f684c88dc3 0x32523b4c2ff14ad)) (q (w 0x8dc2ba857708ba 0x12fc34883d2846f 0x75a1e9c8270c0a 0x1c8c23c4819829e) (w 0x2c144cd896d07ae 0x21ec2d4872b0e52 0x1854658894f0aa2 0x21ea391c49f1106))) (q (q (w 0x252c4b6874d08f2 0x30fc23cc72b0e52 0x22f630688830c2a 0x11e24afc3b11755) (w 0x2e7223cc8830c2a 0x12c42a749638a6a 0x1f943db81e912df 0x29042a847b78f82)) (q (w 0x22cc2528ba09333 0xc2442248b383da 0x11b610b846c8613 0x2a1c097824f16e9) (w 0x21ea4d5c5ed0bf6 0x16a461549d78e9a 0x21d24f8c977052a 0x12b43e049f38e46)))) (q (q (q (w 0x21d44f984b1137a 0x2906442860d0a6a 0x248a52bc2951995 0x2e9a4b2c60d12ca) (w 0x256253bc8830c2a 0x2b8462783df0456 0x1e3436686a7142e 0x2d3c3478a770f26)) (q (w 0x21ec2d785b1172a 0x21f4437874d0c4a 0x164c24f860f0c2a 0x14e4297888300f2) (w 0xbec4bb422b8e46 0x29dc1cd83a10c5e 0x1dfc4b68a17175a 0x14bc29c822b0ef2))) (q (q (w 0x185443784c50e46 0x127c20b860f1106 0x179a115c8530b26 0x14d445e43df85da) (w 0x22f627e872390ee 0x22121efc59307bd 0x206245ec881117a 0x1f941e98a7101be)) (q (w 0x77c0f482370d22 0x214c43d8a890aba 0x164c2c689a50f82 0x21dc4bb87830a02) (w 0x60c295862f0c4a 0x127c45e887513e6 0x201c1cb833b0c2a 0x220443782fb0746))))) (q (q (q (q (w 0x22141cd88830742 0x14d409989e487a7 0x13fc3e088770c4a 0xf4c439897d137a) (w 0x220c30a886f05f6 0xe841cd860f1102 0x266c0cc43d3910a 0x32f438a8a130f06)) (q (w 0x21dc099871b124e 0x25f44de84ff0f82 0x11e42a8849f10e6 0x183c441887d0a5e) (w 0x1b420ccc3a10736 0x170c24b853914ce 0xf4a317c60f1106 0x2214440862f0332))) (q (q (w 0x14d409989648333 0x18be43b87c107a7 0x206644184fd0a0a 0x25b43c18a7713ad) (w 0x220c30a870713c6 0x21be2fb8b7a90a7 0x16ac2c68aa50e9a 0x21ee20b887b15a2)) (q (w 0x25ec05082310585 0x1e7c04f87e505fe 0xa9c2d4837903d2 0x269431286290aae) (w 0x29dc3c587911296 0x14043e0822b10f6 0x60c29d8877100e 0x1854413849f13e6)))) (q (q (q (w 0x220c40c887510a6 0x2214440860f0332 0x26f427f862e8457 0x22140cc822b10e6) (w 0x32f43c841999106 0x12c459088530996 0x1f0443b85350c1a 0x21cc4be89bd09fe)) (q (w 0x2214391822b9106 0x257c403462f9102 0x13f44f9852b0a76 0x6644368881110a) (w 0x2214115862f0fcb 0x10e4486422b9102 0xc4c1c98b9e8c5f 0x214e1a988199646))) (q (q (w 0x220444287e50e45 0x2624309883a8e47 0x32f455c8791077e 0x54c0a6871b0e92) (w 0x66443688530242 0x12440fb822b072e 0x11e4153879f0aa2 0x25f43db87c10c1a)) (q (w 0x201c4428535137a 0x13fc43b85031482 0x209c440872310e6 0x8ae58f80de8333) (w 0x38a0ccc19910f1 0x55c27d4479862e 0x1bc0348ab48c27 0xf1462981d88e47))))))) (q (q (q (q (q (q (w 0x14ec0f185548e93 0x18241a784fa8f3f 0x1ede0f68a9e8c13 0x154231acab10c69) (w 0xa2a3e0c5390926 0x1a42145c28d0dc2 0x12c425646e18aba 0x148629185208fcb)) (q (w 0x6ca403c1ed17a1 0x252c5af41b38ea2 0xb8c2e648279262 0xdc22f83f89077) (w 0x214e07b8cc0806f 0xad61b382b517f1 0x7d44c483ad18d5 0x21ce01183e690db))) (q (q (w 0x48e09181291569 0x2d32094c5f70e15 0xafc571470b881a 0x157443ac23b0aea) (w 0x25ac171835890ef 0xd9c35a487984c6 0x21ec06e891e90f7 0x34448f487b81ae)) (q (w 0x182c1b583710d6a 0xdc6186855d10f6 0x157413188750541 0xd6235ac371002a) (w 0x121418680d11076 0x157435a85850b0e 0x15d415f833686b3 0x29bc15043378476)))) (q (q (q (w 0x1ad42c28359066e 0xc342ae801506e2 0x26841dc8a6c802b 0x118c1e54359847e) (w 0x5442688770e42 0xdc62ae830d06b2 0xec1dc870b079d 0x157411d83370aee)) (q (w 0x161a19bc015061a 0xc342ae82671222 0xf4421f890c8797 0xd6400a855d0796) (w 0xd66108830d0aba 0xf3a1e5c3ef0021 0x8fc1f7c577157a 0x16142c1826707a2))) (q (q (w 0xd641e580150aba 0x21d611f8a708d6b 0x21e41b943ef87de 0xfbc133858700be) (w 0xf2c00a830d0aba 0xfba1acc6b506b2 0xf2e108855d002a 0x15d21f7c4131699)) (q (w 0x2d8c35ac3f50b7e 0x15da43bc55d079e 0x32ac19b887710ea 0xd641f783cb002a) (w 0x1ad42bb48758aba 0x5419b83d1047e 0x21d42ae83ef0796 0x32bc5e5401586b2))))) (q (q (q (q (w 0x102c00a800b041e 0xd641f783cb10ea 0xa4631400b8aba 0x1a5436e83eb0002) (w 0x173200ac6670cca 0x28f2107c5a70882 0x45453841498292 0x3fc3c341158212)) (q (w 0x24dc3f640ff926e 0x2c1219bc8c1119e 0x2c121acc46508be 0x22ec20683ed1966) (w 0xa6c2d343cb8aba 0xd743cd43d186e6 0x10143738cba8817 0x11960798a2088bf))) (q (q (w 0x199621c843b0a99 0x8fc199831114e1 0x32ec1a346b58672 0xb4c36846e7868a) (w 0x62c0ec47879642 0x26615880988f37 0x16ca158c38f0661 0x183c30e43318c22)) (q (w 0x18763078b6e8b67 0x4f2290c4bb0a41 0x18343bb413d8c22 0x3fe1c080fe8eef) (w 0x117a205c5990815 0x166c208445f809a 0x1c62c880708823 0x1f1228fc4010a3d)))) (q (q (q (w 0xf243be47c587ba 0x21d60f18b8e8efb 0x19e2240c481182d 0x139427346798c1a) (w 0xf261e485ac89cb 0x225224dc5930935 0x139e2cf859d152a 0x16763ec80fb1105)) (q (w 0x16b618a89e714e1 0x19aa43bc463180d 0x19ae2ae8ca5046a 0x1d6c21b853d0c69) (w 0xe8c42b443798e6 0x86c2b646358a76 0x2df424c84490b2e 0x1d5433386e5187a))) (q (q (w 0x10442e385b70ea6 0x1e0c4d2877f0e82 0x25b43c3884f0c2a 0x17dc29a860d0ef2) (w 0xc0c1914411896e 0x118e23183508b2f 0x9da2e3c6150e99 0x263c47c42c98592)) (q (w 0x25e2333c15f1906 0xfc42bb47558702 0xd7c1ae83448aef 0x1d4405081b486bf) (w 0x151a3adc3b312f6 0xd1c276846f059a 0x250449e88331836 0x21e609986110606)))))) (q (q (q (w 0x21ee07d84b11665 0x1afc46389e3168d 0xffc2378af90e0a 0x20cc276824b04da) (w 0x12c44a0893d068e 0x1b462f83030c22 0x4cc464887b02da 0x1c1c265487b81f6)) (q (w 0x21ee25880fb10f6 0x1844419825509d9 0x3e40b642558266 0xbfc1c3487d80da) (w 0xabc2d78b44870f 0xabe314862506be 0x96e212825b0845 0x20721afcb051205))) (w 0x1404476488195ca 0x22f627e88ec910b 0x31f438885f91651 0x244607d821f1942))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(5,15369429173),(6,11073994836),(8,14362935459),(9,119860593524871),(10,27038962371691307924477244879602800917233873002504),(11,119860593524883),(12,6235476935654773530676),(15,1017922379652071575),(16,257515709381282286892631638024),(18,51177306242105847302383458256748167174),(21,128450877253388956818538501),(26,418473607445983379613346308229),(27,116561655931021),(32,6896712543703238274698767224741908),(34,32039854985043498058178569),(35,86441664369572614550798343),(39,125730867955240634914242567),(42,963883583378350217),(48,1071980968343355560),(49,8338860657709115572359),(56,99136086627477144262221829),(62,250085952787394322802864758806),(63,8412530502476195242009),(64,30528956037004786034933833),(65,761166618121920597),(67,13356032097),(69,3579091735399373602836),(75,7379454324941129851014),(76,1207024624592855044),(79,855787294636105873),(83,465517444817275579891757252740),(84,14610172612438741082118),(89,8338892201599882748047),(90,13134590742770001485897),(92,8449626715836684763268),(95,7674732831760427630725),(101,8449626709788900892841),(102,1062182779988563372643218333721),(103,130869245464505973024653331),(105,7342691439533838475398),(108,6936696433976968110220),(111,68312057260491605282103451),(118,64685132308770367875653798),(126,12282306710),(127,68725181423645),(129,29961965646353279914391515904291907012083186728964),(138,99516339626118),(142,6678482552090996744340),(145,14647012049144898576388),(147,30528586917451534510006291),(148,257522056610770156716539805716),(154,96218610172049),(155,824256049930616994),(156,106392851395742181175861335),(158,11437373169107428777991),(159,106391117401799252478009431),(160,38388006967742993730805780),(163,15368822853),(164,100617260572807),(173,62870636513462784875282448),(174,4686036004055785652304),(179,10268672072),(185,6936768499818081550495),(186,107599010100150317097787465),(188,29319661241973535297216529),(190,103065095523204790260850705),(191,2150128559605231334346751075393563),(192,38387748686308213263155236),(193,38388006895679902000422967),(194,14499546197790021615643),(200,38388006895662306659917849),(201,4503234731298638596562915014361230),(204,1474612),(217,66497340275413366634397844),(223,10330604557878645956628),(225,7181353014),(226,262463237744553761983627837444),(230,37783101322570960462282820),(245,465557787926267289346858297567741246504979),(247,68915413338628502156787877),(249,1535795649164533833),(252,111229624522298881059979333),(258,421967749017621098016838501415330152333316),(259,12101681162682389569604),(260,170158797070203461017491916287379673071620),(261,100616656699528),(262,92919873806472),(263,138004749828270),(264,163),(265,815247201408360596),(266,309517654655852341341196681236),(272,13134536697924534214661),(275,71939425159275335990698153),(276,6247705145133938837241673724141572),(277,559613583110580508267000340635),(283,125909249368197),(284,99517413433477),(288,810742502202318980),(289,114860570999345521818648598),(290,1026915284316102788),(291,1026919682362613892),(292,1026919682631049348),(296,1324083581899038726),(297,19949268479188366558019588),(298,56826646978078644877256099148169682950),(299,170979897286676),(301,6653432566578965862610439078215684),(308,819750800968704134),(313,38388006967745193425166409),(319,257506036793989633953746829320),(320,4340906125292794197627600748216455),(321,100617461874836),(322,68914417101837637952241694),(323,7748791630851748451635522859499567),(325,8412526038464355958916),(329,1806001728584532012),(332,126034501659974902866935813),(334,10330505466592283009046),(335,1026924081684324520),(336,102266259734690),(338,117658348167263),(339,1585329197751148561),(340,2393581841383643347899954636177416),(341,37480611392548597034950684),(343,284378076547286410321375594346280222657064293997182998),(344,99517749108905),(346,105016045478050),(352,71635791567149200395419796),(356,51513588722093454341494791137673920548),(362,15973785726),(365,38387564205347329960124424),(366,56825859963046335436005531),(368,549707643026093256057979797638),(376,125909249392804),(378,56830784582209544750371026260241563652),(381,309519165997544756919495245870),(386,3434717673673645988339221014867557638708862996),(387,824258249289384084),(388,2150098842696874520912291057254404),(396,68916667879370491201069140),(403,1017924028986687657),(404,11400650846885391155222),(405,69276279578665),(407,240188780329932554224498057238),(408,1540282755446136851),(411,7822320292945063223346),(414,110512261333127),(416,1396149973036613654),(417,25502392427),(420,257515709381291294091886379016),(428,15369609357),(431,129755526430820),(432,15385147569556373020745),(434,1270082716897075218),(438,38388006895679902000398389),(439,103915996954786),(440,1031440875182792828),(441,16040648878),(442,124258908332187),(443,1022421581635739802),(451,110512261333137),(452,2576168112700828905866535981408297),(454,12101573059248096878609),(458,125909249663140),(462,14020088513050473570349),(463,4686035998007800332320),(466,13356032126),(468,38085074311364760144543774),(474,860288145685758111),(475,15237582615368918556697),(476,8449626715836416032917),(483,72241656654715787976974433),(484,484618917385840316845448570179328858570756),(485,125907840344199),(486,27381235811),(487,887298196832829572),(488,138004750090439),(489,38388006895679900456771609),(490,124804368744580),(495,111225344855139287552073769),(497,1878069770868924493),(499,11953868503918762827780),(500,11953940561512800755716),(501,11953940565911115702276),(503,124259243843719),(508,954875284611965060),(509,1026932878649892996),(510,4848060460011369661682997502476420),(514,1468216364308684806),(515,4685864854622742945823),(516,116562125709464),(517,4021673968383801278492),(520,4248464844533938871690730510955652381642604602),(522,963883583378350214),(527,99135754568063921825587268),(528,1491011),(539,67798375979971741878909431214751973442),(542,37783101282034714451451974),(543,932334193106534532),(545,8412670171244819177604),(546,15238028470082760794137),(551,38388006967745193424904223),(552,111225787599531549271654441),(553,15827815377531193335820),(554,1031448573509222600),(559,2878016373708751700007),(561,824256599887757474),(562,10330415388002196004872),(564,1396163716931960851),(565,16040730798),(566,6936768500366360551461),(568,13023973324872827199510),(569,15237582624165011775561),(571,518611431217546594328285906775065305432089),(572,7748474768760792842387),(576,34730280319139297086324912641604313245),(589,539068416266718458408634578121970246172713),(595,4644986270162202777451348204437552),(597,14027391120),(598,4353868498393568108569),(608,208915598770267),(609,981902380739747986),(611,1017922379652071558),(615,126034243319974085320417305),(617,855784546461016217),(618,1531270608053510173),(626,93700089376344875878244402),(627,15385404311569913700434),(628,57430913231723749562376337),(629,1540282755446259734),(632,28412966809682178847457288),(636,26297272838395678129823769),(646,1585320401255948368),(648,1878030185027371028),(649,7822068051783578886153),(651,121510263619739),(653,37782916828106975261376585),(654,4340906125595579059362017093755016),(655,3579060206902842753046),(656,9224371956382870790301),(660,62870636653085369849487502),(664,1585320401255530527),(671,122407650373614628820762655),(672,38085074311364760010285086),(673,12987079847173117173777),(675,144295676237479092629783422816950273032236),(679,3579091735399373209620),(685,27112800355),(688,11363649242107862130708),(689,68176767950889),(690,14020088513049668395045),(695,107599010140684363212816420),(696,10330415389651463372805),(699,1031448572972007557),(700,940906066828989230396113657978),(715,1387141674270367764),(718,810731504132595733),(720,130305819484296),(721,102266125492391),(722,10404391531424638009371),(723,16846110906),(726,8449514109901403922566),(729,1720444882952609847),(732,11363649242107861958661),(734,15906668748),(735,15906472108),(739,1711437685778686053),(740,1648386740299874350),(742,16040706222),(745,4685909891720340357152),(746,849265254846080673927710646366),(747,103366241173637),(750,208915598377019),(752,4427119891651573693960647503465179189317148693),(754,93696437024583479422476329),(756,1540298698364862486),(759,963862685744357416),(766,15790962431127678763058),(768,1126024165952250003),(769,89464237222577360865640456),(772,8191322751510859112615),(777,8191322758108935544991),(781,37728980719132320828001134080784482580002718793732),(782,1720444884026351671),(784,99517748977817),(785,15200626083974951534672),(791,15168282822),(794,38387453493353840409575455),(795,1720444884026638398),(796,38387896309803697107091488),(797,1751936540138848260),(798,126034501659974902867107860),(799,1769950938648330244),(800,115154169283443240294711316),(801,229256563998828),(802,124824616366432827151122451),(803,1823994134176776196),(804,2292174757820739162940198124306436),(805,4538385488073689047113),(806,959367336615452819),(807,68176231145545),(808,32038784983802034472189980),(809,4612235505416387600413),(810,118210856149158),(811,3547445),(812,89464679944432381115809817),(813,1769972931565568044),(815,3318029),(817,1261089810957910024),(818,14967029965),(819,48664909515185314478071863),(820,7708197100478707265419444872511524),(821,8449563658843288051844),(824,12618144956902162473030),(826,3514649),(827,3547417),(828,124828343131208803425116182),(831,3318043),(832,38386973832974677473402909),(833,3514653),(834,968389381894357087),(835,3547423),(837,3318049),(838,14228332628),(839,3252517),(840,124259243729031),(841,846776247426293908),(843,3252519),(845,2150158273491089243907087965470759),(848,2892073),(849,3481897),(851,3547433),(852,14942340130748496445506),(853,15369601220),(854,1783483730447679532),(855,2878016373705731522564),(856,1819512527466643500),(857,1842030525603495980),(858,1031427680908771462),(860,846777347072065695),(861,1878069769795043388),(864,62871116277438485686788232),(865,215423631761244696245591810068),(867,3137847),(870,3547447),(871,88521357262876),(872,14093884498194169970782),(873,32038674285319895036256262),(876,1941645),(877,3252549),(879,3219781),(880,125908511170695),(882,3252585),(883,767611684758356772547232710662),(884,38387453493357690512400415),(887,3023177),(888,725166961449730076),(889,66498779238544706425299091),(891,1022576859312876600807204790276),(892,57430728741758966143418408),(893,2576175540341064627155384631164976),(894,15385134061506068627506),(895,15532708014095745040434),(896,1026900988382969956),(897,39555344848654388476037699906679897602253014581254),(898,15369552038),(900,963857191877664901),(901,124258304319623),(903,3121509),(905,100617260753065),(907,103366375415941),(908,66499000599473590939918484),(909,4353854987594887249940),(911,954843394345042004),(912,80273342496892),(913,14647043593583743614985),(914,32039670540121858879045636),(915,10268573768),(920,900803498021822473),(921,963850593599782998),(923,8449563658843757912233),(924,684627416702812184),(925,80273342496864),(927,1531279404347629573),(928,3449189),(929,3481957),(932,4503165402424312807407679125536913),(933,292182262238226981049451331604),(934,1711436586065731685),(935,2271899778577775274351287710793772),(936,103915527094429),(938,11363757328498918924313),(939,10330505457795518857223),(940,25692699076967891776733192),(941,544751349470919662742692642961),(945,3481969),(946,12282355862),(948,92919739588741),(949,4169450589554852831249),(950,107598382910851808959569961),(951,15385071003414905503780),(952,7268841412844082880644),(953,4612194980714644938793),(954,1391626030229389320),(955,69824827285535),(957,26297162157928486757777430),(958,983027758704023976658423955460),(963,115457101809206639326847023),(964,38386863152510234679238678),(970,28412966863738020437475350),(971,88521356574736),(972,711654512695975969),(973,67102393593621030745907342),(975,12987079838375883300889),(977,125906900672681),(983,37783433305411991298613273),(987,12987016787982039588881),(989,548888),(992,1585336894332985417),(994,15385052987366054633508),(995,279807093712985176152765308945),(1002,34156139369260888378179616),(1007,110512193208344),(1008,981902380739747991),(1010,4353868498393769435161),(1012,14295220310),(1013,14942245541958624911366),(1019,37783433354953239218593817),(1020,12986944728737324933137),(1024,968366839288701063),(1025,940942028867029695485772079172),(1027,10330613570575056158737),(1029,67101729398244386517762198),(1035,10330559516384881221654),(1036,470472529889355922695775240337),(1040,10957897434779428896790),(1041,100617462005910),(1042,26297162171439285639913479),(1043,126035128867289459990233148),(1044,716156463525953660),(1046,15385147566807795408932),(1047,71939424587250003861717014),(1049,12617964804669589348377),(1051,3579051200253008257049),(1053,16040706239),(1054,57430396659829944861565083),(1055,37783101282034713646039072),(1057,107598235323386772274618404),(1058,2150098843603716459575852614696964),(1059,1855552871975280672),(1060,72241656614175693541277830),(1061,38386973864499874327928857),(1063,14093884498193632993367),(1065,14499438108649850052614),(1067,38387453493361538668937248),(1068,12617964804669790674951),(1074,125357748199465),(1078,53500944979185885357678734),(1079,14056905430107817664580),(1080,12544240880419002884121),(1081,11953868503918762827785),(1082,3579060207449779937300),(1083,824256599887782050),(1084,4605248179172709738345306038479912446600773657),(1085,495202312986999510088120868889),(1086,10330559509787341668357),(1087,1026930671908069381),(1088,824256598411018270),(1090,10268672086),(1091,56825417187140972093513861),(1092,99136086640987943144554504),(1099,38387896201690914952200230),(1104,14942159953224739758086),(1106,14020088513049668460604),(1107,84628017435285879810891796),(1108,3136252754899148914708),(1110,3136252754899148898312),(1112,3579051193653321211912),(1113,34155733495824480477560849),(1115,31435650338658765123092488),(1116,34155733495824480477544465),(1117,15167725703),(1118,14295203926),(1119,562996686692458516),(1125,35666890770368059538669590),(1133,38388006990259340922232861),(1140,37782510954692559136620573),(1146,37783433354946639397535773),(1151,1026940575633997924),(1156,1585320401456832537),(1158,15168291014),(1160,3726625148993387438105),(1164,110512731136135),(1165,1265573624208236576),(1166,154487894032416),(1167,104465887043734),(1168,846776247090651269),(1169,14093884498194169839678),(1170,14093884498192558907423),(1171,12618104422856248696854),(1172,6383316631413488566420),(1173,114860497212371975625351241),(1174,4612194980716322824228),(1175,1720444882952806462),(1176,3416421),(1177,3023205),(1178,49183728018801822476074895379515113478),(1179,562996686222671901),(1180,11363577188362450542617),(1181,14093884498192089202719),(1182,3383639),(1183,1481735960290443286),(1184,3383607),(1185,2547993),(1186,292172589650934328110566522900),(1187,38386530966984125631946777),(1188,14093884498192760234015),(1189,3416445),(1190,3121505),(1191,4612235516962065334352),(1192,4612235516962065334304),(1193,37783433323428041827393568),(1194,103915996545052),(1195,28318010464902690997973752619012672195767316824068),(1196,262470492295739760873408970758),(1197,15973376166),(1198,84628386433217747979804692),(1200,57430433512784046031290513),(1201,4685909891720541290516),(1202,38388006882169101574660118),(1203,11437512784544503603222),(1204,186922815889428),(1205,130857253134511),(1206,3383679),(1207,3579091736499086163988),(1208,38388006850630159683543069),(1209,56826191963905616159858828),(1210,38388006967749042185568304),(1211,37783433377478385121165392),(1213,105014904504479),(1215,116558500888648),(1216,10268344392),(1217,5637734424),(1218,10268442696),(1219,6443040792),(1220,102266460979345),(1221,277332120402534598015944507438),(1222,83568722878537),(1223,4686035992510107934751),(1224,3137889),(1225,100617260703894),(1226,15237560108916392214578),(1227,3121461),(1228,4612235510914549940284),(1229,3416405),(1230,2892117),(1231,52292129844540398049067155),(1232,1031448572972146821),(1233,124258102993065),(1234,3514721),(1235,3449173),(1236,37783101282034713645842464),(1237,3062407236757427003399),(1238,462801633311871894194208710472142482882564),(1239,235303877951548),(1240,14056905430107817787428),(1241,12544240880419607224340),(1242,102265924141192),(1243,57429843203460139597349006),(1244,2531609),(1245,102266461036706),(1247,2924825),(1248,14130714927699797540944),(1249,1855536379099480096),(1250,262470492037476332793191841836),(1251,103366241001619),(1252,117110606307475),(1253,8338892201600419700887),(1254,14020088513050473963580),(1255,3416373),(1256,4612068869479248314397),(1257,25692699239112873404039188),(1258,10268360776),(1260,257522057164249056065618214932),(1261,881445952805698026144964837385),(1262,130855172759721),(1263,99516809453716),(1264,3579051200253008281620),(1265,3514709),(1267,125907571646597),(1268,14093884494344469831742),(1269,96768365830279),(1270,99517413531784),(1271,1878059875465732132),(1272,311736202441727614856407891697809580949584),(1274,4612235486722340921369),(1275,104465887019183),(1276,75564874335441879278280861),(1277,980480550969046753614878007362),(1278,4612235516961259929668),(1279,3121463),(1280,103365838430368),(1281,124807187701924),(1282,3121495),(1283,2531625),(1284,4612235490570833117220),(1285,391227440384182357521179516953),(1286,64684874009295898050478222),(1287,4612235486722340978717),(1288,3449129),(1289,3449175),(1290,228704928907344),(1291,3449161),(1292,257520848090832965900827885576),(1293,31435650338658765257310216),(1294,109957673000977),(1295,14647012062339038109700),(1297,209463475306528),(1298,3023145),(1299,13577312602188096593959),(1300,3514711),(1301,103365905481791),(1302,123314603042287727034376258),(1303,49185289967387350146005464563449102344),(1304,226505905651792),(1305,124806717800596),(1306,125909249654980),(1307,968373436358566035),(1308,1932097572764778528),(1309,4612172460518827065376),(1310,100617260548231),(1311,8412530547011919970436),(1313,4612235510913610252320),(1314,15237542059880044871702),(1315,1031448573777641605),(1316,1387141674270367780),(1317,14093884491595489370191),(1318,100617461989524),(1319,79173293318185),(1320,115465033918161135172050969),(1321,125906363752623),(1322,15168028838),(1323,8412526042313250906278),(1324,62870636594538024132477063),(1325,11437512784544503603238),(1326,8191210140077483212833),(1327,31435797854053563319525396),(1328,38387896309796550079922208),(1329,2695479),(1330,1391629878721413128),(1332,4686035998007330529311),(1333,2810167),(1335,131403921899695),(1336,9798992004),(1337,15532901663382566641762),(1338,99517749108884),(1340,684626311486185496),(1341,29319919496391666742583325),(1343,79173159100457),(1344,4612235516961259929620),(1345,12617996332616766767159),(1346,100065826373686),(1347,10330424401798990340103),(1348,1585329197751541792),(1349,11437553313092724842521),(1350,954842291477291049),(1351,96768365985801),(1352,6494006103054195196039),(1353,1026899886588960809),(1355,104465887043719),(1357,3514697),(1358,1026930674525446213),(1359,12987016787982039646225),(1360,8449626707038980866180),(1362,1531279404348096585),(1363,810733700538114069),(1364,3121493),(1365,4612235516961259814932),(1366,69219341839917903522734100),(1367,186925231808532),(1369,125355601207437),(1370,1787965337157812228),(1373,25692625474663923759349768),(1375,1076462577402609826),(1376,819743646491574288),(1377,12101960436988187844616),(1378,68915708509051679579209860),(1379,968382781602914387),(1380,38388006967742992791035935),(1381,15973761121),(1382,1026930674592751688),(1385,15167512673),(1386,7859128219852428533917),(1387,1711436586065436741),(1388,10330568516987066195975),(1389,99136086532888357612363801),(1390,15385039467770878173204),(1392,11437512784544503373843),(1393,103366375415972),(1394,100617260621974),(1395,2924873),(1396,15839568036),(1397,124826203092707527279206455),(1398,14094172729670101811310),(1399,118209782366367),(1400,5903665252851260727429),(1401,99136086609449551411879961),(1402,1585336894333083680),(1403,1026913082406707240),(1404,11363577185613537116185),(1405,732891939054826197901163962393),(1406,1855551773201834004),(1407,855784546461016199),(1408,900811739527299112),(1409,824246153117728892),(1410,15839568068),(1411,10330559504839942021139),(1412,38386973864499874327953428),(1413,11363757328498919055401),(1414,14610298737421724516418),(1415,11363577184513824161817),(1416,3481929),(1417,2576128491667288936085707345477676),(1418,71333560125763489279221905),(1420,38386973823950984403214361),(1421,229253879201812),(1422,756683907134595081),(1423,117661972979867),(1424,14093884498192559169598),(1425,100616857993366),(1426,53199119357155448965939336),(1427,210562181644356),(1429,118208774864936),(1430,125907370434695),(1431,3136315805293932101652),(1432,14020097521898996146236),(1434,1585329197751574560),(1435,983009019136208714960300400665),(1436,115457101795695841518559319),(1437,100617461145637),(1438,88521222373392),(1439,93696104730988573316341785),(1440,114856365533520330727522364),(1441,15385147569556574478372),(1443,841831266974903526344485814276),(1445,314470926228392185669124931588),(1447,2576128490155799620174094440783916),(1448,1603340298196131876),(1449,968374535333118076),(1450,1396146124343336982),(1451,15973785697),(1452,15089819494550180372486),(1453,11953868506667541897220),(1454,57430913222716550307635345),(1456,99135754568059523376398344),(1457,108312969494662),(1458,7859128208856238309500),(1461,115457101795695840645996606),(1462,13134563722822712729673),(1464,11363649245956488470569),(1465,10921224649951181832200),(1467,117110270763165),(1468,15368839265),(1471,117662039064600),(1472,14294892568),(1473,125907571695751),(1474,11474446839726003904543),(1475,2109620691987628867296612329979912),(1477,8412562074958963245224),(1481,7896102784337878179975),(1482,119688342092277903713206338),(1483,32519615815150316170870776291770212797987491790892),(1484,186923084324932),(1485,69215689195436274713608272),(1486,4685896380921659179028),(1487,7010609527005029589137),(1489,279803768797938268057018507284),(1492,999917328065151126),(1495,1531279404348022804),(1496,4353868500592926916630),(1497,5772050456),(1498,137454323122354),(1499,887312492832915590),(1500,7516880920),(1501,35666890738840109945430038),(1502,2150150844642001512495154605703212),(1503,8449559153044570308740),(1504,19948973304261589440970756),(1505,100616656683144),(1506,60452784995845011189923974),(1507,124259780837511),(1508,1950087779065298964),(1510,66498779238544706290983045),(1511,1026882842816749635),(1513,792726454291079303),(1514,3505205672211856277508),(1515,130854165987478),(1516,15369535652),(1517,15906472125),(1518,84628386433217748785111057),(1519,98967322140813),(1520,1031448573777313941),(1521,8412679160296561352741),(1522,16040706225),(1523,4462669911486872341406305186103436),(1524,4686036004055785652256),(1526,125907370434729),(1527,38388006990268139364401184),(1528,28412966877248818111520788),(1530,1711437685778194461),(1531,1711436586065240109),(1533,50175107423898830956134422),(1534,1878069767647412269),(1535,96768366002309),(1536,125908376952965),(1537,1017931176953036934),(1538,7822122094977765023765),(1539,104465887019177),(1540,1540340480276619286),(1541,6752269528384962347140),(1542,34155991763769906499420168),(1543,8744747577974843482260),(1544,4503165401820218841489587874013326),(1545,119687567288493311217205314),(1546,13577880060690827116624),(1548,37783101282028116576215081),(1549,11437373172956055117849),(1550,71939425087204546068152454),(1551,84627943648308485461057558),(1553,896320791733649543),(1554,15237433991081509568537),(1555,12617996332613679366151),(1556,954875284611965077),(1557,8707894651362471149736),(1558,292170473846215007778004713492),(1559,549711271242537766876087525511),(1560,819750800968704151),(1561,12618104422856517148694),(1562,13134550210374361653293),(1563,6235715655576511996049),(1564,89464347903039054343864345),(1565,2150158270771006118244577354039340),(1566,1585336894333050960),(1567,12987079847173117632585),(1568,97318121488400),(1570,10330505459994743455761),(1571,1387177408666705956),(1572,107598235323386772274356229),(1573,1585320400316342304),(1574,104465887019047),(1576,14093884491595690663998),(1578,1711436585125765173),(1579,18777495616067495222851165422361100332),(1580,56826192049475658481541183),(1581,32038674249289998237229062),(1582,14647097636781151133702),(1583,10330568516986596392967),(1584,8412530535465772695652),(1585,732949363141852782238491541510),(1586,89464680084040120937947153),(1587,202317321011280),(1588,88521222914078),(1590,100617260728470),(1591,1860051524471373874),(1592,64381535461482800234111001),(1594,8052963389933746529860423050739716),(1596,1657383493724545097),(1597,14610330271413866733609),(1598,30528992889953937791459348),(1599,99135754523020228232028167),(1600,7822243743851260575774),(1602,100617461932180),(1603,88520954478620),(1604,855784545655709831),(1605,88517128732700),(1607,41408845637606343165788180),(1608,66497340275413366634348684),(1609,1026937269112176713),(1611,815247201408401556),(1612,6715425574331791884309),(1613,114859316620751259287593005),(1614,68916667739741308687400985),(1615,810731502253547541),(1617,8412526029114077519893),(1618,125907236200617),(1619,53199193144132843315757192),(1620,707149264137011296),(1622,13490217046),(1624,37783101282034715055530057),(1626,21104030014093391368996621587340279863),(1627,115457101795695841719599151),(1628,567044849717995330573849395365),(1630,1062190940680720776838831611925),(1631,114852565035854140124340297),(1633,981897982155833478),(1634,125906363728041),(1635,4648971366475189600285),(1636,126045569787493270894034994),(1640,702645113209921557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562534 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27624afc4151219 0x22024bcc9d30bf2 0x130a440c121025a 0x2efc51a80090876) (w 0x27b42d1497d8c0a 0x145429349bd851a 0x1524ebc1b503aa 0x26d424283270caa)) (q (w 0xc4c4ad89a31376 0x2fea4f2c25d0c0e 0x1ecc3ec81ed094a 0x233c476808f0122) (w 0x26d45ff858d16a6 0xeac17c81211206 0x301c43b8993198a 0x245c12e89e50e26))) (q (q (w 0x24647c884d1226 0xdc4481858f1225 0xeae5818ae486e3 0x123440e8a35017e) (w 0x11ac0ef81e30872 0x2204537874b0b9a 0x23e448b85350c1a 0x116417280c0817f)) (q (w 0x2c1451a8bdf0542 0xfc42bb8089047a 0xc5418987211312 0x2d5c2ae870b017e) (w 0x163c45c89030f66 0x23e448b8535109a 0x1f6426283710b3a 0x226c2b188cf0a0e)))) (q (q (q (w 0x31205fc91310d2 0x10ac21682d905ca 0x1e54125870506e6 0x1e440fe86310bea) (w 0x249c4598a290f66 0x183428387d90266 0x1704374881d0a6a 0x23e448b84b116ae)) (q (w 0x163c4678903047b 0x21a405f89130b26 0x105402f8a0c817f 0xdcc24280b305c6) (w 0x10e400380b88167 0xdc62ae890d098e 0xffc05986810de1 0x2d5c2ae850706e2))) (q (q (w 0x207419d84c509c2 0x6ca203c8f9080e 0x10e422085cb0a4e 0x10ae24f80808367) (w 0x23e429a84b1119e 0x101e20385071206 0x195c0b6826d15f1 0x249c3ca871d0cee)) (q (w 0x101c3ec859d0266 0x21a447c84b10a6a 0x245c44183030c22 0xa7c5cf44079226) (w 0x20741cb80f512aa 0x12b43c4871b0f66 0x141c3ec81331166 0x12c4426842b119e))))) (q (q (q (q (w 0x240c489861110d2 0x23e448b8535080e 0x12b60fd80b2880f 0x245c3748371103a) (w 0x12c426284e10a0e 0x2d5c2e0855d0676 0x244a2cec8f9080e 0x14242038869047a)) (q (w 0x8f626284e10b3a 0x1352203c0e50995 0x1ff440e87b302fa 0x77c0ff81fb0406) (w 0x232a0bec8f90962 0xeaa101c8f90962 0x78c4aa881d0e2e 0xc34440820303d2))) (q (q (w 0x23e429a860d1106 0x14d407d8b9c8407 0x8f444d88f90406 0x48440c88808757) (w 0x1ff440e83b10756 0x1ecc42681e903c6 0x23e429a80fb1172 0x244c11e889b0406)) (q (w 0x80c07d854f10d2 0x14d411e889b0962 0x1c82101c8f9122e 0x216130851d010a) (w 0x266c283872b0271 0x2143a887fd09aa 0x13841d88357173e 0xc5448b88f90962)))) (q (q (q (w 0x8f444d83131312 0x17345654085909a 0x1ec3b2826700c6 0x29ec3fe8af10e42) (w 0x181c18a8085103a 0x14d411e889b0962 0x18e47c8913122e 0x233c215845b06bd)) (q (w 0x141c0c7852708c2 0x1c8408281af0372 0x2bc405083931522 0x207417e8a7b0ffa) (w 0x18c5728c6d06aa 0x8f444d84b1098a 0x23e448989170a6a 0x5ec283809480c7))) (q (q (w 0x240a042c009020a 0xc44678bd90102 0x43c0bd85070066 0x20647c85350962) (w 0x2862042c0850e41 0x129c40e8a9d03ca 0x99c1ab83970762 0x2fc43488cf00ee)) (q (w 0x129429a823d1136 0x21204ac50711f2 0x23e43d984a50102 0x2040bc87fc8103) (w 0x1ecc53f84a5012a 0x244c48b886900c6 0x1ca409f406391f2 0x18c0908927127a)))))) (q (q (q (q (q (w 0x244c48b85350c1a 0xec4269406391f2 0xa0c4cd84068103 0x2eec2a981210e56) (w 0x1ff4040881d03c2 0x12c4441830d0c42 0x23e448b85350c1a 0x2140be8062810b)) (q (w 0x226c48982030fb2 0x242c0414063847a 0x1064264408580c6 0x24f45418507119e) (w 0x155439587291336 0x24444d89170a6a 0x21403188f90962 0x127c0b340858fb2))) (q (q (w 0x244c3ec88f9010a 0x12c40f984d4810b 0x23e43ec8507119e 0xd44f58720812b) (w 0x18c17f884d186e 0x240c5bc86e8806b 0x245c048858d1136 0x23e4258890b0106)) (q (w 0xa3c01a881d00c6 0x75201ac06305fe 0x24341158829091a 0x157411b83c70166) (w 0x2442c6890316ae 0x1314270890b0106 0x244c467806311f2 0x1ecc0468034817f)))) (q (q (q (w 0x77c05f881d03ca 0x23e40318507119e 0x21418d87d91226 0x263201ac0950ffa) (w 0x832042c03502be 0x2fc40f687b3011e 0xd1c12589170a6a 0x1844181813304ae)) (q (w 0x18c47c80911136 0x214467803501f6 0xd6031890b0106 0x2162ae82370cd5) (w 0x244c467858d1206 0x325c072871a811b 0x23c17f828d04b2 0x24f439487b70f66))) (q (q (w 0x141c3ec8133124e 0x183429a8913011a 0x213404889171136 0x6444188f9098a) (w 0x664858063006a 0x132c25984b512b1 0x64442403589a2 0x1c92031c50511be)) (q (w 0x16442fb81751892 0x2462fb8aa4811b 0x28b204ac25d0415 0x2d8205fc5ab0982) (w 0x2b0c5ec410f8802 0x30e412582170e0a 0x1e450b8a1104fa 0x2a241b0872a8273))))) (q (q (q (q (w 0x59e3508c64827f 0x5d621c84410a4d 0x2a0a0bcc4b10991 0x266c49e84c90832) (w 0x12c42a8872b0e52 0x4e609c876082fb 0x63e1f1872b1895 0x7962a8844b0c49)) (q (w 0x7ce3fd80f50fad 0x2e7a101c6c106dd 0x283a105c1af0316 0x1a9c164420d8c2a) (w 0x2d9211ec24d0d9a 0x21341b78c971392 0x2d92130c25f04b2 0xebc4fb42c9821a))) (q (q (w 0xb221d5c30d06bf 0x21341d5830704ce 0x5a433c866c8593 0x39428188cf00f2) (w 0x118c48b8a750a6a 0x220447c81e90592 0x18c3ec8869109a 0x226c5bb87fd061a)) (q (w 0x8ec19c42c9917a 0xeae1d9897b06de 0x1bac3ae81f9084d 0x245c48983b7093e) (w 0xebe47c8b570b82 0x2e7c1cb8471187d 0x1ecc0f48955053e 0x127c40e88b3065e)))) (q (q (q (w 0x245c48987770a6a 0xebc47c8133109a 0x21a446780790ac6 0xb2603187d90592) (w 0xebe0f18537065d 0xb2645e85030591 0xf8e5018be10671 0x50e0dd81430509)) (q (w 0x62415082810e01 0x7d442089b70316 0x25ea0ddc0a10286 0xda407142819082) (w 0x23fc15087010976 0x74c05880af015a 0xdac15040e39082 0x74405788ff0a42))) (q (q (w 0x28c05088410162 0x19340a9870083a3 0xb9c1258c24850b 0x21043a8838b1312) (w 0x12dc15689c486d3 0x1e542d9862703ca 0x92c18183210c2a 0xb1417381991206)) (q (w 0x1d441c8838b1312 0xde4457884111fa 0xda439486b70ef2 0x137c28183fa855b) (w 0x284c27684af06d3 0x1224156436b8c22 0xda425d88ff08ce 0x4840d6836b0f1a))))))) (q (q (q (q (q (q (w 0xa1444981430fa2 0x7440ec89050a56 0x28404e81a901c6 0x6b605181a703ea) (w 0x23940aa814f0e01 0x7d407188f1035a 0x6a404e80a30142 0x152447f40e3834e)) (q (w 0x25ec07141558a96 0x1c62071c0a11082 0xbfc60e41a98a46 0x6b61bb829b078a) (w 0xa140d6805d0b15 0x7d40c5837703a6 0x12745de8794835b 0x664480830317ee))) (q (q (w 0x1ca41cd85510666 0x185461289650ef2 0x50c06d89030fa2 0x62444981d30242) (w 0x92c02987010c9a 0x262416280c505ce 0x23c447281ad0542 0x122423e8483120a)) (q (w 0x22bc47e852b02aa 0x23fc0588467013a 0x28c0fa80e30352 0x14e42080a112f6) (w 0x14402e84810189 0x26240c480db8e02 0x14c3cd81d903b6 0x6a447f80b112f6)))) (q (q (q (w 0x28c05081f51082 0xf12029c0e3013a 0x2f1a0d4c1f501c6 0x17c0d4898906ee) (w 0x7d442081d903a6 0x1c0405681a501c6 0x25ec04e80530216 0x2b12029c0a11082)) (q (w 0x3946518391023a 0x1844099871b01c7 0x38a0d2c15f1082 0x2ec43640e39082) (w 0x69c4b087508177 0x48405d83c503ea 0xed429581f50e36 0x14c46b80a11082))) (q (q (w 0x2ee051815511ca 0x38c05d860d1209 0x23940d2889302be 0x235c29580a302aa) (w 0x14e050809d00a6 0x6ec0c4807b0e01 0x28c0aa81f503a6 0x27402987d10286)) (q (w 0x1464082847880f7 0x73c47f82a10e02 0x210405880af015a 0x1f440a180a30142) (w 0x1ea029c09d00a6 0x284420805312f6 0x262406d88fe80a7 0x1e6c0ed818d0312))))) (q (q (q (q (w 0x27405181f503b2 0x2104050897b00a6 0x187c18b89f880a7 0x23fc15087510e02) (w 0x14c05880af015a 0x28c050884112f6 0x95c60d4053813a 0x2bf42368af880f7)) (q (w 0x2863628941139e 0x13441678ad71389 0x278c3c2863316d6 0x1adc35f865712da) (w 0x16a455540a38c2a 0x85c4ab82c30052 0x296c09780a315f2 0x22fc1bd80a1068a))) (q (q (w 0x224c30a860f0606 0x23c417e83b1120a 0x22bc47e81ab1206 0x3941cb80c900a6) (w 0x4240cc81050fa2 0xa8c285810b11ae 0x271465b874e8053 0x28e491863308ea)) (q (w 0x23fc14080290eb5 0x2c40c481f51082 0x26943e080348053 0x4bc35f88c713c6) (w 0x91c4b38af9011e 0xb0c30780a1042e 0x11844828893018e 0xec43a8898908ae)))) (q (q (q (w 0x23f44bd83ad0eb6 0xe5c02981f51082 0x23c448180a18332 0x42446b87d10052) (w 0x624072810b020a 0x1d440d74029815e 0x7d442080af0052 0x23fa014c18900a6)) (q (w 0x1454061845708fa 0x21040d781b1056a 0x7d402989d68177 0x240c16b80a081b7) (w 0x36c22b88f10186 0x75405d80e50356 0x1d6c46b81f500a6 0x42c08281090fa2))) (q (q (w 0x210401481d50176 0xa60c4805303ea 0xa406c83b30ea1 0xa602981f51082) (w 0x6c428a845711fd 0x74c06180d108fa 0x1d4405782f703b2 0x62402981f51082)) (q (w 0x292c5a740a18052 0x315c2a840af925e 0x1e4436689a50bca 0x2b9444980af0f26) (w 0x22bc47e85ed0966 0x231a05dc8bf06fe 0x1cac2a8849f09fe 0x153405d84cb1336)))))) (q (q (q (q (q (w 0xd6c4808863120a 0x240c1e2898905fe 0x23fc46b844711e2 0x42c06a852b0162) (w 0x74c28a819901ca 0x6d44b981af03ae 0x62401480a101b2 0xa602981f51082)) (q (w 0x2a044cd85d11429 0x25ec3cd40a18996 0xd42058c98905fa 0xc2205dc25d0f46) (w 0x41c53840d58616 0xe5c53040db947e 0x2a5c0a982a501c7 0x1fec53881e902b2))) (q (q (w 0x245430a81190236 0x39464281f2820b 0x23ac46e891512c6 0x2b9440d410791ee) (w 0x41c084c121025a 0x13fc28187d711d6 0x50e39388cd061a 0x54e476801911bd)) (q (w 0x1fec0f981e9165d 0x55625887d70266 0x1ec44b28c590665 0x2e7440d81ed01ca) (w 0x84429a87e51196 0x63625881330c1e 0x6340d2c4ff11d5 0x636489891511ee)))) (q (q (q (w 0xe4447b81550349 0x5563eb8199031a 0x4641c88b5d0665 0x69628188dc831b) (w 0x50c466889902aa 0x29c20a1c7270332 0x1cfc5a341558de6 0x6960d288cc834f)) (q (w 0x4241d884e90f61 0x25bc5ce881b03da 0x23ac30685350fca 0x22fc1bc821109fe) (w 0x4cc5ce41a981f6 0x226427f88eb0a6a 0x1f5c0d280fb0352 0x2334489891511ee))) (q (q (w 0xa3a0a1c1430e4e 0x13f447541a585fe 0x6ae07d88be8353 0x13b463781bf0a81) (w 0x306c1bf8963068e 0xc0c2cb81330c22 0x195c33b86cd0962 0x25a4383893d0e22)) (q (w 0x190431241ad81f6 0x6d629c8b4e8363 0x6ee3aa89b908c9 0x14420dfcb851515) (w 0x205c597866f0bf6 0x4b464041cf81f6 0x7dc40841d18242 0x223c46987f1128e))))) (q (q (q (q (w 0x14d44b741d583be 0xb4c02581c483e7 0x404530837f06f6 0xe7c5f788cb01de) (w 0x7cc30685d30c2a 0x29820e2c4b10a6a 0x7ce29a88cb0be6 0x7d654586c71249)) (q (w 0x329a123c5311619 0x2741058751077e 0x122c0e940898112 0x544538409d83ae) (w 0x434538415182b2 0x6645538c0482b3 0xa1662a89c48503 0x2412156c00d15c5))) (q (q (w 0x234448a886b1832 0x22c25888e4856b 0x2ed2045c49f1962 0x243426b8acb07a2) (w 0xc9418085091122 0x10e421d855d01ca 0x141428184dd146a 0x8d40cc8969111a)) (q (w 0x223c2ae80e5042e 0x13744b4888c859f 0x195c4cd82cf17b2 0x2de459c87930f16) (w 0x224444e86150c1a 0xb3e44780e51136 0x131c24284290829 0xaf400780610ae6)))) (q (q (q (w 0xe4120811f052a 0xfcc2df400f8aba 0xb4e2ae8bd90aea 0x123429442d78482) (w 0xb9e14a846b0b9a 0x24a42ba82bf0581 0x15d411f8c2a8583 0x10e451a85bf07f2)) (q (w 0x160c14a8265082a 0xbde2ae80610b0a 0x157465280cb0cd5 0x25b4427889c8197) (w 0x326444789690e0e 0x326217ec50709fe 0x19402a8abb0a02 0xa6c12c83ff136a))) (q (q (w 0x222c24f85cd121a 0xfe421c83d71132 0x2b2c2e080cb05fa 0x223411b889b1122) (w 0x13dc52e43098aba 0x2694404888f0aae 0x14ac29d853505ca 0x1734486883b0f06)) (q (w 0x16a421c8625129e 0x22745828a350c2a 0xbf4445849f0612 0x223411b88990196) (w 0x224456585c11136 0xb7c3a842fd8aba 0x27ac17380a71806 0x2b0440487e705fe)))))))) (q (q (q (q (q (q (q (w 0x1edc3cf89090f42 0x14d424f8791134a 0x22741678899109e 0x2b2c2e0889b1056) (w 0x1f0c600855d1122 0x223c281888b0a0a 0x1732167c2fd09fa 0xf414a83f90872)) (q (w 0x202217ec5731856 0xb940ef81e303b6 0x13dc1b98a1b1076 0x164c1ff840909ea) (w 0x2b2c44c8371093e 0x1e427e855d1122 0x14043e184ff1116 0x25a2167c2cf10aa))) (q (q (w 0x140c3e1888d197a 0x269461f888b0a0e 0x14d43c587911336 0x223c44e8899109e) (w 0x2b2c2e0889b059e 0x2222167c55d1122 0x170424f859303f2 0x2cb20fcc55d1596)) (q (w 0x234a184c2671846 0x1f2a18bc96d109e 0x18c3ec43698d1a 0xe2e4e580fc86d7) (w 0xa542ae820f0c01 0xe7e00582d7052e 0x17321dac5bf1855 0xfee2ae8acb091a)))) (q (q (q (w 0x302203c47f0951 0x1574565840707f6 0x2fb432a838a87f7 0x195220cc55d04ba) (w 0x12fc5da442b8b02 0x15741f78b63062a 0x112e593884e87df 0x7e222bc0fb12d1)) (q (w 0x1e343c78a170ec6 0x291c1cf843e88b7 0x17341b98439165a 0x10521cfc2110aba) (w 0xb8c38284638612 0x140c1cf82630b96 0x7b40e7439f89fa 0x2c3a232c8d30f52))) (q (q (w 0x14d445943298652 0xca4470885d0f4e 0x85c0a180c108ca 0x2f640a98417085a) (w 0x1b641ff8655082a 0x4842d4845d08b2 0xed438283090602 0xb9453787651856)) (q (w 0x294c13185cb05c6 0xe7c0058199052a 0x213a184c55d1596 0xc5c470432992da) (w 0xa042a9854f0e52 0xa940d980c50f32 0xd4c57283bd0776 0x12bc06e80e101ae))))) (q (q (q (q (w 0x10c421f83150c16 0x2c284815307e2 0x2b2c246815f0b82 0x1dac46040dd8aba) (w 0x38642e88dd0f4e 0x5c458e87311601 0x38426687110cee 0xfec0db87990502)) (q (w 0x12bc2d482bf056e 0x15d40048033032a 0xdc6148aef0c16 0x13fc30483ef0172) (w 0xa5c1eb820f01ba 0x2cb41da8a350a4e 0x10e422084890b0e 0xc242e6837308d6))) (q (q (w 0x1574565800b073e 0x3760af82cf0422 0x38610889e50175 0x127c2d4853b129d) (w 0x1f242ba87b90c2a 0xfbc57787d70fb6 0x28d41b5850109fe 0x10e41da8297041e)) (q (w 0x29bc00580e10b9a 0x7120cac55d1596 0x1f4c3ed87cd0f32 0x10c40d980c51306) (w 0xef41dd84170a0e 0x35c1a98ae50172 0x130c3f08b1f0012 0xa5c107860b032a)))) (q (q (q (w 0x110424683b5146a 0x29bc2e6846b0872 0xe7c108800b0332 0x1eec2ae8acb01c2) (w 0xffc65c40d786d6 0x1ce41b683f10aee 0x141c38587db0f9a 0xdac00581990aba)) (q (w 0x10e4003895e832b 0x2f6451a82bd0482 0x1ffa0d9c55d160a 0x7fc1528be911d2) (w 0xd340bd819303be 0x12242468587069e 0x16a42e683730882 0xcc1da8575052a))) (q (q (w 0x6641fa803d0076 0x3842ae8acb0016 0x1732019c313062a 0x2e43b884390eca) (w 0x65428481b30066 0x3841cf82110016 0xc541b5855d1596 0x1224304403381ae)) (q (w 0xcc2158587121a 0xe7c06e80d706d2 0xb3c2ae8acb01c2 0x30a42938c908067) (w 0xdc21c84410b96 0x20ec231890c8077 0x35e108855d0076 0x32a420a81750371)))))) (q (q (q (q (q (w 0x16142c1875104ce 0x1fcc64380d712d6 0x6cc47180370ca6 0x105c28285010d1a) (w 0x6642ae89870f9e 0x23ec30a82110016 0xe40db40d791f2 0x16ec150824106ea)) (q (w 0x28d44be84610db2 0x1d442148b0517b2 0x2c2ae896b0b06 0x28142bc40dd8422) (w 0x1c2401c84ef03ee 0x2c8c12083ff0242 0x28d423085bb1972 0x8442ae8b0517b2))) (q (q (w 0x1f8457240398016 0x83c528860b1026 0x110418a893d12da 0x29c43838295052e) (w 0xfc426683b5121a 0xe41eb83ed0852 0x1c2c3f980dd0b82 0x142407d80ff0962)) (q (w 0x23e430a855d11aa 0x2c0cc80d702be 0xe647d88e30c1a 0x110414b85a70c01) (w 0x99c20a83b514e2 0x16142c183f307ee 0xe4281839f0366 0x1bb201cc00b0aba)))) (q (q (q (w 0x3761ff84231636 0x235447b88c50b26 0x38627f84fd07ae 0x7dc14b800917cd) (w 0xed405c8c290a4e 0x10e4220803b0ea2 0x161c2c1890d04c6 0x8442ae803701c2)) (q (w 0x218427f88c500f2 0x235407f87f301f6 0x35c47c803909fa 0x2432004c00b0332) (w 0xaf421c8b2309ee 0x245828bd9146a 0xb3c2ae82110072 0x1c2c2d640098066))) (q (q (w 0xb3c00484190176 0x12145f240098aba 0x9744d18585064e 0x97410881368017) (w 0xe610888768067 0x18dc3ed828102d1 0x1cd4394867712da 0xee15287990aa6)) (q (w 0x23ec40989710fe5 0x6640a9803b11c6 0xae411683bd01b2 0xf540a680390576) (w 0xa3448c8065011e 0x17040198bff0512 0x484283850304ba 0x301c1cb84ff01fa))))) (q (q (q (q (w 0xe201dc00b0c0e 0x10b45e1828d0566 0x2c303803b13ba 0x13dc1c5400b84ba) (w 0xd441ab86071346 0xef4061403984ba 0xd9c349403b8576 0x34401d82a10492)) (q (w 0xa3402880931816 0x8440198bff0512 0x20ec246846b04ba 0xdcc4d186071326) (w 0x24005803905c6 0x2560bb80948177 0x268c30389930176 0x2c01c82e306e6))) (q (q (w 0x2f1401d88768177 0x84404a80330512 0x121c23d803904ba 0x17c00584f7082a) (w 0x2ec4ee8bd712b6 0x81c147400b84ba 0x25d410b86ed05d2 0x127c49683dd06c2)) (q (w 0x13f4445888d0b1a 0x249a019c5ab09fe 0x183430a80830baa 0x127c4a740398a6a) (w 0x2234281888b0077 0xcc44785350072 0x16ac44a889d0c2a 0x224444d80091126)))) (q (q (q (w 0x552019c00b1132 0x7bc09a4039979a 0xe41c9875104b2 0xe610882ff13d6) (w 0x17e5d78aa9197d 0x2562d5858d0a35 0x3dc14c86ed1111 0x2ee2c6806f07c2)) (q (w 0x35e44784b10129 0x141c280888d1116 0x14d44a740d98a0a 0x16ac44e80e18c2a) (w 0x2407ec8931136 0x2c4488899093e 0x2541ff8ac681ff 0x223409bc43d1962))) (q (q (w 0x224c07f888f09fa 0x2264448889b0012 0x3fe01981210016 0x2a020a6c5351139) (w 0x227430a8be902c2 0x223444784b1029a 0x3fc445850309fe 0x16ac01980d90f86)) (q (w 0x226400488931136 0x20b2005c00b1122 0x1345794033843e 0x1a7c3768603126a) (w 0x36610f80790b1e 0x3fe30b852d12a1 0x664270807f1121 0x215406b88931222))))))) (q (q (q (q (q (q (w 0x14d423b40d79126 0x12c444e86150b8e 0x222c44884ff111e 0x2c44d85ab01ae) (w 0x35e00488931132 0x6425880951509 0x1f0c44c80091126 0x1404447414d81ae)) (q (w 0x35e06b87c3029a 0x3f6445849f01f9 0x224407e84fd111d 0x223400488990a06) (w 0x127c07040d781ae 0xdf417589c481fb 0x1f541ed84010706 0x22dc6068a3b01fe))) (q (q (w 0x1e424f858f03d2 0x270442740ff8b56 0x249c3e28714829b 0x240448a8bb90c1a) (w 0x293410b886710ca 0x14dc28388cd0242 0x206c47b814b11d6 0x36c0898283028a)) (q (w 0x5163eb830d0292 0x514433807f11ed 0x29c40828a3c82ab 0xc1c086811b1226) (w 0x844084835f020e 0x5140af830d11ee 0x24540aa860d09c2 0x62c08b8886820b)))) (q (q (q (w 0x193457f8b9f14e2 0x78c3d8881b0762 0x8443a881df03da 0xb1c34d410786be) (w 0x9fc2788bb112a6 0x1ebc3fd810700fa 0x245429a860d0c2a 0x164403c891111ba)) (q (w 0x241c47b81430212 0x35c0828199043e 0x2c48988671202 0x71415a41078012) (w 0x241c45a850511ba 0x42647b8143082e 0x1e2c49381bd1641 0x183429b87c50e2a))) (q (q (w 0x206c08489151772 0x23dc0a180810b22 0x24040828199043e 0x41c3eb891310ce) (w 0x206004800b01ae 0x2822083c5351229 0x1a8461c41098c2a 0xf143d882e90ff2)) (q (w 0x1b3c0848379173e 0x8441d88915041a 0xa72084c867020e 0x206c0f1812d123a) (w 0x219c083821f0212 0x140c46688651772 0x244c4338901098a 0x10da084c3130602))))) (q (q (q (q (w 0x24541bd87870d66 0x17c42db85b50c52 0x1e0c421876d0bd6 0x1c344f1841f0e86) (w 0x1f1455286ed0f16 0x50c083859107ba 0x12c410f8907116a 0x244c040810911ba)) (q (w 0x66443388f71202 0x2400580d7020a 0x1d0c04888428103 0x24635f89e30d7a) (w 0x1f5a083c0810351 0x41c46e89110a02 0x66404088eb0286 0x2448080d7020a))) (q (q (w 0x2c32040c00b10ce 0x3a40b187230a3e 0x6c42f98214820b 0x12bc3098804820f) (w 0x25429581e307fe 0x216c658813f087a 0x2172084c86309fe 0x426434810909fa)) (q (w 0x2408485010f7d 0x42604080d70016 0x1f443e481370fb1 0x2427f85011766) (w 0x21ba08bc4e10102 0x1f2465f809507ba 0x4de3e885ab09fe 0x163c09b84fd06d1)))) (q (q (q (w 0x45c0a587d90fa2 0x42404080d70012 0x18242a5890c822f 0xec43038357010e) (w 0x59c2a1408795de 0x15820a2c7a711c2 0xb9c565414b94ca 0x181c0a582810402)) (q (w 0x8444c481990602 0x1a843cf4155852e 0xd5412588e10c06 0x66410f814502aa) (w 0x1e424f82111646 0xbbc054414583c6 0x9e40e380470246 0x1a1c0bf8169008f))) (q (q (w 0xf841ed86770d4e 0x286439a85c50b86 0x1e7c10b87ef10ae 0x2b8c07281150a76) (w 0x28f41cb824b11c2 0x247c411838f14ea 0x2c8c1518145061a 0x1e424f88a30422)) (q (w 0x78c27e84ff1182 0x13fc43288d7101e 0x1922054c08709fa 0x2694583879f0a62) (w 0x234435f80670cea 0x6c587814b14be 0x29c410f80fb1222 0xc0418a82670332)))))) (q (q (q (q (q (w 0x78c1a98357123e 0x2cdc59a82468247 0x25b433a89a518a2 0x297c46886b70d7e) (w 0x87c07d8911161e 0x78c180830d0332 0x52e07d8b08828b 0x1fb424f8079170d)) (q (w 0x52c0cc8a75022a 0x78c432853b1096 0x234409f89168297 0xe5c0a28a3d0296) (w 0x13fc43281e30246 0x45c05482111646 0x20427081c30212 0x452091c00901ae))) (q (q (w 0x1f741868a75147a 0x24441ee88370332 0x13fc091880d093e 0x2a404382111646) (w 0x13840e18109022e 0x48e00480d70102 0x1fd42e2817f008d 0x215c628821702d2)) (q (w 0x92c57180e518c2 0xe3c53a8a3d072e 0xa8c186891f1046 0x78c03c853b115e) (w 0x1cd434386a70cee 0x127c3cf872912da 0x11e48284ff118e 0xf640238ca31745)))) (q (q (q (w 0x1e40f18a1910fe 0x231c40a853b093e 0x21c0548123120a 0x57c27081c30102) (w 0x2427f8865022e 0x35c1088b230212 0x1c5c1af836e808f 0x14ec1974087861a)) (q (w 0x2054482849f03c6 0x13f446f40a9918e 0x48e48188cf1222 0x9fc163804d0da5) (w 0x127c03c834900fa 0x13f4460413f843e 0x13840e181cf027e 0xdec1bf821f0242))) (q (q (w 0x13fc43281230ee6 0x240408109022e 0x11c0a880870332 0x36209fc21101ae) (w 0x78c40680338066 0x16ac3b9837b027e 0x66409184e10386 0x21941088151010e)) (q (w 0x35c023815709fe 0x2040048109022e 0x4840ab84ff0152 0x240848117008e) (w 0xeba023c08101ae 0x312c00a40a9825a 0x266c351873508ae 0x19bc33986770a5a))))) (q (q (q (q (w 0xa74010832f0a3e 0x198c105401580f2 0x18a439a83790cee 0x30f44a68615187a) (w 0x1eb43fa8053120a 0x540ef81ed03d2 0x1e447e88af0422 0x240c05488150762)) (q (w 0x11c4728081093e 0x196200ac0d70012 0x2a4c0f68a9f0d42 0x1fd41c98b9f0f5a) (w 0x92c29a86150f5e 0x2c8c1ab8297120a 0x20541d880150242 0x231c24f89030152))) (q (q (w 0x11c06b821111ca 0x56004808110ca 0x1dcc1bd85ab0065 0x319c4998b508067) (w 0x20424f821f0066 0x3a402682528067 0x2bec301807115e6 0x19dc3538a9b02da)) (q (w 0x14e03c87470e8a 0x36648b860d0c35 0x214c34a8c630d3a 0x1e410f8af30806) (w 0x42607b80531216 0x3dc08480d90dd5 0x3132029c0531216 0x1a8c19283050602)))) (q (q (q (w 0x5b43378673139e 0x242c40e83b100a6 0x127c10f80a9179e 0xcc06b88ed00f2) (w 0x21940408047002a 0x28e435240538012 0xe4c48b8a2f0a6a 0x207459183b103ee)) (q (w 0x58447680a90ffa 0x1e4432821101e6 0x1a8c30140d98242 0xd5c2b0824b0d7a) (w 0x207444083b10602 0x23b409080790152 0x87c06b805301b2 0x11c00a8033093e))) (q (q (w 0xce00488650102 0x1dfc5ad87410add 0x16ac07b874d129e 0xe9c59040538db6) (w 0x1cac3c580bf0f3e 0x1acc10f863d0c82 0x18541c482930dae 0xdec30685350b56)) (q (w 0x14a054c77306fe 0xe2435680a901f6 0x234429a860d0c2a 0x16ac3b9837f06f6) (w 0x232444f88c3119e 0x20400a821f0066 0x560048865008e 0x2d2a019c9810f91))))))))) (q (q (q (q (q (q (q (w 0x19c442789270096 0x2344025c5350c1a 0x1c543c580ef0202 0x54c2d58b43042a) (w 0x230c01984c50962 0xce43288c7043e 0x14e63e85f712f1 0x2fe2628c1902a5)) (q (w 0x1f6206ccb7f06d1 0x14143ed41098a0a 0x36408485ab01fa 0x2fe01980bf06d2) (w 0x155a06cc3b11911 0x5405f40fd83be 0x2fe0408009008e 0x1caa084c50506d1))) (q (q (w 0xc7461f8b591992 0xdb404589990806 0x183429a849f0962 0x1eec084861511ca) (w 0x2fc48189050fa2 0x20400480150066 0x2841944015808e 0x12c422b80fb0e0e)) (q (w 0x1f42019c6150a6a 0x240c48280330a0e 0x22e28188e511ae 0x1e2c07781010095) (w 0x12c45a182150e2a 0x2b5c1f340a18b56 0x2fe498894b0ade 0x1a7c38a8c2704f5)))) (q (q (q (w 0x2ad40338131017e 0xdfc1bd86ad0db6 0x2a43b980f701d2 0xe2405083691146) (w 0x18340c085ab0c2a 0x54c10f85350b1e 0x540458503082e 0x2860048081008e)) (q (w 0x1d24044818914e1 0x13540fe80e50fe2 0xa941cb87a91502 0x18cc17482ef0a56) (w 0x2b2c2e084510c62 0x17ac2fb85590e16 0x1dfc4d387410ad2 0x2d0c2e3875f0f16))) (q (q (w 0x234c0a985ab0c2a 0x163c28182110142 0x11c00a808b043e 0x22600480d70102) (w 0x286044804711dd 0x85407d85070fb5 0x22410f858f0962 0x5404585ab0142)) (q (w 0x23840048081008e 0x54c04480150a06 0x5602380150a06 0x16ac2f7815d10d5) (w 0x21a4281885b093e 0x544318081008e 0x21aa044c00b0012 0x25442d87df0066))))) (q (q (q (q (w 0x21a4044885d0962 0x2400a886310be 0x5602380810016 0x293410b892d0211) (w 0x36c42d811310d2 0xc340af85070292 0x140c42d403390c6 0x21d43a5849f10ba)) (q (w 0xec440281e3025a 0x21ac07286f90c1a 0x1efc0438a3f0bde 0xc34108885f0066) (w 0x18540718a968067 0xab453885350c1a 0xb2451f836f021a 0x1314186808706be))) (q (q (w 0x2f43cc40898422 0x28f402880570d72 0x2b8c5388ab30566 0x28fc1b7810d1716) (w 0xc34043835f16ee 0x146108808903be 0xcc028807f16fd 0x171c2fb89b080a3)) (q (w 0x54c30a85ab1502 0xdbc0728ae3042e 0xc34043835f147e 0x23bc47288d30b1e) (w 0x163c2d5821480af 0x2262588141120a 0x235c2d5882d0e29 0x2d040f28c3a8117)))) (q (q (q (w 0x26943c0892f1496 0x1cf43a2874312da 0x13b42fb84b70ad2 0x183430a83890116) (w 0x7442c785ab0a6a 0x235c46c88a311c2 0x85c0a9808906d2 0x3945c58ae30546)) (q (w 0x21c1af8a3f06de 0xc34108805100ae 0x11c00a81990066 0x20406b800b0012) (w 0x24c44a58668802b 0x52406d40338b56 0x12c45404047861a 0x29c40868c9300a3))) (q (q (w 0x15e07288f10b56 0x284c2b783e10791 0x15143c5878d1262 0xe5c09088131276) (w 0x99c54b8a3d01b2 0x183447988f100ae 0x85c18380870c2a 0xc341af836f15c6)) (q (w 0x14446a40578422 0x39402b88c50a06 0x23ec30a835f060e 0x23c42c782110b56) (w 0x23e4471830d10c2 0x15bc59d862a80a3 0x1c344f187430f06 0x4543f9864b10e2)))))) (q (q (q (q (q (w 0x28fc0238a3d0f9e 0xc34430858f02a2 0x21c47885ab07ba 0x231427e88d511f2) (w 0x11e108805109fe 0x278c280817911c5 0x163c1ee856f0e8a 0x26144788861043e)) (q (w 0x23ea028c0470332 0x14464f86410b8e 0x66410f858f0b56 0x23e443088f1008e) (w 0x15e28288d480a3 0x2c06b808100a2 0x14fa043c0150012 0x1a2c27581f107b6))) (q (q (w 0x1340248ad918fe 0x319449a827b0d62 0x1a7c376871515f6 0x1e410f858f0cde) (w 0xe0427e88e3105a 0x22ac3b9837f06f6 0x231410f858f11e6 0x1f3c02888d50a06)) (q (w 0x11c0cc8861010e 0x2042d5800b01ae 0x23e4004801511e2 0x24443ed4009802a) (w 0x2e435890511a2 0x1d0c213806b0119 0x561ee85911622 0xf742c8821f00a5)))) (q (q (q (w 0xa340f48c8e808f 0x325c66887ff04b2 0x4cc2588851023a 0x25a2024c0090fb6) (w 0x1ed407282a7133a 0xefc17f82f30d26 0x20cc59a804480a3 0x7a449e872b0eb2)) (q (w 0x1c1c4cd852d0a66 0x4544b4871b0ffe 0x12c4308890f01ca 0x50c02880490266) (w 0x2430887e5103e 0x141c47d84170fb6 0x1f6c0d68018808b 0x246402889148093))) (q (q (w 0x1240cc87db008a 0x116004850711f6 0x7ec21c80b31219 0xb5415282370172) (w 0x127c482817d0aba 0x14240418915012a 0x2402288d111f6 0x6425884c5121e)) (q (w 0xc2c357404591de 0x21f4419846f09ca 0x19dc49e844518be 0x95c26687110e0e) (w 0x271a028c1330962 0xf5c355405386f2 0x12c455284c9120a 0xb54059837080d7))))) (q (q (q (q (w 0x241415281df0aba 0x127c04a85510aae 0x1314004833b122a 0x234402284b10032) (w 0x20647788fb0a0e 0x11545f282e502b5 0xdcc02a807706b2 0xdc40fc806b090a)) (q (w 0x285c3b1855d05aa 0x1cb439789051336 0x234404080950e56 0x2419d850711f6) (w 0x23bc2588019098a 0x15648a804510d6 0x14b415785f505e9 0x249c07a80eb08de))) (q (q (w 0x24f443e89691066 0x1b3433b899b1296 0x108439a872b0e52 0x6425886110676) (w 0xb9c4bd406b8266 0xc3c4178989173e 0xe4419983010c0e 0x12c442880e519a2)) (q (w 0x1f9440f81fd0266 0x2430887db11f6 0x33c0c286e280ef 0x17d430c86af080a) (w 0xabc43e8c5f1066 0x1b3433b893d0f06 0x278c0f4852d0a66 0x2cbc38d87110e0e)))) (q (q (q (w 0xa9c3da80770996 0x14243f2841700d6 0x243c19d842111f6 0x642588611098a) (w 0x23bc09989150636 0x21ac00480550fb6 0x12447d4055808a 0x2402a819911de)) (q (w 0x6ba035c5070093 0x11740ff81b90a2e 0x2f642ba83b9006e 0xc94191821706f2) (w 0x157426587110cae 0x331c02387ff120a 0x12c4262806b11a2 0xc0c022886b11de))) (q (q (w 0x12400480550332 0x11e1fc8aa0806f 0x1c44585823d0d59 0x87c5528091188e) (w 0x27ea035c3030b22 0x24f44ca8a830c2e 0x12c4308833b0842 0xf5c0d940778032)) (q (w 0x304c03b87070992 0x24145ac83cd088e 0xc0c4128c5d00d6 0xcec4688421006e) (w 0x11443580550332 0x23bc30880190962 0x11a03bc009121e 0xb5403b8849000e))))))) (q (q (q (q (q (q (w 0x317403589050aba 0x243c21088d1104a 0x12c400c8611098a 0xc0c19d804510d6) (w 0xdc00480550332 0x23ec024850711de 0x157c280800a806f 0x131a005c26b006e)) (q (w 0x1174023800701ba 0x85c5ec857507ae 0xcec07d807915f2 0x9ac18d88d1098a) (w 0x2c482855d0012 0xdc28087da808b 0x11c1958044808f 0x128c2f1404591a2))) (q (q (w 0xc40608a4f0f6a 0x117422c8bd90482 0xed461583590b52 0x164c14a82d905ca) (w 0x1d8c48a837106e6 0xb542e080450d7a 0xcec00589050aba 0xc6c46884c50012)) (q (w 0x8045e2400b84d6 0x24345f283c5074a 0x8dc05c84391076 0x13142ae82d50dc2) (w 0x16ac02f4031806e 0xde401889050b1a 0x3ec49b81ab0ffe 0xdc48b85010fb6)))) (q (q (q (w 0x21ac004830311a2 0xda005c9150016 0x45435a40318a02 0x1fc1c883710826) (w 0x1314004833b04d6 0x2c0cc803709c2 0x11601887db11f6 0x24b434882171405)) (q (w 0x24844e3890514e2 0x245c1c889150e6e 0x6644688037098a 0x116022886b0016) (w 0x2c443b181f91229 0x21ac03c81710ce6 0x2c0cc84c5010a 0x1ffc0f48cd111a2))) (q (q (w 0xc43ed88fb008a 0x1cac54489148017 0x2c48288711336 0x1f6c02287ff03d2) (w 0x13fc46888fb0062 0x140c470400b806e 0x14b461940318016 0x15e45748904806f)) (q (w 0x21141d486190ee6 0x245c1a38b0b049a 0xc0c60d80e901ee 0x1ffc45389df0332) (w 0x1b3433b86571296 0x1bb40ef81e303d2 0x4cc56d80210dea 0x141426e87db00f2))))) (q (q (q (q (w 0x10842c988fb093e 0x2384006890f0676 0xf5c01888d10016 0x11648a80090c22) (w 0x303c45d82010125 0x15d41f982d30b42 0x1374282855d1802 0xf0c5478020808f)) (q (w 0xe43da404983be 0x1f6c0f181ed103e 0x23ec00588e10a0a 0x1d4620828e80ab) (w 0x11c02a405f80ca 0x12401081e90ffe 0x245447d849f07ae 0xc446887db00be))) (q (q (w 0x2384282831b001a 0xe0451d40498016 0x11c2d487ff03d2 0x1634482855d0aea) (w 0x14143ed800d0092 0x238447d849f122e 0xc446889150016 0x9641798288808f)) (q (w 0x11c0cc8c970093 0x14143ed813309ba 0x2144004804510d6 0x1fa400588e1001a) (w 0x200a022c00b11c2 0x11e2d589311296 0x11400584d911c1 0x1ae08c89de808b)))) (q (q (q (w 0x1de00584fd11c1 0x3a442288210c05 0x1dcc361837f06f6 0x664181821f0176) (w 0x16ac07f87ff00d6 0x243c19d8421122a 0x245c03c81330c22 0xc4468800910d6)) (q (w 0x340228bd9120a 0x1f6c47d807711de 0x20600588e10a0a 0xc6c638891b02dd) (w 0x2c440f58102810f 0x19cc1ed8941127a 0x2ec40b780210cda 0x184419d84210a3e))) (q (q (w 0x2c5405340218266 0x136c29287510b7a 0x1543b4813505fe 0x7b440f87ff0f6a) (w 0x840ef81e303d2 0x214404381990176 0x1dc4778133121e 0x1f6c02f826b0012)) (q (w 0x127c2c680810a0a 0xc446888e111f6 0x241448b89150b56 0x2c006804517b2) (w 0xfcc5ed83e28017 0x362ae857517b2 0x2b2c22285c10c45 0x250c37340318012)))))) (q (q (q (q (q (w 0x1aa4082869902d6 0xc0c308833b0842 0x11603481330a3e 0x32a02ac2350019) (w 0x2a02fc55d046e 0x20624f807781c2 0x2042d58b9b0fa1 0x185429a80090c22)) (q (w 0x260a040c49f0016 0x266c4d28c3f02f2 0xf5c318878b0f22 0x1f445ab8b050b82) (w 0x2430885a90b56 0x12a043c6150a6a 0x269c19884c9004e 0x1de43bf893d12da))) (q (q (w 0x12c40a08625004f 0x243e485030f96 0xec00586150a6a 0x2c30a8535010e) (w 0x13f404087cc8097 0x1f2c3e785030f92 0x2e2040c7d90fae 0x8dc28380b30c5e)) (q (w 0xa12043c55d16ae 0x9cc4bf4089873a 0x2ee404388d70117 0x2354469800b03fe) (w 0x237a046c8df0f96 0x22e00588d50116 0x2ee2048cc090e09 0x92c04888d70116)))) (q (q (q (w 0x1e343668a130696 0x249409d83a30f26 0x2c29a808d101e 0x235446f88d30c22) (w 0x240cc83030f96 0xbcc5e9871e811b 0x84c4e3892104b2 0x140404681110722)) (q (w 0x17c18c408d8f96 0x28646a88df0a0e 0x22c37f87c10821 0x2b2c46b85591306) (w 0x269442785c116ae 0x1de43bf878312da 0xc0c46d8bf50736 0x185429a80a10332))) (q (q (w 0x108446986110016 0x1fbc46c80090676 0x1f2c46a88df011a 0x202045c7cb0a02) (w 0x50a040c08b0a0a 0x1f3400581830096 0x20426281530012 0x50425880268097)) (q (w 0x213a013c1830a6a 0x17642e78c3d1322 0x9c1a186250106 0x204004800b0c2a) (w 0x23628388c28117 0x16ac2e3858d10dd 0x2394050c09507ba 0x29a440881fb010e))))) (q (q (q (q (w 0x24005808d093e 0x54c04584c502a6 0x12e0258081098a 0x50c005818311d5) (w 0x13140a980090096 0x1634041404b8102 0x204478898511e6 0x89a043c7cf11ee)) (q (w 0x10e4409890d0166 0x141c05c898f0cce 0x1f3c043855d046e 0x13140a980090016) (w 0x12e02588e30102 0x295a043c58d026d 0x22e1b98be50b02 0x1f6404080870fa1))) (q (q (w 0x1f5c02584ff0f92 0x2f140fe81da810f 0x13dc27a858105ca 0x17345f2883b0f72) (w 0x2c21c8a69121a 0x1b845ab82370172 0x1f5c24f80870aba 0x2043e784c50012)) (q (w 0x12c27f87c90fb2 0x21e045890c8103 0x12e02585010101 0x1f3a040c70f0b8d) (w 0x25447b408b8a02 0x261c04588e30962 0x263c0598812811b 0xbdc00583710cce)))) (q (q (q (w 0x141c04688f10aba 0x131402580090676 0x22e3e7808b11c6 0x23e404580570f9d) (w 0x1aec0a3862c80af 0x3541a0408b9296 0x23619d8421068a 0x822054cc35172d)) (q (w 0x2f619d842106fe 0x2b2446340bf8642 0x78453040cb9202 0x33e307853b0746) (w 0x32fc23a80150f01 0xf746588095039a 0x5624f85930b56 0xdc453484ad1021))) (q (w 0x23942ae8b570016 0xcec475849f002a 0x12c42f85070012 0x141428088d311ce) (w 0xd580ae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1805979735667294212),(4,54),(5,126),(6,125908377051300),(7,4645201701652830535000056883511445),(8,14362935459),(9,119860593524871),(10,309519165886913842519774666793),(11,119860593524883),(12,8322211925),(15,1017922379652071575),(16,9683608123557750315778531207164370487123290161156),(18,51177306242105847302383458256748167174),(19,943348697942427512466863464503),(20,68914638489795267929342052),(21,128450877253388956818538501),(24,4584104377518990501017372037087257),(25,126035128889807458127020068),(26,102762605759835960454053894),(27,12618104424505784590358),(28,4624934147631807907522776526987409),(29,37783433377477284871258185),(32,6896712543703238274698767224741908),(34,1182071540036068061029989020259089172685594633),(35,15385147569556574478404),(36,11745435812),(37,1384472),(39,125730867955240634914242567),(40,4584039997684443476212409358819348),(41,99516339609661),(42,125908377051305),(43,786456),(47,125908309942441),(48,1071980968343355560),(49,1253500),(53,117110136406173),(56,99136086627477144262221829),(59,563009333559484496),(61,26297272802364132197343252),(62,250085952787394322802864758806),(63,8412530502476195242009),(64,1607854894349164645),(65,761166618121920597),(66,1031440876323643561),(67,8818570612206845984937),(68,4237311749177297981555786200275051154778791982),(69,1878126947084181564),(70,6287839163020111044943508718927876),(72,12618604361997775200278),(74,4612194980716322897993),(75,7379454324941129851014),(76,1207024624592855044),(78,7637807818416556556438),(79,855787294636105873),(80,4686036006804833083465),(81,285857938298936282707408083334315654616395251412582444),(83,465517444817275579891757252740),(84,32519615815150316170870776291770212797987693215790),(87,519972560441801814625563555334750055358508),(88,549698878387692532640177594510),(89,72241656614175694682063007),(90,13134590742770001485897),(92,8449626715836684763268),(93,279807093602304729303834894341),(94,2535563662182935433296210846433284),(95,419248647384101933708902064080137991897092),(101,564561108891150136470474776607),(102,1062182779988563372643218333721),(103,4686022487206770499613),(105,7342691439533838475398),(106,689119468236382232),(111,68312057260491605282103451),(118,64685132308770367875653798),(126,193524851810384),(131,309517654655852341339250524180),(135,99135754568063921825587208),(138,99516339626118),(147,30528586917451534510006291),(148,257522056610770156716539805716),(154,96218610172049),(156,111531855936649796983791641),(158,11437373169107428777991),(161,917576),(163,15368822853),(166,2576175538829796663165456852115536),(169,14363033724),(172,959366236432547972),(185,6936768499818081550495),(193,38388006895679902000422967),(198,64382310472467616850223249),(199,37782658542155949306093600),(200,38388006895662306659917849),(204,1474612),(210,92919739588744),(211,841831266974903526344821473286),(213,562996686692458521),(214,37782510923167361879416857),(218,21103644608692609489748739391427633196),(221,37780887443024900887027720),(223,38388006895662307666550809),(234,4340960596770179688023066161676313),(247,68915413338628502156787877),(249,38387748641262868522860566),(250,38388006882151508784439321),(252,911223009280366027766162071560),(257,515040184766146011380633968776),(258,421967749017621098016838501415330152333316),(264,163),(265,815247201408360596),(272,13134536697924534214661),(276,6247705145133938837241673724141572),(277,559613583110580508267000340635),(283,125909249368197),(284,99517413433477),(288,810742502202318980),(289,114860570999345521818648598),(290,1026915284316102788),(292,1026919682631049348),(296,1324083581899038726),(298,56826646978078644877256099148169682950),(299,170979897286676),(301,6653432566578965862610439078215684),(304,959366237774995580),(308,819750800968704134),(313,38388006967745193425166409),(319,257506036793989633953746829320),(320,954862087518232597),(323,7748791630851748451635522859499567),(325,8412526038464355958916),(334,10330505466592283009046),(335,1026924081684324520),(336,102266259734690),(339,1585329197751148561),(340,2393581841383643347899954636177416),(341,37480611392548597034950684),(344,99517749108905),(352,69219341880469543971930260),(356,117110136438908),(363,8449568151447195156612),(365,38387564205347329960124424),(366,56825859963046335436005531),(368,549707643026093256057979797638),(371,8818336395886077386897),(376,125909249392804),(381,309519165997544756919495245870),(382,4848080272190633986945066659545253),(407,240188780329932554224498057238),(408,1540282755446136851),(411,7822320292945063223346),(414,110512261333127),(416,1396149973036613654),(417,25502392427),(420,257515709381291294091886379016),(428,15369609357),(434,1270082716897075218),(439,103915996954786),(440,8449563658844429009064),(441,16040648878),(443,1022421581635739802),(451,110512261333137),(454,12101573059248096878609),(458,125909249663140),(468,38085074311364760144543774),(469,8449469072804477657236),(475,15237582615368918556697),(476,8449626715836416032917),(483,72241656654715787976974433),(485,125907840344199),(487,887298196832829572),(488,138004750090439),(489,38388006895679900456771609),(490,124804368744580),(495,111225344855139287552073769),(499,11953868503918762827780),(500,11953940561512800755716),(501,11953940565911115702276),(510,4848060460011369661682997502476420),(515,131405666943176),(516,116562125709464),(517,4021673968383801278492),(528,1491011),(545,8412670171244819177604),(546,15238028470082760794137),(549,314474552969070140200504148036),(551,38388006967745193424904223),(553,15827815377531193335820),(554,1031448573509222600),(555,1531271707766464537),(557,115763096345846591558852616),(559,2878016373708751700007),(564,1396163716931960851),(565,16040730798),(569,15237582624165011775561),(589,539068416266718458408634578121970246172713),(597,14027391120),(608,208915598770267),(611,1017922379652071558),(615,126034243319974085320417305),(626,93700089376344875878244402),(627,15385404311569913700434),(636,26297272838395678129823769),(646,1585320401255948368),(649,7822068051783578886153),(655,3579060206902842753046),(675,144295676237479092629783422816950273032236),(685,27112800355),(688,11363649242107862130708),(690,14020088513049668395045),(696,10330415389651463372805),(715,1387141674270367764),(721,102266125492391),(722,10404391531424638009371),(723,16846110906),(732,11363649242107861958661),(734,15906668748),(739,1711437685778686053),(740,1648386740299874350),(742,16040706222),(747,103366241173637),(750,208915598377019),(752,4427119891651573693960647503465179189317148693),(754,93696437024583479422476329),(756,1540298698364862486),(759,963862685744357416),(766,15790962431127678763058),(769,89464237222577360865640456),(782,1720444884026351671),(794,38387453493353840409575455),(796,38387896309803697107091488),(797,1751936540138848260),(799,1769950938648330244),(801,229256563998828),(802,124824616366432827151122451),(803,1823994134176776196),(807,68176231145545),(808,32038784983802034472189980),(811,3547445),(813,1769972931565568044),(815,3318029),(818,14967029965),(826,3514649),(827,3547417),(831,3318043),(833,3514653),(834,968389381894357087),(839,3252517),(840,124259243729031),(843,3252519),(849,3481897),(851,3547433),(854,1783483730447679532),(856,1819512527466643500),(865,215423631761244696245591810068),(870,3547447),(872,14093884498194169970782),(876,1941645),(877,3252549),(879,3219781),(880,125908511170695),(882,3252585),(883,767611684758356772547232710662),(887,3023177),(889,66498779238544706425299091),(891,1022576859312876600807204790276),(893,2576175540341064627155384631164976),(894,15385134061506068627506),(896,1026900988382969956),(897,39555344848654388476037699906679897602253014581254),(898,15369552038),(912,80273342496892),(913,14647043593583743614985),(914,32039670540121858879045636),(921,963850593599782998),(925,80273342496864),(929,3481957),(934,1711436586065731685),(936,103915527094429),(938,11363757328498918924313),(939,10330505457795518857223),(945,3481969),(950,107598382910851808959569961),(951,15385071003414905503780),(953,4612194980714644938793),(954,1391626030229389320),(955,69824827285535),(957,26297162157928486757777430),(958,983027758704023976658423955460),(970,28412966863738020437475350),(971,88521356574736),(987,12987016787982039588881),(992,1585336894332985417),(995,279807093712985176152765308945),(1013,14942245541958624911366),(1019,37783433354953239218593817),(1024,968366839288701063),(1027,10330613570575056158737),(1029,67101729398244386517762198),(1043,126035128867289459990233148),(1046,15385147566807795408932),(1049,12617964804669589348377),(1051,3579051200253008257049),(1053,16040706239),(1054,57430396659829944861565083),(1055,37783101282034713646039072),(1058,2150098843603716459575852614696964),(1059,1855552871975280672),(1060,72241656614175693541277830),(1063,14093884498193632993367),(1065,14499438108649850052614),(1068,12617964804669790674951),(1074,125357748199465),(1078,53500944979185885357678734),(1079,14056905430107817664580),(1080,12544240880419002884121),(1081,11953868503918762827785),(1084,4605248179172709738345306038479912446600773657),(1085,495202312986999510088120868889),(1087,1026930671908069381),(1092,99136086640987943144554504),(1099,38387896201690914952200230),(1104,14942159953224739758086),(1106,14020088513049668460604),(1107,84628017435285879810891796),(1108,3136252754899148914708),(1110,3136252754899148898312),(1112,3579051193653321211912),(1117,15167725703),(1119,562996686692458516),(1146,37783433354946639397535773),(1156,1585320401456832537),(1158,15168291014),(1160,3726625148993387438105),(1164,110512731136135),(1168,846776247090651269),(1173,114860497212371975625351241),(1176,3416421),(1180,11363577188362450542617),(1182,3383639),(1183,1481735960290443286),(1184,3383607),(1185,2547993),(1186,292172589650934328110566522900),(1188,14093884498192760234015),(1189,3416445),(1191,4612235516962065334352),(1193,37783433323428041827393568),(1196,262470492295739760873408970758),(1197,15973376166),(1198,84628386433217747979804692),(1202,38388006882169101574660118),(1203,11437512784544503603222),(1206,3383679),(1211,37783433377478385121165392),(1213,105014904504479),(1216,10268344392),(1217,5637734424),(1221,277332120402534598015944507438),(1223,4686035992510107934751),(1226,15237560108916392214578),(1227,3121461),(1229,3416405),(1231,52292129844540398049067155),(1232,1031448572972146821),(1234,3514721),(1235,3449173),(1236,37783101282034713645842464),(1237,3062407236757427003399),(1238,462801633311871894194208710472142482882564),(1239,235303877951548),(1241,12544240880419607224340),(1244,2531609),(1245,102266461036706),(1246,837769048305770632),(1247,2924825),(1248,14130714927699797540944),(1249,1855536379099480096),(1250,262470492037476332793191841836),(1251,103366241001619),(1254,14020088513050473963580),(1255,3416373),(1256,4612068869479248314397),(1257,25692699239112873404039188),(1258,10268360776),(1260,257522057164249056065618214932),(1261,881445952805698026144964837385),(1264,3579051200253008281620),(1265,3514709),(1267,125907571646597),(1268,14093884494344469831742),(1269,96768365830279),(1271,1878059875465732132),(1272,311736202441727614856407891697809580949584),(1274,4612235486722340921369),(1276,75564874335441879278280861),(1278,4612235516961259929668),(1279,3121463),(1280,103365838430368),(1281,124807187701924),(1283,2531625),(1285,391227440384182357521179516953),(1289,3449175),(1294,109957673000977),(1295,14647012062339038109700),(1297,209463475306528),(1298,3023145),(1299,13577312602188096593959),(1300,3514711),(1301,103365905481791),(1304,226505905651792),(1305,124806717800596),(1306,125909249654980),(1307,968373436358566035),(1311,8412530547011919970436),(1313,4612235510913610252320),(1314,15237542059880044871702),(1316,1387141674270367780),(1322,15168028838),(1323,8412526042313250906278),(1324,62870636594538024132477063),(1325,11437512784544503603238),(1329,2695479),(1332,4686035998007330529311),(1333,2810167),(1336,9798992004),(1337,15532901663382566641762),(1340,684626311486185496),(1344,4612235516961259929620),(1347,10330424401798990340103),(1348,1585329197751541792),(1349,11437553313092724842521),(1350,954842291477291049),(1358,1026930674525446213),(1366,69219341839917903522734100),(1367,186925231808532),(1370,1787965337157812228),(1375,1076462577402609826),(1381,15973761121),(1382,1026930674592751688),(1385,15167512673),(1386,7859128219852428533917),(1389,99136086532888357612363801),(1390,15385039467770878173204),(1392,11437512784544503373843),(1395,2924873),(1396,15839568036),(1397,124826203092707527279206455),(1398,14094172729670101811310),(1402,1585336894333083680),(1403,1026913082406707240),(1404,11363577185613537116185),(1406,1855551773201834004),(1410,15839568068),(1413,11363757328498919055401),(1414,14610298737421724516418),(1415,11363577184513824161817),(1416,3481929),(1417,2576128491667288936085707345477676),(1420,38386973823950984403214361),(1426,53199119357155448965939336),(1429,118208774864936),(1432,14020097521898996146236),(1434,1585329197751574560),(1438,88521222373392),(1439,93696104730988573316341785),(1447,2576128490155799620174094440783916),(1448,1603340298196131876),(1450,1396146124343336982),(1451,15973785697),(1462,13134563722822712729673),(1464,11363649245956488470569),(1465,10921224649951181832200),(1472,14294892568),(1473,125907571695751),(1481,7896102784337878179975),(1482,119688342092277903713206338),(1484,186923084324932),(1492,999917328065151126),(1495,1531279404348022804),(1496,4353868500592926916630),(1498,137454323122354),(1499,887312492832915590),(1500,7516880920),(1504,19948973304261589440970756),(1507,124259780837511),(1508,1950087779065298964),(1514,3505205672211856277508),(1516,15369535652),(1517,15906472125),(1518,84628386433217748785111057),(1519,98967322140813),(1521,8412679160296561352741),(1522,16040706225),(1527,38388006990268139364401184),(1533,50175107423898830956134422),(1534,1878069767647412269),(1535,96768366002309),(1537,1017931176953036934),(1543,8744747577974843482260),(1544,4503165401820218841489587874013326),(1546,13577880060690827116624),(1549,11437373172956055117849),(1551,84627943648308485461057558),(1558,292170473846215007778004713492),(1559,549711271242537766876087525511),(1560,819750800968704151),(1564,89464347903039054343864345),(1570,10330505459994743455761),(1576,14093884491595690663998),(1578,1711436585125765173),(1581,32038674249289998237229062),(1586,89464680084040120937947153),(1588,88521222914078),(1591,1860051524471373874),(1594,8052963389933746529860423050739716),(1596,1657383493724545097),(1597,14610330271413866733609),(1605,88517128732700),(1611,815247201408401556),(1613,114859316620751259287593005),(1614,68916667739741308687400985),(1622,13490217046),(1626,21104030014093391368996621587340279863),(1627,115457101795695841719599151),(1633,981897982155833478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562534 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee406bc1830015 0x36606a80570012 0x36e02b80d70011 0x36c46b85ab00ed) (w 0x36424f850501aa 0x2a03bc05700c6 0x30428940d984e6 0x2ee422d8be508aa)) (q (w 0x121402d835910ba 0xdc405c8183109e 0x212400388bb0016 0x1dc2ae8b570b82) (w 0x12c004833b01aa 0x141c031850100ae 0xa6c617405b8a0a 0x10ec332880d1076))) (q (q (w 0x2e44c7848506e6 0x2124003800b06e2 0x2419d855d16ae 0x1de02b85010096) (w 0x2c060c0270b8d 0x50c4ea8077118e 0x141c282805b1302 0x16e03180570012)) (q (w 0x3f43dc840714b1 0x2c144d2877707e6 0x16a43c882e914f2 0x14d40a6884f0df6) (w 0x212445d85c10c22 0xcec20b84e116ae 0x164c24f855d0012 0x15c025805b0f7e)))) (q (q (q (w 0x16c3ec87d70016 0x1de2ac8ad280c7 0x24c43b185690bbe 0x1f5a06ac6c50d92) (w 0x18c3e887d901b2 0x18e02b805b0f96 0x2403180d70fb1 0x1f2a031c05b00ae)) (q (w 0x1efc3eb801509fa 0x1f3402b87d30096 0x16c3ec805b00c6 0x18544f88372802b) (w 0x17042ae87d906e2 0x105c004833b0fae 0x12c3df8593093e 0x1f44005805716ae))) (q (q (w 0x35e02d87d7002a 0x2c141e080d3176d 0xb940ee85a903b6 0x13d44bb87b91076) (w 0x103c209837309ee 0xdc4005861514d2 0x17045c080d70fb2 0x164c00a87d116ae)) (q (w 0x2419d87d7093e 0x1ef402587bf00ae 0x16c03187cd082e 0x17041eb844a802b) (w 0x1f442d48b57160a 0x12c401380c10c4a 0x185400a81430012 0x15c02d87d90016))))) (q (q (q (q (w 0x9c27f87cc804f 0x260c02d80150f92 0x3d45404015802a 0x173417280c2804f) (w 0xedc423404b97ca 0x216c01d886680af 0x9cc3fa403b95ee 0x14d424f832f03d2)) (q (w 0x147c4c5863880b7 0x1fec0f48bb112a6 0x185402d89071202 0x1fdc3f6405b8a6a) (w 0xe8402d4063959a 0x14d401d806312ca 0x4e0098cc28077 0x183c19d84210075))) (q (q (w 0x2400a81330c2a 0x23c403f88628077 0x4e00b801280b7 0x16ac2e3886f0129) (w 0x169c14d8060802f 0xc4421d8bb507a2 0xdc42ae8a710172 0x218a04ac0090676)) (q (w 0x30643288670b1a 0x662061c55d0729 0x1a1444b40d380be 0x84c119813481af) (w 0x28dc400811514e2 0x2342fc822081b7 0xcc34f40dd868a 0x182070c5931872)))) (q (q (q (w 0xaa2071c5851402 0x38c05985870496 0x7dc43080790b26 0x23dc108833b15aa) (w 0x2314099861109c2 0x1ddc40940ef8722 0x2400a800b01de 0xc0403582170a06)) (q (w 0x4641c883330c0e 0x79c13f40ef8332 0x190c33740fd85de 0x151a07fc5ab0c2a) (w 0x111422983450a7a 0x1de43c182c50d9a 0x2cc41b783010f0a 0x67419c8a33066a))) (q (q (w 0x229c0b780e50336 0x34478821b01fe 0x84419d8421042e 0x24099861111e6) (w 0xb6c47c80ef0fe6 0x2c2c9801500f2 0x140c462819911ee 0xcc201804e8203)) (q (w 0x39c0ce88a1108a 0x4cc19d842101e2 0x229a019c59300f2 0x1984055803301fe) (w 0xb6c3bb865b0d62 0x4cc2c9807901fa 0x382019c39b0742 0x229a070c2ed0706)))))) (q (q (q (q (q (w 0x2343a380f10cee 0x376099861101ba 0xcc06e882d0d89 0xce2c985ab01c2) (w 0x3762c380b30b09 0x17ec0788c750935 0x11a429e88a70736 0x19d43b38341068e)) (q (w 0x1a9c4a0893d088a 0x92c13d869d0d4a 0x138419d842101ba 0x1e416d81330c22) (w 0x26fc0b740e18b26 0x23c42d580330ad2 0x7f407085590aba 0x164c08080fd0f56))) (q (q (w 0x4cc47b88f300f2 0x1fcc28188c5002a 0x1ddc40988f901de 0x1dfa019c0090016) (w 0xdbc598813514e6 0x3862d5809f06f2 0x179c1be8b550151 0x25043b189cd0982)) (q (w 0x19b433989311296 0x128c62282db0cde 0x25ec07087ab00ea 0x108430385590562) (w 0x185409988f30676 0x16ac2c687771026 0x1d8c60a85828153 0x79c1a4867307fe)))) (q (q (q (w 0x38603a84a3188a 0x96464b811b02b1 0x1eac17f89eb1806 0x16342d580a901c2) (w 0x4cc27088f70422 0x140c4628009002a 0x2c47c80ef0fe6 0x2a601988610332)) (q (w 0x2184054805511e1 0x662019c1990066 0x97c538405580aa 0x325c52a811b021a) (w 0x1241b78a030422 0xbcc12240a98422 0x16144ad8a030bae 0xe441e28a0105b2))) (q (q (w 0x16ac01387f31916 0x185425888f70abe 0x263c40983b3052a 0x2446a80190016) (w 0x3860cc80150066 0x9c31380530fe5 0x2c1438a85a91296 0xffc2148a7109de)) (q (w 0x34c5c184c71342 0xcec07088f10aba 0x12c400481330c22 0x57c284800b0c2a) (w 0x235400c8199002a 0x76a029c4e10066 0x39407a83ab1916 0x2f1c21983d700a2))))) (q (q (q (q (w 0xdcc23588bb00b2 0x218403082691862 0x23c42ae80d314aa 0x204c20b82110676) (w 0x235400c800b131e 0x57c01985090012 0x14c0cc84e1002a 0x22ec1fe890c80c3)) (q (w 0x232069c40d01c6 0xf943a383970d9a 0x3944ec8569078a 0x280c51f82170566) (w 0x29c406986070ab2 0x163c15082a30472 0x23cc19d8861053e 0x271c2af88d511ee))) (q (q (w 0x27e2046c21106de 0xcb41dd89bb0bfe 0x97c19e891914aa 0x322c0468213022a) (w 0x1842d580270fe6 0x263c409805306de 0x64258800b0c2a 0x4cc01988d50a12)) (q (w 0x57c00484e10c22 0x66447b8211002a 0x23e400b800a8033 0x163427e88d507ba) (w 0x6447184ff118a 0x2f6c19c402791ee 0x8fc1dc80c30aea 0xdc42798413012a)))) (q (q (q (w 0x23c42ae80850067 0x238c27e84ff004e 0x664004833b0032 0xbb410d8c388033) (w 0xcec0198508804f 0x157400a815f0012 0x2dcc06e40338332 0x1ea43b381fd0d4e)) (q (w 0x14bc17d87c70bbe 0x1b441d088110a72 0x164c31989490c3a 0x185410b845b093e) (w 0x13f4164800d11d6 0x1704005860f0066 0x1fc03c855d16ae 0x2419d842104d6))) (q (q (w 0x66420b8019002a 0x2c00b886880a7 0x16c06083dd10ce 0x217c27e803310ba) (w 0x14c0cc8417002a 0x206c050881c802f 0x1fbc06d87a680a7 0x78c0f481ed101e)) (q (w 0x16c51185c680b7 0x237446b88df093e 0x8b45018aca80b7 0x27c319897b0b82) (w 0x18a42db8379169e 0x1cac3c18af50c4a 0x266c4f187b112da 0x287424980530e0e))))))) (q (q (q (q (q (q (w 0x20dc0678871031e 0x28448387fb03d2 0x5419d84210c2a 0x183c10884170032) (w 0xf7400481990016 0x1ff424f883680c3 0x541ee80611226 0x6d405740618032)) (q (w 0x132c31284b30146 0xdf44cd894b12da 0xf6439587290706 0x3d441b85571486) (w 0x1fd424f861503d2 0x18447e89011206 0x24307833b0842 0x57c284805f00b6))) (q (q (w 0x66400c800b082e 0x27e44dd4061802a 0x2160fb897b078a 0x23648180cb1029) (w 0x14ec31a8bef0c9d 0x214046805303c6 0x181c2c482b10b82 0x97c34884130bfe)) (q (w 0xe444e3892114e2 0x142402f805b00c2 0x105c00c801502be 0x664005860f0422) (w 0x22ec4de405b8012 0x29c414d82f30c0e 0x4644e38c970666 0x2a411982110722)))) (q (q (q (w 0x1fc40f489a880c3 0x23b4472821700c2 0x13f402a80a911d6 0x6400a801700b6) (w 0xedc39e40178332 0x170456585590ad2 0x127c2c685ab029a 0x16e00c8009002a)) (q (w 0x7cc31c83a11315 0x7a45d8851f12a6 0x185402d89070ff6 0x4cc308833b0842) (w 0x2c29a80610012 0x138428480a9042e 0x6400a815f002e 0x2fea02dc199082e))) (q (q (w 0x9843fe849f03d2 0xbec4a740959226 0x147c0f983a10736 0x1fd424f81e91762) (w 0x25430a805b1202 0x2c02a80610a6a 0x18440cc833b0842 0x138428480090266)) (q (w 0x6400a815f002e 0x6343ce4055882e 0x38a02dc7e3100a 0xacc303830f157e) (w 0xe4403583c50666 0x1ae10880090676 0x1ac3fd81f90075 0xa7445381df01ca))))) (q (q (q (q (w 0x201c484805b00f2 0x1bac394875d072e 0x1ddc1db89650cda 0x84400582c90a6a) (w 0x138428481330332 0x105c00c815f002e 0x5e004801500aa 0x164c0138a2507bd)) (q (w 0x100449f810e804f 0x2e542a9403b8a66 0x1d0c395872316da 0x266c0928499083a) (w 0x22a445689e10e1a 0xf7419d8421175e 0x8d4006805e80ab 0x1fc595400d8332))) (q (q (w 0x640cc8015193a 0x13fc467405b802e 0x5c0a1405f82a6 0x18a4205862480d7) (w 0xedc3bc87291212 0x14d430a83d30742 0x2400a80190016 0x14242218a7080ff)) (q (w 0xe444e380611242 0x1860cc801502be 0x7f4101822d02e5 0x12441c3808f05fe) (w 0x269415385570f52 0x7a406787831022 0x13fc47287f10b8e 0x1fc10880150012)))) (q (q (q (w 0x640cc8615001a 0xeb404f408f80d6 0x7f403289bd0406 0x1e94248816905fe) (w 0x69c1538557025e 0x1e0c33b89a7134a 0x3d440687850efe 0x7a406786250a72)) (q (w 0x2b3446380631182 0x2404788c90fda 0x341088017002a 0x1ac00c81990c2a) (w 0x140c27e88c280c7 0x214227880c811f 0x1a442ff86070562 0x248427f8a71118e))) (q (q (w 0x18c1c889c700c2 0x23c10880190012 0x340cc801700fe 0x16a006c00b00d6) (w 0x1fc047800d0066 0x3344d74033802e 0x189465a863280c3 0xcec21087830f22)) (q (w 0x102031c6150c1e 0x19d44f189a5166a 0x14bc030837d00c6 0x183c30a8bef0a72) (w 0x217c07a81e90016 0x13fc46988e70fe2 0x5c047806b0066 0x17042af8009002a)))))) (q (q (q (q (q (w 0x1fc006805b16ae 0x13fc46440418032 0x1874031406191ce 0x2c383896d13c6) (w 0x2d5c2e0800900d6 0x1fc006801900b6 0x7dc1d581da80c7 0x644268881101ca)) (q (w 0x28d4125805907ae 0xf2c5e38705003e 0x271c0058a71081a 0x13fc4d080630722) (w 0x8440cc833b0066 0x16c2ae8009002a 0x1fc0208019001a 0x216c27f885e8067))) (q (q (w 0x176c1f489fc80c7 0x198413a827b0dbe 0xb4406180ab042e 0xffc242804f0026) (w 0x2a1c263834103c6 0x40978067049e 0x157c004833b007e 0x18c02d8b570aba)) (q (w 0x10d400b807f001a 0xcc30b84b30a16 0xa9c34f866f0d8a 0x6403580150e56) (w 0x104c51b83ce8027 0x13e2148509101a 0x132c07580f91359 0x28e36a8384812b)))) (q (q (q (w 0x93417585d904ed 0x191428786510aa2 0x28c323830b024a 0x2a054c33b0842) (w 0x2ae2e080090c3a 0x26c054806d0055 0x10d415380a30cbe 0x2ac05187eb042e)) (q (w 0x16c4582857507ae 0x1e0c26086290b52 0x254383870d13c6 0x1a7c395878b0026) (w 0x54035833b0842 0x2d5c2ae855f0012 0x1040cb801900b6 0x1fc006806300c2))) (q (q (w 0x185c2598435002e 0x51c26040138066 0x4c4cd894b1732 0x1fc006805b0066) (w 0x131c0f1804e8027 0x57c19d803f1356 0x1c1459f804e8057 0xa843c982df0d9a)) (q (w 0x28c1ad835d0156 0x17ec2f6802b0fd6 0xf411d84c909a2 0x16c4582857507ae) (w 0x57c19d84210b52 0x5404782110332 0x65c5ab855d0012 0x266c00b80630082))))) (q (q (q (q (w 0x1fc006805b0116 0x2a006c01900d6 0x34312802b8c2a 0x14e4005400d9296) (w 0x125c006872b0aa2 0x3600c806b0026 0x23c46084ff11a5 0x5c03f800d0027)) (q (w 0x34262805e801b 0x140c4674019802e 0x5c00c88df0067 0x10e45f2400d801a) (w 0x66019805e802f 0x2f9448682df01d9 0x244443040338b9a 0x15c44dc85b8807b))) (q (q (w 0x3ec02a404180de 0x12d456e86c4809f 0x1a5c50f8ab50dce 0x274a02ac33b0842) (w 0x19bc3ab405b8252 0x1ab42678a1f00aa 0x10841cd83a10556 0x3ec30783030676)) (q (w 0x298c21340558446 0x17e097806912ce 0x26cc62880b50e49 0x1b344cd89310f26) (w 0x1bbc51340618d8a 0x296c0b28bc1084e 0x17c0308ae1068a 0x183c19d842100aa)))) (q (q (q (w 0x16c027849f106e 0x89418180fb0b1a 0x219a027c58d00b6 0x10202ac9011222) (w 0x5841a3404181ee 0x1a744e789410ac2 0x1e418186030d3e 0x2ad41ed8b0c80b7)) (q (w 0x27a4628807115b6 0x1adc35e896d1622 0x4940b0833f0ac2 0x127c181833b0842) (w 0x158202fc60f00b6 0x250c60f40618eea 0x23c401e88c480c7 0x4ac0318a8a807b))) (q (q (w 0xb340218c5a80c7 0x195c4b3816d0ac2 0xdec38e86cd0cee 0x13e4277877b06fe) (w 0x184409980fb0962 0x238c47988f111aa 0x163c083406b8606 0x1c6505800a80df)) (q (w 0x7d203fc2e503a5 0x22e47188130a8a 0x1adc4a084e50889 0x23e18184f91272) (w 0x2be435f89e308ad 0x17cc3a68142812b 0x195c4f187850996 0x2407d8af90d7e)))))))) (q (q (q (q (q (q (q (w 0x87c20b8019002a 0x16d4439409b801a 0x1b74138856b0ad2 0x25043a1863b068e) (w 0x1adc35e806700da 0xcec210856100c2 0x50a033c21f0606 0x22941f3856d0b56)) (q (w 0xd1c31d80bd0dba 0x25043a18785027a 0x108435b86bd0cae 0x236410f83030676) (w 0x19c07b85f30a06 0x184409985f70972 0x105c00c809b0026 0x28e00a800d0012))) (q (q (w 0x1b142d5858f0edd 0xc8405e83470286 0x12e403380f70146 0x87c00c83030bee) (w 0x184428188d9001a 0x105c04d80130266 0x2a033c009002a 0xc0c3ca80a38a6a)) (q (w 0x4cc28188d5001a 0x5420b809b0026 0x13b2054c0670012 0x1adc49e84ef17aa) (w 0x93c30880bd16e2 0x3dc0368060815f 0x1db422485e680db 0x1d8c01b82550b56)))) (q (q (q (w 0x9bc0a1893d0e86 0x18435b86bd04e2 0x1b405780e90ac2 0x4cc03380a9049e) (w 0x4c46a88d90c22 0x5400483030136 0x3420b80190a06 0x1b1401586fc8027)) (q (w 0x161c22f8559068a 0x13bc27683ff08de 0x3420b80190606 0x5409986110496) (w 0xdec62d402b8012 0x214c19285970446 0x306c37382cd0d2a 0xac38e86cd0cae))) (q (q (w 0x64181833b0842 0x1844009800d082e 0xde00480150266 0x185442780770df9) (w 0x1c5451487910016 0x54181806b1066 0x105c00c84ff0a06 0x24308855f001a)) (q (w 0xdc273871480cf 0x1844033804d0056 0x3418d80090676 0xe1c3d4402b8026) (w 0xde57c82a7042e 0x266c0a186570e56 0x217c07d84cb0e22 0x5400488e311a6))))) (q (q (q (q (w 0x3420b84ff0a06 0x266c07d84ca80cf 0x1ac05188d480d7 0xac1a387950d8a) (w 0xc0c03386110266 0x140c00a8009001a 0x269401b402b8026 0x1d343c287830cae)) (q (w 0x238c469885f0286 0x140c00680150012 0x4c20b801909fe 0x1e9a01bc02b0be6) (w 0x27343db8379013e 0x1ca41cb880f0286 0x14d41e987770ef2 0x235442e800b076e))) (q (q (w 0xac2f980370962 0x140c00a80090026 0x242009c4170032 0x1b3450983470496) (w 0x14d442787930f1a 0x235c5ab800b0b82 0x140c006830311aa 0x184400984170032)) (q (w 0xae00480150266 0x1ab437285950105 0xb34047837f06f6 0x95c03d855d068e) (w 0x6b4479886111e2 0x1844099802b01f6 0x6400a80090606 0xae009800d082e)))) (q (q (q (w 0x3441e2809d17c9 0x29c4bd82dd023e 0x7541bc82311022 0x2c0d58aad1632) (w 0x3ec2ae89e70be6 0x217c3f8806716ae 0x32b447188d311ca 0xc6c0af833b0056)) (q (w 0x140c00a8009001a 0x4c20b801909fe 0x3c11581ae806f 0x754556881117be) (w 0xcec00586151632 0xdc135831b02be 0x23942ae80fb0fe2 0x238c0d583790026))) (q (q (w 0x2400684170032 0x13fc28188d3002a 0x13440a38624801f 0x1afc32b89e30f0a) (w 0xc0c5568217064a 0x23942ae80fb0012 0x5428188d30026 0x105c00c84ff001a)) (q (w 0x15741eb805080cf 0x6b410b88f117b2 0x2400680fb012a 0x4c20b8019002a) (w 0x203a028c00f006e 0x77c0f180c510da 0x19d45ee816b0f4e 0x92c02c83470d96)))))) (q (q (q (q (q (w 0x10c438284c7003e 0xc0c19d842f0852 0x184401b826b001a 0x2400a800f0266) (w 0x15743f788d5106a 0x4c281805111ae 0x1e141ff8242803f 0x1adc32b84c7127a)) (q (w 0x85c1208325000e 0x2c145ec85a9057a 0xc0c18d833b003e 0x9ac00684170032) (w 0x540078133006e 0x14446b855d0012 0xd1a00fc0130a06 0xc0c3668657017e))) (q (q (w 0x1e4c427800a80d7 0x6410b806b00ef 0x4cc3088037082e 0x170446c8009001e) (w 0x14446b88d516ae 0x3dc07480130a06 0x7e00a800d003e 0x92c1a386cd00ed)) (q (w 0x7c5ec84290e0a 0x235446b8b570b82 0x3c308813300a2 0x54004800d0606) (w 0x4c20b80190a06 0x23541368094801f 0xac4ae834702da 0x3cc28186110266)))) (q (q (q (w 0x1afc33a86b71282 0x64181800f0eaa 0x54004800d082e 0x234c55780668027) (w 0x1d5435f89e30026 0x13fc00c800f01e6 0x3418184170a06 0x27d2007c0150012)) (q (w 0x74002867d06ca 0x67c0958125025e 0x1a0c0b8816b0346 0x1d541c086bf0cea) (w 0x24181833b0842 0x540f4800d01e6 0x134420d8556800b 0x19d44f189a502e2))) (q (q (w 0x4e00788cf002a 0x1d443481a50f65 0x233c00a806500f2 0x2f6454e4019801e) (w 0x85c00c88b107ae 0x237c00986bf15f2 0x3c00481e9000a 0x4e006801501e6)) (q (w 0x296c128826b0079 0x6840c3829106c6 0x197433d86950132 0x2c1443f8a1f0c7e) (w 0x12cc1eb88f50b52 0x274426885ed0be6 0x4ac092812f11aa 0xcec21081bb02da))))) (q (q (q (q (w 0x25041c080f3001e 0x278c34186750d6e 0x4c47c87550d7e 0x54004800d0606) (w 0x1cc5e08a5a8033 0x61c04c829106c6 0x67c0d1865d0cf6 0x4ac0978165143e)) (q (w 0xe04079833b0842 0x1afc34186b71282 0x2b3200ec3030eaa 0x10c1668bc100f2) (w 0x2c1400e834712ce 0xf5c01188f50b52 0x17b42f984b3096a 0xcec21089d109a2))) (q (q (w 0x1adc4a080f3001e 0xc0c3aa86bf13c6 0x235400a8009001a 0x4e00988f90032) (w 0x6600984fd11c5 0x13f400c800511d9 0x13c48940138026 0x240c54e89110016)) (q (w 0x233c48580090606 0x5446f80fb001e 0x1fa00cc4fd001a 0x53c21c85cd1076) (w 0x8dc39080b90312 0x7dc2ae800f0dc2 0x20ec06f81d6803b 0x102427984f709ea)))) (q (q (q (w 0x7dc00e855d06e2 0x540af80090676 0x1c4007800d0636 0x3400a88df0012) (w 0x6600c8b5709fa 0x1ff200ec2fd15d1 0x115402540198032 0x8e1ec8b4e803f)) (q (w 0x2c345a78a1f12cd 0x18942fe85b50966 0x108430786150f82 0x266c39586cd0676) (w 0xc0c2dc89e30f06 0x1c4432b8af90446 0x182015c0fb175e 0x17c074803780f2))) (q (q (w 0x1ba01ec24f017a 0x230442d80fb043e 0x2b32027c1430b56 0x2ff426883430046) (w 0xcec21080fb15fa 0x8e4a5899b0606 0x203c41e81f703b1 0x14bc01180518fde)) (q (w 0x1e4c31986d1072e 0x183c36289410d9a 0x772011c1bf0c2a 0x17e3f7880f107a) (w 0x2a041bf85990d59 0x287c02f80fb0356 0x12bc25f8a710036 0xe5c1d0839b09f6))))))) (q (q (q (q (q (q (w 0x8c1a38a5b0242 0x12342e585870496 0x21c23384090912 0x57c19d84210d22) (w 0x185430783030636 0x6e2e08211037e 0x8a457c856509a1 0x19bc4e7899b1296)) (q (w 0x1a3c000804302da 0x607d86ad18b6 0x23f4021c0a1120d 0x6ac1bf80011192) (w 0xe841cd80510c2a 0x4841a28347072e 0x12342e58ba90046 0x183c18184670912))) (q (q (w 0x1704108826b037e 0x8e0f780488003 0x42e68be514ad 0x2400d857b0afa) (w 0x3c006831b002a 0x600584fd0032 0xa5412c82f30045 0x109457385688037)) (q (w 0x23742d5849f0b1a 0x2562011c8c111ae 0x18940978acd0f82 0x12cc0b684d10686) (w 0x19d44f189a50f0a 0x1adc35f8657132a 0x85c01180fb161e 0x24c06482ff0512)))) (q (q (q (w 0x57c1458a7100ca 0x185430783030636 0x2054029880c8047 0x2dc0ed805f00a3) (w 0x2ffc17f83bb0786 0x13dc27a84130046 0x8440df858907fe 0xaa011c31b0036)) (q (w 0x1184607402b8086 0xa3c161802f0b7a 0xb82017c22f014a 0x62444b814f0a56) (w 0xe5c01787010052 0x2140fb82f9078a 0x17fc10887f5011a 0x28ac52d40298c0e))) (q (q (w 0x7dc042894105f2 0xcdc566880d15fa 0x6ac1bc80290056 0x1854307830301f6) (w 0x181c2ff8211037e 0x53c06b40298ab2 0xbc1e28a71072e 0x1d440fb808505f2)) (q (w 0x97c01487ef101e 0xc0c011824b0afe 0x6c10881bf0c2a 0x181430385ff0636) (w 0x1d4414040238ab2 0x194016816d0586 0xa6108822f051e 0xde43a882810b2d))))) (q (q (q (q (w 0x7241bb402b8636 0x168c4bd802b078a 0x1b2c4e786750052 0x53c1a38a710d8a) (w 0xc6c2a584fb0242 0x92c30282110606 0x144407402984be 0xddc0e5848e8057)) (q (w 0xeec4dd83bf0956 0x152c01484fb05fe 0x10e420485bd0b12 0x456586050046) (w 0x6c108860f02be 0x340df802b0636 0x5400580190012 0x2712000c00f09fa))) (q (q (w 0x24ac2f287c10a1a 0x252c4a087350996 0x19bc33686771336 0x127c307833b0842) (w 0x256458888888047 0x154401a852f0e1a 0x1c0a014c49f0f82 0x4bc01487350d9a)) (q (w 0x1e40118c1f024a 0x15405088fd10c6 0xc0c19d84210182 0x6ac1bd837f01f6) (w 0x3402788c68047 0xda014c00f002a 0x179435685e1143e 0x2ec013837b01aa)))) (q (q (q (w 0x16ac10f849f0ee6 0x236446b885d11ba 0xcec21080c10046 0x3c004860f0606) (w 0x40148015001a 0x627e80190016 0x1d459e87970fb9 0x77c0b581710256)) (q (w 0x3418d801c8047 0x7a00ec55d001e 0xcec1b886d9081e 0x7dc2ae800f0012) (w 0x4e42ef401f803a 0x5446e8a8d0b26 0x16a400f87a70942 0x9ac5ab85c1003a))) (q (q (w 0xa60df800a803f 0x343f7801f101e 0x427e80190012 0x2f243c2401f802a) (w 0x16a45568625042e 0xc0c005801d0c2a 0x3ec5ab855d0012 0x7c00ec00d002a)) (q (w 0x427e801904d6 0x19d401183c4803f 0x10e435f883b17ca 0x85c1bc80b9064a) (w 0x185455681ab046e 0xc0c07d800b003a 0x13f400680190012 0x2d5c2ae8015001e)))))) (q (q (q (q (q (w 0x13d4170402b8002 0x62422a890d0096 0x10e41ac81f7029e 0x6fc53880b9101e) (w 0x217437088e1046e 0x54004802b0fde 0x13f400c800f001a 0x7c0008b570aba)) (q (w 0x25ec00b83c4803f 0x8dc11881f70172 0x18540df8aad101a 0x2d5c2ae800b003a) (w 0x3ec45f83791062 0x230400680150012 0x400f87ed001e 0x4c007801909fa))) (q (q (w 0x5e00788c48003 0x23e400580a111ed 0x202a00cc01711e2 0x2a2c01188130312) (w 0x1adc35f89410cea 0x8c427b84f5064a 0x10e4061890d042e 0x8dc005873b0172)) (q (w 0xc0c37082110fe6 0x5c262800f0012 0x157400a800d01f6 0x3ec556401d8032) (w 0x7e2ae800d002a 0x30e43d582e9018d 0xc9435e86a318ca 0x7c10b8bdf012e)))) (q (q (q (w 0x164c22a806318d2 0x23dc30a8413081e 0x57c19d800b06e2 0x3c00483030636) (w 0x3407d84c511f2 0x1fcc430855d002a 0x5e00c8017003a 0x400b84fd11a9)) (q (w 0xa440840018026 0x238c4768009001a 0x1c1200bc001002a 0xd1c1cb824b1726) (w 0xa74336894112ce 0xc0c19d885f1092 0x3c4618015001a 0x7dc4718b570aba))) (q (q (w 0x183c00080130fe2 0x1bca00cc0090016 0x28d43a8873309b2 0x37421c85cb04be) (w 0x57c11b80330a12 0x157441c800f002a 0x1fc40fb88e316ae 0x2bb200ec0010026)) (q (w 0x122447581db08b6 0x4c3f881f70b82 0x23b400586150c1e 0x54461885f00f2) (w 0x212402c80190242 0x238c5ab8017003a 0xcec2ae8001001e 0x212413285cd0012))))) (q (q (q (q (w 0x238c5ab8017003a 0xcec2ae8001001e 0x5c0fb80dd0012 0x157400987f1001e) (w 0x2c417340178002 0x2cc1b88bc705ae 0x744248007015a 0x78c0f688110f52)) (q (w 0x54004833b03be 0x20e4007800d0636 0x2d5c2ae80130fe2 0x5e00b800111c6) (w 0xe5c31289ff14b5 0x217c00d8751013e 0x16ac41c831b00b6 0x4c3f886150c1e))) (q (q (w 0x2400681bf1022 0x239447588ed0016 0x1ea400788c3002e 0x400a88e303da) (w 0xf544cf82488033 0x27ac5ff828909b6 0xc6c17f80dd0072 0x204400987f103ee)) (q (w 0x234c004800d037e 0x23ac476800b0142 0x3c461801711ca 0x5447181ed0f52) (w 0x4e00c824b0002 0x4c42f803d0ee5 0x2ec47383030032 0x5c47288ed0b56)))) (q (q (q (w 0x238c00688eb0012 0x3c00088c3002a 0x2f8c4d440138016 0xc7c4d4401991ca) (w 0x265c2cb401d907e 0x270465b401f8c4e 0x8e30783a10b8a 0x1ab462d8a1f1859)) (q (w 0x7400f837f06f6 0x2ec181833b0842 0x16ac30a80230c1e 0x291200ec49f0b1a) (w 0x5bc1a4866d009a 0x7400fc12f00d2 0x183c009801904d6 0x2400683030016))) (q (q (w 0x127c00a88e711da 0x2394475858d11c6 0x3c00088c3002e 0x179c16586b08003) (w 0x1d8c64d8c550bbe 0x1b1436489cf1296 0x11401040138b56 0x18445d883030082)) (q (w 0x53400540178266 0x1caa00cc0010b36 0x16341ed8a89008e 0x2400c8016803b) (w 0x16342d58001001a 0x5e00a801d093e 0x19b442284e318dd 0xcbc093834906f6))))))))) (q (q (q (q (q (q (w 0x1dcc013807d053a 0x108424f801700f2 0x16ac09986110676 0xc0c00080410b1a) (w 0x5e00a800d0012 0xdec42289ef0cdd 0x1f4093816f06fe 0x108403c821f0ee6)) (q (w 0x1042c681330676 0x106c41340198606 0x1a5437386c50026 0x5ac03488530c8e) (w 0x16ac19d842102de 0x7618180410b1a 0xf6c2f9861710f1 0x252c4138c9b139a))) (q (q (w 0x1084337866d139e 0x862c685ab0676 0x840b580e90039 0x7600c81330c22) (w 0x25041a382cd18b5 0x3a44a2816b0cda 0x222001c3030006 0x7c2f480b5092a)) (q (w 0x13045e0840310b2 0x24f460d8347059a 0x19b4498894b1282 0x184419d84210cde) (w 0x1042c685ab0266 0x276a00fc0190606 0x1b9c36280131262 0xc7c42986470d2a)))) (q (q (q (w 0x7c0b7816b00d2 0x741bf837b0006 0x10400b801911e6 0xc0c19d84210b1a) (w 0x5400081330c22 0xe2d5800d0012 0x2446280570015 0x4e000800f002a)) (q (w 0xa5452a40038006 0x3418d800705ae 0x4270800f1092 0x5e004833b0aba) (w 0x2c1db85351385 0x127c00080150012 0xdfc32d40198026 0x273c4b685970156))) (q (q (w 0x214c0b5866f0cda 0x161401f86e70d2a 0xd1c12582cd1806 0xc0c19d84211836) (w 0x1844270800f001a 0x2400a80010266 0x25ec045401d8aba 0xa3c1e2800b0462)) (q (w 0x1fcc3d582ff0402 0x427080150012 0x7e108800d06f2 0x2924151821705e1) (w 0x1a4074801f004a 0x5bc0b5806500ea 0x1b2c4e786750eaa 0xcec210801d0d8a))))) (q (q (q (q (w 0x4c00481330606 0x6443080150002 0x23c42ae800d0006 0xe001801911e6) (w 0x12e432281c10b49 0x1b0c10e82050efa 0x1ab435885e10cfe 0x306c49e833b0842)) (q (w 0x18444a08347049a 0x23ca00cc3030266 0xdec2ee401d98f2 0x2c2c00e801f8032) (w 0x273c4a587630eaa 0x5bc337866d0ce6 0x4c00180790b26 0x5400081330606))) (q (q (w 0x7a001c00d0012 0x19b44e7894b1616 0xfaa009c3030cde 0x1d8c1c685e7089a) (w 0xbbc25185931622 0x743c08628803b 0x7630c837b03e2 0x172458685af12ed)) (q (w 0x12dc00e849f0076 0x1d4c2ad86dd15d6 0x2ad4323863b0d12 0x4f41cd839910a6) (w 0xcec21089411836 0x164c03c86110606 0x3dc0748133183e 0x18641488013114e)))) (q (q (q (w 0x743bc8628803b 0x96a00ec37b0c32 0x31ec36d8ab50806 0x211434e86eb04fa) (w 0x1e419d84210032 0x281c61c40198b26 0x164c17682191616 0x3cc3ba8754803f)) (q (w 0x307c07480188043 0x4c00e88a701ee 0x4cc03c8021003e 0x127c4bb40138606) (w 0x16642cf859b11e6 0x5400485930026 0x4e001800d0002 0x127c1db85351461))) (q (q (w 0x5400080090016 0x29a00ec8f10033 0x1d4406f810b0582 0x12f44e787550fe6) (w 0x9641a38a710d8a 0x204c06e824b04be 0x57c19d82370a12 0x3c00683030636)) (q (w 0x4099861109c2 0x15741088009002a 0x4004877710c2 0x4c00c801d0016) (w 0x171a009c00303be 0x92c1a386c51296 0xc6c00d800b14aa 0x4cc308800d0606)))))) (q (q (q (q (q (w 0x157c00a80010012 0x364000401b8026 0x127c2f78030803b 0x138400a801b10c2) (w 0x4c2c685ab0002 0x218400e80128037 0x16ac04085668043 0x1e4c14340238b1a)) (q (w 0x1b243668b130ec6 0xf141cb8c1b12ca 0xdec3f9808505f2 0x10841bc838106fe) (w 0x84409986110676 0x1384045861511e6 0xe841118546804b 0x1bdc60d8a49096e))) (q (q (w 0x1b3432b8473132a 0x9459887850ef2 0x185401183db07c2 0xc0c19d84210016) (w 0x77c00680090c22 0x16ac00a80010006 0x156430385ff0b1a 0x8400e88f30036)) (q (w 0x1e041a1401b8026 0x3a44228b510e86 0x7c036803706f6 0x6c10f877300b6) (w 0xcec21080130b1a 0x409986110606 0xc0068009002a 0xea429a83308027)))) (q (q (q (w 0x306c1a3824d108a 0xcec21086c50e2a 0x20b409986110606 0xc0c03688c503c6) (w 0x5400088c90266 0xdec1bf821f0012 0x163c3b9800f001a 0x4c00680030b56)) (q (w 0xb5c4368b248037 0x1c45d80ad00ba 0x20343d28849002e 0x78c0f68b570fda) (w 0x231c2ae88c503d2 0x9ac43d88c10036 0x24006831b0676 0x4270800f002a))) (q (q (w 0x4c00181df0422 0x9642468c10800f 0x24341cb83c705ce 0xf4c17f80dd0166) (w 0x2d5c3f6880d0f4a 0x7a40f181ed0016 0x138400780150012 0x15740ef82110002)) (q (w 0x1c42d8003118a 0x171a001c013001e 0x231400583b70ef2 0x240098003118e) (w 0xe000800f002a 0xc467801911f1 0x1e4898003801e 0x1ab42f08a6b0ef9))))) (q (q (q (w 0x4cc308833b0842 0x50c453890701ee 0x24000800d0006 0x19b435b8b0b002a) (w 0x1c004800d0606 0xe841cd8535076e 0x54003800107a6 0x85c02440138012)) (q (w 0x27c1bc87510642 0x1fec43388070f62 0x240998303119a 0x54002800d0006) (w 0x13840078011000e 0xedc33686b70002 0x241e983970026 0x160038001002a))) (q (w 0x2c002800311ed 0x243bb881a800b 0x1400580030002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h58 h64 h92 h96 h115 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3961,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z817 96),Z1770,(R u121 Z2940 121)⟩,⟨⟨Z175,(R Z4046 u120 120),Z175,Z175⟩,Z1016,(R u101 Z1988 101),Z3452⟩,⟨⟨Z479,(R Z4144 u120 120),Z479,Z479⟩,Z1235,(R u124 (R u108 Z2259 108) 124),Z3677⟩,⟨Z622,Z1519,(R u115 Z2639 115),Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3981,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,(R Z1840 u44 44),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z287,Z4080,Z287,Z287⟩,(R u85 (R Z1075 u69 69) 85),Z2029,Z3510⟩,⟨Z512,(R (R Z1310 u28 28) u58 58),Z2325,Z3737⟩,⟨(R Z696 u46 46),Z1571,(R u101 (R u85 Z2736 85) 101),Z3902⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4002,(R u1 Z90 1),(R u1 Z90 1)⟩,Z930,(R u101 Z1895 101),Z3321⟩,⟨⟨Z402,Z4103,Z402,Z402⟩,(R u85 Z1112 85),(R u121 Z2109 121),Z3570⟩,⟨Z541,(R Z1362 u28 28),Z2399,Z3778⟩,⟨Z740,(R u128 (R u96 Z1648 96) 128),Z2806,Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4025 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z979,(R u101 Z1939 101),Z3384⟩,⟨⟨(R u65 Z450 65),(R Z4123 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1169 85),Z2170,Z3635⟩,⟨Z566,(R u21 Z1456 21),Z2547,Z3828⟩,⟨Z781,Z1728,(R Z2881 u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3965,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),(R u115 Z1797 115),(R u121 Z2944 121)⟩,⟨⟨Z180,Z4052,Z180,Z180⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1998 101),Z3470⟩,⟨⟨Z491,(R Z4155 u120 120),Z491,Z491⟩,(R u57 Z1248 57),(R (R u108 Z2271 108) u112 112),Z3708⟩,⟨Z645,(R u96 Z1527 96),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,Z906,(R u108 Z1846 108),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4084,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1080 21),(R (R Z2058 u112 112) u120 120),Z3517⟩,⟨Z517,(R (R Z1314 u28 28) u58 58),(R (R Z2379 u112 112) u126 126),Z3758⟩,⟨Z714,(R Z1577 u32 32),Z2753,Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4010 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,Z934,(R u37 Z1906 37),Z3327⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,(R u21 Z1131 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3577⟩,⟨Z546,(R Z1366 u28 28),Z2421,Z3795⟩,⟨Z751,(R u37 (R u1 Z1672 1) 37),(R Z2832 u51 51),Z3928⟩⟩,⟨⟨⟨Z150,(R Z4032 u126 126),Z150,Z150⟩,Z983,(R u37 Z1959 37),Z3412⟩,⟨⟨Z462,Z4128,Z462,Z462⟩,Z1182,(R Z2191 u44 44),Z3651⟩,⟨(R Z587 u44 44),(R u85 Z1478 85),(R Z2563 u58 58),Z3833⟩,⟨Z790,Z1735,(R u57 Z2919 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z868 65) 85),(R u115 Z1810 115),(R u57 Z3015 57)⟩,⟨⟨Z187,(R Z4056 u112 112),Z187,Z187⟩,(R u21 Z1050 21),Z2011,Z3495⟩,⟨⟨Z497,(R Z4161 u127 127),Z497,Z497⟩,(R u121 Z1271 121),(R u37 Z2296 37),Z3715⟩,⟨Z656,(R u96 Z1538 96),Z2663,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,(R u108 Z1859 108),(R Z3232 u64 64)⟩,⟨⟨Z335,Z4088,Z335,Z335⟩,(R u21 Z1086 21),(R u57 Z2067 57),Z3524⟩,⟨Z521,(R (R Z1336 u92 92) u122 122),Z2386,Z3762⟩,⟨Z719,(R u96 Z1585 96),Z2768,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4016 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z959 u51 51),(R u37 Z1915 37),Z3334⟩,⟨⟨(R u65 Z434 65),(R Z4113 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1143 21),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3601⟩,⟨Z554,(R (R Z1389 u92 92) u123 123),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3818⟩,⟨Z768,(R u101 (R u65 Z1698 65) 101),Z2862,Z3932⟩⟩,⟨⟨⟨Z157,Z4037,Z157,Z157⟩,Z999,(R u37 Z1970 37),Z3434⟩,⟨⟨Z470,(R Z4133 u112 112),Z470,Z470⟩,(R Z1206 u32 32),(R Z2195 u44 44),Z3656⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1488 85),Z2586,Z3854⟩,⟨(R Z801 u32 32),Z1754,(R u57 Z2923 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3976,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,Z1821,(R u57 Z3112 57)⟩,⟨⟨(R Z270 u5 5),(R Z4061 u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1065 85),Z2022,Z3505⟩,⟨Z504,Z1282,(R u101 Z2313 101),Z3721⟩,⟨Z677,Z1565,(R u37 (R u21 Z2710 21) 37),Z3897⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R u101 Z1889 101),(R Z3236 u64 64)⟩,⟨⟨(R Z352 u69 69),(R Z4099 u126 126),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),(R u57 Z2080 57),Z3564⟩,⟨Z530,(R (R Z1340 u92 92) u122 122),Z2390,Z3773⟩,⟨Z723,(R u128 (R u96 Z1636 96) 128),Z2776,Z3919⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u115 Z969 115),(R u101 Z1934 101),Z3341⟩,⟨⟨(R u65 Z443 65),Z4118,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1159 85),(R u108 Z2154 108),Z3613⟩,⟨Z558,(R Z1393 u123 123),Z2488,Z3824⟩,⟨Z774,Z1723,Z2871,(R Z3938 u126 126)⟩⟩,⟨⟨⟨Z161,(R Z4041 u112 112),Z161,Z161⟩,Z1012,Z1983,Z3443⟩,⟨⟨Z474,(R (R Z4139 u112 112) u126 126),Z474,Z474⟩,(R u96 Z1219 96),Z2214,Z3663⟩,⟨(R u108 Z606 108),Z1500,(R (R Z2593 u116 116) u122 122),Z3873⟩,⟨Z808,Z1760,(R u57 Z2927 57),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3962,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z820 96),Z1774,(R u121 Z2941 121)⟩,⟨⟨Z177,(R Z4048 u126 126),Z177,Z177⟩,Z1018,(R u101 Z1995 101),Z3456⟩,⟨⟨Z480,(R Z4146 u126 126),Z480,Z480⟩,(R u57 Z1239 57),(R u124 (R u108 Z2263 108) 124),Z3680⟩,⟨(R Z639 u5 5),Z1520,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,(R Z1842 u44 44),Z3167⟩,⟨⟨Z288,Z4081,Z288,Z288⟩,Z1076,Z2030,Z3512⟩,⟨Z513,(R (R Z1311 u28 28) u58 58),Z2362,Z3739⟩,⟨(R Z697 u46 46),Z1572,(R u101 (R u85 Z2742 85) 101),Z3905⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,Z931,(R u101 Z1896 101),Z3322⟩,⟨⟨Z403,Z4104,Z403,Z403⟩,Z1128,Z2112,Z3572⟩,⟨Z543,(R Z1363 u28 28),Z2400,Z3780⟩,⟨Z743,(R u128 (R u96 Z1652 96) 128),Z2814,Z3924⟩⟩,⟨⟨⟨Z139,Z4026,Z139,Z139⟩,(R u115 Z980 115),(R u101 Z1940 101),Z3385⟩,⟨⟨Z455,(R Z4124 u112 112),Z455,Z455⟩,(R u85 Z1170 85),Z2181,Z3644⟩,⟨Z567,(R u21 Z1461 21),Z2548,Z3829⟩,⟨Z784,Z1729,Z2882,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z847 1) 21),(R u115 Z1799 115),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z181,Z4053,Z181,Z181⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1999 101),Z3473⟩,⟨⟨Z492,(R Z4158 u126 126),Z492,Z492⟩,(R u57 Z1251 57),Z2276,Z3710⟩,⟨Z647,(R u96 Z1529 96),(R (R u115 Z2646 115) u123 123),Z3882⟩⟩,⟨⟨⟨Z61,Z3986,Z61,Z61⟩,Z908,(R u108 Z1849 108),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R Z324 u5 5),(R Z4085 u112 112),(R Z324 u5 5),(R Z324 u5 5)⟩,(R u21 Z1081 21),(R (R Z2062 u112 112) u120 120),Z3519⟩,⟨Z518,Z1319,Z2382,Z3759⟩,⟨Z716,(R u96 Z1580 96),Z2764,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4013 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,(R u37 Z1908 37),Z3328⟩,⟨⟨(R u1 Z408 1),Z4109,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3578⟩,⟨Z548,Z1367,Z2426,Z3810⟩,⟨Z761,(R u37 (R u1 Z1677 1) 37),(R u115 Z2851 115),Z3929⟩⟩,⟨⟨⟨Z151,(R Z4033 u127 127),Z151,Z151⟩,Z989,(R u37 Z1960 37),Z3415⟩,⟨⟨Z463,(R Z4129 u120 120),Z463,Z463⟩,Z1189,(R Z2192 u44 44),Z3652⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1482 85),(R Z2565 u58 58),Z3835⟩,⟨Z792,Z1737,(R u57 Z2920 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3972 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z873 65) 85),(R u115 Z1811 115),Z3105⟩,⟨⟨Z189,Z4057,Z189,Z189⟩,(R u21 (R Z1059 u5 5) 21),Z2016,Z3496⟩,⟨⟨Z499,(R (R Z4163 u120 120) u126 126),Z499,Z499⟩,(R u121 Z1274 121),(R Z2299 u46 46),Z3716⟩,⟨(R Z669 u69 69),(R u96 Z1540 96),Z2666,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3995,(R u65 Z65 65),(R u65 Z65 65)⟩,Z923,(R Z1867 u116 116),(R Z3233 u64 64)⟩,⟨⟨Z343,Z4092,Z343,Z343⟩,(R u85 Z1103 85),(R u57 Z2070 57),Z3525⟩,⟨Z522,(R (R Z1337 u92 92) u122 122),Z2387,Z3763⟩,⟨Z720,(R u96 Z1587 96),Z2769,(R Z3916 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z962 u51 51),(R Z1931 u46 46),Z3335⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1144 21),(R u108 Z2144 108),Z3602⟩,⟨Z555,(R (R Z1390 u92 92) u123 123),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3820⟩,⟨Z771,(R u101 (R u65 Z1703 65) 101),Z2863,Z3934⟩⟩,⟨⟨⟨Z158,Z4038,Z158,Z158⟩,Z1001,(R u37 Z1971 37),Z3436⟩,⟨⟨Z471,(R Z4135 u112 112),Z471,Z471⟩,(R u96 Z1213 96),(R u108 Z2198 108),Z3658⟩,⟨(R u108 Z595 108),(R u85 Z1490 85),(R (R Z2588 u116 116) u122 122),Z3861⟩,⟨Z804,Z1755,(R u57 Z2924 57),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3977 u120 120),Z35,Z35⟩,Z896,Z1831,(R u57 Z3117 57)⟩,⟨⟨(R Z271 u5 5),(R Z4063 u126 126),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1066 85),Z2023,Z3506⟩,⟨Z505,Z1288,(R u101 Z2316 101),Z3722⟩,⟨Z682,Z1566,(R u37 (R u21 Z2716 21) 37),Z3899⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3999 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,Z927,(R u101 Z1891 101),Z3317⟩,⟨⟨Z382,(R Z4100 u126 126),Z382,Z382⟩,(R u85 Z1108 85),(R u121 Z2096 121),Z3566⟩,⟨Z531,Z1341,Z2392,Z3774⟩,⟨Z724,(R u128 (R u96 Z1641 96) 128),Z2798,Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4022,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R u101 Z1936 101),Z3342⟩,⟨⟨(R u65 Z446 65),Z4119,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1166 85),(R u108 Z2156 108),Z3620⟩,⟨Z560,Z1447,(R Z2511 u51 51),Z3825⟩,⟨Z775,Z1724,Z2872,(R Z3939 u127 127)⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,(R Z1013 u28 28),(R u101 Z1985 101),Z3445⟩,⟨⟨Z475,(R (R Z4140 u112 112) u127 127),Z475,Z475⟩,Z1220,(R Z2222 u123 123),Z3665⟩,⟨(R Z612 u92 92),Z1507,(R u115 Z2632 115),Z3874⟩,⟨(R u96 Z809 96),Z1761,(R u57 Z2928 57),(R Z3957 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z830,(R Z1788 u51 51),(R u121 Z2942 121)⟩,⟨⟨Z178,(R Z4049 u127 127),Z178,Z178⟩,Z1027,(R u101 Z1996 101),Z3458⟩,⟨⟨Z486,(R Z4147 u127 127),Z486,Z486⟩,(R u57 Z1242 57),(R u124 (R u108 Z2265 108) 124),Z3694⟩,⟨(R Z642 u5 5),(R Z1521 u32 32),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,(R Z1843 u44 44),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z290,Z4082,Z290,Z290⟩,(R u21 Z1077 21),Z2031,Z3514⟩,⟨Z515,(R (R Z1312 u28 28) u58 58),Z2373,Z3752⟩,⟨Z702,Z1573,(R u101 (R u85 Z2745 85) 101),Z3906⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,Z932,(R u101 (R Z1904 u69 69) 101),Z3323⟩,⟨⟨Z404,(R Z4105 u112 112),Z404,Z404⟩,Z1129,Z2117,Z3574⟩,⟨Z544,(R Z1364 u28 28),Z2401,Z3782⟩,⟨Z747,(R u96 (R Z1653 u92 92) 96),Z2815,Z3926⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u115 Z981 115),(R u101 Z1941 101),Z3401⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u85 Z1171 85),Z2187,Z3645⟩,⟨Z570,(R u21 Z1467 21),Z2560,Z3830⟩,⟨Z786,Z1732,(R Z2884 u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3969,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z849 1) 21),(R u115 Z1801 115),(R u57 Z3011 57)⟩,⟨⟨Z184,Z4054,Z184,Z184⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z2000 101),Z3488⟩,⟨⟨Z495,(R Z4159 u126 126),Z495,Z495⟩,(R u121 Z1265 121),(R u37 Z2287 37),Z3712⟩,⟨Z648,Z1532,Z2659,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,(R u108 Z1853 108),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z331,(R Z4086 u112 112),Z331,Z331⟩,(R u21 Z1083 21),(R (R Z2063 u112 112) u120 120),Z3521⟩,⟨Z519,Z1322,Z2383,Z3760⟩,⟨Z717,(R u96 Z1582 96),Z2765,Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4014 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z941,(R u37 Z1911 37),Z3331⟩,⟨⟨(R u1 Z421 1),(R Z4110 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),Z3579⟩,⟨Z550,Z1378,(R (R Z2429 u112 112) u127 127),Z3811⟩,⟨Z764,(R u37 (R u1 Z1678 1) 37),(R (R Z2856 u120 120) u127 127),Z3930⟩⟩,⟨⟨⟨Z155,Z4034,Z155,Z155⟩,Z992,(R u37 Z1961 37),Z3432⟩,⟨⟨Z466,(R Z4131 u126 126),Z466,Z466⟩,Z1195,(R Z2193 u44 44),Z3653⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1484 85),(R Z2566 u58 58),Z3837⟩,⟨Z795,Z1750,(R u57 Z2921 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z875 65) 85),Z1813,(R u57 Z3106 57)⟩,⟨⟨Z190,Z4059,Z190,Z190⟩,(R u85 Z1060 85),Z2017,Z3500⟩,⟨⟨Z502,(R (R Z4164 u120 120) u127 127),Z502,Z502⟩,(R u121 Z1277 121),(R u101 Z2304 101),Z3718⟩,⟨(R Z670 u69 69),Z1543,(R (R Z2671 u51 51) u60 60),Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3996,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u37 Z1875 37),(R Z3234 u64 64)⟩,⟨⟨Z346,(R Z4095 u120 120),Z346,Z346⟩,(R u85 Z1104 85),(R u57 Z2074 57),Z3545⟩,⟨Z525,(R (R Z1338 u92 92) u122 122),Z2388,Z3764⟩,⟨Z721,Z1591,Z2770,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,Z967,(R u101 Z1932 101),Z3337⟩,⟨⟨(R u65 Z440 65),(R Z4115 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1156 85),(R u108 Z2145 108),Z3603⟩,⟨Z556,(R (R Z1391 u92 92) u123 123),(R (R Z2460 u44 44) u64 64),Z3821⟩,⟨Z772,(R u101 (R u65 Z1704 65) 101),Z2865,Z3935⟩⟩,⟨⟨⟨Z159,Z4039,Z159,Z159⟩,(R Z1010 u28 28),(R u37 Z1972 37),Z3437⟩,⟨⟨Z472,(R Z4136 u112 112),Z472,Z472⟩,Z1214,(R u108 Z2201 108),Z3660⟩,⟨(R u108 Z598 108),(R u85 Z1493 85),(R (R Z2589 u116 116) u122 122),Z3866⟩,⟨Z805,Z1757,(R u57 Z2925 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3979 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,Z1837,(R u57 Z3118 57)⟩,⟨⟨Z284,(R Z4064 u127 127),Z284,Z284⟩,(R u85 Z1068 85),Z2025,Z3508⟩,⟨Z507,Z1294,(R u101 Z2317 101),Z3724⟩,⟨Z683,Z1569,(R u37 (R u21 Z2719 21) 37),Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4000 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,Z928,(R u101 Z1892 101),Z3318⟩,⟨⟨Z400,(R Z4101 u127 127),Z400,Z400⟩,(R u85 Z1109 85),(R u121 Z2100 121),Z3568⟩,⟨Z532,Z1353,Z2394,Z3775⟩,⟨Z730,(R u128 (R u96 Z1642 96) 128),(R (R Z2800 u120 120) u126 126),Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4023,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z971 115),(R u101 Z1937 101),Z3375⟩,⟨⟨(R u65 Z447 65),(R Z4120 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1167 85),(R u108 Z2158 108),Z3632⟩,⟨Z562,(R u21 Z1449 21),(R u121 (R u115 Z2516 115) 121),Z3826⟩,⟨Z776,Z1726,Z2875,Z3940⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,(R Z1014 u28 28),(R u101 Z1986 101),Z3446⟩,⟨⟨Z477,Z4142,Z477,Z477⟩,(R u96 Z1222 96),(R u124 (R u108 Z2252 108) 124),Z3668⟩,⟨Z618,Z1510,(R u115 Z2633 115),Z3875⟩,⟨(R u96 Z811 96),Z1763,(R (R u57 Z2929 57) u58 58),(R Z3959 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3964,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),(R Z1791 u51 51),(R u121 Z2943 121)⟩,⟨⟨Z179,Z4051,Z179,Z179⟩,(R Z1036 u92 92),(R u101 Z1997 101),Z3467⟩,⟨⟨Z488,(R Z4154 u120 120),Z488,Z488⟩,(R u57 Z1245 57),(R u124 (R u108 Z2269 108) 124),Z3707⟩,⟨(R Z644 u5 5),(R Z1524 u32 32),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,Z904,(R Z1844 u44 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4083,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1078 21),Z2034,Z3515⟩,⟨Z516,(R Z1313 u58 58),(R (R Z2376 u112 112) u126 126),Z3756⟩,⟨Z705,(R Z1574 u32 32),(R u101 (R u85 Z2746 85) 101),Z3907⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4009 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,Z933,Z1905,Z3325⟩,⟨⟨Z405,Z4106,Z405,Z405⟩,(R u21 Z1130 21),Z2126,Z3575⟩,⟨Z545,(R Z1365 u28 28),Z2406,Z3783⟩,⟨Z748,(R u37 (R u1 Z1666 1) 37),(R Z2829 u51 51),Z3927⟩⟩,⟨⟨⟨Z149,(R Z4030 u120 120),Z149,Z149⟩,(R u115 Z982 115),Z1958,Z3410⟩,⟨⟨Z460,Z4127,Z460,Z460⟩,Z1180,Z2188,Z3649⟩,⟨Z576,(R u85 Z1475 85),(R Z2562 u58 58),Z3832⟩,⟨Z788,Z1734,(R Z2885 u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z862 65) 85),(R u115 Z1808 115),(R u57 Z3012 57)⟩,⟨⟨Z186,Z4055,Z186,Z186⟩,(R (R Z1041 u92 92) u116 116),Z2009,Z3491⟩,⟨⟨Z496,(R Z4160 u127 127),Z496,Z496⟩,(R u121 Z1268 121),(R u37 Z2291 37),Z3713⟩,⟨Z651,(R u96 Z1537 96),Z2660,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,(R u108 Z1855 108),Z3231⟩,⟨⟨Z334,Z4087,Z334,Z334⟩,(R u21 Z1085 21),Z2064,Z3522⟩,⟨Z520,Z1331,Z2385,Z3761⟩,⟨Z718,(R u96 Z1584 96),Z2767,Z3912⟩⟩,⟨⟨⟨Z113,(R Z4015 u127 127),Z113,Z113⟩,Z944,(R u37 Z1912 37),Z3333⟩,⟨⟨Z429,(R Z4112 u126 126),Z429,Z429⟩,(R u21 Z1142 21),(R (R Z2142 u46 46) u58 58),Z3598⟩,⟨Z551,Z1381,Z2444,Z3816⟩,⟨Z765,(R u101 (R u65 Z1692 65) 101),Z2860,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z156,Z4036,Z156,Z156⟩,Z995,(R u37 Z1969 37),Z3433⟩,⟨⟨Z469,(R Z4132 u127 127),Z469,Z469⟩,Z1201,(R Z2194 u44 44),Z3654⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1487 85),(R Z2567 u58 58),Z3840⟩,⟨(R Z798 u32 32),Z1752,(R u57 Z2922 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,Z1818,(R u57 Z3111 57)⟩,⟨⟨Z191,Z4060,Z191,Z191⟩,(R u85 Z1062 85),Z2019,Z3501⟩,⟨⟨Z503,(R (R Z4167 u126 126) u127 127),Z503,Z503⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3719⟩,⟨Z671,Z1553,(R (R Z2672 u51 51) u60 60),Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3997,(R u65 Z68 65),(R u65 Z68 65)⟩,Z925,(R u37 (R Z1888 u5 5) 37),(R Z3235 u64 64)⟩,⟨⟨(R Z349 u69 69),(R Z4096 u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u57 Z2076 57),Z3563⟩,⟨Z528,(R Z1339 u122 122),Z2389,Z3769⟩,⟨Z722,Z1596,Z2771,Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4020,(R u65 Z125 65),(R u65 Z125 65)⟩,Z968,(R u101 Z1933 101),Z3339⟩,⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1157 85),(R u108 Z2147 108),Z3610⟩,⟨Z557,(R (R Z1392 u92 92) u123 123),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3823⟩,⟨Z773,Z1712,Z2869,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z160,Z4040,Z160,Z160⟩,(R Z1011 u28 28),(R u37 Z1974 37),Z3439⟩,⟨⟨Z473,(R (R Z4137 u112 112) u120 120),Z473,Z473⟩,(R u96 Z1216 96),(R u108 Z2205 108),Z3661⟩,⟨(R u108 Z600 108),Z1496,(R (R Z2591 u116 116) u122 122),Z3868⟩,⟨(R u96 Z806 96),Z1758,(R u57 Z2926 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3980 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,Z898,(R Z1839 u44 44),(R u121 Z3150 121)⟩,⟨⟨Z285,Z4079,Z285,Z285⟩,(R u85 Z1069 85),Z2028,Z3509⟩,⟨Z509,Z1305,(R u101 Z2320 101),Z3735⟩,⟨(R Z694 u46 46),Z1570,(R u37 (R u21 Z2720 21) 37),Z3901⟩⟩,⟨⟨⟨Z88,Z4001,Z88,Z88⟩,Z929,(R u101 Z1894 101),Z3319⟩,⟨⟨Z401,(R Z4102 u127 127),Z401,Z401⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z3569⟩,⟨Z539,Z1358,Z2395,Z3776⟩,⟨Z734,(R u128 (R u96 Z1647 96) 128),(R (R Z2803 u120 120) u126 126),Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u115 Z972 115),(R u101 Z1938 101),Z3378⟩,⟨⟨(R u65 Z449 65),(R Z4122 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1168 85),(R Z2168 u122 122),Z3633⟩,⟨Z565,(R u21 Z1452 21),Z2541,Z3827⟩,⟨Z777,Z1727,(R Z2880 u64 64),Z3941⟩⟩,⟨⟨⟨Z174,Z4045,Z174,Z174⟩,(R Z1015 u28 28),(R u101 Z1987 101),Z3447⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,(R u96 Z1225 96),(R u124 (R u108 Z2257 108) 124),Z3670⟩,⟨Z621,Z1518,(R u115 Z2636 115),Z3876⟩,⟨(R u96 Z815 96),Z1765,(R u121 Z2939 121),(R Z3960 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
