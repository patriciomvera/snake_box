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
private def s1562266 : Store4 := (node (node (node (node (node (lf 286725) (lf 118211393167559) (lf 3522857) (lf 15301697636)) (node (lf 82814444134824463330082835) (lf 5704933395) (lf 3539301) (lf 82814444134824463330082835)) (node (lf 53328528793629) (lf 122610177917086) (lf 10469531676) (lf 53328528793629)) (node (lf 62125695672361) (lf 1007667) (lf 14227767348) (lf 62125695672361))) (node (node (lf 13221568645) (lf 110514274869385) (lf 3473719) (lf 13221568645)) (node (lf 117108525670547) (lf 120960574963908) (lf 3187075) (lf 117108525670547)) (node (lf 1351717) (lf 129757741859012) (lf 116558836432926) (lf 1351717)) (node (lf 11437512784544503578662) (lf 8523833435) (lf 1925174) (lf 11437512784544503578662))) (node (node (lf 11208417415) (lf 15906513101) (lf 3244363) (lf 11208417415)) (node (lf 117658348609682) (lf 999917328870719638) (lf 85771570872336) (lf 117658348609682)) (node (lf 10846928735012479320070) (lf 1007723) (lf 13422362659) (lf 10846928735012479320070)) (node (lf 1597507) (lf 3252619) (lf 1032259) (lf 1597507))) (node (node (lf 86321394720901) (lf 16040845519) (lf 3490139) (lf 86321394720901)) (node (lf 1286173) (lf 121510666272924) (lf 548888) (lf 1286173)) (node (lf 4094009381) (lf 13503584176538449985582) (lf 1335422) (lf 4094009381)) (node (lf 55531042021381) (lf 3473689) (lf 14227996756) (lf 55531042021381)))) (node (node (node (lf 1597573) (lf 13490512007) (lf 3260715) (lf 15301853284)) (node (lf 10403111059) (lf 14698586323) (lf 3285391) (lf 10403111059)) (node (lf 53328528777233) (lf 193520556818464) (lf 10469769244) (lf 53328528777233)) (node (lf 3557187603) (lf 13651140118577370775602) (lf 1925172) (lf 3557187603))) (node (node (lf 13221666949) (lf 114362699776136) (lf 3277119) (lf 13221666949)) (node (lf 30238247673875) (lf 1761367) (lf 3416479) (lf 30238247673875)) (node (lf 55528894308389) (lf 15973761222) (lf 10604118046) (lf 55528894308389)) (node (lf 4228358203) (lf 1711436586065690684) (lf 13422362691) (lf 4228358203))) (node (node (lf 1122313) (lf 15906611405) (lf 3391829) (lf 1122313)) (node (lf 18143619751945) (lf 8255135771) (lf 116557896908816) (lf 18143619751945)) (node (lf 10920940892388331929636) (lf 2056427) (lf 786467) (lf 10920940892388331929636)) (node (lf 811075) (lf 3350935) (lf 13422559304) (lf 811075))) (node (node (lf 96217938927759) (lf 53331750412361) (lf 3408225) (lf 96217938927759)) (node (lf 86322065875085) (lf 53332690001999) (lf 786456) (lf 86322065875085)) (node (lf 15906218149) (lf 62129856913489) (lf 13422362664) (lf 15906218149)) (node (lf 125907840344261) (lf 3293467) (lf 125358687682646) (lf 125907840344261)))) (node (node (node (lf 873787397950718084) (lf 1646665) (lf 3391797) (lf 1925244)) (node (lf 46732801122323) (lf 14698569875) (lf 3441009) (lf 46732801122323)) (node (lf 303139) (lf 13060772240729089523746) (lf 10469998620) (lf 303139)) (node (lf 102266595197074) (lf 1859763) (lf 548918) (lf 102266595197074))) (node (node (lf 4764917767) (lf 1794253) (lf 3342663) (lf 4764917767)) (node (lf 47830433718279) (lf 12618104419007622332438) (lf 3539325) (lf 47830433718279)) (node (lf 88255274378863047984037892) (lf 130857051930790) (lf 426019) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 14093884496544902529118) (lf 786499) (lf 68723570810925))) (node (node (lf 40133852209157) (lf 6375989319) (lf 3539285) (lf 40133852209157)) (node (lf 1261025489527668744) (lf 14832853147) (lf 9664692240) (lf 1261025489527668744)) (node (lf 483375) (lf 68727060930605) (lf 876579) (lf 483375)) (node (lf 1859779) (lf 3547567) (lf 13422690376) (lf 1859779))) (node (node (lf 113811198828687) (lf 62127843385361) (lf 3539297) (lf 113811198828687)) (node (lf 120956816359564) (lf 69825498701855) (lf 917528) (lf 120956816359564)) (node (lf 4228259887) (lf 13577312605488242360368) (lf 15301640232) (lf 4228259887)) (node (lf 125908377182341) (lf 3227941) (lf 14362312790) (lf 125908377182341)))) (node (node (node (lf 4630814725) (lf 12101532526851584983048) (lf 3522869) (lf 1032304)) (node (lf 46732801155093) (lf 1531270608053633044) (lf 3391859) (lf 46732801155093)) (node (lf 1351843) (lf 13134568226422340206628) (lf 10603626526) (lf 1351843)) (node (lf 1387137825643986964) (lf 7986667575) (lf 14362001462) (lf 1387137825643986964))) (node (node (lf 13355786375) (lf 5436448837) (lf 3457353) (lf 13355786375)) (node (lf 47832446984199) (lf 122060220809414) (lf 3441023) (lf 47832446984199)) (node (lf 1368103) (lf 62129453998121) (lf 548899) (lf 1368103)) (node (lf 69823216705591) (lf 3162371) (lf 917571) (lf 69823216705591))) (node (node (lf 40134926082057) (lf 14027448463) (lf 3473751) (lf 40134926082057)) (node (lf 87421711769747) (lf 16846119067) (lf 286744) (lf 87421711769747)) (node (lf 1433763) (lf 130307833036972) (lf 1335408) (lf 1433763)) (node (lf 55531042054213) (lf 3227925) (lf 14227865684) (lf 55531042054213))) (node (node (lf 114358941237388) (lf 114912791199944) (lf 3375461) (lf 114358941237388)) (node (lf 87421510402190) (lf 122610245099679) (lf 10469269532) (lf 87421510402190)) (node (lf 16040452263) (lf 974931) (lf 1032232) (lf 16040452263)) (node (lf 1630279) (lf 3408169) (lf 1925216) (lf 1630279))))) (node (node (node (node (lf 9518817198302440767492) (lf 13893181639) (lf 3162411) (lf 15772450916)) (node (lf 10134659219) (lf 6107619411) (lf 3178861) (lf 10134659219)) (node (lf 53328528793625) (lf 122609909481630) (lf 109961632350236) (lf 53328528793625)) (node (lf 62125695639569) (lf 811091) (lf 14362001460) (lf 62125695639569))) (node (node (lf 11074117765) (lf 114362699792580) (lf 3506487) (lf 11074117765)) (node (lf 117108525670533) (lf 120960574963860) (lf 3219847) (lf 117108525670533)) (node (lf 29140078370853) (lf 129757741858980) (lf 117658348077086) (lf 29140078370853)) (node (lf 11437512784544503578646) (lf 16846119099) (lf 917558) (lf 11437512784544503578646))) (node (node (lf 13355901063) (lf 14832738501) (lf 3293515) (lf 13355901063)) (node (lf 117657878806662) (lf 1794139) (lf 86871082516496) (lf 117657878806662)) (node (lf 11745419399) (lf 1941739) (lf 14227767331) (lf 11745419399)) (node (lf 565315) (lf 3260675) (lf 1597566) (lf 565315))) (node (node (lf 95118293082253) (lf 14966972559) (lf 3211615) (lf 95118293082253)) (node (lf 33537051025429) (lf 1826911) (lf 13422362648) (lf 33537051025429)) (node (lf 7315234853) (lf 131407344681134) (lf 426024) (lf 7315234853)) (node (lf 97926681079912863791333380) (lf 3490073) (lf 14228095060) (lf 97926681079912863791333380)))) (node (node (node (lf 1204359) (lf 14430101703) (lf 3309867) (lf 917611)) (node (lf 12013723795) (lf 14295916691) (lf 3342703) (lf 12013723795)) (node (lf 53328528744465) (lf 1585320401457250336) (lf 125354795368476) (lf 53328528744465)) (node (lf 3959873587) (lf 2056419) (lf 917556) (lf 3959873587))) (node (node (lf 13221798021) (lf 12175328519692063703106) (lf 3547567) (lf 13221798021)) (node (lf 30238650343447) (lf 12618104422856248672326) (lf 3441021) (lf 30238650343447)) (node (lf 55528088969221) (lf 15973761190) (lf 10604216350) (lf 55528088969221)) (node (lf 8254873627) (lf 208915598884924) (lf 14227767363) (lf 8254873627))) (node (node (lf 22541666164743) (lf 15906480269) (lf 3424597) (lf 22541666164743)) (node (lf 1261025489527685140) (lf 12765696389844703002650) (lf 117657408552976) (lf 1261025489527685140)) (node (lf 10920940888539839889416) (lf 1941613) (lf 1335392) (lf 10920940888539839889416)) (node (lf 1614019) (lf 3416479) (lf 125357748158536) (lf 1614019))) (node (node (lf 113810124972175) (lf 62128917192781) (lf 3440993) (lf 113810124972175)) (node (lf 86321998758028) (lf 69825498701911) (lf 15301640216) (lf 86321998758028)) (node (lf 15906218125) (lf 13577312605488510992464) (lf 14227767336) (lf 15906218125)) (node (lf 125908377215173) (lf 3490077) (lf 14362173526) (lf 125908377215173)))) (node (node (node (lf 872488965) (lf 44535120437257) (lf 3424565) (lf 1032299)) (node (lf 29139004497941) (lf 1744981) (lf 3457393) (lf 29139004497941)) (node (lf 319523) (lf 1876195) (lf 10470015004) (lf 319523)) (node (lf 33538661834773) (lf 137454121795762) (lf 1597494) (lf 33538661834773))) (node (node (lf 4765048839) (lf 1695939) (lf 3375433) (lf 4765048839)) (node (lf 47832447000599) (lf 12618104422856248573974) (lf 3359103) (lf 47832447000599)) (node (lf 125905692565637) (lf 62129454227529) (lf 1335348) (lf 125905692565637)) (node (lf 68723570810909) (lf 14093884496544902398014) (lf 1597536) (lf 68723570810909))) (node (node (lf 40134925950981) (lf 7449862223) (lf 3359063) (lf 40134925950981)) (node (lf 10404224882845128286226) (lf 16846151899) (lf 9664708624) (lf 10404224882845128286226)) (node (lf 10994736881380318609442) (lf 68726792429645) (lf 1925155) (lf 10994736881380318609442)) (node (lf 1613893) (lf 3383707) (lf 13422788680) (lf 1613893))) (node (node (lf 79724123619464) (lf 62128917192721) (lf 3228003) (lf 79724123619464)) (node (lf 52231030448159) (lf 69825364451415) (lf 1015832) (lf 52231030448159)) (node (lf 4228243495) (lf 13577312604388730732592) (lf 876584) (lf 4228243495)) (node (lf 7822338331541218279556) (lf 3211559) (lf 14362329174) (lf 7822338331541218279556)))) (node (node (node (lf 9463472261) (lf 12101532530700077023240) (lf 3359031) (lf 1032316)) (node (lf 46732801187861) (lf 186922681532436) (lf 3506547) (lf 46732801187861)) (node (lf 1368227) (lf 13134550210374361710628) (lf 10603642910) (lf 1368227)) (node (lf 1387141674136010772) (lf 2056315) (lf 786486) (lf 1387141674136010772))) (node (node (lf 10134610055) (lf 7315497029) (lf 3490121) (lf 10134610055)) (node (lf 118208171532435) (lf 122060220809366) (lf 3506559) (lf 118208171532435)) (node (lf 30239724216359) (lf 893035) (lf 1597475) (lf 30239724216359)) (node (lf 69823216672815) (lf 3187075) (lf 1597552) (lf 69823216672815))) (node (node (lf 110510650499207) (lf 14966972615) (lf 3490135) (lf 110510650499207)) (node (lf 102815008792731) (lf 9224371956933029675162) (lf 327704) (lf 102815008792731)) (node (lf 1532079) (lf 1957999) (lf 1015843) (lf 1532079)) (node (lf 46734143692805) (lf 3375385) (lf 125358553464916) (lf 46734143692805))) (node (node (lf 114358941237384) (lf 1728595) (lf 3391845) (lf 114358941237384)) (node (lf 122056462254230) (lf 122609976598687) (lf 10469310492) (lf 122056462254230)) (node (lf 16040452239) (lf 974899) (lf 442420) (lf 16040452239)) (node (lf 47834058006599) (lf 3424553) (lf 917600) (lf 47834058006599))))) (node (node (node (node (lf 1106053) (lf 14430052551) (lf 3195179) (lf 15301738596)) (node (lf 10403094675) (lf 5839151123) (lf 3162479) (lf 10403094675)) (node (lf 53328528793617) (lf 53332689952801) (lf 116558702215196) (lf 53328528793617)) (node (lf 3691421747) (lf 811059) (lf 786484) (lf 3691421747))) (node (node (lf 13221601413) (lf 110514207752328) (lf 3522871) (lf 13221601413)) (node (lf 85771907383428) (lf 117112082825364) (lf 3375485) (lf 85771907383428)) (node (lf 55528357437477) (lf 125909249589412) (lf 10603986974) (lf 55528357437477)) (node (lf 11437512780695877238806) (lf 138004414546106) (lf 1015862) (lf 11437512780695877238806))) (node (node (lf 13356032135) (lf 15906480325) (lf 3342667) (lf 13356032135)) (node (lf 117658348609670) (lf 6376087635) (lf 9664118800) (lf 117658348609670)) (node (lf 95668720124038) (lf 1958123) (lf 14228414548) (lf 95668720124038)) (node (lf 581699) (lf 3293443) (lf 116561655005256) (lf 581699))) (node (node (lf 112710479126669) (lf 16040714383) (lf 3318163) (lf 112710479126669)) (node (lf 10478020867438799962132) (lf 53332690034775) (lf 14227767320) (lf 10478020867438799962132)) (node (lf 7315365933) (lf 62129856946257) (lf 442408) (lf 7315365933)) (node (lf 97926681115943859833552900) (lf 3522841) (lf 14228111444) (lf 97926681115943859833552900)))) (node (node (node (lf 1597575) (lf 14430036103) (lf 3326251) (lf 1925232)) (node (lf 1220629) (lf 14698602707) (lf 3375473) (lf 1220629)) (node (lf 10625756950164884652048) (lf 193520556703776) (lf 10469859356) (lf 10625756950164884652048)) (node (lf 3691405331) (lf 2056403) (lf 1015860) (lf 3691405331))) (node (node (lf 1105927) (lf 1695949) (lf 3178821) (lf 1105927)) (node (lf 47830836387863) (lf 12617996332616565440534) (lf 3473789) (lf 47830836387863)) (node (lf 55528894341157) (lf 15168225446) (lf 10604232734) (lf 55528894341157)) (node (lf 137451504287898) (lf 1711436586065690684) (lf 14228676692) (lf 137451504287898))) (node (node (lf 40134925950983) (lf 1695823) (lf 3473749) (lf 40134925950983)) (node (lf 1261021641035644936) (lf 14967087323) (lf 9664462864) (lf 1261021641035644936)) (node (lf 10920940892388331929608) (lf 68727060930661) (lf 15301640227) (lf 10920940892388331929608)) (node (lf 1630403) (lf 3449251) (lf 13422649416) (lf 1630403))) (node (node (lf 96217938911367) (lf 62128917192777) (lf 3490145) (lf 96217938911367)) (node (lf 120956816408724) (lf 53332690001951) (lf 876568) (lf 120956816408724)) (node (lf 1433647) (lf 13577312605488510992432) (lf 14362001448) (lf 1433647)) (node (lf 117111478853765) (lf 3211553) (lf 15772336214) (lf 117111478853765)))) (node (node (node (lf 2483101701) (lf 12101532530700077023300) (lf 3473717) (lf 1925246)) (node (lf 46731190542357) (lf 186922681647172) (lf 3482023) (lf 46731190542357)) (node (lf 417827) (lf 1876069) (lf 10603487262) (lf 417827)) (node (lf 1387141674136125476) (lf 8523800663) (lf 13422362678) (lf 1387141674136125476))) (node (node (lf 10134560903) (lf 1794255) (lf 3408201) (lf 10134560903)) (node (lf 47832446984211) (lf 118211661586583) (lf 3383707) (lf 47832446984211)) (node (lf 94569074278532) (lf 62129454227497) (lf 442403) (lf 94569074278532)) (node (lf 11658617006051033448476) (lf 14093884496544365527102) (lf 15301640259) (lf 11658617006051033448476))) (node (node (lf 22541666230281) (lf 14966989007) (lf 3408215) (lf 22541666230281)) (node (lf 10404369013426501156891) (lf 14967070875) (lf 10469212184) (lf 10404369013426501156891)) (node (lf 1433773) (lf 110016382146554406048989228) (lf 1925283) (lf 1433773)) (node (lf 46734412161093) (lf 3358995) (lf 13422805064) (lf 46734412161093))) (node (node (lf 936828446616682632) (lf 114912858284177) (lf 3309923) (lf 936828446616682632)) (node (lf 52231030431771) (lf 69825364418591) (lf 1032216) (lf 52231030431771)) (node (lf 7449600047) (lf 1007735) (lf 917544) (lf 7449600047)) (node (lf 8412634141899923931268) (lf 3227943) (lf 15301640288) (lf 8412634141899923931268)))) (node (node (node (lf 10000343173) (lf 12101532530700077006856) (lf 3408183) (lf 10000343173)) (node (lf 46732801122309) (lf 121510330785989) (lf 3252619) (lf 46732801122309)) (node (lf 1466531) (lf 13134568224772871192612) (lf 10603749406) (lf 1466531)) (node (lf 34638307680279) (lf 8523849851) (lf 15301640246) (lf 34638307680279))) (node (node (lf 11208351879) (lf 14027432133) (lf 3539273) (lf 11208351879)) (node (lf 118208171532423) (lf 118211594469526) (lf 3539327) (lf 118208171532423)) (node (lf 30239321546759) (lf 909419) (lf 1335363) (lf 30239321546759)) (node (lf 69823216672799) (lf 3195139) (lf 1015875) (lf 69823216672799))) (node (node (lf 110510650499205) (lf 16040714439) (lf 3539287) (lf 110510650499205)) (node (lf 120407194837147) (lf 121510733455517) (lf 426008) (lf 120407194837147)) (node (lf 1925295) (lf 69826572574799) (lf 1335420) (lf 1925295)) (node (lf 55530236715013) (lf 3408153) (lf 14227955796) (lf 55530236715013))) (node (node (lf 114358941221000) (lf 5839167571) (lf 3424613) (lf 114358941221000)) (node (lf 122056462254222) (lf 122610177982670) (lf 10469408796) (lf 122056462254222)) (node (lf 130853629116558) (lf 1007715) (lf 548916) (lf 130853629116558)) (node (lf 47833655336967) (lf 3457321) (lf 1015904) (lf 47833655336967))))) (node (node (node (node (lf 1204357) (lf 118210990497927) (lf 3244331) (lf 15301836900)) (node (lf 12013707411) (lf 14430150867) (lf 3211631) (lf 12013707411)) (node (lf 53328528777241) (lf 193520556818512) (lf 117658213859356) (lf 53328528777241)) (node (lf 3959857203) (lf 679987) (lf 15301640244) (lf 3959857203))) (node (node (lf 11074183301) (lf 114362699792520) (lf 3178813) (lf 11074183301)) (node (lf 1237015) (lf 120960574849172) (lf 3391869) (lf 1237015)) (node (lf 29139809902597) (lf 15235342503) (lf 125354929586206) (lf 29139809902597)) (node (lf 11437512784544503480342) (lf 208915598884972) (lf 1032246) (lf 11437512784544503480342))) (node (node (lf 7305658333200028598407) (lf 13758931085) (lf 3375445) (lf 7305658333200028598407)) (node (lf 18143619768341) (lf 6376087579) (lf 109960827043856) (lf 18143619768341)) (node (lf 22542605918217) (lf 1925347) (lf 14362001443) (lf 22542605918217)) (node (lf 680003) (lf 3326211) (lf 117661166649416) (lf 680003))) (node (node (lf 87420906365063) (lf 1712209) (lf 3375457) (lf 87420906365063)) (node (lf 10478020867438799912972) (lf 69825498701915) (lf 14362001432) (lf 10478020867438799912972)) (node (lf 11611185293) (lf 62129856946225) (lf 548904) (lf 11611185293)) (node (lf 117111747322053) (lf 3277083) (lf 14362083414) (lf 117111747322053)))) (node (node (node (lf 1597587) (lf 7896134315035445444742) (lf 3375413) (lf 1015915)) (node (lf 29138736029715) (lf 14430134419) (lf 3408241) (lf 29138736029715)) (node (lf 1335331) (lf 1859683) (lf 10469900316) (lf 1335331)) (node (lf 12550824083) (lf 1859795) (lf 1032244) (lf 12550824083))) (node (node (lf 2617319431) (lf 1679555) (lf 3227973) (lf 2617319431)) (node (lf 30238247673863) (lf 12618104422856248672278) (lf 3506557) (lf 30238247673863)) (node (lf 55528894275589) (lf 15973531814) (lf 327715) (lf 55528894275589)) (node (lf 68723570860085) (lf 208915598770236) (lf 14362001475) (lf 68723570860085))) (node (node (lf 22541666164741) (lf 7449747535) (lf 3490133) (lf 22541666164741)) (node (lf 1261025489527685128) (lf 16846135515) (lf 125353990062096) (lf 1261025489527685128)) (node (lf 10920940892388331913224) (lf 68727060930637) (lf 15302156388) (lf 10920940892388331913224)) (node (lf 1728707) (lf 3514795) (lf 15772221512) (lf 1728707))) (node (node (lf 113810124955783) (lf 53331750363153) (lf 3514795) (lf 113810124955783)) (node (lf 120956816408716) (lf 69825498701903) (lf 1925144) (lf 120956816408716)) (node (lf 3288719399) (lf 111225344864161882050265136) (lf 786472) (lf 3288719399)) (node (lf 125908377247941) (lf 3178789) (lf 14362214486) (lf 125908377247941)))) (node (node (node (lf 4630683653) (lf 12101424440460528091144) (lf 3506485) (lf 1015920)) (node (lf 29138736029701) (lf 186922681647124) (lf 3359091) (lf 29138736029701)) (node (lf 811043) (lf 13134568226422340206660) (lf 10603528222) (lf 811043)) (node (lf 1387141674136125460) (lf 8523800631) (lf 14227767350) (lf 1387141674136125460))) (node (node (lf 11208302727) (lf 1053962173398220994) (lf 3424585) (lf 11208302727)) (node (lf 47832447049751) (lf 122609976533143) (lf 3408255) (lf 47832447049751)) (node (lf 125355399856260) (lf 57731139051561) (lf 1335350) (lf 125355399856260)) (node (lf 34638576148511) (lf 14093884494345342271550) (lf 15302418532) (lf 34638576148511))) (node (node (lf 40134926016521) (lf 16040730831) (lf 3424599) (lf 40134926016521)) (node (lf 10404369013426501148690) (lf 14698569883) (lf 10603446296) (lf 10404369013426501148690)) (node (lf 1532077) (lf 130307497500845) (lf 917539) (lf 1532077)) (node (lf 55530505183301) (lf 3178773) (lf 117661971955796) (lf 55530505183301))) (node (node (lf 936828446616682632) (lf 114912724066449) (lf 3342691) (lf 936828446616682632)) (node (lf 52231030431767) (lf 105785658228184424664121374) (lf 86871887822876) (lf 52231030431767)) (node (lf 11745419407) (lf 974947) (lf 1015848) (lf 11745419407)) (node (lf 8412670172895966150788) (lf 3375401) (lf 876640) (lf 8412670172895966150788)))) (node (node (node (lf 11074084997) (lf 114912455614661) (lf 3424567) (lf 11074084997)) (node (lf 83417800140907063963435012) (lf 121510330671253) (lf 3449251) (lf 83417800140907063963435012)) (node (lf 1859747) (lf 13134568226422339960868) (lf 109961766567966) (lf 1859747)) (node (lf 34638307581975) (lf 8389615675) (lf 876598) (lf 34638307581975))) (node (node (lf 13355835527) (lf 14832771277) (lf 3195211) (lf 13355835527)) (node (lf 86871553228934) (lf 122060220711062) (lf 9663873040) (lf 86871553228934)) (node (lf 10846892702916925472774) (lf 876643) (lf 1597603) (lf 10846892702916925472774)) (node (lf 11732696719070832476190) (lf 3227907) (lf 1597564) (lf 11732696719070832476190))) (node (node (lf 109960357789828) (lf 13893165199) (lf 3440987) (lf 109960357789828)) (node (lf 120407194820755) (lf 121510330736797) (lf 442392) (lf 120407194820755)) (node (lf 1053944579064430754) (lf 13503521126143666798638) (lf 1032227) (lf 1053944579064430754)) (node (lf 55531042086981) (lf 3424537) (lf 15772319828) (lf 55531042086981))) (node (node (lf 1204243) (lf 6107603027) (lf 3457381) (lf 1204243)) (node (lf 122056462221454) (lf 122610177982622) (lf 10469425180) (lf 122056462221454)) (node (lf 62125695688745) (lf 1007699) (lf 13422362676) (lf 62125695688745)) (node (lf 12027628456416746422278) (lf 3506473) (lf 1032288) (lf 12027628456416746422278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7e1ef849f08d5 0xeca30ec0cb0612 0xe5c0de861f873a 0x188e13e82ae8c43) (w 0x18961d3837f0529 0x189e1bc837f0765 0xab2314c4a908f5 0xbb4156c2b306f2)) (q (w 0x61404c81968567 0x18b625a84528c57 0x106a317c2ad0866 0xbc43104631896a) (w 0x18d625484a68c67 0x18e61d3863788d2 0x54c0dd813b0341 0xf041f784070262))) (q (q (w 0xc1dc83bf0776 0xe040d143ef872e 0xf3c25c84230766 0x18ee22b845b079a) (w 0xdee1bd8387055d 0xa8c01480a10021 0x6140d1463d8542 0x190613e82968c7f)) (q (w 0xa92321c4b50965 0x18d4247464583da 0x65a323c36b074e 0x2b415946498126) (w 0x114c25a8446815b 0x192e25a84668567 0x19361e984970711 0x1122327c49f0825)))) (q (q (q (w 0x194e23486518952 0x35a32ac46f08d9 0xaf206bc2c90356 0x127c22541ab840a) (w 0x195e1bf83b08593 0xa9a213c4a1084d 0x12d4246465983ce 0xfae1e783ea891b)) (q (w 0x110a32dc4670615 0x54c115840b08ca 0x197e04380108cbb 0x10360a983c90819) (w 0x198616e82df046d 0x198e112823d044d 0x105a332c4a90821 0x1132333c44f08de))) (q (q (w 0xa64334c47f092a 0x81c15e466b8636 0x19b61a684ea840f 0xeca337c46f089d) (w 0x102c0a943a18742 0x123624684b28817 0x12ce1668243046d 0x642338c627055d)) (q (w 0x19ce08d814502b6 0x65c327c64f0955 0x19d604981b30756 0x175231ec6610c79) (w 0x19860c28675073a 0x165233bc49f0955 0x140c2e9857f0cc2 0x83c2e282870c7a))))) (q (q (q (q (w 0x11408d81cd0b9e 0x198616783928b9f 0xb7c0f380a3054d 0xa2414582370022) (w 0xb7c32c46798c7a 0xa9425982a28cb3 0x56c16983a48967 0x12cc15d467b82ba)) (q (w 0xd3419184ea8967 0x12a41fc467d8696 0x193c0ca467f8822 0xb5417e46818756) (w 0x1a0e07f80f904b6 0x13ac342c1eb0649 0xe4a343c1210252 0x6cc34046898746))) (q (q (w 0x1a2e1ce84f48d03 0x13740c286870d02 0x13d2340c4f309b6 0x1a0426f468785d6) (w 0x734101867909aa 0x13bc19380450236 0xa8c014865e8d03 0x46c1c982e10542)) (q (w 0x1a1c155465f81c2 0xeaa343c39908a6 0x1a1c1e984a50d16 0x197c13d84df09e6) (w 0x197e02281f9039a 0x137a343c1b309e5 0xf342098197030a 0xa8c1d5808d0956)))) (q (q (q (w 0xe341cd84f305c2 0xaa410782350cbe 0x1a1c0708045039a 0xa4041801081c3) (w 0xb4c15082a30576 0x12ca1c6c287059e 0x12ce339808b010e 0xa1c11b838d0726)) (q (w 0x73407084e70416 0x13bc19380450236 0x12ca070c4dd0d02 0x56c1d244b3850e) (w 0x12cc1c9865f828a 0x8b4118820f050e 0x11408d81cd01c2 0x38634084ef064e))) (q (q (w 0x52232fc11b0cbd 0xec433e83670242 0x129c1ff84bb074e 0x11a423684a9079e) (w 0x82c27382eb060e 0xd9e1ce84df072e 0x73410782870c79 0xd9a236c0450236)) (q (w 0x13cc278826d0672 0x138c193813909ea 0x1a0407084d508da 0x115a070c4db09de) (w 0x135625c8367893e 0x11ac33ec49f086d 0x107a340c30b0436 0x68420fc4b9093e)))))) (q (q (q (q (q (w 0x12741df46878766 0x19b6190866c8d17 0xc1a346c32109d5 0x5a41ac468f88ce) (w 0xfea348c321064a 0x1a4e24883fb893e 0x8ac001868b0881 0x1a5625283a68d17)) (q (w 0xeaa31cc639060d 0x106c0d246378c6e 0x7c4348469787a6 0x1a6e17582aa8d33) (w 0xd2c346469d872a 0xa541d381d303b2 0x114c1e98447094a 0xe54175839d0556))) (q (q (w 0x12a421a468d84fa 0x1a8610a869f8892 0x1394279868d09e9 0x1a36070832703f2) (w 0xf1a351c1850341 0xe0c18b43c78792 0xf2c224847b052a 0xe4c16c83a48793)) (q (w 0x3fc04482b50ce6 0xc1a15ac04501fa 0x18cc17884bb0caa 0xb6415a84d685b3) (w 0x56c0bb84df09ea 0x13cc27384ef064e 0x51434684f104da 0xec223dc0450236)))) (q (q (q (w 0x12e418383a706ca 0xf4c1e68467094a 0xe74155845308ae 0x13d4279839505d6) (w 0xd2c33644ef84fa 0x116e237845a8cdb 0x13bc27844238846 0x11ec271820509ce)) (q (w 0x11ee0fc80e109ca 0x19b427a839d074d 0x136c19c821503a6 0x129c19381f909e6) (w 0xf3421b84690796 0x13c4136830708d6 0x139a23dc47b05c6 0x11ec271820509de))) (q (q (w 0x7e407084e509e2 0x11ee04d829681c3 0xe5c17881bd0d0d 0x12ac1d344ef873a) (w 0xa5c225866d879a 0x16741a685a28ce7 0x1a36136830c8d0f 0x69231bc6370611)) (q (w 0x61415686a58846 0x1a9e1ca82eb0166 0xffc354c46f0875 0xf961e883e48d57) (w 0x1652356c2730615 0x9f40ec8599040a 0xa52357c2970536 0x25427e46b183b2))))) (q (q (q (q (w 0x1ad616484aa8d67 0xd2c0e983a70536 0xa5a35bc323064a 0x12ac22783ab06fe) (w 0x104c20b83cd079e 0x1abe357859c8d73 0x1aee1e083bf0005 0xe1c1e6844b052d)) (q (w 0x1ae41d581970956 0xa6c34f82168d7b 0x4a435b85e88d3f 0xacc34d46bf8242) (w 0x1a6e13e8395052e 0x11240cc8387052d 0xcdc10c46c18822 0x1b1602a80ce8d87))) (q (q (w 0x161a361c0590d85 0xe9a363c57f03b2 0xf4420046c98476 0x10961e884248803) (w 0x1b2e2c3834d0b15 0x1b3613683390435 0x6140cc46cf80b2 0xf4420c46d18132)) (q (w 0x112c343866c87a3 0x7241c4466d8d5e 0x9b434f46af838e 0x18142e580190d3f) (w 0x1abc0018015025e 0x54c20383c1077e 0x2bc054833b0222 0x6941d386d10376)))) (q (q (q (w 0x125c25584170342 0xf4c1e683cf0836 0xe5c223844b089e 0x1af40d781b1030a) (w 0x85200ac099073a 0xccc13683cb086a 0x1b1c1d3858b094e 0xa6a00cc57f0d96)) (q (w 0x6404c8139002a 0x193c3684015873a 0x15a41a68129074e 0x19b400a81d90ba2) (w 0x7e41ce80190132 0x11ac183401581c2 0x10dc15a83cd05c6 0x13bc10d85270033))) (q (q (w 0xce40ad817700b2 0x5142b8818504da 0x172c04c866d0c0a 0x7e400a85870c06) (w 0xc9c02281390236 0x560708205073a 0x13fc1e684130da1 0x9241d380f10956)) (q (w 0x8c19086910696 0x57409a802b004e 0x48408d814502aa 0x26435e86b70366) (w 0x6428c42b5873a 0x56c0bb82d90436 0x15ec136833900b2 0x16242c58563028a))))))) (q (q (q (q (q (q (w 0x7e400a82b50afe 0x38419380450236 0x4843604015840a 0x10d40e983cb064a) (w 0x26430c86cd0d3e 0x17542bc858f00b2 0xad604c86c08033 0x6216cc6b9032d)) (q (w 0x38419381f9002a 0x1a8414d4019840a 0x1824199826d03b2 0x26400a85d50c32) (w 0x6410280e103f2 0xefe20381528033 0x18121e0c37d062d 0x11041154407866e))) (q (q (w 0x110624a84928827 0x5600c80150b1d 0xf7200cc0dd05b5 0x17a16dc4110952) (w 0x2640cc444b803e 0x11ae24a8438889f 0x264359449387c2 0xf2c224829a892f)) (q (w 0xe5c05581a68893 0x19b609383ee834f 0xa34fc65107b9 0x69a1dcc3bb0772) (w 0x4a433641a7837a 0x2a405781610777 0x69431586d10372 0xf2c20d84110342)))) (q (q (q (w 0x614219843507a6 0x15dc2c680590d9a 0x8142e9813903f2 0x185c2de855b0c1e) (w 0x5430d85a5072e 0x1a6c30d401581c2 0x19b6316840e82c3 0x5821fec49507f9)) (q (w 0x3840fc858d0132 0xac20b0c0150be2 0x2cc0c286a18d4a 0xf4422746af8732) (w 0x1abc34d85a68d67 0xa5a35cc27d0132 0x109c24246c18d3e 0x93c1b2835f036a))) (q (q (w 0x5940d4833b02ea 0xeac1d3861f0762 0x119c25284b9060e 0x114c22b83d3079a) (w 0xbac34d869d012a 0x7e42c7839d072a 0x45422741b584fa 0x1ae40da43cd8222)) (q (w 0x6920dac13903f2 0xad405383cb083a 0x15b40bb86bf0d06 0x11409c811b028a) (w 0xe5c0c2839d0132 0x13bc29185f30b32 0x4e42f98599030a 0x38400a81b5064e))))) (q (q (q (q (w 0x5407081b50b06 0x9f434e401582c2 0x6d616d819882c3 0x2bc0dc81810775) (w 0x6840a6814b0152 0xf3c20d83ff034a 0x1b34219843b07a6 0x61402c8339072e)) (q (w 0x160c2e385f3056b 0x151c2f5856d0b32 0xa1c15d43bb8b5e 0x109e2338308879f) (w 0x10ee15883870349 0xac2227c1f10649 0x114c21d4457870e 0x33a21dc3990836))) (q (q (w 0x129c1d3448580b2 0x1792253c34d0796 0x4e40fc85970d4e 0x1a6e00a858101c2) (w 0x165a35cc34b074d 0x150c0fc85e5056a 0x1afe2e285dd0b56 0x1b4e09483370295)) (q (w 0x38409c86bf0bc1 0x1a6c2eb82050b02 0x1a6e00a856b002a 0x140428682b50a1d) (w 0x57431e84fb09f2 0x46c0fc81cd028a 0x185a0aec0450272 0x156c2de8577056a)))) (q (q (q (w 0x6140ae86750c1e 0x197a0aec13903f2 0xad62598393071a 0x46c0e6815d0b42) (w 0x12ca0aec287008a 0xe6c1ce83930c22 0x82c14385cf02ba 0xc9c02281cd040a)) (q (w 0x5634d801501c2 0x5762f886a70b49 0x46c0e68679041d 0x12ce2f6838d808a) (w 0xeea2e7c0d901d9 0x141c2f784b30406 0x1a6c0c286a70cea 0x38400a815d073a))) (q (q (w 0x15921ddc1f90272 0x74c13682150672 0x8b410186910b2a 0x12ce21985a103f2) (w 0x13fc1a581b30751 0x83c0f586790642 0x46c0e684a50966 0x168434d8327008a)) (q (w 0x1a0c12f863c8967 0xe1c053867509fe 0x1a74156851b04f6 0x7e40e68453015a) (w 0x166417585a1073a 0x12cc34383a688a7 0x46c22983d3094a 0x5741ce869b008a)))))) (q (q (q (q (q (w 0xeec0fc813901c2 0x561dd85a3002a 0xeaa0aec06300f1 0x11b21ddc1970702) (w 0x169a1c6c38d040a 0x9b42ea4453802a 0x17cc2348205061a 0xdfc20886af0796)) (q (w 0x24c0d98675032e 0xc321e5c18503f2 0x2cc136843b0c96 0x82c10185f30baa) (w 0x7e41e58513071a 0x185434d80e10272 0x85c06481988797 0x1a4419181d30242))) (q (q (w 0xe9c1a5834d0c12 0xf4c2078433094a 0x2cc136837f0876 0x80c2f985d50d5e) (w 0x144c1c6822d0416 0x185430c83cb020e 0x5422981850c36 0x384193813903f2)) (q (w 0x124c06740158d36 0x29c07f85188193 0x125422c82ad015a 0x162c17586cf0872) (w 0x160c2bf85630b1e 0x96c07081f9002a 0x85e101820b04be 0xa1c00a85890569)))) (q (q (q (w 0xc9c0e6811b041e 0x97e022869b042e 0x119c18482eb0b1d 0x10ec27e84b5020e) (w 0x160c2c480b3071a 0x7e409c80150af6 0x97c102821701c2 0x105c1dd40158d36)) (q (w 0x12d41fb40e1895e 0x37407642178836 0x97e1cc86a081db 0x13ba15ac34d074d) (w 0x6c41d44327830a 0x19ec1c9435186a2 0xd341ce8638871b 0xc8a1ddc2eb04da))) (q (q (w 0x17fa1e5c325048a 0x1ad414a43d3802a 0x8a600f82288823 0x66420dc3850631) (w 0x127c20c847d0873 0x106625884ab0856 0xdc2215c34d0d29 0xcb21b8c3b1091a)) (q (w 0x19dc23e443b8626 0x116614782bc88a7 0xace31182b3052d 0x1242236c25d06c5) (w 0xbd43104493893e 0x11f624f847c8967 0xdc224fc669062d 0x125423f4371873a))))) (q (q (q (q (w 0x10de249843688ff 0x188a249c0db0359 0x2dc17a84b309aa 0xe419644958732) (w 0x12ce138821c8073 0x134a1e3c3c70005 0x1ea26ac6190306 0x82411344ef80ce)) (q (w 0x12fc0c184f089fb 0x13240c185e0897f 0x31400580c08a37 0x31618983288183) (w 0x181a159c27d0565 0x6422c4c5d303b2 0xd241d2411d823a 0x83e0e6820e8323))) (q (q (w 0x7ca0fbc1cb03ed 0x72c0fa41f38396 0x51608d814483eb 0xd621a4c34506c5) (w 0x46409a43438686 0x46608c8136826b 0xd5209bc34508d9 0x44c0a043558676)) (q (w 0x4fe089813e8283 0x78a0f2c1c303c9 0x7140ff41e38386 0xd6619e836083ff) (w 0xc421afc33d06bd 0x4440984311867e 0xd861cb863a8263 0xa1b1c11107dd)))) (q (q (q (w 0xef400143a5878a 0xe1e18002877b 0x54a040c3d50101 0x10140a943c38806) (w 0x54e2048152878b 0x8aa1eac43f0455 0x111411543ef8886 0x100e23082ca8457)) (q (w 0xc42165c45f0595 0x11dc188440588e6 0xc4623a83108813 0xe2221fc4990711) (w 0x12d404043898936 0x10fe254843e8103 0x100a1f1c46f07c5 0x12841e1440388de))) (q (q (w 0xef625183bc8787 0xf521e2c4a30789 0x12741ec43d58946 0xfc624e83f087b3) (w 0x10ba1fac49d07e9 0x1274202442f893a 0xe2448002880b 0xfa20a9c48902a5)) (q (w 0x11941d243e988ca 0xfbe23283ee874b 0x42119c2330021 0x72c00841cf839e) (w 0x110e29d80108397 0x420e0c1c10021 0x74400841cd839a 0x8be117801083a3)))))))) (q (q (q (q (q (q (q (w 0x42222c5b70021 0x16fc008445f8b5a 0x11962e1801088c3 0x42236c5bb0021) (w 0x16cc008446f8b26 0x3e00782368023 0x8da239c53f046d 0x3411b40098012)) (q (w 0x8de2aa8472801b 0x702087c10f0885 0x47c0e841c18a7a 0x102608b840883a3) (w 0x1012188c1170621 0x153c2224405822e 0x11162a2845e8887 0x119222fc55d08c1))) (q (q (w 0x156423644618ac2 0x11b629b846e88cb 0x10e2008c54b0021 0x4a418f44398252) (w 0x11f420d819488df 0xea425884ab07a2 0x11ce0948335069a 0x11d625e84250345)) (q (w 0xab414281fd0d75 0x1a4c1b94477855e 0x60c02a8273029e 0x126623f83188913) (w 0x6541be849b882a 0xd34094833508e6 0xe9a239c4730702 0x18a431a831906fa)))) (q (q (q (w 0xa0413f868a893b 0x128e136821c8943 0x254068869f0535 0xb0617182c0812b) (w 0xb6635e838105b1 0xe82254c0a90d75 0x4f40d243a185ce 0x240068460896b)) (q (w 0x9d403e453b8c2a 0x14f6030805d0012 0x153229fc06300e5 0x151608881170632) (w 0xae2254c0af0951 0x68a2aac287040a 0xd3418b45598156 0x70c0e485b50b7a))) (q (q (w 0x6fc0a984288abb 0xd041d341538352 0x81e05e8206837f 0xa52214c39f0755) (w 0xc622c9c1c70386 0x5c40d045a1867e 0x68619d81be82e3 0x6fe08981110295)) (q (w 0xa5c14d81df0941 0x1640a545938b26 0xd0419e83b08b5b 0x16de18783188b67) (w 0x86a2d0c33b0b41 0x3422145bb84d2 0x6aa2dfc009001e 0x90c17045c3850e))))) (q (q (q (q (w 0xdd41da45ed854a 0x114c18b4375876e 0xede0dd840a876b 0x18ca307c35b0761) (w 0x69e0d38611883e 0xa8c152824303e9 0x18f60e982188c77 0x192e17782e707dd)) (q (w 0x197e17782e70825 0x14ee30a800f0a75 0x101a30ac2870545 0xf7c18544078672) (w 0xaf233bc0cf0cd3 0x19ee05e8679841a 0xc5a1e4c34d0791 0x3423246878c52))) (q (q (w 0xae2232c60d001e 0x89a100c20105f6 0x5e40a2468b80b6 0xa6a34ac32d0652) (w 0x8411146538ca6 0x7dc111469b844e 0x64616781908d3b 0xec2147c28f039d)) (q (w 0x2ac291469f873a 0x85e10b814a8d43 0xc5a353c2570691 0xae21a9c1d706a6) (w 0x6c03c46af83f2 0xf4c19546bd80f6 0x96c15b820e87a7 0xdc01c42b78086)))) (q (q (q (w 0xca400a832a8073 0xc8a35fc35b002b 0xc4c19046d58626 0x1b661ca861e8daf) (w 0x5236dc2870579 0xec41ad86dd8626 0x1b8623386430dbf 0xdaa371c2050445)) (q (w 0xe54159448d891a 0x1b9e31682b08dcb 0xe4a374c0b30561 0xa415146eb8626) (w 0x41c04a46ed8542 0x199e3338196812b 0x7b605181ed054d 0xa92377c1690269))) (q (q (w 0x81411246f183d6 0x1a7634d869c8de7 0x12020e0c0a30381 0x96c15e46f587a2) (w 0x6142ac46f78576 0x17b62f682a28ab3 0x198a37cc1030611 0x6f42ac46fb840a)) (q (w 0x71c0c283888ab3 0x1bf61ce83970392 0x1c0622d86ff8afa 0xaea381c3d10331) (w 0x1c1614382b90086 0xa6433786fd0b81 0x1bf60e181c70132 0xafc12a828d0019)))))) (q (q (q (q (q (w 0x1041138663057a 0x10415e428d806e 0x1c1e02c86808cc7 0x159a1abc3570269) (w 0x7142dc84e10d9e 0x1c2e1ad832e8e13 0x1bfc2de470d86ea 0x71438086e88dff)) (q (w 0xa8a380c399038e 0xa8a168c2d705a2 0x5ac1a142d78516 0x1c3e189832482d7) (w 0x16f42c8870109c1 0x1aa438447018b82 0x17042d885910dfe 0xcd42ae45a98b52))) (q (q (w 0x2840e0455d8b6a 0x1474103855d0de2 0x140425b82870c66 0x19d421f85ab08f2) (w 0xe740c286fd0c9a 0x13842b3857d072e 0x16440e481c70b82 0x16a438085af0b62)) (q (w 0x1a54146832c8383 0x7042de428d840a 0x1386189828c8383 0x88a0e0c1c10b71) (w 0x80c113422383d6 0xc9437783208a03 0x8c41804325871e 0x15760b381348a3b)))) (q (q (q (w 0x11122b3c37b0349 0x177c0068009001e 0xaec106828e888b 0xa7c0fb428f857e) (w 0x6ec32e40298052 0xac09a457d8372 0x183400484648b23 0x16a6043811c88cb)) (q (w 0x16ae16f82dd08c9 0x4c22d7c1b10755 0xe941f880b9096a 0xeba098c40b077e) (w 0x19940d8819502c6 0xcd418c41638c6a 0x16c6355821c87e3 0x151423f84ad074d))) (q (q (w 0xaba2dec54d069a 0xc6c2a645df8cae 0x18ce02a80d08c1b 0x24006800f021d) (w 0x195e05981a4821f 0xc1c05381f90581 0x195413d81a50d9e 0xffc21f86310d52)) (q (w 0x1640df83f907ee 0x45c08a81130672 0x9f421f41bf84da 0xec2160c117022a) (w 0x15121ffc39d05d6 0x83a2a2c54d069a 0x1b8418346a984ba 0x9b42af82eb0b7a))))) (q (q (q (q (w 0xb7c16e810e8dc3 0x74c306410f8aa6 0x45c08882a50de2 0x44408985ac8c1b) (w 0x152437085568b5b 0x1b7a306c60d0a82 0xccc2a6855f05d6 0x155a370c5490aae)) (q (w 0x14bc378854d066a 0x12f430686e10a82 0x6640d2808d084a 0x9ec26c85350166) (w 0x44408a8113087e 0x19942a18531022e 0xe742af41178c52 0x14d208bc1170c1b))) (q (q (w 0x107408a81130cae 0x16f208bc4d9022e 0xffc36f830706d2 0x12dc234839d05d6) (w 0xb021b4c5490abe 0x155c08b83690c1a 0x14c41e684d8822f 0x45e08b855a8583)) (q (w 0x45e08b83950abd 0xda60e9808d0549 0x9b402c85b10b59 0x43c10085410672) (w 0x13e415282a303a6 0x66428a8675011a 0x15242af8327073a 0x45408985350ab6)))) (q (q (q (w 0x151c14385570222 0x1bca087c531022e 0x15042ad854503d6 0x44c0a585ad0092) (w 0x45c2a385570222 0x43c20a847f07fa 0x15342708540821f 0x154c08783350672)) (q (w 0x14bc2ab81170a8e 0x10bc32f410f89b2 0xa6c36f81bf03c6 0x136429a8099072e) (w 0xe9c1a6834f0a9a 0x157c2ad8549073a 0x151c2a885390002 0x43c2a18557022e))) (q (q (w 0x19bc20786430a62 0x14bc1e884b1082e 0x43c16085428003 0x72418840018002) (w 0x4460e48404821f 0x5aa089c1c90811 0x90c01441158496 0x45e1cc86e88053)) (q (w 0x177a0b5c3990acd 0x8d418141bf872a 0xe541ff41c985fe 0xb06041845883c7) (w 0x5d40d48111077d 0xe9c36c83b102ca 0x18d421f84bb0342 0x2d4311845508b6))))))) (q (q (q (q (q (q (w 0x413e8397031a 0x5d40d483be8223 0xe9c36c83b102ca 0x116c31a84bb0342) (w 0x7f405c82b108aa 0x7041eb83d90772 0xeda0c6c001072e 0xe9c36c81650352)) (q (w 0x116c31a84bb0342 0xefa17fc00108aa 0x12942d983a702ca 0x6ec21f864d096e) (w 0x41cb819d0352 0x27c07184028607 0x10fc0d081930456 0xecc25b84bb0c6a))) (q (q (w 0xaac0fd81130606 0x1aec1d283c705fe 0xe5c0e080b90166 0x34a04fc001031a) (w 0xd741f782cb01c6 0x6ec1e1848306aa 0x1b641d881650352 0x12ec1f481a1074e)) (q (w 0x116c1b382ff0c6a 0x44404f862308aa 0x125413e83970382 0x40ea81db03b2) (w 0xf1c089864c813f 0x1b640fe80b5033a 0x18b432182ab055e 0x34e00083970382)))) (q (q (q (w 0x111c1d5809f052d 0x7640ed80d3094a 0xd341af409f84fa 0xe24206848b0226) (w 0x6740d481bb02ca 0x16cc1d383ab03f6 0xaac15786d90762 0x19bc3168643095e)) (q (w 0xe5c04f8295088e 0x66204fc00104fa 0x18b40b540d3825e 0x1bd418d40e38c62) (w 0x2cc06641118332 0x59630185be8227 0xd34346849d08d1 0xf5423182f682d7))) (q (q (w 0xbc417685f2831b 0x148c175852c8327 0x42427b41938326 0x41426041098986) (w 0xc1a080c1090202 0x18a421c4105858a 0x67621881fe8213 0xa0d4c0010771)) (q (w 0x41de40038002 0xb1600084a083ff 0x1aea165c001078d 0x41d242ed8002) (w 0xbfe000840a85ef 0xefa181c0010819 0x41e243118002 0xd560008476864f))))) (q (q (q (q (w 0x19721c4c0010b25 0x40a943a58002 0xece00084a882a7 0x4c21dbc0010af9) (w 0xbdc17f40018002 0x17a4094856c8263 0x2400680108773 0x8aa1dec5f9001e)) (q (w 0x7ec10a422b8596 0x4a40cc421584d2 0xf0e0498504877f 0x6b21e2c1d50455) (w 0x68a0d6c38b0722 0xe460c283990166 0xcc21e3c693029d 0xbac04f43cd828a))) (q (q (w 0x264066409f873a 0xf5e328829487ab 0xab21ecc0b301c5 0xb2c0ce42ad8166) (w 0xc8c2c88320833b 0x2d605a82ae8597 0x198a1f7c059029d 0xc0c24543ff808a)) (q (w 0xd1400a85f88807 0x7e43674345868e 0x9b41758306868f 0xdee1bd8474880b) (w 0x1ad4358440986c2 0xbac156440b874e 0x61e0c38194855b 0x4ae09581e10635)))) (q (q (q (w 0xbb20f0c0590439 0xea2206c311027a 0xfca218c39f035e 0x33209fc13f064e) (w 0x502025c04b0162 0x2c60a5814f02de 0x182a02ac055029d 0xcfc326414186d6)) (q (w 0x48c1b143278682 0xc4219fc129030a 0x61a1b1c18102fe 0x8c2ae4187835e) (w 0x57e1a2815e87e7 0x1a4221cc3450d31 0xd14004443f868a 0x361a2800c8013))) (q (q (w 0x14f2007c345001d 0xd141464459868a 0xd161a284e0851b 0xdca0c5c18b0c99) (w 0x5fe1b5835902fe 0x6320c5c39f0315 0x6361db83a5036e 0xede004800f08d9)) (q (w 0x137a231c00f08bd 0x65223ac57b0132 0x3423143818702 0xe041d544638012) (w 0x161c04c84ea88ef 0xc7e1a6831e8907 0xeda24ac0db02bd 0x76c1e243b7801a)))))) (q (q (q (q (q (w 0xf1609b832a83b7 0xa521e0c3c10569 0xc4c21f449f893e 0x10fe0f9843e8943) (w 0x33224fc1d9093d 0x12be1f184a98092 0x32a115c1fd0455 0xf5c25b44c185b6)) (q (w 0x13660b9815287af 0xe740f183650ce5 0x190c234830704fa 0x9f414b84470ca2) (w 0x7e4385436585d6 0x13de107833089c3 0xcfa27cc60f0029 0x1a94157433f824e))) (q (q (w 0x12ce02b84b28a2b 0x1b12297c6a90d29 0x42c31945318216 0x53c1fa83628a6b) (w 0x70c0ed40b18162 0xe2c1cd84f88387 0xf4419f819883b7 0xb6e16d80cc867f)) (q (w 0xe6e05c813d0a29 0xc1a1fac0410659 0xf1419644f988d2 0x14d61f28534878b) (w 0x352270c13909c1 0x1aac25140d5858e 0x6560918194858f 0x1c4036817b09ed)))) (q (q (q (w 0x1c60e382c480db 0x12ca0cec1c50339 0x5dc03642c58672 0x5de1cc851480db) (w 0x5aa1cdc3990735 0xe64000416b8666 0x44e02c81128003 0x67214cc1d90531)) (q (w 0x100c1ac419d86ba 0x3c00481d08807 0x199408444b3801a 0x13de0fc863c8213) (w 0xc2e18583df0195 0x113c1efc027054d 0xa0c1d2451583e2 0x14f618986848a73))) (q (q (w 0xab407184e1037d 0x6fe05085ce81c7 0xfe021803f0d05 0x2cc316864301c5) (w 0x125407e40e385d6 0x125612b825502fa 0x8dc006800f0395 0x8aa11bc1f103de)) (q (w 0x8ae10e821b03ae 0x609481230001 0x172a213c2eb084d 0x101e20385d1066a) (w 0x782270c3950ce1 0x61400041e18672 0x14f427540018382 0x2d22a0c1210252))))) (q (q (q (q (w 0x4ec35140b5850a 0x19c03a45438376 0x8f412b800c80eb 0x2e605c84b48a8b) (w 0x24c08384c1077d 0x326064821a896b 0x89a260c1d308dd 0x6d40894547806e)) (q (w 0xd841bd84e0836b 0xaaa05bc1bd016e 0x128a0e2c1c5038e 0xd7a029c05303ba) (w 0xdfc31383b102ea 0x9dc13a853a82eb 0xcec19e8140838f 0x90411e83208283))) (q (q (w 0x60c02a423d84f2 0x2de17a80b680ab 0xaae19981d90791 0x506305826d0281) (w 0x76408883870cd5 0x32a1afc129066e 0x18da079c0f301ee 0x1b5a07bc1070366)) (q (w 0x4ec206436183d6 0xdec1d981a486f7 0xe1e0c2808f012e 0xcac19480450289) (w 0x65c32783ac808b 0x15620a2c1b30136 0x199c23d43ad872e 0x5bc0a7409b8136)))) (q (q (q (w 0x53e09480590da6 0xdd20b7c38f0571 0x6521aec2ef06ba 0x73c15c41958362) (w 0x6cc23941cf839a 0xd7c1c1829886eb 0xc1c17182b88533 0xb8c35743b183f2)) (q (w 0x9b415584f88793 0x103632983068557 0x189214cc0990531 0xf120eac1d5069e) (w 0x46e0ac811f0236 0x12620acc3770631 0x106c069437786fa 0x34e09786650c52))) (q (q (w 0x4c2097c66d022d 0xd22098c097011e 0xf16196832902f2 0x46c11981cd03a2) (w 0xf5602c83d483a3 0xa5c33983770899 0x6c4096838086ef 0xdf424f412d86a2)) (q (w 0xe061d3835186fe 0x7420ffc08f03fd 0x16c03a441b8012 0x9f4097862a80eb) (w 0x11ee101869c825f 0x11de332863508ed 0x186204dc1b30135 0x16433b44998672))))))))) (q (q (q (q (q (q (q (q (w 0x13860f58118893f 0xd2c1a683610c11 0xf4425883af0c32 0x66e04981b30336) (w 0x464244845909a5 0x48418a8335069a 0x7ac25043618af2 0x17fc30c83610c12)) (q (w 0x144c16e82df09ea 0x186c27a81210336 0xd861d886cc8337 0xb9421d822b0c11) (w 0x23c04b81f903f6 0x44c36683070272 0xf7421a8469034a 0x1642e08613083a))) (q (q (w 0xce40598399030a 0x85c0d2422b84da 0x6bc047809706f6 0x199423b81630332) (w 0x186c30c83390456 0x170430983990166 0x13d42ea80590242 0x52a10bc1850af2)) (q (w 0xa941bd81d3058e 0x6bc046808f012e 0x199423b81630332 0x58e19c818500b2) (w 0x58c21a846906c1 0x186c143805904da 0x17cc30c85c10c26 0x66c2ea85a7042e)))) (q (q (q (w 0x17fc27a85790242 0x128c381843c82c7 0x1854150808d03a6 0xce402c8121050e) (w 0x6d60c281b48337 0x144c2c8816701e1 0x6d40468093054e 0x4840c2819b0be6)) (q (w 0x13d42bc85ff02c6 0x1bb427041678b4e 0xac1ef419b8542 0x66c0f58324842f) (w 0x186208cc2170232 0x58c08c85d502ce 0x1f412c80728233 0x58e14382a480e7))) (q (q (w 0x59e05d80bd08c1 0xa1c01580270549 0x66e12486d6804f 0x4662f281190b1d) (w 0xaf4166825b046d 0xae210bc287051e 0xafa115c32904c2 0x1a52124c25d04c2)) (q (w 0x1cc00442a787ea 0x22039c2df05ba 0x3aa004c2df05ba 0xdea044c0830112) (w 0x8e40f242c7835e 0xb9608387068473 0x312192c2dd0545 0xb82062c31307a6))))) (q (q (q (q (w 0x161a170c22d046a 0x95c23d42238446 0xd8619483c5045a 0xec62c38313089d) (w 0x1a1a1a8c3510815 0xdac323848f06fa 0x2ec0e743d3869a 0x29205ec28f017a)) (q (w 0x1b7c2c341cf800a 0x18d4321828f856a 0x10141efc46908ce 0xfd61ca858d073a) (w 0xf7e2c6839d07bd 0x88a202c2eb0dc9 0xf7c1838267056a 0x19a2111c58d073a))) (q (q (w 0x9ce085853104e6 0xab42c081f90445 0x2cc17583970c46 0x116c25d828e8447) (w 0xbac1cb858d073a 0x162c07184a50446 0x88e26e857b0b1e 0x163c17583f50b15)) (q (w 0x15fa111c2230afe 0xc3c146428f868a 0x9b423e857f062e 0xd3415a86390956) (w 0x16342b1839d066a 0x9b4371857e862f 0xc5c31c81d304ce 0x16341ce858b069a)))) (q (q (q (w 0xc5e11185830b1e 0xf7c183826d051d 0xe5c18b85870b16 0x88c2c1858f0af6) (w 0xc5436583a6851f 0xc1410d43178b1a 0x12ac1f2867d090a 0x16419b83170962)) (q (w 0x29c2bf81f90762 0xf3c2aa80270572 0xb2a182c2e3050e 0xce432381550696) (w 0xd6c12e834904da 0x1b742c5857f0d2a 0x2f400283450626 0x14cc178851905c6))) (q (q (w 0x158c1118583051e 0xec62c6858f073a 0x8142bf86c70d85 0x15fa1efc58703f2) (w 0x9ec1c786b1051a 0xb2433e83df0572 0xec42c383170956 0xb8c05e83050b02)) (q (w 0xa3c29982f10a32 0xe742b182230b06 0x88e26e858d0b1e 0x9ee1ca84090c3d) (w 0xa3e19c818106e5 0xc1617580b304f5 0x161218bc3830769 0xb4c1c942238446)))))) (q (q (q (q (q (w 0x21e04180870576 0xb3c10b808b0725 0xa1c04382a3054a 0xdec0d240878626) (w 0xb3e14382b8842f 0x1ab2169c22d0a39 0x9a418343b18216 0x20c0e6426985de)) (q (w 0xbbe1678705079e 0x62178c2f10df1 0x2c0e7401985ba 0x1bb41778614839f) (w 0x25c0ff43b5850e 0x1d613b807483ff 0x1a2213bc2910cc1 0x8dc19043df8522))) (q (q (w 0xa8416e81ce87eb 0x1c3a0e7c289054a 0xc4c11b83f506ae 0x92c12386d6846f) (w 0x2d61cc80b4848f 0x2e200cc2890031 0xe5405b40b98732 0x8ae105822a816f)) (q (w 0xd52029c33700a5 0xde40ba41c5838a 0x92e12c849482eb 0x96627980990b19) (w 0xc720cbc185032d 0xe7415a431d869a 0x5260b8814886ab 0x1d20b8c1b30c91)))) (q (q (q (w 0x28416b407580ca 0x9440b9818c85af 0x45c1c881a5055e 0xe640c286310c5a) (w 0x9f4360418d8166 0x19bc1c443578132 0x1b4421d84170b96 0x4e40a381f904a2)) (q (w 0x18b40d28117055e 0x6141cc827d0c62 0xd5c066804f0096 0x12e04c80b30b9a) (w 0x2640258447052d 0x8e410c404b84fa 0xe1435941178436 0x4a414c835f08a2))) (q (q (w 0x48429e421b8132 0x83c02186828473 0x1b609b825d00da 0x1a541168005087d) (w 0x1b42107c313078a 0xf941e880cd028e 0x976311817708ba 0xbac27982590166)) (q (w 0xe642bb85fd04fa 0x97212cc58d030a 0xe6413e80b30132 0x96430d425d830a) (w 0xa040e142598b4a 0xa0614d829704fe 0xa6628185c30a09 0xe0c1a9812b00e1))))) (q (q (q (q (w 0x8243454071866e 0xd4e0fd85ba8257 0x18c431684570345 0x13dc38743578732) (w 0xfbc09c81210876 0x16433e83fb029a 0xa1c177863a86bf 0xd7e1af849085df)) (q (w 0x4ec21284010291 0xd6c0f186088293 0xbec17c816486f3 0x3b616e80ec870b) (w 0xe260d6815b0799 0x3e41c480410661 0x5da06dc0db035a 0x6142d7826b0a72))) (q (q (w 0x6e418382230c0a 0xf6413d84a508ce 0x29c30384eb073a 0x110c06c859d01f2) (w 0x1ec0be8139006e 0x17a406d815f02da 0x95412d86090bea 0x1804171838504c2)) (q (w 0x1ac12680610b6a 0x18c03280ed02ca 0x92c03d40db8a9e 0x5de22180350082) (w 0x36c07e80ff01b2 0x153c076816500d6 0x36e030806500c6 0x69406681470331)))) (q (q (q (w 0x15c421283e507a2 0xe5c3038379097a 0x17a430485f5030a 0x6b41984147870a) (w 0x153c0a3817d02be 0x1040218063011a 0x29c111859d09d6 0x110c03380fd01f2)) (q (w 0x36c07480610142 0x120c159404380ca 0x17a42ce83990166 0x176c1718065070a) (w 0x592021c4eb0086 0x3fc06e80d902ee 0x10c030806501fa 0x124a021c54f00c6))) (q (q (w 0x57c22183a3031e 0x1ac034806702ca 0x194031854f0086 0x1b8c02f404380c2) (w 0x59411f807d05fa 0x3e4166802900d6 0x22407780eb01f6 0xa6021800b01b2)) (q (w 0x10e2f882590bc5 0xefc0cc82390c09 0x5d202fc1850aea 0x11941cd84bd049a) (w 0x3b432c82ed084a 0x23c04b83870916 0x17c1888303011a 0x6e4071840f032a))))))) (q (q (q (q (q (q (w 0x9ec29485e10376 0xbac05b80b304ba 0xe5c2ba85b90c16 0xe740c286750a1e) (w 0x1bb40df81d080bf 0xa1c10082070b56 0xefc0c3813080c3 0x4ec1a286050252)) (q (w 0x6542dc860b027a 0x18e2ba85a3030a 0x2641df83450c09 0x69c29480610bc2) (w 0x19d4287857500c6 0x17c2f7839d030a 0x93c18340638b46 0xbfc1d2864b0d3e))) (q (q (w 0xa5c0d786c904fe 0x26416c829b0b5e 0x150c29480610bc2 0x19bc32a84b1075a) (w 0x105c1e886310c86 0x17c2f78063081e 0x6141cb86750a1e 0xe742dc860b0b46)) (q (w 0x17e2ba86170c32 0x13c2030c0a30c89 0x88c2e885fb00be 0x18e04c82d880bf) (w 0xabc19380f309b1 0xe440d88405034a 0x6140cb80b30732 0xf441f2842504fa)))) (q (q (q (w 0x1904223862d08a2 0x10641d340658132 0x1ae30883ac80d3 0x15b42b280650ad5) (w 0x107c31040898ade 0x98c07c40d9875a 0x125c1e140db81f6 0x7bc1a140dd8446)) (q (w 0x3a6189870f0646 0x9940ae40eb826a 0x3b60aa86a70692 0x131407686b90595) (w 0x13fc31a86550762 0x78c07b84b70976 0x168c2d3839d05d6 0x541ad85a50446))) (q (q (w 0x16642cd84df0626 0x834153867881df 0x21c11b83b681e7 0x3cc115853708da) (w 0x113a07bc313050e 0x9e18980f7004e 0xd0c0aa83490089 0x82c3878323048a)) (q (w 0x3bc18980050d2a 0x3bc105834881ef 0x3ee18980050d2a 0x60c02b83c706d9) (w 0x3ec0bd8077098a 0x8c00f812106b6 0x15942d183390696 0x90407783450b2a))))) (q (q (q (q (w 0xc4c09982cb0686 0x542cd402381ee 0x8e189802300af 0x4d202bc31300ad) (w 0x4dc35b80f782aa 0x169c1078475073a 0x165c1a285a50626 0x15c01180ef004e)) (q (w 0x7cc11683488047 0xc84165802b02aa 0xae1ef800e804f 0x145421c81f10335) (w 0xd0c16540578626 0x3ee12b827881df 0x10d2098c3d703c5 0x4ce0fc82190892))) (q (q (w 0x5761a6833306a1 0x25c06984350945 0x146199805103ba 0x1b3a069c1290939) (w 0x10d436980b10066 0x4a402c833507f2 0x166c23981af093a 0xcd42cf82230252)) (q (w 0x16742d1834d0aca 0xb5c0e840338046 0x16dc34a415f83da 0xedc255820308fa) (w 0x57c16f82dd056a 0x16741a68565066a 0x23c1df41658046 0x120417683d10312)))) (q (q (q (w 0x74c1b9846f06c6 0x2c41128267009e 0xb4104805b0256 0x13fc1fc848f02ca) (w 0x6cc0d780d3098a 0x70409484730912 0xd342b283350b3e 0x168c2bd80230b3a)) (q (w 0x169a019c0330b2a 0x16942cd8033073a 0x106415a403389be 0x169c1a680b1873a) (w 0x88c23a81290b4a 0x16742d18565066a 0x8e01985970046 0xb8c33e8347059d))) (q (q (w 0x9b41aa86390956 0x78a019c39d069a 0xb8c3404165891a 0x5d615e82bb03f2) (w 0x29c24f83c90191 0xdda064c05902ea 0xd340bac06906fe 0x6720bbc3350132)) (q (w 0x5840f186230062 0x1152018c2eb072a 0xe3c0d54161893a 0x175410d84f482fb) (w 0x1c20c3c5790c12 0x11ac23f821d009a 0x1bb2026c1d9066e 0x19412c40098012)))))) (q (q (q (q (q (w 0x1a9c113407189ea 0x10ec34a8179006e 0x1c42ff40378626 0x1c601182230be6) (w 0x1a520bcc315030d 0x91421f80050266 0x484387832303a6 0xa4c04c80590da2)) (q (w 0x182418980230baa 0x175427a849902f2 0x134c138836e8267 0x4d400f807709aa) (w 0xd2c12282410e1e 0x5ec07782cb048e 0x83c09b833902aa 0x4cc20a84410c32))) (q (q (w 0x182418980c506b6 0x15e42ea829302f2 0xcd424d401f8446 0x17c368861b069a) (w 0x15e430482230252 0x8c146830f09ea 0xd14038801f0422 0xc7a00fc071003e)) (q (w 0x17c23f861b066a 0x61409483bf082a 0xa8c11181d3011a 0x14ea038c28b0542) (w 0xb7416f81c70a02 0x12240d984d30a26 0xcd423985ff0252 0x13d430d8223069a)))) (q (q (q (w 0x14f4304821100be 0x15e400f85e50232 0x18242bc807100ef 0x179410881190a7a) (w 0x442038c023003e 0x25c0e9806906fa 0x52c050837b054a 0x6bc0d983f90a26)) (q (w 0xcd4239849d0362 0x17c27a861b069a 0x12411181850252 0x70403f828b00e2) (w 0x182410886130046 0x7c2f281190a7a 0x16c23040718af2 0x234088405d80ba))) (q (q (w 0xf14144830f0546 0x89413a81c703a6 0x1dc0af82090256 0x6cc269851300ba) (w 0x11cc0c281290912 0x88c1a683350bfe 0x8c02f84f50c36 0x46429e86090422)) (q (w 0x1c42bc801f0bca 0xc0c245817e80bb 0x10d42478149042a 0x34c0d881af0902) (w 0x4a41a68473063e 0x61413683390732 0xdac21b81e080e3 0xc8c1ad84f50696))))) (q (q (q (q (w 0x1c43048313018a 0x46430980230c36 0x17541368339003e 0x186411185ff00ba) (w 0xc7a038c57903a6 0x1de09483bf0dea 0x3a411581550691 0xa1c08c8313018a)) (q (w 0x13d203fc01f0bca 0xb5c0fc851305ca 0x19ec0b38461057a 0xce403f81f505a6) (w 0x18642ff826d0af2 0xa1c1da86ed05c6 0x17942b080710be6 0x1c602e85d5003e))) (q (q (w 0xd3431486350781 0x1a54005811c80ff 0x55c09b81910dd6 0x314191834302aa) (w 0x9e403e40c58626 0xdcc26a807305c2 0x1fc1a6826d091e 0x9430d85790bfe)) (q (w 0x182431d83330042 0xa740e9805d0baa 0x90c00f85e5053e 0x464062861900e2) (w 0x90c00f85e5053a 0xa1c150402180e2 0x14b4081861c804b 0xa1c33c867b014e)))) (q (q (q (w 0x13d42ff82e3011a 0x7c2f2802102c6 0x11c41e8817080e3 0x61408383090c36) (w 0x118405082230a26 0xbbc17185ff00e2 0x1c3c02e85610046 0x840b184f50232)) (q (w 0x382038c01f0bca 0x186c18481b30caa 0xf3c17185ff020e 0x61425a857880e7) (w 0x29c08c870f0c12 0x28c289802300e6 0x23427a80710446 0x7c2f2802102c6))) (q (q (w 0x23c10b40718bfe 0x6c40d781b5083a 0x11cc094805101a6 0xccc1a68223030a) (w 0x2cc30d86190af2 0x1c3c30486130382 0xe6400f81190042 0x1c42f985ff0046)) (q (w 0x7e27a805d0baa 0x8941978545044d 0xa5400b80308043 0x18b432182c9016a) (w 0xd9413e84a50956 0xc5a00bc09f05d6 0x7641a683550666 0x1b54275403182ba)))))))) (q (q (q (q (q (q (q (w 0xd5202ec34b069a 0x4dc01b407188a6 0xb1a01bc313008a 0x12b2022c1c10362) (w 0xf4c1c08253009a 0xd340ec82ab02ba 0x7a026c26d0672 0xeec00f4073813e)) (q (w 0x27e00b835480ff 0x7bc26b80fb09dd 0xd2c25f86d7016e 0xe64175816506e2) (w 0x1b74297803906b6 0xc4c01182110552 0x13a426d833904da 0x28e27984f1003e))) (q (q (w 0xc641b5830f0d7d 0x107421086290882 0x13cc03f84f0818b 0x13a427280a309d6) (w 0x28c03984f28147 0x58a039c4e90046 0x12ac046847d0982 0xd341ce835500d2)) (q (w 0x88c00f80a38252 0x139c276804d09ca 0x13c419c84e900e6 0xbec167404d89b6) (w 0x13427940e18416 0x3a60aa80ea809b 0x554143822b0691 0xd2c02e82cb004e)))) (q (q (q (w 0x84400f839d0c8e 0xce4136807309ce 0x1b741ad831309b6 0x13a4278804d09d6) (w 0x274022404d89e6 0xd34034405d8122 0x13ac11183350252 0x17c27184db068a)) (q (w 0x13cc00f839d009a 0x1a41b284e680d3 0x13a4026805f09e6 0x74c0984069803e) (w 0xd2c36e86d706b6 0x5c04f83a709d6 0x13402f802304fa 0x13a4279801f073a))) (q (q (w 0x10ac02e8696802f 0x88c23980a7030a 0x814275838f057a 0x5c2738345051a) (w 0x138c26d84ed00d2 0x8c1cb804d00be 0x5e279801f073a 0xd1427583350145)) (q (w 0x7c02f84f309b6 0x138c00b84e50446 0x1c418c405d809a 0x78c1ad8015061e) (w 0xcd41a680d3096e 0x1b5c0b480ea80d3 0x13ac0f5853d00ae 0x150402e84e700d2))))) (q (q (q (q (w 0x7c00b84e50446 0x134271805f09e6 0xc9200bc4e909b6 0xa40e8404d8512) (w 0x17601c84fc8053 0x1e2038c17d0519 0x1a82039c34902f6 0xe411240798166)) (q (w 0x1c42f340918412 0x109a04ec0a70166 0x274011409f81c6 0x104010409d802e) (w 0x3420d4021806a 0xa9c15f400d801e 0x15d419985708147 0xa9c12440fb880e))) (q (q (w 0x5bc05141118416 0x46618983ca8147 0x4ae0ef84110569 0x4c6196806d0655) (w 0x4960c0812507dd 0xce40928693051d 0x7ec3178352824b 0x86c2b7413385d2)) (q (w 0x181410d857482af 0xefc06381a482bb 0xfe41fb86650c62 0x58e02c81850da6) (w 0x78417681d70825 0x11ac1d0835d00a6 0xefc20784150c86 0x70405480c7033e)))) (q (q (q (w 0xe5c0b1826d030a 0x31e16d83be80a7 0x9b42b880fb0191 0x17220b2c6050b96) (w 0x4d20abc5f502ae 0x7a408c82410452 0xdc0aa80ef0596 0x63c01540378626)) (q (w 0x1424046804c8057 0x11cc19a81b300ee 0x6142fe856f0bea 0x132077c0230446) (w 0xab4291404d8142 0x12e42128367075a 0xe4c0c981db097a 0x20c2d4808501f2))) (q (q (w 0x7c1cb8223002e 0x36429141358046 0x4040c9809f0be2 0xa8c16882cd01fa) (w 0x5ec03d804d026a 0x7c0778015026e 0x81410f822100be 0x74c0fb83c503f2)) (q (w 0x84400b80230446 0xa440158007006e 0x16a413b404d801e 0x1ee14882a1054a) (w 0x364321842b0a4d 0xe741cb81930d3e 0x3f4045838c8203 0x5ec08080df0d06)))))) (q (q (q (q (q (w 0x8c00a835b0692 0x7c1488223002e 0x1b9c215408b8086 0x179c04e85f504fa) (w 0xe5c1ce808b0bb2 0xa3400f81f90086 0x13403d805f06c2 0x844011800f0056)) (q (w 0x4ac0c6402b806e 0x6c40e0827d0856 0xa24030404d88e6 0x6cc284804d0bb2) (w 0x15bc2fa839d08e6 0x88c2fe85e70bee 0xb0c01b80170046 0xa2433086ec80f7))) (q (q (w 0x22c08080428117 0x56c0bd811d0d06 0x1ec00a835b0692 0x7c10481cd0186) (w 0x46c00683c5051a 0x88c00b802300be 0x3601580370422 0xca412b805d0d29)) (q (w 0x4fa006c00d0406 0x3341df8173005e 0x10941f283d10c7e 0x97c0d881af08ba) (w 0x26413e812f0562 0x17d42ec83990166 0x560c285e70bee 0x2cc1cc81610561)))) (q (q (q (w 0xae0948335069a 0xd5c05680e302a5 0x120423c81490c5a 0x6c401583830632) (w 0x61419a812908e6 0x2241a680b30732 0x1942ee85db00be 0x81402180150422)) (q (w 0x5c111803703f2 0xcd40ba40158046 0x7c19a80b08057 0x17c04483b9069a) (w 0x88c2eb85e90132 0xfc2017c043002e 0x176c23c8129069a 0x97202ec06501c6))) (q (q (w 0x17d42ec804d05e6 0x7c1ce805d0bee 0x5c011822300be 0x22400b404d8422) (w 0xc3c02680430446 0x84401b802f0086 0x7c06c8524805f 0x8c2fe83bd05f2)) (q (w 0x1361718223002e 0xbe400f80d90a41 0x5c01185e3088a 0x89202ec2e30446) (w 0x11c40e983e50952 0x264032c307081a 0x99c12a804d00ba 0xae434e80a705c6))))) (q (q (q (q (w 0x88c01782050356 0x341c78037002e 0xffc25e870c809b 0x6f404181cb084a) (w 0x185401286ed075a 0xbe4166801f0a56 0xb8c11180170046 0xcd40a5405d8572)) (q (w 0x15dc1fe805f0252 0xeb409c80490842 0x7c295832f044e 0x118c100826104aa) (w 0x8c111860700ba 0xae40d58211002e 0x129c02f4049840a 0x4e429381a5083a))) (q (q (w 0xcbc1cb839d01b2 0x6141008261003e 0x84400b80230446 0xae417181ab014e) (w 0xcd403b405d840a 0x74c293805f0a2e 0x185401280d9011a 0x12cc17c82cd003e)) (q (w 0xae4171804900ba 0x8c1118185040a 0xe3c08f8211002e 0x10c42b9813e8093) (w 0xd340d2812d077e 0x51c21283d10c6a 0x5b402f84bd096e 0xd6c35383970d3e)))) (q (q (q (w 0x104113832f003e 0x61405380c1006a 0xdc02482110046 0x2341718209005a) (w 0xe3c25982cd0546 0x88c00b800d009a 0xd240bd80f8805b 0x3e2020c209065e)) (q (w 0xb40e48041007a 0xdc026804905aa 0x17ba016c00d0966 0x145a020c5e9063a) (w 0x64c06c84c304e6 0x11c07f805b00f2 0x824197834902f6 0x16e0948068808f))) (q (q (w 0x17629185270a2e 0x4e401e81a701fe 0x7c02f80ef008e 0xdc02482110046) (w 0x13400b81cf03a6 0xb400682230966 0x29416880fc808f 0x11c060803b0032)) (q (w 0xe2c0058005005a 0x12cc01b804d0092 0x16c285400b801a 0x61433a84fb0a0e) (w 0xe7400b80230446 0xb61ba85088033 0x88c00c85f50ade 0x134024805f003e))))))) (q (q (q (q (q (w 0xee1088037001a 0x2c01d82dd02bd 0x2e006804d0966 0xd5419a845308dd) (w 0xee2fa856f069a 0x38c23e83b90081 0x149a020c4a50956 0xec417884cf0052)) (q (w 0x17a407182eb08ce 0x7c01d804106aa 0xc3c00b80230446 0xa940e980370092) (w 0x47c03082330142 0x341c7804d0016 0x149417a80d88077 0x36402e40418bce))) (q (q (w 0x5c01180410326 0x3402680490446 0xcba020c01f006e 0x3fc13082550a8e) (w 0xec010804100de 0x860058203046a 0x10201dc21100bd 0x294041808501b6)) (q (w 0x8417085ed0dda 0xe3c00582350076 0xc6a005c04d001a 0x103c23c83bf06d2) (w 0x15dc0718129066a 0x8c0c2805f0c36 0x88c2fe8211002e 0x12400585f10c0e)))) (q (q (q (w 0x341c7830f009a 0x29c257400b806e 0x1b4403886fb082e 0x88c2f180430132) (w 0x1b8a006c0170046 0x860f38025047e 0x134403a82df02bd 0x12d4139852b0a22)) (q (w 0x17c405982eb016e 0x4a4006861b0042 0x8c11181850aee 0x84402f85fd002e) (w 0x3600580370c0e 0x8b401780150789 0xe3c04840158016 0x79c16f82a102be))) (q (q (w 0x2c111802d004b 0x15bc01b85f5001a 0x179a016c21100be 0xc64187828d002a) (w 0x1764368841508fe 0x17c1a68335005a 0x8c2fa856f0252 0x3401b8211002e)) (q (w 0x5dc2b6402d8446 0x542eb85e90772 0x17c1118037002e 0x7a00ac00d0422) (w 0xdc00a80250032 0xb4108805f0016 0x1942824015801a 0x99c11f80f101ba))))) (q (w 0x8bc34d801d0036 0xc041ce80bb0cea 0x29c01a82e3003e 0x1c437d80a30042) (w 0x61408d8015040a 0x8b400b80230446 0xb4006800b0462 0x17))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1805979735667294212),(4,959382183176544389),(5,201),(7,119860593524883),(8,80273342496864),(11,24),(15,126),(17,54),(19,72242025616625457807556773),(20,68914638489794167679516772),(21,2535581007550061053668518795706388),(24,4686036006804833083465),(25,35727322854439744969858740047581618201),(28,15167725703),(31,117661100138631),(34,2535563662182935433296210846433284),(37,495202312986999510088120868889),(40,279807093602304729303834894341),(41,11601929382714265938948425623767401097861166981126),(42,89464680084040120937947153),(43,15369674885),(47,917576),(49,562996686692458521),(53,38388006895662307666550809),(54,8818561598410118979743),(57,1076474673976451212),(63,4612194980717128245321),(64,124824616366432827151122451),(67,69219083815232833781391492),(74,3579051193653321211912),(77,4612068869479248314397),(79,4685909891718528106521),(90,1540282755446136851),(92,11437373169107428777991),(94,999917325649174660),(98,770032860574875794075797815332),(99,250079908047615778067237208072),(100,4361238031037259339522879969820697),(105,126035128867289459990110249),(106,10404391531424638009371),(107,1270082716897075218),(108,38388006882151508784439321),(112,118211795869855),(113,15237582615368918556697),(116,125908377002116),(117,125908376977540),(118,131403250638993),(121,124259244064903),(123,11745403012),(125,125357748199497),(130,1585320401255948368),(132,126034501659974902867107860),(135,27112800355),(136,131406807883983),(137,84628017435285879810891796),(138,1941645),(139,6653432566578965862610439078215684),(140,15369609380),(141,163),(146,279807093602228168109632856089),(152,1017931176953036959),(153,31435650370187261385031688),(160,1657383493724545097),(162,37783433354946639397535773),(167,732891939054826197901163962393),(169,38085074311364760144543774),(171,8412616070319292456985),(172,13134617768217465888804),(174,8412219747503964594201),(177,2393574419183758345369718553321497),(178,564565645425470977537718091801),(181,37783101282034713645842464),(184,11363757328498918924313),(197,124826203092707527279206455),(202,11363757328498919055401),(208,25502392427),(212,1751936540138848260),(218,215423631761244696245591810068),(224,67),(225,262470492295739760873408970758),(226,983027758704023976658423955460),(230,896305396087570564),(232,9798992004),(234,114860497212371975625351241),(242,11953940565911115702276),(255,14499438108649850052614),(263,125908310098118),(269,3726625148993387438105),(273,52),(277,124259244064975),(286,1031448573509222600),(308,1585336894332985417),(320,102762605759835960454053894),(332,7932802595705986809884),(347,122608969900183),(352,118210788761747),(354,12101573059248096878609),(363,120960574529683),(365,1391626030229389320),(374,1787965337157812228),(375,68916963040793621295284356),(379,1823994134176776196),(383,1819512527466643500),(386,38388006895679900456771609),(389,29319919473846178935914516),(392,1783483730447679532),(415,39555344848654388476037699906679897602253014581254),(420,16040706222),(428,1648386740299874350),(431,111531855936649796983791641),(433,14610330271413866733609),(445,2150098843603716459575852614696964),(451,4427119891651573693960647503465179189317148693),(456,11437373172956055117849),(466,262470492037476332793191841836),(470,11437553313092724842521),(473,14647012062339038109700),(476,1026938368556441637),(479,11363649242107862130708),(488,3547445),(490,84627943648308485461057558),(497,3514649),(498,3547417),(500,3318043),(501,3514653),(503,89464347903039054343864345),(505,1351821),(506,8707894651365021622478),(510,3481897),(513,38085258972469627871150124),(521,14610298737421724516418),(529,2810167),(530,3547447),(532,208915598377019),(535,3252549),(541,15369552038),(543,8449626715836684763268),(544,3481969),(549,109962236862598),(559,80273342496892),(565,3481929),(569,4612194980714644938793),(575,3481957),(578,10330505466592283009046),(590,15385147566807795408932),(593,99136086640987943144554504),(653,954842291477291049),(663,1076484570118422662),(666,15975317239537992892433),(671,779209056929824904),(673,93696437024583479422476329),(708,1026930674525446213),(720,1603340298196131876),(790,3383639),(792,3383607),(794,3416445),(797,8412674679794329354372),(803,37783433377478385121165392),(808,3416405),(810,3514721),(813,1855536379099480096),(818,3416373),(823,3514709),(826,4612235486722340921369),(828,118211594076295),(829,118211594150023),(831,2531625),(839,226505905651792),(842,15168225414),(859,69219341839917903522734100),(862,114358941237381),(871,99136086609449551411879961),(872,11363577185613537116185),(874,15839568036),(875,15839568068),(877,118211795796118),(878,15973785697),(891,118211594543254),(897,1950087779065298964),(903,15369535652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1562266,get4 s1562266 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1562266 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3604b804f018d 0xc1f380d70ce9 0x2ac05480af0026 0x34406580e701ca) (w 0x6cc20b83e307d6 0x8c0c281c102e2 0x5c08382230126 0xa6c109830c8007)) (q (w 0xf8c337865501a2 0x4e00585d3002e 0x174c00b80590aed 0x1c3c2c440158016) (w 0x48400a809503a6 0x178c00984170da2 0x2c01181070006 0x4e11180170126))) (q (q (w 0x5141a586d702ad 0x26c14d837f03a6 0x19bc049800b0bb2 0x4c2fe8171082e) (w 0x5c0118223030a 0x6cc1a683ae8027 0x17f40b883d10962 0x5c0118223030a)) (q (w 0x2f417c83f4802b 0xea418980570696 0x12c40d980150bea 0x3841ce854b07a2) (w 0x18c400f83ad0a4a 0x6142fe8171081e 0x17ec00b82230046 0x17c200ac0130bce)))) (q (q (q (w 0x32200cc0150006 0x41c13685770672 0x2c2e98287002e 0x6400186170006) (w 0x2fa001c013002a 0x1400486f701c2 0x7a003c287000e 0xf6c3188009875a)) (q (w 0x14ac05381030196 0x28422f867b0cf2 0x8c111863b011a 0x1c14380170016) (w 0x5607483488027 0x4c18986dd0456 0x462009c287000e 0x2c21f834901ee))) (q (q (w 0x1b7418981110626 0x134429a843c8033 0x8f40bd86bd0d9e 0x1a541a481f90c2e) (w 0x2c2e985770222 0x1436e8313002e 0x5c2f180990032 0x86c2bb40198446)) (q (w 0x2c2e980190c0e 0x4c11185e3002e 0x6601386d48027 0x1ca009c0130a21) (w 0xb7c007401b847a 0x19e2007c08705ae 0x28406381d1014e 0x1c02c863b011a))))) (q (q (q (q (w 0x143c02f86050aea 0x5c0118223030a 0x31a00ec2870016 0x40c185402180b2) (w 0x9613680210a2e 0x10540d1847f02b1 0xcd408483bf083a 0x29c01285690252)) (q (w 0x9e0c2867b0cf2 0xccc08484350d9d 0xb0428184fb03f2 0x23401381d10142) (w 0x8c177863b05c6 0xa1c111800b002e 0x9e009834d0236 0xc1c1b582510805))) (q (q (w 0x11a4247814f0d9e 0x12740d783f9086a 0xccc0948473024a 0x143427d803304da) (w 0xd3401380070a06 0x4c00580170446 0x133c33d8028804f 0x40c08580070a4e)) (q (w 0x7401381650a16 0x9e143800b002e 0x1b7402b81110029 0x9428f40158626) (w 0x29c0e8867b0a4e 0x23414386db0582 0xd340848434804b 0x142c27d83330d9e)))) (q (q (q (w 0x73415b80a10532 0x23414981f9041a 0x9406c801e8053 0xbbc31d82e30052) (w 0x5c0118223030a 0x7408d82870016 0x54a012c013002a 0x3241fc8103029e)) (q (w 0x11cc01980d3024a 0x13ec1368333069a 0x1c281850d0a16 0x5400e8027004a) (w 0x2c00b8223050e 0x23c01040158026 0x7609e804500a6 0x15a404c81290055))) (q (q (w 0x9602f834d0b8a 0x150c13481050749 0x18c4238829703aa 0xf6c1f286510c6a) (w 0x9b41cb81c107ba 0x70c23584a2804f 0xc1c14082e7089a 0xcfa014c26d04d2)) (q (w 0x2bc0148471084a 0x16401383d50152 0x57401886010ae2 0x2640c281c101f6) (w 0x9e03181af0362 0x5c11180250b95 0xecc01040258016 0x3142a18311070e)))))) (q (q (q (q (q (w 0x11cc0288125035e 0x17841a6812904da 0x9c2ee85db0ad6 0xe5c0c281c101f6) (w 0x5c111800b0046 0x54009801f004a 0xc4c0058018804b 0x454105801a8033)) (q (w 0x64189800b041e 0xce41af836a8037 0x9bc00b85e10a36 0x641a5801b0992) (w 0x7a00dc6dd06b6 0x5400d402780d6 0x1c0c258401b804a 0xd2c35b83a70242))) (q (q (w 0x61400f8019073a 0x26436e83130046 0x6c00cc223002e 0x6e01280150026) (w 0x9400a80190025 0x6e00d80150ad6 0x6c00580190b89 0xc0098015004a)) (q (w 0x5600585c88027 0x17f400f80310bf5 0x1ada00cc0150bea 0xc4c11180170132) (w 0x15403e84cc8037 0x112c0cc841507fa 0x8f400d812107e6 0xe74106820b0672)))) (q (q (q (w 0x61400f820f0bf6 0xa4c2fe800b0046 0xc4c00b82230132 0x5600c80150ade) (w 0x3cc115800f0021 0x17642848287000e 0x3e00a83130a96 0x19ec31880090a49)) (q (w 0x2841df8011081e 0x1c31d856f011a 0x176428485f5050e 0x5c0118223030a) (w 0x4c00780150016 0x9c29140078006 0x179c2f880230446 0x10ea004c007002e))) (q (q (w 0x18c40d28139007e 0x15b4297848507b6 0x171c00b8223030a 0x179c36e83130016) (w 0x8c00f8397000e 0x29c13080fe801f 0x24297803d001e 0x1c00585e70dba)) (q (w 0x14bc0a183490626 0x1c00585e70dba 0x2c00481310626 0x3aa004c0070626) (w 0x14036820f01da 0x42c29184cb0a5e 0x141c00580170206 0x179c36e83130006))))) (q (q (q (q (w 0x15b2001c009000e 0x8c111839702c6 0x171c00185e9003e 0x2600380170016) (w 0x242b6801d08e5 0xd3402885eb030a 0x8c00185e90be2 0x5c2f382230bde)) (q (w 0x7c00580070b8e 0x17a41dc816a8013 0x179c2f882230012 0x1c2e380030bde) (w 0x27c00f40038016 0x2c00b80230b92 0xbac32d40078006 0x5c011801f01c6))) (q (q (w 0x15bc003826d0006 0x20407a80d48013 0x49c00081c5050a 0xbfc1c383e9036a) (w 0xe4431681c10622 0xe6431881a50276 0x17da000c1850166 0x6bc214400f8282)) (q (w 0x65400780118002 0x199431a844102e2 0x33c1ee83db07c2 0x1c00480590672) (w 0x5c00180b3030a 0x42003c2230046 0xf6c3328635032a 0x792004c18507ba)))) (q (q (q (w 0x110416283730476 0x60c138833908d6 0x3c25683aa801f 0x3e1cf81af021a) (w 0xd64209834f0c8d 0xa0c007826d0266 0x121c087842d0316 0xbb417b81a907da)) (q (w 0x2e40dc81b703fe 0x6140e086310722 0xf5419c80590732 0x44c04b808f0166) (w 0x3e1cf81510012 0xe7c00784a50755 0x7f408b400f835e 0x5341b1842f05da))) (q (q (w 0x41bd83f70866 0x619c80590382 0x48c0ca867f07dd 0x5c2008c3390302) (w 0x2009c09305b6 0x44c04b83d5011e 0x4c0088009001e 0x60c280b300b2)) (q (w 0xcf42fb826d0c8d 0xce4000833b0682 0x88c00180170046 0xbac3474001800e) (w 0x8c00f826d01c6 0x15bc004c0170006 0x1fc00140018002 0x682007c56f0002))))))) (q (q (q (q (w 0xdec2d0847f095a 0x3401081af011e 0x4a423981630022 0x7040008333001e) (w 0xc0598399030a 0x1c1118023002e 0x54c17580b48003 0xe440d2813b06f6)) (q (w 0x6140e0841d08aa 0x40c24e80b30732 0x2cc0c2800d0b92 0x8c00b80030b9a) (w 0x88c0d781b10252 0xd3419a84730016 0x360008223000e 0xe4033853f01d5))) (q (q (w 0x147c263852f000a 0x40c08586dd0a06 0x172c18985c9020e 0x88c02585c5001a) (w 0xaa400580170046 0x15a400080070006 0x17f2000c0010016 0x2c00085d30012)) (q (w 0x712002c6170003 0x70418883870846 0x182c04b80b30732 0x88c000805f0226) (w 0x65400b80230006 0x88c0c283db081e 0xbac07180050046 0xc18281bb0372)))) (q (w 0xe0118017000a 0xe00180010ae9 0x7c00180010bf5 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u95 := (R u128 (R u96 (R u92 Z1639 92) 96) 128)
  have u94 := (R u128 (R u96 (R u92 Z1645 92) 96) 128)
  have u88 := (R u128 (R u96 (R u92 Z1650 92) 96) 128)
  have u80 := (R u128 (R u96 (R u92 Z1651 92) 96) 128)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562266 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1796,Z3515,Z4142⟩,⟨Z429,(R u57 Z2074 57),Z3783,Z429⟩,⟨Z781,(R (R Z2432 u112 112) u127 127),Z3947,Z781⟩,⟨Z1195,(R u57 Z2925 57),(R Z4039 u90 90),Z1195⟩⟩,⟨⟨(R u65 Z65 65),Z1848,Z3577,(R u65 Z65 65)⟩,⟨Z492,(R (R Z2164 u108 108) u122 122),Z3866,Z492⟩,⟨Z883,(R (R Z2588 u116 116) u122 122),Z3970,Z883⟩,⟨(R Z1363 u28 28),(R u57 Z3117 57),(R Z4060 u91 91),(R Z1363 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1934 101),Z3665,(R u65 Z128 65)⟩,⟨(R (R Z561 u76 76) u91 91),(R Z2222 u123 123),Z3896,(R (R Z561 u76 76) u91 91)⟩,⟨(R Z962 u51 51),(R u37 (R u21 Z2720 21) 37),Z3993,(R Z962 u51 51)⟩,⟨Z1659,Z3322,(R Z4101 u127 127),Z1659⟩⟩,⟨⟨Z284,(R u101 Z1998 101),Z3739,Z284⟩,⟨Z671,(R (R Z2379 u112 112) u126 126),(R Z3926 u76 76),Z671⟩,⟨(R u21 Z1081 21),(R Z2832 u51 51),(R Z4016 u127 127),(R u21 Z1081 21)⟩,⟨Z1732,Z3436,(R Z4120 u120 120),Z1732⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u115 Z1801 115),Z3522,(R Z4147 u127 127)⟩,⟨(R u65 Z443 65),(R u121 Z2096 121),Z3823,(R u65 Z443 65)⟩,⟨Z792,(R (R (R Z2458 u44 44) u46 46) u64 64),(R Z3952 u112 112),Z792⟩,⟨(R u57 Z1245 57),(R (R u57 Z2929 57) u58 58),(R Z4045 u90 90),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1870 u108 108) u116 116),Z3610,(R u65 Z70 65)⟩,⟨Z515,Z2170,Z3875,Z515⟩,⟨Z898,(R (R (R u115 Z2641 115) u116 116) u123 123),(R Z3977 u120 120),Z898⟩,⟨(R u21 Z1449 21),(R (R Z3180 u58 58) u64 64),Z4079,(R u21 Z1449 21)⟩⟩,⟨⟨Z141,(R u101 Z1939 101),Z3708,Z141⟩,⟨Z576,(R u37 Z2296 37),Z3907,Z576⟩,⟨(R Z1011 u28 28),(R u101 (R u85 Z2746 85) 101),(R Z3999 u112 112),(R Z1011 u28 28)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3328,(R Z4105 u112 112),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z334,Z2016,Z3759,Z334⟩,⟨Z702,Z2387,(R (R Z3931 u76 76) u112 112),Z702⟩,⟨(R u85 Z1109 85),Z2865,(R Z4022 u84 84),(R u85 Z1109 85)⟩,⟨Z1750,Z3447,Z4125,Z1750⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1818,Z3564,(R Z4159 u126 126)⟩,⟨Z469,(R u121 Z2109 121),Z3828,Z469⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2511 u51 51),(R Z3959 u126 126),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u121 Z2943 121),(R Z4051 u91 91),(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1891 101),Z3651,(R u1 Z103 1)⟩,⟨Z521,(R Z2194 u44 44),Z3879,Z521⟩,⟨Z906,(R (R u115 Z2646 115) u123 123),(R Z3983 u90 90),Z906⟩,⟨Z1518,(R Z3232 u64 64),(R Z4085 u112 112),Z1518⟩⟩,⟨⟨Z156,(R u37 Z1969 37),Z3715,Z156⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z2311 101),(R Z3916 u126 126),(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1050 21),Z2768,Z4005,(R u21 Z1050 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3339,(R Z4110 u120 120),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z346,Z2030,Z3764,Z346⟩,⟨(R (R Z723 u80 80) u94 94),Z2392,(R (R Z3936 u76 76) u120 120),(R (R Z723 u80 80) u94 94)⟩,⟨(R u21 Z1131 21),(R Z2884 u64 64),(R Z4026 u84 84),(R u21 Z1131 21)⟩,⟨Z1758,Z3491,(R Z4131 u126 126),Z1758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1842 u44 44),Z3570,(R (R Z4164 u120 120) u127 127)⟩,⟨Z475,(R (R Z2141 u44 44) u58 58),Z3835,Z475⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2563 u58 58),(R Z3964 u90 90),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z3015 57),(R Z4055 u91 91),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1906 37),Z3656,(R u65 Z118 65)⟩,⟨Z532,(R (R Z2217 u108 108) u123 123),Z3883,Z532⟩,⟨Z936,Z2666,Z3989,Z936⟩,⟨Z1566,Z3317,(R Z4095 u120 120),Z1566⟩⟩,⟨⟨Z161,(R u101 Z1988 101),Z3721,Z161⟩,⟨Z645,(R u101 Z2322 101),(R Z3920 u76 76),Z645⟩,⟨(R u85 Z1065 85),(R (R Z2803 u120 120) u126 126),(R Z4010 u120 120),(R u85 Z1065 85)⟩,⟨Z1726,Z3415,(R Z4115 u112 112),Z1726⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z2058 u112 112) u120 120),Z3775,(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z771 u80 80) u95 95),Z2421,Z3941,(R (R Z771 u80 80) u95 95)⟩,⟨(R u85 Z1168 85),(R u57 Z2921 57),(R (R Z4033 u84 84) u127 127),(R u85 Z1168 85)⟩,⟨Z1765,Z3509,(R Z4136 u112 112),Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u115 Z1797 115),Z3517,Z4143⟩,⟨(R u65 Z434 65),(R u57 Z2076 57),Z3810,(R u65 Z434 65)⟩,⟨Z784,(R (R Z2433 u112 112) u127 127),Z3949,Z784⟩,⟨Z1201,(R u57 Z2926 57),(R Z4040 u90 90),Z1201⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1865 u108 108) u116 116),Z3578,(R u65 Z67 65)⟩,⟨Z503,(R (R Z2166 u108 108) u122 122),Z3868,Z503⟩,⟨Z894,(R (R Z2589 u116 116) u122 122),Z3971,Z894⟩,⟨(R Z1364 u28 28),(R u121 Z3150 121),(R (R Z4061 u91 91) u120 120),(R Z1364 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1936 101),Z3668,(R u65 Z129 65)⟩,⟨(R (R Z562 u76 76) u91 91),Z2276,Z3897,(R (R Z562 u76 76) u91 91)⟩,⟨(R u115 Z981 115),(R u101 (R u85 Z2736 85) 101),Z3995,(R u115 Z981 115)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3323,(R Z4102 u127 127),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z287,(R u101 Z1999 101),Z3752,Z287⟩,⟨Z677,Z2382,(R Z3928 u76 76),Z677⟩,⟨(R u21 Z1083 21),(R (R Z2856 u120 120) u127 127),(R (R Z4017 u84 84) u90 90),(R u21 Z1083 21)⟩,⟨Z1735,Z3437,(R Z4122 u126 126),Z1735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u115 Z1808 115),Z3524,(R Z4154 u120 120)⟩,⟨(R u65 Z446 65),(R u121 Z2100 121),Z3825,(R u65 Z446 65)⟩,⟨Z795,(R (R Z2460 u44 44) u64 64),Z3953,Z795⟩,⟨(R u57 Z1248 57),(R u121 Z2939 121),(R (R Z4046 u90 90) u120 120),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R Z1888 u5 5) 37),Z3620,(R u65 Z71 65)⟩,⟨Z518,(R Z2191 u44 44),Z3876,Z518⟩,⟨Z899,(R (R (R u115 Z2642 115) u116 116) u123 123),(R Z3979 u126 126),Z899⟩,⟨(R u21 Z1467 21),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4081,(R u21 Z1467 21)⟩⟩,⟨⟨Z149,(R u101 Z1941 101),Z3710,Z149⟩,⟨(R (R Z588 u28 28) u44 44),(R Z2299 u46 46),Z3908,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1013 u28 28),Z2753,(R Z4000 u112 112),(R Z1013 u28 28)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3331,Z4106,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z335,Z2025,Z3760,Z335⟩,⟨(R (R Z718 u80 80) u94 94),Z2388,(R Z3932 u76 76),(R (R Z718 u80 80) u94 94)⟩,⟨(R u85 Z1112 85),(R Z2880 u64 64),(R Z4023 u84 84),(R u85 Z1112 85)⟩,⟨Z1752,Z3456,Z4127,Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1831,Z3566,(R Z4160 u127 127)⟩,⟨Z471,Z2117,Z3829,Z471⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 (R u115 Z2516 115) 121),(R Z3960 u127 127),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1294,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4052 u91 91),Z1294⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1894 101),Z3652,(R u1 Z104 1)⟩,⟨Z522,(R Z2195 u44 44),Z3880,Z522⟩,⟨Z928,Z2659,(R Z3984 u90 90),Z928⟩,⟨Z1519,(R Z3234 u64 64),(R Z4086 u112 112),Z1519⟩⟩,⟨⟨Z157,(R u37 Z1972 37),Z3716,Z157⟩,⟨(R Z639 u5 5),(R u101 Z2316 101),(R Z3917 u127 127),(R Z639 u5 5)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2770,Z4006,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1712,Z3341,(R Z4112 u126 126),Z1712⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z2031,Z3769,(R (R Z400 u80 80) u88 88)⟩,⟨Z734,Z2394,(R (R Z3938 u76 76) u126 126),Z734⟩,⟨(R u21 Z1140 21),(R Z2885 u64 64),(R Z4028 u84 84),(R u21 Z1140 21)⟩,⟨Z1760,Z3500,(R Z4132 u127 127),Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1843 u44 44),Z3572,(R (R Z4167 u126 126) u127 127)⟩,⟨Z478,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3840,Z478⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2565 u58 58),(R Z3965 u91 91),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1314 u28 28) u58 58),Z3105,(R (R Z4056 u91 91) u112 112),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z125 65),(R u37 Z1911 37),Z3658,(R u65 Z125 65)⟩,⟨Z551,(R (R Z2219 u108 108) u123 123),Z3885,Z551⟩,⟨Z941,(R u37 (R u21 Z2710 21) 37),Z3990,Z941⟩,⟨Z1571,Z3318,(R Z4096 u120 120),Z1571⟩⟩,⟨⟨Z174,(R u101 Z1995 101),Z3722,Z174⟩,⟨Z647,Z2325,(R (R Z3922 u76 76) u84 84),Z647⟩,⟨(R u85 Z1066 85),Z2806,(R Z4013 u126 126),(R u85 Z1066 85)⟩,⟨Z1727,Z3432,Z4116,Z1727⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z2064,Z3776,(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z773 u80 80) u95 95),Z2426,(R Z3943 u84 84),(R (R Z773 u80 80) u95 95)⟩,⟨(R u85 Z1171 85),(R u57 Z2922 57),(R (R Z4034 u90 90) u91 91),(R u85 Z1171 85)⟩,⟨Z1770,Z3510,(R (R Z4137 u112 112) u120 120),Z1770⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u115 Z1799 115),Z3519,(R Z4144 u120 120)⟩,⟨(R u65 Z437 65),(R u57 Z2080 57),Z3818,(R u65 Z437 65)⟩,⟨Z786,Z2444,Z3950,Z786⟩,⟨(R u57 Z1239 57),(R u57 Z2927 57),(R (R Z4041 u90 90) u112 112),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1868 u108 108) u116 116),Z3579,(R u65 Z68 65)⟩,⟨(R (R Z506 u76 76) u90 90),(R (R Z2167 u108 108) u122 122),Z3873,(R (R Z506 u76 76) u90 90)⟩,⟨Z896,(R (R Z2591 u116 116) u122 122),(R Z3972 u112 112),Z896⟩,⟨(R Z1365 u28 28),(R (R Z3155 u126 126) u127 127),(R (R Z4063 u91 91) u126 126),(R Z1365 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1937 101),Z3670,(R u65 Z130 65)⟩,⟨(R (R Z563 u76 76) u91 91),(R u37 Z2287 37),(R Z3902 u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 (R u85 Z2742 85) 101),Z3996,(R (R Z983 u84 84) u91 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3325,Z4103,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z288,(R u101 Z2000 101),Z3756,Z288⟩,⟨(R Z694 u46 46),Z2383,(R Z3929 u76 76),(R Z694 u46 46)⟩,⟨(R u21 Z1085 21),Z2862,(R (R Z4018 u84 84) u91 91),(R u21 Z1085 21)⟩,⟨Z1737,Z3439,(R Z4123 u127 127),Z1737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u115 Z1811 115),Z3525,(R Z4155 u120 120)⟩,⟨Z459,(R u121 Z2102 121),Z3826,Z459⟩,⟨(R Z801 u32 32),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3955,(R Z801 u32 32)⟩,⟨(R u57 Z1251 57),(R u121 Z2940 121),(R (R Z4048 u90 90) u126 126),(R u57 Z1251 57)⟩⟩,⟨⟨Z88,(R u101 Z1889 101),Z3632,Z88⟩,⟨Z519,(R Z2192 u44 44),Z3877,Z519⟩,⟨Z901,(R (R (R u115 Z2644 115) u116 116) u123 123),(R Z3980 u127 127),Z901⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z3183 u46 46) u58 58),Z4082,(R (R Z1496 u94 94) u95 95)⟩⟩,⟨⟨Z151,Z1958,Z3712,Z151⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z2304 101),(R Z3909 u112 112),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1014 u28 28),Z2764,Z4001,(R Z1014 u28 28)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3333,Z4108,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z343,Z2028,Z3762,Z343⟩,⟨(R (R Z720 u80 80) u94 94),Z2389,(R Z3934 u76 76),(R (R Z720 u80 80) u94 94)⟩,⟨Z1129,(R Z2881 u64 64),(R Z4024 u84 84),Z1129⟩,⟨Z1753,Z3470,Z4128,Z1753⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1839 u44 44),Z3568,(R Z4161 u127 127)⟩,⟨Z472,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3830,Z472⟩,⟨(R u21 (R u1 Z847 1) 21),Z2541,Z3961,(R u21 (R u1 Z847 1) 21)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z3011 57),(R Z4053 u91 91),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1895 101),Z3653,(R u65 Z116 65)⟩,⟨Z528,Z2211,Z3881,Z528⟩,⟨(R (R Z930 u84 84) u90 90),Z2660,(R Z3985 u91 91),(R (R Z930 u84 84) u90 90)⟩,⟨(R Z1521 u32 32),(R Z3235 u64 64),Z4087,(R Z1521 u32 32)⟩⟩,⟨⟨Z158,(R u101 Z1986 101),Z3718,Z158⟩,⟨(R Z642 u5 5),(R u101 Z2317 101),(R Z3918 u76 76),(R Z642 u5 5)⟩,⟨(R u85 Z1060 85),Z2776,Z4008,(R u85 Z1060 85)⟩,⟨Z1723,Z3401,(R Z4113 u127 127),Z1723⟩⟩,⟨⟨(R Z401 u80 80),Z2044,Z3773,(R Z401 u80 80)⟩,⟨Z740,Z2401,(R (R Z3939 u76 76) u127 127),Z740⟩,⟨(R u21 Z1144 21),(R u57 Z2919 57),(R (R Z4030 u84 84) u120 120),(R u21 Z1144 21)⟩,⟨Z1761,Z3501,(R Z4133 u112 112),Z1761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1844 u44 44),Z3574,(R u65 Z63 65)⟩,⟨Z479,Z2148,Z3854,Z479⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2566 u58 58),Z3967,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1353,(R u57 Z3106 57),(R Z4057 u91 91),Z1353⟩⟩,⟨⟨(R u65 Z126 65),(R u101 Z1932 101),Z3660,(R u65 Z126 65)⟩,⟨Z556,(R (R Z2220 u108 108) u123 123),Z3886,Z556⟩,⟨Z944,(R u37 (R u21 Z2716 21) 37),Z3991,Z944⟩,⟨Z1572,Z3319,(R Z4099 u126 126),Z1572⟩⟩,⟨⟨Z180,(R u101 Z1996 101),Z3724,Z180⟩,⟨Z648,Z2362,(R (R Z3923 u76 76) u90 90),Z648⟩,⟨(R u85 Z1068 85),Z2814,(R Z4014 u126 126),(R u85 Z1068 85)⟩,⟨Z1728,Z3433,Z4118,Z1728⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R u57 Z2067 57),Z3778,(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z774 u80 80) u95 95),(R (R Z2429 u112 112) u127 127),(R Z3944 u90 90),(R (R Z774 u80 80) u95 95)⟩,⟨(R (R Z1180 u88 88) u95 95),(R u57 Z2923 57),(R Z4036 u90 90),(R (R Z1180 u88 88) u95 95)⟩,⟨Z1774,Z3512,(R (R Z4139 u112 112) u126 126),Z1774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1800,Z3521,(R Z4146 u126 126)⟩,⟨(R u65 Z440 65),(R u121 Z2093 121),Z3820,(R u65 Z440 65)⟩,⟨Z790,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3951,Z790⟩,⟨(R u57 Z1242 57),(R u57 Z2928 57),(R Z4042 u90 90),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1869 u108 108) u116 116),Z3598,(R u65 Z69 65)⟩,⟨Z512,(R (R Z2169 u108 108) u122 122),Z3874,Z512⟩,⟨Z897,(R u115 Z2636 115),Z3973,Z897⟩,⟨(R Z1366 u28 28),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z4064 u91 91) u127 127),(R Z1366 u28 28)⟩⟩,⟨⟨Z139,(R u101 Z1938 101),Z3707,Z139⟩,⟨Z566,(R u37 Z2291 37),Z3906,Z566⟩,⟨Z992,(R u101 (R u85 Z2745 85) 101),Z3997,Z992⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3327,Z4104,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z331,Z2011,Z3758,Z331⟩,⟨(R Z697 u46 46),Z2385,(R Z3930 u76 76),(R Z697 u46 46)⟩,⟨(R u85 Z1108 85),Z2863,(R Z4020 u84 84),(R u85 Z1108 85)⟩,⟨Z1749,Z3446,(R Z4124 u112 112),Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1813,Z3563,(R Z4158 u126 126)⟩,⟨Z462,(R u121 Z2106 121),Z3827,Z462⟩,⟨Z830,Z2488,(R Z3957 u120 120),Z830⟩,⟨(R u121 Z1280 121),(R u121 Z2942 121),(R (R Z4049 u90 90) u127 127),(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1890 101),Z3635,(R u1 Z91 1)⟩,⟨Z520,(R Z2193 u44 44),Z3878,Z520⟩,⟨Z903,(R (R (R u115 Z2645 115) u116 116) u123 123),(R Z3981 u84 84),Z903⟩,⟨Z1507,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4083,Z1507⟩⟩,⟨⟨Z155,(R u37 Z1961 37),Z3713,Z155⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z2310 101),Z3910,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1015 u28 28),Z2767,Z4002,(R Z1015 u28 28)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3337,Z4109,(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z344,Z2029,Z3763,Z344⟩,⟨(R (R Z721 u80 80) u94 94),Z2390,(R Z3935 u76 76),(R (R Z721 u80 80) u94 94)⟩,⟨(R u21 Z1130 21),Z2882,(R (R Z4025 u84 84) u112 112),(R u21 Z1130 21)⟩,⟨Z1755,Z3488,(R Z4129 u120 120),Z1755⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1840 u44 44),Z3569,(R (R Z4163 u120 120) u126 126)⟩,⟨Z473,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3833,Z473⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2562 u58 58),(R Z3963 u84 84),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u57 Z3012 57),(R Z4054 u91 91),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R Z1904 u69 69) 101),Z3654,(R u65 Z117 65)⟩,⟨Z531,Z2214,Z3882,Z531⟩,⟨(R (R Z933 u84 84) u90 90),Z2663,(R Z3986 u91 91),(R (R Z933 u84 84) u90 90)⟩,⟨Z1565,(R Z3236 u64 64),Z4088,Z1565⟩⟩,⟨⟨Z160,(R u101 Z1987 101),Z3719,Z160⟩,⟨(R Z644 u5 5),(R u101 Z2320 101),(R Z3919 u76 76),(R Z644 u5 5)⟩,⟨(R u85 Z1062 85),Z2798,(R Z4009 u120 120),(R u85 Z1062 85)⟩,⟨Z1724,Z3412,Z4114,Z1724⟩⟩,⟨⟨(R Z402 u88 88),Z2050,Z3774,(R Z402 u88 88)⟩,⟨Z743,Z2406,Z3940,Z743⟩,⟨(R u85 Z1167 85),(R u57 Z2920 57),(R (R Z4032 u84 84) u126 126),(R u85 Z1167 85)⟩,⟨Z1763,Z3508,(R Z4135 u112 112),Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1845,Z3575,(R u65 Z64 65)⟩,⟨Z480,Z2161,Z3861,Z480⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2567 u58 58),Z3969,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1358,(R u57 Z3112 57),(R Z4059 u91 91),Z1358⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z1933 101),Z3663,(R u65 Z127 65)⟩,⟨(R (R Z559 u76 76) u91 91),(R (R Z2221 u108 108) u123 123),(R Z3895 u76 76),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z959 u51 51),(R u37 (R u21 Z2719 21) 37),Z3992,(R Z959 u51 51)⟩,⟨(R Z1577 u32 32),Z3321,(R Z4100 u126 126),(R Z1577 u32 32)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u101 Z1997 101),Z3737,(R (R Z191 u76 76) u84 84)⟩,⟨Z657,Z2373,(R (R Z3924 u76 76) u91 91),Z657⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2829 u51 51),(R Z4015 u127 127),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1729,Z3434,Z4119,Z1729⟩⟩,⟨⟨Z406,(R u57 Z2070 57),Z3780,Z406⟩,⟨(R (R Z775 u80 80) u95 95),(R (R Z2431 u112 112) u127 127),(R Z3945 u91 91),(R (R Z775 u80 80) u95 95)⟩,⟨Z1189,(R u57 Z2924 57),(R Z4038 u90 90),Z1189⟩,⟨(R Z1788 u51 51),Z3514,(R (R Z4140 u112 112) u127 127),(R Z1788 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
