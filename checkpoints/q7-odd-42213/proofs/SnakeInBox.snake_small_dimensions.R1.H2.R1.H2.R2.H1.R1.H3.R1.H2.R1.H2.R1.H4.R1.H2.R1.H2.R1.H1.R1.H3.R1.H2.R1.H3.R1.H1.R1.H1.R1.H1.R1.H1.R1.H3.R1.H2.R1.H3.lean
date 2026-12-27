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
private def s1561599 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 581699) (lf 10469998620) (lf 9518817198302440767492)) (node (lf 99516071190661) (lf 14698586323) (lf 1015875) (lf 99516071190661)) (node (lf 125906229469349) (lf 15235342503) (lf 125906229469349) (lf 125906229469349)) (node (lf 103915996881045) (lf 3359031) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 13221666949) (lf 1630279) (lf 12215148598) (lf 13221666949)) (node (lf 100615985488007) (lf 188022797295638) (lf 14227996756) (lf 100615985488007)) (node (lf 10920940888539839889416) (lf 68727060930637) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 828762948696850582) (lf 3490145) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 92919001325703) (lf 972891882211819656) (lf 116559507521576) (lf 92919001325703)) (node (lf 6936696433977169445004) (lf 14564270233) (lf 1015915) (lf 6936696433977169445004)) (node (lf 12685025453) (lf 1024053) (lf 12685025453) (lf 12685025453)) (node (lf 1515673) (lf 85771570872336) (lf 1515673) (lf 1515673))) (node (node (lf 10134659219) (lf 14832738445) (lf 12080611380) (lf 10134659219)) (node (lf 10805829789) (lf 53332690001951) (lf 10805829789) (lf 10805829789)) (node (lf 11879702697) (lf 3482023) (lf 11879702697) (lf 11879702697)) (node (lf 69823216705591) (lf 116558433779736) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 1597573) (lf 1859779) (lf 98966650126366) (lf 1597573)) (node (lf 117110136283269) (lf 8043744303020015894674) (lf 116561655005256) (lf 117110136283269)) (node (lf 6641602578041397330052) (lf 15168225446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 846776247694688404) (lf 3375433) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 13355786375) (lf 14430101703) (lf 14228414548) (lf 13355786375)) (node (lf 7895918115861830975622) (lf 122610110881991) (lf 125358687682646) (lf 7895918115861830975622)) (node (lf 828755251310133384) (lf 16040714415) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12416639157) (lf 3441009) (lf 12416639157) (lf 12416639157))) (node (node (lf 95118293082253) (lf 1794253) (lf 15771959336) (lf 95118293082253)) (node (lf 8191210140627843072142) (lf 16846151899) (lf 1032316) (lf 8191210140627843072142)) (node (lf 15906218149) (lf 1769656) (lf 15906218149) (lf 15906218149)) (node (lf 16845889723) (lf 116557896908816) (lf 16845889723) (lf 16845889723))) (node (node (lf 12013723795) (lf 16040730831) (lf 117659958689846) (lf 12013723795)) (node (lf 1335331) (lf 122609976598687) (lf 1335331) (lf 1335331)) (node (lf 11879653521) (lf 3375385) (lf 11879653521) (lf 11879653521)) (node (lf 12819325087) (lf 10201464856) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 1335443) (lf 125907840344261) (lf 117658348077086) (lf 1335443)) (node (lf 47830836387863) (lf 119311307415701) (lf 15772221512) (lf 47830836387863)) (node (lf 30239724216359) (lf 57731139051561) (lf 30239724216359) (lf 30239724216359)) (node (lf 170428463505430) (lf 3293515) (lf 170428463505430) (lf 170428463505430))) (node (node (lf 13355901063) (lf 12101532530700077023300) (lf 1925155) (lf 13355901063)) (node (lf 1261025489527685140) (lf 999917878962176150) (lf 15301640288) (lf 1261025489527685140)) (node (lf 1433773) (lf 13577312604388730732592) (lf 1433773) (lf 1433773)) (node (lf 12416639129) (lf 3449251) (lf 12416639129) (lf 12416639129))) (node (node (lf 113810124972175) (lf 1925327) (lf 12080144436) (lf 113810124972175)) (node (lf 53328528793625) (lf 121510733455517) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226791) (lf 210015244632126) (lf 12819226791) (lf 12819226791)) (node (lf 12685107381) (lf 9664708624) (lf 12685107381) (lf 12685107381))) (node (node (lf 1220629) (lf 16040845519) (lf 12214730806) (lf 1220629)) (node (lf 1466531) (lf 193520556818464) (lf 1466531) (lf 1466531)) (node (lf 12550856883) (lf 3178789) (lf 12550856883) (lf 12550856883)) (node (lf 105015911309471) (lf 92369446043676) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 13221568645) (lf 125907840311429) (lf 10604232734) (lf 13221568645)) (node (lf 87421443301523) (lf 990909030104334484) (lf 117661971955796) (lf 87421443301523)) (node (lf 12282355879) (lf 1958123) (lf 12282355879) (lf 12282355879)) (node (lf 105015777091751) (lf 3490135) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 40134926016521) (lf 119310502125765) (lf 1032227) (lf 40134926016521)) (node (lf 119307280507017) (lf 14564384969) (lf 1032288) (lf 119307280507017)) (node (lf 1925295) (lf 1728691) (lf 1925295) (lf 1925295)) (node (lf 101716973658265) (lf 3473791) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 7674566190327676371080) (lf 14832738501) (lf 12080382004) (lf 7674566190327676371080)) (node (lf 53328528777233) (lf 121510263619740) (lf 53328528777233) (lf 53328528777233)) (node (lf 16040452239) (lf 3187075) (lf 16040452239) (lf 16040452239)) (node (lf 12685058205) (lf 92369177608216) (lf 12685058205) (lf 12685058205))) (node (node (lf 99516339626131) (lf 62128917192721) (lf 14228676692) (lf 99516339626131)) (node (lf 55528894308389) (lf 1876069) (lf 55528894308389) (lf 55528894308389)) (node (lf 103915996995749) (lf 3506473) (lf 103915996995749) (lf 103915996995749)) (node (lf 1564833) (lf 116558702215196) (lf 1564833) (lf 1564833))))) (node (node (node (node (lf 1106053) (lf 1614019) (lf 10470015004) (lf 1106053)) (node (lf 99516339626117) (lf 14295916691) (lf 1597564) (lf 99516339626117)) (node (lf 125905424130181) (lf 16040648871) (lf 125905424130181) (lf 125905424130181)) (node (lf 846777897163571364) (lf 3424567) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 13221798021) (lf 13893181639) (lf 1597475) (lf 13221798021)) (node (lf 118208171532423) (lf 188022327394326) (lf 14228095060) (lf 118208171532423)) (node (lf 10920940892388331929608) (lf 68727060930605) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 855785096552431766) (lf 3514795) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 92919001325701) (lf 972891882211803272) (lf 117659019165736) (lf 92919001325701)) (node (lf 8117414157133615939732) (lf 977398781112287384) (lf 1925244) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 827477) (lf 15906250925) (lf 15906250925)) (node (lf 12416524441) (lf 86871082516496) (lf 12416524441) (lf 12416524441))) (node (node (lf 12013707411) (lf 15906480269) (lf 12080627764) (lf 12013707411)) (node (lf 10805829785) (lf 69825498701903) (lf 10805829785) (lf 10805829785)) (node (lf 11879702673) (lf 3514795) (lf 11879702673) (lf 11879702673)) (node (lf 69823216672815) (lf 117657945423896) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 1204359) (lf 1613893) (lf 100066161770526) (lf 1204359)) (node (lf 1237015) (lf 1744981) (lf 117661166649416) (lf 1237015)) (node (lf 8412490009117514285188) (lf 15973531814) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 846777897163456660) (lf 3424585) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 10134610055) (lf 14430036103) (lf 14362001443) (lf 10134610055)) (node (lf 7896026202252887867526) (lf 119311441649815) (lf 14362214486) (lf 7896026202252887867526)) (node (lf 828759099802173576) (lf 131407344681134) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12416639145) (lf 3457393) (lf 12416639145) (lf 12416639145))) (node (node (lf 112710479126669) (lf 1925325) (lf 11275305000) (lf 112710479126669)) (node (lf 8191210140077751713934) (lf 14967070875) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15906349229) (lf 16846119099) (lf 15906349229) (lf 15906349229)) (node (lf 12550824091) (lf 117657408552976) (lf 12550824091) (lf 12550824091))) (node (node (lf 14161207443) (lf 14966972615) (lf 12214599734) (lf 14161207443)) (node (lf 319523) (lf 122610177982670) (lf 319523) (lf 319523)) (node (lf 12282405043) (lf 3424537) (lf 12282405043) (lf 12282405043)) (node (lf 12819292335) (lf 10201563160) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 1597587) (lf 125908377215173) (lf 10603986974) (lf 1597587)) (node (lf 30238247673863) (lf 990910679573217476) (lf 13422690376) (lf 30238247673863)) (node (lf 11745435815) (lf 62129453998121) (lf 11745435815) (lf 11745435815)) (node (lf 170427993604118) (lf 3359063) (lf 170427993604118) (lf 170427993604118))) (node (node (lf 13356032135) (lf 12101532526851584983048) (lf 1925283) (lf 13356032135)) (node (lf 1261021641035644936) (lf 972895731106496662) (lf 1925216) (lf 1261021641035644936)) (node (lf 1532077) (lf 2056403) (lf 1532077) (lf 1532077)) (node (lf 12416622761) (lf 3359103) (lf 12416622761) (lf 12416622761))) (node (node (lf 96217938911367) (lf 1053962173398220994) (lf 109963242962996) (lf 96217938911367)) (node (lf 53328528793617) (lf 121510330736797) (lf 53328528793617) (lf 53328528793617)) (node (lf 11745419407) (lf 210015244501054) (lf 11745419407) (lf 11745419407)) (node (lf 12685107357) (lf 86871619387416) (lf 12685107357) (lf 12685107357))) (node (node (lf 46732801155093) (lf 16040714383) (lf 12214829110) (lf 46732801155093)) (node (lf 1859747) (lf 1585320401457250336) (lf 1859747) (lf 1859747)) (node (lf 12282388627) (lf 3375401) (lf 12282388627) (lf 12282388627)) (node (lf 105015642808479) (lf 98966515908636) (lf 105015642808479) (lf 105015642808479)))) (node (node (node (lf 11074117765) (lf 125908377182341) (lf 12080021539) (lf 11074117765)) (node (lf 100615985504407) (lf 990910679573102740) (lf 14227865684) (lf 100615985504407)) (node (lf 12282290311) (lf 1925347) (lf 12282290311) (lf 12282290311)) (node (lf 101717107859607) (lf 3318163) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 40134926082057) (lf 119310502125705) (lf 1335422) (lf 40134926082057)) (node (lf 102815008792731) (lf 14564384921) (lf 15301738596) (lf 102815008792731)) (node (lf 1532067) (lf 137454121795762) (lf 1532067) (lf 1532067)) (node (lf 12416622761) (lf 3506559) (lf 12416622761) (lf 12416622761))) (node (node (lf 7674638247921714299016) (lf 15906480325) (lf 125356405981236) (lf 7674638247921714299016)) (node (lf 53328528744465) (lf 1826911) (lf 53328528744465) (lf 53328528744465)) (node (lf 1450033) (lf 3227907) (lf 1450033) (lf 1450033)) (node (lf 12684992669) (lf 98966247473176) (lf 12684992669) (lf 12684992669))) (node (node (lf 117108525670547) (lf 114912724066449) (lf 14362001475) (lf 117108525670547)) (node (lf 88255274378863047984037892) (lf 129757741859012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99517816152213) (lf 3522857) (lf 99517816152213) (lf 99517816152213)) (node (lf 1548449) (lf 10469769244) (lf 1548449) (lf 1548449))))) (node (node (node (node (lf 1204357) (lf 1630403) (lf 10603487262) (lf 1204357)) (node (lf 117108525670533) (lf 14698602707) (lf 1032259) (lf 117108525670533)) (node (lf 125906229502117) (lf 15973761222) (lf 125906229502117) (lf 125906229502117)) (node (lf 846777897163571348) (lf 3506487) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 10134560903) (lf 14430052551) (lf 1597603) (lf 10134560903)) (node (lf 118209782145159) (lf 1540282755446259734) (lf 14228111444) (lf 118209782145159)) (node (lf 10920940892388331913224) (lf 130307833036972) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 855784546461073558) (lf 3539297) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 7379382255801213173892) (lf 12175328519692063703106) (lf 11275075624) (lf 7379382255801213173892)) (node (lf 7010483411371519295630) (lf 14967087323) (lf 1015920) (lf 7010483411371519295630)) (node (lf 12684992677) (lf 827445) (lf 12684992677) (lf 12684992677)) (node (lf 12819341499) (lf 92368640737296) (lf 12819341499) (lf 12819341499))) (node (node (lf 14161191059) (lf 14027448519) (lf 109963377180726) (lf 14161191059)) (node (lf 10805829777) (lf 69825498701855) (lf 10805829777) (lf 10805829777)) (node (lf 11879686313) (lf 3547567) (lf 11879686313) (lf 11879686313)) (node (lf 69823216672799) (lf 10201333784) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 1335431) (lf 55531042054213) (lf 109961766567966) (lf 1335431)) (node (lf 30238247673875) (lf 121510330785989) (lf 13422559304) (lf 30238247673875)) (node (lf 8412526040113556504708) (lf 130857051930790) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1499191) (lf 3457353) (lf 1499191) (lf 1499191))) (node (node (lf 13355835527) (lf 7896134315035445444742) (lf 786467) (lf 13355835527)) (node (lf 1253401) (lf 118211661586583) (lf 14362312790) (lf 1253401)) (node (lf 828759099802157192) (lf 13577312605488510992464) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1515703) (lf 3482023) (lf 1515703) (lf 1515703))) (node (node (lf 918828891648401540) (lf 1695939) (lf 11275321384) (lf 918828891648401540)) (node (lf 1318945) (lf 14698569883) (lf 1318945) (lf 1318945)) (node (lf 11879702695) (lf 138004414546106) (lf 11879702695) (lf 11879702695)) (node (lf 16845856923) (lf 9664462864) (lf 16845856923) (lf 16845856923))) (node (node (lf 14161240211) (lf 16040714439) (lf 125356540198966) (lf 14161240211)) (node (lf 1351843) (lf 122610177917086) (lf 1351843) (lf 1351843)) (node (lf 12550840499) (lf 3473689) (lf 12550840499) (lf 12550840499)) (node (lf 12819292319) (lf 10201579544) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 873787397950718084) (lf 125907571875973) (lf 10604118046) (lf 873787397950718084)) (node (lf 47832447000599) (lf 990910679573217428) (lf 13422788680) (lf 47832447000599)) (node (lf 12282306727) (lf 893035) (lf 12282306727) (lf 12282306727)) (node (lf 1396149973036613654) (lf 3424599) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 22541666230281) (lf 12101532530700077023240) (lf 1015843) (lf 22541666230281)) (node (lf 1261025489527685128) (lf 999917878962077846) (lf 917600) (lf 1261025489527685128)) (node (lf 1433763) (lf 2056371) (lf 1433763) (lf 1433763)) (node (lf 12416622745) (lf 3383707) (lf 12416622745) (lf 12416622745))) (node (node (lf 113811198828687) (lf 14027432133) (lf 116560312827956) (lf 113811198828687)) (node (lf 18143888220177) (lf 121510666338460) (lf 18143888220177) (lf 18143888220177)) (node (lf 16040452263) (lf 1720444884026638398) (lf 16040452263) (lf 16040452263)) (node (lf 103916399665309) (lf 10200834072) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 99516071190675) (lf 62128917192777) (lf 12214845494) (lf 99516071190675)) (node (lf 1351717) (lf 193520556703776) (lf 1351717) (lf 1351717)) (node (lf 6863008549520194945170) (lf 3424553) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1564861) (lf 100066027552796) (lf 1564861) (lf 1564861)))) (node (node (node (lf 13221601413) (lf 7822338331541218279556) (lf 12080930868) (lf 13221601413)) (node (lf 100615985488019) (lf 1761367) (lf 125358553464916) (lf 100615985488019)) (node (lf 6715398561535624495238) (lf 2056427) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 855785096552530086) (lf 3375457) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 92918464454791) (lf 119310502109321) (lf 98967321215016) (lf 92918464454791)) (node (lf 120409073901723) (lf 14564368585) (lf 15301836900) (lf 120409073901723)) (node (lf 1053944579064430754) (lf 1024101) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 12416622745) (lf 3539327) (lf 12416622745) (lf 12416622745))) (node (node (lf 7674638256168252850316) (lf 13758931085) (lf 15772057652) (lf 7674638256168252850316)) (node (lf 88521357631641) (lf 69825498701915) (lf 88521357631641) (lf 88521357631641)) (node (lf 62125695672361) (lf 3252619) (lf 62125695672361) (lf 62125695672361)) (node (lf 103915996946589) (lf 100065759117336) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 117110136283283) (lf 114912791199944) (lf 786499) (lf 117110136283283)) (node (lf 99517413531813) (lf 129757741858980) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916265447589) (lf 3244331) (lf 103916265447589) (lf 103916265447589)) (node (lf 1515697) (lf 125354795368476) (lf 1515697) (lf 1515697))))) (node (node (node (node (lf 1335429) (lf 1728707) (lf 92369580261406) (lf 1335429)) (node (lf 117110136348821) (lf 14430134419) (lf 1597566) (lf 117110136348821)) (node (lf 125906229436549) (lf 15973761190) (lf 125906229436549) (lf 125906229436549)) (node (lf 828761849185206420) (lf 3522871) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 11208302727) (lf 13490512007) (lf 14227767331) (lf 11208302727)) (node (lf 6715326495144419672198) (lf 119311441748167) (lf 14362083414) (lf 6715326495144419672198)) (node (lf 828759099802173604) (lf 1957999) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12416639157) (lf 3375473) (lf 12416639157) (lf 12416639157))) (node (node (lf 7379454317793297612932) (lf 1695949) (lf 125355600674856) (lf 7379454317793297612932)) (node (lf 8191210140627843104910) (lf 16846135515) (lf 1032304) (lf 8191210140627843104910)) (node (lf 11611185293) (lf 696373) (lf 11611185293) (lf 11611185293)) (node (lf 16845873339) (lf 100065222246416) (lf 16845873339) (lf 16845873339))) (node (node (lf 10403111059) (lf 14966989007) (lf 116560447045686) (lf 10403111059)) (node (lf 10805813393) (lf 69825364418591) (lf 10805813393) (lf 10805813393)) (node (lf 11879686289) (lf 3383707) (lf 11879686289) (lf 11879686289)) (node (lf 12819325111) (lf 125354526933016) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 1597575) (lf 117111747322053) (lf 116558836432926) (lf 1597575)) (node (lf 30238650343447) (lf 121510599237829) (lf 125357748158536) (lf 30238650343447)) (node (lf 1368103) (lf 62129454227529) (lf 1368103) (lf 1368103)) (node (lf 170428463505446) (lf 3490121) (lf 170428463505446) (lf 170428463505446))) (node (node (lf 11208417415) (lf 1646665) (lf 15301640227) (lf 11208417415)) (node (lf 10330320810210796666888) (lf 999917878962176198) (lf 14362329174) (lf 10330320810210796666888)) (node (lf 10994736881380318609442) (lf 13577312605488242360368) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 12416639145) (lf 3539313) (lf 12416639145) (lf 12416639145))) (node (node (lf 87420906365063) (lf 1794255) (lf 100067638165556) (lf 87420906365063)) (node (lf 53328528793629) (lf 16846119067) (lf 53328528793629) (lf 53328528793629)) (node (lf 16040468655) (lf 210015244632158) (lf 16040468655) (lf 16040468655)) (node (lf 9224227824150620029082) (lf 9664692240) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 7748434236364146507923) (lf 13893165199) (lf 15772074038) (lf 7748434236364146507923)) (node (lf 1368227) (lf 193520556818512) (lf 1368227) (lf 1368227)) (node (lf 12148170899) (lf 3522841) (lf 12148170899) (lf 12148170899)) (node (lf 12819226783) (lf 86871887822876) (lf 12819226783) (lf 12819226783)))) (node (node (node (lf 11074084997) (lf 125908377247941) (lf 10604216350) (lf 11074084997)) (node (lf 47832447049751) (lf 972894631594852500) (lf 13422805064) (lf 47832447049751)) (node (lf 11342766215) (lf 1941739) (lf 11342766215) (lf 11342766215)) (node (lf 101717107957927) (lf 3473751) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 40133852274697) (lf 12101532530700077006856) (lf 1335420) (lf 40133852274697)) (node (lf 1261025489527668744) (lf 14564384981) (lf 1015904) (lf 1261025489527668744)) (node (lf 1532079) (lf 1859763) (lf 1532079) (lf 1532079)) (node (lf 1515701) (lf 3441023) (lf 1515701) (lf 1515701))) (node (node (lf 6493974569610265067656) (lf 15906513101) (lf 117659824472116) (lf 6493974569610265067656)) (node (lf 53328528777241) (lf 121510666272924) (lf 53328528777241) (lf 53328528777241)) (node (lf 16040583343) (lf 3162371) (lf 16040583343) (lf 16040583343)) (node (lf 12685058221) (lf 10939990040) (lf 12685058221) (lf 12685058221))) (node (node (lf 117108257235091) (lf 62127843385361) (lf 14227767363) (lf 117108257235091)) (node (lf 29139809902597) (lf 1876195) (lf 29139809902597) (lf 29139809902597)) (node (lf 1482805) (lf 3457321) (lf 1482805) (lf 1482805)) (node (lf 1564849) (lf 109961632350236) (lf 1564849) (lf 1564849)))) (node (node (node (lf 11074183301) (lf 8412634141899923931268) (lf 12214255651) (lf 11074183301)) (node (lf 118208171532435) (lf 188022797295686) (lf 15772319828) (lf 118208171532435)) (node (lf 1384489) (lf 1941613) (lf 1384489) (lf 1384489)) (node (lf 855785096552530070) (lf 3440993) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 110510650499207) (lf 972888033719779464) (lf 100066832859176) (lf 110510650499207)) (node (lf 981886983818403986) (lf 14564368537) (lf 15301853284) (lf 981886983818403986)) (node (lf 11879686309) (lf 1024085) (lf 11879686309) (lf 11879686309)) (node (lf 1515689) (lf 83572547584016) (lf 1515689) (lf 1515689))) (node (node (lf 7674638256168252850312) (lf 15906611405) (lf 12080513076) (lf 7674638256168252850312)) (node (lf 88521357631633) (lf 69825498701911) (lf 88521357631633) (lf 88521357631633)) (node (lf 62125695639569) (lf 3449251) (lf 62125695639569) (lf 62125695639569)) (node (lf 1564735) (lf 109961363914776) (lf 1564735) (lf 1564735))) (node (node (lf 99516339658901) (lf 14430150867) (lf 15301640259) (lf 99516339658901)) (node (lf 99517145063557) (lf 125909249589412) (lf 99517145063557) (lf 99517145063557)) (node (lf 101716973625493) (lf 3309867) (lf 101716973625493) (lf 101716973625493)) (node (lf 855787295642878112) (lf 10469900316) (lf 855787295642878112) (lf 855787295642878112))))))
set_option maxRecDepth 65536 in
private def p1561599 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdae1b583b1073d 0x62a265c16b033d 0xd4a266c08301fe 0xe4c15244cf83ca) (w 0xb8405a836906ce 0x134e17082a489a3 0x6d60ec81b50309 0xe0226ac3b50725)) (q (w 0xb9426744d7876a 0x78c088818e89b3 0xdc41be80fb025e 0xd5c1ad835906ba) (w 0xcdc18340018002 0x44604a80b081f7 0xd4a1abc4d506d1 0xd661ca835f076e))) (q (q (w 0xa54010807b0029 0x20400a435b8526 0xed41d9435d80ea 0xdf604884d286e3) (w 0x4f2269c1bb0691 0x11520f4c1e903de 0xe720f7c453057a 0x13761d984db876a)) (q (w 0xc2226dc4db0725 0xe8c1d044df822a 0x7040df83d88743 0x138e07e813c89c3) (w 0xe9a272c1650279 0xe6c1c844e7876a 0x4be097824506fe 0x52122c16f0309)))) (q (q (q (w 0x3f40c5437f80fa 0xb4416982528723 0x8fc12a82408737 0xb0415d848a847f) (w 0xc2e08a830a89d3 0x13ae07680ef0251 0x4aa273c4e70765 0x96412944ed822e)) (q (w 0x3f409644ef858a 0x4dc0ba416582ca 0x3bc0df81b7023a 0xb1c19d806909e3) (w 0xa5414b825904a6 0xd32279c19b0922 0x47419d8137058e 0x8414981bf09e2))) (q (q (w 0x66c2798061002a 0x9fc24880ef0562 0xe6c1ad44f38692 0xdfe044837e86b7) (w 0xbec1cdc33d091d 0x94c12f8259092a 0x125212fc491058a 0x94c10b848f067a)) (q (w 0x54031833b0592 0x97c14a82930042 0x8b4244827f09e6 0xcc07782050922) (w 0x21414d425f8602 0x94c00a82d3041e 0x2161ad82810506 0xa52107c1c10691))))) (q (q (q (q (w 0x7fa140c29709de 0xac2162c151029a 0x96c192448f8502 0x9ac16582ea8923) (w 0xbfa062c0c9018a 0xd041ed42138426 0x6dc1a442cb87d6 0xb2c279c2bd09df)) (q (w 0x84030801489eb 0xb2414982950562 0x123a27bc27f058e 0x65c278806900c6) (w 0x4dc1a6406984fe 0x13820cbc0ef023a 0x9fc1ad448f823e 0xcc0778205045a))) (q (q (w 0xedc1d8839486b7 0xd240db82ca89f3 0x13f61d8838a89f7 0x140611a84ff873e) (w 0xec41c1450385e6 0xe0e1a9818f076e 0x141616f8393053d 0xd9c283c39d05dd)) (q (w 0x9d4284c2df0a0a 0xbfc0a483248a17 0x524096450d85f6 0xf7a0a4c3250286) (w 0xf8c11084f50a16 0xdd227ac4fb056e 0xd321bac3a90762 0x5cc19d819f0392)))) (q (q (q (w 0x13d627a83e889f7 0x1432271c4e3030d 0x5ac0c3450b8436 0x13d627a83ec8a1f) (w 0x4f2288c2df053d 0x13741a9451382da 0x1be0b7806e89bb 0x4b417f81430921)) (q (w 0x12460dd810105fa 0xcea28ac0790029 0xb3c1a6451782e2 0xab41a484f10676) (w 0x31c06480670556 0xe8417742ad8066 0xb3e26c82e50776 0xe141ccc3a30731))) (q (q (w 0x19e03380aa870b 0x54122c0790489 0x5c409e44f1899a 0x146e19f83ea8a33) (w 0x13d627a851d87c2 0xe0e17281e50705 0x147e20a837d0955 0xdf4290c4db05e1)) (q (w 0x314205452381a2 0xbcc0458095019a 0xe4c1cf837d054a 0xe241c5836706be) (w 0x9d401d8313046a 0xe140c945258442 0x149e04a82a5070b 0x149a292c2df0a49)))))) (q (q (q (q (q (w 0x244268452785be 0xde41d1838e89a3 0xdba1d1c123046a 0x14a605b836f86ca) (w 0x118a295c27905e5 0xd405a452d836e 0x46428c819e8a5f 0x92c27d451981de)) (q (w 0x8c00a821d0492 0x60a125c2fb05fa 0x72419d44fb82d6 0x3bc09e851902e2) (w 0xd941bd45318232 0xd961b2838686f7 0x13341c3c16f0029 0x44c09e4533830a))) (q (q (w 0x9d418982348a6b 0x13ea29cc03b0a6f 0x132c29881f5020a 0x6412d821c8a77) (w 0x40424882fd05fe 0x143e0d4850e8a7b 0x14fe01d8537098d 0x14dc11983110975)) (q (w 0x76427842338076 0x15060e8813c89e3 0x150e23283830819 0x7560ee81d50279) (w 0xe1a0eec1bb0a66 0xe1e0c5818501fe 0xc7419a81c709c5 0xeae1d683aa866b)))) (q (q (q (w 0xc3c17a84ff0461 0x612106c275041a 0x5c0234231803e 0xc3e0a28184808f) (w 0xdb4271c3ad0719 0x14ce0d484fa89ff 0x6522a2c1a90995 0x3dc0004195811e)) (q (w 0x3de07282ac8003 0x100425e80d70419 0x88410284f10a7a 0x83626184950516) (w 0x834156c34708c1 0x1314180803301de 0x7940ca420d844a 0x57c1e780f7082e))) (q (q (w 0xd8c1c083790246 0x5441c4838f06ce 0xec29b813702a6 0x834225811d0626) (w 0x3bc11083490552 0x13241808033021e 0x13142618225092a 0x3e4000419588e6)) (q (w 0x6540db82ac8003 0x52c0f681fe832b 0x334068824b082e 0x1cc07c80b7097a) (w 0x6b424a803b0516 0x11840eb853280e7 0xaac153853100e6 0x48c07a815b0692))))) (q (q (q (q (w 0xd8c1b683790242 0xe341c781ad06c2 0x112c189803b0a6e 0x130c2628195022a) (w 0x814112833f092a 0xcc08780ef0442 0x1002039c4f50602 0xe1415140b783b2)) (q (w 0x43c1108473012a 0x61400f851481f3 0x5ac0d481d50a66 0x7561a184bc832b) (w 0x1940308531020a 0x14cc0c2801f002a 0x130c0d4816b0602 0x83610280ef0066))) (q (q (w 0x71c2a2806b0675 0x41400a813d038a 0xd0c25e82ff020e 0xd241618239041a) (w 0x81408c81a902d6 0xa2c180803301de 0x13d407c84c300e6 0xdda039c073095a)) (q (w 0x8361b680f9875a 0xbc2039c0730559 0xb84291423981ae 0x1ce19f80728497) (w 0x65607781190329 0x77607781dd0239 0x12bc07083830821 0x14421b0c10f058a)))) (q (q (q (w 0x10621bbc2df0a42 0x12621c2c4af06fa 0x2261c225057a 0x23404981e102ba) (w 0x64c0c781230242 0xd9c1b1838106f2 0xc4c29b8389071e 0x9fc15840018076)) (q (w 0x24e15e8348811b 0x5bc14c80190029 0x5040c3812d0672 0x48e1bf838701fa) (w 0xcec07f82830029 0x48c289837f030e 0x93c12881dd05ae 0xadc15e822d048e))) (q (q (w 0x6ec1c38349066a 0xdfc18081150226 0x48e10280ef0066 0xfc406b83770899) (w 0x884102811d032a 0x4b6224803301de 0x41c0a0c33d088d 0x81419d8283002a)) (q (w 0x8141bf8187069a 0x3220aec4490896 0xedc26c840703f6 0xb7c152839506be) (w 0x5740b780ab089a 0x9ac137824f0442 0x10fc04a8205045a 0xe7417840ab8886))))))) (q (q (q (q (q (q (w 0xe4c06d836702bb 0xb7c02d82a5078a 0x11c00a844d0036 0x2ac0c2818b02de) (w 0x53408c843f012a 0x994096813702a2 0xadc221822d04de 0x13d418082210692)) (q (w 0x814077803306fe 0x2ae0db812309e6 0x125a096c21b05fd 0x1494208418f8a86) (w 0xe4c1c2851f0706 0x63c119838906ce 0x149426441dd8442 0x8ce2568495098a))) (q (q (w 0x31c14c820b03b9 0x7640fd82d7017e 0xce40b78015025a 0x93c123837f030e) (w 0x776102822d04d6 0x14441ac81e50829 0xcd611082df0a4a 0x12ac2088275059d)) (q (w 0x35c2684335866a 0xcd425784030832 0x8cc1cd82210076 0x7640fd80bf018e) (w 0xcec1418015020e 0x814116826b049e 0x13cc0db81dd02f2 0x4dc0a981510232)))) (q (q (q (w 0xcc18084f50156 0xa8a0eec0ef021e 0xd340ee42338726 0x814116824f026e) (w 0x4e6019813909e6 0x11c4234852508e9 0x2ac27a813908ca 0x13cc08c815102a6)) (q (w 0x77615b84ee8273 0x149420a41398272 0x92e110824b0832 0x63c125836108d1) (w 0x8c14c82d701c2 0x62c19c816f002a 0x93c0db81ff030a 0x4e40ee822d048e))) (q (q (w 0x5440a6811909e6 0xdfc27a810f02a6 0x2ac10280ef0066 0x4e601d80b48157) (w 0xaf411682510a81 0xd240c28145056e 0x4740d4816b0a1e 0x8141bf81230156)) (q (w 0x8ca055c03301de 0x8842934123812a 0x130c29c8488829b 0x43c1108389029a) (w 0x12840db8349094a 0x46423381130882 0x53627a80730156 0xc4c01d815f0745))))) (q (q (q (q (w 0x3dc24483c904ea 0x88424c84c30552 0xd2424f8301021e 0x54c09b84a1036e) (w 0x13d4089844102a2 0xd9c1d984d9081e 0x46423384a5029a 0xd9c09180730156)) (q (w 0x88408c8467029a 0x3de055807309ea 0xfe41b380d702b9 0x88410281950a0a) (w 0xb7c24f84f50066 0x48e03980ab094a 0x14f40a6c33d0939 0x5320aec4a3093e))) (q (q (w 0xa9c0ae811d0a76 0x81424c84c30556 0x127c180803301de 0x2ac25181b70692) (w 0x5320aec0f700e6 0xb0c08e823b0922 0x3dc0ae829d0246 0x127c25181b70692)) (q (w 0xc0401980ef0156 0xd0422a40ab80e6 0x3de03984a30156 0x6fc22580010989) (w 0xd0426084350902 0x65a000c10f0442 0x6fc034833b09ee 0x814000846f00d3)))) (q (q (q (w 0x9fc15b803301de 0x8a415b825f0692 0x1cc27a8301044a 0x149c239400181ee) (w 0x13d40008341095a 0x212000c221021e 0x3bc102822d057a 0x12402e40858066)) (q (w 0x89415b835a8247 0xd042644085810a 0xbca000c00102bb 0x63e16f82a509b6) (w 0x3220cac4ff0169 0x105c04580cd03da 0xe7c1be82a505e6 0xe2c1b3835f0726))) (q (q (w 0x9ac13a85390712 0x8b424a82df04de 0xd2415b82bd095a 0x132422581ad098a) (w 0xcc11082050682 0x408a80f709ea 0xa0c0b9833a832f 0x22c06484088497)) (q (w 0xa941be80cd03be 0xedc1cb82f306a6 0xe341d883ad073e 0xb7c13a85390716) (w 0x114c21e846308be 0x13d4110819708ae 0x8a4137826b0156 0x19c06442998446)))))) (q (q (q (q (q (w 0x3440ef8409018e 0xa940c78359019a 0x118c22f82df04ea 0x114c22b844f012a) (w 0x88414c81150002 0x9ac05584f50066 0x19e111822904de 0xbc403885290749)) (q (w 0xac401d82db0502 0x9fc0d7819b087a 0xcc102822d056e 0xfcc06b806908ba) (w 0x97c0cb845d010a 0x8b413f82b70692 0x13d4180820501de 0x3dc03380730156))) (q (q (w 0xb7c23140698066 0xed406b839d05e2 0x254042823307e6 0x4227845708ba) (w 0x19c05584f50442 0x6b407b8069044a 0x3dc03482bd0692 0x19e15f820e8003)) (q (w 0x1322034c1c10001 0x88424a82750a12 0xaec16084ad098a 0x1ce00080690692) (w 0x1312042c2bb0691 0xafc1a440ab8626 0x65e160834881ef 0x8ce1c083b506e5)))) (q (q (q (w 0x412fc2bb041d 0xa660e180f68503 0x72e0e681cb0675 0xd220e6c34100e5) (w 0x26405f42a3837a 0x115204cc0c9018e 0x73403982a5867e 0x736000806901ee)) (q (w 0x5ac26581f50309 0xc060eb854085af 0x103a039c33f00e5 0x334071818f012e) (w 0x5ac233811d058a 0xd741108387030a 0x63e102803301de 0x119c1678099081d))) (q (q (w 0x7ec0fa813d0232 0x63c0eb81d903a2 0x129424484a104ea 0x3dc07780730932) (w 0x9ac127825100d2 0xa8c160822d04de 0xa041028001039a 0x96c17e40018066)) (q (w 0x425c406985fe 0x26600b824280e7 0x67a0c7c2c30691 0xd2204dc1b10136) (w 0x88c16141b1856e 0x139c19741cd8452 0xbdc18441d1869e 0x5ac118853283af))))) (q (q (q (q (w 0x74c0ed813c83eb 0x5b4085818283a7 0xcc0d041db8266 0x9b419541fb8062) (w 0x8c617b83068447 0x133a121c3b10751 0x90c1c5425185ce 0xe413b82370662)) (q (w 0x9de0ec818a8487 0xa82140c1190339 0xb9c12882a389f2 0xa41844251812e) (w 0xcd619b8182865f 0x68219cc337030d 0x57c1e843598236 0x13c02f435b898e))) (q (q (w 0xd76083818680bf 0x6821afc1550339 0x5460b584cb02a2 0xfa2187c30f030d) (w 0xc021b0c3bf02be 0xbc0ce43638232 0xdce17b830486cf 0x3b400d81470215)) (q (w 0x5d607881748037 0x8b218ec31d0699 0x81c144422d840a 0x876101821c8513) (w 0x47210fc203043d 0xc64195411d81de 0xc9618b83248657 0x422085c0ed0215)))) (q (q (q (w 0x3b4086410981da 0x88e18c8222821b 0x59203fc07f0369 0x6a40fa41658366) (w 0x7d60d78348836b 0x5221a6c2b90691 0x4ec0ed4149862e 0x76e0af82428277)) (q (w 0x52121c24d0029 0x80c00a4207840e 0x93621180148407 0x52102c2050029) (w 0x11e400a42098412 0xdde2418014862f 0x94a00ac4870029 0x109412940138026))) (q (q (w 0x26004825286f3 0xde2007c00f04a5 0x3a412642538866 0x8260798208849b) (w 0xdda18bc429062d 0x10ec00a4377886e 0xde628c81a2802b 0x6420edc31303b5)) (q (w 0xc1a1bec3bd06ca 0xdd4198437f822a 0x57c01a8279024a 0x5b400f8182806b) (w 0x9d411b413b8276 0x5b409d81848663 0x59c0b1813c8277 0xf1c07383f482c7)))))))) (q (q (q (q (q (q (q (w 0x67e0f6819e82cf 0xd560f282e506a9 0xdd60f681a703fd 0x39e07380e10785) (w 0xd4a047c08f0321 0x69c0c2438186e2 0x8c101438382d6 0xe1e0448376870b)) (q (w 0xbd21c2c0ed0709 0x43c090438b8a02 0xdb42718236871b 0x7640438382871f) (w 0xa5c12c821e8707 0x6a40d84393852a 0x13ec0da810a872b 0x83409043978352))) (q (q (w 0x9fc15b8294873f 0x83610680b48747 0x3c607880ed0305 0x128a1b5c36b05e5) (w 0x12f21d4c49d067a 0xea41d6c343067e 0x2d20eec1dd0753 0x8ac15943b186d6)) (q (w 0xe021dac0a30767 0x55408e438183be 0xc721dfc309060a 0xa1c10342c7858e) (w 0x486119812087e7 0x774119c33d0951 0xcaa0eec1dd095a 0x884157441584d2)))) (q (q (q (w 0x1ce03983068847 0xb5616c824905a9 0xa8216cc027065d 0x1096178832f89b6) (w 0x10a60c3830f0215 0x61828001060d 0xc7c219c2f705f5 0xd7e0ab835e887b)) (q (w 0x1512223c11b03ad 0xbc21b3c16b06ce 0xbdc000444989ba 0x11be1a7832708bb) (w 0x7fa23cc4e70659 0x2320b1c0e502c6 0xbdc19d408d856e 0xa4c01082948907))) (q (q (w 0xb840678424890f 0x6e4080818a893b 0xac413582b28983 0x130e0db818484d7) (w 0x23a23fc33d08fd 0xc4158408f83ca 0x79613f82b7055e 0xad41338285001d)) (q (w 0xae4120823f0566 0xbfa11fc027005e 0xec2814267843a 0x12041a08450850b) (w 0xdc05a4451836e 0xa561418294806f 0xc92267c2f705fd 0x11fc24044d18296))))) (q (q (q (q (w 0xeec1a7832708ba 0xb7c100829f0732 0x11da100c48508fa 0x11ec22881b1067e) (w 0x8fc18442018402 0x120211fc225077e 0xbdc11f42018402 0x4a608b8128847f)) (q (w 0xbb214fc1150341 0x1d40c342ed8492 0xa4417f40758202 0x240098316830f) (w 0xfca18bc49f001e 0xad615a82b10456 0x13921f9c14f0655 0x8c084445182c2))) (q (q (w 0x11ee17b84de88ef 0xafc23ec33f084d 0x120608a819c88ff 0x6d40c280610499) (w 0x10c40748362890b 0x6a40b5802f090a 0xb9c068844886c7 0x934052842b085a)) (q (w 0x10140da818500c2 0x7ac0f684390602 0x3a41b1819d03be 0x2960d4816b0862) (w 0x2940a884310601 0x10ba126c0e90352 0x4f408282e7867a 0x544074854503ce)))) (q (q (q (w 0x9340c18431014a 0x29621a81a902d6 0xf540d4847f0691 0x8c2052c435014a) (w 0x2540c940e98232 0x60e0de808482a3 0x11f2118c25b0439 0x6dc1a48435056e)) (q (w 0x3dc0a883d4849b 0xd940db833f084e 0x29420f80eb077a 0x296126842b086a) (w 0x10e4075c2df069d 0x934215842d014a 0xc9c22e82e6814b 0x2962168435014a))) (q (q (w 0xc1c0a8c26d0459 0x2941a0841a849b 0xb9e0b8819c814b 0xd9a052c0a50869) (w 0x6e403a43638352 0x3de0de80f680eb 0xa8203ac16f00e9 0x25405941b986ae)) (q (w 0x32c06e80be8167 0xb8425740bf8192 0xb7c20c40cb85ca 0xfba065c0cb0822) (w 0xf0206cc3c301b2 0x34e06c80cf01a6 0xf8a052c0a5025d 0x128206cc2b7057e)))))) (q (q (q (q (q (w 0x68206ec3e9057e 0x70c042412f81f6 0x70e17b837e810b 0x49a170c2b903e9) (w 0x14d200bc12b002e 0x8ac184435781de 0xa41164365822e 0x29619180a48053)) (q (w 0xc8e17e847705f5 0x2c018802d017d 0xc6400084b2817f 0xb7c17743198636) (w 0x46c184431b84ea 0x4f618c813c86cf 0x142a0f4c31903d1 0xc641bc437f8632))) (q (q (w 0xef618c849086f3 0xc021e0c3190a19 0xc640e943018632 0x2618c800883a7) (w 0x4a007c319001d 0xc640b140138632 0xf0e18c845082c7 0xd5a11fc319047d)) (q (w 0x76420143198632 0x7a41e181fe86af 0xfbe08084ce87ab 0x7c60f981f10279) (w 0xf520f9c1e70279 0x30e06183d58176 0x7fc13081690099 0xf540f480c30182)))) (q (q (q (w 0x3060f581f2809b 0x30e23d82230385 0xc1a0f4c24d0611 0x55c11141f38446) (w 0xcdc0d180fb09be 0xe44026424d8342 0xdda130c1d9099a 0xc92020c0430082)) (q (w 0xbfc17e804384b6 0xbf40a580428723 0x404260833905fe 0xce611882fc8087) (w 0x10c040812906ed 0x12f408080750082 0x63a020c33f0686 0x106020829d0516))) (q (q (w 0xbfc17e80210461 0x1d619f84728087 0x62c0b680fd0279 0x8f41de4081830a) (w 0x63e17b83ef0253 0xd22052c3210149 0x1061d68041031e 0x1040c7c33f08c1)) (q (w 0x8c61c780b48083 0x10211ec21d0781 0x4541264041837e 0xc8608a81e8849b) (w 0xdda126c1af0499 0x10f21c7c09d0142 0xb9a1d6c32d0416 0x1020fbc3c303ee))))) (q (q (q (q (w 0x8ec0954041868e 0xc3211dc11509be 0xa8c1aa430d845a 0xefa04bc2df012e) (w 0x36c297415182a2 0x6dc0d6844e8547 0xf56138845c86ab 0x85610a810705fd)) (q (w 0x4aa017c02f0611 0xc22202c4eb0786 0x14402c41f383e6 0x105409e832b0092) (w 0xb34144404981be 0x5c428b81cf00da 0x14c0ac830c80a3 0x3c4040405380aa))) (q (q (w 0x1b60d9826080ab 0x292040c1fd03ed 0x54c02940a5862a 0x136070804c80a7) (w 0x2ca036c0e100d9 0x53c09e40b38076 0x2f605e81ce81bf 0x30a050c0a10029)) (q (w 0x7c14d40c382ae 0x137a078c21b025a 0xa820a9c3210062 0xcbc17941cf89aa) (w 0x40c09641f785be 0x81426f41fd85ee 0x30c0e142618412 0xb7c04a81ce8187)))) (q (q (q (w 0x3c00982028387 0x3e10d821704a6 0x7a2009c0310345 0x3600680ef01e6) (w 0x8d202cc04f00b1 0x35c0884195832a 0x73e0b681628223 0x282036c08700d9)) (q (w 0x95417d409d813a 0xb9a050c27d04ae 0x67a0f3c40503ce 0xcc08e419f835a) (w 0xf22019c307060a 0x11409540398072 0x81c157411d802e 0x55c0974207840a))) (q (q (w 0x86e098811906f2 0x1520a4c0190291 0xc2211ac1b30602 0x84a129c0ef01e6) (w 0x108a109c0f301da 0x3b4034425585b6 0x7841a8428981e6 0x3cc07781f283c3)) (q (w 0x55419540ef826a 0xa5a079c309060a 0xc042614135856e 0x824079429782d6) (w 0x8260778243040a 0x129201fc03f00b1 0x132202cc46301ee 0x9d4263429b867a))))))) (q (q (q (q (q (q (w 0xf601e84ec859b 0x40414dc29b097d 0xdbc1d282f485cf 0xb9e173846285f7) (w 0xb3404a82fb0169 0x125c25c84af0076 0x5f41a482bd056e 0xe340ce42cd889a)) (q (w 0x2a41b681f101f2 0x1400180b5053a 0xbe4188810b03ba 0x5f40a280f50876) (w 0x22c226803b02f2 0xd7c14b40a987da 0x5e405484bf08ba 0x10ec16b8093092e))) (q (q (w 0xb3423a817d0302 0xd5a054c4b907da 0xfb405484b901ae 0x11d41cf81108153) (w 0x682085c10f0236 0x75c14d409d813a 0xdb4271853f0442 0x42c04e84750222)) (q (w 0x113424b803b0972 0x42e18984c6813b 0x5ec2018015013a 0x21c03e808902fe) (w 0x125c22680f500e2 0x27615b84af057a 0x42e15e810b092d 0x4940ef816306b5)))) (q (q (q (w 0xdb426b80f90322 0x11d404a80b506d2 0x10ec0c2816d02d6 0x3d408581b70076) (w 0xaf424b82b7095e 0x2761f6809d089a 0x11a05ac20d0249 0x58c0ab804905b2)) (q (w 0x61419b816d0002 0x100c1e881b7010e 0x10ec04e80d701b6 0x11e1f684b9057a) (w 0x344024c03b0761 0x131c13a844d0122 0x11c20c80cb0972 0xadc24b84b9095e))) (q (q (w 0x14b41a483ed057a 0x118c02c82e70152 0x4840c94047894a 0x27c051801480b3) (w 0x8c00f8134813b 0x574023401f84fe 0xc1413882ae8047 0xbe01783be808f)) (q (w 0x2616982d10011 0xa12054c34b0179 0x1cc1b940bd81ae 0xbdc096407385ee) (w 0x88c09740cb88b6 0x81a07cc2ab0436 0x27e15a80a3013e 0xbf417f825b0291))))) (q (q (q (q (w 0x11bc22d40a38206 0xe741b88103867a 0x446230831b0217 0xdaa085c10b08c1) (w 0x48606d82a304f2 0x49604a82df0541 0x11841cc83bb0205 0xd54231812505be)) (q (w 0x114a081c1c107b6 0xcf42304125847e 0xbbc13a8124826b 0x4d422d845f0216) (w 0x115c23181bf035a 0x4d4065410b8206 0xb6c04f82a5003e 0x42c20e82e50812))) (q (q (w 0x1184231810308ae 0xdf41a9401f8692 0x118419f81ee813f 0x115c16f81108197) (w 0x32c0c78455056e 0x7e22f801f08c6 0x32e16f8095013d 0xcea00fc01f08b1)) (q (w 0x18403182b10592 0xadc13f82ae80c7 0xb9406882f28207 0x44612382ec8217) (w 0xd92092c0db0a55 0x184102413585ee 0x23608181e5011a 0xe8a01bc0db006d)))) (q (q (q (w 0x9fc15b8487011a 0x36e0ab832a811b 0x7600e825d0439 0xd9a01fc27b007d) (w 0x52c2994145844e 0xc1a0a4c10505fa 0x1440c2819901b6 0x66c037417982d6)) (q (w 0x692037c16b030a 0x3a608c80e902ae 0x69413681c502f1 0xccc0b582f70612) (w 0x1ac03282870506 0x7140cc818482f3 0x5f41c8417b82d6 0x4cc17b80510996))) (q (q (w 0x1ac14382830666 0x5ec0bc830680a3 0x14617b806500a2 0x19609b82f703e5) (w 0x184265817f0721 0x71c0e4806500de 0x4cc028833b0396 0x4f2028c16b05ee)) (q (w 0x4417b81190292 0x36c0d2406580a2 0xc24136816b00c2 0x1ae17b8065060e) (w 0x41417e814b0311 0x4f40d4835e80df 0x194183806b00de 0x5ac17b801100a2)))))) (q (q (q (q (q (w 0x854021835c8023 0x5141014051820e 0x1bc17f80210086 0x440b582f7020a) (w 0xc240d481fa8043 0x1960b582f70236 0x194102824301e5 0x142032c01105ee)) (q (w 0x5ac17b80650352 0x84c006405181de 0xbfc0968202801b 0x46c102810700cb) (w 0x4417b8307060a 0x822035c051001a 0x196032806f820e 0xc2401880e90445))) (q (q (w 0x5ac17b80650236 0x1ac028800d0022 0xbdc0088064801b 0x8ac1b3405181de) (w 0x86419282fc80cb 0xbdc101838500d7 0x3a403782fe81d3 0x14400882530042)) (q (w 0x1be17b800d00ca 0x814083806b05fd 0x19402880110042 0x46006806f05ee) (w 0x1c076828904cd 0x14403782250022 0x1e17b800d00ca 0x3618e824f0655)))) (q (q (q (w 0x4603c80830411 0x86131825d0865 0x14611181370639 0x1ae123824905d5) (w 0x41c0c2816f0411 0x2ec063406f8316 0x11e114804680f3 0x20e06081ab0901)) (q (w 0xbdc1f781010671 0x69c060819c8177 0xfe025803e8183 0x105a025c07b0529) (w 0x60c25640c7833e 0x3b60d884ac81d3 0x2460458091018d 0x6cc09581650631))) (q (q (w 0x8ec07c8028818f 0x137c1e1840504da 0xcdc0b880fb03ea 0x67a014c115035e) (w 0xeec1a74105871e 0xfac04a82a10732 0xb7c0db83490582 0x12dc264845d064e)) (q (w 0x8b401880c4825b 0x88c136805302ae 0x91c001823c80a7 0x31617b80f3077e) (w 0x105c071c0e300a5 0x65c2648097018a 0x634145829d037a 0x117419382f7055a))))) (q (q (q (q (w 0xab204bc4b703aa 0x13ba096c1d5025a 0xa7404b812d0586 0x12da04bc2ad0516) (w 0x6d4082412d884a 0x35c06880b7082e 0x11840b58091025a 0x11cc1a384b705be)) (q (w 0x26a082c4c9012e 0xe042a2409b83da 0x1274178808b073a 0x100404d8417019e) (w 0xb7c230816b00fe 0xfac1a384b70992 0x10404b8473020a 0x1fe0df83488083))) (q (q (w 0x3dc251804101d1 0x26e08a81e6812f 0x2a60b1816d0151 0xa02067c07d070d) (w 0x5ac0d380e983d6 0xa5c08d80ce81ef 0x2ba067c43701ee 0x24c24a803b0372)) (q (w 0x132418782df00e2 0x12dc06b80cf0182 0xfac22584370122 0x10040b581a7012e) (w 0x11ca048c4730706 0x24604884ad072a 0xe241d383ad046d 0x132426281c304ea)))) (q (q (q (w 0x2be25b845d064e 0x58c0ef84dd0635 0xf3c06b80b70276 0x9d420b81210092) (w 0x1324262825105be 0x2bc25b8095086e 0x6dc24a803b0156 0x25c1f580910896)) (q (w 0x6dc07681b70126 0xcd40c3818a8123 0x454061819c8157 0x2de0ef8448815f) (w 0x1284060c33f0081 0x124c15c82bd0956 0x10425140c389de 0x73c2614041895a))) (q (q (w 0x7a067c08703b2 0xd0426240c38186 0x25c1f540c38186 0x3b60118532812f) (w 0x40407bc341003d 0xcfc233410588e6 0x41426782910243 0xc92082c34908e6)) (q (w 0xbdc26782fd042e 0x48a0a2c109025b 0x4c420a832b04e6 0x6dc07b84728247) (w 0xbc1d941498692 0x1d4233402f8456 0xfbc09480ba80eb 0x5540e9412985ee))))))))) (q (q (q (q (q (q (q (w 0xf4091804d03d2 0x59c20583f502d2 0x4940858239078e 0xb7c13a83bb0742) (w 0x11d4082847101d6 0x41938421037e 0xf740fe82f708d6 0x11a415e8465057e)) (q (w 0xf60a48075056e 0x33406880c90815 0x88c1c580db02b2 0x8840e682a90556) (w 0x11c406282750626 0xadc17b846b0002 0xf7415c84650076 0xf421f81490576))) (q (q (w 0x119415e8120807b 0x3ac1dd83a10636 0xf4234847508e2 0x419384730292) (w 0xcc201ec2f708d6 0xc9c13a8313075a 0x111a026c2f70002 0x932009c11b0026)) (q (w 0x34125407582a6 0x514099813105ee 0xc941914105800e 0x4139832a8217) (w 0x9a413e411b85ee 0x48408d805a8243 0x120a08dc2f70002 0x1941c28173050e)))) (q (q (q (w 0xeac026406585ee 0x48e1db83b909fa 0x111c1bf81050485 0xbdc1958223048e) (w 0x4c116410581de 0x464194815703ae 0xd2415b8093020a 0xd040204013835a)) (q (w 0x4640eb80f9020b 0x1c00f81ad0692 0x3e617b80010026 0x1c082c105003d) (w 0xf240ed84888233 0x46c1a384410942 0xbf400c831f0286 0xd34032823d003a))) (q (q (w 0x4cc105800d0232 0xcac123810b0782 0x1c00f801301f2 0xf40d682f70002) (w 0x3bc01480ae801b 0x1c07b4013835a 0xf4009800c800f 0x1e00384b6801b)) (q (w 0xf2009c341096d 0xfca003c00d000e 0x137c183823b04da 0x202006c115035e) (w 0x20a00ec11501de 0x3f4082402981de 0x45400e81270052 0x3419b82e10126))))) (q (q (q (q (w 0x1d2006c1af03ea 0x68c19b84df0556 0x7d408a81af033a 0x51c0fc805c8053) (w 0x4340e28054807b 0x984030803d027a 0x49c0958025008a 0x454077801d002e)) (q (w 0xa7c06d8273082a 0x55c11184df066e 0x6bc003800d0052 0x11605c809a802f) (w 0x137c19b829f002e 0x7d40d781570446 0x20a00bc00d0052 0x74093811d007a))) (q (q (w 0x4540d780ef008a 0x8b413782650052 0xc400681f50556 0x5c185812f01f6) (w 0x11b2006c1af022a 0x5e2398007067a 0x6dc07b400d801a 0xa623c80ea803b)) (q (w 0x140a018c33d0975 0xacc158822105b6 0x12412a8194807b 0xf601d803d0116) (w 0xf9a022c1ad002d 0xea202ac3eb067a 0x17600380450362 0x5ac0da80e90601)))) (q (q (q (w 0xd041a284bc80c3 0xcfc0204065800e 0x33417a40758516 0xb7c05b83628103) (w 0xc0403e80ed0412 0x5ac03080e90852 0x34a041c0ef0516 0x94015837500ae)) (q (w 0x82400d813f06b2 0xc0403e83970a66 0x18407483830852 0x3bc04180cd02d6) (w 0xcfc0a6401b83ba 0x7c00d8041004b 0x1c022805d00ca 0x12c2006c017001a))) (q (q (w 0x1c25b8017867a 0x242434007801a 0x9c20a82408013 0x6340eb83bf02aa) (w 0x1322006c2f7000e 0x44037401b867e 0xfbc00c83bc804f 0x132200cc2f70176)) (q (w 0x24c0db802b81ee 0x7a022c01b094a 0x1760ae805789de 0xac030c1b704ed) (w 0x25411880d70806 0xafc14883ed0076 0xc4c25c827500ba 0x125c00d84a50046)))))) (q (q (q (q (q (w 0x131c003820b008a 0x44c0b081268057 0x57400f823500bb 0x11340df83490522) (w 0x1294011843b0056 0x4c4195402b8036 0xbdc039812d008e 0x129415b827f0046)) (q (w 0x2f41f640658036 0x12c03b82210806 0xed404e80150566 0xc4c032821f0222) (w 0x12e413a807f089a 0x23424382db098e 0x12bc13f82b70746 0x6c252843b0056))) (q (q (w 0x5d200ac045092e 0x6341df800b036e 0xb1c241807f000e 0xc9409881330446) (w 0xbdc039834905fa 0xa3414780230536 0x5412c801b094a 0x9fc15b82928017)) (q (w 0xae0438060802b 0x8c00584cf0535 0x1344055400b8036 0xbdc17e84cf042e) (w 0x4a2011c1010037 0x25a022c2f70146 0x8c1f3404b867a 0xb2c1f083490096)))) (q (q (q (w 0x134c02280248097 0x128c24780f70946 0x19414c804a80cb 0x19603a804b891e) (w 0x56408e80e50191 0xf4c15582a90606 0x3cc19583f301b6 0x8f40058247059e)) (q (w 0xbdc09a845d0146 0x1c1f4827500aa 0xf9408f84e10516 0x1fc15c83df0096) (w 0x12e032808500ca 0xcfc1f280670935 0x88c0064065896e 0xbdc003818d0066))) (q (q (w 0x83c15f84a2801b 0x19c145804080cf 0x38c208406784be 0x117400580c5059e) (w 0x9d41a184a905ee 0xb04003818d0956 0xafc12f84990096 0xafc012406f80ca)) (q (w 0x16c01c407380ce 0x37409183f30142 0x9b401680210882 0x31411e833f01d6) (w 0x54400182d90016 0x1cc17b845d064e 0x12c003818d00de 0xb04033825f00ca))))) (q (q (q (q (w 0x4dc05f4021857e 0x924035840d01b6 0x8f4128826d0446 0x544001800b018a) (w 0x1c0c682f708ba 0xe6c032825f0096 0xb0415f802109d2 0x17a010c20f00ce)) (q (w 0x85c04083d30242 0xd8421983a104a2 0x74418f83bb02b6 0xc9c16f802901d6) (w 0xa7422e815105b2 0xbdc003818d045e 0x841ec831304ea 0xfa400580650096))) (q (q (w 0xcf41f540298042 0xf840148054805b 0xa6010851b0042 0xe611482e90205) (w 0x512016c0210059 0x8416540558262 0x8ac0ec802680b7 0x6dc0d880c505aa)) (q (w 0x12c003818d00b6 0xf9c01483e3045e 0x80a013c021005a 0xbc023800f00c6) (w 0x9fc00a83a301e2 0x12c003818d01b2 0xf9c013851d05ee 0xa41f183d7005a)))) (q (q (q (w 0x8428d400f8042 0xf8400e8092802b 0x3c1ef83eb002a 0xcf41fe400f8042) (w 0xb7c13a804901ae 0x2540a0839b0062 0xca00ac007001e 0x120c028831d026e)) (q (w 0x82411e816f0492 0x1c0c680c505ee 0x8617b8068803b 0x9e18382c50065) (w 0xc24014c10f00b1 0xec189802700a6 0x63403680e1088a 0x25414e84b501de))) (q (q (w 0x104a016c1d9091a 0x3c005802d04a2 0x3d402b82bd000e 0x7640c283370056) (w 0xb600f81b7010e 0xbe0af80d50169 0x6dc07a801b002d 0xc602b801f096e)) (q (w 0xce1848053060d 0xec04a829d0052 0xbdc00b40298626 0xbc1e680e50052) (w 0x12d401d83130062 0xaf4246800f012a 0x104c25b802d07f6 0x15c003800b04a2))))))) (q (q (q (q (q (w 0xa619e84b6802f 0x111401480230961 0x7c0db8057002e 0x6dc0118056802f) (w 0x45c1044023803e 0x8d40f9808900fa 0x174180833501de 0x30424d402981de)) (q (w 0xd0c24d4017802e 0x15c00b84a7056e 0xbf4268818a805b 0x7408380430042) (w 0x7606282a70456 0xb425882f70032 0x5c25382b70572 0x6dc02b8007031a))) (q (q (w 0x741614017803e 0x3c0568007031a 0x7c0db82f700ae 0xdec1c680328033) (w 0xcb41e583af01ca 0xb8c16e80a5006a 0x7841a781e30822 0x9d4189835109b2)) (q (w 0x6c25580f50246 0x2c00c82b70122 0xec17b845d064e 0x1c100811f03ba) (w 0x8bc00b8057001e 0x77200ec01f036e 0x15c22182b70032 0x6600e801f045e)))) (q (q (q (w 0x15c0db80450751 0xb64063401d803e 0x82409b8161066e 0x21c12282350986) (w 0xa407f80ef03b2 0x8cc2564029836e 0x6400e82b70046 0x35c0fb401980ae)) (q (w 0x76262840104ea 0xcf41fe80d70849 0x8c01482df003a 0x1c04a801f0016) (w 0x2b400c829d0586 0x8bc00b8057001e 0x101c06783c4803b 0x9a011c1b707e2))) (q (q (w 0x4fc19b816d01be 0x76401581ff0986 0x3bc0db8007031a 0xffc0268014804f) (w 0x2cc0668071004e 0x8e4011803b0272 0xe741d381df006e 0x70c04f83690712)) (q (w 0x2c04882df04a2 0xb0c04a801f01de 0x15c0568019053a 0x3c00e822f002e) (w 0x6c0224015800e 0x7c0dd80570202 0x10415c84948033 0x7600a80c28037))))) (q (q (q (q (w 0xfdc0708087004d 0x3c05682c3081a 0x8e00a8057003e 0x5b409e814f0001) (w 0x184261813f066e 0x7c0ec80ef002e 0xc5c1ea80788003 0x2a4027803f0276)) (q (w 0x30420783c902c6 0x39c0ff80010022 0xaf4077801703b2 0x600f81b700ae) (w 0xaf4000833f07f1 0xe7411c81250046 0x94406581df0386 0x7402b800b05be))) (q (q (w 0x1c007829d002e 0xe6c15e80248003 0x5402b80010032 0xaf415b848a8003) (w 0x122415c84988023 0x15c000833f0022 0xa2c00d4001802a 0x4602b80150002)) (q (w 0x128c00bc2bd0929 0x400a80570022 0x4600b801a8003 0x8412b80990211) (w 0x4c408583230422 0x40bb807f001a 0x4c000400d85ee 0x561a080008027)))) (q (q (q (w 0x5425e83450001 0xd1c251400d801a 0x4200cc001002f 0x4117800d0682) (w 0x400a8016801b 0x5e00a84ac8023 0x1fc22583130079 0xadc00780d704ea)) (q (w 0x54006849504fe 0x4c00b8015098a 0xe405340118022 0x14001800904d6) (w 0x3c0568007031a 0x2a001c27f056e 0x2c41b484d7011e 0xecc20b808b01a2))) (q (q (w 0x1c403d8377076a 0x3c00680070726 0x16001827f056e 0x11c195807f00a9) (w 0xc00282f708ba 0x40bb82b704fe 0x4400a84010032 0x141a000c0170026)) (w 0x2c13a81c305be 0x12dc0078001000e 0x13140068015092a 0x2a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1561599 : (runProg 5 (evenMask 217) (s1561599,get4 s1561599 0) p1561599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h58 h64 h96 h115 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1561599 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1672 1) 37),(R Z3959 u126 126),(R (R u1 Z18 1) u5 5)⟩,⟨Z499,(R u121 Z2096 121),(R Z4099 u126 126),Z499⟩,⟨Z924,(R u115 Z2636 115),Z924,Z924⟩,⟨Z1331,Z3572,Z1331,Z1331⟩⟩,⟨⟨(R u65 Z70 65),Z1765,Z3986,(R u65 Z70 65)⟩,⟨Z555,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z4120 u120 120),Z555⟩,⟨(R Z1013 u28 28),Z2767,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1391 u123 123),Z3762,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z175,(R Z1869 u116 116),Z4023,Z175⟩,⟨Z718,(R u124 Z2269 124),(R Z4158 u126 126),Z718⟩,⟨(R u85 Z1104 85),(R u58 (R u57 Z2953 57) 58),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z3896,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1940 101),(R Z4048 u126 126),(R u65 Z434 65)⟩,⟨(R u96 Z806 96),Z2389,(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R u96 Z1213 96),Z3335,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1566,Z3929,Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1704 65) 101),Z3964,(R u65 Z23 65)⟩,⟨Z505,Z2112,Z4103,Z505⟩,⟨Z930,(R (R (R u115 Z2644 115) u116 116) u123 123),Z930,Z930⟩,⟨(R Z1339 u122 122),Z3652,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R u115 Z1808 115),Z3996,(R u65 Z118 65)⟩,⟨Z560,Z2201,Z4125,Z560⟩,⟨(R Z1039 u116 116),(R u115 Z2851 115),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u124 Z1424 124),Z3828,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨Z287,(R u101 Z1891 101),Z4029,Z287⟩,⟨Z775,(R u101 Z2316 101),(R (R Z4167 u126 126) u127 127),Z775⟩,⟨(R u85 Z1109 85),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u85 Z1488 85),Z3907,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z1987 101),Z4055,(R u65 Z446 65)⟩,⟨Z830,Z2426,Z830,Z830⟩,⟨(R u96 Z1225 96),Z3432,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 Z1582 96),(R Z3936 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1750,Z3971,(R u65 Z31 65)⟩,⟨Z519,Z2158,Z4109,Z519⟩,⟨Z941,Z2663,Z941,Z941⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3668,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1839 u44 44),Z4006,(R u65 Z129 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R Z2219 u123 123),(R Z4133 u112 112),(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R Z2885 u64 64),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u124 Z1430 124),Z3861,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨Z335,(R u101 Z1896 101),Z4036,Z335⟩,⟨Z784,Z2362,Z784,Z784⟩,⟨(R u85 Z1166 85),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u96 Z1527 96),(R Z3917 u127 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z459,(R u101 Z1998 101),(R Z4061 u120 120),Z459⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2458 u44 44) u46 46) u64 64),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u121 Z1274 121),Z3488,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1591,Z3943,Z1591,Z1591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1757,(R Z3980 u127 127),(R u65 Z65 65)⟩,⟨Z539,(R Z2168 u122 122),Z4114,Z539⟩,⟨(R u115 Z980 115),(R u101 (R u85 Z2742 85) 101),(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1372,Z3722,Z1372,Z1372⟩⟩,⟨⟨Z160,Z1846,(R Z4015 u127 127),Z160⟩,⟨Z600,(R u124 Z2257 124),(R (R Z4140 u112 112) u127 127),Z600⟩,⟨(R u85 Z1068 85),(R u121 Z2944 121),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1434,Z3884,Z1434,Z1434⟩⟩,⟨⟨Z401,(R u101 Z1936 101),(R Z4041 u112 112),Z401⟩,⟨Z792,(R (R Z2381 u112 112) u126 126),Z792,Z792⟩,⟨(R u85 Z1171 85),Z3318,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u96 Z1538 96),Z3922,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z491,Z2031,Z4082,Z491⟩,⟨Z898,Z2541,Z898,Z898⟩,⟨Z1319,Z3514,Z1319,Z1319⟩,⟨(R u128 (R u96 Z1642 96) 128),Z3950,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1692 65) 101),(R Z3960 u127 127),(R u65 Z19 65)⟩,⟨Z502,(R u121 Z2100 121),(R Z4100 u126 126),Z502⟩,⟨Z925,(R u115 Z2639 115),Z925,Z925⟩,⟨(R Z1336 u122 122),Z3575,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z71 65),(R u115 Z1797 115),Z3990,(R u65 Z71 65)⟩,⟨Z556,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z4122 u126 126),Z556⟩,⟨(R Z1014 u28 28),Z2768,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1392 u123 123),Z3763,(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨Z181,(R Z1870 u116 116),Z4024,Z181⟩,⟨Z720,(R Z2271 u112 112),(R Z4159 u126 126),Z720⟩,⟨(R u85 Z1106 85),(R u58 (R u57 Z2954 57) 58),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u124 Z1440 124),Z3897,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1941 101),(R Z4049 u127 127),(R u65 Z440 65)⟩,⟨(R u96 Z809 96),Z2390,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u96 Z1216 96),Z3337,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1571,Z3930,Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1712,Z3965,(R u65 Z25 65)⟩,⟨Z512,Z2117,Z4104,Z512⟩,⟨Z932,(R (R (R u115 Z2645 115) u116 116) u123 123),Z932,Z932⟩,⟨(R Z1340 u122 122),Z3654,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z125 65),(R u115 Z1811 115),Z3997,(R u65 Z125 65)⟩,⟨Z562,Z2205,(R Z4129 u120 120),Z562⟩,⟨(R Z1040 u116 116),(R (R Z2856 u120 120) u127 127),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u96 Z1425 96),Z3829,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z288,(R u101 Z1892 101),(R Z4032 u126 126),Z288⟩,⟨Z776,(R u101 Z2317 101),Z776,Z776⟩,⟨(R u85 Z1111 85),(R u121 Z3150 121),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1490 85),Z3908,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z447 65),(R u101 Z1995 101),(R Z4056 u112 112),(R u65 Z447 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2429 u112 112) u127 127),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1265 121),Z3434,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u96 Z1584 96),(R Z3938 u126 126),(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1752,(R Z3972 u112 112),(R u65 Z32 65)⟩,⟨Z520,(R Z2164 u122 122),(R Z4110 u120 120),Z520⟩,⟨(R u115 Z969 115),Z2666,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z3716,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1842 u44 44),Z4008,(R u65 Z130 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R Z2220 u123 123),(R Z4136 u112 112),(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1062 85),(R u121 Z2940 121),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u96 Z1431 96),Z3880,(R u96 Z1431 96),(R u96 Z1431 96)⟩⟩,⟨⟨Z343,(R u101 (R Z1904 u69 69) 101),Z4038,Z343⟩,⟨Z786,Z2373,Z786,Z786⟩,⟨(R u85 Z1167 85),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u96 Z1529 96),Z3919,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z475,(R u101 Z2000 101),(R Z4063 u126 126),Z475⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2460 u44 44) u64 64),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u121 Z1277 121),Z3508,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1596,Z3944,Z1596,Z1596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1758,Z3983,(R u65 Z67 65)⟩,⟨Z544,(R Z2169 u122 122),(R Z4115 u112 112),Z544⟩,⟨(R u115 Z982 115),(R u101 (R u85 Z2745 85) 101),(R u115 Z982 115),(R u115 Z982 115)⟩,⟨Z1375,Z3756,Z1375,Z1375⟩⟩,⟨⟨Z161,Z1853,(R Z4016 u127 127),Z161⟩,⟨Z647,(R u124 Z2259 124),(R Z4144 u120 120),Z647⟩,⟨(R u85 Z1069 85),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u124 Z1435 124),Z3885,(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨Z402,(R u101 Z1937 101),Z4042,Z402⟩,⟨Z795,Z2382,Z795,Z795⟩,⟨Z1182,Z3321,Z1182,Z1182⟩,⟨(R u96 Z1540 96),Z3923,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z492,Z2050,Z4083,Z492⟩,⟨Z906,(R (R Z2588 u116 116) u122 122),Z906,Z906⟩,⟨Z1322,Z3515,Z1322,Z1322⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z3952 u112 112),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 (R u65 Z1698 65) 101),Z3961,(R u65 Z21 65)⟩,⟨Z503,(R u121 Z2102 121),(R Z4101 u127 127),Z503⟩,⟨Z927,(R (R (R u115 Z2641 115) u116 116) u123 123),Z927,Z927⟩,⟨(R Z1337 u122 122),Z3578,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z116 65),(R u115 Z1799 115),Z3992,(R u65 Z116 65)⟩,⟨Z558,(R (R Z2195 u44 44) u59 59),(R Z4123 u127 127),Z558⟩,⟨(R Z1015 u28 28),(R (R Z2803 u120 120) u126 126),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1393 u123 123),Z3764,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z189,(R u37 (R Z1888 u5 5) 37),(R Z4025 u112 112),Z189⟩,⟨Z771,(R u101 Z2304 101),(R (R Z4163 u120 120) u126 126),Z771⟩,⟨(R u85 Z1107 85),(R u58 (R u57 Z2955 57) 58),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1475 85),Z3900,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1985 101),Z4053,(R u65 Z441 65)⟩,⟨(R u96 Z811 96),Z2392,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u96 Z1219 96),Z3339,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1572,(R Z3931 u112 112),Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1726,Z3969,(R u65 Z26 65)⟩,⟨Z515,Z2148,(R Z4105 u112 112),Z515⟩,⟨Z934,(R (R u115 Z2646 115) u123 123),Z934,Z934⟩,⟨Z1341,Z3656,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z127 65),Z1813,(R Z3999 u112 112),(R u65 Z127 65)⟩,⟨Z565,Z2211,(R Z4131 u126 126),Z565⟩,⟨(R Z1041 u116 116),(R Z2880 u64 64),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z3830,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1894 101),(R Z4033 u127 127),(R Z296 u69 69)⟩,⟨Z777,(R u101 Z2320 101),Z777,Z777⟩,⟨(R u85 Z1156 85),(R (R Z3155 u126 126) u127 127),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u85 Z1493 85),(R Z3909 u112 112),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1996 101),Z4057,(R u65 Z450 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2432 u112 112) u127 127),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z1268 121),Z3436,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u96 Z1585 96),(R Z3939 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1754,(R Z3977 u120 120),(R (R u65 Z34 65) u69 69)⟩,⟨Z522,(R Z2166 u122 122),(R Z4112 u126 126),Z522⟩,⟨(R u115 Z971 115),(R u37 (R u21 Z2710 21) 37),(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R Z1366 u28 28) u59 59),Z3719,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z158,(R Z1843 u44 44),(R Z4013 u126 126),Z158⟩,⟨(R (R Z590 u28 28) u44 44),(R Z2221 u123 123),(R (R Z4137 u112 112) u120 120),(R (R Z590 u28 28) u44 44)⟩,⟨(R u85 Z1065 85),(R u121 Z2941 121),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨(R u96 Z1432 96),Z3881,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z346,(R u101 Z1932 101),Z4039,Z346⟩,⟨Z788,(R (R Z2378 u112 112) u126 126),Z788,Z788⟩,⟨(R u85 Z1168 85),(R (R Z3236 u59 59) u64 64),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1532,Z3920,Z1532,Z1532⟩⟩,⟨⟨Z488,Z2028,(R Z4064 u127 127),Z488⟩,⟨Z883,(R (R (R Z2461 u44 44) u46 46) u64 64),Z883,Z883⟩,⟨Z1282,Z3510,Z1282,Z1282⟩,⟨(R u128 (R u96 Z1636 96) 128),Z3945,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1760,Z3984,(R u65 Z68 65)⟩,⟨Z550,Z2170,Z4116,Z550⟩,⟨Z983,(R u101 (R u85 Z2746 85) 101),Z983,Z983⟩,⟨(R Z1389 u123 123),Z3758,(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨Z173,Z1859,Z4017,Z173⟩,⟨Z660,(R u124 Z2263 124),(R Z4146 u126 126),Z660⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u58 (R u57 Z2951 57) 58),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u124 Z1436 124),Z3886,(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨Z403,(R u101 Z1938 101),Z4045,Z403⟩,⟨Z804,Z2385,Z804,Z804⟩,⟨Z1195,Z3322,Z1195,Z1195⟩,⟨Z1543,Z3924,Z1543,Z1543⟩⟩,⟨⟨Z495,(R (R Z2058 u112 112) u120 120),(R Z4085 u112 112),Z495⟩,⟨Z920,(R (R Z2589 u116 116) u122 122),Z920,Z920⟩,⟨Z1325,Z3521,Z1325,Z1325⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3953,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 (R u65 Z1703 65) 101),Z3963,(R u65 Z22 65)⟩,⟨Z504,(R u121 Z2106 121),(R Z4102 u127 127),Z504⟩,⟨Z929,(R (R (R u115 Z2642 115) u116 116) u123 123),Z929,Z929⟩,⟨(R Z1338 u122 122),Z3579,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z117 65),(R u115 Z1801 115),Z3995,(R u65 Z117 65)⟩,⟨Z559,Z2198,(R Z4124 u112 112),Z559⟩,⟨(R Z1037 u116 116),Z2806,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u96 Z1421 96),Z3826,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z191,(R u101 Z1889 101),Z4026,Z191⟩,⟨Z774,(R u101 Z2310 101),(R (R Z4164 u120 120) u127 127),Z774⟩,⟨(R u85 Z1108 85),(R u58 (R u57 Z2956 57) 58),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u85 Z1482 85),Z3902,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1986 101),Z4054,(R u65 Z443 65)⟩,⟨(R u96 Z817 96),Z2401,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 Z1222 96),Z3341,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1580 96),Z3932,(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1749,Z3970,(R u65 Z27 65)⟩,⟨Z518,Z2154,Z4106,Z518⟩,⟨Z936,Z2659,Z936,Z936⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z3658,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z128 65),Z1818,Z4001,(R u65 Z128 65)⟩,⟨(R Z587 u44 44),(R Z2217 u123 123),(R Z4132 u127 127),(R Z587 u44 44)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2884 u64 64),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u124 Z1429 124),Z3832,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨Z331,(R u101 Z1895 101),Z4034,Z331⟩,⟨Z781,(R u101 Z2322 101),Z781,Z781⟩,⟨(R u85 Z1159 85),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1496,(R Z3916 u126 126),Z1496,Z1496⟩⟩,⟨⟨Z455,(R u101 Z1997 101),Z4060,Z455⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2456 u44 44) u46 46) u64 64),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 Z1271 121),Z3439,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u96 Z1587 96),Z3940,(R u96 Z1587 96),(R u96 Z1587 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1755,(R Z3979 u126 126),(R u65 Z64 65)⟩,⟨Z531,(R Z2167 u122 122),(R Z4113 u127 127),Z531⟩,⟨(R u115 Z972 115),(R u101 (R u85 Z2736 85) 101),(R u115 Z972 115),(R u115 Z972 115)⟩,⟨Z1369,Z3721,Z1369,Z1369⟩⟩,⟨⟨Z159,(R Z1844 u44 44),(R Z4014 u126 126),Z159⟩,⟨(R (R Z591 u28 28) u44 44),(R u124 Z2252 124),(R (R Z4139 u112 112) u126 126),(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1066 85),(R u121 Z2943 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z3883,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩⟩,⟨⟨Z400,(R u101 Z1934 101),Z4040,Z400⟩,⟨Z790,(R (R Z2379 u112 112) u126 126),Z790,Z790⟩,⟨(R u85 Z1170 85),Z3317,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u96 Z1537 96),Z3921,(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨Z489,Z2030,Z4081,Z489⟩,⟨Z897,(R u121 (R u115 Z2516 115) 121),Z897,Z897⟩,⟨Z1288,Z3512,Z1288,Z1288⟩,⟨(R u128 (R u96 Z1641 96) 128),Z3949,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1761,Z3985,(R u65 Z69 65)⟩,⟨Z551,(R (R (R Z2191 u41 41) u44 44) u59 59),Z4119,Z551⟩,⟨Z989,Z2753,Z989,Z989⟩,⟨(R Z1390 u123 123),Z3760,(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨Z174,(R Z1868 u116 116),Z4018,Z174⟩,⟨(R Z669 u69 69),(R u124 Z2265 124),(R Z4147 u127 127),(R Z669 u69 69)⟩,⟨(R u85 Z1103 85),(R u58 (R u57 Z2952 57) 58),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z3895,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩⟩,⟨⟨Z404,(R u101 Z1939 101),(R Z4046 u120 120),Z404⟩,⟨Z805,Z2388,Z805,Z805⟩,⟨Z1201,Z3333,Z1201,Z1201⟩,⟨Z1553,Z3928,Z1553,Z1553⟩⟩,⟨⟨Z497,(R u121 Z2093 121),Z4087,Z497⟩,⟨Z923,(R (R Z2591 u116 116) u122 122),Z923,Z923⟩,⟨Z1328,Z3524,Z1328,Z1328⟩,⟨(R u96 Z1653 96),(R Z3957 u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1561599 ok1561599)
