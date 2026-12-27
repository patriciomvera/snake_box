import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1465863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 57349) (lf 57349)) (node (lf 122606352326811) (lf 1491070) (lf 122606352326811) (lf 122606352326811)) (lf 8523341883) (lf 123709890863261)) (node (node (lf 9731907717) (lf 3408215) (lf 9731907717) (lf 9731907717)) (lf 12282355879) (lf 118761216049288) (lf 13134568226422339960868)) (node (node (lf 15944596496403) (lf 85771570872336) (lf 15944596496403) (lf 15944596496403)) (lf 7449468943) (lf 14027448465) (lf 13577312605488510992464)) (node (node (lf 13745439023113) (lf 138549069316126) (lf 13745439023113) (lf 13745439023113)) (lf 101717107957927) (lf 1549287205854937112) (lf 141304224653533))) (node (node (node (lf 872488965) (lf 3244331) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 117661971955796) (lf 123705863954585) (lf 123705863954585)) (lf 21475328048) (lf 53332690001951)) (node (node (lf 95118293082253) (lf 3408225) (lf 95118293082253) (lf 95118293082253)) (lf 101716168319113) (lf 6241787981) (lf 197919610052648)) (node (node (lf 83418980840616371454885892) (lf 85772107743256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288703017) (lf 14430150867) (lf 1153054011597390000)) (node (node (lf 6789122479188201341064) (lf 15033720928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639145) (lf 15101272217) (lf 17248952545))) (node (node (node (lf 1006706695) (lf 3277119) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 15033262176) (lf 1351717) (lf 1351717)) (lf 13758931077) (lf 1008928926440472734)) (node (node (lf 1187857) (lf 3162479) (lf 1187857) (lf 1187857)) (lf 1433763) (lf 1695823) (lf 68726792429613)) (node (node (lf 7822122132367603810436) (lf 138548666662936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 797232803100295312) (lf 119311307530437) (lf 1859763)) (node (node (lf 102815008776339) (lf 13087604776) (lf 102815008776339) (lf 102815008776339)) (lf 16845889723) (lf 14967070875) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3342663) (lf 13355901063) (lf 13355901063)) (node (lf 125905692565637) (lf 138554572243056) (lf 125905692565637) (lf 125905692565637)) (lf 14430101703) (lf 141302345441441)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 13893165199) (lf 69826572574799)) (node (node (lf 118207768879251) (lf 131951865233436) (lf 118207768879251) (lf 118207768879251)) (lf 33538661834773) (lf 103367511432038939215151126) (lf 16980599003)) (node (node (lf 103914386137229) (lf 125356405981236) (lf 103914386137229) (lf 103914386137229)) (lf 68723570745373) (lf 68725718556749) (lf 3211543)))) (node (node (node (node (lf 286727) (lf 3309861) (lf 286727) (lf 286727)) (node (lf 105014031999119) (lf 14362894422) (lf 105014031999119) (lf 105014031999119)) (lf 69823216705567) (lf 139103053717661)) (node (node (lf 92919001391241) (lf 3539287) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 745551) (lf 125909249589412)) (node (node (lf 46732801122323) (lf 92368640737296) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 14027432081) (lf 13577312604388730732592)) (node (node (lf 1261056275853262868) (lf 12080021539) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 105015642841255) (lf 119311441764505) (lf 1153060609606779068))) (node (node (node (lf 4630683653) (lf 3440941) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938193) (lf 15772319828) (lf 123705863938193) (lf 123705863938193)) (lf 811075) (lf 69825364418639)) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (lf 828755251310133384) (lf 7315497029) (lf 1007723)) (node (node (lf 117108525670547) (lf 92369177608216) (lf 117108525670547) (lf 117108525670547)) (lf 3288670225) (lf 14430134419) (lf 974899)) (node (node (lf 7969822190145161560200) (lf 1925155) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622745) (lf 6376104027) (lf 3195139))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 55528894308389) (lf 15033417824) (lf 55528894308389) (lf 55528894308389)) (lf 125908377247941) (lf 12986944728738600517712)) (node (node (lf 114909770817679) (lf 3342703) (lf 114909770817679) (lf 114909770817679)) (lf 1925307) (lf 5436465167) (lf 132507057823949)) (node (node (lf 1237015) (lf 10940022812) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 121510330671253) (lf 17248755897)) (node (node (lf 51129237069845) (lf 125355600674856) (lf 51129237069845) (lf 51129237069845)) (lf 1548349) (lf 1810525) (lf 3211529))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 13745036271623) (lf 13745036271623)) (lf 8412490009117514285188) (lf 14027382981) (lf 1859683)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12684992653) (lf 8781650092566125265038) (lf 16175194287)) (node (node (lf 100615582834823) (lf 10940039198) (lf 100615582834823) (lf 100615582834823)) (lf 1387137825643986964) (lf 119311441649815) (lf 2072701)) (node (node (lf 8117288054694580748428) (lf 138550545711156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 105180088500219139439820828) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 15302418532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015844192430) (lf 9298167940976811278492)) (node (node (lf 6198790635083801870468) (lf 3277145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929636) (lf 1679555) (lf 16040648871)) (node (node (lf 29138736029701) (lf 116557896908816) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 16174948497) (lf 141303419363505)) (node (node (lf 84122774184073) (lf 548899) (lf 84122774184073) (lf 84122774184073)) (lf 855785096552530086) (lf 14564384921) (lf 69826438225983))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 123159664394326) (lf 303139) (lf 303139)) (lf 1859779) (lf 123710025195679)) (node (node (lf 1171471) (lf 3424613) (lf 1171471) (lf 1171471)) (lf 368675) (lf 14832771277) (lf 2056427)) (node (node (lf 117108525703317) (lf 13087473688) (lf 117108525703317) (lf 117108525703317)) (lf 91882494582086001678942224) (lf 51133264076821) (lf 811091)) (node (node (lf 50029859676187) (lf 16107462768) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 6376087635) (lf 3260675))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 138553766936676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630279) (lf 1585320401323098192)) (node (node (lf 97317584773257) (lf 3482023) (lf 97317584773257) (lf 97317584773257)) (lf 7315267629) (lf 7449731087) (lf 139104127590605)) (node (node (lf 47830836387863) (lf 10469531676) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 990909030104334484) (lf 1769656)) (node (node (lf 10478164998020038606868) (lf 138549740404776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 68723570860085) (lf 68725718605909) (lf 3326221))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 22541666230281) (lf 22541666230281)) (lf 25841275035655) (lf 14564253833) (lf 59930430971973)) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 62127843434513) (lf 1974385)) (node (node (lf 118209782145171) (lf 13087522846) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447589) (lf 999917878962176150) (lf 1711436586065559612)) (node (node (lf 8117414157133615890572) (lf 14228570196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905906333) (lf 123709890977949) (lf 3162395)))) (node (node (node (node (lf 1335443) (lf 3506473) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 16912449603) (lf 88521357631641) (lf 88521357631641)) (lf 175926021685296) (lf 69825498701915)) (node (node (lf 9887797112474236461060) (lf 3342685) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 101716168335525) (lf 1794243) (lf 15973531814)) (node (node (lf 46732801187861) (lf 9664552976) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 6107603027) (lf 1153054011731837136)) (node (node (lf 101715094462601) (lf 14228414548) (lf 101715094462601) (lf 101715094462601)) (lf 855784546461073558) (lf 1777877) (lf 14093884496544365527102))) (node (node (node (lf 13221666949) (lf 3506485) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 131955757547606) (lf 1351843) (lf 1351843)) (lf 11953868503918561476612) (lf 122610245099679)) (node (node (lf 96217938927759) (lf 3260777) (lf 96217938927759) (lf 96217938927759)) (lf 10994736881380318609442) (lf 13758931085) (lf 62129722662957)) (node (node (lf 117108525670533) (lf 125354526933016) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 12544200349672429731860) (lf 2056419)) (node (node (lf 87421711769747) (lf 1335422) (lf 87421711769747) (lf 87421711769747)) (lf 12685107379) (lf 16846135515) (lf 3416479))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 99517145063557) (lf 16912449643) (lf 99517145063557) (lf 99517145063557)) (lf 1695943) (lf 141302345490593)) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234829) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 10256524826167014998022) (lf 123155772080156) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550824083) (lf 52232641372183) (lf 8389615707)) (node (node (lf 103914386186381) (lf 13087703092) (lf 103914386186381) (lf 103914386186381)) (lf 4094009373) (lf 53332555767837) (lf 3440913))) (node (node (node (lf 9731907719) (lf 3473749) (lf 9731907719) (lf 9731907719)) (lf 11745435815) (lf 972891882010476680) (lf 13134568226422340206628)) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 12396644407632502292496) (lf 62129856913489)) (node (node (lf 118209782145159) (lf 125354929586206) (lf 118209782145159) (lf 118209782145159)) (lf 846777897163571348) (lf 53332287348821) (lf 141304224768237)) (node (node (lf 52231030431767) (lf 1491051) (lf 52231030431767) (lf 52231030431767)) (lf 1135011022429847708) (lf 123709890928845) (lf 3391773))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 286725) (lf 286725)) (node (lf 105014166282391) (lf 14227767363) (lf 105014166282391) (lf 105014166282391)) (lf 4228243487) (lf 139103322218653)) (node (node (lf 92919001325701) (lf 3424599) (lf 92919001325701) (lf 92919001325701)) (lf 11745419399) (lf 647245) (lf 130307497435301)) (node (node (lf 29138736029715) (lf 86871082516496) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 123709085573265) (lf 13577312605488510992432)) (node (node (lf 48929945346069) (lf 10604232734) (lf 48929945346069) (lf 48929945346069)) (lf 105015777091751) (lf 123709622509781) (lf 141304224653501))) (node (node (node (lf 2483101701) (lf 3260715) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954577) (lf 123159530176596) (lf 123705863954577) (lf 123705863954577)) (lf 565315) (lf 69825498701903)) (node (node (lf 112710479126669) (lf 3440993) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 7315529805) (lf 893035)) (node (node (lf 86321931657363) (lf 86871619387416) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 14698586323) (lf 1007735)) (node (node (lf 7969714099905612644488) (lf 15301640227) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639129) (lf 15101272217) (lf 141304157569248))) (node (node (node (lf 1543577607) (lf 3309887) (lf 1543577607) (lf 1543577607)) (node (lf 29140078370853) (lf 15772418144) (lf 29140078370853) (lf 29140078370853)) (lf 15369674949) (lf 1004422578034032798)) (node (node (lf 44531361898505) (lf 3211631) (lf 44531361898505) (lf 44531361898505)) (lf 1532079) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 7822230220957885309074) (lf 10201579544) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1080961229026328744) (lf 121510330785989) (lf 1728691)) (node (node (lf 120409073901723) (lf 116559507521576) (lf 120409073901723) (lf 120409073901723)) (lf 12550824091) (lf 14698569883) (lf 3358983))) (node (node (node (lf 13356032135) (lf 3162443) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436549) (lf 16107159664) (lf 125906229436549) (lf 125906229436549)) (lf 118211393151111) (lf 8302034753247350751392)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 16040845519) (lf 69826572574767)) (node (node (lf 87421443301511) (lf 138548935098396) (lf 87421443301511) (lf 87421443301511)) (lf 33538661720085) (lf 103367511405016791359471638) (lf 16980598971)) (node (node (lf 121508719730837) (lf 12080472116) (lf 121508719730837) (lf 121508719730837)) (lf 95509714816837451367415836) (lf 51132995575837) (lf 3277079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 122608365592719) (lf 15033172035) (lf 122608365592719) (lf 122608365592719)) (lf 11732696719070832476190) (lf 139103053652125)) (node (node (lf 10268844169) (lf 3178841) (lf 10268844169) (lf 10268844169)) (lf 26940786647049) (lf 745539) (lf 1062975421309026468)) (node (node (lf 15944596496389) (lf 98965710602256) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 123709085556881) (lf 141303419363565)) (node (node (lf 10330573011789929414664) (lf 12080930868) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105015642841239) (lf 15101272279) (lf 1139548160517701820))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821472912) (lf 131955623329876) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1614019) (lf 69825364418591)) (node (node (lf 112711552966797) (lf 3539297) (lf 112711552966797) (lf 112711552966797)) (lf 828759099802173576) (lf 7315628109) (lf 1941739)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 7583703081) (lf 14698569875) (lf 1007715)) (node (node (lf 1269787) (lf 1335403) (lf 1269787) (lf 1269787)) (lf 12416524441) (lf 6241869907) (lf 3219847))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 55528088969221) (lf 15301697636) (lf 55528088969221) (lf 55528088969221)) (lf 117111747289221) (lf 1585320401457348696)) (node (node (lf 97316510998665) (lf 3375473) (lf 97316510998665) (lf 97316510998665)) (lf 1053944579064430754) (lf 6375989319) (lf 132507057823917)) (node (node (lf 17044108140563) (lf 92369446043676) (lf 17044108140563) (lf 17044108140563)) (lf 3557187603) (lf 990910679573217476) (lf 2097368)) (node (node (lf 51131384569883) (lf 11275165736) (lf 51131384569883) (lf 51131384569883)) (lf 4094124085) (lf 53332555817045) (lf 3326217))) (node (node (node (lf 22541666164743) (lf 3293515) (lf 22541666164743) (lf 22541666164743)) (lf 8412526037914533249156) (lf 14564253893) (lf 1876195)) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 1712209) (lf 132507191861423)) (node (node (lf 118207768879239) (lf 92369580261406) (lf 118207768879239) (lf 118207768879239)) (lf 1387141674136010772) (lf 122609976631495) (lf 68727732019261)) (node (node (lf 8117414157133615939732) (lf 12080627764) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103915996946589) (lf 105181121531399715726917660) (lf 3473689)))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 1597547) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 105015844126878) (lf 9298167940976408625308)) (node (node (lf 15944059559941) (lf 3178845) (lf 15944059559941) (lf 15944059559941)) (lf 10920940888539839889416) (lf 1794253) (lf 15973761222)) (node (node (lf 46730922074117) (lf 117657408552976) (lf 46730922074117) (lf 46730922074117)) (lf 16040452239) (lf 8855446076609906966672) (lf 141303419347153)) (node (node (lf 101715094462613) (lf 1597475) (lf 101715094462613) (lf 101715094462613)) (lf 855785096552530070) (lf 14564384921) (lf 14093884496544902529118))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 125358687682646) (lf 319523) (lf 319523)) (lf 1613893) (lf 123710025162959)) (node (node (lf 9961593105863934074886) (lf 3457381) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 483373) (lf 15906513101) (lf 1941613)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 97318524493969) (lf 48933972254741) (lf 811059)) (node (node (lf 10404369013426501156891) (lf 16912449571) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094124059) (lf 6376087579) (lf 3293443))) (node (node (node (lf 79187223900077411688054791) (lf 3547567) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 99517413531813) (lf 15301853284) (lf 99517413531813) (lf 99517413531813)) (lf 47834057990151) (lf 141302345490653)) (node (node (lf 6493974569610265067656) (lf 3506545) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009381) (lf 100949364644900102929432590) (lf 139104127590573)) (node (node (lf 47830433718279) (lf 13087506460) (lf 47830433718279) (lf 47830433718279)) (lf 12148170899) (lf 990910679573102740) (lf 17181638840)) (node (node (lf 10478164998020038606860) (lf 11275321384) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 4094074925) (lf 68725718605853) (lf 3211535))) (node (node (node (lf 9739988966106397196292) (lf 3375445) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1324083581831888902) (lf 14564335813) (lf 57731139018789)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 62128917192781) (lf 62129856946281)) (node (node (lf 100615985488007) (lf 116558836432926) (lf 100615985488007) (lf 100615985488007)) (lf 101716973625493) (lf 972895731106496662) (lf 14020088513050138345532)) (node (node (lf 1302559) (lf 14362787926) (lf 1302559) (lf 1302559)) (lf 851282596235411612) (lf 139103053766869) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 88521357631633) (lf 16913031292) (lf 88521357631633) (lf 88521357631633)) (lf 21475344444) (lf 53332690034719)) (node (node (lf 9887797121270329483268) (lf 3211615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716705222823) (lf 1053962173398220994) (lf 130857051930790)) (node (node (lf 46732801122309) (lf 131951059927056) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688745) (lf 5704933395) (lf 1153054011731837104)) (node (node (lf 119307280507017) (lf 14362001443) (lf 119307280507017) (lf 119307280507017)) (lf 101717107974313) (lf 14564368537) (lf 14093884494345342271550))) (node (node (node (lf 13221798021) (lf 3522869) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 138552827412566) (lf 1368227) (lf 1368227)) (lf 11953940561512599404548) (lf 122609976598687)) (node (node (lf 113810124972175) (lf 3309929) (lf 113810124972175) (lf 113810124972175)) (lf 1433773) (lf 15906611405) (lf 68727060930637)) (node (node (lf 117110136348821) (lf 10201423896) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 12544182333624451366932) (lf 2056403)) (node (node (lf 102815008792731) (lf 98967321215016) (lf 102815008792731) (lf 102815008792731)) (lf 12685107355) (lf 14832853147) (lf 3449251))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 16913358972) (lf 125906229469349) (lf 125906229469349)) (lf 1761479) (lf 123709890961617)) (node (node (lf 7674638256168252850312) (lf 3506547) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 90673421238059478307602444) (lf 14027448463) (lf 9298240007368015970476)) (node (node (lf 10256777031044682629126) (lf 125354795368476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 6863008549520194945170) (lf 65427317907479) (lf 8389615675)) (node (node (lf 121506572230797) (lf 116560312827956) (lf 121506572230797) (lf 121506572230797)) (lf 8389107757) (lf 68725987057741) (lf 3522835))) (node (node (node (lf 10268778631) (lf 3490133) (lf 10268778631) (lf 10268778631)) (lf 100616656707719) (lf 114362498449544) (lf 107598382910851810972958756)) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 12396716465226540220432) (lf 62129856913457)) (node (node (lf 7895918115861830975622) (lf 10604077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828761849185206420) (lf 48934106603545) (lf 141304224768221)) (node (node (lf 10551960982613777399830) (lf 1925302) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1135011022027194524) (lf 139103322218709) (lf 3490077))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 548869) (lf 548869)) (node (lf 87421577519247) (lf 14228676692) (lf 87421577519247) (lf 87421577519247)) (lf 8523341871) (lf 139103053717709)) (node (node (lf 10268778629) (lf 3473751) (lf 10268778629) (lf 10268778629)) (lf 12282290311) (lf 630851) (lf 129757741859012)) (node (node (lf 46730922074131) (lf 9663963152) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 15101206733) (lf 13577312605488510795824)) (node (node (lf 1261021641035644936) (lf 11274616867) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015777091735) (lf 14564384981) (lf 1153060609606910172))) (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 125358553464916) (lf 88521223381137) (lf 88521223381137)) (lf 581699) (lf 69825498701855)) (node (node (lf 95118293049477) (lf 3473761) (lf 95118293049477) (lf 95118293049477)) (lf 828759099802173604) (lf 5436448781) (lf 909419)) (node (node (lf 117108257235091) (lf 10200834072) (lf 117108257235091) (lf 117108257235091)) (lf 3288702993) (lf 14295916691) (lf 974947)) (node (node (lf 7969822190145161576596) (lf 15302156388) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 1777817) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 55528357437477) (lf 131956428636256) (lf 55528357437477) (lf 55528357437477)) (lf 14295801989) (lf 1843297)) (node (node (lf 10035389090457605750792) (lf 3244399) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1925295) (lf 6376005711) (lf 110016824868412175078228012)) (node (node (lf 7822230218758660702340) (lf 86871887822876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1080961229026328720) (lf 121510599237829) (lf 137454121795762)) (node (node (lf 981886983818403986) (lf 117659019165736) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845856923) (lf 16846119067) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6641602578041397330052) (lf 16912466044) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13893165191) (lf 9445746397716005191840)) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (lf 11611185293) (lf 14966972559) (lf 13503521126143666798638)) (node (node (lf 100615985504407) (lf 10470015004) (lf 100615985504407) (lf 100615985504407)) (lf 1387141674136125476) (lf 103367511432038939215052822) (lf 16846119099)) (node (node (lf 121508719730829) (lf 15772057652) (lf 121508719730829) (lf 121508719730829)) (lf 103916399665309) (lf 68725718556701) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 7010483411371519295630) (lf 15033983072) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 105015911309471) (lf 9298167940976811344076)) (node (node (lf 11342585993) (lf 3211609) (lf 11342585993) (lf 11342585993)) (lf 57727649128457) (lf 12175328519692063703106) (lf 129757741613220)) (node (node (lf 29139004497941) (lf 12214992912) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 16175079633) (lf 132507192107217)) (node (node (lf 1261056275853262856) (lf 1490979) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 100617327796375) (lf 15101272279) (lf 1153060608667254972))) (node (node (node (lf 10000343173) (lf 3211569) (lf 10000343173) (lf 10000343173)) (node (lf 1008894837687255184) (lf 138552693194836) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1630403) (lf 105785658223678075989245982)) (node (node (lf 918820095555379332) (lf 3375461) (lf 918820095555379332) (lf 918820095555379332)) (lf 828759099802157192) (lf 7315496973) (lf 1958123)) (node (node (lf 86321931657349) (lf 12215058456) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 8043744303020015894674) (lf 1007699)) (node (node (lf 17044376608787) (lf 1925283) (lf 17044376608787) (lf 17044376608787)) (lf 833265998702641304) (lf 8255152219) (lf 3227907))) (node (node (node (lf 2617434119) (lf 3473729) (lf 2617434119) (lf 2617434119)) (node (lf 55528894341157) (lf 15772450916) (lf 55528894341157) (lf 55528894341157)) (lf 125908377182341) (lf 1585320401457348688)) (node (node (lf 114908697043081) (lf 3408241) (lf 114908697043081) (lf 114908697043081)) (lf 1417261) (lf 7449731143) (lf 139104396091597)) (node (node (lf 47830433718291) (lf 98966515908636) (lf 47830433718291) (lf 47830433718291)) (lf 11289668610479358230546) (lf 990910679573217428) (lf 2097336)) (node (node (lf 51131384569877) (lf 15771959336) (lf 51131384569877) (lf 51131384569877)) (lf 4094124061) (lf 68725987057755) (lf 3178765))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 13745036271621) (lf 13745036271621)) (lf 8412526040113556504708) (lf 13356277897) (lf 1876069)) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (lf 15906218125) (lf 62128917192783) (lf 16040714415)) (node (node (lf 100615985488019) (lf 98966650126366) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740197) (lf 122609976533143) (lf 1711436586065690716)) (node (node (lf 8117414157133615939724) (lf 1491011) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971885) (lf 105181121517887267174711324) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843072142) (lf 16107044931) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228358193) (lf 1826911)) (node (node (lf 42333143965709) (lf 3277149) (lf 42333143965709) (lf 42333143965709)) (lf 10920940892388331929608) (lf 1695939) (lf 15973761190)) (node (node (lf 46732801155093) (lf 123154966773776) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715618958) (lf 1728595) (lf 141303419347121)) (node (node (lf 119307280507029) (lf 1597603) (lf 119307280507029) (lf 119307280507029)) (lf 828762948696850582) (lf 15101272277) (lf 14093884496544902529086))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 14362173526) (lf 417827) (lf 417827)) (lf 55531042086981) (lf 123710025162911)) (node (node (lf 9961593105864873598982) (lf 3539301) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 483375) (lf 14832738501) (lf 68727060930661)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849705) (lf 51132995510293) (lf 679987)) (node (node (lf 10404369013426366930962) (lf 16912769148) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341787) (lf 14967087323) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 95119098552453) (lf 16107044971) (lf 95119098552453) (lf 95119098552453)) (lf 1468216364241534982) (lf 141302345490649)) (node (node (lf 7674566190327676371080) (lf 3539313) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009357) (lf 14027448519) (lf 130307497500845)) (node (node (lf 47830836371475) (lf 116558702215196) (lf 47830836371475) (lf 47830836371475)) (lf 12550856883) (lf 1761367) (lf 2056315)) (node (node (lf 10478164998020038557708) (lf 12215287860) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4094074909) (lf 53332555767885) (lf 3244303))) (node (node (node (lf 9740061023700435124228) (lf 3391829) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100617059377319) (lf 14564237449) (lf 59930162274341)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 53331750395921) (lf 62129856946257)) (node (node (lf 118208171532423) (lf 117658348077086) (lf 118208171532423) (lf 118208171532423)) (lf 103915996881045) (lf 999917878962077846) (lf 14020088513050138345532)) (node (node (lf 34636696838159) (lf 15033876576) (lf 34636696838159) (lf 34636696838159)) (lf 1135011022429913260) (lf 121510733455517) (lf 3293467)))) (node (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954589) (lf 1032259) (lf 123705863954589) (lf 123705863954589)) (lf 175926021685296) (lf 53332690001999)) (node (node (lf 9887797121271134789636) (lf 3318163) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 101716168335497) (lf 1679437) (lf 62129454227497)) (node (node (lf 83417800140907063963435012) (lf 138548129792016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719377) (lf 6107619411) (lf 1085498367919390896)) (node (node (lf 101715094446217) (lf 14362632278) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974297) (lf 14564368537) (lf 17249050865))) (node (node (node (lf 7231862348606289805445) (lf 3277117) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 14362329174) (lf 1466531) (lf 1466531)) (lf 14295867589) (lf 1008928926708973774)) (node (node (lf 96217938911367) (lf 3178861) (lf 96217938911367) (lf 96217938911367)) (lf 1532077) (lf 15906480269) (lf 68727060930605)) (node (node (lf 117110136283269) (lf 15771828248) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833297) (lf 12544200348022960848916) (lf 2056371)) (node (node (lf 120407194837147) (lf 12215189544) (lf 120407194837147) (lf 120407194837147)) (lf 16845873339) (lf 14967070931) (lf 3482023))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 125905424130181) (lf 1032299) (lf 125905424130181) (lf 125905424130181)) (lf 14430036103) (lf 141302345474257)) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686309) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 87421443301523) (lf 10469859356) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 103367511432038939215151174) (lf 8523833435)) (node (node (lf 88521223348365) (lf 117659824472116) (lf 88521223348365) (lf 88521223348365)) (lf 8389107741) (lf 53332555702301) (lf 3178773))) (node (node (node (lf 11342520455) (lf 3539285) (lf 11342520455) (lf 11342520455)) (lf 12282306727) (lf 118760544960648) (lf 13134550210374361710628)) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243471) (lf 15101206735) (lf 62129856716849)) (node (node (lf 7896026202252887867526) (lf 15771877406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846776247694688404) (lf 53332287348761) (lf 141304224768189)) (node (node (lf 10551960982613777399822) (lf 16107618416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1564735) (lf 123709890928797) (lf 3522845))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 155655) (lf 155655)) (node (lf 105014032031895) (lf 14362001475) (lf 105014032031895) (lf 105014032031895)) (lf 8523341855) (lf 121510330736797)) (node (node (lf 11342520453) (lf 3490135) (lf 11342520453) (lf 11342520453)) (lf 6715398561535624495238) (lf 647235) (lf 129757741858980)) (node (node (lf 29139004465171) (lf 10939924496) (lf 29139004465171) (lf 29139004465171)) (lf 11879702671) (lf 16174948557) (lf 13577312605488242360368)) (node (node (lf 10330573011789929414664) (lf 11275624488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 101717107859607) (lf 14564384981) (lf 1153060609606910140))) (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938201) (lf 14227955796) (lf 123705863938201) (lf 123705863938201)) (lf 680003) (lf 69825364451415)) (node (node (lf 112710479093893) (lf 3490145) (lf 112710479093893) (lf 112710479093893)) (lf 792726454291169416) (lf 6241755205) (lf 876643)) (node (node (lf 99516339626131) (lf 10939990040) (lf 99516339626131) (lf 99516339626131)) (lf 7583703085) (lf 14698602707) (lf 974931)) (node (node (lf 7969822190145161576584) (lf 876579) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622761) (lf 1794139) (lf 3187075))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 29139809902597) (lf 138553498501216) (lf 29139809902597) (lf 29139809902597)) (lf 15369543813) (lf 53332690051153)) (node (node (lf 10035389090457605734408) (lf 3285391) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1532067) (lf 7449747535) (lf 139104396091621)) (node (node (lf 7822230220957885309060) (lf 10469269532) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1466419) (lf 119311307415701) (lf 8523800663)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3178761))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (lf 8412526040113757855906) (lf 14430036103) (lf 9445746396616225063072)) (node (node (lf 5570224147) (lf 3391869) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 16040714383) (lf 16175194319)) (node (node (lf 118208171548823) (lf 10603487262) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136125460) (lf 103367511432038389123694614) (lf 1135045110511911098)) (node (node (lf 6936696433977169445004) (lf 131953475846196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021045) (lf 68725718491165) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 15301640259) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 105015642808479) (lf 9298167940976811344028)) (node (node (lf 11342651529) (lf 3227993) (lf 11342651529) (lf 11342651529)) (lf 10920688686960707141640) (lf 1695949) (lf 15235342503)) (node (node (lf 46731190542357) (lf 13087408144) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 15101206673) (lf 141303419363537)) (node (node (lf 1261056275853246472) (lf 1491107) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 105015642742935) (lf 1777879) (lf 69827243663423))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 14228111444) (lf 1335331) (lf 1335331)) (lf 1728707) (lf 123710025195735)) (node (node (lf 918828891648401540) (lf 3391845) (lf 918828891648401540) (lf 918828891648401540)) (lf 385069) (lf 14027432133) (lf 1925347)) (node (node (lf 99516339658901) (lf 10201096216) (lf 99516339658901) (lf 99516339658901)) (lf 7583703057) (lf 1744981) (lf 1007667)) (node (node (lf 32437673631771) (lf 16107044899) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 6241869851) (lf 3252619))) (node (node (node (lf 4764917767) (lf 3506497) (lf 4764917767) (lf 4764917767)) (node (lf 55528894275589) (lf 131956697071716) (lf 55528894275589) (lf 55528894275589)) (lf 8412670172895966150788) (lf 1585320401457315920)) (node (node (lf 97317584773261) (lf 3457393) (lf 97317584773261) (lf 97317584773261)) (lf 4094042157) (lf 7449862223) (lf 139104396091565)) (node (node (lf 17044108140551) (lf 12215091228) (lf 17044108140551) (lf 17044108140551)) (lf 12282405043) (lf 972894631594852500) (lf 17181638840)) (node (node (lf 10478020865789331144716) (lf 131952670539816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8389107771) (lf 53332555816989) (lf 3293453))) (node (node (node (lf 22541666164741) (lf 3359055) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 14564335815) (lf 55531981545509)) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488437388) (lf 53331750412305) (lf 1080995317913600174)) (node (node (lf 118208171532435) (lf 12215107614) (lf 118208171532435) (lf 118208171532435)) (lf 101716973740181) (lf 999917878962176198) (lf 1711436586065690684)) (node (node (lf 8117414155484147122316) (lf 1597622) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971869) (lf 123709890978005) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 16107724912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 175926021685296) (lf 53332690034775)) (node (node (lf 24740957888517) (lf 3293533) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331913224) (lf 1794255) (lf 15168225446)) (node (node (lf 29139004465157) (lf 125353990062096) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 5839167571) (lf 141303419117745)) (node (node (lf 101715631349911) (lf 14227767331) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552431766) (lf 15101272277) (lf 14093884496544902398014))) (node (node (node (lf 11074183301) (lf 3473717) (lf 11074183301) (lf 11074183301)) (node (lf 811043) (lf 15772336214) (lf 811043) (lf 811043)) (lf 55531042021381) (lf 123710025097375)) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (lf 876591) (lf 15906480325) (lf 62129722662989)) (node (node (lf 99516339626117) (lf 123155503644696) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849681) (lf 12544200349672429731908) (lf 13651140118577370775602)) (node (node (lf 10404369013426501148690) (lf 1032227) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819341499) (lf 14832853203) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 125905692598437) (lf 16108052592) (lf 125905692598437) (lf 125905692598437)) (lf 14430101703) (lf 141302345490641)) (node (node (lf 7674638247921714299016) (lf 3359091) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315365933) (lf 14966989007) (lf 139104127393965)) (node (node (lf 47830836371463) (lf 117658213859356) (lf 47830836371463) (lf 47830836371463)) (lf 12282388627) (lf 52232775721043) (lf 8523849851)) (node (node (lf 86322065875085) (lf 12080144436) (lf 86322065875085) (lf 86322065875085)) (lf 8389107765) (lf 68725987057749) (lf 3326223))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (lf 96218610196615) (lf 118761216065732) (lf 13134568226422340206660)) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 118209782210711) (lf 123155906297886) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571364) (lf 1777753) (lf 1711436585126035516)) (node (node (lf 52228882882575) (lf 15302312036) (lf 52228882882575) (lf 52228882882575)) (lf 1135011022429913244) (lf 139103053766813) (lf 3326235)))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 88521357598865) (lf 1597566) (lf 88521357598865) (lf 88521357598865)) (lf 21475344432) (lf 69825498701911)) (node (node (lf 86321394720901) (lf 3375457) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222821) (lf 5436448837) (lf 197919610052708)) (node (node (lf 83418980732527781374738436) (lf 9664708624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703087) (lf 5839151123) (lf 1153054011731607728)) (node (node (lf 119307280490633) (lf 15033172003) (lf 119307280490633) (lf 119307280490633)) (lf 12416639157) (lf 1843417) (lf 17249050849))) (node (node (node (lf 1105927) (lf 3211583) (lf 1105927) (lf 1105927)) (node (lf 1859747) (lf 125359358771296) (lf 1859747) (lf 1859747)) (lf 15369609413) (lf 1008928926708908190)) (node (node (lf 927837190414786694) (lf 3309933) (lf 927837190414786694) (lf 927837190414786694)) (lf 1925293) (lf 8707854109071898083468) (lf 68726792429645)) (node (node (lf 6641530511650192507012) (lf 131951596797976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030800529) (lf 12544200349672429617172) (lf 1859795)) (node (node (lf 120407060603027) (lf 11274838056) (lf 120407060603027) (lf 120407060603027)) (lf 12819325083) (lf 16846151899) (lf 3514795))) (node (node (node (lf 11208417415) (lf 3293511) (lf 11208417415) (lf 11208417415)) (node (lf 125906229502117) (lf 1925246) (lf 125906229502117) (lf 125906229502117)) (lf 1630343) (lf 141302345474209)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 16040714439) (lf 1957999)) (node (node (lf 100615582834835) (lf 15771861020) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 103366625961301253300994070) (lf 8523833403)) (node (node (lf 121508719763613) (lf 123157382692916) (lf 121508719763613) (lf 121508719763613)) (lf 68723570810909) (lf 68725987057693) (lf 3277077))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 92918464454789) (lf 92918464454789)) (lf 11342766215) (lf 118761216065672) (lf 13134568224772871192612)) (node (node (lf 1220629) (lf 83572547584016) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 16174948559) (lf 62129454063665)) (node (node (lf 1253401) (lf 131951999451166) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 53332287332377) (lf 139105067180253)) (node (node (lf 10551960982613777367054) (lf 16912924796) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 4228341791) (lf 139103322218701) (lf 3359007))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299e3f488df1145 0x4542eb81890c96 0xd3c1c94a698afe 0x4dc12c837e94d7) (w 0x29be3ab879694db 0x79a538c5170ac1 0x14da539c2e305ca 0x1e5a53ac76d0e5a)) (q (w 0x7253bc7270e5a 0x22ba53cc07b010a 0x1c9c2af4a7b91d2 0x1f1443f855f8aca) (w 0x29f60c685658fca 0x157a057c4b9015d 0xd9a53fc6210afa 0x23d443f4a81822a))) (q (q (w 0x2a1647488e69507 0x2a1e325876d1142 0x2a544c6bf0bb6 0x2fa545c06b00de) (w 0x1d0434a4a8d8626 0x2a4654187e4951f 0x18c424d4a938ac2 0x1cd42b04a958c6e)) (q (w 0x4a400e4a978e52 0x2a662a5854d0072 0x2a6e1ac83570821 0x239454ec8f511e5) (w 0x1d1c31587710f2e 0x49c0f34a9f8eae 0x11142a74aa18372 0x2332552c13d1547)))) (q (q (q (w 0x4341b34aa7950a 0x29fa554c73507aa 0x16644ed4a7f82a2 0x16942cc89329557) (w 0x16942cf8936955b 0x1fe647487f8955f 0x2ac643f88f510e5 0x23a44244ab38aba)) (q (w 0x2ade4718864956b 0x405a848d0fa6 0x23d444f4005800a 0x193c3e9c8f3016b) (w 0x1f1446b87369573 0x2aee46f883491af 0x228455ec8e910e9 0x2d605a887e957f))) (q (q (w 0x1a5a560c7c51061 0x116c34b4ac384fa 0x2b1e45488a6958b 0x2b2e3278ac9909e) (w 0x2ad44194acd883a 0x15ca568c417159f 0x237c43b4ad388b6 0x2b5e31a857095ab)) (q (w 0x23ea56cc72d0f25 0x10f42a54adb8f7e 0x2b7e47a884695bb 0x8320acc7e102b1) (w 0x2aec1b54ae18432 0x105e20b8ae39096 0x199a572c43d0aa5 0x1acc3c54ae78a1a))))) (q (q (q (q (w 0x1e4c2054ae98b92 0x232a575c72f0692 0x1efc3fd4aed91ea 0x2bc622189e095df) (w 0x2bce3e2889f0c9d 0x1234412889d10d5 0x9ec1ca4af58572 0x2be61a9837895ef)) (q (w 0x209a57dc12b0039 0x1572413c2b90f6e 0x1ccc33e4afd94ee 0x2c061f7878895ff) (w 0x212c581c3fd083d 0x2c1e304854c960b 0x2c262fa86070935 0x7d43278ac9083d))) (q (q (w 0x12bc23f41f583ee 0xb7416541f788fa 0x2c2e4748832895f 0x2c3630586cd0f19) (w 0x20e2587c5170a75 0xda4588c87b1152 0x21e258ac53b1627 0x19f429d88b311a2)) (q (w 0x2c6655f8650962f 0x7258dc45d0ae5 0x9f434c4b1d86ae 0x2c861f78378963f) (w 0x23ca591c6b51271 0x2c9e20f8b2595be 0x14fa594cacf0841 0x22a443d4b199632)))) (q (q (q (w 0x2cb61d3874c9657 0x2cbe11c823b0551 0x1e5a598c6b30f19 0x1d0c1ca4b338eba) (w 0x2cde3b085c6966b 0x14ea59cc5f70935 0x209415c4b3b8e6a 0x2bb657688f2904b)) (q (w 0x9fc1554b3d8f2a 0x16d425a849a967f 0x14ac0df85c69683 0x2d1619d82ac9687) (w 0x2d1e0b581610039 0x25c64b489710039 0x72590c34f1641 0x287c500816902be))) (q (q (w 0x2d2e55d88ea9693 0xf7c3b88b4d86ce 0x2a625a7c10d0bbe 0x2d2c3b84a999612) (w 0x2bee09e8afa9613 0x9241958b2906d5 0x2d4e13e89f296a3 0x1d5c5aac5df0ee1)) (q (w 0x2d5e3ce8a3d1476 0x23ac5ab8b511471 0x9241b588350f76 0x126a5a9cb53138a) (w 0x153c2a985230976 0xa641738265006e 0x28cc22186850d12 0x277408683d516a6)))))) (q (q (q (q (q (w 0x1d2c3a88a370476 0x1204017837c96a7 0x154c30284b107f2 0x149424d801d087a) (w 0x1d125abc7430a46 0x126c1a98b598b72 0x1534222843d003a 0x2d5e57d8b570a9e)) (q (w 0xe7c14382bb0586 0x8ec0e38b53074e 0x154a5adc751146e 0x181c21e8b5d8272) (w 0x148c292849b003a 0x2d6c4ab8b5f9532 0x116c51b8a2116c3 0x8ec216857f08b2))) (q (q (w 0x2d8e2bb868f00c6 0x148c24d860715c9 0x1204258855295cb 0x149424d8a79087a) (w 0x1c743d14a798a46 0x11a424d85f30dba 0x153c2a6843d0886 0x7253cc42d14f2)) (q (w 0x29e4092c135024a 0x2b3c1b34a79885a 0x2d9e1d189f296cb 0x1d425b4c08b0345) (w 0x2d8c49a857716ce 0x19c2404b6388b6 0x11342a74b6789d6 0x112c2dc861096d7)))) (q (q (q (w 0x1d142a7854d1532 0x64c0b08b4706b6 0x153c5a0854c8327 0x16fc3b34125824a) (w 0x2892225c2c50586 0x4942b84b418d0e 0xe7c4964b478a42 0xea44ea4b6d9256)) (q (w 0x2db65b68b6f8746 0xa1c5a382c30325 0x148411d83a313f6 0x24cc1d189f08327) (w 0x2dce3bd874496e3 0x2dd609681230039 0x2dde494827d1259 0x106c55acab511cd))) (q (q (w 0x2dee2bb874a96f3 0x20cc5bec8e91025 0xcac34e83650522 0x4b40d44b7f8492) (w 0x205446f884a9703 0x2e1625b86da9707 0x15f42bb8b710ea1 0x18f25c3cb630af2)) (q (w 0x83426e8b898b82 0x1dec2a64b8b842a 0x116453c4b8d8e8a 0x29e634880630476) (w 0xa1c15d82c50606 0x18c11d83a30756 0x2e1c3a886450e96 0x238440e4b8f8aee))))) (q (q (q (q (w 0x2d965b284209723 0x2d8c2be8b8f1259 0x2e5622186889727 0x1c7447f85090935) (w 0x2a6418b83290a46 0x1acc2ef89210842 0x2124475876f0ee2 0x20cc41a87b90f76)) (q (w 0x24e25cbc93d0aee 0x2e661208249172a 0x250c4a08757172d 0x148c24d4b978f3a) (w 0x2e7619584209737 0x1ee44248b97127e 0x2d725cfc3651066 0x1e2c24d801d096e))) (q (q (w 0x2a6430485230a4a 0xf544a089210ec6 0x2e8649e83c907ae 0xdc5ca8b511271) (w 0x181449f855301fe 0x1f325d1c43d0f3a 0xc8404d82b91722 0x10840e983190652)) (q (w 0x1ee43df88490ff6 0xf1c47388ef0356 0x71c2ef83fb0ee2 0x181c5ae41ab875e) (w 0x2e8c4a081ab1242 0x1cec292801d003e 0x12741ae893b124a 0x2e5c1b541ab887a)))) (q (q (q (w 0x1d8c0e9c0ff0f46 0x10f40d587450a9e 0x2e845cc874b0c8a 0x1d943a241ab8aee) (w 0x6ac24d852316bb 0x2e645d08b9f0e5e 0xa041c089290596 0x8ec2168b930742)) (q (w 0x1d2c347869100c6 0x24f42bb8b870ea2 0x2d8c2be8b8f08b2 0x16e40e9854c8357) (w 0x191429187450ec2 0x74e5cc85770e96 0x18141b58b091281 0x153c2a580ff0b92))) (q (q (w 0x24e45a8893e9723 0xdc1b58b95172e 0xa3a5c9cb9901fe 0x1ee41778813062e) (w 0x12044738067005e 0x12ec258877107ee 0x2e4c2a985c90c0e 0x745d180a91282)) (q (w 0x2e7c3978b910a4a 0x2e6415e835d0aee 0xe040e9849b087a 0x9bc11d8289050e) (w 0x24f42bb87510e96 0x126a054cb770576 0x1cec291878b0dae 0x25044908a990c12))))))) (q (q (q (q (q (q (w 0x2a41e483d707aa 0x18c11d842d0356 0x2e1c2bb868f0d22 0x15f45c78459127a) (w 0xe0c49640a996c6 0x2e3c2bb87510152 0x2b92054cb630afa 0xb0c5ab8a990276)) (q (w 0x2db20d5c2870576 0x15f42bb87510152 0x2c241b240a996c6 0x250a0e9c3df0bbe) (w 0x25045cc81d30eae 0x2b962cc83d51746 0x21fc2ae861f1285 0x1cbc3b888e50f8a))) (q (q (w 0x25042ef8ae50e52 0xe8449483d51746 0x1d2c3a8892b125a 0xe7c0d54b098b32) (w 0x16643a8823b074e 0x2b9439a8b088357 0x1d2c49683a11252 0x2b9649585990ea2)) (q (w 0x14943a287551721 0xf545cc8ae5003a 0x24b41d083811252 0x8ec228842d087a) (w 0x24ac2cc875100c6 0x157439a836695cb 0x1f143dd887f106a 0x187c3b888e511d6)))) (q (q (q (w 0xf7c2ef80ff0e8e 0x16e44a0854d1286 0x2c2629187550ec2 0x2c243a283811259) (w 0x24ac572849b0a46 0x1d445af89210356 0x116c22c8599126a 0x18c11d8451085a)) (q (w 0x2b9649e80a90d1e 0x1ee4120883306d5 0x250c30f864a9613 0x123455b88c296af) (w 0x2dde2028b638dca 0x23e45c3c8df1105 0x2e461ea8420971f 0x1eb25c9c407083d))) (q (q (w 0x2c4108b9791ba 0x2c8e3428b229733 0x1a1434482e70db5 0x2e861f682ca973f) (w 0x20cc2ae873506d1 0x204c3e287b910fe 0x2e8e12482911022 0x2e825d2c8df1029)) (q (w 0x2e9e1bc8ba187ce 0x2c5cbcb9710cd 0x2b1c3274ba9891a 0x1ee447387709757) (w 0x2ebe2268b9e975b 0x219a5d8c8e70edd 0x2e5c2464bb391ba 0x2ed61a7837a972f))))) (q (q (q (q (w 0x1d1c5dbc61f0ab9 0x2bce579887e9773 0x2eee0de85f70b8d 0x1a1a5dec6d10d09) (w 0x1e443274bbf8da2 0xfa41f882ca8f23 0x2ce63058b3887d3 0x7436b8039097d)) (q (w 0x6ec076849b0596 0xfa40f881ed037a 0x1d845a14bc19672 0x28c04f849b003a) (w 0x2f0e10d8b391782 0x193c5e2c7d30f2d 0x10425e3c4070c4a 0x2f2610a820f077e))) (q (q (w 0x3f23dac7b70f69 0x1c545c247b786a6 0x1a1c156868905c2 0x19da5c2c3a704b6) (w 0x21d445785370e62 0xb8c16548af8f72 0x29ac1bd8379081a 0x49c00e4bcb869e)) (q (w 0xd3c1bc8137179b 0xf744958b6d1242 0x1d125e7c3c907ae 0x2b1c3244bd186aa) (w 0x2f56450864a97a7 0x2c8a5ebca8311c9 0x22a44434b238d66 0x2f6e040848097b3)))) (q (q (q (w 0x2f5647387b917a9 0x19143d14bdd8ee2 0x2d5e5ab893497bf 0x7457cc12715f1) (w 0x49c5904be194da 0xe4c0b6892297c7 0xd5c20f83fd080e 0x85c10d80be97cb)) (q (w 0x101c49181b903d6 0x1a745d14be7883e 0x1de43428ba39272 0x3c429d87450866) (w 0xe1c1c18be701fe 0x9bc1ab8be516da 0x21fc3e28873108e 0x145c4a187470aba))) (q (q (w 0x8ec49e83e9125a 0x1a245d14be58656 0x2e8e07f8039006e 0x1a745f3c2490521) (w 0x2fae2e1874497d3 0xcc3bc849b03de 0x2fb634486850da2 0x2e8c5f48939088e)) (q (w 0x11442168b6d0702 0x250c3a3893d04de 0xd541654bef925a 0x1a143698bed17e3) (w 0x10b45d18be91272 0x2fb649e83e908a2 0x24aa5f9c1371641 0x1d442358bf317da)))))) (q (q (q (q (q (w 0xcac5f2801d17de 0x9f4140892907d2 0x17242ec8921125a 0x1f14408889f16ae) (w 0x1d1c30f855d10fe 0x10b449f8bdf1286 0x1a3c031826f0476 0x24d428b8459127a)) (q (w 0x2a4572893308b6 0x227c3254b5788a2 0x2fb643f87c517cb 0x187c2eb8bef8aba) (w 0x1e744a189410e8e 0x116c49a851716ae 0x2b9449980a908a2 0x2fd63a38bee96af))) (q (q (w 0x192a5fbc5d70a2e 0x2f3c3b84bf98bae 0x2fe445087b911ce 0x175c3ab8615125a) (w 0x10b43ce89431282 0x24cc05480630476 0x250a5fdcb5715ca 0x145c5ab861517ea)) (q (w 0x2b94499845b126a 0x29aa5fec4510152 0x2ffe496892b16da 0xf2600cb6d0ea1) (w 0x294173847108d6 0x1d44195878b1746 0xfa45ff801d0596 0xd5c1aa83811252)))) (q (q (q (w 0x9f41408389071a 0x16f43b0892d0e8a 0x116c49a863d0e8e 0x175c49089411286) (w 0x24fc5fe85c90bb2 0x2d5c30a84dd17f6 0x8ec3228451085a 0x2a4347806304de)) (q (w 0xe265728933127a 0x18f42de87610e89 0x176408c853896af 0x126c36b82ca9747) (w 0x1e343c487610ec6 0xeb25fdcb3907d2 0x8ec5fd82790502 0x24fa5fec35d127a))) (q (q (w 0x1db43598b230e32 0x2ff44a085d70eae 0x1d3422c846b08de 0x1a3c348842d0e96) (w 0x2e8c49088e50712 0x157443f87c510e6 0x145c228861f0e8e 0x2b960548ae51266)) (q (w 0x2b94591cb6d0e99 0x1d5c3b843898712 0xe2422d893495cb 0x2afc32543899286) (w 0x1eec475876c97fb 0x27f25ffc53910ee 0x1dc2601c9f70d6a 0x2b3c20d4c0596f2))))) (q (q (q (q (w 0x2752604c367180f 0x145c29c4c0b822a 0x1c7c1708718981b 0x2fb65f68a7e981f) (w 0x107a608c5870e95 0x1c7c5154c138656 0xa1a60ac59908de 0x288260bc3030536)) (q (w 0x2ad43b74c198b32 0x30761eb84211837 0x27c260fcc190e95 0x1bd43274c218b32) (w 0x239c45387930ede 0x1f143dc87bf11e6 0x1d5c4238849109e 0xcac2cc89c29847))) (q (q (w 0x2aac1eb8c230842 0x309635e876e9847 0x308e30f87471845 0x1c7c613c3170841) (w 0x1acc3dc8bb09853 0x28ac21087191092 0x11bc60a8599062e 0x308c3488aab07ae)) (q (w 0x307c3ab8c21073e 0x1f9a5d8c0a90e96 0x16645174c23950a 0x2ec63a58bb11857) (w 0x2ec4616c27d1841 0x9245a04bb18e96 0x1ee441983650482 0x307421086b31092)))) (q (q (q (w 0x1f043f74b4187ae 0x2ec622d8bb08fdf 0x193a617c1490319 0x2ec43a64c3189ee) (w 0x30ce22d89f29763 0x253261ac5390a2e 0x9f44ea4c37821e 0x30ee56a88ea9873)) (q (w 0x1acc219876d0a7e 0x14e261ec6870d12 0x23ac43d87710e5a 0x20d441c87bb0f7e) (w 0x23bc5958c34906b 0x28043ab83d70ee2 0x45413e85d70152 0x2a43dcb2d1872))) (q (q (w 0x294a61ac7af0f5a 0x1cbc1208249187a 0xf5c41a836706d6 0x21dc29c4c398bae) (w 0x23ac39a88778f76 0x30f641a877106ce 0x30fe3dc87e7031d 0x2a43478c3913a5)) (q (w 0x2ec41c4811510f6 0x14e45588bb69873 0x21d2620c5170e8e 0x1cd429c4b7d96fa) (w 0x310e419887506d2 0x2a4622c3d71879 0x2ec41c481150bae 0x1b7261ccc390eae)))))))) (q (q (q (q (q (q (q (w 0x311e38d871f0966 0x2fda624c1bb0421 0x116c4ee8bf78c3e 0x300a625c0a908a2) (w 0xaec1628303188e 0x1d34625839f050e 0xe245d8887b1872 0x1a443b480630476)) (q (w 0x311e30f89f29807 0x1ee4450845b0c96 0xe7c601876d11ce 0x175c05487571896) (w 0x300e5d88c390e9a 0x27ac626c39f1401 0x30e43a68c03189f 0x3146038818c9807))) (q (q (w 0x25d2629cc4f0e99 0x192c10b861f0c4a 0x1d1445080f701f6 0x239c31e87670f72) (w 0x1b6c3b6801d0926 0x1c7c359836d04c6 0x11ac23786850d12 0x1da4322842d08b2)) (q (w 0xc0c22d87570bae 0xb0c162830d0616 0x312c1cf82870576 0x1d2c3a68c0318a6) (w 0x8ec5d8887b1872 0x2a4347869100c6 0x149c5ae436d8712 0x2ec601d826490f7)))) (q (q (q (w 0x2322601c1151889 0x1acc38e4c39904e 0x1db4625c4eb188b 0x12a43b64c538ca2) (w 0x239c4538c5298ab 0x212442787b90f7e 0x2fc41c947bf8bae 0xdda629c23b0502)) (q (w 0xf043a24c57869e 0xb2c629835518b3 0x206a62dc2810476 0xd4c00e481b8f82) (w 0x317e13c82ca98bb 0x20ea630c1bb03d9 0x2e6415c47c18f82 0x318e1cf8bb49733))) (q (q (w 0x1a22632c1151885 0x319429f82410866 0xd9a633c11510ea 0x31a63978835906a) (w 0x300e60183d7022a 0x175c6014c6b9376 0xe240548c0298db 0x208415c4c6f8bae)) (q (w 0x31ce61d853898e3 0x31d6391872717fd 0x239429c872d0ed9 0x1cac33b4c7790e6) (w 0x31ee433848c98f3 0xf961f583e50595 0xdfc1bc825918b9 0x14dc396877087d7))))) (q (q (q (q (w 0x31763dc887511ce 0x2294467c8d1119d 0x194463fc70918fb 0x29943ce8a629903) (w 0xa1c3b18bd09907 0x303c181829b0596 0x63a14dc23b0e3e 0x9f45004c8580ce)) (q (w 0x20cc47487e6990f 0x2fa2645c18f1913 0x2cec1b44c8d8656 0x2582647c83310ea) (w 0xdc1bc4c91821e 0x325617183789927 0x1d1264bc11506d1 0x30da3bec3770efa))) (q (q (w 0x3e41ad4c37822a 0x32661cf8c5681f3 0x1a1a64dc39f14d5 0x10cc29d4c9d8da6) (w 0x1e5a650c689193f 0x2af43f34ca38e5e 0x1e9c3d2800a994b 0x2f861d38be0994f)) (q (w 0x32a63dc88750a71 0x21242104cab8fce 0x21d4657c7b9195b 0xde41f289629963) (w 0x32ce52d80ff021e 0x32641bc80371799 0x2f361a7839f07ca 0x2a42288c4114c9)))) (q (q (q (w 0xa045e689630bb2 0x10b411d806314b6 0x1a744098290996b 0x21d464187b90656) (w 0x32de28b85391882 0xe7c1a78cb31969 0x28ec1c4823b0502 0x205a659c9ff08b6)) (q (w 0x32e63f58cb591a2 0x1eb4545818f051e 0x32ee24688670f5e 0x2a42288bb714c9) (w 0x32fe3a38a64997b 0xb2c36e84bd18c1 0x12043a48c0f0e32 0x19b46468a610a22))) (q (q (w 0x1e943d388550876 0x2c48e89810436 0x5340a883c912c6 0x94033806b00e2) (w 0x2e8c2e485d50866 0x323c0c7818906d6 0x204441888731886 0x22043e287b90fca)) (q (w 0x274465f8cbd10fe 0x8ec4ff827d0502 0x296c054869104de 0x45428b8a191366) (w 0x1d142df821098c3 0x258c29581bf0436 0x111c1ea849b003a 0xa2c48e842108b2)))))) (q (q (q (q (q (w 0x29fc0c7898100e2 0x1ee443f87e71092 0x14ec43988750f8a 0x1a243438433096e) (w 0xe044e8824914a2 0x27fc13e83870706 0x18c11d8451085a 0x145c52d80a90d1e)) (q (w 0x27a46308241022a 0xe2422d8a3b1966 0x221c56d8792837f 0x1ca43978bb7098e) (w 0x187464b8c830c9e 0x10ec2468249191a 0x1e9c3d7885510ce 0x53400587a50f5a))) (q (q (w 0x62429d806b00de 0x20c4439889f031e 0x45428b87e51022 0x294256dc5cb0baa) (w 0x2ede12082490d12 0x2a428b8bb914c9 0x2b6c6214c6188a2 0x21fc44087c50f72)) (q (w 0x9f44e88bb718c2 0x1d343a8846b13fe 0x32cc4f48115037e 0x2a4347826f08a2) (w 0x296422d8a3b0712 0x157a0dfca191366 0x1f0464b4bb78292 0x5241fe8c9a98c3)))) (q (q (q (w 0x21240c4841b191f 0x14e443a87b90fce 0x2fb63108bec9967 0x259408783dd1965) (w 0x27ac5008281179a 0x18c11d842d14be 0x32ce28b85d70152 0x32f629c8ca50311)) (q (w 0x2a42288bf71965 0x8c411a8c969967 0x2a46368cb29983 0x116c0df89f318db) (w 0xf7420d4cb38712 0x6240a48c9b07fa 0x1dc2661c7e71092 0x239c29c872d07ba))) (q (q (w 0x255c66187b910ea 0x10b46598281179a 0x175c05480630476 0x31b463789dd146e) (w 0x32ce1c4845b037e 0x2f3611d82811799 0x43c661c95713e6 0x28dc63789dd1966)) (q (w 0xe24031842d18da 0x28ca0dfc1bf08b6 0x4546338c430492 0x244c5e189569887) (w 0xf5430a84eb12ea 0x192c32881f900e2 0x6240c78421083e 0x1ee43f388491142))))) (q (q (q (q (w 0x271419584591886 0x8ec216827d0502 0x454054868f00c6 0x27cc3ce8a39146e) (w 0x45405484511882 0x247c5e1896498cf 0xf5430a84eb08b2 0x1084325865100e2)) (q (w 0x2124450832b031e 0xa043dc89d30fce 0x28044c1887504fa 0x297c28b8bed0a72) (w 0x10b46338a3d1906 0x2a4031823b08a2 0x134a633c1150ed2 0x123417f861d09da))) (q (q (w 0x20fc43380b10816 0x86c3d587af1716 0x2a2c48f87a90f5a 0x53403883cb07fa) (w 0x63c210841f0292 0x11443f388490312 0x28744db8a5d0c8a 0x294a058c9830656)) (q (w 0x31b612082490d12 0xd2c2ae861d1975 0x10cc6368c970e52 0x1ee441988750a76) (w 0x21bc43f8a7f0162 0x274c1958adb0f8a 0x28744b28a0104fa 0x9bc6418a5d136e)))) (q (q (q (w 0x17542ec87690d1e 0x45428b8c670b96 0x2952058c4510152 0x10ec4088adb191a) (w 0x2c3d287a710aa 0x5340a988311982 0x942ea84230312 0x21cc29d87e5031e)) (q (w 0x123256dc517022a 0x1d427b84ef14aa 0x1ebc3e3886715b6 0x2c3d287ad0f4e) (w 0x5340a980250846 0x63c660853b0c9e 0x20c4439889f0312 0x2ee443f87c50fca))) (q (q (w 0x114428b80b10c3e 0x1e743b480a904de 0x319c2e585d5022a 0x56c073853a8163) (w 0x1eac42a87e10876 0xae440e881f0f4e 0x1004202840707a6 0x624646841f0842)) (q (w 0x1f94408884710e6 0x1bc035832b022a 0x2b6e0de849a81cf 0x86c5e081ed0a12) (w 0x237c3f44bc187d2 0x624637c84b18db 0x52c65dc41f1967 0x27c5e08975080e))))))) (q (q (q (q (q (q (w 0x331651b80df003a 0x1fa40c481f502b5 0x134c32788a30f76 0x123431186e109da) (w 0x1eac3d787e110ce 0x331454587a90f5a 0x244c07387c510de 0x454216806b00e2)) (q (w 0xcac503899b146a 0xd541e340e788a2 0x1de424d82cb037a 0x25d43438bbf193a) (w 0xff420382411466 0x205c20f828f191a 0x1fac3dd87bd1096 0x1164073818f0fd2))) (q (q (w 0xa044e283e90656 0x28e44ab89f304fa 0x172c0588a37147a 0x319c2e485d90baa) (w 0x9bc11d842d022a 0x1e74054868f00c6 0x27c58e8b568163 0x25344858bc11786)) (q (w 0x13ac27b845912da 0x193c20385c90bb2 0x227c195841f0c96 0xa043e289bb108e) (w 0x2ee44ea887f04fa 0x27944f385170c3e 0x114421689dd13d6 0x1a3c031823b0c8a)))) (q (q (q (w 0x2f8c5f9801c81cf 0x52407f818883eb 0xff41e48c9b06f2 0x1f94423841f0842) (w 0xcac5dc887f0f8a 0x7d44a5896512c2 0x10b413e834f073e 0x2a4031823b08a2)) (q (w 0x2e2c0338c2e89a7 0x13dc486821b01b6 0x1f9444f864f09d6 0x27f44b7887f0f8a) (w 0x1914228861f1772 0x101c60947ab9402 0x211c50089fd137a 0x1eac53f887f0f8a))) (q (q (w 0xc3418583030f57 0x253c1f78be1050e 0x8ec228842d09a6 0x1e7405880e700c6) (w 0x2a41c4845b037e 0x187c5fa44d38a2e 0x624647841e8fc3 0x32f2437c7e5108e)) (q (w 0x32dc5294b1d8a2e 0xfb464c824104be 0x52464d840d0596 0x9f414089d3163a) (w 0x1f8452f8a011306 0x134c2ec810f17da 0x9bc11d84510a2e 0x1e7405880e70ed2))))) (q (q (q (q (w 0x2a41c4845b037e 0x107c654884887db 0x326c4e283fd0656 0x2a405880e704fa) (w 0x1e7422d83ed1472 0xe2408785d9037e 0x134e22d83ed13e6 0x11ac22c84bf0935)) (q (w 0x1de43bd82e508de 0x1d143be87510ec2 0x27cc1a7839f18b6 0x1a3c21684d30a2a) (w 0x2a41c480b101ce 0x1e7422d83ed146e 0x90414744d3837e 0x27143be832b1516))) (q (q (w 0x27cc13e834f073e 0x281c13785150a36 0x14e43ce8a391336 0x123443387af0f5a) (w 0x1944311861909e6 0x21d445188170c96 0x1fac3dc87bb0f7a 0x5240c487e70fd2)) (q (w 0x2c4073868f09a6 0x28f451a8a070152 0x1e7422d83ed1472 0xe2408785d9037e) (w 0x39c1f68a371986 0x18c216879d0162 0xe2422d81bf0152 0x17645fe8ba28163)))) (q (q (q (w 0x145c5dc8a0087db 0x116c054845113e6 0x8ec60b44d390fe 0x21d628b8bb88efb) (w 0x310a5f0ca3914c6 0x255c2ec83d5195e 0x28dc4e28bfb0656 0xf546588ba297db)) (q (w 0x2fec195896517eb 0x145c43a8a5f13a6 0x10b45f080e717da 0x39e347823b08a2) (w 0x2f8651e8a7f1305 0x9242ec87b918c9 0x277451989571092 0x2f8443a8421138a))) (q (q (w 0xf2401e80cf0422 0x14ac3c4801d0286 0x99c39d85b70b86 0x1b1c5fd829b0936) (w 0xc5c1a086ab0d9a 0x39c38f8c0f0e32 0xe7c1c1838116ae 0x524269827d0502)) (q (w 0x18c11d8451085a 0x1d34054868f0d22 0x1164235847108de 0x116c0df80b10e96) (w 0x21fc1c486450a5e 0x1f9c4748c42807b 0x30dc4ab81890bb2 0xe7c4e28bfb13ba)))))) (q (q (q (q (q (w 0x1d3411d827d0502 0x21d4067c9f3146e 0x2a43478451085a 0x25942ec8b1c81cf) (w 0xa041cf8bfb186e 0x39c0678a0114be 0x8ec216887f007a 0x11643a680a90d1e)) (q (w 0xe2422d81bf0162 0x33e5d18964807b 0x297c4f5851717f6 0x8ec140839f147a) (w 0x1eaa073c74d1402 0x2fec186830b04f2 0x145c3f085d9129e 0x1df44f989fb0e3e))) (q (q (w 0x18c11d8451085a 0x17243f042678d22 0x1ac451b87850a2e 0x1cbc3c943418d56) (w 0x9242638c9709a7 0x2154433843b091a 0x1eec3d387af11f2 0x17542e587a50f5a)) (q (w 0x2a2c29d88830c9e 0x187c3f0814d00de 0x252c28b88750e8e 0x25344a3895112ba) (w 0x2e8a3d2cc3712ae 0x192c30f89dd1552 0x6240c787a50bb2 0xe7c1a08bfb186e)))) (q (q (q (w 0x39c133827d0502 0x2a411d8451085a 0x1d2c22c846f0e9a 0xe2422d81bf0162) (w 0x227c43988310fca 0x308201ec03d0f8a 0x2c63a5803d0502 0xbfc37284011871)) (q (w 0x3052073c7930f2e 0x6fe348874b007a 0x2fec1958b9112a9 0x11642cc8a291386) (w 0x1d2c21688471556 0x18c11d8287073e 0x2d4451242678e9a 0x270c1ea810d0d0a))) (q (q (w 0x11ac4aa86d71556 0x10b45fd849b0b32 0x1ac43b182cb0ec2 0x14543a2834188b2) (w 0x99c3e2887f0aba 0x1a3c22887470c3e 0xe7c3a5803d0152 0x18c11d82870702)) (q (w 0x6fc61583890e9a 0x6fe058874b007a 0xb7c17083410f0d 0xe2434786f10686) (w 0xa1c1cf874b007a 0x1d34031823b0162 0x2b7c43f4267837e 0x2ee43d2c4210683))))) (q (q (q (q (w 0x255428a83d50f4f 0x28bc5158bfb0536 0x16642378aab1452 0x1a3c228842d08b2) (w 0xe7c3a5803d0152 0x18c11d80b1050e 0x6fc18b86910e9a 0x1d2c01e8c2d04ce)) (q (w 0x6fe22d8c188163 0x6fa133c03d13e1 0x2c63a5803d0162 0x28943a287790d09) (w 0x20545dc8c8d0a2a 0x228c3e287bb10fe 0x13ac234864f113e 0x187c3ce8a2b08a2))) (q (q (w 0x10fc342429b945e 0x1d843bc849b0f57 0x323428a8a250e8a 0x1eec43f88151772) (w 0x10b444f88a30f8a 0x28ac5178a2908a2 0x2ca455448158f3a 0x25cc5e1895507aa)) (q (w 0x11442168a7f1772 0x2f0c4aa48679452 0x108420383d512e6 0x21fc3e28847083e) (w 0x193c27b891110ce 0x2d5c30f829b102a 0xcac22d84591442 0x9f414083811386)))) (q (q (q (w 0x191421689db04ce 0x1a3c031826f0476 0x28ac5178a290152 0xe2401e80b10f3a) (w 0x99c1cf89f084cf 0x323c53b4267807a 0x21fc4798bb90abe 0x734325429b8c3e)) (q (w 0x211c44f886f0842 0x6fc30f829b0f8a 0x7d44e189550656 0x114421689f104fa) (w 0x28bc05480630476 0xf4058879d1456 0x73613387510712 0x1b4c13280331781))) (q (q (w 0x1a244b989551222 0xf5427b85c90d0a 0x193c3258a25080e 0x227c646841f0842) (w 0x276c5148811108e 0x30d20fac9c30656 0xae400e8821003e 0x316c1c982cd06ae)) (q (w 0x54c1fe8401080a 0x29dc28a851f0292 0x21fc4798bb90abe 0x6fc30f81f50f8a) (w 0x9f4140845908d6 0x9bc11d8451085a 0x265c054868f00c6 0x28bc5148a271406))))))))) (q (q (q (q (q (q (q (q (w 0x99c3a8879d1456 0xe2401e80b1039a 0x15320dfc03d13e2 0x126a0e6c0ff0b92) (w 0x17cc0fac35b0592 0x2e342a684b501ea 0x7d43a242678a9e 0x152c3bd86050be6)) (q (w 0x99c075801d0072 0x11842c385210ae2 0x1a3c031823b085a 0x99e5ad895683eb) (w 0x7d630a81f5188d 0x10b451b845916c1 0xb2634780630476 0xb2440ac5210ae1))) (q (q (w 0x7d42cc8751070e 0x6fa0fac6150c3e 0x2b7424d48678b32 0x1dee3a287610ef6) (w 0xb432784eb0901 0x10f43e28553113e 0x126c00e887f0b92 0x148c2928bb90fc2)) (q (w 0x10b44e6877b0a2a 0x2d9c327486f88a2 0x18142a980ff031e 0x1dea474c89f0fca) (w 0x32345264adf9736 0x1aac4f28a570d0a 0x20443ce88e915be 0x27946468a5691d3)))) (q (q (q (w 0x10f42218adf149a 0x23a63ce881111d2 0x14543a286b10ef5 0x23a43e2887f1772) (w 0x116c22c82c910de 0x9f443387510702 0x9bc11d8451085a 0x7d4054868f00c6)) (q (w 0xb261c480b1037e 0x228421086fd0c9d 0x1e4c41987b91092 0x23cc5dc872d1552) (w 0x219e1ea874710fe 0x13ac56f843d0901 0x227c1b3864f068e 0x43443387c51062))) (q (q (w 0x253c4ea89fd07aa 0x2d7c1338451085a 0x10b422d845913f6 0x2a434780630476) (w 0xeb414e81f50f3a 0x2c416481bf0ea2 0x7d60df85990712 0xdc5ca42679402)) (q (w 0x2d4400e855314a6 0x4342928605087a 0x25943bd8adf07aa 0x16643a88b5f0702) (w 0x99c13e89d308b2 0x7d464189eb14be 0x1a3c031823b085a 0x6fc05887690712))))) (q (q (q (q (w 0xe9c5d083ea8163 0x6aa0fac23b04f2 0x1a3c031842d08b2 0xa1c1a78ba68357) (w 0x6ac05842678476 0x16643a842c9837e 0x1dee143839f07d7 0x8ec14482c9058a)) (q (w 0xb2605881bf00c6 0xa6e44f88f50535 0x7d2433c9cd0355 0xb24433827d13f6) (w 0x10b40df80b115f6 0xfaa058c0630476 0x113434441bf874e 0x6ae16281aa83eb))) (q (q (w 0x1dea164cc6f0319 0x18c11d81bf0356 0x27c414d864a8357 0x6fe2ef8a2f0c3e) (w 0x6fc14dc45b1441 0x6ac51680a908a2 0x27c20dfc0b1007a 0x10b40df8955179a)) (q (w 0xf40d58a2900c6 0x28b45ef836c8357 0x6fe378803d0162 0x28ba1b6c3d70edd) (w 0x4440c7477b8eae 0x1eec0058a8b0fd2 0x193c3d788a30f5a 0x39c15c84c71042)))) (q (q (q (w 0x10042028b410642 0x280c4cb8a6f0f26 0x1eb65178757144e 0x193c3b783171895) (w 0x211c44f88e50842 0x147c0a987ac8f5f 0x23cc2ae855f0e6a 0x187c3d787c510fe)) (q (w 0x28bc1eb87570e8e 0x9f44e181bf1456 0x1a3c348845113e2 0x6ac4ed83890152) (w 0xa6c058803d145a 0x18542b8403d807a 0x22840c4864b0292 0x1dc447387b90fce))) (q (q (w 0x2a644a7810d0bbe 0x14844ff89fb07ae 0x161c031823b085a 0x6fc3ab89fe837f) (w 0x2c41c480a908c2 0x6e40f541bf807a 0x10b42cc8b5e8537 0x1e8a3d6c0630476)) (q (w 0x1eee05886450de2 0x6ec3b380f90e89 0x125c27084dd042e 0xff45a7894f0f5a) (w 0x25bc28a87350292 0x29fc5dc855f14de 0x1ebc3e2887f11e6 0x187c3dd89fd07ae)))))) (q (q (q (q (q (w 0x1d5c4fd89f30e8e 0x8ec22881bf13fe 0xe24054868f0d22 0x6fe01e81ab0162) (w 0x3723ddc21b1219 0x1fa610d80a10672 0xd9c410c72f0ee1 0x1ee441988e710cf)) (q (w 0x1fc647087f090df 0x31120dfc1bf1401 0x2bcc2af48a3862e 0x2d3c39a87e091d3) (w 0x2ee253fc7570bbe 0x1ee443f88331552 0x2a663f287e70f8a 0x1084398828d0cf9))) (q (q (w 0x21fc42488b31772 0x20dc3e287b90f7a 0x9241b588311066 0x1204219844314a2) (w 0x19c038891d0a22 0x29846418a99031e 0x1ef608683d50b32 0x29444248b091729)) (q (w 0x1ef41958b510842 0x1eb44b183d5021a 0x1a3c2288a3b08b2 0x296c1c4803d0152) (w 0x2c40df827d13a2 0x16fc31e47bd88b6 0x19c61f4a9989ba 0x3fc3b8848111ce)))) (q (q (q (w 0x152c2a785c90962 0x239e3aa873b087a 0x131c3dc88a10c9d 0xdac07387931066) (w 0x256c3e2824911e6 0xb3407f84430f5e 0x152c37887470c3e 0x1e8c4b282cb0a9a)) (q (w 0x239c24d87650b72 0x251c4ae894b0b32 0x191421687ad12ae 0x1cec35883d70476) (w 0x7bc4a247b98eaa 0x1a4422c87b88f8b 0x9f401e80b10152 0x1ef41c481bf0502))) (q (q (w 0x187c4e947b988b6 0xd5c3a24833938a 0x6e407e48e78a4a 0x275256fc1291553) (w 0x16643a541bf837e 0x2bcc0d581be95e7 0x187c4f541bf807a 0x1acc3ab877295f7)) (q (w 0x279c288871d13d6 0xc5c194832b1216 0x22a442788ef0842 0xf7457d864b114e) (w 0x26ec3d6894d0bbe 0x2a434889dd13ca 0xe8422d84590356 0xf42cc8751037e))))) (q (q (q (q (w 0x2c2639783668ee7 0x219e477883910cd 0x26dc50e8b971515 0x129430e883314ba) (w 0x1944325814d0b66 0x63c0c481d103aa 0x22a43f687fb114e 0x177c5a98a7f10ce)) (q (w 0x1a3c2168451021a 0xe8422d81ab0152 0x11641eb8389037e 0x1dcc01e85990ea2) (w 0x12963f089648713 0x141c4ad8b5112c1 0xb401b8481172a 0x12942e4855301fe))) (q (q (w 0x145429184450936 0x255c4738745003a 0x1eb41c487b91296 0x1a3c21684510476) (w 0xe041d0845b0152 0x116457983d7037e 0xf42cc875100c6 0x1f8452f43898ee6)) (q (w 0x154c09c895e894b 0x111425285c90bbe 0x239c3a2801d0a2a 0x8ec1c486b1146e) (w 0x2a4347842d08a2 0x6fc1c0845b00c6 0x6fe01e85990ea2 0x2bcc0df87bd13d1)))) (q (q (q (w 0xf605881ab007a 0x2c60bf859d1801 0x1d420d5cb6f0079 0xf40d581bf8b4a) (w 0x12962c987508713 0x14b43a245b38746 0x1eb62ce87508ee7 0xf43dcc3a3037d)) (q (w 0x2efc5d886848f7b 0x23d440847fb8da2 0x257e3ce871e914f 0x243253fc525160d) (w 0x23d4112889f1862 0x21d45fa887f129e 0x27cc30f89f10a2e 0x1ef46194a8b8656))) (q (q (w 0x2d060de81ea963b 0x108420383c912de 0x2ce45ba849b083e 0x2e8c4fb894f0ff6) (w 0x211c4088873191a 0x145c43a887f11ea 0xcac5458b1d13e2 0x10b422889bd13fa)) (q (w 0x1e7422c835d0d1e 0x1df415d8a791402 0x8ec1438645058a 0x1d2c3a883ab00c6) (w 0xe243de845b0b4a 0xe2613780a9007a 0x1fee0e280fb0e89 0xe263de838913fd))))))) (q (q (q (q (q (q (w 0x20d61ef81191069 0xd92545c0ed041d 0x1ad43b64b1d980e 0x2d3e2c989f29673) (w 0x15c429385290389 0x85410b821913e6 0xa1c161830d0616 0x8ec5a787510756)) (q (w 0x1ef44b781c580c6 0x2d3e01e86150c3e 0x3e441a8ae1129d 0x15ac2258745068e) (w 0xc34185896f038a 0x1d441d582870586 0x1da4031823b0b26 0x7164f985d706ba))) (q (q (w 0x1cdc37282371871 0xf441b084c705fe 0x29bc35182d70dea 0x1db43b886490f26) (w 0x239444f88f911b6 0x221c47a88df1152 0x21d4620887f1106 0x175c3ab87470a2e)) (q (w 0xd843de81c486c3 0x2a43478451169e 0x27c20e2c389007a 0x1d9c3fd456b8f5a) (w 0x1fec2e28bea8ff7 0x85407c82190ff7 0xb14186830b042e 0xeac143896f0586)))) (q (q (q (w 0xd74031823b0ad6 0x164c5a389f08ad7 0x4944f848838476 0x220c31e85bd0b4a) (w 0x1914031842d0476 0xeac3d6412589ba 0xb1451482871107 0x8ec3de856b024a)) (q (w 0x1da401e868f00c6 0x1db2092c1c50712 0xaec53c41c58b92 0xe8c1d5877d050e) (w 0x18c11d859d0f5a 0x1dca2b5c03d0c8a 0xd6c3fd81bd0ece 0x25bc0b3815d0426))) (q (q (w 0xa1c161830d0616 0x8ec1d183ab032e 0x1d120cbc35d0ed2 0xd821e2c3c50786) (w 0x65c0df43618c3e 0x1a3c031842d0ad6 0x65e0928389007a 0xd6c1d582c3050d)) (q (w 0x5940ae87450ea2 0x18f432085bd0b4a 0x8ec2b684dd1532 0xeac0df456b80c6) (w 0x25f40b282870adb 0x4942b58197058a 0x191434780630476 0x1eba092c35d007a))))) (q (q (q (q (w 0xf5c2038797153a 0x19143d189f30e8e 0x1a4431287570ed2 0x1ee409283890152) (w 0x1efc20d4197807a 0x64c1eb840713e2 0xe8c1d5877d0f46 0x65c2c984610ea2)) (q (w 0x18c2168757024a 0x2a432286910d1e 0xd741c48769007a 0x4961d18a008153) (w 0xf40df80a9007a 0x123455b889a8153 0xeec1fa41938c5a 0x2fe18680be832f))) (q (q (w 0x10820d4c08f0351 0x234447643898652 0x323439788170ede 0xeee35a83d716fe) (w 0x1d422b5c3ab0ea1 0xea43a8462d8746 0x1dce5b787508c83 0xf40df80a90355)) (q (w 0x6ae17183f88153 0xfea3d7c5a50c81 0x1d321fbc3f7057a 0x2bb438143fb8756) (w 0x1b8c18d87bd8f26 0x1fee1d1874c8f7f 0x2a440bc5a50e95 0x167c4fa403d807a)))) (q (q (q (w 0x2772443c74b0153 0x226e49589db0af6 0x1dba4bec59f0e95 0xe7c3a64a79969a) (w 0x2ade4be8a489533 0x138456d4aed807a 0x10b454a82150422 0xbc36a8264952b)) (q (w 0x10fc24086850d12 0x14ea36ac59f0a0a 0x45428b857b1962 0x2e7c2198443145e) (w 0x294c22d8a3d0daa 0x9bc4e9832b0776 0x298c52f868f0476 0x29941eb835d0f42))) (q (q (w 0x2bb401e8a490f3e 0x4943a843bb990e 0x29241dd89430b46 0x168c32043bb807a) (w 0x1a3e21985528c83 0xeec4f58c4d0ea1 0xeee01e8a490b3e 0x120236ac7b913e9)) (q (w 0x32cc2104adb805e 0x2d1e1ee842095db 0x22b241ac5e51069 0x70410b4b4d91ea) (w 0x1e5a0e0c40d02da 0xe4a5a7c62b080e 0x19e25a9c3a302ca 0x2d6e1b48b578e66)))))) (q (q (q (q (q (w 0x214c46f883b1162 0x1d4241dc8f111d6 0x2cf43814b5f8b0e 0x2d86087894e967b) (w 0x14e25b3c0b901b5 0x6c457a4b758bca 0x2d3447941b1835e 0x2dfe6528186969b)) (q (w 0x1d325c6c5970e9d 0xaf42094b978f42 0x19ac34b4b9b8576 0x3c006817a974f) (w 0x2dfe5bf853a9763 0x15ba5dfc3b707f1 0x324c64c4bc18c66 0x18bc2b74bc3869e))) (q (q (w 0x14a42b9462f8a4e 0x21fa5f0c171179b 0x2ac429c487f914e 0x5444b948a794e2) (w 0x2fae65581869563 0x1dc25f6c59f0ea1 0x1d5c5fac5e518e6 0xdda5fec10f17f7)) (q (w 0x301e15e835104d2 0x303e03080630729 0x1a52609c4df0ddd 0x30ec3ba4c158cd6) (w 0x1dd621a86bf0a7a 0x23ca458c8df1161 0x1ad43b748f39582 0x299431589809583)))) (q (q (q (w 0x168c3a74c179476 0x22ce46888b29833 0x6aa610c7a10ea5 0x6ae1bd8379076e) (w 0xe4218ac0b90629 0x10cc25f4c2d8502 0x6ec1e34c338d66 0x160e2c188149873)) (q (w 0x1a4a40ac4330cf9 0x24423f4c3f8dbe 0x310e36387869883 0x1a5a257c305095d) (w 0x185410a4c4580b2 0x1db45538708988f 0x312e3a08376954f 0x199a62dc74106f5))) (q (q (w 0x1ed40054c658966 0x319e3ab8aa68f6b 0x852639c2850729 0x1d1c5a74c878172) (w 0x324e1db8412991f 0xe4254fc407153d 0xc2c1ca4ca9861e 0x324c655c34f14d6)) (q (w 0x32541bd4c9394d6 0x21464298850992b 0x32c647e8caf883a 0x852659c3fd0721) (w 0x32de2078397061a 0x18ac5a78b8f0ac1 0x33163a387571987 0xde46558bcb1925))))) (q (q (q (q (w 0xcb449f4cc7869e 0x145c5fe4cc991fe 0x332e02f839097fb 0x1eaa666c40f1859) (w 0x4645ba47ab8d92 0x33463358692999f 0x2d3a453c517114d 0x1d1c20387571962)) (q (w 0x200642988009963 0x1d4a610c5a31841 0x1d5c5a747538b3e 0x27fc1ee894e969f) (w 0x12345d9885699a7 0x101c59348578876 0x2dd45304b27969e 0xb941344bb392c2))) (q (q (w 0x139c5464cd58066 0x2be01a80ae951b 0x335202ec05d017d 0x8f41ad40bf8472) (w 0x1d9e358876686b7 0x113a296c42f0a59 0x8ec143444f8856 0x1bbe35686ee850f)) (q (w 0x1b6a36cc6ab0db1 0x1aac36e46db8d56 0x9a611c82688dbb 0x9aa132c23904c9) (w 0x8e4136426b8472 0x3e61e180f884db 0x304a1e1c239095d 0x1a8c36244af8d5a)))) (q (q (q (w 0x1b0e35186c28d8b 0xd32139c23304e5 0x108c21d434d846a 0x115621284548877) (w 0x1b9221cc4230871 0x8c412846e58d4a 0x2cfe03e8b3e84a3 0x2f0a5a4c9b91691)) (q (w 0x15e443a4bc3873e 0x304e1d0875090eb 0x2d3a66ac58f0ea1 0x15e45fb4b4f8e8e) (w 0x2a5610e8a9497ef 0x2ff2603c2c7180d 0x17843ba4bfd8af6 0xd862bc83608eeb))) (q (q (w 0x2f2a593c747164d 0x24c45e74bcb9956 0x1ece3d9800a979f 0x2a3d4c7a90015) (w 0x1f0c029400b8f62 0x3a63ed80e880a7 0xae23d8c81d0571 0x208c15c47c3903e)) (q (w 0x1f6e41582da8573 0xd3216dc82905b5 0x218c246434d905e 0x207e432848c903b) (w 0x1232411c8690919 0x21b4246482990d6 0x20ae46c8736891b 0x1ffa39bc8db0e6d)))))))) (q (q (q (q (q (q (q (w 0x23d402947ff91ea 0x1f6e46887da80a7 0x1fb2415c8df1055 0x214c3fe47ed9152) (w 0x3a642980e88ffb 0x1ec2417c8e11181 0x238440e47b191c2 0x20164718804903b)) (q (w 0x1f0a3d4c8e30f51 0x238c40f47c391c6 0x203646e880c903f 0x223a429c8dd10b9) (w 0x231c403485d91ba 0x218e46388b8900f 0xae2005c8c70015 0x231c41142b9918e))) (q (q (w 0x1f3e44e87ce9047 0x21623fac89d0fe9 0x227442f4859913a 0x219644e889690bf) (w 0x20a23d9c89d0f65 0x21143eb4829913a 0x1fde42287f68faf 0x1f423e5c8450f95)) (q (w 0x125400e47d1908a 0x10be217801c892b 0x72215c42b0039 0x284c00e48459326) (w 0x10b6216801c90d3 0x72218c4310039 0x126400e44918922 0x21ae4e0801c8933)))) (q (q (q (w 0x72436ca110039 0x286c00e488f940a 0x227650f801c912f 0x72454ca170039) (w 0x27bc00e48b99412 0x231e498801c9183 0x72468ca0d0039 0x243c00e48d993b2)) (q (w 0x764a9801c91b7 0x126a00dc01b0935 0x4c24d48dd932a 0x5e00b849a8027) (w 0x3e224dc9ad11b9 0x8bc42240f9847a 0x21a64d58868908b 0x21aa218c23f0861))) (q (q (w 0x2694436486b930e 0x223e4cc888e90db 0x227244bc9b5112d 0x26c4454489d9372) (w 0x22e64ce88b89153 0x231a460c98f1181 0x268446848c7924e 0x23664c588d891a3)) (q (w 0x7246dc90711b5 0x314c1cb401d9292 0x237e4938bce91bb 0x2d6a470c72915d5) (w 0x92434048e38492 0x92457f836491eb 0x243e222842e920f 0x24c61ea83d712c5))))) (q (q (q (q (w 0x25261a583491731 0x91e1b58367048e 0x241e5858a7b120d 0x1794210886f1091) (w 0xd92437c11907aa 0x23ac3e088b116ae 0x1a7435a876f11e2 0xc141a249538492)) (q (w 0xaa416e826c9327 0xdea4cac27f167e 0x2bd24d5c25b06a6 0x19f435182d10952) (w 0x101c50049ad8cf2 0xd3c12c837a9383 0xf5c1ee894c93b3 0x2cd413d842e93df))) (q (q (w 0x5a40af88d8940b 0x283613e86949413 0x1cac41b88b30cf1 0x92434e895306ca) (w 0x254e4a9872f0d6a 0x301c1a8803706ed 0x92c42a84389423 0x13b433c8677103a)) (q (w 0x1cac3ac85d70bb6 0x233c56087770e12 0x21244268a7b150a 0xcac35a869d0842) (w 0x146c28c8ba89427 0x17640878b18942f 0x287e652853e9437 0x13cc6404aeb831e)))) (q (q (q (w 0xec457a4aff8d6e 0x107c28c824505f2 0x14e414b82950842 0x31b455e8cb51096) (w 0x2cd60c787e70fd6 0x2ea25abc2e70db1 0x8428c806b098a 0x63c325865101ca)) (q (w 0x2b1c0e881d50a72 0x213c3fc8abd18da 0x108457688491096 0xcac2ec810f15fe) (w 0x281c4cd83ef12ae 0x861e4869d146a 0x281c0108a131475 0xd9a010c3c9146a))) (q (q (w 0x3965858abd1676 0x1c0a28ccc691879 0x9bc1484b3b8dbe 0xd44508837896b7) (w 0x2f3e30581ec9423 0x1232603c6191665 0x123261ec4ed09e6 0x49c4474c538d6e)) (q (w 0x1b6439e878a98d3 0x2fc05080a306fa 0x1cec2b94ca583e2 0x3366085818e99af) (w 0x2ba63288ae90e11 0x1c1a30dc61b0c95 0x1a9438147918f22 0x8c41484cdb8d46)))))) (q (q (q (q (q (w 0x149c5dd4cdd8466 0x23525ddc7610c72 0x5bc07e4cdf8fde 0x6e41a98ce18a52) (w 0x23543c84ce3824e 0x2c3f147919156 0x414026815b82b6 0x63c0c682950226)) (q (w 0x1f8e40d8cdd0fde 0x339641488bf0d89 0x186460387d30c95 0x18643254ce78b96) (w 0x2cc2675c5cb19d3 0x172c30d4ced8b92 0x4140a581888c37 0x2a7453b853899df))) (q (q (w 0x192c450889f157a 0x33ce36f870699e3 0x33d607f824106f9 0x20f267bc7630f11) (w 0x2bfa1f1c3e30572 0x33d414b483d8baa 0x2bfe5d28c6d031e 0x33a2005c00b0fbd)) (q (w 0x18543cb4ce98b9e 0x4ec2a64cf58eaa 0x181456e4cf98c12 0x33f608087b299f7) (w 0x297c00980171139 0x27c04080dc99ff 0x4c28080dc9a03 0x1942681c09f0102)))) (q (q (q (w 0x10243cb4d0589e6 0x1ac0a7818c8813 0x342622d856e9a0f 0x2272685c5210b0a) (w 0x175c3284d0d82f2 0x1aa43b78a589a1f 0x1d5c5604d118d46 0x1c1c267864e9a27)) (q (w 0x345666d8c3d091a 0x2c6a68bc5850a99 0x1d6c3b84d1982ea 0xbd417b87949a37) (w 0x109c21185369a3b 0x13ec40e88709a3f 0x10e43da885a89f7 0x15c242dc4230052))) (q (q (w 0xc52690c5210b0a 0x1a9c33c4315881e 0x1ab41878ba09a47 0xb3c3bb4d258476) (w 0x346e1e78d1a859f 0x1afc24f8c790ed9 0x2e00581209a4f 0x34a60378113031d)) (q (w 0x14e429f8435142d 0x14c3f24d1f9a3e 0x34ae24f843880a7 0x34b625384ab0d01) (w 0x225408281010bd9 0x34be63d8823186a 0x1e2268bc5211a2d 0x1e4a698c37d0e7a))))) (q (q (q (q (w 0x7ea699c6a90d4a 0x144438e4d35836a 0x34e622d86929a6f 0x188c32784c70f25) (w 0x348e3518d229a77 0x1dba69ec4010835 0x3840054c7998f2 0x34fe01d842a8017)) (q (w 0x106a6a0cd1713e1 0xe626a1c3cf07fe 0x5c4364d458502 0xb3a6a3c0130036) (w 0x1bc14b42cf85a2 0x161456942d18496 0x4ec6a04d498a42 0xa5a6a0c94f13e2))) (q (q (w 0x1e5a6a5c18f1972 0x8e469f4d4d87fa 0x231646286e49a7f 0x18426a7c6231a3d) (w 0x10b2308c54f096a 0x128c53a4d518036 0x33bc5d44d53893e 0x2ea6694861b1a0e)) (q (w 0x1b0e41488bf0d85 0x2e6245fc8c90dc9 0x350c6948d0719de 0xc8418c88510fde) (w 0x354c2628af49193 0x1944325861b1a36 0x232443e88ab11e2 0x23262eb83210632)))) (q (q (q (w 0x100c6a9c3db1731 0x350c6948d0719de 0x21443f7841f0842 0x350e2eb864b1156) (w 0x5243258a670319 0x35562b785730c2a 0x209269ec3cf1a79 0x2bd26abc3190642)) (q (w 0x356620f83db080a 0x356e37482810d29 0x6c00980171171 0x1b943cc4d5d946e) (w 0x102e420840a9abf 0x358668d8ab51a79 0x2e0e20f8b830529 0x15ca6accd590841))) (q (q (w 0x357a6b1c45d02f2 0x2bd446184010ebe 0x212c20d481f903e 0x1404e4d5f98da) (w 0x31c062840505aa 0x212c3ec841f0842 0x276637818e800b 0x3163cd87230f31)) (q (w 0x56a063c41f164a 0x14e40c484070a36 0x2af445587ef19e2 0x34a216ac64b1142) (w 0x1d8c3c5451b8fde 0x1e6e54e87968f33 0xb2a3ecc6df0f25 0x1d8c34b8693061e))))))) (q (q (q (q (w 0x1e343c486cf0e72 0x359622d847e98df 0x232631288c91a85 0x2b926a1c3bd1421) (w 0x1d8c3c34b7996f2 0x35a635f876c9acf 0x9a26b5c4c50c95 0x35b61cf8c571786)) (q (w 0x15a46b7c6e90d31 0x27420f4d718ea2 0x33bc6948c349ae7 0x1d5c5ee4d079a0e) (w 0x324c5cd8d6c9aeb 0x5c69f4c939936 0x177c1ee8c049aef 0x306e60d841a980b))) (q (q (w 0x35e631186191051 0x35ee311861918f5 0x35f62ec810f19e1 0x33fa6bfcabd0a75) (w 0x301252fca5f0036 0x2b243254cff8eae 0x1e741f78b0c9593 0x31b45638ba89b03)) (q (w 0x107c370884b109e 0x32e40c64ba9818e 0x9bc0a48cb9852a 0x360e1a7839114d6) (w 0x3526c2c0ff1641 0x80c06a4d87840a 0x175c67842098412 0x362e2ef864a9b13)))) (q (q (w 0x363611e823906ed 0x63c6c7ca670c9d 0x175c35a88ae9b23 0x115c22e8d509b27) (w 0xdf417386dc9aa3 0x3460ef80d10e3a 0x79a0efc39f12dd 0x3626cac37d017e)) (q (w 0x36541f281e5066e 0x23041a980f301a2 0x18fc27184e500f2 0x35442b7857308fe) (w 0x263c09d85f50c0e 0x14bc4a789fb1a82 0x19142888521154a 0x346486858f0512)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,38367406452673861198743540531554842938282898235400),(5,1703885830509216145508482672541700),(9,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(16,291313112767119686600932869063710624522265),(30,13356032097),(41,84929621543246900267909127),(46,113260906021007),(78,1445703860575436808),(84,14564114528),(87,108313439240333),(88,14295441460),(90,2892119),(95,125355601207437),(98,1720444884026638398),(99,572017632124321840),(103,841846379470039961592096505909),(104,2810221965103929425864636221172347138849603600),(114,126033763704625420093005844),(115,63473212966842433723160152819062112290),(116,130869245464505973024653331),(124,100067639189659),(146,12416393342),(172,14462382474972792766470),(173,212945635287622766310694371332),(201,2555846082063747991168796903096350),(203,1135011022027194523),(212,7969822195093433688212),(213,76169374120719644240347284),(216,17613853160286055090968586459025743899),(223,1507481),(224,8191196642473344655502),(226,1711489362825265260),(230,972894631594008597),(233,37783433305389451108974621),(239,101716973568030),(250,1031448573777313925),(251,118761014739080),(260,62871189992352237745176712),(291,419245489656327939787882393942537349005318),(296,10773348923201055662084),(306,810742502202318980),(307,5132029041279524382573637607260294),(308,1026915284316102788),(309,1026919682362613892),(310,1026919682631049348),(313,161631296610310),(323,819750800968704134),(333,66497856775239681491239059),(348,14794766160564486242338),(356,1445703860575453192),(359,1711436584051941421),(360,89464348029139843910148101),(362,11601750960417628517753498137001838968963030106116),(365,126941195826498353548787724),(394,71937838568131166416920721),(416,2810177),(422,1819486138784964626),(429,837769598330101906),(432,38388006895679902000398389),(438,1711436586065690677),(452,175925887311889),(477,13356032126),(481,1053947328648847525),(482,124258908332187),(497,2515281252579394438835855339831324),(498,8633927506343123763357),(500,9335106447525364908189),(501,1745080),(502,29319919509904116838473757),(507,138551150149788),(509,17181253785),(516,115457101795695840444506143),(517,14757962747159198941214),(523,2287666510257906286612),(533,887298196832829572),(534,896305396087570564),(535,950348591616016516),(536,124804368744580),(540,1459212463857246212),(541,1459221259950268420),(549,138555311251631),(551,1026937276964839556),(554,179225630400518),(582,15053020595190753755202),(584,923326993851793540),(586,932334193106534532),(588,986377388634980484),(589,119860593524899),(594,14429913241),(599,131957435981998),(617,14093884494345342271539),(637,277330608654923736974124138512),(652,37782326460230224746815508),(653,15975276731331676151813),(662,981902380739747986),(687,12617996333166656798742),(690,10367493556174091501590),(693,14496899225),(694,1384601),(705,1013431976379195542),(729,14429905049),(776,5111721884059016084216892993274004),(781,12986944727089064615967),(790,14497013913),(791,1013430327178879174),(800,15100977305),(839,990910679572709445),(865,2271899778577775274351287710793772),(866,13429788191944442740780),(874,15033639008),(876,1080994217999302828),(877,1135039063399170220),(878,1135037413527748780),(882,1648379043718479918),(887,131957436039342),(923,15790962431127678763058),(937,17181712568),(947,138555311210682),(953,14496768052),(954,309521885785468468857410125844),(957,116556622159956),(958,833265998501306502),(968,8762315419703491873513190441082928),(972,1139540462862303419),(973,15237582629114894598206),(978,23018831920),(979,314466089676631059807001346096),(980,14499438098204019703812),(981,132506520928461),(982,14295695513),(983,1482905),(984,14352044302795457003554),(985,14942159955973048942596),(986,15089733908562725355524),(987,7748447747163028619411),(988,1499289),(989,819743653539061776),(990,2576168112700828914875934930878512),(991,2576168112700828905866535981408297),(992,3547445),(993,14499618255385133416482),(994,544750442628953971534915158044),(997,3350793),(999,3318029),(1000,3350797),(1001,3137889),(1003,3350799),(1004,14094388902452215595102),(1005,128452353101016640017170444),(1008,38386973855494326018785350),(1009,589386341256075619125125505502170688200712),(1012,62870525954605979326881928),(1014,3514649),(1015,3547417),(1016,3186971),(1018,3318043),(1019,3350811),(1020,3416349),(1021,17181368473),(1022,3547421),(1023,3383583),(1024,3547423),(1026,3219749),(1027,3285285),(1030,3252519),(1034,13134969046789176180772),(1035,2097305),(1037,3547433),(1038,14352044320389790793794),(1039,4259615214973086965939501976721855833262358562),(1040,1711436584052031539),(1041,14794766178158820032578),(1042,14905446625006743552034),(1043,15089914065743839068194),(1044,14942340130748496445506),(1045,15532708014095745040434),(1047,3187055),(1049,963862685744357416),(1050,4612082381927397867549),(1053,115154169283443240294711316),(1054,279805884676485122923145306160),(1058,80273342496803),(1064,3547457),(1065,3252551),(1067,262473514794756239832709087236),(1068,3318085),(1069,25390246427773483916345350),(1070,3252569),(1071,3318087),(1073,3285353),(1074,3318109),(1075,15790975927630359339028),(1076,80273342496875),(1077,756685010740740136),(1078,1026900988382969956),(1079,562996686222655517),(1082,12618144956902162473030),(1083,15532572889613377093652),(1085,1017933926738911410),(1087,2810153),(1089,14295572633),(1091,17181360224),(1095,954843394345042004),(1099,1134987379439861884),(1101,7896161325634938413108),(1102,80273342496894),(1105,1085498366039531569),(1107,292182262422707962826025254932),(1108,1080944183911415920),(1111,1032474637598514425730978979908),(1112,3449189),(1113,3481957),(1116,963850593599782998),(1119,1837530228068040750),(1120,100065357119620),(1122,1783487032539594798),(1123,684627416702812184),(1124,172884213733446483704111126546884342308889),(1127,3481969),(1128,1008886589873487968),(1131,15237560108916392214578),(1132,810728206269186100),(1133,657604719426961424),(1134,8633932011592622637206),(1135,6752192951796724375576),(1136,7748667831708851914846762539794462),(1137,881506399244266231986032812052),(1139,1126024165952250003),(1140,29319919509905216216023062),(1145,3137845),(1146,107598382910851808959569961),(1155,126034354072493372836585513),(1159,7859263343234412331142),(1176,138548934582325),(1188,2150098842092411620113824656441348),(1193,4612194980714644938793),(1199,1139543212849496240),(1208,711649014467035166),(1214,2097377),(1225,1080968925809049744),(1226,68915560930593838860394628),(1237,8449437547607555735699),(1238,3969674219586581375372662935562599130225475618),(1248,12214329375),(1260,6789226077374068719749),(1271,98966516506685),(1282,522466313918402277334697787524),(1284,6752319063033396625460),(1286,130857051807913),(1288,8412562077158187901096),(1289,309519165886913842518499491881),(1291,2150145892881844370974053398265860),(1293,29319698135461683722952729),(1295,10367484548974702526484),(1327,119860593524862),(1331,2892057),(1332,37782510954692559136563222),(1333,855785096552554646),(1334,6936804533563372576901),(1335,14093884498194169839678),(1336,103367511432038939215175702),(1337,6383316631413488566420),(1338,940937193163728710173769506884),(1339,1720444882952806462),(1340,37783433354932895502188564),(1341,3416421),(1342,28413003779752410652786696),(1343,9335025395925070807187),(1344,11363577188362316300313),(1345,3383639),(1346,3416445),(1347,37783433354953239219109976),(1348,37783433323428041827483725),(1349,67101286662870320377127054),(1350,131401304367238),(1351,15973376166),(1352,2810137),(1353,84931392682915844300881942),(1354,579423947990079194407487381654),(1355,12617996333166656643094),(1356,17181368501),(1357,105015374364819),(1358,3383679),(1359,4686035995259021262879),(1360,56826191963905616159858828),(1361,972894631594459269),(1362,972894631594729605),(1363,309521886228293921513503588400),(1364,63475173286816934754680979),(1365,119309091897396),(1366,14563311640),(1367,14563409944),(1368,7822131103828367581207),(1369,103065279977135281921474630),(1370,3121473),(1371,17180901472),(1372,1724931989905801296),(1373,3449141),(1374,3416405),(1375,2892117),(1376,14020088513050473963580),(1377,124258102993065),(1378,15168364710),(1379,3514721),(1380,1445708813008863320),(1381,1445708813008830544),(1382,29319919509901366717284400),(1383,2629941),(1384,169878707732528),(1385,118761685926038),(1386,3449173),(1387,8302007728900404404374),(1388,14093884494345342271571),(1389,972891881876004997),(1390,990910679573217485),(1391,64383048328718116948459667),(1392,57429843203460139597349006),(1393,1445688469291827220),(1394,1711437685778513980),(1395,9445818456959310561440),(1396,500954135271504611083693451522242316468272),(1397,27808540860936797299048456),(1398,3246897199340480282644),(1399,3514653),(1400,959375034605666356),(1401,2097365),(1402,2150158270771006118241827568320546),(1403,6789226075724801294471),(1404,846777897163399315),(1405,810701265616691252),(1406,7748727257969557929808502066823230),(1407,69954436819374779583202169632078372872),(1408,9445872513898734067869),(1409,21476401200),(1410,28187287600),(1411,9335025395928627650708),(1412,1387176309222187028),(1413,3416373),(1414,9445872508949925167261),(1415,12544182334724164321300),(1416,2793781),(1417,1535756613347213332),(1418,217903139613466041255649902612),(1419,2109620692289638961272484285153300),(1420,29319845722927821866172436),(1421,972895731106103431),(1422,279256165802983460),(1423,130855172759721),(1424,9334881264245931221140),(1425,17180295192),(1426,3137857),(1427,572025877991653407),(1428,20737130544),(1429,3514709),(1430,17181352105),(1431,101166412488840),(1432,1153060607593250925),(1433,14093884494344268505150),(1434,649855940593076511586502514988664510160885787512998625288),(1435,9335052421375286984858),(1436,14020088513050473963612),(1437,13577880060690827116592),(1438,2576168112700828914875934930616368),(1439,101166882300039),(1440,66499000599473590939918484),(1441,9224371956933029240979),(1442,8892159400978538594440),(1443,175930249445405),(1444,84122774044798),(1445,3121461),(1446,3137893),(1447,1720444885033213983),(1448,4169419057209629024276),(1449,855784546461016217),(1450,14020088513049399885853),(1451,1080994217999302821),(1452,1017935026519163058),(1453,10921224649951651635236),(1454,1017933926403367090),(1455,14430150840),(1456,819740899792855061),(1457,277332120402534598015944507438),(1458,270245118056202260),(1459,62870636662092569238446216),(1460,7969714099905612644497),(1461,8449581680390569099397),(1462,12415565848),(1463,12416393268),(1464,116560648372248),(1465,9482765988852080984242),(1466,102763306749625409193877524),(1467,2576143351784164678439316857831487),(1468,572025878327312444),(1469,2097241),(1470,2793769),(1471,217903139613466025860607934472),(1472,65288783381671362859958405),(1473,3837202016899514548232),(1474,636377351153428858003856367752),(1475,3449175),(1476,1008928926440472731),(1477,554661822473859659052858130574),(1478,140752589594808),(1479,3137879),(1480,175925417607197),(1481,175930383663135),(1482,125909249728676),(1483,16175079608),(1484,2150098843603384418178676142686212),(1485,12819210398),(1486,175929444237353),(1487,76171182126845240645615812),(1488,9335106447525834768546),(1489,102762273731957281459183645),(1490,3449129),(1491,15369552038),(1492,778592301082131018185429644923314680388097349610778124313),(1493,1932097572764844112),(1494,1878069772278267964),(1495,623994323983116211369488777349),(1496,963857191877664901),(1497,6896643259562672841280904940371988),(1498,828762948898160788),(1499,12618253041644019048518),(1500,103367843486943064869191750),(1501,1139531116677685405),(1502,1139536614974398660),(1503,1135012122142802076),(1504,8302007728900404797638),(1505,103366375415941),(1506,13023973340269748404286),(1507,38387896309796549677416479),(1508,67102098387169056237207694),(1509,579411555725583813176189960340),(1510,972895730300797075),(1511,76472122102460217629556876),(1512,1126024165750956215),(1513,15827743316089871466576),(1514,1715924790651093080),(1515,3121495),(1516,3514711),(1517,972891881875841157),(1518,37783433305411993916342332),(1519,141304157569121),(1520,972895730301067411),(1521,9334881264245931221139),(1522,1855536379099578456),(1523,89464348029142593159110694),(1524,89464680070535919931039782),(1525,227807566732857293868722454536),(1526,1843384),(1527,292183169190877665041144496198),(1528,8633900483645847994530),(1529,9334881264245931221125),(1530,309521885305853122939820679188),(1531,4686035998007800537158),(1532,12987070831177568550997),(1533,314474552157359355011298205716),(1534,38388006850642804537008153),(1535,309521886043754414385807376404),(1536,14495940632),(1537,4612100397977322299417),(1538,563017030140674077),(1539,14093884494344469831742),(1540,279256165802983444),(1541,819754093932388373),(1542,12544200349672563974164),(1543,896317493198864519),(1544,17181630677),(1545,14497013929),(1546,15973785766),(1547,1135024764445753439),(1548,140752589357209),(1549,563017030878871612),(1550,563017030878797872),(1551,140751850356820),(1552,132506252148889),(1553,3121433),(1554,14020088513050473627693),(1555,21476286524),(1556,11807069261185844641852),(1557,14563655764),(1558,855785096552530095),(1559,1261090914697420808),(1560,12987016787982040104977),(1561,8117504253864033755205),(1562,14647012050793696116740),(1563,810733700538114069),(1564,75564874335441879278280861),(1565,3121493),(1566,123314603042287727034376258),(1567,15168225391),(1568,534852968419571580972435554436),(1569,9445872513900143747260),(1570,124255955132551),(1571,7010483411371250794591),(1572,67102393593621030745907350),(1573,1022420481855627428),(1574,12416622718),(1575,12416172084),(1576,10330573020586223779857),(1577,1010193228233142062752431980610),(1578,14020088513049064480837),(1579,846777897297813668),(1580,1017928977325973682),(1581,1022418282630906004),(1582,126035128795223068785541180),(1583,8633913990596103823522),(1584,15975263202941212065817),(1585,100617461989524),(1586,77379997225458082443272352),(1587,314474553079800153584981114928),(1588,64079746868077093224218708),(1589,445709193639261111366344572953),(1590,3449113),(1591,633901773564589932844028493986),(1592,14610298719827390726178),(1593,828762948696719495),(1594,37783322674486047780020244),(1595,124523971592764575579807764),(1596,940942028867007175288410374204),(1597,14610298737421724516418),(1598,3023201),(1599,13023910282177444184112),(1600,279807093712985204193801928752),(1601,141295700902000),(1602,1261083218116026388),(1603,67102393539577835217404049),(1604,2531609),(1605,1391660665046990856),(1606,10920981453922841731110),(1607,1720444884831887391),(1608,8855139778500810186773),(1609,68915560944111236959944854),(1610,828761849185280148),(1611,11363577184513824161817),(1612,103366375415972),(1613,104465887043734),(1614,1139536614974136484),(1615,12544673227633303633940),(1616,841868446055898484491479040020),(1617,14093884494344268267571),(1618,344405636788797412577180640848649682845841),(1619,14351864145614343290884),(1620,8818399452329718202543),(1621,828762948898250902),(1622,27917778992),(1623,238048428654640),(1624,4686035992508430155807),(1625,828762948696850495),(1626,3481897),(1627,67102172214685994126139542),(1628,257518126310462718574099349512),(1629,3246906206539735023636),(1630,27808540860944493880459284),(1631,138546787573847),(1632,1387155418031349785),(1633,314473646569812802011127865366),(1634,38388006855147505152417814),(1635,70728949673533180319285396),(1636,8855121781692070961176),(1637,7010591510958326341767),(1638,828762948696924319),(1639,102763306749625409194074141),(1640,15973785798),(1641,138550680191037),(1642,1761464),(1643,1130522268155822230),(1644,10330573013989153898501),(1645,1657386792460812336),(1646,1333122667527872547),(1647,3023129),(1648,7932901679850289528979),(1649,968373436358566035),(1650,2515288693821595319438654726225964),(1651,38387748641265069291380798),(1652,12987079838376621965341),(1653,12987079838376621965397),(1654,1153060605445120093),(1655,10330573044775882268691),(1656,314466089898014509989194350612),(1657,13577880060690558484528),(1658,14094442998424637718590),(1659,1153060607593251003),(1660,9335025395928627847325),(1661,1139529467276443853),(1662,1002751380351690879196421210116),(1663,572025878662856733),(1664,7674638256169058181253),(1665,579421832369791269522193391749),(1666,12987016787981905887309),(1667,8052809885671217246535492414201881),(1668,122060287959250),(1669,14899929301),(1670,7932924193449842868350),(1671,12987070831177165873232),(1672,208924121587772),(1673,14020097521898996146236),(1674,555401974442465664872297803327986542854192),(1675,120960709206164),(1676,972895731106177159),(1677,208915598639163),(1678,14093884496544902029359),(1679,462801633332171637981056993653843742998532),(1680,122060220833942),(1681,1603340298196131876),(1682,1139542110049312935),(1683,940942028866989159240029577293),(1684,10330573044776553357317),(1685,1459212464192790532),(1686,13134550210374026240036),(1687,1382790497486574173689316830798016512346079236),(1688,77380587498732848476881044),(1689,1720444884563615838),(1690,47525620721578902731620967330032566290),(1691,1085498367919128721),(1692,15973761239),(1693,945892580172179116144766681167),(1694,175930384293947),(1695,108312969494662),(1696,8117535766419792887836),(1697,9261292448533922095272),(1698,855784546461147286),(1699,8634103167071704154212),(1700,14430150806),(1701,257518126310462717474587705352),(1702,14094172729670101811294),(1703,31058326034898300751951451254914685747069431365636),(1704,70730204196258027511496836),(1705,20771337532983821035635739933188079620),(1706,4381532852081564402411780851310600),(1707,14905446625006944854050),(1708,435582533688797989721098124775944863744034),(1709,132506319249583),(1710,981902380337037398),(1711,18858098748),(1712,69827377725499),(1713,972895731106373767),(1714,118761685909640),(1715,1153060608666992827),(1716,14020088513049668583501),(1717,12986944727638820397135),(1718,8412562074958963245224),(1719,132504440135846),(1720,8892299018614703702167),(1721,3246906206539735007240),(1722,38388006895683750761005116),(1723,70730204155725630730969234),(1724,122408425186410819356295234),(1725,119688342092277903713206338),(1726,314466089897996493939873652761),(1727,15384980920975722315796),(1728,1139543210634682525),(1729,31572897316399585997929277048955805704),(1730,9334881264245931221013),(1731,515031419242265535929763594376),(1732,314474552489441284034929344532),(1733,12987070831177568550941),(1734,103366442524835),(1735,1265564827914010704),(1736,29319919509901364233928712),(1737,8458074323888559693652228924153924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465863,get4 s1465863 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465863 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e44c6857f1191 0x13964f889ff13da 0xe7c3ce8c4d01a2 0x5c21540d183be) (w 0x17d4303854f0036 0x27ec6a0898f0276 0x3136290852f129e 0x295c00d80171151)) (q (w 0x1e8c67c894e9b2b 0x365e2c786450a42 0x1a74195883d1751 0x27e44c689c10afe) (w 0x27c44fb89fd13da 0x365c5d4ca010c4a 0x3460ef839f01a2 0x33fe4ff89c119fd))) (q (q (w 0x10b26ccc79d1402 0x9145cc4d9b8256 0xa440d781ad00d6 0x52413781fb1706) (w 0x116c16885730d32 0x211c42587ff174a 0x31c20f86df0dc6 0x2704312869d0656)) (q (w 0x27f44f689f9131a 0x36640d6ca0113ee 0x77c1cf858f0a42 0x1e742728a00835f) (w 0x3440d784e59752 0x2a92068c39f03be 0x110424041af8a42 0x15d2552c50903bf)))) (q (q (q (w 0x10825c1c14908b6 0x10f46a84b99956a 0x153c69085730b82 0xd4c095816f01fa) (w 0x23022e0c1af0a42 0x14840d785c11a32 0xdf22e0c98f13f6 0x34fc16583e506a2)) (q (w 0x3404240833d066e 0x27ec4608081026e 0x11fa5d4c511131e 0x2ea422e8d9980f2) (w 0x140423f4ba98a22 0x3294305801308ae 0x32961f78081026e 0x36760fb844f08f9))) (q (q (w 0x3294460845d00f2 0x338c5d487a31776 0x347a5d4c9fb0436 0x2b54694818f00d6) (w 0x23c447586230fde 0x334c3ab8ae517ba 0x15fc4c689f913fe 0x32964a7810f0bb2)) (q (w 0x11f427584331435 0x194250dc57f08fe 0x1f8c2768ce39156 0xcac34e883d166a) (w 0x116c50d4b358afe 0x1e744fe8b3500ce 0x253c2ec810f194a 0x26342e089f11752))))) (q (q (q (q (w 0x27dc4f689f9121a 0x163c14486451402 0x34606881f3073e 0x1a5c349830f050d) (w 0x2a960408aa49437 0x2cd603c851108fd 0x15cc23f80550121 0x365c626845709fe)) (q (w 0x6bc290828902fe 0x1e740d641af8b1e 0x163c29081af19fe 0xe7c4b784e51402) (w 0x144a060c0d10182 0x1a620d6c47f03ee 0x11fa0d7c47f0e1e 0x6b60d684e589ae))) (q (q (w 0x2ea623f803108ed 0x1702626c44f08ed 0x15c6ce45c18b1e 0x1cfc50d8697001a) (w 0x15fc2c782891aaa 0x27fc22d89f10bae 0x2bfa652c0710f3a 0x1f443c580050e7a)) (q (w 0x27fc68a819307de 0x172c26786b3129e 0x1c242e485d90bae 0x235432786510e0e) (w 0x13dc3f1883d1156 0x15fc65289fd0d3a 0x27b44fc89f10652 0x7cc068807113ee)))) (q (q (q (w 0x161cf80c10b82 0x14e2060c12b0a9d 0x64e32580d1957e 0x318c62b83ef0281) (w 0x1f46173878a8b83 0x1d423f1ca9d0f29 0x253a002c58f000a 0x2afe2e485d91602)) (q (w 0x162c780050e95 0x15d2652c5b90ecd 0x10ba67fc45d02f2 0x1f4c3c94d158a52) (w 0x1d5c3c947d38c96 0x326c3f78c2e9aab 0x301457283fd11e2 0x30be3ab83dd0bbe))) (q (q (w 0x82423d803d0721 0x5cc0b680bf1a7e 0x267451b8bcb18c6 0x13ea104c39f069e) (w 0x228447586511a4e 0x21e455e8ad51166 0xb5431186191a3e 0x23244ba820901fe)) (q (w 0x288437885110bae 0x191454c83eb0f46 0x28d4503899b0512 0x27cc51d8a3d073e) (w 0x1ac03780671466 0x82600280711226 0xf94576810f12ad 0x2f2c1bc81490792)))))) (q (q (q (q (q (w 0x365e1a7899d146e 0x21444758d691ab1 0x186468f887d15aa 0x365c07f82d50c46) (w 0x23246b08975199a 0xa341f58a210bae 0x266c037806b0412 0xe7c1a78a35140e)) (q (w 0x28cc4f98a3d0eae 0x1dc2104c0051476 0x5241e4818d1846 0x188e1a78bcb06f2) (w 0xfc16a8abd1a9d 0x63c45c84370fce 0x3fc09b812715d6 0x175c46489750c46))) (q (q (w 0x281c4cd899d146e 0x188e3ab89f3146a 0x255c31183eb1441 0x28ec51e8209185e) (w 0x144f9839f1466 0xe4402f88b88413 0xd3c6498b9b01d6 0x2dc0694623873e)) (q (w 0x23265f1821b1172 0x37c16a8c351af5 0x23244ab81410bb2 0xb7405f80ff0c46) (w 0x2f0c64c8379107a 0x8434e832b1ada 0x1e745108a3d1472 0xa240bf8a9907d6)))) (q (q (q (w 0x28cc51a8a071336 0x8244f9839f069e 0x244c035806f00ce 0x31a05fc00500e2) (w 0x188e31282d5880e 0xcac57f8b051b05 0x288451c80210d3a 0x2a641f580bf0f3a)) (q (w 0xe7c1a78a330412 0x1d42010c00513e6 0xe7c01080bf8aee 0x2bca002c00513e6) (w 0x136437740218f3a 0x1afc21a8a748413 0x194235fca85157a 0xc94210483d9ad6))) (q (q (w 0x28de13a83909193 0x29d621b81130a7d 0x183a575c3bb0d29 0x9a2307c6130926) (w 0x4bc1bc46138886 0x2c163cf874e95ff 0x2cf635a87571679 0x2c12611c45b17c1)) (q (w 0x23ec0624c2f8b46 0x356646787069a9f 0x1a326b0c5a30ea1 0x15c6224d698d66) (w 0x192c05a8560988b 0x1d5c5d688f69ad7 0x35ee03d842e975b 0x1a22309c4450c25))))) (q (q (q (q (w 0x215421d4c5b98b6 0x32541344d83994e 0x1d7c57a4d9786f6 0x3143cb84cd0dc6) (w 0x367e5418a9d0aba 0x3686349803d0d29 0x2f646a74da38dbe 0x3696310864e9a9f)) (q (w 0x1d326d3c45110e9 0x19ac3434da98f3a 0x36b654185609b57 0x29ba6d7c66b0d09) (w 0x15fc5fc4db18e8e 0x32a61888ca897f3 0x36ce0b6817310d5 0x21aa6dac5210ae5))) (q (q (w 0x184c2a94db7824e 0xa145d346138b32 0x326a6ddcc0f1b73 0x36b2665c34f1996) (w 0x193c5e3889f0e5a 0x2f143254dad8e8e 0x36f63358da0978b 0x36f26dfc6df1392)) (q (w 0x1b843c94dc18dbe 0x37166e087929b87 0x163c6e3c45b08ed 0x372e219854a9b93) (w 0x229a6e6c5210a95 0x110c2a54dcf8e8e 0x72c0fd4dd18b2a 0x36d60bc8db48397)))) (q (q (q (w 0x35aa6dbc1371b6d 0x374e2e686170a3a 0xb3e1ed82cf0841 0x16c62d485b10a71) (w 0x254a6eac66b0e89 0xe42a64dd787ae 0x287c0c44dd98a96 0x287e08785d90afe)) (q (w 0x622041c0831701 0xd4c69f4b818fde 0x376e2a8837f06f2 0x15e430f85d90c95) (w 0x377e58883669bbb 0x35aa6f0ca831771 0x11142a94de38c42 0x2de26f3c1391bcb))) (q (q (w 0x37ae1ee8de98bca 0xd9a6f6c4590d25 0xb9c1324def8232 0x37ce34185509be3) (w 0x11f26fac4430a9d 0x18243c54df788b6 0x31365d48c4c9bf3 0x10826fdc6fd0189)) (q (w 0x13742b94dfd90a2 0x87c5b44dff8ae2 0x2b5e2c68ad696d3 0x345a700c6051a2d) (w 0x2240d04e038c12 0x12d42a741a1843e 0x18442a644b58a9a 0x90418b82a68c23))))))) (q (q (q (q (q (q (w 0x3816194841e854f 0x154a703c7a10e95 0x1f041b44e098bf2 0x15bc03085709c17) (w 0x383e25b86d89c1b 0x384629085871c19 0x2cb23b5c76b0ced 0x163c3a54e138f3a)) (q (w 0x135c29380169c2b 0x11fc0fb85730aea 0x7de02b805f0b1e 0x14ea70bc58d1c0d) (w 0x38662118427022a 0x33ee290858519f5 0x14842c48131160d 0x37866f088729c37))) (q (q (w 0x38762e185bb0a99 0x198a632cc650f19 0x110c2a94e1f8a0a 0x388e292854c9c43) (w 0x1b6a6b3c6c71acd 0x19ac3444e2585da 0x38a631b86629c4f 0xd9a6efcddf0a75)) (q (w 0xf6c6124e2b9616 0x38b62938d08984b 0x1d2a32ec65d0e95 0x233c3824e2f8f3e) (w 0x38ce1eb83649c63 0x1a5a71ac52915a5 0x7de22d8a1b03ee 0x7da71bcab90189)))) (q (q (q (w 0x15fc6014e398cd6 0x38f63ce874a9c77 0x13fc71fc44308ed 0x116423f4e4188ae) (w 0x2dae09a8b6a9c87 0xaa2722c6210c95 0x110c6e64e4784fe 0x392629385709b9b)) (q (w 0x1a12725c27d0729 0x1cfc6f8c6891be2 0x393e13e82a89c9b 0x1a22728c62d13d9) (w 0x39563358e5384ba 0x152a728c5a51ca1 0x124c31f4e578bf6 0x396e1d187ac9cb3))) (q (q (w 0x109c21286210ab9 0x397e1a383669cbb 0x9ca0d3c08f034d 0xb94132480d901a) (w 0x398e1cd83789cc3 0x2ed61cd825b1769 0xe52732c0870551 0xf5c20d45698ad2)) (q (w 0x39a604084789ccf 0x5c009801b111d 0x119c68a4a299452 0x7a268ac5750ae2) (w 0x1bba735c6010146 0xd441bb4e6d8612 0xcd438d4e6f84b6 0x39c63c683e90dd2))))) (q (q (q (q (w 0x2a1a739c5970e95 0x99273ac5d70eae 0x1a141718e778076 0x19ac5614e798d0e) (w 0x175c3ab87d29cf7 0xb2c1f487989cfb 0x42408d87b48f33 0x31762eb8c5c9cff)) (q (w 0x4c00b801b118d 0x3ac545493d927a 0x13f428280169517 0x25843048a2a9d03) (w 0x3652741c10d022a 0xd6a6caca570026 0xa8a1adc0ef06de 0xd9a1b7c037005a))) (q (q (w 0xf7c5aa49499292 0x17e456e4b558eae 0xfd2742c73f15bb 0x1152743c2bb0586) (w 0x8d47194e898986 0x2f645384e338462 0x15e43a3861f0e6e 0x1cde11b82350a2e)) (q (w 0x1d44745c3a31319 0x111423e4e8d8b4a 0x230e46186e49d1f 0x37740c48d85128d) (w 0x2a0c44f88890fde 0x1d1c2bf861f14e2 0xe7c39b87571366 0x361666a899a8e6f)))) (q (q (q (w 0x20ae41588f90f2d 0x1704173878b0eaa 0x26cc5f98be307de 0x35f42e485d7128e) (w 0x2f2c16580ff19e2 0x32ac4b383fd081a 0x1cdc0a481511936 0x8d44cb857f0a2e)) (q (w 0xe7c11b89a9045e 0xfac30f874702fe 0x15322e0c39f1b0a 0xf745ee47378b32) (w 0x9f41c84be38bbe 0x2c162cf8b049afb 0xdba6afcd5f0311 0xe7c5f64d8585be))) (q (q (w 0x267c2e089b69d23 0xca46b945c19d22 0x77406b4d7380e2 0x169449241dd81b6) (w 0x17061cf87510b82 0xaa257bc17915ed 0x3052749c259005a 0x2b642b04c158502)) (q (w 0x110c33e89a295b3 0x265c2ca84810866 0x3a5611b82310a2e 0x1b7c37b8d37135d) (w 0x1c40c74d37862e 0x36ae3638daa9d2f 0x4c00b801b1089 0x3a6e3cf897c9d33)))))) (q (q (q (q (q (w 0x2e5274ec25f1939 0x19ac69c4e9f8e7e 0x12961d484a49a73 0x26a431c863b1d31) (w 0x1d5c30f87929d33 0x17062e0898c9d43 0x35ba606c5d71819 0x2c2c7194ea384f2)) (q (w 0x2622752c5c11312 0x1a5a753c5c11c66 0x267a754c27f08be 0x144474a8d371d42) (w 0xcac0338905135e 0x8cc66e82930652 0x22cc47b88130462 0x8dc11a88d7106e))) (q (q (w 0x1d5c3b786b31062 0xf5c71987c111e2 0x63a69bc5c11312 0x153407f8421051a) (w 0x1bcc4d74e958b32 0x1d2c4cf87930f42 0x3a542bb857d0aae 0x1dbc2e485151a6e)) (q (w 0x26dc3ab8ae511ae 0x1f9c4248237046a 0x23c441883d711ee 0x26247528e330f82) (w 0xe844c289970b82 0x3a2c4924557931a 0x12cc34245578aae 0x155c1f589968de7)))) (q (q (q (w 0x34de2288e7a8aaf 0x17044c488311981 0x235c3ab89b69d17 0x145c11b82351d16) (w 0x155e2ab8e8d124a 0x1b62598c3c91661 0x6a2745c4bd05da 0x175468241a98b42)) (q (w 0x34161d0874c8b43 0x26bc288821b16cd 0xc5c1958967120a 0xfa40a8806700e2) (w 0x251c0c4818f0842 0x8bc2cf899f1746 0x1fb408a85171352 0x2c2c42488391656))) (q (q (w 0xf242e089891982 0x1d5429c85c90f12 0x20c441c88d71656 0xe8c49281151982) (w 0x8dc11a874d0e96 0x263468289850a2e 0x17044c485571366 0x24167468924845f)) (q (w 0x33062e089891982 0x82408a8c9f08f5 0x2e9c3dc8281124a 0x11444d180671b7a) (w 0x21d45f4828f131a 0x20e45418cb51656 0xcac6608831106e 0x262428b82310466))))) (q (q (q (q (w 0x3a364d789b70b82 0x193c03a87cb1879 0x2b1c3ae818f1862 0x20c441c88d70fda) (w 0x8d4492811506d2 0x8dc11880090006 0x262428b89a71322 0x26dc30f89af0b82)) (q (w 0x1e743cf899f1d1a 0x15b411785571366 0x1e744cf8e8d130a 0x155c4d9822f0f3e) (w 0x26341d18c2e8007 0x15e42bd899f124a 0xe00185571366 0x265c004c79f1ce5))) (q (q (w 0x8be2ab89b30006 0x1f2e0018af3132d 0x18246fc873b0aa1 0xf241ea80ff128e) (w 0xd941b484330d66 0x8c411a867d0cf2 0x1f042e08989046e 0x30be4508a7b1156)) (q (w 0x265a746c4511771 0xa3a74ac0030b32 0x15844c281810656 0x26343968c1306d2) (w 0x1f045418a9d1b8a 0x8cc455889f1036 0x17044c48231046a 0x26dc30f879d135e)))) (q (q (q (w 0x15f42ab89b30f96 0x3a9674a822f133e 0x1204609802d1c99 0x110c4c685530a96) (w 0x193c32584eb0b92 0xc4cb85c11d4a 0x267c2be89b70c3e 0x2632755ce95045e)) (q (w 0x3abe4c28ead9826 0x26bc75589a30d3a 0x155c4d987cb0f3a 0x3fc3474eab9d2a) (w 0x29ec1b4867d0d1f 0x172464688131616 0x8d41198c2f0c96 0x17044c482370462))) (q (q (w 0x1e3c6728702846f 0x107c27684a10eba 0x2354327864b1b8a 0x206c7528a9d109a) (w 0x33744d18811196a 0x304c4c2832b046e 0x15f474a8eab131a 0x265c4d389910562)) (q (w 0x187c3ce89af0006 0x155c4d987cb136e 0x2632117c22f133e 0x265c11789251cb6) (w 0xccc5b340038006 0x8de26b8666845f 0x2ee2158c4a10bd9 0x155e69d84c30e5a)))))))) (q (q (q (q (q (q (q (w 0x26da3c7c3551871 0x14e2001c0030e8e 0x163c4cd47cb9622 0x26463a589258006) (w 0x175c3ab88f10ee1 0x267c4db87c107ae 0x1e743d08cc11366 0x26462e089891322)) (q (w 0x21144d3c4671b69 0x172468b8dd90252 0x2634478894715ca 0x38cc3ab87c103a6) (w 0x26cc4cf89b707ae 0x8c411a879d0f42 0x26444cb85870a42 0x17044c480031336))) (q (q (w 0x266c4c889971822 0x3a6469041d38006 0x107c203896702ee 0x32d442689b719f6) (w 0xeb4001899b19ba 0xcac144817f0b82 0x3a9c4d981d3135e 0x37343c08dae846b)) (q (w 0x1a7460889a30886 0x26bc75389b3046a 0xc4cd858703a6 0x8d6001899b16be) (w 0x33740e9832b135d 0x8d611a8837196a 0x116c71c8387174d 0x1a745af89a31a92)))) (q (q (q (w 0x266c4d48289046a 0x8d60e989af0006 0xc4cd85871d59 0x8d64828235130a) (w 0x2f8423e84471089 0x19c22d8e391b72 0x3234492828f1346 0x26a411982890656)) (q (w 0x266c2e089890462 0x32d40e989af0006 0x266c2c78eaf106e 0x33044cb40038006) (w 0x38d2001c003046a 0x164456941d382c2 0x8ce2ff8c648463 0x3e40de87670e89))) (q (q (w 0x394449740f9878a 0x170625e8e24846b 0x8d22ffc39f1995 0x165474248459c32) (w 0x74e2c881d2920b 0x39aa492c39b13b1 0x1614720492f8452 0x1afe2f086be928f)) (q (w 0x33924b3c00d1329 0x1d1c56c49858d46 0x263630f8dac9313 0x51a4c8c39f1925) (w 0x3a820a1c143001e 0x1f44b341478e8e 0x26562508d2692cf 0xe623e80391b39))))) (q (q (q (q (w 0x12324cbc0eb1799 0x33f24cdc5cb0baa 0x37ca4cfc0030216 0x1e243c68d310e76) (w 0x268e09d83ef0c12 0x1bac4d4c01b1aed 0x1b6414f84730e3e 0xb2c01d84b704d2)) (q (w 0xb9c2a6855106f2 0x1cf43b187610472 0x34c43c686b10e76 0x182409d83ef1602) (w 0x1ac674581f0853f 0x360a375c24f06d1 0xcf439049af8006 0x2c441b549b38d9e))) (q (q (w 0x17241e48539136f 0x36824ecc7850f0e 0x17dc5804ad98dce 0xe7c3a74b018ec2) (w 0x147c0a685629623 0x6245488a7096cf 0x1ecc37188249523 0x1cbc1a583490f26)) (q (w 0xc35c867506d2 0x1dc461d8b74979b 0x351a5bac72f0e6a 0xe9457f4c2f949a) (w 0x2bfe0a68560874b 0x31960b581611139 0x14da649c13d1b35 0x2a1455e85e118aa)))) (q (q (q (w 0x1dc40148d5298ab 0x2a1455e85390a6e 0x1f7408e4cc18006 0x28f208ec003194e) (w 0x260a665c6250c42 0x332e66589750c3e 0x370a11bc2370cc9 0x238a66ec72d0e4e)) (q (w 0x33f63e08ce594f6 0x1dc2693c34f1cc5 0x1ae457a4d3187b6 0xc33e86790952) (w 0x18be22d862e8953 0x1e4a6a3c4451cd1 0x11526a9c75d0c4e 0x18a457a4d7790c2))) (q (q (w 0x23c26c1c0030c4e 0xd245404caf995e 0x142c28180129503 0x36b60a8818c9b37) (w 0x370e32784a10c95 0x6c2073c00301cd 0xc12341b18006 0x26b600189ac848f)) (q (w 0x1ea2653c003194d 0xc50b47a98006 0x1ed600187b4942f 0x1eca61ac0031869) (w 0xc41247b38006 0x209e0018826904b 0x1ec2638c00318e1 0xc3e147b18006)))))) (q (q (q (q (q (w 0xae600182b88f87 0x56a68fc0031a3d 0xc40f415b8006 0x2bd60018af4903f) (w 0xf8a6abc0031aad 0xc68343e38006 0x34be0018d2e9a0f 0x216a005c0030015)) (q (w 0xc6cf485b8006 0x252600189489b3f 0x2712001c0031cfd 0x38f44e987470b1e) (w 0x3736203841a9b8b 0x24a44e385d718d5 0x1d2c2bb85930b1a 0x2a644e18dc513a2))) (q (q (w 0x26f43a389c51822 0x3ac4354dc58f3a 0x345c6a48dd91ac6 0x15fc2e489c30a42) (w 0x1bf4327864d0aee 0x21aa6f9c625018a 0x1d846cd801b002e 0x1e243338233046e)) (q (w 0x1e7c2c686030452 0xcbc4848df3138e 0x27144de8dc5139e 0x8ce20389cd0e8e) (w 0x8a43c48cf50cc9 0x271211bc79f0c06 0x30f46f9864f0afa 0x272c4df8625180e)))) (q (q (q (w 0x323c4e24665880e 0x8dc3c4858d0eaa 0x19944e3879f0c06 0xcbc4848233080e) (w 0xf2c4e5831f104e 0xf544a589bd07a6 0x37341e483d713a2 0x228447b8849083e)) (q (w 0x385c4e24237880e 0x180c3c48755191e 0x15fc4e146038f3a 0x1e242e486090c96) (w 0x271c31287970eaa 0x8dc4e7879d0c06 0xf544e8894b0466 0x373420f83c907ae))) (q (q (w 0x101c42488a111ee 0x4542bf8cf08467 0x8de2e486091386 0x8dc4e883d715c9) (w 0x4342a6894b0b92 0x2a14312840701fe 0x271429085770466 0x180e2bf89c30afa)) (q (w 0x21ac6b183ad19a9 0x8dc5838dd90252 0xf5c1ea89d11296 0x1894203817f06ba) (w 0x15fc4e185210aee 0x328a11bc57d138a 0x2a741b386658e52 0x180c11b8dcd108e))))) (q (q (q (q (w 0x8cc5858625080e 0x161c2ce89348467 0x28842c98932846f 0x28b43ce8a2a8c07) (w 0x328e3ce8d048ccf 0x101c31286651811 0x7f402487b499eb 0x45c0e4810703f6)) (q (w 0x7ec02481fc820f 0x366e00181b5022f 0x224c08382b10212 0x131c246881d0fee) (w 0x1a94325864f1b86 0x213c56388470ffe 0xac62da863e820f 0x345c2a984431465))) (q (q (w 0x3716609894e9127 0x27c2449c6091125 0x224e6e288931826 0x28b451d83a116bd) (w 0x90c119889313fe 0xc043f982b9049a 0x60c0fd81ff036a 0x454081810d0afa)) (q (w 0x3fc3528625080e 0x1ee44ff41838aee 0x273a449c9410467 0x24fa5afc5771c7a) (w 0x2d7c2bb856d1c7a 0x160442e8c7a96bf 0xeac496485d89e6 0x36fc3a88c131b8b)))) (q (q (q (w 0x15dc3128407018a 0x38407181fa9b7f 0x6d43f887dc81c7 0x90c6df4df3823e) (w 0x1d7c35287b1049a 0x3140ff83010f2e 0x2ca6dfc625080e 0x30d43ea8c7b09ea)) (q (w 0x222c2c085670096 0x37cc0e4864d1b7e 0x7ec0ff830109a2 0x2a0c01386a514ee) (w 0x301c3ff818301c6 0x29bc3cb875f018a 0xa52025c4070c4a 0x200c2b3c2510d3e))) (q (q (w 0x1a8433b469f916e 0xbec34f86a18492 0x1cc46282af05ee 0x30f463d84a309ea) (w 0x1f1c35284c71a56 0x7f234fc8b710aa 0x17740e48c7b09a2 0x30d43da869f0c9a)) (q (w 0x301c06286a502ae 0x1f7408f87970e56 0x9c203862501c6 0x1d7c0c1888b0b02) (w 0x3145378c070f2e 0x159a08fc4070c4a 0xbde15782f70d42 0x224440288630dca))))))) (q (q (q (q (q (q (w 0x128c24f8581111a 0x1934263885d103a 0x1240fe8df30392 0x329c0ab804d0086) (w 0x1a94025811f105e 0x60c07180270e56 0x1d7c0628c070ffe 0x101c3128a6f0f2e)) (q (w 0x12e1218b5e8093 0xc0417b804303fd 0x201c43182b905f6 0x1a9408b81b50fe6) (w 0xbec03982f6822f 0x31c440488bb0f92 0x45c61a87b30f52 0x13cc25184f50096))) (q (q (w 0x366a025c6a50c4a 0x131c025848d0fee 0x14c429981190c9a 0x1cac35288930092) (w 0x1e5c3af8183004e 0x38c0628a6f180e 0x8d420386250ffe 0x29ec5d28ac70306)) (q (w 0x2124425884f0ffe 0x29bc062841b108e 0x18943cb875f180e 0x199458e8cf5080e) (w 0x2bd2013c4070c4a 0x2502024c4fb064a 0x8dc301404b9b52 0x280c2e48d1680e7)))) (q (q (q (w 0x3974422864b140e 0x41c5418abd158e 0x106c4238849109e 0x1d7c67a80ff004e) (w 0x3145378c070f2e 0x15a2013c625080e 0x9f43a88699151e 0x289412489c30742)) (q (w 0x38e68b89f11b7a 0x271408bc3a107d5 0x28846de8a330492 0x192c2e480e313e6) (w 0x3fc20d884f158e 0x31436f8665163a 0x9c3a38625080e 0x189420386651812))) (q (q (w 0x47e08a8c0881c7 0x27dc0c1c7b91271 0x1bd433b8dbd036b 0xacc15a881f0df2) (w 0x175c29a84c7020e 0x186c325864f1b86 0x21244278a7b158e 0x1a9436f841b1812)) (q (w 0x47c11a8725018a 0x1894332802701c6 0x19ac50640e3880e 0x17245bc89fe820f) (w 0x27c44a7854d160e 0x24b407f8115021a 0x304c3a883ab1812 0x38c2bb8da10e7e))))) (q (q (q (q (w 0x189433280c50dbe 0xe1c34c411f880e 0x27120e4cd4908b6 0x33520feca330492) (w 0xe1c56941c98392 0x368434c873f0ea2 0x27da159c57708b6 0x7f415989bd0492)) (q (w 0x38c08f8b1d1b7a 0x199436f80270e8e 0x9e3128407018a 0x9c47e88510835) (w 0x329c3e34027880e 0x1bac124807580ea 0x1ecc40440e386d2 0x38c145802304a2))) (q (q (w 0x304a071c115192e 0x15e4678411f8b1e 0x172c0c942518c3e 0x187c062428b8c2e) (w 0x4c00b88d08567 0x123215aca430036 0x13c26182f78f6a 0x1924014843501c2)) (q (w 0x14e429b855d14e2 0x23ec55e8b87158e 0x187c28b88f711f2 0x17dc49e42fb8e8e) (w 0x5c42b844a38c16 0x1e2c4a044f58a52 0x7c2298c5c90bae 0xda2100c1ef0402)))) (q (q (q (w 0x12c423c45678492 0x10f425a8dd9005a 0xaac04388c68ad3 0xbc1524581967e) (w 0x4344aa46038556 0xbb417581f08d3f 0x1b9611d8c5e8d43 0x27aa3e3c57b14e1)) (q (w 0x1dc4397875706ce 0x5663d481588f93 0x315a3d4c1511521 0x119c34b47d58736) (w 0x38408e47dd84fe 0x187430b8c7a823b 0xe4c13a8bf08fe7 0x198a3ffc3a1072e))) (q (q (w 0x37ba401c4bb0966 0x166c2a9480587aa 0x11e2403c445026a 0x1ab46d04809805a) (w 0x187c6d8482f8d5e 0x218e124829690bb 0x1ab434a80630d25 0x214c22a488b8d5e)) (q (w 0x1fbc0c5485398f6 0x224635e8af4911b 0xd9a449cbd311a5 0x1ed46bb44d389a6) (w 0xe642288bb6916f 0x1a12462c69b1177 0xafc5afc6871cee 0xa1a15fc6af0d56)))))) (q (q (q (q (q (w 0x48c2164b7980be 0x2ede11281a3025a 0x283635786ad1419 0x2bf65418a9d15f9) (w 0x19e25e9c34f0721 0x104a5f8c2d305ae 0x22c23f4c0782ca 0x5241cc4c5f8b22)) (q (w 0x17443b64cf587fa 0xd8c2104d778eb2 0x36fe2eb8e3a9b37 0x1aae35786ab0d0d) (w 0x1abc6d0897d1485 0x222c1434def8d5a 0x3684521488b8d2a 0xb14356888a9be7))) (q (q (w 0x1cbc63042c58d5e 0x15fc32587d31156 0x1ab43cf8df29117 0x27ea630cdef0d5e) (w 0x167c52149fb941a 0x2732506c751105e 0xe9c16249cd93f6 0x2732162ca0d073e)) (q (w 0xb144f283d712a6 0x1e8452b8c6114b6 0x20be6f7882f1486 0xb1415f82990d29) (w 0x28344178a4d0d56 0x192215fc6af0d5a 0x2b2421042c58c3e 0x1ae435b8af48d57)))) (q (q (q (w 0x1abe1e48d6c8d5b 0xd9204ec09d0841 0xd241b2482f8492 0x27961a5815a939b) (w 0xa5a4fdc7b31aad 0x2b7a506c2450642 0x290e292835702da 0xda2526c06f0f65)) (q (w 0x173461e4a57952e 0x1ed252dc64b0c9e 0x30d2564c14d02a6 0xf443b74adf80de) (w 0x13b457a4c618eb6 0x37ce19384189bdf 0x12843844e1987b6 0x101420088249c4b))) (q (q (w 0x38d628b8c549c67 0x11e271dc4ed1335 0xd5c554447989d6 0x1ac0a9818a9c83) (w 0x11c02882949ca3 0x13143834e5d88aa 0x13346aa44c5899e 0x17aa731c6290aba)) (q (w 0x17aa44ac823112a 0x1b043b745eb8912 0x35be1408d6e9cd3 0xa4c14b82f304e5) (w 0x39ae038829685e7 0xa4a73bcac91335 0x9bc34b4e7f80a2 0x1d6e3ad876e9d0b))))) (q (q (q (q (w 0x215a745c025135d 0x158c0c584cb004a 0x14ec25387c70b62 0xdaa265c5170a72) (w 0x3a5612485b187aa 0x26ba1a6c7b30699 0x3a662128153029a 0x9361e9824d06d5)) (q (w 0x11da734c3db1cd1 0xa14468450d8a1a 0x115624484549d43 0xe76097839d1641) (w 0x1a5a752c80d18e1 0x35341c94ea7850a 0x1a9c46b4d4d8eaa 0x133438046a78d52))) (q (q (w 0xf4c1b547018986 0x1d7c2044eab8486 0x13343ae848c8813 0x192756c0c50f2e) (w 0xec43cb4eaf816e 0x130c3274eb18ebe 0xc8c18d8c709d67 0xc8e25586c48637)) (q (w 0x31c21e8c3d11399 0x17aa1ffc3ff0806 0x129c4d745eb8906 0x39fa362c5390a76) (w 0x10c14949cd808e 0x27364e68563009a 0x389644a84ab1c49 0x1a2c730c0331cc1)))) (q (q (q (w 0x13142d48e248d17 0xd7e1af88d68b53 0x235e11e823b0721 0x57c712c169112d) (w 0x3ad639c86849cff 0xb2a75bc6d304c9 0xafc5d742cb857e 0x237615f88dc975f)) (q (w 0x2e125e5c2bf1795 0xafc1f44b85857e 0xf9615f83e487d3 0x2a525cfc2bf173d) (w 0xafc1334a95857e 0xf0e15f83c284cf 0x331a5d0c2bf1741 0xafc0094cc7857e))) (q (q (w 0x5e15f80168027 0x31ba00dc2bf0035 0xafc6814c6f857e 0x354615f8d509a07) (w 0x39c20fbc2bf03ed 0xafc71c4e71857e 0x3a0615f8e809c73 0x26a23ccc2bf0f31)) (q (w 0xafc3ff49a9857e 0xafe15f86e48fff 0x38611a80e102b1 0x3a920acc01311b1) (w 0x6c46046e585f2 0x6c44b4ea58026 0x13f474080131d73 0x13f452f4ebb8a0a))))))))) (q (q (q (q (q (q (q (q (w 0x5c0ac4ebd8a0a 0x1b2c34341598036 0x1b2c3464ebf84ae 0x6c4354ec184ae) (w 0x4544964ec38026 0x25b2763c9d51d8b 0x1dda764c923022a 0x11c2b14ecb87ae)) (q (w 0x3b3e39783649d9b 0x3ae600980171d71 0x3b461e583d31049 0x3b4e49b811513bd) (w 0xdea767cecf0ee1 0x279a1bdc23d0472 0x24aa76ac93f022a 0x3b5e61b89210232))) (q (q (w 0x3b664f081151271 0x1e2c05080a30db1 0x116423d4edb83e2 0x87c4804edd8a02) (w 0x894481421f8432 0x1a5a480c21f128a 0xc5c67949038e82 0x11ec301869909d6)) (q (w 0xcfc1554cf384fa 0x1a0635a8680867f 0x34a76fc25b1c4d 0x7c410283e90666) (w 0x632102c09f03d2 0x5440c4406980d2 0xcd419d82ca9dc3 0x2840dd82ca8677)))) (q (q (q (w 0x3b8e1f481f103d6 0xb2a772c25b0fa9 0x11e2773c40f081a 0x11e60c7864f00ce) (w 0x1f52070c11b01c1 0x2f403247d584a6 0x5c00e40bd84ee 0xfa2774c0130036)) (q (w 0x28c06e81f10666 0x2d844964eeb8a12 0x316e12d8c5a9ddb 0x24840938137118d) (w 0x389671289fe9ddf 0xa8a778c02b0d89 0x5c7614ef380aa 0x3bd600b8ea49d87))) (q (q (w 0x259217bc43705ed 0x3bde07f810f1642 0x2b0a77cc34f1c95 0x123277dce4b0e82) (w 0x33ac6e18ac90986 0x109430f81130c9e 0xcee19d82aa9dfb 0x28da77fc7630595)) (q (w 0x234251bc3e51dce 0x1ed2780c16d02e6 0x2b0a781c1050226 0x1b8c3ca4f058862) (w 0x6a60d489f49e0f 0x3c2673d84af020d 0x392c23883550675 0xb2a19dc27d1df6))))) (q (q (q (q (w 0x158a624cee71892 0x347420c4d379a6e 0x3c3637187029e17 0x392a787c08719e5) (w 0x3a642ae4f11847a 0xac33789ae9d33 0x19be29d8369094e 0x692320c64112d9)) (q (w 0x168c32081650442 0x8e4631898a834b 0x25dc0b28bca8c83 0x69632081a513be) (w 0xd3c1bc8c95146d 0x2f2e16f82a4946f 0x81c53980a503ce 0x5b446c83911dce))) (q (q (w 0x190413e8a7382e6 0x12bc34a4f13843a 0x2e5e34b8b971e2b 0x24dc51b810f12b1) (w 0x6945f689df12ee 0x18ac30f80ff0c82 0x3c5e3cf8d04834b 0x2c844c04f1993d2)) (q (w 0x332c5244f1b92da 0x31f43834f1d946e 0x2fb478e89ea98fb 0x250a78ec6410aaa) (w 0x2d2478fc965021e 0x318c12c80ff198e 0x3c744f580ff1693 0x69607f8641034a)))) (q (q (q (w 0x14d45f68e45148d 0x3c6c528872b0cfa 0xe441fe8db10f2e 0x2c8451b83e504ea) (w 0xde45da87470c82 0x3fc6318241069e 0x17942eb89589e43 0x37745234f2395ca)) (q (w 0x37744bb4f2592c6 0x377400e4f27928a 0x3ca60b4815f11a2 0x3cae4ac810f126d) (w 0x36944b086fd0839 0x3c9c7948f2b1bba 0xe441fe840f018a 0x3c946518ba104ea))) (q (q (w 0x23ec7908bed1e46 0x214453d8a85113e 0x22244408a8317b2 0x9641e4814914e2) (w 0xd3c6318379198e 0x1d1c0d280ff0c82 0x3c8e0a987b29e43 0x3bec3a381491ad5)) (q (w 0x145c2eb8bf708a2 0x86c10288d89e4b 0x102469a4f2782da 0xfc793896d080e) (w 0x242c69787f7011a 0x33ac2e484ed187a 0x35ac6e1864f1862 0x15b449581050226)))))) (q (q (q (q (q (w 0x2f64400889f11f6 0x52453888891506 0x275c3a380ff0a2e 0x27a465189e7038e) (w 0xe5c18884ae8fef 0x9f477d8e4b151e 0x29c477e855c9a6b 0x1d1c28b8bd9158e)) (q (w 0x328c3fb8d349c97 0x2fb44ef8f2513d2 0x3c840d280ff0c82 0x1fdc2b68ed68fef) (w 0x1c8c6b547f79e42 0x2fb452485d717ba 0xf94655814914ca 0x145c59083790792))) (q (q (w 0x3fc5a48efb869e 0x19040d287f713d6 0x54466241a581fe 0x2d2625388948fef) (w 0x103c77383e50fa9 0x37742ec80d08fab 0x1cac4d640d18a2e 0xf745fa49ad89a2)) (q (w 0x331444e4bf58eae 0x57c0b48e2512e2 0x28dc12c8cab0292 0xe943208c6307ca) (w 0xe761a7812f073a 0x25dc1d2c5d704a1 0x145c6628e2597da 0x3142d789ac9dfb)))) (q (q (q (w 0x7ec0ff8c8f0812 0x200453d88fb083a 0x22244408bd910a2 0x305c78d88a70f8e) (w 0x3bf44a08a511432 0xbc413a839107fa 0x28dc12083c907ca 0x2ed45908c6306f2)) (q (w 0xe741a785550c82 0x5ea4d6c7470a2e 0xe443ea83051de6 0x28de1a783e504ea) (w 0x541d28b9711a1 0x26d4160823f0476 0xdd451b88d707fa 0x4dc093855507de))) (q (q (w 0x2e5e7738d7c874b 0x5ec2ff83fd1c49 0x145c2aa8cc5172e 0x2e5e1298149069e) (w 0xe443a282751dfd 0x3b9c2188897085e 0x1b842544e2582e6 0x314395875d0dc6)) (q (w 0x29ec47d8c8f0812 0x24fc538888117b2 0x24e44918ca30c56 0x3bce3a382351282) (w 0x1f5c4c680c30165 0x108c253848d112a 0x3142d7830109a2 0x61c0fd81ff0a76))))) (q (q (q (q (w 0x1fbc4008abd11f6 0x1f1c444888117b2 0x1d1c28b862b114e 0x123c2278edc8167) (w 0xaac34c89931cda 0x2cc4c080c39946 0x303c02a83fd1de6 0x5ec01f85ff04f6)) (q (w 0x9041298b971c4a 0xe9464c8ee51b1a 0x5244d68127026e 0xd3c0d285550a5e) (w 0xe9628b839d038e 0x104c502843118b1 0x331c3ea8127026e 0x32ac1ca823b04f6))) (q (q (w 0xe961a783a51936 0x16be3208f1d1df5 0xdd60938375146d 0x1e8a3ebc1731139) (w 0xaac34c871117da 0x303c02a80c30e9a 0x1f5c0bd85ff04f6 0xdd464c8ee504a6)) (q (w 0x49c1a785550a5e 0x2272061c9b9026e 0x4dc061839504f6 0xe741d285af024e) (w 0x1a62061c34f0a2e 0x32a43a882ab08e2 0x6ac1db8ba10786 0xd3c1bc838f06eb)))) (q (q (q (w 0xd3c6be80c318c6 0xad43cf8eb8873b 0x12543a780d117ea 0x65400e84990922) (w 0x3ac28b81690266 0xe3c6c28ee6874b 0x2f0c5d88d7d0787 0xe7407583a50282)) (q (w 0xd3c0d285550a5e 0x301c0a0439d8186 0xb04163837b11ae 0x14bc1ce80190022) (w 0xe42163cef90186 0x318c1a7837906ea 0x22721bac64104fa 0x5ea1cec0eb0266))) (q (q (w 0x3ac1ce81410786 0xe745e1889c873b 0x9f4075834f0722 0xb1c1ba85550a5e) (w 0x5a40a0439d8186 0xe721d2c0eb001a 0x14bc1ba83a51372 0x6aa061c2c70186)) (q (w 0xab2163c3791742 0xdd6346875108ea 0x2f2a061c0c31df1 0x1040ff439d85c6) (w 0x22243f78801030e 0x25b431580b314e2 0x262c1fa8ee70ed2 0x1063a383b707fa))))))) (q (q (q (q (q (q (w 0x2e6c1d2c20314e5 0x16be1c5838f1316 0x10446bc56d1255 0x27ac0a481c70b5e) (w 0x2ca2d7c1a50186 0xfc0b9896d080e 0xc2430140b38292 0x2cc46c8993951e)) (q (w 0xb2c3b4856d1256 0x30c4c581a507ea 0xfd61aa8357038e 0xe762d78391073a) (w 0x277c30f85d71b9d 0x27a4662896d1e26 0xe7413a838d07d2 0x30c4c581a50a2e))) (q (q (w 0x9d606189eb0292 0x3ac0b283c30289 0xdbc504892a871b 0x104c5cd83050082) (w 0x262c29783b7071a 0x6440a240418292 0xb8c16f82a306de 0x14bc020839107ea)) (q (w 0x30c13a80eb038e 0x30c4f5827d034a 0x33141d2896c8083 0xe2c0a4898b0a2e) (w 0x27845f88df28323 0x1cac2d6810715ea 0x129c36f86e10dc6 0x14ec06287970812)))) (q (q (q (w 0x214455e8a7b11f6 0x29c4444888117b2 0x275c28b862b1b9e 0x27a465189e70e8e) (w 0x236405281e684eb 0x5b477382070406 0x64413a896d02e6 0x30c4c581a507fa)) (q (w 0x3992020c0410292 0x264c16580a584aa 0x25b40b9819191b2 0x5244c58517198a) (w 0x642101c35506ae 0x80c2b6892b0166 0x1041c8835706aa 0x71c061898b034a))) (q (q (w 0x10613e80c313d6 0x6540a280371cc9 0x3ac061852f0ea2 0x12ba020c27d0082) (w 0x2b0c3a883110676 0xe543a08397151e 0x104061898b0167 0x6462d281a68083)) (q (w 0x277a020c27d0081 0x145c0688bf51e32 0x694020894d13d6 0x26d2020c0bf0186) (w 0x96c7728a3707de 0x50413e8e928187 0x187c2ec8d6a834b 0x65406181a4834f))))) (q (q (q (q (w 0x294c5da875101d6 0xb7c17583748187 0xedc5d083e507f2 0x8ec529825b1dca) (w 0x30c64d8cab072a 0x95c64e40c3869e 0x1061d08040834b 0x1a52101c08d067d)) (q (w 0x9dc15542078dd2 0x10d444a4275866a 0xc9c26881b084ef 0x10740ff81fb018a) (w 0x2f64428880111f6 0x6c63158a711112 0xb2a0fdc6d30595 0x2e847378c4b193a))) (q (q (w 0xa8e15482ad0606 0x25e2154c15d1181 0x1fca19ac86d02ba 0x214446a433b986a) (w 0x96c59782a2867f 0x9e419982a48547 0xdbe446888884f3 0x16021bac07d1c8d)) (q (w 0x113c23d438b8612 0xc247368209091e 0x9fc59f845f0d32 0x104496438d80fa) (w 0x10146d8439d8ada 0x5341e78a9d1982 0x2f74450889f02a6 0x1d1c28b8bf91ad6)))) (q (q (q (w 0x27d430f87570bae 0xb2a1d2c9ed13fe 0xde41bf835104a6 0x23421fac3e50787) (w 0x1041d245ad871a 0x104500839d17da 0xe962eb8cbc873b 0x16be09b8127112d)) (q (w 0x2be44608da90719 0x3bb4446c3ef14da 0x2be42d649938a5e 0x253a2d6c3ef14da) (w 0x27d429780d1111a 0x2fb41ce8a011326 0x2e121cec56d0082 0x22363358edf08ea))) (q (q (w 0x2cb2448c6bb1121 0x22361ce8751111a 0xdec62d89ab0855 0x2304093894e9327) (w 0x25404989ae9357 0x1ff455e81d50a7e 0x35ac45588a102a6 0x24343a3861f1bba)) (q (w 0x17644f685171402 0x37c1a983770792 0x14bc4d581c70282 0x24b44fa899301fe) (w 0x1f4043808d160a 0x19b412d888d0546 0x2fc2b68041073a 0x17c4300801a8127)))))) (q (q (q (q (q (w 0x37e3358b9e812b 0x24e020809313a9 0x24a0a0c72b0951 0x10602089d5074e) (w 0x24e364843f0d19 0xafe16582bf040d 0x2a141b5867506d9 0xf5c44488810f82)) (q (w 0x18a4023885286a7 0x22040c587c70ac6 0x3c2a1bbc5170fce 0x9341278949080a) (w 0x23dc43e87c106d6 0xe7629d80e51092 0x179459588ef1d95 0x2e0447844a9999e))) (q (q (w 0x1ff618f8f0c8a7f 0x360c57a84530ab9 0xd9c1a487fd1292 0x1dd40728376911b) (w 0x264e2e885170eae 0x1024d5c1491a69 0x93c44649ad9d8a 0x1dd441d824d0ba2)) (q (w 0x2a0c46789ad0a32 0x23c447288ed0f82 0x145c3a387571582 0x1ad44f6804107ae) (w 0xeac41dc9fd1402 0x22363d08bed0742 0x9f45618ccd1e29 0x260460b87a8935b)))) (q (q (q (w 0x281653287470aaa 0x21ca059c27d0165 0xd7e29d8b1706be 0x28265f683a113fd) (w 0x524059488d911a 0x2fb41d089f6946f 0xe846e2488d911a 0x2cbe2bd80bf14e7)) (q (w 0x10cc6b4488d911a 0xab438a868c9703 0x1c56043825d088e 0x3b0412b84751689) (w 0x1fb459584ca968b 0x132e41888391506 0x58c0ae80831181 0x20e10e83ab0b46))) (q (q (w 0x253a5c2c3ab1ac1 0x20c07f8b9797ea 0x19141d582210352 0x14ec61d836c8107) (w 0x1a2434384330d66 0xdac120866b0353 0x20c4968ec70996 0x1d1c3ab8cc512de)) (q (w 0xf5c336835d0a2e 0x28044f681490082 0x2ca041c59f1826 0x3c22110c3a1124e) (w 0x3b9c3ff4bb5996e 0x2ed61d08bb48fff 0x2ed44b4c9690165 0xe8428b82210fee))))) (q (q (q (q (w 0x2ed64dc80b28443 0x198432a85a30442 0x8863d083a11826 0xc441898c470ab9) (w 0x20c425784511506 0xa641b586950d2e 0x19ac5f681a90482 0x25bc10e83d70a2e)) (q (w 0x2fd4496894f0fee 0x1d1c3ab8b851d8a 0x28040d4c0410a2e 0x1e8444680830442) (w 0x19561d08bec8443 0x2822330c3a10165 0x58c15442218442 0x22362b689428553))) (q (q (w 0x25da110cb2f0441 0x2f72597ca49198a 0x29c25c2cde30e46 0x1d1c5e5cae517ae) (w 0x175c6658b851306 0x2cbe28b8555165e 0x2f2e2eb861f1795 0x2ca5c2c6211709)) (q (w 0x1d1c5da4bd79342 0x23ac0708876976b 0x2fdc0138ae5009e 0x2f2c2eb83d70a2e) (w 0x2f2e644818890ef 0x1c5c156824106d6 0xd4c2b1845108f6 0x3c044c980870866)))) (q (q (q (w 0x1e8c5248b2f0eae 0x88450583d70a2e 0x5241d080411806 0xd4e3a38a48855b) (w 0xab44c9c3a117ad 0x24dc4fa822106a6 0x8841ae8ed3147e 0x21da156c56d0082)) (q (w 0x36fc4a1887787ae 0x1d1c4a14bd78082 0x15b41568dbf17ae 0xc0457a42ad8082) (w 0x2fc6607842c97af 0x225a603c11901a1 0x5cc21984511e1e 0x320c29d856302da))) (q (q (w 0x2af454188cf1302 0x1f943f586210c3e 0x5240c48a910fce 0x25040208517022a) (w 0x8841568a470ada 0x26d40594c3b8742 0x27fc61d83a1055a 0xab61568cbf055a)) (q (w 0x1e8c59787151e01 0xe8402083d70292 0x1ffa38ac221055a 0x2e047654b2f968a) (w 0x88438a8992968b 0x2a145a28c5c8e2b 0x34dc4b8888104ba 0x2e140b2816902be)))))))) (q (q (q (q (q (q (q (w 0x145c1eb85d70292 0x9740438e4e82bf 0x248c0b68173118e 0x2e146df83a102be) (w 0x145c1eb85d70292 0x19ac72988c682bf 0x15b4491816d02e6 0x23ac56a85370866)) (q (w 0x2e140af87230ee2 0x175c1eb85170292 0x21dc446415f9b7e 0x2ed402087151b7e) (w 0xab41d0871502be 0x132c1b3415f8082 0x57c11089f482d3 0x36fc2b6892c8e2b))) (q (q (w 0x57e020815f0e2a 0x1c560b68173112d 0x158c1208729192d 0x39ec33584510d12) (w 0x2af4541853b0866 0x6243f387e51616 0x21de08a85170292 0x26d43d18b2f1409)) (q (w 0x45443b8c130742 0xab4020856d1282 0x57c4ff822102be 0xab62b6893682bf) (w 0x8840af857b0af2 0x8863708af482bf 0x21de2f085d115e9 0x22da4c9cf110165)))) (q (q (q (w 0x1b7c0a34a058dc2 0xffa597cdbd153a 0xcbc04e4b45986a 0x103e2078398813b) (w 0x100420283251b05 0xc966af8aed1522 0x30825c0c15f1a09 0x167c5734b858756)) (q (w 0x1044968c030b92 0x2b9e5c08b8502be 0x24b428b87f712dd 0x30ee5c08a011843) (w 0xd7476b8bf51241 0x8745c08c2097eb 0x10428b894317ea 0x28025facae7170a))) (q (q (w 0x45428b8b81172e 0x2b9c10e804117ea 0x27fa573cb851876 0x2e5e0af8b859a0a) (w 0x57c3a64ae795ce 0x57c1d58c1897eb 0x20ea60ccb81125a 0x6f40f4483b82fe)) (q (w 0x280404181a89843 0x2b9c5c0883b13ee 0x20e0af8b851832 0x57c0d4c3fb1259) (w 0x57c6df89f482bf 0x20e5c080830082 0x2e5a0afc6210f51 0x11c415540838106))))) (q (q (q (q (w 0x27d241dc27d1586 0x2d43e347538ea6 0x15ec53940b59862 0xe5a041c08317ea) (w 0x9f40838f090622 0x1324180881e95cf 0x200447d81ff018a 0x29c4250888917b2)) (q (w 0x187c28b898d1bc6 0x12863a3840719ce 0xda4362802b0a75 0x107a264cb0b157a) (w 0x9dc29c4b81865e 0x2c2c55e88050a76 0xbde21a82f684ef 0x2e1619c83330595))) (q (q (w 0x2b2e27b8acb1701 0xa2c5c0cc3d0c9d 0x2e5e28b83d3104e 0x1ccc397835f0739) (w 0xe761a582f706bf 0x123463886b70ff9 0x1f0437587b5186a 0x377c43e83d30796)) (q (w 0x62a17bc2f70a76 0x54c3f388811d9a 0x14ec5a4853897eb 0x30ee3d98e329833) (w 0x39da623c5a10675 0x145c29d8539086e 0x316618f87089897 0x325c1e5867515ea)))) (q (q (q (w 0x316e08a824d06ce 0xbda62ec1151521 0x9de1ce8277119a 0x9343378e331055) (w 0x14ec21b87b30a72 0x2a0c22a855c85ef 0x2b2443082f71062 0x45428b853b086e)) (q (w 0xbde3ae8153029a 0x9343758c3b0f2d 0x21f443987c1153a 0x54c0a6811505ee) (w 0x1b8c06342f78eba 0x2094719831f08ab 0x1bac73b864a8cdf 0x21f455e87c11142))) (q (q (w 0x21d2415c1151896 0x31644124cb79d66 0x14ec3d983cb0cea 0x9343758367192e) (w 0x22943e08abd119e 0x13b432788ab1142 0x53408a85171056 0x534745467582a6)) (q (w 0xf4c250482b82a6 0x182c77544a1804e 0x1d1c31587a898b3 0x13b455c87928f53) (w 0x19d4397839d0dc2 0x2a440a985170516 0x19d608a87470c3e 0x1d041aa82070595)))))) (q (q (q (q (q (w 0xdaa103cee70732 0x2c2c55e80e51de2 0x10fc75a87849573 0x1d1c05a4cc18da2) (w 0x333e2ec8cbc816b 0x2684673c1650165 0x2d246bf4d378742 0x2d260c48cbd0fce)) (q (w 0x1e7c1d089a1146d 0x145c5a44d618106 0x3b4c31386291416 0x25dc69b893706ba) (w 0x1da43cf8a490c56 0x35fe6b080410106 0x101419385e31b05 0x357c5768cbd0802))) (q (q (w 0x24dc6b08d7f07aa 0xd7428b8d371da6 0x1e745228a0b0082 0x1e7c524862b12ee) (w 0x20c3cf89f50106 0x28dc3a38c5c9a6f 0x1041d0856d126e 0x20c3cf8a491342)) (q (w 0x20c3cf89f51a6e 0x332c67389429a6f 0x28041d089b90aaa 0x1ce45744d618c3e) (w 0xbc418f89ad07d2 0x9341a3834915ea 0x332c30b879d18b6 0xe844dc8c830aaa)))) (q (q (q (w 0x191c2ea8ccf12ca 0x2c2c30e8a1d197a 0x1fbc45587eb119e 0x6243f38abd0a76) (w 0x358408a85170ed2 0x187c0418a010082 0x39ec52949ad9a6e 0x2a0c2b18451135a)) (q (w 0x280428b81890fca 0x187c0208d61022a 0xe844dc8a371a6e 0x26b669b861f1402) (w 0x39945858241192d 0x62413e889d0fce 0x2ed42ad817302da 0x358408a89ad0e52))) (q (q (w 0x332c0208a010742 0x156e69b861f0aaa 0x26c44fe8ce712fd 0x5944c949ad927e) (w 0x11647368a8e82cb 0xec7738cf30722 0x231c0438e6504aa 0x9f44b3816d0b02)) (q (w 0x19b42b689270166 0x20c3ce804106ba 0x156c5388885119e 0x5b41c545818e8e) (w 0x2cc13e81071e12 0x16040b28ed9124e 0x20c3ce804106ba 0xeac25089ac8717))))) (q (q (q (q (w 0x34dc041879d127e 0x2e4a250c041046a 0x1606203898d1bf6 0x3b1c49183a10715) (w 0xd7425085810ada 0x22244288d370082 0x156c5388bd911f6 0xeac059438b8e8e)) (q (w 0x2ce49f89b113fa 0x188a0b2c3ab02c9 0x1ecc41286e3063e 0x9c0ab83d30796) (w 0x5240b289688b03 0x68448641658756 0x3fc1d5816512de 0x2a0c44f8c310292))) (q (q (w 0x1d1c070804f0aba 0x198476341658a2e 0x2cc2c08165124e 0x34dc041879d06ba) (w 0x46c08482350ab6 0x5961c581490082 0x7fc06284ed17ad 0x101c4c6840907a6)) (q (w 0x393a0d0c747004e 0x231c03f8205006e 0x249c1d0817302da 0x248c47f8d350436) (w 0x1fe1d0856d1242 0x263c154812d0409 0xeac10f81910112 0x24b44a7896f121a)))) (q (q (q (w 0x128461881a100fe 0x172411a80830f3a 0x229c2e585d50bb2 0x227c44488011a6e) (w 0x29c45ec88fb1506 0x59402087470ab6 0x2261d0899280ff 0x209c21b89850ff9)) (q (w 0x193c61e84ed0f6a 0x21cc44f88cb0a76 0xf4c1e585d51b3e 0x55c0aa828b19e2) (w 0x10428b8027080e 0x156c69b80830ed2 0x31f461841558e8e 0x6420d0c4f7065e))) (q (q (w 0x104603894f0432 0xeac0a4815512de 0x2cc044892d1a6e 0x59411a80830f3a) (w 0x1fe446807f0292 0x9e2059c1490cc1 0xfa404f8daf04da 0x7ac0f4878307e2)) (q (w 0x249c62c893d037a 0x23476e84a30436 0x5961fe8cf082ab 0x1e744d8866113f9) (w 0x1d1c54881490106 0x10403f81150ab6 0x81627688528323 0x228443a864f1b86))))))) (q (q (q (q (w 0x87e4398abd1506 0x199413cc405172d 0x132454e88ab0796 0x1f9c3f287ef1572) (w 0x14ec3628025031e 0x145c1458675043e 0x2a440a681530322 0x156c03f81150e8e)) (q (w 0x21120c8c0411a6e 0x1d1c0c884251566 0x6462ad80410a2e 0x260c48f87e90ffd) (w 0x54403384eb09ee 0x6240c7864f0292 0x21f455e87ef1142 0x814327438b9372))) (q (q (w 0x2a0c455855f040b 0x12860c487e50fde 0x1fa650e89b90166 0x13dc727808d123d) (w 0x22ac64b864f0482 0x1ca43f387ef1616 0x1fa40a98a910312 0xe841c585390baa)) (q (w 0x6446418a0112ca 0x45404187690516 0x34dc2ad807f07da 0x389a03fc5170082) (w 0xfa463741918866 0x1fc1fd438b9d46 0x156e6828ec687f7 0x10403f835d07f6)))) (q (q (q (w 0x1fa6557874a87f7 0x259e4f68ca31429 0x2912443cd05110d 0x25a61d08ca317da) (w 0x24fa4c9c07f110d 0x26b60d48ca30ada 0x312c69d83c91611 0x2af444f88fb0f12)) (q (w 0x2a0c5ec87610f82 0x2ee475288891102 0xe2c228845f08b2 0x39c436386cd13ee) (w 0x64c2e487471522 0x328c4c785170c3e 0x259c651894f0717 0x20c03f89ad180e))) (w 0x20e02083fb1326 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,8412530502476195242009),(4,16980386005),(5,207993875794555024665588318212),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,16980517077),(19,572010483016966175),(28,8412688191692588884104),(30,13356032097),(32,6235476935654773530676),(36,18611342099260499994968268333337944110),(37,1085468675467608088),(41,84929621543246900267909127),(46,113260906021007),(52,10330573011789929390087),(57,119302783664152),(58,19948751844240868136501252),(63,77679719387175579315527765),(65,4888479176600858351579931712610389),(68,12282306710),(73,132506520756388),(74,1013431426018943123),(78,34155401301299969946427400),(82,828757450534731909),(84,14564114528),(87,108313439240333),(88,14295441460),(89,100616656666647),(90,21103786585559532746249377108765884433),(94,59848285192545700758487175),(95,1507417),(96,7969952822025031950483),(97,4340960597375454497809638479593572),(98,1720444884026638398),(99,572017632124321840),(103,841846379470039961592096505909),(104,38386973837479377618837524),(111,1135039062862299332),(112,25691629156803867679301638),(113,3434430467545675139617442544597636995849723910),(114,126033763704625420093005844),(115,7748194942241508022846698342170668),(116,130869245464505973024653331),(124,623990091857092150154440712347),(131,130857253134505),(139,14295687337),(142,163423802254450953630540414980),(143,14429905065),(146,12416393342),(160,3969700083040471654319362483739094805230501924),(161,954862087519273109),(163,14093884498193632993367),(170,2865990156336327369219372652026695874321195032),(172,981897982156111924),(173,25994340227052891329839108),(175,292183168969494216505467019284),(178,472931481980879768735829368852),(180,10779756650938501185887801768166535662132648919060),(193,125356607307800),(200,15369273413),(201,29319919527920164816961556),(203,1135011022027194523),(208,34156213156237184156237841),(210,1139536614974136489),(211,2576158202832731638057809802928150),(212,140749703553048),(213,76169374120719644240347284),(214,72543814322644249809649800),(215,9482711940157450535048),(216,778596043165829896815620701272739221513178899223469596694),(218,15301640216),(223,1507481),(224,8191196642473344655502),(226,1711489362825265260),(228,130856313856183),(229,708130115659372115451963482134),(230,972894631594008597),(233,14429659283),(238,62870636581021727692275848),(239,972891882479747205),(250,1031448573777313925),(251,124259243835560),(253,9335119980315284979874),(254,8412679160296561352741),(256,67405731857672160349945996),(257,1085468676608802961),(258,479136350120297425260912213486001908629510),(259,72844532914822791717707926),(260,131957436063918),(271,3802449938569362698439983840553349095541456902),(272,21103786620225480697436294949256937516),(279,62870599741582824055120008),(280,118211594100886),(281,16912687228),(282,548888),(283,119311306506264),(291,51177427936563469212387987541813526534),(294,1387164214124453908),(296,38386973855493776128589844),(306,810742502202318980),(307,626453277144609765429198618758),(308,1026915284316102788),(309,1026919682362613892),(310,1026919682631049348),(313,161631296610310),(314,8892159402078049992839),(315,428040169908570169645261439559789059186784479203214910386778463682566),(316,2157848764544674702390108452812292363836995661462092816404),(323,819750800968704134),(325,29319808829440774294355988),(333,66497856775239681491239059),(335,9445872501803636400285),(337,9335083926778918805640),(339,761199605617926181),(340,819742553624731780),(342,123156644495384),(344,1008928926910234782),(345,14093884489946423287870),(346,1008926177124515936),(348,1806001728584532012),(351,8892348559309915103394),(354,106390158035981836896362576),(355,472948712273240629038416101524),(356,1445703860575453192),(357,102266259734690),(359,1711543788650594349),(360,89464348029139843910148101),(362,572017632124207135),(365,126941195826498353548787724),(377,89471357805394803795492870),(379,95043462222456931980932108029255137124760885752176663),(381,521333689767496322760230690213159968088130),(394,71937838568131166416920721),(397,14610330271413866733609),(401,13429788191944442880044),(402,11601985134575102067218749846536012806131330220049),(410,68914417101837637952241694),(413,2150175607069896720337864199553028),(415,3023169),(416,2810177),(422,19949416080169151068422148),(425,123153289052247),(429,837771247731761301),(431,95043462222461016532348800944655111223510961041342470),(432,38388006895679902000398389),(438,1711436586065690677),(439,12654862765077332918280),(442,101166412497031),(443,38000458828554473851127166131599892337560463261716),(445,101167217795220),(452,175925887311889),(453,1569464772938516525783790902376915450204052731003161223188),(454,72543961847039649452712068),(462,778596042526400647433333745192221582985100354974784847878),(466,309514329519480531505129898004),(477,13356032126),(481,56826302738953897734586516),(482,124258908332187),(488,1387177408666705956),(497,307041168527758110209454997532),(498,851279847053607069),(500,1139514621251829917),(501,1745080),(502,29319919509904116838473757),(506,55617266207346879662104724),(507,138551150149788),(509,51081027056884454653599765),(511,1783483730783207455),(516,14093884494344268242975),(517,14757962747159198941214),(519,6752310067929776644246),(523,2287666510257906286612),(533,887298196832829572),(534,896305396087570564),(535,950348591616016516),(536,124804368744580),(540,1459212463857246212),(541,1459221259950268420),(549,138555311251631),(551,1026937276964839556),(554,4685981953161326624815),(572,58491711424075266906401996524216328212),(582,15053020595190753755202),(584,923326993851793540),(586,932334193106534532),(588,986377388634980484),(589,119860593524899),(592,10323037385190202602749390181928510658308242309126),(593,9335047910074916995096),(594,14429888665),(596,37782916756040584928862237),(599,131957435981998),(602,972894631594926228),(610,13577312602189103489072),(612,567607605159135188218760165774430971248646),(613,420608613777400800944368634766114299232276),(617,7748643078046886596010699687108628),(626,1004421478052577416),(634,999917878961954963),(637,277330608654923736974124138512),(646,1085491219751551172),(652,37782326460230224746815508),(653,15975276731331676151813),(662,981902380739747986),(664,619041353202707772761577267224),(671,1715919838217682964),(683,63477777053699592938987388011796897871),(685,9445543706591150907413),(687,12617996333166656798742),(690,10367493556174091501590),(691,11363649242107862130708),(692,7969952822025636069509),(693,14496899225),(694,1384601),(704,172882219891452806027369281105542212894724),(705,1013431976379195542),(720,12987016787981637427277),(724,500916249433730844350698202408922258997276),(726,42041703709571206463764719310889787488),(727,9297974251003831173244),(728,1387137824704405524),(729,14429905049),(736,138554573168781),(757,12839492374438441771036),(767,104465887043719),(769,828759099802173573),(775,1135030266232471708),(776,623989487689483388551901184148),(777,8117526753722108256404),(781,12986944727089064615967),(785,572017632325533727),(790,14497013913),(791,123709756735703),(800,100616253898804),(810,15100993705),(814,123709890953425),(816,100616656666774),(818,1720444882952634419),(819,1157541660789178452),(823,122106193763037307189280812),(826,1416251145350923398515126279126551338955481113),(832,107599010140684363212816420),(837,71335072983970160288530573),(839,990910679572062229),(847,7822122094977765023765),(848,8744747577974843482260),(851,1860051524471373874),(853,3579091739248066789424),(854,2292182188181463838263381710028846),(855,8412539555860710752317),(856,594282856124500891624589729940),(863,15385147562958430838861),(865,2271899778577775274351287710793772),(866,56494218279722429378911210699348819972),(874,15033639008),(876,1080994217999302828),(877,1135039063399170220),(878,1135037413527748780),(882,3910993502291739598854),(885,11363649242107861958661),(887,131957436039342),(889,1031448573509214404),(896,13577312604388730724423),(906,9297983259302731743356),(923,120960574963860),(937,140749837877344),(941,1711436585125773371),(947,138555311210682),(949,881451091441421184915596673085),(953,14496768052),(954,309521885785468468857410125844),(957,116556622159956),(958,833265998501306502),(967,75564874335441879613825181),(968,8762315419703491873513190441082928),(972,76473265944715673285705885),(973,15237582629114894598206),(978,23018831920),(979,314466089676631059807001346096),(980,38386641791581348083998740),(981,132506520928461),(982,14295695513),(983,1482905),(984,1751958533056086060),(985,1823994134176776196),(986,1842008532686258180),(987,7748447747163028619411),(988,1499289),(989,819743653539061776),(990,2576168112700828914875934930878512),(991,2576168112700828905866535981408297),(992,3547445),(993,1769972931565568044),(994,544750442628953971534915158044),(995,103367511432038389324652566),(996,114859316868455835258814484),(997,11400502217102437531668),(999,3318029),(1000,9335178522162772680869),(1001,314473646569911886701293961304),(1002,57732960210173972947656861),(1003,6752224486341374673022),(1004,14094388902452215595102),(1005,128452353101016640017170444),(1006,124259243729031),(1008,38386973855494326018785350),(1009,15237582629114894729278),(1012,17180655640),(1014,3514649),(1015,3547417),(1016,3186971),(1017,119687567288493311217205314),(1018,3318043),(1019,38388006855147505152417817),(1020,3416349),(1021,17181368473),(1022,13577375657532561621039),(1023,6752283043033209102486),(1024,3547423),(1025,8744770122914773704864),(1026,1387155418031472669),(1027,120960574496901),(1028,7969930297429825069189),(1030,218256145440774),(1034,13134969046789176180772),(1035,2097305),(1037,3547433),(1038,14352044320389790793794),(1039,519972560421519405021911862392804667146284),(1040,1711436584052031539),(1041,14794766178158820032578),(1042,1819512527466643500),(1043,1842030525603495980),(1044,14942340130748496445506),(1045,247614304797868557028076740617),(1047,11363649245956354228265),(1049,963862685744357416),(1050,4612082381927397867549),(1053,8338905703603208847529),(1054,1585320401323098191),(1058,1531272257522393141),(1064,3547457),(1065,32039854985043497991028742),(1067,262473514794756239832709087236),(1068,3318085),(1069,3099395315889445421062),(1070,14093884498192760496190),(1071,3318087),(1073,89464348029142593159110664),(1074,3318109),(1075,15790975927630359339028),(1076,80273342496875),(1077,756685010740740136),(1078,1026900988382969956),(1079,562996686222655517),(1082,12618144956902162473030),(1083,2535563671855448907461402672087084),(1085,1017933926738911410),(1087,2810153),(1089,14295572633),(1091,17181253728),(1093,21103888029794898941769541848811208729),(1094,11342430232),(1095,954843394345042004),(1096,2535581007852476998544656895000622),(1097,13614134027244725272656),(1098,2515281263158786803703400460992540),(1099,1134987379439861884),(1101,7896161325634938413108),(1102,80273342496894),(1105,1085498366039531569),(1107,292182262422707962826025254932),(1108,1080944183911415920),(1111,1032474637598514425730978979908),(1112,3449189),(1113,3481957),(1115,2878011867357325082628),(1116,963850593599782998),(1117,6937076842015235608097232731701335),(1119,1837530228068040750),(1120,100065357119620),(1121,1765472634030112814),(1122,56829324592897151149932293390135394391),(1123,684627416702812184),(1124,175925887344657),(1127,3481969),(1128,1008886589873487968),(1131,98967388323864),(1132,810728206269186100),(1133,657604719426961424),(1134,855785096552480918),(1135,6752192951796724375576),(1136,7748667831708851914846762539794462),(1137,881506399244266231986032812052),(1139,1126024165952250003),(1140,29319919509905216216023062),(1145,3137845),(1146,107598382910851808959569961),(1152,725163654659670032),(1153,13289021606),(1154,124809670992077),(1155,126034354072493372836585513),(1159,7859263343234412331142),(1170,824258248953725061),(1175,8301958157414907936913),(1176,138548934582325),(1182,981897982155882520),(1187,1085493418707820751),(1188,51177427936563469212387987540404125700),(1193,4612194980714644938793),(1199,1139543212849496240),(1204,1139511322380992608),(1208,711649014467035166),(1214,2097377),(1218,307042076661112988414421516332),(1220,945889557857576023181557948438),(1222,38386973837479377283309590),(1224,8412539555860442235030),(1225,51081027056888852767236181),(1226,114861087508177387602452557),(1227,972895730300788883),(1229,123314344747336099095494722),(1231,14942159953224739758086),(1233,9445872502353392214173),(1235,972895731307700359),(1236,981897982156251301),(1237,1080965077920981015),(1239,30225949706249592599789572),(1241,9445872508950126370961),(1243,1535760461839237140),(1248,12214329375),(1254,56830500705233119050761780671291883527),(1260,42540427933788381318596293179157544980),(1266,212945635988693620552458354692),(1271,98966516506685),(1277,262463237744567271133242507268),(1282,314470926228387679320718491652),(1284,138553565978748),(1286,10920940921525658525704),(1288,8412562077158187901096),(1289,309519165886913842518499491881),(1291,262468981064678267941168398340),(1293,1017922379652071558),(1295,3579051193653321211926),(1300,981901280825409620),(1313,959367336615452819),(1318,122406174390860263425384454),(1323,6937346683926074858982363342487572),(1325,8276094665860639745236720700555330),(1327,119860593524862),(1331,2892057),(1332,37782510954692559136563222),(1333,855785096552554646),(1334,6936804533563372576901),(1335,14093884498194169839678),(1336,103367511432038939215175702),(1337,12416524312),(1338,102762421323925919113617413),(1339,1720444882952806462),(1340,37783433354932895502188564),(1341,3416421),(1342,28413003779752410652786696),(1343,9335025395925070807187),(1344,11363577188362718978073),(1345,3383639),(1346,3416445),(1347,37783433354953239219109976),(1348,37783433323428041827483725),(1349,8191075032088595030158),(1350,131401304367238),(1351,15973376166),(1352,292182262275129505533183311892),(1353,84931392682915844300881942),(1354,68009604521225754697244822),(1355,12617996333166656643094),(1356,17181368501),(1357,105015374364819),(1358,3383679),(1359,4686035995259021262879),(1360,56826191963905616159858828),(1361,972894631594459269),(1362,118761014304901),(1363,309521886228293921513503588400),(1364,63475173286816934754680979),(1365,119309091897396),(1366,14563311640),(1367,14563409944),(1368,7822131103828367581207),(1370,3121473),(1371,17180901472),(1372,567607605159135188218760197301277630283782),(1373,3449141),(1374,3416405),(1375,633901773896397117542921642069),(1376,14020088513050473963580),(1377,124258102993065),(1378,15168364710),(1379,3514721),(1380,15089828501747556081668),(1381,4169401061505166196753),(1382,29319919509901366717284400),(1383,2629941),(1384,169878707732528),(1385,118761685926038),(1386,3449173),(1387,1013428127752511638),(1388,132506319446113),(1389,972891881876004997),(1390,1013428677710069965),(1391,119988322751631005075972102),(1392,57429843203460139597349006),(1393,1445688469291827220),(1394,1711437685778513980),(1395,8855468580862604681366),(1396,500954135271504611083693451522242316468272),(1397,130857051938942),(1398,3246897199340480282644),(1399,3514653),(1400,959375034605666356),(1401,2097365),(1402,262470492037476332793191841836),(1403,7932928714643804070023),(1404,846777897163399315),(1405,810701265616691252),(1406,1022576860198351859687751204926),(1407,846786653651262990050518048787),(1408,1153060607526084765),(1409,21476401200),(1410,16980385976),(1411,9335025395928627650708),(1413,3416373),(1414,9445872508949925167261),(1415,12544182334724164321300),(1416,140751985369269),(1417,1535756613347213332),(1418,217903139613466041255649902612),(1419,2109620692289638961272484285153300),(1420,29319845722927821866172436),(1421,972895731106103431),(1422,279256165802983460),(1423,130855172759721),(1424,9334881264245931221140),(1425,17180295192),(1426,3137857),(1427,572025877991653407),(1428,20737130544),(1429,3514709),(1430,17181352105),(1431,15238041999026135244887),(1432,1153060607592603709),(1433,14093884494344268505150),(1434,1085486270740832391),(1435,9335052421375286984858),(1436,14020088513050473963612),(1437,13577880060690827116592),(1438,2576175540341064627155385100779568),(1439,101166882300039),(1440,66499000599473590939918484),(1441,9224371956933029240979),(1442,262463237929012188374643032068),(1443,175930249445405),(1444,11327819759493404236760528834008464231178424205332),(1445,3121461),(1446,3137893),(1447,1720444885033213983),(1448,4169419057209629024276),(1449,855784546461016217),(1450,14020097521897922011165),(1451,1080994217999302821),(1452,1017935026519163058),(1453,10921224649951651635236),(1454,1017933926403367090),(1455,8707894651362471149736),(1456,819740899792855061),(1457,277332120402534598015944507438),(1458,270245118056202260),(1459,103367511405016790553796627),(1460,7969709596305985274001),(1461,8449581680390569140357),(1462,12415565848),(1463,12416393268),(1464,116560648372248),(1465,9482765988852080984242),(1466,309512818362206001125778497556),(1467,2576143351784164678439316857831487),(1468,819750800968704151),(1469,2097241),(1470,2793769),(1471,217903139613466025860607934472),(1472,8276094662233603991441755060502594),(1473,122060287959063),(1474,837766848812695697),(1475,3449175),(1476,1008928926440472731),(1477,554661822473859659052858130574),(1478,140752589594808),(1479,3137879),(1480,175925417607197),(1481,175930383663135),(1482,125909249728676),(1483,263407994123709837732903077385949105666332007674003476),(1484,25568968752),(1485,12819210398),(1486,175929444237353),(1487,9298240002969432588484),(1488,1139514621721690274),(1489,102762273731957281459183645),(1490,3449129),(1491,15369552038),(1492,118761216065669),(1493,1932097572764844112),(1494,1724948484660625468),(1495,76171182104325592368906373),(1496,963857191877664901),(1497,6896643259562672841280904940371988),(1499,4381493223491685054086858595696774),(1500,103367843486943064869191750),(1501,1139531116677685405),(1502,1139536614974398660),(1503,1135012122142802076),(1504,8302007728900404797638),(1505,103366375415941),(1506,314473646569853338256736452670),(1507,38387896309796549677416479),(1508,67102098387169056237207694),(1509,1391660665047007252),(1510,2341883671007263853744641255668416678129141339447799889924),(1511,76472122102460217629556876),(1512,1126024165750956215),(1513,855785096552554662),(1514,1715924790651093080),(1516,3514711),(1517,972891881875841157),(1518,37783433305411993916342332),(1519,141304157569121),(1520,972895730301067411),(1521,4612235510914550005789),(1522,1855536379099578456),(1523,89464348029142593159110694),(1524,89464680070535919931039782),(1525,227807566732857293868722454536),(1526,1843384),(1527,292183169190877665041144496198),(1528,60150848751903525773131908),(1529,9334881264245931221125),(1530,1030001779244133835498842128391),(1531,4686035998007800537158),(1532,12987070831177568526361),(1533,314474552157359355011298205716),(1534,38388006850642804537008153),(1535,309521886043754414385807376404),(1536,14495940632),(1537,4612100397977322299417),(1538,563017030140674077),(1539,38386973837479377619034141),(1540,279256165802983444),(1541,819754093932388373),(1542,102763306790159455443656724),(1543,896317493198864519),(1544,17181630677),(1545,14497013929),(1546,130857253134511),(1547,1135024764445753439),(1548,3791295481418416997866842392207452007024525332),(1549,563017030878871612),(1550,563017030878797872),(1551,140751850356820),(1552,66499000473372251483439244),(1553,118761685704851),(1554,1711436586065731629),(1555,21476286524),(1556,11807069261185844641852),(1557,14563655764),(1558,855785096552530095),(1559,1026940575633997924),(1560,12987016787982040104977),(1561,8117504253864033755205),(1562,1787965337157812228),(1563,810733700538114069),(1564,75564874335441879278280861),(1565,314468808947960346194156240900),(1566,123314603042287727034376258),(1567,15168225391),(1568,534852968419571580972435554436),(1569,9445872513900143747260),(1570,15167725703),(1571,3925084980185476510212668431685322367930777604),(1572,4503148070659668846165739286274198),(1573,3791270980257251470389441871726815699068444692),(1574,8412688191693260423366),(1575,12416172084),(1576,10330573020586223779857),(1577,1010193228233142062752431980610),(1578,126035128930331057606770765),(1579,846777897297813668),(1582,292182262275129505535062384662),(1583,968388282382753937),(1584,1711436585125765173),(1585,100617461989524),(1586,968358042658701438),(1587,314474553079800153584981114928),(1588,64079746868077093224218708),(1589,445709193639261111366344572953),(1590,3449113),(1591,77380587593326033978753186),(1592,1783483730447679532),(1593,828762948696719495),(1594,37783322674486047780020244),(1595,124523971592764575579807764),(1596,940942028867007175288410374204),(1597,14610298737421724516418),(1599,13023910282177444184112),(1600,279807093712985204193801928752),(1601,141295700902000),(1602,1261083218116026388),(1603,67102393539577835217404049),(1604,2531609),(1605,1391660665046990856),(1606,10920981453922841731110),(1607,1720444884831887391),(1608,8855139778500810186773),(1609,7859209291242790887558),(1610,828761849185280148),(1611,11363577184513824161817),(1612,103366375415972),(1613,104465887043734),(1614,1139536614974136484),(1615,12544673227633303633940),(1616,841868446055898484491479040020),(1617,139104395649193),(1618,138555311235258),(1619,1751936540138848260),(1620,1076461478293684399),(1621,828762948898250902),(1622,27917778992),(1623,209461126332464),(1624,4686035992508430155807),(1625,828762948696850495),(1626,3481897),(1627,7140254969859233053838988727197775),(1628,257518126310462718574099349512),(1629,3246906206539735023636),(1630,27808540860944493880459284),(1631,138546787573847),(1632,1153060608197492941),(1633,314473646569812802011127865366),(1634,38388006855147505152417814),(1635,6789226077373598974100),(1636,8855121781692070961176),(1637,117658348167263),(1638,828762948696924319),(1640,15973785798),(1641,138550680191037),(1642,1761464),(1643,1130522268155822230),(1644,10330573013989153898501),(1645,1657386792460812336),(1646,14093884491595489370191),(1647,3023129),(1648,7932901679850289528979),(1649,1945608371512737872),(1650,1032535084037082625523725967380),(1652,12987079838376621965341),(1653,12987079838376621965397),(1654,1153060605445120093),(1655,10330573044775882268691),(1658,824256599484260375),(1659,1153060607593251003),(1660,9335025395928627847325),(1661,139102651064525),(1662,1072182108522799292965508685844),(1663,999917878961954951),(1664,7674638256169058181253),(1665,65893984233300869403254917),(1666,17181368489),(1667,983009019246974761539977076761),(1668,122060287959250),(1669,14899929301),(1670,7932924193449842868350),(1671,12987070831177165873232),(1672,208924121587772),(1673,14020097521898996146236),(1674,8191327264454925795460),(1675,120960709206164),(1676,972895731106177159),(1677,208915598639163),(1678,14093884496544902029359),(1679,56494340006368608151984496294695583748),(1680,122060220833942),(1681,1603340298196131876),(1682,1139542110049312935),(1683,846777347407683732),(1684,10330573044776553357317),(1685,1459212464192790532),(1686,13134550210374026240036),(1687,168797668150216573936684183442075429158916),(1688,1711436586065559597),(1689,1720444884563615838),(1690,1080965077920981142),(1692,15973785815),(1693,945892580172179116144766681167),(1694,175930384293947),(1695,108312969494662),(1696,8117535766419792887836),(1697,9261292448533922095272),(1698,855784546461147286),(1699,7969952820925654245509),(1700,14430150806),(1701,257518126310462717474587705352),(1702,7748501970111999375172974651818078),(1703,1544804498559189054),(1704,8043748802220791185540),(1705,14093884494345342246999),(1706,14093884498194169970782),(1707,1819512527466668073),(1708,15680241429891131244592),(1709,132506319249583),(1710,981902380337037398),(1711,3246906213136804790292),(1713,972895731106373767),(1714,118761685909640),(1715,9445872508951535780027),(1716,125907236061293),(1717,292183169190877665041144496150),(1718,8412562074958963245224),(1719,132504440201391),(1720,8892299018614703702167),(1721,3246906202691444310033),(1722,38388006895683750761005116),(1723,1711436585126027349),(1724,122408425186410819356295234),(1725,7785255666367503343748),(1726,855785096552530089),(1728,1139543210634682525),(1729,2576128491667288936085707345477676),(1731,515031419242265535929763594376),(1732,314474552489441284034929344532),(1733,12987070831177568550941),(1734,103366442524835),(1735,1265564827914010704),(1736,29319919509901364233928712),(1737,8458074323888559693652228924153924),(1738,1080983771162443888),(1739,68915560935102388437680260),(1740,972891882010058887),(1741,1441181021038223381),(1742,8412688191692588777604),(1743,309054892208587513470924364779992073607717573655773228),(1744,15973761121),(1745,15167512673),(1746,12986944725439730024479),(1747,12618469232568678670421),(1748,16980517048),(1749,139104396026020),(1750,10330573045875393896456),(1751,15839568068),(1752,14093884498192559169598),(1753,6752265023136403062824),(1754,7969961830873688367239),(1755,6678478045741919027240),(1756,125907370434695),(1757,1031425482019979399),(1758,15973785697),(1759,563003285439946777),(1760,15368839265),(1761,1585320401457315917),(1763,118761685909700),(1764,14430109892),(1765,990910679573217349),(1766,175930383761439),(1767,314465183129844807774209490964),(1768,1031448024491663570),(1769,37783285731457754704044054),(1770,137454323122354),(1771,563012082606710825),(1772,990910679573217413),(1773,544758000333941088814342766726),(1776,103065612032039407575515206),(1778,990910679572709509),(1779,990910679572783237),(1780,4686035991409052844061),(1781,572025877857550365),(1782,15973761231),(1783,18777495616067495222851165422361100332),(1784,8449626707038980866180),(1786,1031443076219551892),(1787,118761685811336),(1788,9335178530960543547549),(1790,29058629680),(1791,972895731106570390),(1792,1139528917520588948),(1793,1139528917520195732),(1794,175926021529617),(1795,16175079640),(1796,8302007727800557535380),(1797,1950087779065298964),(1798,999917878962176135),(1799,1080994217999245484),(1800,122060220833927),(1801,139104395632809),(1802,2097367),(1803,16175079639),(1804,1441220607819104301),(1805,1139528917520195737),(1806,986407079945396372),(1807,8302034753247350726816),(1808,1031445275444158612),(1809,990910679572709523),(1811,15369535652),(1812,68010194893607205894095007),(1813,1878034033519509524),(1814,122060489294039),(1815,16980386008),(1816,15680241429891399680048),(1817,1819524075560099884),(1818,126035128930331057741013069),(1819,38387453493361539205955646),(1820,125908511277224),(1821,1010193228122421061515146305602),(1822,16980517080),(1823,1031443076219535558),(1824,63475357754257671850197139),(1825,118761216139400),(1826,12986944727638820446239),(1828,999919528296767638),(1829,71282427402458385694621018403612336149),(1830,8449559153044570308740),(1831,828762948092854408),(1832,84628054391816724358004743),(1834,125907236102277),(1835,9335065929974743187652),(1836,1008928925903593630),(1837,14295687321),(1838,98538375239501160758247465),(1839,1387207095547764756),(1840,98967322140813),(1841,7748727257969816292311925057536079),(1842,828755251310133381),(1843,175930249560117),(1844,1711436586065633325),(1845,89464347790445215033270289),(1846,131957436039345),(1849,17181712597),(1850,38388006945224996063739989),(1851,17614238568164834107961725334996574212),(1852,8707894651363075195048),(1853,125907370434729),(1854,314474553264276597673174958165),(1855,9297983256004196860028),(1856,123709689569415),(1857,76473413523137769741950997),(1858,15168225319),(1859,138551150149807),(1860,179225831727110),(1861,30225949706249592599814150),(1862,103370499953202615735214162),(1863,972894630789054597),(1864,15100993717),(1865,6789217063577542893701),(1866,11363649242107258052628),(1867,10330573020586223763473),(1868,3813588058843179951875298282166903068915064836),(1869,2072801),(1870,1139536614974202029),(1871,125908377297060),(1872,8264965595572707819616),(1873,132504440135849),(1875,124258102993031),(1876,15167987847),(1877,1387137825308483604),(1878,67798375979971741657494453086925111358),(1879,59847953106111429574983815),(1880,14093884494344268259387),(1881,12986944728738332008519),(1883,76473302878739515617616004),(1884,1135026966690889852),(1885,1135030815786934396),(1886,123709689569406),(1887,1085493419445690537),(1889,981897982156013608),(1891,819754098429173781),(1892,6641539518845151330325),(1893,1711436585126035509),(1895,114859316620739711664037924),(1896,1819512527668027438),(1897,8264952076524132671509),(1898,8855247886883912065045),(1899,810733705034899477),(1900,8412526029114077519893),(1901,42041906563379013144303608042341171345),(1902,113812608000136),(1904,10330573045875393896468),(1905,5131994375935408803559223275454609),(1906,1031427681043259561),(1907,860288145685758111),(1908,981897982155915292),(1910,819740904289640469),(1911,6678405983748827086872),(1914,119860593524918),(1915,626453277218428243826180300821),(1916,828762948898201750),(1920,8264965591174996852832),(1921,15089819494548301324294),(1922,7305734904839322779780),(1923,115457101795695841719599151),(1924,1080989816932647081),(1930,1080988168738947238),(1931,139103321907369),(1935,702645113209921557),(1937,122406949266701350246432772),(1941,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1465863 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc0418d0513f9 0x1fc68281a88107 0x2e9c5418da68353 0x1a240c782990fca) (w 0x14ec33584331056 0x19d410f874d13ee 0xa2c03f8d0513da 0x17543a38a9102a6)) (q (w 0x187c04181a90326 0x264c28b804107f6 0x6a617d8eac8107 0x1fc0418d051401) (w 0x87e3ec8da08107 0x328217dcd0513e9 0x14e21fdc7390482 0x6fc49447d99626))) (q (q (w 0x1e3435988f492cf 0x2f2247ac5c90a6a 0x264e37684e309ce 0x26b61898b8b174d) (w 0x28de377830f0622 0x28da502c04f1409 0xc3c5d34a379326 0x222e124888a9567)) (q (w 0x1e4c47e8cfd11ed 0x1e243c687550d66 0x187c3a3888b0b92 0x299c74b488b822a) (w 0x1ccc58b4b099862 0xdbe1b78a709627 0x21e43e088b311c5 0x35141654bb590fa)))) (q (q (q (w 0x2f344714bc99dce 0x2af453d88fb0a76 0x2f64037806b0f82 0x15841b788891102) (w 0x2f5e3a381150a2e 0x87e39c8755043d 0xd9c1d987f10365 0x10ec1a580e910aa)) (q (w 0x1ac55e853b0d8a 0x172c444888100de 0x15841b784cb0baa 0x57c30f85171b9e) (w 0x238a074c1150e8e 0x34ba0d9c36b1662 0x1684675806b09da 0x145c0c68d6b0c9e))) (q (q (w 0x227c44487ef0226 0x187c3a38a711506 0x132e37386988767 0x81a3f8cc390595) (w 0x316e1f48c598502 0x26b263ec4e31891 0x31f437749ad8502 0x26b677389ad18fb)) (q (w 0x328678483091075 0x2912667c5a51251 0x1b9c38f4ce78c3e 0x33ce373871899e3) (w 0x1f2e08d87cb0dd5 0x7c267ec437116d 0x1a2434280330f02 0x34be1898b8a8067))))) (q (q (q (q (w 0x1f2a380c70110a5 0x1f2e08d84371626 0x1e5c37186e10281 0x6a20a0c409018a) (w 0xc45b84830912 0xca0d4c7470236 0x1a22019c447025a 0x1a22241c6851d6e)) (q (w 0x1a5a131c44704c6 0x111c72a448980be 0x351645086489a6f 0x238a6b0c7390905) (w 0x2af453d853919da 0xc2460a48e39616 0x35fe78a869699db 0x1fc26c2c0bb01a9))) (q (q (w 0x1a5a3f8c3990502 0xe0454782cb1a5e 0x9244ec4d2f86aa 0x3226644836a9b4f) (w 0xdaa265c4590995 0x22043e080e50ce6 0x10fc5de4dc59112 0x33c627f8cf0977b)) (q (w 0x377640b83ad0e99 0x1b9c16584a319ed 0x2b6267bc9270dd2 0x1e343c384a30e72) (w 0x377e40b894295b3 0x101c08481570351 0x248c0c98d6b0fc2 0x132c1c383830fe2)))) (q (q (q (w 0x1d043c485c90946 0x145c67b8da10e72 0x24ec3a68747046a 0x301c490861f124e) (w 0x55e40b897d126e 0x24840ab86cf15b1 0x37744958937180e 0x55e6ef881712fa)) (q (w 0x1ba4373849b0595 0x1ce43b087631b42 0x1fc20d4c6cd0d9e 0x25b41038ee70702) (w 0x30dc0a481510c82 0x64c6b580ff022a 0x1b3c0d487890b92 0x1f4a251c74d0a2e))) (q (q (w 0x1ce43aa8da10dbe 0x128c3c687870b92 0x132a251c7470c3e 0x17dc3f882b5070e) (w 0xdac1a383d512b2 0x14e443e87c1192e 0x3b9c36685c90efe 0xad23bfc9a10d9e)) (q (w 0x31bc3b08ad988b2 0x2684366877f0f12 0xad427f8cf28eff 0xdac1ea8959161a) (w 0x1d8429c887d0f82 0x1dfc3c687870b92 0x3b4c12487a912ee 0x25f46ee84a313be)))))) (q (q (q (q (q (w 0x1dfe0bf85170e9a 0x1fc2637c6e714bd 0x8fc4c18cf39dce 0x25942fb8c6f1b42) (w 0x325c1b5834707aa 0x21f40a481510f82 0x92408a8539197a 0x1e244f585c90a2e)) (q (w 0x6a636786cd0352 0x1fbc4d98e97123d 0x31bc43e82cb0a0e 0x4546d085390dd2) (w 0x172439c87610ec6 0x1e343c389b913d6 0x377452485170352 0x55e0ab877f12fa))) (q (q (w 0x1e340d4c6cf0595 0x1e2439c87631ab6 0x28fc2518a528eff 0x205c4be8ddd1272) (w 0xf423d415782ae 0x247c4c18511040e 0x19c0a484331372 0x3b840c781890a76)) (q (w 0x20e43f68b2b1d2e 0x145c124811506d6 0x1d846d344a393d6 0x1c6c2838c6f13d6) (w 0xfc416f8c370e42 0x128c524471b8d9e 0x25f41e485170e36 0x21147598c4a8947)))) (q (q (q (w 0x2cac5638bb91a66 0x20c441c8a83153a 0x92408a836b1522 0x1c6e30f87470a2e) (w 0x25b44a6814918b5 0x1d1c3d480d11522 0x1c7a637c98b0c3e 0x108434c831708de)) (q (w 0xfa442786e90502 0x187c1e48c371c96 0x31bc1f8894c99ef 0x262c4f18cf701a2) (w 0x11ea637c3c90e36 0x52403382070d22 0xad42d38377031e 0x282c3a386e70e1a))) (q (q (w 0x1ea44bb8a411342 0x257a1bbc6cd0d9e 0x1c448a8511184e 0x212441c87ed031e) (w 0x1c361e4836b1616 0xfcc28382e9097d 0x27643b08763056a 0x1ba4373837707d2)) (q (w 0x10cc21a85c90e1a 0x1fb4595853b0a72 0x9241b588391616 0x31bc4ef8ed31342) (w 0x205c1e485170946 0x37f2174c74b12fa 0x2ee44af8889062e 0xa0434c845108de))))) (q (q (q (q (w 0x301c49083e90dd2 0x2abc493892b1286 0x205c3a58ddd05d2 0x3162174c3c90a2e) (w 0x25e40a483e907e2 0x1ea430f8a9112b6 0x28fc529874701a2 0x25f46ee8ed91272)) (q (w 0x55c17489a5102e 0x1b9c6f641578f3a 0xdde332836885d3 0x64a1f9c78f0595) (w 0xc0c38f44a3822a 0xb2c7738399061e 0x1e3e59286648e1b 0x1a1c23982dd0e41))) (q (q (w 0x19ac239cdaf16be 0x1b1c3ce895f8e96 0x1a1a0abc15713b3 0x1e2a613cb5f05ba) (w 0x1c3262cc7610bee 0x1d843b18ec309fe 0x1b3436789870e7a 0x1b3462d87888d9b)) (q (w 0x301c4a589870d9e 0x2a440a487a912d6 0x128c2e481150e8e 0x356c1f446cd8a2e) (w 0x1b343c2878d0e72 0x301c251894b0b92 0x1d2c66789d31066 0x1e744c385170aaa)))) (q (q (q (w 0x1b363ce89bb1bba 0x257a386c79d12f9 0x1b344e347858d8e 0xb2a0abc1570e1a) (w 0x1b3639c87631ab6 0x2ed2386ceab048d 0x298c529895f8d3a 0x323422c8e8498b7)) (q (w 0x298c5298a5f0e72 0x206c62d86b30f0e 0x53413b4c6f90fa 0x92414b8937008a) (w 0xcac40b8c8d0d3a 0x291451f8a0b1482 0x31bc30f86290c4e 0x1da428b855d0ac6))) (q (q (w 0x21cc541887d1036 0x19fc2608cfc999f 0x1a74399834b1b2a 0x22cc1248bb50fb2) (w 0x19fe212853910f2 0x14e2459c4a31271 0x229a637c51718de 0x2ed4027869d19ce)) (q (w 0x19fe28b85390cfe 0x229e28b861f0325 0x229c5228e851919 0x19fc35987870e72) (w 0x145c29c887d1036 0x187c459467f88a2 0x19fc459ca3f102e 0x145c29c8ccf18de))))))) (q (q (q (q (q (q (w 0x31be40b893c8cff 0x1582673c8171db1 0x1440278be910fe 0x8d419587e1116e) (w 0x205c49f40518c3e 0x33f640b8ed299ef 0x377c6738cf700a2 0x46c0848c6f0982)) (q (w 0x293a637c517022a 0x1f041b58249173a 0x19fc43e83c910a2 0x19fe28b8c6f0a72) (w 0x19fa3a7c3a30e9d 0x55c2e485f70c16 0x1e343598c5a8cff 0x369e1248a5298df))) (q (q (w 0x1f0463783c906d6 0x31be28b853910fa 0x2ed4453869d1489 0x22ca6f1c5170a72) (w 0x2cc41b548b38a2e 0x31bc45982491bc6 0x145c29c887d0f82 0x36844668b3a9663)) (q (w 0x2924195869d11c6 0x1e24359873914c6 0x2d445314b3b8f1a 0x145c637cb3b0792) (w 0x333c6254ded94a6 0x28546ca84c110a6 0x312a667c15314aa 0x2ed435286e1108a)))) (q (q (q (w 0x2f22445c69d1116 0x25fc4fe8ccf0dae 0x2a440a4888b1362 0x222e30f86b302be) (w 0x27345dc8cdb0e01 0x238c4098881119a 0x8d467b832b0d3a 0x145c2ea85cb1116)) (q (w 0x2312380c6b30492 0x1e5c13786df07fa 0x23dc64687030b52 0x37744098881119a) (w 0x2904195869d11c6 0x1d8c3808a451416 0x1ce439e87550ec2 0x145c3c687890d66))) (q (q (w 0x2d4467b47018ed2 0x2d4452247978e36 0x1c041e487971117 0x2af469486c48e03) (w 0x1e5e47e88f70fde 0x1084462cab91091 0x87c3c483c911c7 0x3a40a9814d0f2e)) (q (w 0x205c195861f1272 0x292c5078a4f147e 0x145c5988ded0e02 0x2cc633f81c702ae) (w 0x1ef25dac8cd0e05 0x1e343c486b30eaa 0x206c54189cc8f7b 0x266c45a88ad0006))))) (q (q (q (q (w 0x1a94370805111ea 0x46c28b861f0f7a 0x92408a82350212 0x1c1a456c69d0656) (w 0x14427686e11126 0x14630f869d0656 0x22044e680e114e1 0x14429a89071026)) (q (w 0x187c45683c9004e 0x92434e8ddf19fa 0x45428b8ce719ee 0x19fc59881090236) (w 0x369c3ec467f82ae 0x31bc52947078b92 0x1d1c39485170e0e 0x1c1c08a8dde8e0f))) (q (q (w 0x19fe0ab867f0e8e 0x9241b583d512c9 0x2e42383c87d0f82 0x1c1c527895b0656) (w 0x2582383c87d10a2 0x2d42449ca451746 0x14e42e48b3b0792 0x224e28b87071126)) (q (w 0x224c51f8ba312b5 0x16c2449c5170e0e 0x229c43e89590f82 0x222a2d8c5170a72) (w 0x172438085d907aa 0x16c63a382490b62 0x28fc4ad85d91165 0x19fc0ab88930b62)))) (q (q (q (w 0x16c440b8ed68b63 0x2d422d8c97d0cfe 0x1144481467f87aa 0x3b9c1408bb90732) (w 0xf241f883e91b8a 0x13b432747018a2e 0x23ec55e8ac71896 0x1c043c4821f11ee)) (q (w 0x2a444b585c90292 0x1d1c3d486750326 0x24a46ee89d31066 0x272c28b8555102e) (w 0x273c4e489bf130e 0x252c06889d29117 0x25f44e3488b9116 0x24a2445c88b1127))) (q (q (w 0x222c08a88ad902e 0x314a2d8c1570b62 0x32f462d861d1592 0x297450e85390946) (w 0x352c03785170516 0x222e124869d0656 0x34c0de80bb14bd 0x1b6405082e103da)) (q (w 0xc1c1a148b38436 0x1b5c183c0dd01aa 0x86c45985090146 0x1bbc0508d848687) (w 0x22ce10d82090596 0x1bb406d850914bd 0x368445983130612 0x31643c587390ec6)))))) (q (q (q (q (q (w 0xd0e4dc821b0686 0x260c66581510941 0x23d652e8a1d0aaa 0x222c2e485d50686) (w 0x19c0358071123e 0xa2c5a88d4b0792 0x92434e832b0a2e 0x250c09281be9117)) (q (w 0x294c524888b1207 0x222e3cf87691906 0x365400f84c11ced 0x7b407681bd028a) (w 0x14bc36c86a105da 0x285452a85c902fe 0x237677388dc9663 0x312a598c6d71661))) (q (q (w 0x23dc3778abd0982 0x1e2c39c821f1b42 0x187c3a382bb1662 0x285452a8a4f0b92) (w 0x3b9c3a08d2e9663 0xa043cc4b3b91ba 0x2cec67983990ef2 0x15545988ee70f33)) (q (w 0x26c40a485c90f3e 0x2bd4277864e9663 0x35cc3f784051156 0x2cc410d891b1d2e) (w 0x1c6c1e483d30796 0x295450a897f13fa 0x1d1c54887a9149e 0x187c25185d50516)))) (q (q (q (w 0x2d34691471b8a2e 0x10a458b4b319a66 0x1a7459886750846 0x187c3a385170492) (w 0x6f468181448853 0xb8417681ed01da 0x33ca0a2c21b0dae 0x3b6c3c581451676)) (q (w 0x25e41e486d78436 0x1e5c48b821f11c6 0x10a44d28a0f13ee 0x14bc38d832b1612) (w 0x1ea40bf879f0aaa 0x52428b84a30b92 0x1d1c548814d02a6 0x1ee44fe471b8c3e))) (q (q (w 0x8825a6c93f162f 0x68656581a1080a 0x12cc0168d8703d9 0x5b436c8491097a) (w 0x3b6c36b814502e6 0x249c2e4852f0a62 0x2b1c13c80c6828b 0x87c6d088fb0dbe)) (q (w 0xf2c30f87470e72 0x14c410d81448a63 0xf4c1e581a111fe 0x8d42aa8b510792) (w 0x187c34e8b310656 0x229c2e585d50e8e 0x211a0a2cb4d0492 0x2e4c20383d31b3e))))) (q (q (q (q (w 0x14c630f8747004e 0x14c43dc81451245 0x2cc445385d50b96 0x1d1c30f82490d3a) (w 0x145c11a8b4d0656 0xe422f88c0828b 0xaa2096c12d0246 0x4b40d181f1013e)) (q (w 0xf2c0d0890d0116 0x169410c83c907a6 0x14bc0a2892d12de 0x2d4419585310b92) (w 0x1a7459885d50b96 0x92445387470c3e 0x1e7c28b8235169a 0x1ee44fb412d8e36))) (q (q (w 0x1c6c09681b4828b 0x1f0454e8bcc825b 0x1f2c43e887306be 0x145c29c8de30fb2) (w 0x68634e82490e8e 0x19ba0dac0711a95 0xd7e0a681530f66 0x10dc1688b7d0a75)) (q (w 0x1c6e3e0824c8cdf 0x15741a4888906be 0x17ac13b88b705ee 0x53456481a11132) (w 0x1d1c3b48bd702a6 0x1a743378a411416 0x68628b8a450656 0x1f6455e8bf50739)))) (q (q (q (w 0x18a43a385170a72 0x29ec69642778c4e 0x9dc2d48895119a 0x6843b486290c4e) (w 0x9241958a411416 0x3b420d0ca450d3a 0x1b5449b42778f66 0x4b451f81a105ef)) (q (w 0x4b63cf81c71116 0x33e38380cf1491 0x10a449087b9129d 0x686603896112b6) (w 0x291451f867f12b1 0x145c09680cf0342 0x33e2d8879f02ae 0x3b52096c1151205))) (q (q (w 0x356444241a1962e 0x266c61e85610dc2 0x8d428b800301c2 0x172c30f8747022a) (w 0x204c44089cc8007 0x206c5c389cc86bf 0x8821cec8fd11f2 0x1cac1ce87930dc6)) (q (w 0x241c33e83d30796 0x14c4001835f14f6 0x145c29a85d50b96 0x1a741248b310656) (w 0x45411a861f0e8e 0x42408d851700a2 0x1b52001c747022a 0x6840018ed30f3e)))))))) (q (q (q (q (q (q (q (w 0x51476c40038f3e 0x55c067812d0006 0x1c6c71940038b62 0x1b8432780c71156) (w 0x2b243d9899b187a 0x54c28b828b0946 0x1463a38a91029a 0x107c210840104f1)) (q (w 0x21f455e88511142 0x145c02884370a76 0x1b5c54e821e80a3 0xcbc3278909113e) (w 0x52438080510dfe 0x128c548896b0b92 0x14bc0bf87a90cea 0x26fc4c389cb0a2e))) (q (q (w 0x155441989c9139e 0x271c603894b0e8e 0x1ee449440cf93a6 0x26f2067c9bd019e) (w 0x4540a2c9290f72 0x16c43cf8003019e 0xbc457a400382ae 0x297c067c2cb0982)) (q (w 0x1e343b087630da6 0xf241e983cb0f12 0x26e450e8a5d11c6 0x39442442798cda) (w 0xd7e47184210846 0x145c0a9814d04f1 0x1e241fd8c9684f3 0x1f9c1e48b0b157a)))) (q (q (q (w 0x2a440c48aed0e52 0x175428b8cc104f2 0x145c14584a30b92 0x22846948c46873b) (w 0x2af40a9814d0fde 0x145c29c8cbd10fa 0xbc43b181fa87f7 0xf2476887890f1a)) (q (w 0x3304414827915da 0x29741fd85c90baa 0xa2c19589b9143a 0xcac1ce861d0a2e) (w 0x55c55b8a631bbe 0x1f9c74b41fb8006 0x86c1a3891f0992 0x15546de89ad0fe2))) (q (q (w 0x2874524866d0a2e 0x54c0a489b91dce 0x130c42b4279829a 0x233c53e8b7f0e0a) (w 0x12843f5800100d6 0x36f413c86df0312 0xa2c52e8a1d0cda 0x145c52483ed12ca)) (q (w 0x54c0a6835e84f3 0x1acc3698278873b 0x1724500832b0f16 0x292428b84a30baa) (w 0x145c1ce8aec84f3 0x2dfc2298856873b 0x544000806b14fa 0x297450e898311ea))))) (q (q (q (q (w 0x6221f6c5170516 0x266c3f78d291592 0x26a429d84c110fa 0x1a143438433087e) (w 0x9e439c87610ef2 0x145c25185d507da 0xe741e48a5d143a 0x320c195879f1492)) (q (w 0xfca13cc66d0ed2 0xfb63c586d31dce 0x233c20f82ff0e09 0x14ec43e887910a2) (w 0x1ce43bc86850866 0x209c4c282f107da 0x266c2e485d50c8e 0x187466583fb12ca))) (q (q (w 0xf4c1e5827907aa 0xa2c500839d0792 0x292433685170aaa 0x297450e89b90f3e) (w 0x240c3b48c830656 0x7ee001815703f6 0x1e0c1f8866b16bd 0x274c09681fa84f3)) (q (w 0xf2410f8788825b 0x207c7598bb883f7 0xc6419088811142 0x1e5c0fd839d1572) (w 0x17241458a55142a 0x54c28b84a30baa 0x187c3a38a91029a 0xfc63cb821e83f7)))) (q (q (q (w 0x145c2128de11089 0xf241f8878887e7 0x54c0a6832b073a 0x128c54881fb0b92) (w 0xfcc30f87470a2e 0x1b4c067893c83f7 0x1e243c687610ec6 0x17242ea85cb1982)) (q (w 0x64c214c9271276 0x145c1e483d30796 0x1e9a250c3f30c3e 0x145c1af8531809e) (w 0x16c63d2856086bf 0x1d1c336851706be 0xd7e250832b0c3e 0x12841af834b16c9))) (q (q (w 0x33dc6ee832b0f72 0x3b0a0fdc66d03f6 0x1d843b186d3019e 0xf4c1e587890f1a) (w 0x33e4c389cb0792 0x106c32784011bdd 0xc7c19388491142 0x3304067839d1572)) (q (w 0x17242ea8153029a 0x145c2518a910516 0xfcc30f87470cda 0x7ec4e788ad1396) (w 0x7ee4be8a44819f 0x107c1afcd291875 0x12863f788510656 0x17ae5208a0b10fa)))))) (q (q (q (q (q (w 0x10cc00f8d610f11 0x14e429d86c50b92 0xf2433685170bd6 0x1ac1b746479416) (w 0x25f4323436f82a6 0x3172323c74706de 0xf4c3238675829a 0x19ac24146478e8e)) (q (w 0x14ec3628433003e 0x101438688391656 0x290455c88490832 0xcac33685171416) (w 0xd2c0a681688e03 0x19b41b786470e02 0x25f45208a0b0e8e 0x191e1e985ea82d3))) (q (q (w 0x2fd4323814d1691 0x145c1ea8c19157a 0x290450587470ed2 0x5a41ce86270c52) (w 0x19b40fd832b12fa 0x4b406787e9019e 0x33c44981570006 0x33e096800302ae)) (q (w 0x353a0b4c11519ed 0x3843d985611c66 0x42408d87470a2e 0x7ee30f8115046a) (w 0x10c5dc887f051d 0x35ac026c04f009a 0x3704214862303f6 0x1d1c28b87b91276)))) (q (q (q (w 0xcac30f8115046a 0xf2c1e983630792 0x23841b244299bba 0x21443e088fb0832) (w 0xabc121888917b2 0x1ecc0fd85611086 0x46c3a3851701c2 0x187c08a82350212)) (q (w 0x14c42d84647804e 0x1ee449d8dc10c8e 0x187c08a87470a2e 0x205c49645b18656) (w 0x5a421485b1022a 0x4543f48115028a 0x4b40018157019e 0x22ac3978d3a819f))) (q (q (w 0x34a43f387ef0992 0xbc440f8ed10f66 0xf241e983f107da 0x17542e48a551362) (w 0x5a633687970946 0x21243f3835f0835 0x5a41ce8ab90642 0x3a4145897f029a)) (q (w 0x1ee449f87a906de 0x187c3a3866d0a2e 0x301c4b08a5507e6 0x8145dc40e993fa) (w 0x34cc25088891156 0x17540a683d30f2e 0xdbc1458a91073a 0x187c3a385170946))))) (q (q (q (q (w 0x31a0b4c32b07e6 0x38c2102cdc10c3e 0x22f461e88a50646 0x209c5cb828b0326) (w 0x1da428b84050f62 0xf2c1e983f30c3e 0x1014594870c8647 0x5a449d832b040a)) (q (w 0x134a1afc3f30cda 0x22245ec87c111f6 0xc8c1af85310ac2 0x1ee449d8dc1040a) (w 0xcac30f87470a2e 0x81633680e902d2 0xaa41afca371b79 0xaa4311896e8553))) (q (q (w 0x19ac6de80330dbe 0x1554565890d044a 0x896195861f0f3e 0x209c370899b0325) (w 0xf2c11284050646 0x19b428b83c907a6 0x27e419583f30c3e 0x8921f6cc07129e)) (q (w 0x22c23e422584f2 0x30c42288433121a 0x2cac5638bb90a76 0x145c41888391506) (w 0x39447b42798c3e 0x20fc370843b11c2 0x1f0c57a800110b2 0x3aac1b382471c66)))) (q (q (q (w 0x229c2ea85cb04f2 0x9c1128401080a 0x27e44a785a507da 0x301c30f8205125a) (w 0x19b4074816907e6 0x63c415853a81d3 0x2a4428b87e510e6 0x19941e98c0882d3)) (q (w 0x81654e87471b3e 0xf4c20a82210645 0x886202840107e6 0x2284112c8271701) (w 0x8841ce8ab9064e 0x5a41028401080a 0x2a442ea8153029a 0x1d1c28b84a30516))) (q (q (w 0x5140b4c3f30c3e 0x19b407489cb139e 0x10cc00f848281d3 0x145c2f5853b0d8a) (w 0x271c1b78a0b0cda 0x1d1c33a42058e8e 0xf4c33582048443 0xdbc11087010442)) (q (w 0x271c3a387b9126e 0x534250420593ea 0x30645a4887d02a6 0x1da428b83d507a6) (w 0x19b43dc8937073a 0x27d41958a411416 0x271c10286290c4e 0x3a63cf80e9148a))))))) (q (q (q (q (q (q (w 0x3146a984050449 0x2a0c5ec889f11f6 0x188c0fd804d0ac2 0x37041b183d30796) (w 0x145c3dc85b11276 0x187c08a82350e8e 0xcc154404d8656 0x253c3cf890112de)) (q (w 0x1b7c31141fb8cd6 0x15546de81fb040b 0x4641e48ec70656 0x3120fdc61f1596) (w 0x2a745dc8a71140a 0x7ec20c88471506 0x42408d87470a2e 0xcac30f8115046a))) (q (q (w 0x1e0c34241fb809a 0x19ac1548033088e 0x24b44a7896f0432 0x1e7c2aa81fb1382) (w 0x5140268119022a 0xce07481150342 0x3a401986d51da5 0xc09680cf0f3e)) (q (w 0x205c495400382ae 0x193c5648e3a8067 0x2b1c0c48d290c96 0x136425884f18da) (w 0x632067c97d13bd 0xc4f540e980d6 0x1ef4370899a825b 0x64c33785c91592)))) (q (q (q (w 0x1d1c54885170d3a 0x187c02684210792 0x86c4d641a18656 0x17643c6894d0da6) (w 0x15546de81930b92 0x187c322898b0a2e 0x10841e481a113c2 0x1344b6890b0292)) (q (w 0x27543d48b091522 0x1d1c19589d713c6 0x686019861f13ce 0x38cc1698273051d) (w 0x10843d98405101e 0x20640a98181083e 0x41408983b3109e 0x187c19587691c96))) (q (q (w 0x278c0d0803303f7 0x4b406789e713ae 0xce00189bb02ae 0xf8c10d82cd0f31) (w 0x1da42e485d9129a 0xf244ef89e31316 0x187c28b85550326 0x10144f5879f13be)) (q (w 0x107c21083fd0802 0x1344b6890b0292 0x27543d48b091522 0x279c19589d713c6) (w 0x1d1c3cf89df0c3e 0x2db40df404d93d6 0x13602680cf9256 0x278c02681fb019d))))) (q (q (q (q (w 0x1e7c4ef89e713ae 0xc4dd803313d6 0xa04207400382ae 0xb2c1aa8b528067) (w 0xc7c768404d9dce 0x4b62c0898c819f 0x55e201880d07fd 0x182c28480a3097d)) (q (w 0x55a0d0c6d1087e 0x323414b83d3008a 0x214440d8421083e 0x55e34e82490656) (w 0x14b2110c78f1811 0x1062123c0fb0b86 0x91c1e342798442 0x18ba154c35517a2))) (q (q (w 0xe6c77c43238b16 0xe763a38d5286c7 0x285a1f6c08d1db9 0x108c4d743f1884e) (w 0x47611a811c87e7 0x3a2a201c425116d 0x454070440f884a 0xfd61bd83f481c3)) (q (w 0x2dd21e1cd8d0785 0x108c42b44298bca 0x10ee21288528847 0x2242068c57901a1) (w 0x1a8c35644a18d46 0x134e1bd8cc68947 0xa2a298c57b1521 0x1cf46a6428b8a3a)))) (q (q (q (w 0xb1e1bd82c68b03 0x3ab21bdc57f0749 0x34cc07343a5884a 0x16a666d85a881cf) (w 0x2be22d8c7471b3d 0x9d436c45c387de 0xb2c2a684b708ea 0xb9c1348d8d06a2)) (q (w 0x15443418ddb001a 0xde439e878b0e86 0xfbc09d837f0c12 0xd463cf8b8c84d3) (w 0x103a14fc9a3053d 0x15e4145437f808e 0xe9669983a48517 0x104a207cda914c5))) (q (q (w 0xa142ff839502e6 0x28446b6889d0576 0xfbc2e18bf3069e 0x36ec44e45eb873e) (w 0xe7c5f985c30bd6 0xfec0c945eb869e 0x2fb44a18a490bb2 0x287452e8965037e)) (q (w 0xe7c20785eb0a2e 0xfee500800313a6 0x21d432784c30805 0x1fbc5c38ac71a52) (w 0x187c47e88f911f6 0x17243e88d6c8bd7 0x160436f81931b7a 0x2e8462b85eb018a)))))) (q (q (q (q (q (w 0x29ac1ca83fd0476 0x14c40a4814d1956 0xe7c3a3851706de 0x2e6a2c0c61f069e) (w 0xa142ff839502e6 0xfbc5908d6d1dde 0xd3c1cf80d11242 0x3c424a462f8f72)) (q (w 0xb2c5e1876317a2 0x2e9c11d82671a4a 0x32a425786ef1b72 0x18bc3358dbd1d3a) (w 0xe7c6d4834f0b02 0x32d4426841e84cf 0xe541fe826f0522 0x2f0c1208f0114d6))) (q (q (w 0x1a746668ba118ae 0x29144bb8a3f0656 0xd3c54c879f1342 0x23722c0c39f1b52) (w 0x26844bb82631e02 0x19ac54c8e9d0f3e 0x99c1cf87a90b02 0x160455787508b03)) (q (w 0xc1cf83fb04ce 0x30f463f864e84cf 0xcac34e866f1592 0x1e743c589fd0d66) (w 0x253c2e48abf07de 0x145c06881930516 0x187c29889f913da 0x2c243dd45818e8e)))) (q (q (q (w 0x253c3ce89fd06be 0x27dc0c985d9157e 0x5342f5821f0b02 0xdbc298896f0292) (w 0x27d4496861f02be 0x145c2aa8e9b0f5e 0xc24165415f8e8e 0x13fc74e87210e32)) (q (w 0x99c0af43098e72 0x36da0afc3fb0006 0xe54068894b050a 0x187c298814909a6) (w 0xe7c1a78b05138e 0x57c0a289bd0e8e 0x1d420a2c3fb0006 0xd3c5a9415f873e))) (q (q (w 0xd7e1d08a0084cf 0xff457a831f083d 0xd1c54b83910c3a 0x19cc1b58c970796) (w 0x32f42ea828b049a 0x213c3f28a831616 0x1f9c55e853b0fda 0x32821b7c5170312)) (q (w 0xdbc52981070cd6 0x1fc13e81491286 0x280452486610b4a 0x1d4450e8a5d13d6) (w 0x36a43a6840f1372 0x1914443407f86be 0x1fe0a2807f0f3e 0x63c3c9872f01c5))))) (q (q (q (q (w 0x227c3f787c1153a 0x1bfc37d864f1156 0x5a4028832f064e 0x187c2988153029a) (w 0x1d8c0d440518e8e 0x38e1f487890f1a 0x1444fe879d0715 0x20c4f68c07129e)) (q (w 0x2a4717405193f2 0x24b44ea805113ea 0x26aa0b4c3ab0742 0x187c02885311946) (w 0x1bb473640518e8e 0xe441aa8a8f0596 0x399430182551dce 0x268413e8d351e02))) (q (q (w 0x27d44bb8ca30353 0x1d4a028c7a900a2 0xd7e322879f1a0a 0xb2c06283551965) (w 0x193c19c83330df2 0x23444f88fb0556 0x29c44858a8317b2 0x9f469a8149016a)) (q (w 0x10430f898b0e8e 0x328c05ac9e713c6 0xd7c02889df13aa 0x55447f405182d2) (w 0xec44f80371862 0x29c44638a831cca 0x34d40a4816d02e6 0x24fc30f874704fa)))) (q (q (q (w 0x34140aacca30ada 0x23e45c388748667 0x23423d80c508a2 0x10cc47f84eb0df2) (w 0x227c29d8c311b4a 0xf4c2ea85b110e6 0x9c203828b0326 0x24fc04183331246)) (q (w 0x145c2b6893b1242 0x328c603861f046a 0x24b2199c05102d2 0x1440b48333037e) (w 0xce62d28c128667 0x144156833311ad 0x1fc0a2816906be 0x1fe74d89de80a3))) (q (q (w 0x170c3ea838d02f5 0x393a0b4cd3517e6 0x332c0338ee704a6 0x25942ec819317d6) (w 0x34d41c8814902d2 0x30c1a7866d04fa 0x26e46d48a011492 0x145c2aa852f0ed2)) (q (w 0x30e0bf83a706be 0x25841f78ee502d1 0xe440a48d6b0bb2 0x26c41a7827d1a6a) (w 0x15542978da913fa 0x187c3a383a70a2e 0x31437c804084a7 0x227c47d864f1a66))))))))) (q (q (q (q (q (q (q (q (w 0xff45388a8317b2 0x9f469a83910292 0x187c3a3835d069e 0x1f4151838c8083) (w 0xfbc2e18a6d1182 0xccc068894e8667 0x384c1d3852f0082 0x1e0c23a868c86df)) (q (w 0x96e77282a304b6 0x94e0bf836f04a5 0xb1c0e582f10361 0x22242f180eb1002) (w 0xe345388dcf02f6 0x5241c8862b080e 0x9f44bb8bb112b2 0x96c0d485ad0cc2))) (q (q (w 0x328c1a78c1312d2 0x282c17d8a411342 0x30c3a3825313ea 0xd7c2aa852f02fe) (w 0x5a41c840c3874e 0x96c068892104fa 0x249c1a78d051826 0x14bc3b4892d0096)) (q (w 0x22342b683a70aaa 0xe9c1af80c3055a 0x27d2025c14500a2 0x15e449b85770c5a) (w 0x1e7c5bd40518af6 0x24da025c04b00a2 0x1462bd85791d36 0x11fc34c84db0ddd)))) (q (q (q (w 0x117c13f8065017a 0x30e03d847e817b 0x107a0a2c6e10805 0x321c62441699c66) (w 0x2c2c1bb41a99dce 0x55c42488fd0363 0x924203832b083e 0x33c418182868397)) (q (w 0x2a740d842538996 0x106a0d8c8471092 0xecc4a542218442 0x43c4b0895112ba) (w 0x3fc59087691dee 0x24843a381a684b7 0x2c8428b825b1286 0x2c840a48f2b01fe))) (q (q (w 0x19041cf8cc71b52 0xc1ae804b01fe 0x341298012834f 0x94c02b847a84b7) (w 0x96c22784590996 0x36045808ef509fe 0xc22129c79d0a5e 0x3bd462186c71ace)) (q (w 0xfbc6c08b0104a6 0xd745b6879d16c2 0x27f2129cda9131e 0x28044fc89bd03f6) (w 0x15dc12981fb93da 0xc0d380a9125a 0x24da129c04b0aee 0x7ea12dc57b0af2))))) (q (q (q (q (w 0x27d412d892d1c7a 0x96c0258253034e 0xa0fdc7b9034f 0x27d2001c1a70f5e) (w 0xe0fd80030af2 0xc641908eb107c5 0xa3a0d3c41f0836 0xe643d9826f1aae)) (q (w 0x7ee0a4818102a6 0x253a001ce9b0005 0x330a129c9d50232 0x156c02542a382a2) (w 0x4544f542ad8006 0xa163c04b1286 0x45405a42f18ab6 0xc76383a102aa))) (q (q (w 0xab4025879d1dae 0x5560258ed3058e 0x27ac60583a10169 0x2e1205ac2ad0f3a) (w 0xab61c882ab06aa 0x101c37f86f9018d 0x328c76a8943025a 0x20c084811b1d8e)) (q (w 0xc11a893b1256 0x3b4c0aa8ec90c42 0x2d476940838096 0x12c04181150006) (w 0x20c3cf82f08107 0xc2b680510096 0x250c77b8a0080a3 0x24fc5908c908107)))) (q (q (q (w 0x3caa05ac0ff13fa 0x3fc1d38b210082 0x10600180510096 0x2d402083331dd9) (w 0x12c29780831c26 0x1060018051074e 0x2c1402087af00a1 0x2fc0018051074e)) (q (w 0xe0018051074e 0x38a2020cba10785 0x19ac73c404b89fa 0x20e260840280a3) (w 0x1b7c1cc83fd0189 0x52434b86990e82 0x2a745dc856108a2 0x3c2205ac61f1506))) (q (q (w 0x320c579412d8622 0x18245144155945e 0xb1e3bf8b0d0bee 0x18243678cf312e5) (w 0x1e74178c77f0f0e 0xbec6b783e885f7 0x2ee40a4815108a2 0x187c3a380030ac2)) (q (w 0xcce01089548613 0x382a1afc0211445 0x276c4e188ab0492 0x1724304864b144a) (w 0x370c27d864e86df 0x1fb45638d3b1d2e 0xda44188839153a 0x289451389c30492)))))) (q (q (q (q (q (w 0xdde3a58aab0b32 0x1d046b5814905f5 0x1dfc17485c90e72 0x55430f8747058e) (w 0xb1e3b480030de2 0xbee20d8cf50311 0x1d0405a88470fca 0xf241f48d5b0502)) (q (w 0x1bc40aa8747058e 0xd7a163c7690006 0x84447435f9d36 0xe2e00c8011002a) (w 0x2a4a1c6caad1c79 0x13ea1d9cee102a2 0x370c3278ce90986 0x1fb45638bb91d2e))) (q (q (w 0xdac41888391506 0x280c51389c30492 0x2aac2cc83d5144a 0xb1c199861f0e96) (w 0x187c1c687470766 0xc378838b02aa 0x14741bb42c78ed2 0xb1c39a872d084e)) (q (w 0x5543a3838d0c3e 0xd7c3b480030de2 0x2dda0aac79d0006 0x34cc53b87931a76) (w 0x1cb445588fd1b86 0x29ec0d942c7884e 0x36a20d9c2491616 0x20a0aac155075a)))) (q (q (q (w 0xdbc3f08a290696 0x276c2e485f70c16 0x22ca041c61f0006 0x1cf43b18da10066) (w 0xcce32286d70e72 0x5241afca930311 0x1d1c2aa80830666 0x20e0018a2f0c3e)) (q (w 0x1ed441c8c3d1755 0x1cd428e851f06d2 0x24444aa89730106 0x72c033806b00de) (w 0x6d41e483d50c3e 0xcac5a88a2f1a96 0x270c51582490d3a 0x28945018a2713b6))) (q (q (w 0x295a041c1550006 0x55c3f388891616 0x332c4c18ee102a2 0x247c4b286090686) (w 0x6d41e483d500ce 0xcac5a882491a96 0x298c5298a5d0d3a 0x6c420f41578aaa)) (q (w 0x5345e583688363 0x34ec07343338696 0x3aac1b4872f0687 0x1fbc5858a9d1156) (w 0xdbe12487e70fca 0xf4c6ab8e330361 0x32b21bbc2490796 0xdac2008b0b1aae))))) (q (q (q (q (w 0x1bc3d983770442 0x29541b7818f1ca2 0xccc30f8747142a 0xf542f6436f8492) (w 0x109c242848b17de 0x1bc43287b3084a 0x2cc46a5837700d6 0xdbc34e832b16a2)) (q (w 0xc3b482490666 0x3aaa1b7c61f0e8e 0x10147198ed11652 0x187c19981b10f66) (w 0x20921bbc06f00d6 0xd7a1c5ce3308aa 0x9e21afc51f029a 0x1ecc719838b0796))) (q (q (w 0x1ac03783770486 0x1d1c30f835f0656 0x2d4142886c84f3 0x1ac42d581290272) (w 0x256c413821b091a 0x25e42e484ed0f16 0xf241e583d5080a 0x2e4c3258dc30c9e)) (q (w 0x3aac10f8421083e 0x2c2c54e884f1156 0x1f9c3f287ed0fde 0x292c507861f0e8e) (w 0xe2a1bbca4f0656 0x63a1c6c3cb07a6 0x2c2448b837704f2 0xdbc5078a4b149e)))) (q (q (q (w 0x2aa20abc1570c3e 0xa1443581290a4a 0x1a5a1bbcdb30732 0xe046d082bb095e) (w 0x36cc1bb87411676 0xff4203896b0436 0x8c03681b11212 0x20cc4e98645003e)) (q (w 0x11c2b281888047 0x8c3d943c382a6 0x274c4e589bf071a 0xf544a589cf1066) (w 0x22cc74686988047 0x23e42068383170e 0xd1c332803306ee 0xf8e2aa883313a6))) (q (q (w 0x2b1c5dc8dc30749 0x20c441c8a83153a 0x155441983e30dd6 0xe9600f89d30e8e) (w 0x1cd453b88f30dd5 0x25ac6d983a487c7 0x1ecc00f83e30766 0x105476888271212)) (q (w 0x252c011831f065e 0x26fc1e583d307aa 0x1d1c1af89cf1396 0x20cc1e1806713a6) (w 0x93c4a440238aaa 0x2bd21d2c24d06d6 0x13b437e8327073a 0x21246e1864f0842))))))) (q (q (q (q (q (q (w 0x20e45858a9d158e 0x100420283a51062 0x26fc1e180230442 0x155441989d31396) (w 0x16ac2ae4023939e 0x217c4148e890767 0xe36067838c8787 0xf0c2d581530ac1)) (q (w 0x38cc11043c39052 0x193c27683c3071a 0x22ac126864b1b86 0x1f943f78b0b1506) (w 0x1d1c011818f0fce 0x27244e98833139e 0xfac0ab89bf1396 0x2c2c67240238aaa))) (q (q (w 0x107c17c8be8849b 0x211c0a28afc87c7 0x187c3a3841f018e 0xa041c38c7c87f7) (w 0x1cc433480b51b42 0x34ac33d440d8e8e 0x86c53d8791081a 0x253440988111036)) (q (w 0x1ae41ec82450522 0x38cc4b68273059a 0x21541fd8407080a 0x1bc3d98ca7101e) (w 0x1a744eb89e300d6 0xa464f589e70656 0x370c1c584ed0785 0x87c7588ae90c96)))) (q (q (q (w 0x2a0c54e88cf1156 0x1f943f587ef048a 0xf24148818f1a96 0x1a744eb89e30006) (w 0x242c3a3835f0656 0x279c4f5861f1612 0x30f420183b28523 0xb443278ac909da)) (q (w 0x54c5418ba5158e 0x1aac423884b109e 0xd7c148842115da 0xcac4f587470c3e) (w 0x27844eb83eb0d3a 0x8c4f389bb13c6 0x223a011c1550106 0x544c3898b02ae))) (q (q (w 0xc01180190022 0x3a6c522401182aa 0x212435b824c802b 0x189c314841f091a) (w 0x1ecc3da838d1c66 0xcac5208a0b1492 0x8e5a883d30d3a 0x352c035806f1d36)) (q (w 0xcac124869d0666 0x55e74d8a3e8107 0xa4634e824d1769 0x55a1d9ce9b1445) (w 0x291200ac0150106 0x28fa041ca2b0012 0x271a0abca250012 0x277a206c9c30012))))) (q (q (q (q (w 0x103400a89db0012 0x460aa80030022 0x238200ac04504e5 0x2a743c883690dea) (w 0x204440d8b0b049a 0x9ce124869d1026 0x10366468015052d 0x1f0c420880b04e6)) (q (w 0xf4c0d884050572 0x1a745a881cb0796 0x520e5c32b0492 0x72a00ac7c31016) (w 0x72e49d89430c3e 0x24cc0e58009126d 0xbe400a41cb8006 0x107c00ac3cb07a6))) (q (q (w 0x24fa139c32b16a2 0x24ac49489390396 0x2802008c1550022 0xeb41a889f506de) (w 0x27dc4ea892d13e2 0xc0aa8011137a 0x21241398c8c8023 0xda441b8b0b196a)) (q (w 0x1ac03780230696 0x372a011ca410492 0x1ccc3c5867d0e76 0x29ec12683690d66) (w 0x8c14b88131616 0xf241ea89590c12 0x1a74124832b16a2 0x55c3a5879f0766)))) (q (q (q (w 0x15dc2be8e3d0106 0x271a011c0110006 0x8c03f40839d36 0x8e008857d0106) (w 0x2a74359821f0f15 0x10344098811049a 0x24843e186091016 0xf2c1e983d5080a)) (q (w 0x24ec5a881b10792 0x187c34e832b0492 0xc49989430e8e 0x20e2bb8e3d127e) (w 0x204c6468273052d 0x1e7c2fd81b31092 0xcac34e8083126e 0x24cc71e8249127e))) (q (q (w 0x24ac49489391276 0xc00885770046 0x1e0401b86128023 0x2bcc342848305ce) (w 0x892011c443172a 0x2a744558eab073a 0x1f9c3f287ef1616 0x31c0c78401080a)) (q (w 0xcac517861f04f2 0x8c5018a271456 0x1b7c335800313b2 0x8c1d940839b7a) (w 0xc04181558cd6 0x15f40aa40838022 0x20e00880030106 0x6c62f986051d85)))))) (q (q (q (q (q (w 0xc04180231385 0x276a041c0110cd6 0x19ac00180830046 0x8c49940838022) (w 0xc008866b0106 0x20e0948a7e8023 0x117c0b980791d5d 0x299c0c441b3850a)) (q (w 0x72e31081510c9e 0x7d4112c0370aa5 0x8ec1ca4273889a 0x1334201423d847a) (w 0x106c067841e84f3 0x19ac5ca40cf9c66 0x85426b80da86a3 0xf0c768436f8176))) (q (q (w 0x370c32783670dc6 0x2a5c4c48cdd0c96 0x2a0c54e80b51156 0x1f9c3f287ef1616) (w 0x1d1c30f81490312 0x15f45158a2f1a6a 0x289c5118ca30742 0x103613e80031406)) (q (w 0x103215cc2b90815 0xb2a205c011022e 0x2aac609440d860a 0x102e00880030816) (w 0x2a0c54e86df1311 0x193c228889f0d32 0x27c2207c61f11d2 0xe9220ac00315e6)))) (q (q (q (w 0x1f041ea8421063e 0x20c455894f10a2 0x13ac4fb88c10c9e 0x11f423f8351088a) (w 0x9fc01e829d0532 0xfac2cc89f913da 0xc9c04b82da88ab 0x10047198abb0946)) (q (w 0x93c110836b080a 0x20a44a787b5071a 0x23042d38083091a 0x10f42228ef513ee) (w 0x11fc24084590886 0x13b4486808d017a 0x370c3278c3109d6 0x27f450089f913da))) (q (q (w 0x20c00f88c0812f 0xf541c6894f0f66 0xdaa127c9f913da 0x2f41278421054e) (w 0x1fbc3e0818f00ce 0x115404b88ab10a2 0x5440a9896f0b32 0x27f400189f10292)) (q (w 0x280430f874706be 0xb4c1c540978afa 0x1bf41e183670762 0x192c2668a7706d2) (w 0x2a5c2af8dc30c9e 0x2a7445589890ac2 0x1f943f78b0b1506 0x187c04b81890fce))))) (q (q (q (q (w 0x1e7450089fd0e8e 0x27e44fa857d082a 0x4420589ed13aa 0x3c5c00489f0812f) (w 0x25e0088003012e 0x18242f986051dd1 0x93e1938e32817b 0xa9e1ea8e5f05f5)) (q (w 0x7d6335825d03e9 0x1b7c34c8a8f1175 0x1cb453b879307fa 0x2a74541861f016a) (w 0x10c42168ac2816b 0x3b9c12a8e4e85a7 0x5cc0b682d3070a 0x4b6096810684ab))) (q (q (w 0x108216dced10749 0x3b42127c41b049e 0x33e067824f055e 0x2ab460942af8f66) (w 0xc0088097125a 0x25e09488d88023 0x388214dc1290535 0x6c21542fb8b2a)) (q (w 0x1134224849b002e 0xe3614080e2870b 0x40c088806b055d 0x1d1c13e80b48763) (w 0x33c791818c8787 0x44442387e50762 0x8ec1c6440b8206 0x4440a982ae871b)))) (q (q (q (w 0x1841cb42af8206 0x1056023840280c3 0x157c4c4806b04f1 0x54c0744455831a) (w 0x253c1e1895881d3 0x2408b89f4890b 0x158428a87368917 0x1d1c245861f0947)) (q (w 0x234117448b9506 0x2434275821b1dc6 0x213c5638c310c9e 0x27f44b782af0c3e) (w 0x27b44c789f913ea 0x122c0a481510112 0x2408680ff090a 0x20c48785528917))) (q (q (w 0xfc2cc84db960e 0x253c4fe80cf0f66 0x45c4f6898f13f2 0x43407f848b108e) (w 0x122e00881030222 0x2564242861f17c9 0x122a242c5c90c12 0x43400484850042)) (q (w 0xc5c58144858022 0x19c48882ab055a 0x1f9444f818d1862 0x2d40a4861f108e) (w 0x9f404486671446 0x266468283a11e2e 0xc3b4848513e2 0x1e7c4fa42ad8e8e)))))))) (q (q (q (q (w 0x15dc2be8c130e96 0x366c14b42ad855a 0x1fb465a884f090b 0x100a245c18d0fd6) (w 0x11142b188d1007e 0x2c1c04185530a2a 0x18243a386290b32 0x40c004810d12b2)) (q (w 0x1d1c25180ff0222 0x2408689590c12 0x218a251ca8301fe 0x5560aa81570d3a) (w 0x604157884b174a 0x290450580110006 0x5520abc9c70656 0x128c42388110762))) (q (q (w 0x29144e3832b02ae 0xc0048a0b1482 0x55601082ad0022 0xb1c1d8832b0915) (w 0x11543f687ef109e 0x2a7469981030222 0x158428e855f084a 0x55e541861f0e8e)) (q (w 0x252c4b0895b0d3a 0x1b7c6de8599160e 0x3fc2b089890a2a 0x2a0c30f810d0e8e) (w 0x18246f242c7953a 0xdde4a5896b06ee 0xec621284271771 0x38cc5d2824303f5)))) (q (q (q (w 0xabc1fd884b0802 0x54c08887b30656 0x3a0c26d41fb8206 0x7ec08680ff12c2) (w 0x8ec14283770762 0xfac05a83810706 0x34cc16381510b32 0x1d1c07f8a83153a)) (q (w 0x10b20fdc61f021a 0x10f429285230936 0x153422c845f088a 0xb1e2cc847f0902) (w 0x1a5c622823b085d 0xc4236873f0a4a 0x1664163854d0aa6 0x193c2e484eb058f))) (q (q (w 0x7ec44f83778c96 0xfaa0fdc61f01fe 0xab400881fb075a 0xeca0aac02102aa) (w 0x1be46c741fb8006 0x4440ab84551312 0x2a74541861f0206 0x2e94121828e82af)) (q (w 0x1ecc1fd884b1c66 0x55c0a98181055e 0x7ec20580b504de 0x40c08887470656) (w 0x270c5138a0313e2 0xabc0031456 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,8412530502476195242009),(4,16980386005),(5,207993875794555024665588318212),(8,1139509671972495380),(9,119860593524869),(10,3910993503941611020297),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,16980517077),(17,9335083949870810562728),(19,572010483016966175),(25,824256600089026710),(28,8412688191692588884104),(30,13356032097),(32,76471347307691621823561876),(36,18611342099260499994968268333337944110),(37,8302025743848468381855),(38,6752292051881731285145),(40,1062975418825867432),(41,84929621543246900267909127),(46,113260906021007),(48,7342659926432953974919),(52,10330573011789929390087),(57,119302783664152),(58,19948751844240868136501252),(63,139100301295668),(65,1139529467276009619),(68,12282306710),(73,132506520756388),(74,1013431426018943123),(75,64381941429492603098791988),(78,34155401301299969946427400),(82,828757450534731909),(84,14564114528),(87,108313439240333),(88,14295441460),(89,100616656666647),(90,1022593786930862530853362925655),(94,1139532216055480348),(95,1507417),(96,7969952822025031950483),(97,972891882010124423),(98,1720444884026638398),(99,572017632124321840),(103,14906410433264648798261),(104,4685909891720541347860),(111,1135039062862299332),(112,3136185199805092503558),(113,77380587593326032367927453),(114,126033763704625420093005844),(115,945824577910340334819348168748),(116,10330573045876064985095),(124,623990091857092150154440712347),(131,130857253134505),(139,14295687337),(142,15717068780757343856017412),(143,14429905065),(146,12416393342),(150,1080989817469591721),(160,285878856063415881105256412153763057070277817889226783),(161,954862087519273109),(162,38387564236863727164506116),(163,14093884498193632993367),(170,5131977046587878454118019194331161),(171,42041703669940197108779055925988368405),(172,981897982156111924),(173,25994340227052891329839108),(175,14497013941),(178,472931481980879768735829368852),(180,14906410433264178561068),(193,125356607307800),(200,15369273413),(201,29319919527920164816961556),(203,1135011022027194523),(208,1139536613564719249),(210,1139536614974136489),(211,520004628351198433267680282335269339078684),(212,4503148070054836992469201363058833),(213,76169374120719644240347284),(214,72543814322644249809649800),(215,9482711940157450535048),(216,9335047913926496157736),(217,100615985438855),(218,257518126310462717474587705361),(223,1507481),(224,8191196642473344655502),(226,1711489362825265260),(228,130856313856183),(229,29319698144468880494632980),(230,972894631594008597),(233,14429659283),(238,62870636581021727692275848),(239,972891882479747205),(250,125908376952965),(251,124259243835560),(253,139102448779351),(254,8412679160296561352741),(256,67405731857672160349945996),(257,1085468676608802961),(258,1076430136439865375),(259,72844532914822791717707926),(260,131957436063918),(271,14094442945647475433566),(272,4685896367176086364180),(274,8117540287062857785477),(279,62870599741582824055120008),(280,118211594100886),(281,16912687228),(282,548888),(283,119311306506264),(286,101167352012950),(291,117661972979867),(294,126034501659974902867107860),(295,14906410433264648798268),(296,38386973855493776128589844),(297,819754098697609237),(298,57732960156126928927121544),(301,1008889885388103765),(305,125909249466501),(306,810742502202318980),(307,855784546662342809),(308,1139527816062607517),(309,1026919682362613892),(310,1026919682631049348),(313,8449626720235536687237),(314,8892159402078049992839),(315,262463237855265752722788368388),(316,499938592508919812),(323,819750800968704134),(325,436899197473169428),(328,279807698323486957053413761044),(333,66498779238544706425299091),(335,1153060607123431581),(337,314473646569812802011127865369),(339,53175367506856296111418559770646487060),(340,619038331847659695132846284983),(342,626452067775969191293834666009),(344,1008928926910234782),(345,14093884489946423287870),(346,1008926177124515936),(348,38085074311363110877102110),(351,8892348559309915103394),(354,106390158035981836896362576),(355,120960574947476),(356,1445703860575453192),(357,102266259734690),(359,1711543788650594349),(360,89464348029139843910148101),(361,6752269528384962347140),(362,572017632124207135),(365,8194856082979735404881305390972934),(372,16175087823),(376,2854839792710507146355467650138765492293894174),(377,89471357805394803795492870),(379,15033171992),(381,1031448024491663508),(387,594274089346039146732810502280),(388,255937895485751931919272875714541168104714781739073561),(394,71937838568131166416920721),(397,14610330271413866733609),(401,15101288663),(402,11601985134575102067218749846536012806131330220049),(409,26599578003701240443338771),(410,68914417101837637952241694),(412,12282306713),(413,2150175607069896720337864199553028),(415,3023169),(416,2810177),(417,63477776521383864889066910461387800620),(422,19949416080169151068422148),(424,15369674916),(425,123153289052247),(429,837771247731761301),(431,35666780062882015691833363),(432,38388006895679902000398389),(433,100617462030486),(438,1711436586065690677),(439,512564606734553706001419346056),(442,101166412497031),(443,12987467175982525038680),(445,37782510914158511343714324),(447,3689691127350883926025),(450,1031444175731146949),(452,175925887311889),(453,1000293939306801620494588444716),(454,77380587593326032971948189),(462,1720444884026613847),(466,6247244631740855176926266120110086),(472,12618144956902229598275),(473,139102448779348),(477,13356032126),(481,124828343144719602508562519),(482,124258908332187),(488,1387177408666705956),(497,792371089822713911855370592297),(498,851279847053607069),(500,1139514621251829917),(501,1745080),(502,113812608196753),(504,32039670540121858879045636),(505,3689691126247949647876),(506,6789217066326523355284),(507,138551150149788),(511,1783483730783207455),(513,351319804805693444),(516,14093884494344268242975),(518,860289795288826018),(519,50175107423899381182103574),(522,351319804805718020),(523,2287666510257906286612),(529,32040223973969267557703684),(532,37782178872753091688767508),(533,887298196832829572),(534,896305396087570564),(535,950348591616016516),(536,124804368744580),(540,1459212463857246212),(541,3911115110478942625798),(549,138555311251631),(551,1026937276964839556),(554,4259907885722852815102386363917035795715866628),(569,633898146602641133521081893032),(572,58491711424075266906401996524216328212),(577,76473007717332334281031812),(578,792371089490456342997235834888),(580,124258102730887),(582,15053020595190753755202),(584,923326993851793540),(586,932334193106534532),(588,986377388634980484),(589,119860593524899),(592,309519165997544756919495245870),(594,14429888665),(596,37782916756040584928862237),(599,131957435981998),(602,972894631594926228),(610,13577312602189103489072),(612,567607605159135188218760165774430971248646),(613,16174932134),(617,828762948898046100),(626,1004421478052577416),(634,999917878961954963),(637,277330608654923736974124138512),(646,1085491219751551172),(652,37782326460230224746815508),(653,15975276731331676151813),(662,981902380739747986),(664,35666780058377316552851476),(671,1715919838217682964),(683,63477777053699592938987388011796897871),(687,12617996333166656798742),(691,11363649242107862130708),(692,7969952822025636069509),(693,14496899225),(694,1384601),(705,1013431976379195542),(720,12987016787981637427277),(724,61147003104702867452716371966354128924),(727,9297974251003831173244),(729,14429905049),(736,138554573168781),(767,104465887043719),(769,828759099802173573),(775,1135030266232471708),(776,623989487689483388551901184148),(781,12986944727089064615967),(785,572017632325533727),(790,14497013913),(800,100616253898804),(810,15100993705),(814,123709890953425),(816,100616656666774),(831,4169419053360532922388),(832,107599010140684363212816420),(837,71335072983970160288530573),(839,990910679572062229),(847,7822122094977765023765),(848,8744747577974843482260),(851,1860051524471373874),(853,3579091739248066789424),(855,8412539555860710752317),(863,15385147562958430838861),(865,2271899778577775274351287710793772),(870,9335183037306936590498),(877,1135039063399170220),(878,1135037413527748780),(882,3910993502291739598854),(887,131957436039342),(889,1031448573509214404),(906,9297983259302731743356),(923,120960574963860),(935,140751985369241),(941,1711436585125773371),(947,138555311210682),(949,881451091441421184915596673085),(953,14496768052),(954,309521885785468468857410125844),(957,116556622159956),(958,833265998501306502),(959,77380587593326033307623586),(962,9445872508951535714472),(973,15237582629114894598206),(981,132506520928461),(982,14295695513),(984,1751958533056086060),(985,1823994134176776196),(986,1842008532686258180),(987,7748447747163028619411),(988,1499289),(991,2576168112700828905866535981408297),(992,3547445),(993,1769972931565568044),(994,544750442628953971534915158044),(995,103367511432038389324652566),(996,114859316868455835258814484),(999,3318029),(1001,314473646569911886701293961304),(1003,6752224486341374673022),(1005,128452353101016640017170444),(1006,124259243729031),(1008,38386973855494326018785350),(1009,15237582629114894729278),(1014,3514649),(1015,3547417),(1017,119687567288493311217205314),(1018,3318043),(1019,38388006855147505152417817),(1020,3416349),(1021,17181368473),(1022,13577375657532561621039),(1023,6752283043033209102486),(1024,3547423),(1025,8744770122914773704864),(1026,1387155418031472669),(1027,120960574496901),(1028,7969930297429825069189),(1034,13134969046789176180772),(1037,3547433),(1038,14352044320389790793794),(1039,519972560421519405021911862392804667146284),(1040,1711436584052031539),(1041,14794766178158820032578),(1042,1819512527466643500),(1043,1842030525603495980),(1044,14942340130748496445506),(1047,11363649245956354228265),(1049,963862685744357416),(1050,4612082381927397867549),(1053,8338905703603208847529),(1054,1585320401323098191),(1064,3547457),(1069,3099395315889445421062),(1070,14093884498192760496190),(1074,3318109),(1075,15790975927630359339028),(1076,80273342496875),(1077,756685010740740136),(1078,1026900988382969956),(1079,562996686222655517),(1082,12618144956902162473030),(1083,2535563671855448907461402672087084),(1085,1017933926738911410),(1089,14295572633),(1095,954843394345042004),(1099,1134987379439861884),(1101,7896161325634938413108),(1102,80273342496894),(1105,1085498366039531569),(1108,1080944183911415920),(1111,1032474637598514425730978979908),(1112,3449189),(1116,963850593599782998),(1119,1837530228068040750),(1120,100065357119620),(1121,1765472634030112814),(1122,436939176261494818248824348047478637084678),(1123,684627416702812184),(1124,175925887344657),(1127,3481969),(1128,1008886589873487968),(1132,810728206269186100),(1133,657604719426961424),(1135,6752192951796724375576),(1139,1126024165952250003),(1152,725163654659670032),(1154,124809670992077),(1155,126034354072493372836585513),(1170,824258248953725061),(1175,8301958157414907936913),(1176,138548934582325),(1182,981897982155882520),(1187,1085493418707820751),(1193,4612194980714644938793),(1199,103065095572752084152688660),(1203,101166344372248),(1208,711649014467035166),(1214,2097377),(1218,307042076661112988414421516332),(1222,38386973837479377283309590),(1224,8412539555860442235030),(1225,8818476012422328213654),(1226,114861087508177387602452557),(1227,972895730300788883),(1229,123314344747336099095494722),(1231,14942159953224739758086),(1235,972895731307700359),(1241,9445872508950126370961),(1243,1535760461839237140),(1248,12214329375),(1260,1139543212245287080),(1266,212945635988693620552458354692),(1271,98966516506685),(1277,262463237744567271133242507268),(1284,138553565978748),(1286,10920940921525658525704),(1289,309519165886913842518499491881),(1293,1017922379652071558),(1295,3579051193653321211926),(1300,981901280825409620),(1313,959367336615452819),(1318,122406174390860263425384454),(1325,8276094665860639745236720700555330),(1327,119860593524862),(1332,37782510954692559136563222),(1333,855785096552554646),(1335,14093884498194169839678),(1336,103367511432038939215175702),(1337,12416524312),(1338,102762421323925919113617413),(1339,1720444882952806462),(1340,37783433354932895502188564),(1341,3416421),(1344,11363577188362718978073),(1345,3383639),(1346,3416445),(1347,37783433354953239219109976),(1348,37783433323428041827483725),(1349,8191075032088595030158),(1350,131401304367238),(1351,15973376166),(1354,68009604521225754697244822),(1355,12617996333166656643094),(1356,17181368501),(1357,105015374364819),(1358,3383679),(1359,4686035995259021262879),(1360,56826191963905616159858828),(1361,972894631594459269),(1362,118761014304901),(1363,309521886228293921513503588400),(1365,119309091897396),(1366,14563311640),(1367,14563409944),(1368,7822131103828367581207),(1369,131407009071279),(1370,3121473),(1374,3416405),(1376,14020088513050473963580),(1377,124258102993065),(1378,15168364710),(1379,3514721),(1380,15089828501747556081668),(1382,29319919509901366717284400),(1383,2629941),(1384,169878707732528),(1385,118761685926038),(1386,3449173),(1387,1013428127752511638),(1388,1008926176990257248),(1389,972891881876004997),(1390,1013428677710069965),(1391,119988322751631005075972102),(1392,57429843203460139597349006),(1393,1445688469291827220),(1394,1711437685778513980),(1395,8855468580862604681366),(1397,130857051938942),(1398,3246897199340480282644),(1399,3514653),(1400,959375034605666356),(1401,2097365),(1402,262470492037476332793191841836),(1403,7932928714643804070023),(1404,846777897163399315),(1405,810701265616691252),(1407,846786653651262990050518048787),(1411,9335025395928627650708),(1412,279803768798005822050959261713),(1413,3416373),(1415,12544182334724164321300),(1416,140751985369269),(1417,2109620689267213718252972486721556),(1418,217903139613466041255649902612),(1420,29319845722927821866172436),(1421,972895731106103431),(1422,279256165802983460),(1423,130855172759721),(1424,9334881264245931221140),(1425,17180295192),(1426,3137857),(1427,572025877991653407),(1429,3514709),(1430,17181352105),(1431,15238041999026135244887),(1433,14093884494344268505150),(1434,1085486270740832391),(1435,9335052421375286984858),(1436,14020088513050473963612),(1438,2576175540341064627155385100779568),(1439,101166882300039),(1440,66499000599473590939918484),(1441,9224371956933029240979),(1442,262463237929012188374643032068),(1443,175930249445405),(1445,3121461),(1447,1720444885033213983),(1448,4169419057209629024276),(1449,855784546461016217),(1450,14020097521897922011165),(1451,1080994217999302821),(1452,1017935026519163058),(1453,10921224649951651635236),(1454,1017933926403367090),(1455,8707894651362471149736),(1457,277332120402534598015944507438),(1459,103367511405016790553796627),(1460,7969709596305985274001),(1461,8449581680390569140357),(1462,12415565848),(1463,12416393268),(1464,116560648372248),(1465,9482765988852080984242),(1468,819750800968704151),(1473,122060287959063),(1474,837766848812695697),(1475,3449175),(1476,1008928926440472731),(1477,554661822473859659052858130574),(1479,3137879),(1481,175930383663135),(1482,125909249728676),(1484,25568968752),(1485,12819210398),(1486,175929444237353),(1487,9298240002969432588484),(1490,3449129),(1491,15369552038),(1492,118761216065669),(1494,1724948484660625468),(1495,76171182104325592368906373),(1496,963857191877664901),(1497,6896643259562672841280904940371988),(1499,4381493223491685054086858595696774),(1500,103367843486943064869191750),(1501,1139531116677685405),(1502,139103590695117),(1503,1135012122142802076),(1504,8302007728900404797638),(1505,103366375415941),(1506,314473646569853338256736452670),(1507,38387896309796549677416479),(1511,76472122102460217629556876),(1512,1126024165750956215),(1513,855785096552554662),(1514,1715924790651093080),(1516,3514711),(1517,972891881875841157),(1518,37783433305411993916342332),(1519,141304157569121),(1520,972895730301067411),(1521,4612235510914550005789),(1523,89464348029142593159110694),(1526,1843384),(1527,292183169190877665041144496198),(1528,60150848751903525773131908),(1531,4686035998007800537158),(1532,12987070831177568526361),(1533,314474552157359355011298205716),(1534,38388006850642804537008153),(1535,309521886043754414385807376404),(1536,14495940632),(1537,4612100397977322299417),(1538,563017030140674077),(1542,102763306790159455443656724),(1543,896317493198864519),(1544,17181630677),(1545,14497013929),(1546,130857253134511),(1547,1135024764445753439),(1549,563017030878871612),(1550,563017030878797872),(1551,140751850356820),(1552,66499000473372251483439244),(1553,118761685704851),(1554,1711436586065731629),(1555,8707894651362471190696),(1556,11807069261185844641852),(1557,14563655764),(1558,855785096552530095),(1559,1026940575633997924),(1561,8117504253864033755205),(1562,1787965337157812228),(1563,810733700538114069),(1564,75564874335441879278280861),(1566,123314603042287727034376258),(1567,15168225391),(1568,534852968419571580972435554436),(1570,15167725703),(1574,8412688191693260423366),(1575,12416172084),(1576,10330573020586223779857),(1578,126035128930331057606770765),(1580,1139540462795194525),(1583,968388282382753937),(1584,1711436585125765173),(1585,100617461989524),(1586,968358042658701438),(1587,314474553079800153584981114928),(1588,64079746868077093224218708),(1589,445709193639261111366344572953),(1590,3449113),(1592,1783483730447679532),(1593,828762948696719495),(1594,37783322674486047780020244),(1595,124523971592764575579807764),(1596,940942028867007175288410374204),(1597,14610298737421724516418),(1600,279807093712985204193801928752),(1601,141295700902000),(1602,1261083218116026388),(1604,1265544484197007380),(1605,1391660665046990856),(1606,10920981453922841731110),(1607,1720444884831887391),(1609,7859209291242790887558),(1610,828761849185280148),(1611,11363577184513824161817),(1612,103366375415972),(1613,104465887043734),(1614,1139536614974136484),(1615,12544673227633303633940),(1617,139104395649193),(1618,138555311235258),(1619,1751936540138848260),(1620,1076461478293684399),(1621,828762948898250902),(1622,27917778992),(1623,209461126332464),(1624,4686035992508430155807),(1626,3481897),(1627,7140254969859233053838988727197775),(1628,257518126310462718574099349512),(1629,3246906206539735023636),(1630,27808540860944493880459284),(1631,138546787573847),(1634,38388006855147505152417814),(1636,8855121781692070961176),(1637,117658348167263),(1638,828762948696924319),(1640,15973785798),(1641,138550680191037),(1642,1761464),(1643,1130522268155822230),(1644,10330573013989153898501),(1647,3023129),(1648,7932901679850289528979),(1649,1945608371512737872),(1653,12987079838376621965397),(1654,125906363752623),(1655,10330573044775882268691),(1657,5071067921682612971937907256565910),(1660,9335025395928627847325),(1661,139102651064525),(1663,999917878961954951),(1664,7674638256169058181253),(1666,17181368489),(1667,983009019246974761539977076761),(1668,122060287959250),(1669,14899929301),(1670,7932924193449842868350),(1671,12987070831177165873232),(1672,208924121587772),(1673,14020097521898996146236),(1674,8191327264454925795460),(1675,120960709206164),(1676,972895731106177159),(1677,208915598639163),(1678,14093884496544902029359),(1679,56494340006368608151984496294695583748),(1680,122060220833942),(1681,1603340298196131876),(1683,846777347407683732),(1684,10330573044776553357317),(1688,1711436586065559597),(1689,1720444884563615838),(1691,15369314437),(1692,15973785815),(1693,945892580172179116144766681167),(1694,175930384293947),(1695,108312969494662),(1696,8117535766419792887836),(1697,9261292448533922095272),(1698,15348127970173423124560),(1699,7969952820925654245509),(1700,14430150806),(1701,257518126310462717474587705352),(1704,8043748802220791185540),(1706,14093884498194169970782),(1707,1819512527466668073),(1709,132506319249583),(1710,981902380337037398),(1711,3246906213136804790292),(1713,972895731106373767),(1714,118761685909640),(1716,125907236061293),(1717,292183169190877665041144496150),(1718,8412562074958963245224),(1720,8892299018614703702167),(1721,3246906202691444310033),(1722,38388006895683750761005116),(1723,1711436585126027349),(1724,122408425186410819356295234),(1725,7785255666367503343748),(1726,855785096552530089),(1727,131956563361958),(1729,2576128491667288936085707345477676),(1732,314474552489441284034929344532),(1733,12987070831177568550941),(1736,29319919509901364233928712),(1737,8458074323888559693652228924153924),(1738,1080983771162443888),(1739,68915560935102388437680260),(1740,972891882010058887),(1742,8412688191692588777604),(1744,15973761121),(1745,15167512673),(1748,16980517048),(1749,139104396026020),(1750,10330573045875393896456),(1751,15839568068),(1752,14093884498192559169598),(1754,7969961830873688367239),(1756,125907370434695),(1757,1031425482019979399),(1758,15973785697),(1759,563003285439946777),(1761,1585320401457315917),(1763,118761685909700),(1764,14430109892),(1766,175930383761439),(1767,314465183129844807774209490964),(1768,1031448024491663570),(1769,37783285731457754704044054),(1770,137454323122354),(1771,563012082606710825),(1772,990910679573217413),(1775,17180901400),(1779,990910679572783237),(1780,4686035991409052844061),(1781,572025877857550365),(1784,8449626707038980866180),(1786,1031443076219551892),(1787,118761685811336),(1788,9335178530960543547549),(1791,972895731106570390),(1792,1139528917520588948),(1793,1139528917520195732),(1794,175926021529617),(1795,16175079640),(1796,8302007727800557535380),(1798,999917878962176135),(1799,1080994217999245484),(1800,122060220833927),(1802,2097367),(1803,16175079639),(1804,1441220607819104301),(1805,1139528917520195737),(1806,986407079945396372),(1807,8302034753247350726816),(1809,990910679572709523),(1811,15369535652),(1813,1878034033519509524),(1814,122060489294039),(1815,16980386008),(1817,1819524075560099884),(1818,126035128930331057741013069),(1819,38387453493361539205955646),(1820,125908511277224),(1822,16980517080),(1823,1031443076219535558),(1824,63475357754257671850197139),(1825,118761216139400),(1826,12986944727638820446239),(1828,999919528296767638),(1829,71282427402458385694621018403612336149),(1830,8449559153044570308740),(1831,828762948092854408),(1832,84628054391816724358004743),(1835,9335065929974743187652),(1836,1008928925903593630),(1837,14295687321),(1838,98538375239501160758247465),(1840,98967322140813),(1841,7748727257969816292311925057536079),(1843,175930249560117),(1844,1711436586065633325),(1845,89464347790445215033270289),(1846,131957436039345),(1849,17181712597),(1850,38388006945224996063739989),(1853,125907370434729),(1854,314474553264276597673174958165),(1855,9297983256004196860028),(1856,123709689569415),(1858,15168225319),(1859,138551150149807),(1863,972894630789054597),(1864,15100993717),(1865,6789217063577542893701),(1866,11363649242107258052628),(1867,10330573020586223763473),(1868,3813588058843179951875298282166903068915064836),(1869,2072801),(1871,125908377297060),(1872,8264965595572707819616),(1873,132504440135849),(1875,124258102993031),(1876,15167987847),(1877,1387137825308483604),(1879,59847953106111429574983815),(1884,1135026966690889852),(1885,1135030815786934396),(1886,123709689569406),(1887,1085493419445690537),(1889,981897982156013608),(1891,819754098429173781),(1892,6641539518845151330325),(1893,1711436585126035509),(1895,114859316620739711664037924),(1896,1819512527668027438),(1897,8264952076524132671509),(1898,8855247886883912065045),(1899,810733705034899477),(1904,10330573045875393896468),(1907,860288145685758111),(1910,819740904289640469),(1914,119860593524918),(1920,8264965591174996852832),(1921,15089819494548301324294),(1922,7305734904839322779780),(1923,115457101795695841719599151),(1930,1080988168738947238),(1935,702645113209921557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1465863 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc24178840714ed 0xa041c0838707d2 0x2a0c54e80b5043e 0x1e746d487470006) (w 0xf2461442438c3e 0x1724071877f0dd2 0x227c327864b09d6 0x7ec30f8243108e)) (q (w 0x26644aa81570f3a 0x434001815513e2 0x1a5a071c2ad0022 0x1cfc23484451d42) (w 0x20c58382c70aa6 0x244fa89590c12 0x15f41d985770afa 0x43407f800301c6))) (q (q (w 0x13640ac40e38022 0x1cfc291843d1b42 0x2aac5838553058e 0x276c304800913be) (w 0x55607f8003129a 0x14942348ea7085d 0x153416384450e7e 0x54c4cf41578aa6)) (q (w 0x2a0c54e838b08aa 0x227c1ec83cd0fde 0x172432586ab1156 0x304c4dd832b02ae) (w 0x554080810b1556 0x187c4c589d713c6 0xc4ed800913be 0x279a080c9d501fe)))) (q (q (q (w 0x276c00881010042 0x355a080c00301c6 0x42e210841b0802 0x244ef857d0201) (w 0x38e00180e313b6 0x9da080cb430035 0x187420a415585f2 0x55a0fdc5610ac6)) (q (w 0x206c24241578b32 0x3fc0ab424390a2 0x38c4b286091372 0x38c5008011021a) (w 0xc0718a2e84ef 0x38c4f5427784ee 0x13b441442ad84ee 0x9241a88938855f))) (q (q (w 0xd2c3d942f18482 0xcac1ea86aa8613 0x172430489291242 0x24dc49381571826) (w 0x24fc556892d0012 0x2449b861f1256 0x4407f80031266 0x24ca1d9c2ad1286)) (q (w 0xecc00182ad0042 0x24e434e82968767 0x11dc23f844300ce 0x2e94563864d09d6) (w 0x1164210884b109e 0x24f4178832b07aa 0x17cc30289291242 0x55c60985c90c12))))) (q (q (q (q (w 0x24fc0048937124e 0xecc2bb892d1c7a 0x250c00489370c3e 0x24cc495801101fe) (w 0x2422008c003055a 0x3520abc32b065e 0x1a3c1b540d5816e 0x209c45f42ad920e)) (q (w 0xfee1ab83988767 0x216a205cad1105d 0x152a20ac36b0696 0x11562f984278a46) (w 0x2c2c5418a9706cd 0x12160c487e70fca 0xdbc1068b890429 0x1fbc628436f8172))) (q (q (w 0x128e1ea894e8917 0x5c217813f0aa1 0xe1424d801b0026 0x1cd45dc44db8da2) (w 0x156e644818e8aa3 0x11fa2b2c3d5021a 0x119434d458189fe 0x4fa141c6ed0506)) (q (w 0x9242b245ab81d6 0x16c618c841e8b5b 0x15340d185251af5 0x10aa0d1c59b100e) (w 0x68c2a9816302ba 0x4c430488070b36 0x68e20285b082bb 0xe4219bc3370595)))) (q (q (q (w 0x1054483459b850a 0x2b2220ac249105e 0x1bc66c45b180de 0x178e6998a5c8b87) (w 0x17ae1ec83210841 0x15742b0804f0875 0x57610c815c8bdb 0x30f210cc2850d31)) (q (w 0x17ee327864b0b9e 0x1f5a309c5011c85 0x434153462182da 0x4d609a8e4c854f) (w 0x2bfa313c1730731 0xcb4735462f8a3e 0x191e39f8ea8865b 0x19963c58b5706f9))) (q (q (w 0x2f4a313c2850c4d 0x20ba333c27d0736 0x19be1ea8421159e 0x19920a0cb330281) (w 0x1cec3a18df9096e 0xfbc3a48cf90aa6 0x9a6304813b04d2 0x306a332c9071959)) (q (w 0xe7c66a467387ae 0x4c00d88688ceb 0xdb44f1467b802e 0x1a3e2d989f88d07) (w 0x334234dc58d1c5d 0xf5c4f146ad8dce 0x306a358c3c91786 0x1aa435186b1080e)))))) (q (q (q (q (q (w 0x15d40bb897b14b2 0x21a235cc58d08b6 0x163427a86b919fe 0x1a6c4fc8a3514ba) (w 0x101c339469b946a 0x1a8c58889e30ce7 0x1ae67178a590d52 0xd3c57c8af710d1)) (q (w 0xf7435889e312ba 0xe846e6836d0792 0x23dc4e58851150a 0x31c062832b11fa) (w 0x1a8c3d08a55080e 0x296435c86a50d52 0x18d44bd858d1c5e 0x28d452e869b0c2a))) (q (q (w 0x5e4434469b93f2 0x19d451a46b182e2 0x2a140e28dd88ceb 0x34cc53488f7144e) (w 0x15bc43481490c2a 0x1aa43518d630ae6 0x7162c7845b17c2 0x15fc08a85d717fd)) (q (w 0x71428a8521144e 0x25ea0e2c6a90d46 0x1854312857502ee 0x45464f84788d53) (w 0x14542908a270afe 0x23dc55e88fd0fde 0x62223cc8fb158e 0x202235cc57f022a)))) (q (q (q (w 0x1154009854f09ae 0x1ae45138cfb088a 0x15cc2b788690292 0x23f43f784791ac6) (w 0x2f840e28a591a66 0x7162c7845b0d52 0x1ac427182b11bb1 0x342c6a481c902ee)) (q (w 0x19ea158c58f0a42 0x68469c857509c6 0x25ec52581771776 0x2c2431182911232) (w 0x38f44ae8a550656 0x36fc0c98a590bb2 0xac4513857f022a 0x272c35481c50e4e))) (q (q (w 0x278c2c7845b023e 0x24ec34d8a410cea 0x27e451a8a5d0d1e 0x39d20d0c6a30d4a) (w 0x110c6d741c58d6a 0x291c3d08a608563 0x18c42f7866288f3 0x154c09a854a8ceb)) (q (w 0x64429e41358886 0x20141b587350482 0x219c4788b2b0f82 0x253c2f2825315ca) (w 0x2b920c8cdd713ee 0x27c409a85c91732 0x27dc19589310322 0x26f44ff89fd1bae))))) (q (q (q (q (w 0xeac4fa87a11402 0x2dbc1d483a30e92 0x646195866e826b 0x1c0a04dc4ad0135) (w 0xa1a129c6b50d3a 0x12b634a869300c6 0x277219fc33f0e09 0x15ba29ec9db0006)) (q (w 0xb945af467b88ae 0x162c33d468f8d0e 0x2ea4217467b8c66 0x19ec67f84f50d37) (w 0x18cc2c584fd08ae 0x10ac6a8850c89fb 0x5c00d80131b2a 0xc514450d8b16))) (q (q (w 0x1cfc2b7458b9aba 0x5e40b8842a8d53 0xf6c1e78d828d63 0x144419e80dc8d8b) (w 0x63c0218d1e8d8f 0x242a367ca750312 0xc7c27d46d18116 0x10bc2b7431d863a)) (q (w 0xc4f844fb885a 0xcac56646d393e6 0x1b5e3cd88468dab 0x2ab236cc3d5004d) (w 0x3552375c62d02fe 0xf5c01346f99b46 0x1bf6075817a8df7 0x393a37fc6151aa9)))) (q (q (q (w 0x8fc34b47018742 0x267422d87038476 0x8fc11d8d7e8e0f 0x180470f470d8582) (w 0x8fc11c8b948e33 0x1c9e5a58b548e37 0x4fa39ec32b1a95 0x3c545d347538bfa)) (q (w 0x1bc425787028ec3 0x8fc11d86950582 0xb061978420847f 0x30ba197c58d0add) (w 0x1aec3b6458d973e 0x16366eb858c8e07 0x13ea3bfc58f0ae5 0x1264322863f0b1e))) (q (q (w 0x31a3c1c23f092a 0x10b4218832b187e 0xb4c43540c7847e 0xad41978615018e) (w 0x12644b884070f06 0x10bc2488495085a 0x1dfa063c89d047e 0x10bc21680c702ee)) (q (w 0x1eca063c8c1047e 0x1db2197c1050226 0xc3c377477f8942 0x2b7a187c6970d26) (w 0xd2c1a4831b00d6 0x9242b38be70526 0xc6e2c3854e8527 0x126421886f10b19))))))) (q (q (q (q (q (q (w 0x8fc24884950856 0x17f42a5458d8ed2 0x1e366eb886c8f07 0x225c2c585971cad) (w 0x31c217842b0b1a 0x8fc24c8491092a 0x14e435a895e8f1f 0x225c5cf85d710da)) (q (w 0x162c4638517022a 0x15dc2cc85a5111e 0x357421584310de2 0x12543c782b5018e) (w 0x1e3e11f84990922 0x162c44b8b9f0f19 0x31c21584310de2 0x8fc24c8491092a))) (q (q (w 0x23045b9874e8f1b 0x30ba3a7c431068e 0x4fc3a781910906 0x163444b8609003a) (w 0x1e3c3c6854f0a96 0xd74217842b0862 0x126424884950512 0x16642a5401d847e)) (q (w 0x8fc217842b0323 0x11f404685128b1b 0x23c3a9474f88ee 0x166423e874f0a9e) (w 0x10b421586f10b1a 0x8fc2488495085e 0x163600e886b06ba 0x169415a8dbf118d)))) (q (q (q (w 0x162c44b888f0b3e 0x124424c80c70b1a 0x2723a7c23f092a 0x236c2bd811507ae) (w 0x19c047808d118e 0x162c44b874f08fa 0x74435858d111e 0x31c6ae842d0856)) (q (w 0x8fc24884950932 0x10b478288c0803b 0x10c4742408f847e 0x1d146a18766813b) (w 0x2e7c460839f069e 0x10bc21584310de2 0x236411f84910932 0x23e3b4808f003a))) (q (q (w 0x23041a78b731621 0x225c2c585990322 0x10bc2158431011e 0x124424a8499018e) (w 0x7600e88d9047e 0x23e391872d0ac5 0x124623b86f3173d 0x209c25083e10edd)) (q (w 0x1c3c39f8da087c3 0x162e2cc82c70a9a 0x38340b08b6b0861 0x162639f85890ae2) (w 0x1dda03cc07901a9 0x297a06ac849150a 0x16362f785f908b2 0x1bce3bb8ab51739))))) (q (q (q (q (w 0x1164626474f87ba 0x2a14410882e8ea7 0x2a14767478d9616 0x924199478f9616) (w 0x1043d147918206 0x1e5e31083948083 0x1ab23ccc5db0ca1 0x19c23f479b88c2)) (q (w 0x28bc62783ea8f4b 0xbec01d826a8f4f 0x39346e842fb8aa6 0xdc13587a98886) (w 0x9aa17dc59705f6 0x11dc5d487af8886 0x17bc75e85970b1a 0x320a2c6c35d05f6))) (q (q (w 0x7c04d47bb973a 0x1ec415887cd04d6 0x106c3598319076a 0x3b2c1c484210bd6) (w 0xd7452e8af30f76 0x23c4585884913a6 0x2bbc0ea81d10f82 0xf54120836b1072)) (q (w 0x7464a18965021a 0x2ec10a8d010c41 0x192c4c186150436 0x9aa0eac57d1c8a) (w 0x28f422b89471a8e 0x14441f583ad03aa 0xff4531891f062e 0x399c5ce83890842)))) (q (q (q (w 0xf5c3c788491142 0x17d43038a6514be 0xd7412081d10c12 0x1634524894313a6) (w 0x37643d741d18b92 0xec11241d58a96 0x7542218e4c844b 0x7440eac22504d6)) (q (w 0x1b2434241d186ba 0x7462cc81d0844b 0x2c72158c6391c91 0x4943d6431987ae) (w 0xc6a0e8c1d1024b 0x304c50043b58a42 0x188625d8dae8b1b 0x2bca3d6c2bb0ddd))) (q (q (w 0x1eee37887af8f46 0x1e9c0e881171401 0x7341b54117945e 0x16d426e8384839b) (w 0x7462908d150ae6 0x1e9e34984e30add 0x1ef626f84e30ae9 0x286a3e5c1711a19)) (q (w 0x17d400944898912 0x11845e047d18c0e 0x3ac07981e68fab 0x4341ef836a8faf) (w 0x30629280c08fb3 0x15842b184c51cb9 0x54c0348330898b 0x20943e187b3105a)))))) (q (q (q (q (q (w 0x1a6210841b05ea 0x65e0f4819703e1 0xe2448f85111ac9 0x9046b48a528663) (w 0x1e3c3c6846d1d96 0x14a44248573150a 0x66448f889d0712 0xf5c042808b00f6)) (q (w 0x1e3442483308fd3 0x27ac2eb87e907ae 0x250c1d589d30752 0x28f471e8a650afe) (w 0xcc605f85770af2 0xe8c1988e3914a5 0x15fc51e89430756 0x1d2a198c0bf0af2))) (q (q (w 0x16ac01684810e26 0x38342b785891926 0x297c2da85f50ae2 0x153c04989b9128e) (w 0x2e5439f854b0d1a 0x28bc2218577022e 0x1c4c24045898662 0x15f44a1874b033a)) (q (w 0x153c3468589147a 0x15dc5ca84430e7e 0xcc408b8a2f017e 0x15f409289428b13) (w 0x3a3a092c331145e 0x116c1188c650332 0x1ac46ff42318a42 0x12d42fa844514be)))) (q (q (q (w 0x3fc4b2831b1a2e 0x14844dc836b0fb2 0x1c3c6a387ca8637 0x116c0e48ad3123e) (w 0xc6c58588490712 0x38f46088a6507ae 0x49451e85210aee 0x294c1248331145e)) (q (w 0x250a18dca010b12 0x2fc500831b0746 0xc6c2c689d28637 0x8c44a1431b8aee) (w 0x27ac1d389d3000a 0x16240928a3d0636 0xcc451780bf0aee 0x496395876a817f))) (q (q (w 0x2e2c1b783031d5d 0x163c71e4231816e 0x19ac5758cd08607 0xcc64f786f28637) (w 0x31c420f840513d5 0x1aac45583db10a2 0xcbc6ab87f317f2 0x30d45428d1b13c6)) (q (w 0x175c28b8539020a 0x27aa1b7c9d7157a 0xdbc62a85898eae 0x34a44ee851701d2) (w 0x22ac3f7858f0aee 0x68c6bc882486df 0xdbe1b788a08b1b 0x343a3b5c61f1ae9))))) (q (q (q (q (w 0x444ee47e98afe 0x304c4ea47f188b6 0x354422b80128fe7 0x17c07b869a88af) (w 0xc3c3de87a709b2 0x163c6de866b174e 0x13643a9405f88b6 0x1366349830f091e)) (q (w 0x1a6e34e835113c1 0x16d426b84b102b1 0x3822402cdc70f4f 0x168c3b948078892) (w 0x202637088768ee7 0x5860b5816111b1 0xb2a0b5c5b71ba9 0xe1c4ea480b8622))) (q (q (w 0x188c36f880d8d32 0x26ec08f89d4902f 0x1cfc2b988170656 0x19b422d8cd509b2) (w 0x14f418189e70b1e 0x20664f589e90a5e 0x262c40c805f13c1 0x27a4297853d0606)) (q (w 0x208639f84d89033 0x5dc22d8ad300be 0xc0c2c7898b13aa 0x25b44f4852f0a7a) (w 0x17e4f4807f1032 0x348431c84570ae5 0x1fe0bb852119f6 0x27ac4c580e313ba)))) (q (q (q (w 0x276c1d6892b1556 0x3522071c9e900be 0x1fc44ee89df102e 0x27ac4f480111d36) (w 0x38c4b6805f13b6 0x27a401089e70656 0x2c44dd805f13b6 0x276c1f5805f13b6)) (q (w 0x17c55587f300be 0x38e68289d480bf 0x34540ba816f09f5 0x59c0bb83ac89f7) (w 0x92c0898d4a8fe3 0x20662f2874e902f 0x148456e867b02b1 0x167c3f9467b8b3e))) (q (q (w 0x19ac27e830e9057 0x2362416c45b1c72 0x5e40b886571752 0x2fb4569856f075a) (w 0x20b426c873f0e96 0xc8c22d867b1056 0x167c3b986f11316 0x1c7c175880a8cf7)) (q (w 0x160a38fc3b70e42 0x5dc4ea458382ee 0x187c2bc8dce8e43 0x175c28b81929017) (w 0x20fe12383c4905b 0x562420c45b09b1 0x18c3be4843837a 0x3e2031c6930d2a)))))))) (q (q (q (q (q (q (q (w 0x16fc3a240f9848e 0x211607580ef0ae2 0x16e40e880f50e89 0x1484422854d0a9e) (w 0x1b246d741d18cd6 0x20164028d0a8b73 0x29c4014804f0239 0x2a0c29c85370aba)) (q (w 0x1924450889f157a 0x1972014c5170c3e 0x14fc3b8411d8cb6 0x47608e89de8a7f) (w 0x34c43e184a11185 0x13441808d1b0eda 0x2a1454e81ff018a 0x22ac450889f1002))) (q (q (w 0x1d5c31284070c9a 0x7fc390896c83ff 0x275c2c78e490292 0x1e9c2e484eb13c6) (w 0x47402f89eb0b4e 0x2b942fa89ee8603 0x1d1c2e487c713b6 0xdbc3a544a18c3e)) (q (w 0x17d41d089db1376 0x32402e822d072e 0x12840a48211042e 0x2a0c54e8a6f07fa) (w 0x227c4ea896d150a 0x15f43268bc71142 0xc044ee87470c3e 0x1e9c2e484eb02fe)))) (q (q (q (w 0x16ec24b811d0c8a 0x32602f89eb0eae 0x8b62c981671c91 0x15ba064c0c91645) (w 0x1d2a180c5870a42 0x324306852f1556 0x47432287690962 0x1b2c6d740c980be)) (q (w 0x26ec1e189ea8943 0x227c4ea8aab06de 0x13ac2e4857d0ca2 0x85a1b7c05f023a) (w 0x5241fe896d00ba 0x1d5c3a38c8f016a 0x27ac6288e050b76 0x144427f890b02b2))) (q (q (w 0x1fbc42884b10f4e 0x194444f8a9d1156 0x47427585c90afa 0x2f7c08e405d80be) (w 0x174064805f0ed2 0xdbc4ea8c131376 0x32660989ba80bb 0x183c2bc81c70051)) (q (w 0x27ac72d874713b6 0x13ac4ea805d1256 0x47432287690b92 0x1cfc5cf402980be) (w 0x1762cc8df50886 0x125c26a83010c19 0x163c684436f8962 0x27741b781590b6e))))) (q (q (q (q (w 0x1da408e86450052 0xa63d384b100be 0x31631284070189 0x47631c863b02b1) (w 0x262c22b858102b1 0x59e0b38b6886df 0x2aca1e1c6250c9d 0x35ea268c6ef08b6)) (q (w 0x123c72c4581810a 0x16ee3b4805e8b6f 0x14842c28d6313a9 0x183e33d89e68b0b) (w 0x17c3b48c110f46 0x25e09c80968ca3 0x384469080eb0859 0x3244ea43018602))) (q (q (w 0x25c2d58d488193 0x2c42908dd90b0a 0x2c42a488048163 0x1374373880c8163) (w 0x342c2da81591bfe 0x1d4405884b50a9a 0x562058c5210ca2 0x17d461045498bf2)) (q (w 0x84405d88428b0b 0x161c0584651842a 0x37641808d168cb7 0x1522180c5210b0e) (w 0xc4437745498bde 0x11143588d488cbb 0x15cc07981e88e43 0x389a3d3c529132e)))) (q (q (q (w 0xa74150869708da 0x12ac41442a18cd6 0x1dbc3b886291c66 0x23c41ce8d550f2a) (w 0x1d1c41887c1153a 0x1d1c2ab47c38eae 0x187c3278a9d1506 0xedc16f840c8aaf)) (q (w 0xe6c7498c6285bf 0x1e212cc25904fa 0x1a2c25f440d8a12 0x24d408689568d17) (w 0x18c475c480193ba 0x53c5a248058096 0x53c61a480d8296 0x129c1f9414b8296))) (q (q (w 0x3a9a1f9c53b0a72 0x14ac5ac44a788be 0x1a1c1758c98908b 0x14ac5ae484d84be) (w 0xe0c32e869490a7 0x215e1a782a906f2 0xd3c1bc83870f6d 0x305418883988f6f)) (q (w 0x1eac42b48598502 0xe6426f83b70036 0x1cec1a7866b0d2e 0x3dc07885290a4a) (w 0xe0c1bc48578a56 0x6a42dc34f076e 0x1a1c25b86db05d2 0xf9c1b8885f8d12)))))) (q (q (q (q (q (w 0xaf433582a914d6 0x3dc29485250e76 0x215c34a42a98a56 0x19ac07882a910b6) (w 0x12bc3d5801a8553 0x1d9434b869509be 0x19ac1a782a90e8a 0xdcc42f43e78586)) (q (w 0xf9c3db80eb14d6 0x1d8c1de87650782 0xaf41548745078a 0xb2a154c34f0cd6) (w 0x643358281109a 0x1b2c32e43bd8552 0xe5416583730d0e 0xd3c07588590732))) (q (q (w 0x1a5c26f82a90032 0xf1633583bd0d2a 0x97c34382eb06f9 0x28c45a7897684bf) (w 0xb2c1cf8ca886fb 0xef434a83c504be 0xd3c33580190552 0x8fc6d589b08033)) (q (w 0xaa64da825f8472 0x8ec14282630859 0x6433586950d26 0x1a5c1cf8c0e877b) (w 0xf161a7866b050a 0x1a141f3c70b1531 0x10b424a842b061e 0xef400c866b078a)))) (q (q (q (w 0x1a1a00cc66b04c6 0x8e411f89b107ce 0x6633583bd0032 0x3a9a11fc01d1151) (w 0xe2448d43bd88ce 0x125c37743c5939e 0xb245c943e78ece 0x24cc00189348593)) (q (w 0x270c00189c4892b 0x20d408c84288cbb 0xe161c286848233 0x10a65158ed71765) (w 0x1d8e25e84b91b5d 0x1eae25782c30ecd 0xdac2e480ff0b15 0x23f447b87c10f1e))) (q (q (w 0x1e8449b861f14de 0x1cfc2a7458b8e8e 0x1c3c048802d1b42 0x166423b847d0a22) (w 0x1ede5b683ea8123 0x18f2250c4430941 0x30d241ac48f0926 0x35522e1c5c301d2)) (q (w 0x14ea17fcdb105fe 0xc34143484d936e 0x26e16c809a861b 0x8b216cc6350b05) (w 0x4ec04b422d8c72 0x160e2ca8adc812f 0x38fa3c1c5970f05 0x16640ea48578b32))))) (q (q (q (q (w 0x1c7e16f871e83ab 0xeca08cc3df0231 0x86c0d443b38d4a 0x1d8633587608353) (w 0x1d4a24dc49b0a19 0x15e4416450d891e 0x6d619481b48ea7 0xcca151c7470545)) (q (w 0xadc18e43338206 0xc762bc8e4a856f 0x205a05ac7470169 0x2c2c20a481780de) (w 0x12615b8048882b 0x27a20a0cd230281 0xe4215bc941022a 0x4b4253842d01ea))) (q (q (w 0x19ac73d8ae704fa 0xb8c0f840f58e1a 0x65a416ce61032e 0x8fa0cbc5c10d42) (w 0x3b22350c3571a6e 0x1a0a42dced7043a 0x201433146838d46 0x16e621f85b88d47)) (q (w 0x2322402c5e30bd9 0x1a9c246485f87b6 0x54c0a68ac9069a 0x3a8c1cd83f4869b) (w 0xfd61d38cd48737 0x1a9e5a78b251b99 0x1164376820908ed 0x1d5c59c46ed9b42)))) (q (q (q (w 0x1a26223868890c7 0x1ab2433c66b1589 0x10bc00b8b9f08ca 0x153c06084bb0a46) (w 0x1032060c66b0aa6 0x4a4711440d8146 0x9541d08d7c88cb 0x5f60078bb102fa)) (q (w 0x274212ac6b10ae5 0x148c75d46ad9412 0x21a62cb82c70a9a 0x21e634984891325) (w 0x3fc15b839f09a5 0x191423c897c90ff 0x221e2bd8ee0910b 0x1572445cb131629))) (q (q (w 0x159c29c87290b52 0x2c2c55e8a8311aa 0xa5c40988111036 0x11dc03384510b5a) (w 0x15ec44584330902 0xcac34e82490a2e 0x1a740da891d0a1e 0x167c442857b0492)) (q (w 0x191435682331282 0x1c522d4ca3b1432 0xff42fe83991bce 0xcac5ce841f1262) (w 0x1ab444289ff0b3e 0x26045c98a648b5b 0x204c646826f0b5a 0x2214516832b1092))))))) (q (q (q (q (q (q (w 0x101c532426f8d5a 0x2e4c59281408b5b 0x28644c085ad182e 0x2994356832b0d3a) (w 0x2ac67945ad910a 0x8743518715097e 0x152c75d873b0b5a 0x17f42198de7084e)) (q (w 0x1ccc4b183c90cfa 0x3a541b586b30e52 0x2c2c53d824d0ace 0x221434e89b504de) (w 0x16a451686ad0492 0x2d42055c9ff0b3e 0x88c35185fd1262 0x167c1958b931302))) (q (q (w 0x299428786ad110a 0x32d4424832d123a 0xda42c188371616 0x28b405583470e86) (w 0x1ab434e82490b52 0x2ae44282331282 0x2c2c1b5824106a1 0x9be4988b9d1092)) (q (w 0x17f43c18de71c99 0x1ab4144844304de 0x9be2cf835d110a 0x2e7c00784930a59) (w 0x389a196c73f1c9a 0x167c2828481005e 0x294444286f101be 0x19ac52840df8156)))) (q (q (q (w 0xa2406f8df10156 0x2ac528835d0d5a 0x1e40dc889681bf 0x6a405d80a1041e) (w 0x1a8c2f886531d72 0x247411187150a1e 0x1fbc5c98e971302 0x10fc29d887d10a2)) (q (w 0x26d406f8433088e 0x22144ff832b12fa 0x145c2cf8a650d5a 0x8cc4a08a3b0af6) (w 0x2ac528826f145a 0x5340a988c481bf 0x37c4988aed0842 0x9bc51685170af6))) (q (q (w 0x28640558a510656 0x221411989410d5a 0x3a4402f40ab9476 0x2472055c9ff0156) (w 0x95423b40df80e2 0x3aec39f82559752 0x116c19184fd061e 0x1bc42cf89ff136a)) (q (w 0x379a055c0ab110a 0x17f4434426f8bfa 0xadc0868a2d12c6 0x8cc4a08e9113d2) (w 0x2ae05580ff13fe 0x8ce0de85f10b8d 0x18320b3c59102cd 0x16460f6820f0b6a))))) (q (q (q (q (w 0x1f1a2d4c35716a5 0x22ac2ab45ad997e 0x32da2e3c7e50fde 0x1a8e30f88891156) (w 0x1d464d856713d1 0xff429d802507e6 0x23ec69d82b30e5e 0x13bc439887517b2)) (q (w 0x193c2ab84c3098e 0x187c3a385171432 0x2742012c6a30f82 0x326c33089e90ace) (w 0xff4397853b06fe 0x130c2668e370f26 0x2af45418a9d10ea 0x1f0401288a1113e))) (q (q (w 0x1d1c28b89b50d46 0x28436340258c3e 0x247410d87ff0f46 0x2b24037806d13a2) (w 0x17544b180251336 0x26d450c8a590bb2 0x5340a489ff00ce 0x6240a8898102a6)) (q (w 0x64c3228a650af6 0x29942bd85170c3e 0x144406f8d9080db 0x146c43e407589d6) (w 0x940c740df9592 0x5242bc835f0b8e 0x187c3a3853102a6 0x2222012c0ab148e)))) (q (q (q (w 0x12342f68ac90a36 0xa2c29885d5004a 0x145c50c8a590326 0x291c30f87470af2) (w 0x1ee44a040258156 0xf92159c02502a3 0x365c1bc8bb1199a 0x346068896286ff)) (q (w 0x2ac52380ff025e 0x27fc54c805e825f 0x21fc036818e87e7 0x35ac45581490fde) (w 0x27fc2bc85170c96 0x1b60558a471282 0x2474172821b00f1 0x35cc03a88971932))) (q (q (w 0x49c1fe8ee707ca 0x32ac43f8991026e 0x52400c84d31936 0x25044e88579136a) (w 0x169403685d912c6 0x27fc02f839f0ea2 0x1bc464187470c3e 0x1d60558a4707e6)) (q (w 0x1084200832f1aad 0x1fbc1e481a701d2 0x22241bc884f11f6 0x14c43e380ff063a) (w 0x250403685d900ea 0x1d1c30f87510b4a 0xe7c1a783f31906 0x15e450c8a5900be)))))) (q (q (q (q (q (w 0x27fc4e880ab148e 0xacc532406d8de2 0x1b41ae89ff056e 0x1b64ff87b913a2) (w 0x2a644a082b70049 0x27fc055806d0f46 0x1e8c4ff87fb13a2 0x9653280ab00da)) (q (w 0x250203ac7b305b5 0x34120d3c0250ada 0x9405589ff0f46 0x187c05985308567) (w 0x26d44ff8a650e8e 0x45401280ab148e 0x67c26940b3834e 0x12420e419b8336))) (q (q (w 0xa8c42884ef0ebe 0x172c2ea898d080e 0x16b46b589811112 0x349c0a487150792) (w 0x15e428b8a1909a6 0x299430f87470de2 0x21c52389410566 0xe9c0cd808d123a)) (q (w 0x27fc60980ab00be 0x66e01280b314b2 0x66c07f812701a1 0x2994043807d112e) (w 0x291c059802500be 0x16bc4b140878156 0xff413d82510bb2 0x2ac5238a6b072a)))) (q (q (q (w 0xd3c01283a714ca 0x34607f80b300be 0xefc057822b03d9 0x104c23d820307ca) (w 0x17fc13d82751736 0x225c38a8bf109d6 0x258c44f81370c9e 0x1f1c2e485d91506)) (q (w 0x3440a480eb1ad6 0x1d1c2bc8517136a 0xe9c1598a650c3e 0x291c02f834f010e) (w 0x9405980ab02fe 0x10742638048810f 0x263420380c50812 0x172c2ea885111f6))) (q (q (w 0x35ac4448bd91302 0x5241e485ad0e2a 0x21c2698d27124a 0x1bc42bc85171432) (w 0xacc532861f0e8e 0x17c0558a47074e 0x21e01280b314b2 0x4bc26989251cfd)) (q (w 0xe9c53280871282 0x27fc059802500be 0x21e22d8c5e804b 0xd543b285231ba9) (w 0x356c17482cb1d72 0x16e4250866b136a 0x2ce0558a46815f 0xa7a068c63509f5))))) (q (q (q (q (w 0x14c074412f84d2 0x44c7818ac900d6 0x14e406f837a80a7 0x107c17c82fd00a6) (w 0x12344148af51aae 0x185c30e85170afa 0x37e57d8bf880a7 0x38d20cdcabd1142)) (q (w 0x127c3f488a10b12 0x145c2be819b0a6e 0x276c4ee853d004a 0x20940d189ea8337) (w 0x1fbc16780e9065e 0x14e44eb89e310a2 0x9468d85170afa 0x67e4ee853d13b6))) (q (q (w 0x940cf88ab01bd 0x37e4ed89dd0a7a 0x2b1c074833b17f1 0x37c47888ef0fde) (w 0x278c29c81050226 0x9428b857d13ae 0x66c4ed89dd0a7a 0x1234781818881bf)) (q (w 0x14c30e86170ab2 0xb3c0748bf91a36 0x21443f788a111de 0x37c43e8abd1656) (w 0x276c29e80250336 0x27742be89d713c6 0x6242d8818e80a7 0x214469e89ea81bf)))) (q (q (q (w 0x1082082cd1b11e2 0xc841ed86c101aa 0x123461e879881ab 0x15f452d861d0c2e) (w 0x66e32d89da8227 0x67e17684bd0db9 0x3c1a0d3c61f05fd 0x2a1461283e11c66)) (q (w 0x93c4238849153a 0xf743ab8829091a 0x3742115c5d30bce 0x2a1456089e11d3e) (w 0x26ec17d8b9d1092 0x16541ee89d51826 0x93e2dd89e90eae 0x16542fe8de70f51))) (q (q (w 0x6cc160890a84a3 0x27a468988f110a2 0x117c10c42698b76 0x210c10842758dbe) (w 0x35542f48615093a 0x2a744328863073a 0x232c1fe8e33150a 0x9d41298b3d119a)) (q (w 0x9444f0826907b6 0x2364025869b02e6 0x290c10e82fb1bce 0x19144f1894d0bfa) (w 0x2c9c4b687470a5e 0x39cc3d089e70656 0x16ec4f48c131376 0x16544f580b113ba))))))))) (q (q (q (q (q (q (q (q (w 0xdc545813e84a3 0x1a3442b805d09c2 0x1acc35a89e10886 0x17e4329865f0e9e) (w 0x93c2e480290a92 0x2c9c4b68251038e 0x279c058832b13ba 0x27a473987a113d6)) (q (w 0x304c4dd87730b76 0x360c6aa40378b2a 0x2a1462a8a9d1cd2 0x233446584050802) (w 0x1d5c34e8253167a 0x1d6a02ec5170e8e 0x2c61e78401195e 0x19a436f8b5b0d29))) (q (q (w 0x22c4467867904a6 0x23c447588ed1036 0x1ad434e8c25048a 0xdc1d6413f8eae) (w 0xa240e3c77317da 0x1da43dd424593b6 0x91602f89db048a 0x172127c45f1b31)) (q (w 0x18544ee87bf1012 0x278c33189eb0cf6 0x17c35a869d13ae 0x9462cf85c90656) (w 0x52c134c2711971 0x123463d88771e06 0x216c48584f100e2 0x277c29d82510452)))) (q (q (q (w 0x1cc41e783db0496 0x364c45787250e56 0x278c33b8c790d02 0x24ac275832b13ae) (w 0x265435a8d77157a 0x1a7453d805f150a 0x14bc2eb80528297 0x25b459389ea8497)) (q (w 0x942138c9dd043a 0x4fc05888630e8e 0x277c13889eb0eae 0x10cc6e489dd0496) (w 0x24ac275832b0296 0x52e02f8a850d6a 0x226c2bf867b13bd 0x27aa128c92b0a5e))) (q (q (w 0x21c427c885f02d2 0x17442f08829103a 0x21244eb89e30bae 0x52c4668253098e) (w 0x94435a8819129a 0x5a6195805f048a 0x14e42628153065d 0x145c3a38ad510c2)) (q (w 0x27744758827104a 0x4fc05888630ffa 0x275c4f189eb0cf6 0xcac02f86b50d3a) (w 0x1854354413f848a 0x2fe46d0858f08b6 0x5a409f89df00a6 0x228446682530dbe))))) (q (q (q (q (w 0x25340a588131102 0x1ad449582511032 0x914297832b00be 0x23c4778b3880a7) (w 0x364c29b88811656 0x10cc0a485790a2e 0x12045db89dd08a2 0x1b44127808708fe)) (q (w 0x175c27b83311216 0x14c3b985a513be 0x1ad434e898b09d6 0xa52029c24500be) (w 0x19c03d8085013a 0x277422d81d308fa 0x4942198c810af2 0x277c2eb8aa70eee))) (q (q (w 0x235440d87730b4a 0x1c244668a8514f6 0x17c35a869d0656 0xcac63389ea80f7) (w 0x21e02f86b50d3a 0x398a047cd0707fd 0x277443b85170e8e 0xf6c4f5867b0346)) (q (w 0x275c4f18421079e 0x1fa44ef80870656 0x2b1c03d892b04a2 0x234c4288a83153a) (w 0x14c38488d51196 0x1ad434e832b048a 0x92c4ef405380be 0x1ee2c7859f1556)))) (q (q (q (w 0x2752043c5d70335 0x27bc5fd4037806e 0x27602f894d1dae 0x2d7c36d86151005) (w 0x1d8422882bb0aba 0x1c0a092c66b174e 0xf3c36286e110ee 0x1064783879514de)) (q (w 0x212c47588f91c32 0x334209fc7470eae 0x8543288a95151a 0x52e10e859f0e32) (w 0x18dc2ae8451061d 0xe0c0b4c14b0c2a 0x19ac09284a7070e 0x25b410e813f170e))) (q (q (w 0x1d5c3a382a3013a 0x27842cf8bed13d6 0x278c14480530656 0x17c378876913ae) (w 0x145c2aa889b13aa 0x1dcc495803713b6 0x4fc32a89ba827f 0x1ec02f413f93aa)) (q (w 0x20ac4dd87731256 0x194c21f868a83a7 0x52c54a86b30cae 0x1a5443b83870eda) (w 0x278c36f86e119a2 0x278433584a713ae 0x1d5c61289bb00a6 0x21dc3bf414b80be)))))) (q (q (q (q (q (w 0x52c1ce8d550c52 0x278c47588f9184a 0x1d1c3ab874b13ae 0x145c04e8401080a) (w 0x101c4b6803713b6 0x27540e9875113d6 0x4fc41583fd00be 0xe1c0b4414b8ee6)) (q (w 0x8740a58b87024a 0x129c4ed8517013a 0xff43788769006e 0x19ac3b9805f13aa) (w 0x101c4b687470ea2 0x26ec02989e113d6 0xde09f81d31056 0x20ac01b81c71135))) (q (q (w 0x38a01bc5550ee6 0x27601b89e70f42 0x1d2a071c33d066d 0x1e8404e89bb00f6) (w 0x24ac02f803713ce 0x385c4ee40378ee6 0xdc4ee860f006e 0x15bc39f8490806f)) (q (w 0x277c043805e80f7 0xa46e44087806e 0xfc46c80a70402 0x14dc07f832f0866) (w 0x4742b985150326 0x2094683896d02ee 0x1fbc55e81a318e2 0xf3c45588a110a2)))) (q (q (q (w 0x2f7432582d70792 0x25342d9892b1cea 0x277c4eb89e317c6 0x1fcc4dd8087006e) (w 0x1d5c4ea8be10c2a 0x17c4f5865b13b6 0x29e02989e6813b 0x2742bf85b31255)) (q (w 0xdc4ef865b13b6 0x38e204ec45b13aa 0x77a08ec7f30f72 0x117422b88d90a0e) (w 0x15d472485290b02 0x37da092c98b0ae2 0x279c0928161010a 0x26ec08e89e100a6))) (q (q (w 0xdba09fc09d0fe6 0x21409f84411c5a 0x14c4f3812502c2 0x1fcc4dd811d13c2) (w 0xdbc0534085813a 0x111c018844113c2 0x1d4429383ad0d62 0x262c22d856f0aea)) (q (w 0x21404e87f31376 0x278422d807a8063 0x17c3b489e700a6 0xc43f9809d1376) (w 0x141c56d809280f7 0x1c4164896c8127 0x242c0a487f10652 0x12041b785111c92))))) (q (q (q (q (w 0x23640498e27005e 0xeb44f584f519fe 0xc404e89bb19aa 0x1fcc03d819b0afe) (w 0x214495803713be 0x22ac0a4848a8127 0x115c3f4890b1c92 0x11f427585070a22)) (q (w 0x2744dd898b0902 0x1ec0cd857f0062 0xdc4ef87f300be 0x27aa018c0851256) (w 0x213c4558bf90b1a 0x1f9c3f687ef0d7e 0x15fc4eb89e3031a 0x17c0cd808701aa))) (q (q (w 0x19c5c1803713be 0x41404989e10062 0x2744dd808700be 0xc6042892b0fe6) (w 0x1354284842702b1 0x120423e890b0052 0x92c4ed806700e2 0xdc4ef805f0062)) (q (w 0x6440ea8e9e80f7 0x39340178b94810b 0x213c5a340878e7e 0x25c0c7894d0fda) (w 0x164043854f01fe 0x21401488570902 0x15f4029832b13c2 0x92c4ed828913ba)))) (q (q (q (w 0xdc4ef805f0062 0x2bc44ed402980f6 0x17c12580530052 0x279c018803713be) (w 0x13341d940298192 0x2f145f783cf080a 0x15f43e980d50ed6 0x14e30f87470eae)) (q (w 0x68c7348e63103d 0x21445428a83153a 0x1d5c45588a1113e 0x214469e40858e8e) (w 0x21e40f8af511fa 0x130c69d8b8f1771 0x24e30f864f0e8e 0xf6c1908b991cd1))) (q (q (w 0x36c459281a2812f 0x24c4148e33010e 0x278c02985cd010a 0x15f430f8a8913ae) (w 0xdc4ef8757012e 0x2c940d3405380be 0x155a04ec7470346 0x29e423884f158e)) (q (w 0x153425a85f502b1 0x30d4037818f01fe 0x3a40538d3d18e2 0x27404384c10b8e) (w 0x14c28a851d0a3e 0x2a245f1894d012e 0x275c4f187570c3e 0xa437889dd0afa))))))) (q (q (q (q (q (q (w 0x1fcc4dd824b13b6 0x17c01b89df0062 0x2cbc4f5405393d6 0x277c02f805313c2) (w 0x32601889dd006e 0x148c00b86e71b79 0x11942a6844911b2 0x17244a68553003e)) (q (w 0x192c6c580ff0016 0x227c074818d031e 0x15f44eb80c90fca 0x14c4f089eb0c3e) (w 0x26ec12589db0052 0xdc4ef805f0fe6 0x1ea005c03113ba 0x14c4f0800b0886))) (q (q (w 0x1fcc4dd824b13b6 0xc401b89df00be 0x27aa005c75116da 0x175c2bb85170fc2) (w 0x2c2c789dd1556 0xa601b89df00be 0xc630f87471cf9 0x275458f86df13d6)) (q (w 0x92c4dd802908a2 0x169455589dd1256 0x277c00585770b1e 0xe62005c05f006e) (w 0x39a40734029951e 0xbd40fc82b8806f 0x346c16784210836 0x17e2e68b6280a7)))) (q (q (q (w 0x19ac3b28ebf057d 0x1d7430c80e680f7 0x1c21d8b668193 0x7cc0b18334800f) (w 0xb2c118886c820b 0x269457081bb0372 0x47605081050436 0x2694092cee713ed)) (q (w 0x148c1dc80fc827f 0x2dc61782cb10da 0x269410680bb0172 0x290c0b9886c8297) (w 0x7840a5815993ee 0x76410d80a1013e 0x18dc617414b8146 0x5bc43641618c62))) (q (q (w 0x18e4617416382ea 0xa0c61741698c76 0x1cfc2918525085e 0xedc20889a50e6e) (w 0x7840f2814b1dce 0x27c05180a1134a 0x33606684e88297 0x118c185831100ca)) (q (w 0x6f40ba8017042a 0x86c14d81eb10da 0x5a405c814b013e 0x58c10741758146) (w 0x86c0b4817503b6 0x58e05c809f0146 0x5d60ed8159041d 0x3320c6c09f02b1))))) (q (q (q (q (w 0x135406d40cd80b2 0xc4418280cd00ca 0x5c0c682150616 0xa6c0f5886d037a) (w 0x27c051821b02ea 0x8c2032c0b90296 0x27c10d830502b2 0x5d62fa8b40819b)) (q (w 0x32c02b831513ed 0x32c06680da8197 0x138c0b081630172 0x52c0ba8c2f09ae) (w 0x19603280a30436 0x1944368a4313ed 0x5641064065813e 0xb2c0dd813f0197))) (q (q (w 0x27c05089a500ca 0x52c0ba8c2f0176 0x32a032c0a30436 0x21b405b81d70436) (w 0x49404f80650252 0x1aba032c0a1134a 0x32e39187710cce 0x32c6b581491935)) (q (w 0x2fe400588a1150a 0x26944fb8ee71b7e 0x145c2bc86150142 0x28cc0018a510bae) (w 0x28c0b08a3f02d2 0x472032c065144a 0x2e41cb886d00ae 0x3b9c02683a30b52)))) (q (q (q (w 0x5a40b080a1134a 0x19449c81050146 0x30e2032c9f7013e 0x1d945a1835903ca) (w 0x2dc61782cb10da 0x2844d280bb0172 0x28e032809f0146 0x6e4436817313ed)) (q (w 0x86c0518213042a 0x2840928065013e 0x36fc5284065934a 0x8cc2fb809f947e) (w 0xb2c1db83c103da 0x2e4032821b134a 0x25404f40a38416 0x2c09189390bee))) (q (q (w 0x32e0948a25024e 0x1e5468e84cf10ed 0x214454e841914de 0x1b0a066c8f111ca) (w 0x1e542678af51e0e 0xc7c36140db94de 0x3a643e3411d95ea 0x2b5c519811d0c52)) (q (w 0x3945c384190056 0x23f447b88f910a2 0x1cd4066836d01b6 0x283c5258a8106ce) (w 0x300c2f08dbf147e 0x133c37b86c28057 0x29bc3ca841906da 0x1f0454e884911e2)))))) (q (q (q (q (q (w 0xdaa066c8311616 0x300c2f080cd0056 0x28ca015ca0f1496 0x3362bb857b1c92) (w 0xac3a38ad71465 0xf246df8a3f019a 0x7b45298a510eaa 0xb340658b370202)) (q (w 0x86c61785a70146 0x2ec1fe81b900ca 0x289407880ff0416 0x2c09189390252) (w 0x11d425f402b824e 0xedc06e82cb05d6 0x142c0f6866305be 0x36fc00540a3812a))) (q (q (w 0x29441f48bce8197 0xac0518a3f0196 0x48c0938a251272 0x19410d89a50252) (w 0x82c05c80bb0372 0x2a7442e8a328057 0x2b9454d88e519c2 0x294451f8a5307fa)) (q (w 0xf241f485c9012a 0x2e401581e703d2 0x19410d89a50176 0x135c617402b8372) (w 0xb7c2da80d90962 0x28e4d281e703d2 0x5a42c880031465 0x86c107806502c2)))) (q (q (q (w 0x32c52840cd944a 0x334300860b147e 0x19410780a303c6 0x1b52066ca250436) (w 0x144451f8a4f0afe 0x13ac49c89c90a1e 0xb7c06980d9011a 0x24e406681ed0792)) (q (w 0x4a40918127144a 0xac10786150146 0x6e4032821b134a 0x5b44fb402b87fa) (w 0x27da015c02b0147 0x28946df89390b52 0x2546178a3f0c0e 0x2c05d82110b6a))) (q (q (w 0x2e41f48a5107ca 0x269410d81b9041a 0x3967318804819b 0x145c3a38a83153a) (w 0xdb4619853a8203 0x174408088e510e6 0x15ec28b87571806 0x28cc529849d0a16)) (q (w 0x36fc51f863502c2 0x4a40918a251272 0x294406681e901fe 0x2e41f283e90016) (w 0x28c108820d0c2a 0x6e4032821b134a 0x182c04f40a38056 0x30bc5128939012a))))) (q (q (q (q (w 0x2c09481230176 0x79c108820d0b6a 0x28c3eb81ed1542 0x19410d81b90056) (w 0x21b410d840c8057 0x1bd46a2409f8056 0x175c29c8bff157a 0x46c08481448147)) (q (w 0x51c1b085790146 0x5840b48a3f1466 0xac436803f013e 0xfe52987570c2a) (w 0xcf40dd813f0419 0x41403b80d301c6 0x2dc032821b134a 0x24e203bc02b10da))) (q (q (w 0x58203bc0771b7e 0x293c03b8a3f081a 0xac436821b007e 0x19242758078807f) (w 0x28fc51985d70af2 0x2b1c04f816102d2 0x19410d803f11f6 0xfe30a802b10da)) (q (w 0x28cc032c40d02d1 0x86c01f8a510006 0x19201fc02b10da 0x28cc015886d0436) (w 0xe42015c03f0a2e 0x8fa01fc27d025a 0x398c2f640659636 0x28ec0128a2c80ef)))) (q (q (q (w 0x27e09c8aa280f3 0x1f62051c0111281 0x12c6ca40b78e4e 0x2ee31882328173) (w 0x1322066c83d0d9d 0x34ec397872d0ace 0x370c6778d0718f6 0x6240a7861b0c4a)) (q (w 0x5e40b8823e81c7 0x41622d8ba88203 0x4760058c370d3d 0x48e14286911881) (w 0x2552092c2bb0db9 0x372096c5d70bbe 0xb0448682230a1e 0x25bc14e88f110a2))) (q (q (w 0x1d5c339876106da 0xaec3a58a010f46 0x1acc75f85c113fa 0xf5c12b868705c2) (w 0x2c33581a513fe 0x1b6a09cc751074e 0x19ac71386870892 0x5162598480827f)) (q (w 0xc0461287c313e5 0x37543e0844b11e2 0x153407f835b06d6 0x263c4f685ef0a46) (w 0x1b7c12089fd13f2 0x19ac34a84af0586 0x1d2c3d18299174e 0x1d441d3800b07ae)))))))) (q (q (q (q (q (w 0x52e50089ff0eae 0x3fc1b68b4b06d5 0x3bd41c288070d66 0x1e8c1eb87570296) (w 0xe9c005874b13fe 0x2e9c26f82411402 0x19ac3a882990d2a 0xe1425d84da8297)) (q (w 0x740e880831dea 0x52c00889f30fba 0xa645d3869509be 0xe9c1d5898f0cd6) (w 0x52e0fa89fd0ea2 0x345c00e80ef0e89 0x444f987dd0a42 0x1a1c09f87790f02))) (q (q (w 0x1d2c33581f50296 0x4e43a883a70756 0x13942b740ef93fa 0xa8422d84d10a52) (w 0x19ac3ee8751003a 0x1b4c4fa8da11a6e 0x1a1c25b86db0f3e 0x4e43a5866b1c4e)) (q (w 0x1b4a09fc0ef13fa 0x4fc14c80ef158a 0x27ca0a5c66b0ea2 0x30944b787c301a2) (w 0x1f0442488f11b9a 0xf5c3ab836b1616 0x1b7c0a589ff0f46 0x90412e82990d2a)))) (q (q (q (w 0x3bc4f88ec7027e 0x27b433589fd1402 0xeac3a589f9131e 0x3463a883a70016) (w 0x119c54e814713e5 0xd641b288c11062 0x148c5d38745068e 0x7d4120829900f6)) (q (w 0x1b9c4f88687070a 0x36846df86df0e16 0x28044ff89f507ae 0x3443ce87a1057e) (w 0xe9c539800b0272 0x1d443a5898f0cd6 0x1d440bf83ac80f7 0x1acc37940d180f6))) (q (q (w 0x3be00583d716be 0xe1209cc7a30e95 0x2dc44a789010b0a 0x3fc2eb85df0712) (w 0x1f0c1b5878f10a2 0x9044b788fd11ee 0x1a1c37d8147059a 0x1b9c500868f16be)) (q (w 0x24b41eb81390e16 0x27d46d086df01a2 0x1d2c4fc89ed0cd6 0x27cc03d89bd0ea2) (w 0x1a1a068c9ff0016 0x17f40988197105a 0x30c143413f844e 0x12b43b084af0412))))) (q (q (q (q (w 0x30e3a587a10cd6 0x200c32180f903d9 0x1b6c24784930976 0xaec7438b5f0b82) (w 0x4d4113813f0186 0x34432287a1075a 0x1ec3a8874b0cd6 0xdcc1b881f08187)) (q (w 0x1b6c25d84b71c4e 0x12c77a40d18b82 0x7c40f58763037a 0x116443c40f9843a) (w 0x3e430085f11dea 0x19ac343837306e2 0x3e610e875100f6 0x1d843778b791325))) (q (q (w 0x3e406882bb095a 0x1d4403d866b043a 0x253c7768bfa81a3 0x2c9c4b780d119a6) (w 0xcac1d489ff1402 0x145c03d89bd13fa 0xd745b689f10af6 0x1e8c4f987510186)) (q (w 0x3046d740d18e96 0xd44221826306e6 0x263c06887510cd6 0x148c1c240c18186) (w 0x17244f883730a9a 0x1b9c3e98e7d0d0e 0x36842be86df0e16 0x27d43ab87470c3e)))) (q (q (w 0x2db406087a11402 0x19ac4f980c306ba 0x38e44ff874b0ea2 0x38e436940c180f6) (w 0x1ee060807b0a5e 0x2ef437684551de9 0x27d43ce866b0886 0x27c43a580c10f3e)) (w 0x163c369407b80f6 0x30e03d80c18b32 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16979255381),(2,8412530502476195242009),(3,56826890406608876870208538064197984275),(4,16980386005),(5,1474612),(8,139100301754455),(9,119860593524869),(10,3910993503941611020297),(11,119860593524871),(12,15369429173),(13,119860593524883),(14,80273342496881),(16,16980517077),(17,9335083949870810562728),(18,138546787311701),(19,572010483016966175),(20,1071961177201098902),(21,4624941558950696396677753244131381),(24,38388006954232194915819605),(25,824256600089026710),(27,63478344428853673977804474390552494158),(28,8412688191692588884104),(30,13356032097),(31,8855468580862604755113),(32,5213173547063971396971955467075732),(36,2271892346101135253292024943034417),(37,8302025743848468381855),(38,6752292051881731285145),(40,1062975418825867432),(41,7708107969098552885788930797436951),(46,1416267480067731806711405138594500303248556073),(47,20771459338869648335870904060812476462),(48,7342659926432953974919),(49,1071980968544747697),(50,72543519138706971681767556),(52,239478005787934450384122348007130549248801004790628356),(54,9298244473027109249109),(57,119302783664152),(58,51177428023221085351094015532831129604),(59,4259907860301326890323225301652524952449597516),(60,138552828133500),(61,15369699510),(63,76472528052456167981727903),(65,1139529467276009619),(66,264157561987833422889238650731819395501553453434945577),(67,172884213855163226060301536860636021375020),(68,12282306710),(71,46525130005793181651845893468849430553),(72,5213176019620020540177033636921441),(73,871548175553122929538616672335),(74,1013431426018943123),(75,563017030408970281),(77,1207024624592855044),(78,4686035998007800225833),(79,972894631594532997),(81,810731504132612120),(82,828757450534731909),(83,11843381705806428430415),(84,14564114528),(85,16913277052),(87,9298244506568187371644),(88,572025879401029680),(89,16912449632),(90,124828343131208803626451031),(91,38388006895661207014055961),(92,4868335444393043154981467324670064),(93,9224385467181551575197),(94,1139532216055480348),(95,132499607658585),(96,16980320438),(97,16980418742),(98,1720444884026662943),(99,968354193227153521),(100,945824577762739352385368997932),(101,810716658913681433),(102,479174070493839378320782106386736779304980),(103,14906410433264648798261),(106,563005484932898857),(109,285857938298936282707408083334315654616395251412582444),(111,1012719580189832895336810749972),(112,3136185199805092503558),(113,171563035081623291670136777331021963656744854201981288281696051220),(114,520008283728189317665966598707363369861196),(115,945824577910340334819348168748),(116,10330573045876064985095),(119,4645231402541997838261308355215401),(122,8855468580862604681348),(128,1080982120351064196),(130,118761685909637),(131,130857253134505),(133,14906410433264178659369),(137,8276094665860639745236720230613017),(139,11073994836),(140,562998337637621789),(142,954862087518232597),(143,14429905065),(145,4848030748240615400590401080524932),(146,1135037413527748783),(150,954848891298914397),(151,9335133490566223274141),(156,138554573062360),(160,4259926916113732473629949091446382771269042207),(161,954862087519273109),(162,1067471872701530248),(163,14093884498193632993367),(168,138550747037720),(170,2150098845115095135554319323021316),(171,92368641335345),(173,25994340227052891329839108),(174,9335011857088776478873),(175,14497013941),(176,8412728730136951906404),(178,472931481980879768735829368852),(179,968361341327933585),(181,1126025815756857522),(190,4340876412918536374530706005606533),(193,125356607307800),(200,120960574963908),(207,138554371768461),(208,876630),(209,175930383654953),(211,115457101809206639528173615),(212,549700692145365843257385468049),(213,76169374120719644240347284),(214,72543814322644249809649800),(215,9482711940157450535048),(216,9335047913926496157736),(217,100615985438855),(218,31435318121604709032820753),(223,1507481),(224,8191196642473344655502),(226,314474553079768624539433107541),(228,130856313856183),(229,29319698144468880494632980),(230,762636354053312221766629105700),(238,62870636581021727692275848),(251,124259243835560),(253,56826890384325351663245848865652416516),(254,8412679160296561352741),(255,21104029996758604115383481038377574422),(257,1085468676608802961),(258,1076430136439865375),(259,72844532914822791717707926),(260,131957436063918),(268,130855172759687),(271,14094442945647475433566),(272,4685896367176086364180),(274,1085493419445952708),(277,21104030026474001278033409915893530653),(278,120410952949913),(279,62870599741582824055120008),(282,548888),(283,119311306506264),(286,101167352012950),(287,131951194325124),(289,130870057134768111030018056),(291,117661972979867),(294,126034501659974902867107860),(295,118761215631495),(298,65289927305011954787475618),(300,100617462030469),(301,1008889885388103765),(303,16980418723),(306,810742502202318980),(307,855784546662342809),(308,2109588490735531964998705267933191),(309,1026919682362613892),(310,1026919682631049348),(311,1013428677709635717),(313,8449626720235536687237),(315,9334863232798682423321),(316,499938592508919812),(323,819750800968704134),(325,436899197473169428),(328,279807698323486957053413761044),(329,3434717673673645988339221014867557638708862996),(339,6491133728864293958913398409502745),(340,15369265276),(342,567642167764628043597491691458048284762148),(343,1002765587886708778216215642178),(344,986407080079646870),(346,1008926177124515936),(348,38085074311363110877102110),(352,175929444237329),(354,106390158035981836896362576),(355,120960574947476),(357,102266259734690),(360,89464348029139843910148101),(361,6752269528384962347140),(362,572017632124207135),(364,1013428127954034847),(367,105016045478050),(372,16175087823),(376,7858997551683439206424),(377,89471357805394803795492870),(379,15033171992),(385,16980517079),(387,594274089346039146732810502280),(388,14942159966420623998980),(390,819747502366515334),(391,131956563624134),(396,562984041838952484),(397,15973785726),(401,15101288663),(402,11601985134575102067218749846536012806131330220049),(406,5111761500557977263646859477811368),(409,3247018799279936577555),(412,12282306713),(415,11843318662559812943920),(416,2810177),(417,63477776521383864889066910461387800620),(422,37726326880086753992240702276391127495024933265412),(425,123153289052247),(431,35666780062882015691833363),(432,38388006895679902000398389),(433,100617462030486),(438,1711436586065690677),(442,101166412497031),(443,12987467175982525038680),(445,37782510914158511343714324),(446,115460680878399298263294048),(447,2542576264914531393658427483337208278369362068),(450,8707894651365021622478),(452,175925887311889),(453,1000293939306801620494588444716),(454,77380587593326032971948189),(461,72845086366692845712285844),(466,6247244631740855176926266120110086),(472,12618144956902229598275),(473,4132570614954423861292),(474,118211795779732),(477,13356032126),(478,124259243843719),(481,12987079838376420573215),(482,11806997163453323280444),(488,1387177408666705956),(497,792371089822713911855370592297),(498,851279847053607069),(499,9298289548613519884462),(500,1139514621251829917),(501,1745080),(502,113812608196753),(504,32039670540121858879045636),(506,14429888681),(507,138551150149788),(509,855784545655636115),(513,351319804805693444),(517,30527664611779644701933609),(519,50175107423899381182103574),(522,8458022326779394266463513256206342),(523,2287666510257906286612),(529,32040223973969267557703684),(532,56497301582354343386311253714786779218),(533,887298196832829572),(534,896305396087570564),(535,950348591616016516),(536,124804368744580),(540,1459212463857246212),(541,3911115110478942625798),(551,1026937276964839556),(554,1139531116745236676),(562,990910679572783251),(569,633898146602641133521081893032),(572,1157563651021733984),(577,76473007717332334281031812),(578,232759326963686727464719138836),(580,1017922379652071575),(586,1139528367697231896),(588,986377388634980484),(589,8302016736099391078512),(593,100066027610165),(594,14429888665),(595,15168102535),(596,37782916756040584928862237),(599,131957435981998),(602,972894631594926228),(613,16174932134),(616,1080995317578129614),(617,828762948898046100),(620,8855464100354936438982),(637,8191327264454925869188),(638,1013428127551381666),(646,1026939476525056207),(652,37782326460230224746815508),(662,981902380739747986),(671,309521885453440574231402430484),(680,103367843486943064869093427),(683,124834577955048838709043279),(685,26598581879521260127551496),(687,12617996333166656798742),(690,3246865667546287382536),(691,11363649242107862130708),(692,7969952822025636069509),(693,14496899225),(694,1384601),(704,950348592085876873),(705,123709354033357),(709,2865973825606675486873810781487453617585946648),(717,855785096552530055),(720,12987016787981637427277),(725,6641530511650326749316),(729,14429905049),(731,123160269267102),(736,138554573168781),(737,8052809885671291033511786916814866),(739,10367642179909664301135),(753,210014640627806),(757,175924880678941),(765,8276094662233603991441754926104605),(767,104465887043719),(769,828759099802173573),(776,623989487689483388551901184148),(777,118761148522632),(784,125908914118852),(785,572017632325533727),(787,855784546461016199),(790,14497013913),(791,103367511432038939214684179),(800,100616253898804),(803,14161354887),(814,1139528367697362984),(816,100616656666774),(818,31435797858561011438977065),(819,104465887043753),(823,3726481021160592318493),(825,4686036011753104908319),(826,68010158000121807321170079),(831,4169419053360532922388),(833,1711466822836895851),(836,125909249327237),(839,8707894651362471116941),(848,8855468580312580432006),(851,572025877991751711),(853,3579091739248066789424),(856,7932987261437885997188),(860,10330613577174004998166),(865,2271899778577775274351287710793772),(870,9335183037306936590498),(873,139102583947446),(875,11843381719552337100862),(876,572010482547023901),(877,1135039063399170220),(882,3910993502291739598854),(885,12282175572),(886,8855455087657519448161),(887,131957436039342),(892,115460754273544282974199902),(893,572025878662783007),(894,7895918115861831000198),(895,14094316844858378993774),(896,100616656683144),(899,1335382),(902,1966243),(909,15369674915),(911,9445818447611515347106),(912,968391031094960290),(923,120960574963860),(926,279805884196617546836234895368),(937,4612122919274128515092),(944,131956764688550),(947,138555311210682),(949,38388006895682650980933692),(954,309521885785468468857410125844),(957,116556622159956),(958,833265998501306502),(962,9445872508951535714472),(966,126035128835757662777286697),(967,15385147558008749203492),(968,30528623964068666933452819),(971,55617340012335923540820094),(973,132506520838351),(978,118761216065545),(979,544758907212818263323842863244),(981,9298289548613520146631),(982,131957436039341),(983,138554573062357),(984,1751958533056086060),(985,1823994134176776196),(986,1842008532686258180),(987,14294614040),(988,1499289),(990,1076479072627450006),(992,3547445),(993,6267579042081335271672296522612780),(994,544750442628953971534915158044),(996,114859316868455835258814484),(997,968374535333118078),(999,3318029),(1000,995412629462950021),(1002,1013428677844287695),(1004,11363757328497979400217),(1005,128452353101016640017170444),(1009,15237582629114894729278),(1014,3514649),(1015,3547417),(1016,7932933216593492828311),(1018,3318043),(1019,38388006855147505152417817),(1020,3416349),(1024,7896017197252722999317),(1029,38386973855493776128262164),(1030,262463237929012188375112933380),(1034,13134969046789176180772),(1035,257522056795314155897917480965),(1036,4612194984564613259293),(1037,3547433),(1040,8855464094857109856454),(1041,14794766178158820032578),(1042,1819512527466643500),(1043,1842030525603495980),(1046,623988277361495025147052269716),(1047,11363649245956354228265),(1049,963862685744357416),(1050,123160269340877),(1053,8338905703603208847529),(1055,1017931177758515355),(1056,8855464100354936463572),(1058,1017935026518900883),(1062,217903139613466045104141926420),(1064,3547457),(1065,1017933924859789459),(1068,1031424931928596630),(1073,14020097521898996146268),(1075,15369691302),(1077,756685010740740136),(1079,562996686222655517),(1085,1017933926738911410),(1089,14295572633),(1091,10330568541176254898196),(1102,80273342496894),(1105,1085498366039531569),(1116,963850593599782998),(1120,100065357119620),(1123,684627416702812184),(1128,1008886589873487968),(1135,6752192951796724375576),(1139,1126024165952250003),(1154,124809670992077),(1155,126034354072493372836585513),(1175,8301958157414907936913),(1176,138548934582325),(1193,4612194980714644938793),(1203,101166344372248),(1214,2097377),(1218,307042076661112988414421516332),(1227,972895730300788883),(1229,123314344747336099095494722),(1235,972895731307700359),(1241,9445872508950126370961),(1248,12214329375),(1260,1139543212245287080),(1266,212945635988693620552458354692),(1277,262463237744567271133242507268),(1286,10920940921525658525704),(1289,309519165886913842518499491881),(1295,3579051193653321211926),(1300,981901280825409620),(1313,959367336615452819),(1318,122406174390860263425384454),(1327,119860593524862),(1333,855785096552554646),(1337,12416524312),(1340,37783433354932895502188564),(1341,3416421),(1345,3383639),(1346,3416445),(1347,37783433354953239219109976),(1348,37783433323428041827483725),(1356,17181368501),(1358,3383679),(1359,4686035995259021262879),(1362,118761014304901),(1366,14563311640),(1367,14563409944),(1368,7822131103828367581207),(1370,3121473),(1374,3416405),(1376,14020088513050473963580),(1377,124258102993065),(1378,15168364710),(1379,3514721),(1380,15089828501747556081668),(1385,118761685926038),(1386,3449173),(1388,1008926176990257248),(1393,1445688469291827220),(1394,1711437685778513980),(1398,3246897199340480282644),(1401,2097365),(1402,262470492037476332793191841836),(1411,9335025395928627650708),(1412,279803768798005822050959261713),(1413,3416373),(1415,12544182334724164321300),(1420,29319845722927821866172436),(1421,972895731106103431),(1423,130855172759721),(1424,9334881264245931221140),(1426,3137857),(1427,572025877991653407),(1429,3514709),(1430,17181352105),(1434,1085486270740832391),(1439,101166882300039),(1443,175930249445405),(1447,1720444885033213983),(1448,4169419057209629024276),(1450,14020097521897922011165),(1455,8707894651362471149736),(1462,12415565848),(1474,837766848812695697),(1475,3449175),(1481,175930383663135),(1485,12819210398),(1486,175929444237353),(1487,9298240002969432588484),(1490,3449129),(1491,15369552038),(1492,118761216065669),(1494,1724948484660625468),(1495,76171182104325592368906373),(1496,963857191877664901),(1502,139103590695117),(1503,1135012122142802076),(1505,103366375415941),(1512,1126024165750956215),(1514,1715924790651093080),(1517,972891881875841157),(1518,37783433305411993916342332),(1520,972895730301067411),(1521,4612235510914550005789),(1526,1843384),(1527,292183169190877665041144496198),(1528,60150848751903525773131908),(1531,4686035998007800537158),(1532,12987070831177568526361),(1534,38388006850642804537008153),(1536,14495940632),(1537,4612100397977322299417),(1538,563017030140674077),(1542,102763306790159455443656724),(1544,17181630677),(1545,14497013929),(1550,563017030878797872),(1551,140751850356820),(1553,118761685704851),(1555,8707894651362471190696),(1557,14563655764),(1558,855785096552530095),(1559,1026940575633997924),(1566,123314603042287727034376258),(1570,15167725703),(1574,8412688191693260423366),(1580,1139540462795194525),(1584,1711436585125765173),(1587,314474553079800153584981114928),(1588,64079746868077093224218708),(1589,445709193639261111366344572953),(1590,3449113),(1592,1783483730447679532),(1593,828762948696719495),(1594,37783322674486047780020244),(1595,124523971592764575579807764),(1597,14610298737421724516418),(1600,279807093712985204193801928752),(1601,141295700902000),(1602,1261083218116026388),(1605,1391660665046990856),(1606,10920981453922841731110),(1610,828761849185280148),(1611,11363577184513824161817),(1612,103366375415972),(1614,1139536614974136484),(1617,139104395649193),(1618,138555311235258),(1619,1751936540138848260),(1620,1076461478293684399),(1624,4686035992508430155807),(1626,3481897),(1629,3246906206539735023636),(1630,27808540860944493880459284),(1634,38388006855147505152417814),(1636,8855121781692070961176),(1637,117658348167263),(1638,828762948696924319),(1641,138550680191037),(1642,1761464),(1643,1130522268155822230),(1647,3023129),(1649,1945608371512737872),(1653,12987079838376621965397),(1654,125906363752623),(1661,139102651064525),(1664,7674638256169058181253),(1666,17181368489),(1667,983009019246974761539977076761),(1669,14899929301),(1672,208924121587772),(1673,14020097521898996146236),(1674,8191327264454925795460),(1675,120960709206164),(1676,972895731106177159),(1677,208915598639163),(1680,122060220833942),(1683,846777347407683732),(1684,10330573044776553357317),(1691,15369314437),(1692,15973785815),(1693,945892580172179116144766681167),(1694,175930384293947),(1695,108312969494662),(1696,8117535766419792887836),(1700,14430150806),(1701,257518126310462717474587705352),(1706,14093884498194169970782),(1707,1819512527466668073),(1709,132506319249583),(1710,981902380337037398),(1711,3246906213136804790292),(1713,972895731106373767),(1714,118761685909640),(1717,292183169190877665041144496150),(1718,8412562074958963245224),(1720,8892299018614703702167),(1721,3246906202691444310033),(1726,855785096552530089),(1729,2576128491667288936085707345477676),(1732,314474552489441284034929344532),(1736,29319919509901364233928712),(1738,1080983771162443888),(1739,68915560935102388437680260),(1742,8412688191692588777604),(1744,15973761121),(1745,15167512673),(1748,16980517048),(1750,10330573045875393896456),(1751,15839568068),(1752,14093884498192559169598),(1754,7969961830873688367239),(1756,125907370434695),(1757,1031425482019979399),(1759,563003285439946777),(1761,1585320401457315917),(1764,14430109892),(1769,37783285731457754704044054),(1770,137454323122354),(1771,563012082606710825),(1772,990910679573217413),(1775,17180901400),(1779,990910679572783237),(1780,4686035991409052844061),(1781,572025877857550365),(1784,8449626707038980866180),(1787,118761685811336),(1791,972895731106570390),(1792,1139528917520588948),(1793,1139528917520195732),(1795,16175079640),(1799,1080994217999245484),(1802,2097367),(1805,1139528917520195737),(1806,986407079945396372),(1811,15369535652),(1813,1878034033519509524),(1817,1819524075560099884),(1819,38387453493361539205955646),(1822,16980517080),(1824,63475357754257671850197139),(1828,999919528296767638),(1832,84628054391816724358004743),(1837,14295687321),(1840,98967322140813),(1841,7748727257969816292311925057536079),(1843,175930249560117),(1844,1711436586065633325),(1846,131957436039345),(1854,314474553264276597673174958165),(1856,123709689569415),(1864,15100993717),(1866,11363649242107258052628),(1867,10330573020586223763473),(1869,2072801),(1877,1387137825308483604),(1884,1135026966690889852),(1889,981897982156013608),(1891,819754098429173781),(1893,1711436585126035509),(1896,1819512527668027438),(1897,8264952076524132671509),(1898,8855247886883912065045),(1904,10330573045875393896468),(1907,860288145685758111),(1914,119860593524918),(1920,8264965591174996852832),(1921,15089819494548301324294),(1935,702645113209921557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1465863 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ca068c0a900f5 0xcfc21040cb8196 0x2e1c2a8836481f3 0x51c47e88f90f82) (w 0x4fe2c7807a826b 0x15dc4f880311401 0x1b7c06189ff00f6 0x27cc33580d11b42)) (q (w 0xc603d8599027e 0x1ee0d18ed10215 0x1d2c057858f00f1 0x3462c78c228187) (w 0x2bc25380790856 0x1a1c01d82a90cd6 0x3684061870b0d0a 0x1c4441d40af8cd6))) (q (q (w 0x19ac1d08d050187 0xa140308db88217 0xd5c18c8d3f07fa 0x90400c800b068e) (w 0x2f8c2a287c480c3 0x5b40798ccb12e6 0x3ce2bb817101d6 0x211c09fc7290fc5)) (q (w 0xe4c1fe8e670632 0x1846dd842b01e6 0x90408b87570df6 0x1a1c028868f0076) (w 0x1b7c38587490d0a 0x36fc3358da10216 0x11ca028c0190016 0x19ac6d080190216)))) (q (q (q (w 0x3ce429801a80c3 0xb2c07984470855 0x356c03086cb0d92 0x129c3358da10dce) (w 0x2882030c0510cd6 0x23942918a9d028e 0x21ec3b2836d0e8a 0x45c00982cb0eae)) (q (w 0x37c411286b30d96 0x1b7c0308daf1c4e 0x368408586e71ab6 0x640058dbf0cd6) (w 0x255c10d897480c3 0xb2c365847281e7 0x356c028806106aa 0x643358da10216))) (q (q (w 0x14438d899880a3 0x14600c800b1b7e 0x1a1434385471059 0x23fc35985c90436) (w 0x24841c4836d0ee2 0x23dc5f18851150a 0x51c30f892311fa 0x24a44a187570df6)) (q (w 0x2c2bb83d70b3a 0x52e375893280c3 0x51a030c07300c2 0x1b7c3dc8943175a) (w 0x2c1eb866b1b42 0x24d2039c5d70032 0x184039814f8b1e 0x42c02880190dbe))))) (q (q (q (q (w 0x1ee4057866b1b42 0x13ec39486fe80a3 0x51c3e0893506ca 0x1e3c57288f711e2) (w 0x18637d892307ae 0x3fc49a87c306d5 0x148c69f854d077a 0x24cc49083851486)) (q (w 0x1842e485d70bbe 0x24ec4a186fb1246 0x6400583d7046a 0x1a1c01d82410472) (w 0x130c36140618cd6 0x2b1c688876f0c9e 0x10942e685db150a 0x4d43b588f711f6))) (q (q (w 0x1d5c2be81470c3e 0x5662218a2080e7 0x15c40b1c5bf0ecd 0x34fc1ab85291baa) (w 0x1cc0ac83bd0d62 0xb340308dbf022e 0x8e4120803b057a 0x1c2c342868716be)) (q (w 0x144609862d0e96 0x1bc437380af07ae 0x1b7c00c800b0cda 0x1882028c66b1b42) (w 0x19ac1398baf089a 0x18633588e7047e 0x1ce32280510271 0x3b2a057c6db16bd)))) (q (q (q (w 0xbac0f7812d17aa 0x228208bc6b30b82 0x7bc096864b0f1e 0x1a1c347824105c6) (w 0x85c66580af022e 0x1a5c27184e70706 0x10fc23586ef0c1a 0x3ec19680f110b2)) (q (w 0x15dc3358da101ee 0x166403c83d706ae 0x1e8c682874d00e6 0x64005864500a2) (w 0xc3c24780ae81e3 0x1d143b387ab057a 0x19ac6d0801901e2 0x1443d18d0506ae))) (q (q (w 0x11ac5cf40f18c8a 0x3c424b8493061e 0x14433584a7047e 0x3c6039858f00e6) (w 0x3de5308dbf1455 0x3ee6df877b1839 0x24a207bc0f7127d 0x2c2eb8dbf01de)) (q (w 0x270c19580fa81df 0x98435980ef1266 0x1a2407b80791b5e 0x166469b858f088e) (w 0x14403980f10b4a 0x14600c800b0cd6 0x255a039c58f1bed 0x34c4ba83d50436)))))) (q (q (q (q (q (w 0x33b4189862301f2 0x28f437684eb0a26 0x2c240847d095e 0x368436f86450032) (w 0x1acc3358051177a 0x1c12069c0731b5e 0xcac27b8e9719be 0x107c047897481df)) (q (w 0x255c42887ef0436 0x1c141ea83d311aa 0x244c1958a0701f2 0x23e08a857f01de) (w 0x1f041538d0701e5 0x3c650388510fde 0xfc464b806b1915 0x3c443e853b0e6a))) (q (q (w 0x13cc276842318f6 0x4c2d38307011e 0x7c22c869108de 0x15fc0778913140e) (w 0x23e36f8a21022a 0x11ec14085010ddd 0x3bc489808f0d2e 0xcac08a857f01a6)) (q (w 0x1cc32e84951442 0x3984130802f0d66 0x111c3448daf0482 0x446d086df0cda) (w 0x2c3358051177a 0x15944ab408f8032 0x35c06c80670436 0x2c64255898481a7)))) (q (q (q (w 0x2c2427b80ef0c32 0x398416e80d31226 0xb2c1668c9d0482 0x130427184e70382) (w 0x5b401986ef0412 0x4542bf862312ea 0x28845038a3d0656 0x19ac336865d092a)) (q (w 0x4412f87690dbe 0x3441ab80190016 0x23c241823f0866 0x129c0288da10032) (w 0x34dc07a40338cd6 0x1ef2019c0330742 0x335443384d1070e 0x6840198a390b1e))) (q (q (w 0x19ac6d080190022 0xc43dc803100a2 0x166460980228067 0x14433580190066) (w 0x328c3c240238062 0x6402880230f3a 0x14a46ea40238062 0x19ac1de8d3f06ae)) (q (w 0x1460858c128067 0xb9c132802f00e5 0x23e00c8daf1c4e 0x402068c2bb015d) (w 0x335a069c08f088e 0x2d7c01982bb095e 0x35e00c866b0d0e 0x292430a82d512ed))))) (q (q (q (q (w 0xcac15a8e490562 0x12ba077c9c7148a 0x1e7c057830f0576 0x1ef406b84b701de) (w 0x34e436f858f0e96 0x64335808f01a6 0x255a047c0310046 0x28e44e28a211032)) (q (w 0x21243978e2a81a7 0xf5c1958b9d183a 0x3be2bd84a881af 0x2582078c9c31296) (w 0x3c406b8a2b01de 0x32c2077c00b023a 0x250c49188df0656 0x3bc078c93f1252))) (q (q (w 0x48c06c822901a6 0x14b4123800f042e 0x139c03087450a2a 0xe041c1849709c6) (w 0x1bbc10483e71b72 0xaf417084af0ec2 0x2ac2e080af0576 0x18b43a8866b0f3e)) (q (w 0x34e359874b0032 0x3be51880110f45 0x2ac2069c4b701a5 0x3ce0c781850af6) (w 0x1f9c58583d706d5 0x3c4005811d01e6 0x255c195886e81e3 0x3c451c89c51442)))) (q (q (q (w 0x85c03380d90452 0x1d14123847f0246 0xe0c27184e700c2 0x8241f38db90702) (w 0xaf425787610dde 0x1a3c120803b0576 0x34c613868716be 0x19ac077879f0156)) (q (w 0x2c31687510e96 0x1cbc1b640618032 0x23bc34383670d66 0x21f459582410f82) (w 0x45428b853b109a 0x342069c3d70af6 0x10fc07784af0f3e 0x19ac0308387174e))) (q (q (w 0x1d443a5862d0032 0x19ac0a28b9e80c3 0x36bc1738265005e 0x28c2017ce270032) (w 0x105a068c0110f3e 0x1acc20386870482 0x50c10e8c1d12ea 0x17142df80fd0cc6)) (q (w 0x45429588451baa 0x11a45108d5d085a 0x110c21f844708b2 0x271449a83d70656) (w 0x18b4386866b1472 0x1d5c01780190016 0x2c9c49140d98156 0x25ca078c9291992))))))) (q (q (q (q (q (q (w 0xf5c07880d30d4e 0x198c0a1821d0452 0x37542e285bf01fa 0x10b400d88450a56) (w 0x10fc223845908d2 0x2c386866b0886 0x3bc05580d90866 0xc6c14283870702)) (q (w 0xbc03086950d26 0x18b43a5875101a2 0x35a017c0190cd6 0x11ac7698daf0d66) (w 0x271c52285991446 0x64005802f0b3e 0x3072030c66b0d26 0x12bc15d8b5f0d66))) (q (q (w 0x271c195800b0cd6 0x2cc5248757148a 0x288c2a0874481a3 0x10cc15e80d307ce) (w 0xe042478b9f015e 0x34434b830f0502 0x167c49b87a30e9a 0x2cc017866b00c2)) (q (w 0x8c04780190016 0x167c51840618062 0x23c0178061015f 0xbc2d280230062) (w 0x1860188023011e 0x168c37580031461 0x34400880ae81a3 0x64047802f00c2)))) (q (q (q (w 0x2762017c0310046 0x1341be40618032 0x2a741b58ed30b26 0xdb447888e50f82) (w 0x292451183d70eae 0x8e4120859f0016 0x36bc71386b30d96 0x2cc3358d5b0032)) (q (w 0x5aa026c59900c2 0x34c557408f8eca 0x167c3358a231462 0x2cc02684330b32) (w 0x163c00c800b00c2 0x1ac40b18d14809b 0x1a14343803b0066 0xce33582bd0d96))) (q (q (w 0x1b241aa887b0569 0x1e6c0198b5f0596 0x1843358d5b0032 0xce0268e071342) (w 0xf1c2de81a907ed 0x3b9c0e1876517a2 0x9cc41f403b86aa 0x13840e0821711a2)) (q (w 0x245401d82b509ba 0x23c41c388510712 0xdb434a86930c4e 0x1acc364870b06aa) (w 0x356c5af82cb1dce 0xf5c4e389a10cd6 0x288a01dc0190016 0x1a1421980d30886))))) (q (q (q (q (w 0x1d2c3a8803b0d96 0x28c435389770eae 0x19ac52489370066 0x18b403080b307ae) (w 0x13470380190016 0xd1c2a187448077 0x90406983651446 0x329434286870866)) (q (w 0x23c43e082bd0d96 0xf5c52485c915ca 0x23c56c40af8166 0x1b2438583550d26) (w 0xec0578b5f0596 0x24dc4d080331462 0x134316874b1c0e 0x19ac0178d5b00c2))) (q (q (w 0x8c01880190016 0xfc25386a08033 0x641d0810700a2 0x39b200cc66b0062) (w 0x2b0c34a883b09be 0x10c2011c27d0742 0xb745cd837502da 0x1d046be827d014a)) (q (w 0x2ec422783ec805f 0x1c340178ee7068a 0x32a46be86ef091e 0x104136402f8e82) (w 0x3ac5cd80318e1a 0xa9459f843102da 0x9f4654802f0c06 0x34145f681bf07d6)))) (q (q (q (w 0x1d046be811f0112 0xbe1d08c130046 0x3ac16e83050061 0x5f416987010556) (w 0xbc58f845f08e2 0x22401187411afa 0x34140df8bed023e 0x9f41d0870d1826)) (q (w 0x25e428b87f68047 0x8a017ca3314a6 0xfac4f840238032 0x209c08989f28063) (w 0x27c420283270b0e 0x36fc7338c1d1a7a 0x23c442889f913da 0x2c1b688ef158e))) (q (q (w 0x169449640338eae 0x28043d18b2d0066 0x27f44ff86b513ea 0x30400c802313ee) (w 0x191405440338046 0x24b2019c0230066 0xe9c065403b8ad6 0x27d401989ff0ea2)) (q (w 0xabc327403f8046 0x22ac06785a119d6 0x6243f687ef109e 0x2b4c2b781490c2a) (w 0x2c26c857f0e7e 0xfd422d8a731d8e 0x1b4c3a8856d1402 0x27e44f68019007e)))))) (q (q (q (q (q (w 0x8c4fa803313fa 0x2c1c4a7403f8a5e 0x2432020c0ff021a 0x13ac27b847f011a) (w 0x25bc36f80c4809b 0x31c13f8d190d32 0x172468b8dd9132e 0x1fbc54e88ab0c9a)) (q (w 0x342c30a85210fca 0x383a026c45b009a 0x9fc62c86990f5a 0x265c01380c70792) (w 0x18e468b896f0b56 0x111426b8ef50be6 0x614033807308fe 0x342c0a48041009a))) (q (q (w 0x352422d852119f6 0x640088a0113e6 0x27d4441892d13fa 0x27c43a883a70016) (w 0x1e8c0118033007e 0x113a013c0330e96 0xd425c842d0a4a 0x143c23f848101ba)) (q (w 0x307418b8647011a 0x2144160890d0446 0x25bc1eb836d11e2 0x27dc35a87570ce6) (w 0x1e7c50089ff0016 0x1c343a8874b074e 0x8c01989fd0032 0x11942274035804e)))) (q (q (q (w 0x37421684b9012a 0x2c3a01fc50f1a02 0x24bc4f880ff0af6 0x1ce405d8ef5120a) (w 0xfc5c280630376 0x10cc22c824f0446 0x11fc22d89f30902 0x3bd201fc08d0a1e)) (q (w 0x2ff44f885830cea 0x116c4f9803f129e 0x8bc23f8459095e 0x2434111808d0a1e) (w 0x25bc4288ad50582 0x344c33988f111d6 0xd4019870d0eae 0x27f400c89f70d6a))) (q (q (w 0x27fc1d3800b07ae 0x280401180271d36 0xec01987510046 0x2d1a011c0230066) (w 0x334c4a78ac1156a 0x379c232801c804f 0x2bcc3b487a28067 0x148c74040358c8a)) (q (w 0x17f4019854d058e 0x1d5c01385990276 0x27d41d68a010656 0x644fb8769006a) (w 0x5fc01189bd13fa 0x31ec00385c2804f 0x173c2ee8a8318da 0x1aac423884b014e))))) (q (q (q (q (w 0x187c3a3857d0842 0xb4407487b2800f 0x2a0c5d28c6d0c5e 0x170a01ac8471096) (w 0x227c3f78a830c5e 0x31c441385fb1156 0xf641c580350346 0x1d1c30f8007079a)) (q (w 0x4bc002894f0afa 0x27d450083ad0656 0x1a744fc89ed1d36 0x27dc4fe8023137a) (w 0x9c4ff817f0032 0x128c0ae896e804f 0x50201ac4211726 0x211c54e89ed1382))) (q (q (w 0x19e201dc84914f6 0x19bc20a87330d6e 0x25bc0ae894f0946 0x323414b80450076) (w 0x21244258a7b174a 0xcac124852f0d3a 0xd45008dd713fe 0x27d4500861f0e8e)) (q (w 0x27fc195870d1d36 0x8c4de89fd1bae 0x3bd201ac01913ee 0x1fc41168e011bfe) (w 0x1b645a8896f01fe 0x167400489f51402 0x128c4a785210752 0x26f46eb89ff1c36)))) (q (q (q (w 0xd44f9801913ee 0x27f4013892d16da 0x21445c940098046 0x59c33e896f116a) (w 0x19a423e80390866 0x1a740fb845b0116 0x164c500832b0492 0x27dc0bf8b6d137a)) (q (w 0x6640d640278032 0x116c39f856f0ae6 0x1e7c013859303ee 0x2db46eb89ff0e96) (w 0x8c4de817f0b26 0x2400c89f713fa 0x15d439f8488804f 0xd623086330faa))) (q (q (w 0x31c40c87a7129d 0x2ea435a80550972 0x27fc77a847f1b92 0xd432c86530cae) (w 0x644fb8e9b0646 0x116c2b9856f137a 0x163c0fb874b0e7e 0x27d400283ac806b)) (q (w 0x27cc013892d006a 0x644fe8023137a 0xd32013c00913e2 0x31dc65e8c750516) (w 0x942eb85790a2e 0x185c54340358006 0x1ac13440398eb2 0x30f457a8ac91e06)))))))) (q (q (q (q (q (q (q (w 0x13cc27680350072 0x284c40b8c81079e 0xcac6eb803581aa 0x1a744fc89ed125a) (w 0x942eb85790d6a 0x375c5b640398006 0x25c57a403b82fe 0x17405886e10dc6)) (q (w 0x1ad4195857b0eae 0xc01285d10bc2 0x360c2ae403f9402 0x11dc0338451141a) (w 0x14dc21984350902 0x23ac40d8a8315aa 0x1b8c27588f111ca 0x1d1c63388630162))) (q (q (w 0x27b40548a0100ba 0x1ad428b869d13f2 0x94195801913ee 0xe42bd803f0006) (w 0xc012803b125a 0x27b400489f1004e 0x27f400c89f713f2 0xd2004c023137a)) (q (w 0x27d44f985770bae 0x375c5f68cd50ea2 0x1a744fc89ed0d6a 0x96195801913ee) (w 0x944ff8cd50da5 0x27f4011852f137a 0x375c00540258012 0x24b400481be804f)))) (q (q (q (w 0x260048031004a 0x8c6eb89290c5a 0x2400c81831802 0x1cb453c40258b3e) (w 0x274a018c3d70e6a 0xd66eb83d71a26 0x198c4e9861501c9 0x15ec60185c90ba2)) (q (w 0x2f8421884d88073 0xe44e2845b1752 0x8a4287824f0eea 0xd9c48487290e5e) (w 0x1f045418a9d0582 0xd447888e510a2 0x14bc08a859f0062 0xc66eb86b507ae))) (q (q (w 0x2424019850f049d 0x344c47888510582 0x270c2cb85fd13a6 0xc61eb8dd70062) (w 0x87405d804b002d 0x241451986a712f2 0x294c6da87390e7e 0x165c019845f094e)) (q (w 0x58200bc3d70bfa 0x198c017802b154a 0x8a42aa857b0a1e 0x2ea45f0801c8057) (w 0x76287845b049e 0x5c512802b1466 0x116c4108ad28057 0x63c0a4857b1466))))) (q (q (q (q (w 0xb044258c6d030a 0x1432017ca2500e2 0x17c43008c2f0a06 0xf5c01789170056) (w 0x167c00b8a25022a 0x8c00c80311392 0x2a00bc0250012 0x5e00480171d22)) (q (w 0x5cc5cd8bbf1ad9 0xd3c1cf85ff18e6 0xbe74880088057 0x120422c843d1d85) (w 0x54c0c2806708fe 0x143c1d289c50cea 0xb6411187ef0f82 0x25ac4788157063e))) (q (q (w 0x1d5c3398d13183a 0x1ad408683df13a6 0x272c4df89c91296 0xb6451940318b2e) (w 0x101c6aa89790c52 0x174c11580db0dc2 0xd9c3e487290692 0x1aec54e8b0b150a)) (q (w 0x35c42388490d7a 0x294c1958757168e 0xf7c4a98a0f1496 0x256a01ac00b021a) (w 0x2c01a80399bae 0x8c00480190062 0xbc0058017004a 0x55c00e89c48063)))) (q (q (q (w 0x4642cf886f0af6 0x21bc512401d9386 0x7600e8dd70656 0xc400e80391295) (w 0x9400b802f0016 0x5e00480230032 0x764aa800312ad 0x5e00b8e9b0155)) (q (w 0x185422887470ab9 0x143c331847714c6 0x14e448d85c90452 0x1fb45958e970852) (w 0x20c441c84331506 0x3b542bd836b109a 0x92428b87b9127e 0xf5c2cf8a2b149e))) (q (q (w 0x9674d80ab0016 0x126c39f850504a9 0x116c19184fd09b2 0x1c342cf80251472) (w 0x194c0c84025939e 0x2bcc68587210a42 0x88c33a80b8805f 0x2c2c42483c50a1e)) (q (w 0x160c2a680ff06d6 0x23c43e087d88063 0x17242fe8ae512c2 0x143c1e2403587ae) (w 0xb458584811092 0x11144b085530fb2 0x1494253823f04de 0x25fc01a80310e7e)))))) (q (q (q (q (q (w 0x298c0178a390d4e 0x165c3868e5b127e 0x2c2c156402f87ae 0x17243c640318492) (w 0xbc01240318062 0x2c1248e9b0156 0x5c74889cf149e 0x5e00480230032)) (q (w 0x961cf81bf127d 0xde2017c3eb1455 0x14522403587ca 0x2a62012c025139e) (w 0xee3b480398f46 0x2982017c003005d 0xe7c012802f0076 0xfe3c688f6804b))) (q (q (w 0xbc1f581bf01ed 0x5c012800b148a 0xbe00c80230012 0x3764020c10100c9) (w 0x28e2022c6090106 0x38da017c02f19aa 0x25fc27586df080e 0x5dc5d486150d32)) (q (w 0x15cc020856f070e 0x2f8426c8a630e7e 0x4451c858f08b6 0x2c51580f70afe) (w 0x3652025c3a3127e 0x7242b485b509c6 0x161c6ec845b1a16 0x404569404d8a42)))) (q (q (q (w 0x1362c38521009a 0x7ea028c73f094d 0x1cd40c084210682 0x20bc1b5828d0e52) (w 0x15f41998b0b0062 0xc603783d70492 0x13451c82770f5d 0xbc1d1893f0096)) (q (w 0x6452280250016 0x9600b80090046 0x24e449a8dd70145 0x36fc3d789c2805f) (w 0x24a44e2827713a2 0x2c1d180170046 0x1e2025c009073e 0x2c6eb82770f5e))) (q (q (w 0xcc028854c809b 0x200451086090b32 0xe8c6eb804d1476 0xe7c005811501fe) (w 0x3a43da8112809b 0x212c4278c6d158e 0x15f452883d7173a 0x1345258a3304ee)) (q (w 0x2c08181110746 0x9dc50c404d873e 0x2c5078a071bae 0x13ac0e5898080a3) (w 0x1762be824f0366 0x17d430386131d71 0x2474033805d0066 0x16640da873d1262))))) (q (q (q (q (w 0x1e4124869d16a2 0xe8c005827714a2 0x44a02ec57d073e 0x213c6368ac701be) (w 0xf5c5258b9d1096 0x2c2be805d1bae 0x1761d1839f00a2 0x56c51e80e30871)) (q (w 0x1ca4399834b0cfa 0x29ec12685670d6e 0x211c4248a9d1616 0x3232030c69d0342) (w 0xda441b8cb50dca 0x107c406815b0696 0x684195818900c2 0x1bc5a883d30796))) (q (q (w 0x18634e873d00d6 0xa4c20f834b02a9 0x2c2c65a884f0ace 0xcac3f387eb0fda) (w 0x1ac0378b510d3a 0x32d442483e280c7 0xd2c1b488371616 0xf2c1958ca70f62)) (q (w 0x2792032cb5107a6 0x1f0420f8567101a 0x215403088ab10a2 0x1ac031818900ca) (w 0x684195873d00de 0x1865a883d30d3a 0x1b7c3c586b30521 0x117c25386990e72)))) (q (q (q (w 0x28843048033050a 0x255c03085770afe 0x2d4451d83c907aa 0x1740fe8a331bae) (w 0x641958051009a 0xe8c01280170046 0x12c004839f0016 0x9400c804b005e)) (q (w 0x241cf800b0746 0x323400a8296805f 0x21244098b9d083e 0x56195869d0492) (w 0x19c275824319c5 0x14cc29a80731b92 0x3fc21983b50296 0x12e2c788408067))) (q (q (w 0x25041ea89211c06 0x19a448389391bae 0x5453d80330cfa 0x92401785550342) (w 0x24e434e839f0016 0x24a4012832b0032 0x3fc01180090746 0x13633f89208067)) (q (w 0x155411b85210089 0x1a64102892280a3 0x2b4c1c381771286 0x12c39f858f08b6) (w 0x2504019804d00a2 0x24a449c8dd70656 0xe8c01280230032 0xbc004839f0016))))))) (q (q (q (q (q (q (w 0x10c426b80128067 0x358c6e48be10ade 0x1a62026c73f08b6 0x1041c3801309c6) (w 0x4e5f085730ade 0x1e2c3a4860b0099 0x12c62c87390f0e 0x1acc399867d0866)) (q (w 0x29ec12683c90ace 0x1a7400a8b511616 0xe7c00580190492 0xbc2aa81a10012) (w 0x101c4bc4041804a 0x2b4c0a481771976 0x294c025873f0b1e 0xcac0208a250afe))) (q (q (w 0x9401780090032 0x22ac1e140418066 0x2ea44b587ef09d6 0x52408081770d72) (w 0x15fc2c7845b15a6 0x270c025873f13a6 0x8c00c8041009b 0xbc004839f0016)) (q (w 0x16dc28940418066 0x10c40bb808109ae 0x1cc6e48be10ade 0x163c22d8d6315a6) (w 0x19a440a40518e7e 0x1a74124804b00a2 0x5453d8115144a 0x10408a89c3144a)))) (q (q (q (w 0x2c00b80230032 0x15540d08009073e 0x1060198025005e 0x287c4a2840712c9) (w 0x10cc0a481771976 0x12c39f805115a6 0x12e195857f0b1e 0x12c512867f12a9)) (q (w 0x64020811d009a 0x2c01280170046 0xcc0178009073e 0x1b6403f89788083) (w 0x2c1ea8b5114a6 0x2f423080128097 0x10cc22a854b0c0a 0x29ec2b387330cfa))) (q (q (w 0x92434e80151616 0x1c3400c804b12b6 0x6841cf800b004a 0x10429085870aaa) (w 0xed2009c009005e 0x1c3400980ff0e42 0x4e020802f0012 0x11629085870089)) (q (w 0x37641fe83fb10d5 0x185401e81b10442 0x34842b98dff1636 0x43436c896b0fe2) (w 0x4c4a589d307aa 0x161c1cf800b0046 0xbc02080450a42 0xba009c0090066))))) (q (q (q (q (w 0x4c00b87a31c2a 0xbe57989c28027 0x159a019c01319a9 0x1400540419916) (w 0x6fc60189388097 0xc52885d70af2 0x13651983eb144a 0x1e402ec1bf0021)) (q (w 0x1341f5835d1bae 0x6401280130066 0x15dc08a806080c7 0x9240df8751126a) (w 0x281c00c8025009a 0xcc00983eb1442 0x1744e2404d80c6 0x18600983ea80bb))) (q (q (w 0x175c2bc835d18d5 0x274403089c312ce 0xd7402689c500ba 0x13601980130046) (w 0x19744e181c513a1 0x272441989d307d6 0x6fc4e289290afa 0x140df893480bb)) (q (w 0xe624a803880c3 0xf24003c0070039 0x289c1a783791642 0x1a031c0031406) (w 0x280c51383c907de 0x1d7c36b40078006 0x1ecc719838b083e 0x9046a5806f00d6)))) (q (q (q (w 0x1c6b68c99059a 0x1d1c03180ff06be 0x28bc34e832b0c3e 0xc5128a271406) (w 0xe42be8a990f46 0x1741f58061037e 0x4c019804d0016 0x5c00480230032)) (q (w 0xfac5114007804a 0xec52380030027 0x28fc0138cd51462 0x16cc49b4027938e) (w 0xc66a8a308067 0x940098027148e 0x5c00c80230012 0xed45114027800e))) (q (q (w 0x199407f8ed30866 0xcac005869d16a2 0x375c52380111462 0x29ec40a40398016) (w 0x136400a866900a2 0x2564022845b0b1e 0x44518803907aa 0x2c1248dd7148e)) (q (w 0x1a7401383a3073e 0x1c51f8a41138e 0x8c0048017004a 0x2ea446840078032) (w 0xe2448a8b350a22 0xf5c1b58b0b1092 0x116c2c780b317c2 0xcc12481150606)))))) (q (q (q (q (q (w 0x7243878dc88013 0x245118c110e42 0x28fc4fa89a1000e 0x7343c740098032) (w 0xf5c21088491616 0x842cc852308f2 0xe2200ac6f115e6 0x24da00bc11515c6)) (q (w 0x1b41eb80170f72 0xca400a8a230006 0x14442838915056a 0x81a00ac28909fe) (w 0x67c050871d0d22 0x268468080dd1e02 0x1d1c03b40238436 0x81c0d483bb0c2a))) (q (q (w 0x5241a98562804b 0x1144011833d004a 0x27d44d0801908f6 0x17842e885171482) (w 0x8e003800300da 0xa3c3ed82f90571 0xdb46ab8757082e 0xbcc04c867118c2)) (q (w 0x1ecc653880f0f9a 0x8c033818b029a 0x23c44438e5112ee 0x2a0c54e8cb50fda) (w 0x25642f08433086e 0x20c441b88390f82 0x464601884d122a 0x4542bd801706d6)))) (q (q (q (w 0x1b428b83d705ee 0x29045058a230006 0x2451880150512 0x27d400c8a3f0492) (w 0x1b7c4514003800e 0x23c43e18b4706da 0x2c2c3e080971092 0x1d5c1eb810d1d2a)) (q (w 0x23442228bda802f 0x3fc1634023849e 0x2c2c3c7836b0b92 0x8c48a83891092) (w 0x25dc00b89591486 0x11e452483d70d4e 0x2bcc0108599126e 0x1bc400a80031cb6))) (q (q (w 0x290450589f5000e 0x28c400c8a3f0492 0x1dd419240038012 0x282c49b825b1da6) (w 0xf5c3ab835d1482 0x245419c85170e8e 0x9f41f582031446 0xe845248ca30166)) (q (w 0x47c33081491462 0x27d40038019147e 0xe00189c71342 0x2613e80c30d29) (w 0x2c7c69380eb17e1 0x199c1a7871105be 0x2e1c2af401586c6 0x2d3c315845111f2))))) (q (q (q (q (w 0x5c40d58a310736 0xaac02a843101d6 0x5244bb8009002a 0x199c12c83631e02) (w 0x11e41a789a104fa 0x1d442bb8da90de2 0x2654c839f1492 0x35cc38781dd1229)) (q (w 0xac02a805b0d32 0x2fc449b8407050a 0x3ac0ca897711a2 0x646cb8f0101fe) (w 0x15dc6d4834f1342 0x2a641cf8a490ea2 0xc0058009138e 0x14fa00bc00713ea))) (q (q (w 0x24dc4ac8a230bca 0x3fc0998137027a 0x1d1c31781b68043 0x174c51881cf1b06) (w 0x1dbc0bb809b0bce 0x25dc3e787f515ca 0xca43fc8a851506 0x1f9420384051c66)) (q (w 0x6246af8aed0fce 0x5243ab8a411416 0x8c08780128047 0x25da009c757012e) (w 0x99c2f28a31153e 0x4c49b86eb0b26 0x25640d583f9075e 0x11e452487510aee)))) (q (q (q (w 0x271c6d486f11532 0xe7c64a83c90012 0x145c3754013869e 0x25dc518817b198a) (w 0xf941408ccd1ae2 0x2f0c1e480210026 0x5c007800d003e 0x15dc1a789a10292)) (q (w 0x1d5c00c8a3f0ea2 0x1bc454c84791492 0xc005839f1b52 0x288a006c00713ea) (w 0x4f41e489591bd2 0x288a007cbc3026e 0x49c09589591bd6 0x31cc1fe800f11a2))) (q (q (w 0xd3c1cf8a6b09a6 0x23445f88218801f 0xd3c4d08d9701d6 0x30b41f28012802f) (w 0x2f0c1e482df0042 0x343888017003e 0x1d5c004800f0292 0x36a423c85771492)) (q (w 0xe7c1a78a990ea2 0x27d451f80030016 0x1c37880191342 0x1c3d0897c8007) (w 0x1449640038006 0x24a002c9f3094a 0x2a2402f4009810a 0x51c0d385570c96))))))))) (q (q (q (q (q (q (q (w 0x2a743ab861f0e8e 0x364778ac711ca 0x3bd2007cbe3129d 0xeb2009c4ff0a0e) (w 0x132c14e89bd000a 0x359421e81991dea 0xc00c80131b92 0x352400383eb0b1e)) (q (w 0x3504005400593e6 0x25bc4e086fb180a 0x342c00285b50c72 0x28043ab80030a5e) (w 0x5240ff400593e6 0x3134569896f09d6 0x169c24985270c72 0x175c22d89f913da))) (q (q (w 0x5bc460401793e2 0x3114460401f80aa 0x7c2b9873f0a52 0x3594082850d0c7e) (w 0x191400c80170026 0x163c500845b0006 0x16002800713e6 0x2b14009829d1ac9)) (q (w 0x1d4439f85270912 0x116c00285750ade 0x1600389f30b1e 0x2fdc77a843d13e1) (w 0x120423f845108b2 0x23bc7318036802f 0x21cc5958a83153a 0x175c28b85790a6e)))) (q (q (q (w 0x7e3a3861f0eae 0x13a414e80570619 0x10f477a86e70996 0x10cc00f89f107d6) (w 0x5c00c89f708ee 0x1bc40028a010026 0x24b2010c0070006 0x16042e48bef0afa)) (q (w 0x153c2a985150a4a 0x8e3a3861f131e 0x24b4094857d001d 0x8c016819d085a) (w 0x11b45fb89f107d6 0x5c010845100b2 0x280430f8757131e 0x1c0098003000a))) (q (q (w 0x5340a98278801f 0x7c6b584371cfa 0x24b42eb851717ee 0x15dc2cc85a513e2) (w 0x1da010c7470c3e 0xb1444f8a83153a 0x114421a8c4d09d6 0x145c5fb8579003e)) (q (w 0x27dc4fc89f10bae 0x6ba00fc7470c3e 0x117c1d6807d04fe 0x1cdc24c813b0262) (w 0x263c2fa809f08ca 0x148c0038af307d6 0x39c263864c8047 0x2b1c4de85eb028e))))) (q (q (q (q (w 0x23bc5398851153a 0x1dc42be88f111ca 0x253c66985df17c6 0x124c00f83eb0046) (w 0x1d1c010800f0b4e 0x1da450087570c3e 0x1c378801913ee 0x26f2007c0050006)) (q (w 0x29cc3db87c11d2a 0x2f8c3b8857d11e2 0x253c66980ff0bbe 0x16d42de80230a9a) (w 0xc00c89f70ed2 0xfac0078615000a 0x8e50087570b32 0x1df414381250e39))) (q (q (w 0x132c00b8057053a 0x8c31e80130dce 0xfac2cc8a01106a 0x1da400186450032) (w 0x3c0028555000e 0x64286863c802f 0x2802011c0030c8a 0x4c01180218042)) (q (w 0x1c378801913ee 0x3c00285550006 0x844fb400f802e 0xc00386f10032) (w 0x7c5004013800a 0x3c2d384930026 0x1bc400c8005002e 0x38f2002c003000e)))) (q (q (q (w 0x1c00289ff0182 0xfa007cd05000b 0x24e449a814707ae 0x266a009c3a31252) (w 0x14e40d18d3b104e 0x2a7442788ab1d56 0x1fb43f78b0b157a 0x1cd41a487e70fca)) (q (w 0x1040c787290e5e 0xc242b34017822a 0x7e427883900f6 0x1c7c1c686e90051) (w 0x17643c4801d07d2 0x1ae40a480cd0b92 0x7c3f68b2b158e 0x244c28889b30d9a))) (q (q (w 0x5c037806b00e2 0x281c5108115147a 0x19744ce81a11466 0x163c03c8011092a) (w 0x2c001801915e6 0x1d2c2bb800f1532 0x14003874d0746 0xc6df8c1e8023)) (q (w 0x1454c800b0022 0x1d2c0a7874b0b1e 0x76002874d0746 0x398c2b0804f0805) (w 0x377c30f874706c2 0x42408d888111ee 0x175c28b85190f1e 0x24e412483d7155a)))))) (q (q (q (q (q (w 0x2c00180191252 0x1d2c2bb800f1532 0x44002874d0746 0x23dc1a1401f803a) (w 0x114c3d940219142 0x1a0c4128af50222 0x2c2c54283d106d6 0x27454485cd0042)) (q (w 0xf5c3c88bdd012e 0x9243a3861f0eae 0x22011c4250016 0x20bc1d98735090e) (w 0x1a940108b0b07a2 0x8c09a80971512 0x173404e87470492 0x2c3ab83d717ba))) (q (q (w 0x2bcc51240098c3e 0x36fc37880190012 0x15dc008801d003e 0x1454c800b0e96) (w 0xba00ec0070006 0x4400f8dbf001e 0xc0028a990016 0x2bcc517400f803a)) (q (w 0x4454c800b1b7e 0xc00f8005001e 0x462208dc8801f 0x379c39f82e90fa1) (w 0x16cc002401d813e 0x8e6df804a803f 0x2712012c9c91272 0x5cc01188b904b2)))) (q (q (q (w 0x332c510893502da 0xc00c8be30c3e 0xe7c1f580790eae 0x1c007879d000a) (w 0x28840118934804f 0x2f8c014c61f1066 0x64013823d0cc2 0xfac03c87570006)) (q (w 0x3c3ce8005073e 0x4dc6344027800e 0x3fc6c4802b92aa 0x134c639802907fa) (w 0xc11e866114d6 0x1d442bb8027069e 0x1e7466a8079037e 0xe7c1f58007001e))) (q (q (w 0x255a014c019000a 0x3ac40588b9026e 0xb62eb814901fe 0x2d46658bf91269) (w 0x2b1c4728281199a 0x1dac4ab402f91de 0xf24572802f07ca 0xd3c1ae83790c82)) (q (w 0x332c0b2402f8bae 0x3fc01681730b36 0xb61a785d7005e 0x17fc616802b0069) (w 0x25544cc834f073e 0x11c09081868057 0x208c21d87df0002 0x2e1c317855f0986))))) (q (q (q (q (w 0x2d420788f90fca 0xac1fe838f1b62 0x187c3a38a891ba6 0x52c5138a03144a) (w 0xa40a4802d1442 0x15dc03c8757004e 0x33543a883eb037e 0xc00c835d073e)) (q (w 0x1c007879d000a 0x399c5928db08003 0x3a403440278c3e 0xa608881030f66) (w 0x63c24280430749 0x21c05385c70052 0x9c20284011c66 0x39a42e680211616))) (q (q (w 0x15f4544800d17ba 0x280c512861f0e8e 0x1d5c510814b144e 0x13c070400d87ae) (w 0x2fdc2bc85390ac2 0x175c37d87470a2e 0x9e3dc89348043 0x2b54013861f0041)) (q (w 0x1dc447288eb1506 0xf5c00685d71b7e 0x1be2006c0790eae 0xd9439f86150e52) (w 0x1f0454e8ad30aea 0x23c447281770492 0x943b889231252 0x1bec1eb85d71b7e)))) (q (q (q (w 0x1400180190eae 0x7c22d858f0aaa 0x3594288891c803f 0x15fc00b806700e2) (w 0x294450c815113a2 0x1e740018019003e 0x6842c78007001e 0x2c002811f0aaa)) (q (w 0x4421740178002 0x36841de8a290e1e 0xac42ba873f0c76 0x1bec4b9817715a6) (w 0x1c1c5f08017145a 0x342aa858f08b6 0x1400186f10032 0x2c003800f0f3a))) (q (q (w 0x1c84048400d8002 0x155422d89a70e0e 0x166472d800f0006 0x1400383eb0742) (w 0x211c09f840a8023 0x244c36f83890652 0xff422f8b350d32 0xa1425387410c4e)) (q (w 0x255c521801d1172 0x1bec1eb8975016e 0x9c4e281fd0eae 0xc00c8a3b1466) (w 0x4005800f0f3a 0x1c1f583a10b32 0x5e0068011000a 0xddc23f80ff1909))))))) (q (q (q (q (q (q (w 0x1a643f2889f0e1e 0x14142845f016a 0x1c0068599001e 0xc00b857d0c3e) (w 0x286452c8074803f 0x2c00481a300de 0x1d1c2be861f06be 0x252c521886a8013)) (q (w 0x2c153800912d6 0x6240c780431dc2 0x293403d40098afa 0x245078a4b1392) (w 0x19c0218481088a 0x13ac0c7835f0312 0x227c1bb864f01fe 0x2d442387e51062))) (q (q (w 0x3c3ce86f10032 0xe842cc80010016 0x14003800d07d6 0x5c2be87470c3e) (w 0x63a004c01f0006 0x193c07f84eb0f4a 0xc3f2889f06ee 0xbbc16540218b32)) (q (w 0x3b41fb80ad078e 0x387407e40258252 0x1c5c389801b004a 0x6e29284ff0a22) (w 0x36b44c083d70ed5 0x22ac30887ef1486 0x3f41bb85c91c3a 0x149400586450a9a)))) (q (q (q (w 0x87c00d847f00ce 0x1d1c2be8021153a 0x9ac21580170c3e 0x244222843d0032) (w 0xe0472d801f0742 0xa041f58383070e 0x1e74000823b000a 0xc004803d001e)) (q (w 0x960068599000e 0x370c06484010091 0x22ac166841b0842 0x1fbc2e382cb109e) (w 0xfdc49883c70fda 0x4a4076818f1b22 0x11fc033802501fe 0xec42f1821f0036))) (q (q (w 0x10ac0108a83153a 0x244222843d04d6 0xf41c183870702 0x7c004823b0502) (w 0x1e7437880190afa 0x396c000800b001e 0x341f583a10b32 0xc30f8005000e)) (q (w 0x10c2004c0170e8e 0x36840d98a43003a 0x2d5436f88ff1242 0x21244788d550712) (w 0x20c458587c1153a 0x5c3a3861f0b32 0xf5c1f583a11252 0x1e744a086fb1246))))) (q (q (q (q (w 0xc000800b001e 0x14003800d1cb6 0x368c009401b8012 0x154c2a785c90e7e) (w 0x442cc80030032 0xf5c00d836b01fe 0xbc4007879d1282 0xfac1d080091252)) (q (w 0x14003800d1cb6 0x1842009c0010016 0x5b452180fd1c3a 0x4c22288c70a4a) (w 0x20bc07f83470c4e 0x248c1fe801b06d6 0xbc437d83d70b16 0x244a089391252))) (q (q (w 0x396c2cc83a1002e 0x4005800d07d6 0x1400186450032 0x6003800f0f3a) (w 0x367439f8c451139 0x116c0088ad317c2 0x1400087cb0032 0x2c1fa89d28013)) (q (w 0xc00c8dbf0046 0x3c00086f11906 0xfea006c555000e 0x22741fe8149007a) (w 0x93c733818908fe 0x247c42487e70a22 0x156c03380710062 0x274c1eb8249017e)))) (q (q (q (w 0x2c3788c831826 0x28f40028751073e 0x6452980030012 0x460008007001e) (w 0xe1c6658e411139 0x22842658377050a 0x17242fa878d14be 0xc05f854d096a)) (q (w 0x304c4e9801914a6 0x1d441cf800b07ae 0x43788c83000a 0x2272009c007001e) (w 0x4c39f8525094e 0x4407f810d12ca 0x143a8839f0016 0x192a004c0010012))) (q (q (w 0x2284478818900a6 0x1e343e088490fce 0xf5c2ef810d0fb2 0x744b240118492) (w 0x2460989d30022 0xc05f8dbf145e 0x2c52e801914a6 0x1bc4641800502be)) (q (w 0x26003800f0002 0x14004862d1285 0x462d280098002 0x107c6948d1b13f5) (w 0x54c42887ef11de 0xdec43e8b2b029a 0x134c1fe80ff181a 0x2c28b85d714d6)))))) (q (q (q (w 0xdfc78f40139b7e 0x4c0a4837b01fe 0x3428b800b069e 0x26e40028dbf0046) (w 0x320c52e8a1d017e 0x243a480190de2 0x444a182890006 0x30ac003800f0002)) (q (w 0x22009c0010012 0x3c7a00bc0011856 0x1d4c37e84710736 0x546658b3f0556) (w 0x19841a782590f2e 0x36fc006800b147a 0x4c4e9827d002e 0x243a480111286))) (w 0x3c00089b91906 0x1c3788003000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h16 h27 h28 h32 h58 h64 h100 h115 h116 h122 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1465863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z754,(R (R Z4064 u27 27) u127 127),Z754,Z754⟩,(R u32 Z1557 32),Z2370⟩,⟨⟨(R u100 Z180 100),Z3718,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u115 Z980 115),(R (R u100 Z1870 100) u116 116),(R Z2567 u58 58)⟩,⟨⟨Z460,Z3896,Z460,Z460⟩,(R u21 Z1145 21),(R u100 Z2044 100),(R Z2880 u64 64)⟩,⟨⟨Z567,Z3979,Z567,Z567⟩,Z1369,(R (R Z2247 u36 36) u60 60),Z3198⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z4114,Z810,Z810⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2389⟩,⟨⟨Z287,Z3759,Z287,Z287⟩,Z1029,(R u37 Z1907 37),(R (R (R Z2672 u36 36) u51 51) u60 60)⟩,⟨⟨Z484,Z3918,Z484,Z484⟩,(R u32 Z1193 32),(R u121 Z2093 121),(R Z2911 u116 116)⟩,⟨⟨Z612,Z4000,Z612,Z612⟩,(R u124 Z1429 124),(R u100 Z2267 100),(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3610,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,Z4135,Z883,Z883⟩,(R u100 Z1751 100),(R Z2433 u127 127)⟩,⟨⟨Z353,Z3818,Z353,Z353⟩,(R u85 Z1065 85),Z1958,Z2771⟩,⟨⟨Z507,Z3938,Z507,Z507⟩,(R Z1229 u96 96),Z2145,(R u121 Z2943 121)⟩,⟨⟨Z656,Z4021,Z656,Z656⟩,(R u85 Z1488 85),(R u101 Z2317 101),Z3339⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z928,Z4163,Z928,Z928⟩,(R u115 Z1808 115),Z2480⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1106 85),(R u101 Z1997 101),Z2814⟩,⟨⟨Z542,Z3957,Z542,Z542⟩,Z1294,Z2193,(R u121 Z3137 121)⟩,⟨⟨Z714,Z4042,Z714,Z714⟩,Z1520,Z2346,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z767,Z4084,Z767,Z767⟩,Z1569,Z2374⟩,⟨⟨Z184,Z3724,Z184,Z184⟩,Z989,(R u37 Z1879 37),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z469,Z3900,Z469,Z469⟩,(R u85 Z1159 85),(R u100 Z2050 100),(R Z2885 u64 64)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3983,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z1378,Z2253,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z818,Z4119,Z818,Z818⟩,(R u37 (R u1 Z1678 1) 37),Z2399⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,(R Z1039 u116 116),(R u37 Z1911 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z492,Z3922,Z492,Z492⟩,(R u32 Z1199 32),(R u121 Z2106 121),(R u57 Z2922 57)⟩,⟨⟨Z617,Z4006,Z617,Z617⟩,(R u124 Z1436 124),(R u37 Z2278 37),Z3319⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z898,(R Z4140 u127 127),Z898,Z898⟩,Z1755,(R Z2456 u64 64)⟩,⟨⟨Z388,Z3825,Z388,Z388⟩,(R u85 Z1073 85),(R u37 Z1962 37),Z2791⟩,⟨⟨Z512,Z3942,Z512,Z512⟩,(R u57 Z1242 57),Z2161,(R u124 Z3097 124)⟩,⟨⟨Z678,Z4026,Z678,Z678⟩,Z1500,Z2329,Z3352⟩⟩,⟨⟨⟨Z146,Z3666,Z146,Z146⟩,Z932,(R u100 Z1845 100),Z2488⟩,⟨⟨Z429,Z3875,Z429,Z429⟩,(R u85 Z1110 85),Z2009,(R u115 Z2839 115)⟩,⟨⟨Z546,Z3962,Z546,Z546⟩,(R (R Z1312 u28 28) u58 58),Z2205,Z3158⟩,⟨⟨Z719,Z4048,Z719,Z719⟩,Z1536,Z2351,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,Z4088,Z773,Z773⟩,(R (R Z1601 u96 96) u127 127),Z2379⟩,⟨⟨Z188,Z3729,Z188,Z188⟩,(R Z1011 u28 28),(R u101 Z1890 101),(R u115 Z2639 115)⟩,⟨⟨Z473,Z3907,Z473,Z473⟩,(R u85 Z1170 85),(R u100 Z2056 100),Z2894⟩,⟨⟨Z593,Z3989,Z593,Z593⟩,(R Z1389 u123 123),(R u100 Z2258 100),Z3231⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4124,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),Z2412⟩,⟨⟨Z300,Z3778,Z300,Z300⟩,(R u21 Z1045 21),(R u101 Z1933 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z498,Z3927,Z498,Z498⟩,Z1205,Z2130,(R u57 Z2926 57)⟩,⟨⟨Z622,Z4010,Z622,Z622⟩,(R u21 Z1449 21),(R u37 Z2287 37),Z3323⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z906,Z4146,Z906,Z906⟩,Z1765,(R (R Z2461 u16 16) u64 64)⟩,⟨⟨Z396,Z3830,Z396,Z396⟩,(R u21 Z1080 21),(R u37 Z1974 37),Z2796⟩,⟨⟨Z519,Z3947,Z519,Z519⟩,(R u121 Z1268 121),(R Z2168 u122 122),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R Z694 u16 16),Z4032,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1507,Z2335,Z3380⟩⟩,⟨⟨⟨Z158,Z3689,Z158,Z158⟩,Z942,(R u100 Z1853 100),Z2553⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1129,Z2021,Z2859⟩,⟨⟨Z554,Z3968,Z554,Z554⟩,Z1325,(R Z2219 u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z723,(R Z4054 u27 27),Z723,Z723⟩,Z1546,Z2359,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,Z4099,Z804,Z804⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2385⟩,⟨⟨(R Z269 u5 5),Z3749,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1017,(R u101 Z1898 101),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨Z478,Z3912,Z478,Z478⟩,(R u32 Z1187 32),(R u57 Z2070 57),(R Z2906 u116 116)⟩,⟨⟨Z599,Z3996,Z599,Z599⟩,(R Z1393 u123 123),(R u124 (R u100 Z2263 100) 124),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4129,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1734 u36 36),Z2421⟩,⟨⟨Z334,Z3797,Z334,Z334⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z2766⟩,⟨⟨Z503,Z3932,Z503,Z503⟩,Z1220,(R Z2140 u58 58),(R u121 Z2939 121)⟩,⟨⟨Z645,(R Z4016 u127 127),Z645,Z645⟩,(R u85 Z1478 85),(R u101 Z2310 101),Z3331⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z923,Z4158,Z923,Z923⟩,(R u115 (R u100 Z1797 100) 115),Z2471⟩,⟨⟨Z403,Z3837,Z403,Z403⟩,(R u21 Z1086 21),(R u101 Z1987 101),Z2802⟩,⟨⟨(R Z533 u27 27),Z3952,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u121 Z1280 121),Z2188,(R u57 Z3111 57)⟩,⟨⟨Z705,Z4037,Z705,Z705⟩,(R u32 Z1514 32),Z2342,Z3394⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3712,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u115 Z969 115),(R u100 Z1866 100),(R Z2563 u58 58)⟩,⟨⟨(R u65 Z449 65),Z3883,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1140 21),(R Z2033 u36 36),Z2865⟩,⟨⟨Z558,Z3973,Z558,Z558⟩,(R Z1337 u122 122),Z2224,Z3186⟩,⟨⟨Z743,(R Z4059 u27 27),Z743,Z743⟩,(R Z1550 u96 96),Z2366,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z756,Z4081,Z756,Z756⟩,(R u32 Z1561 32),Z2371⟩,⟨⟨Z181,Z3719,Z181,Z181⟩,(R u115 Z981 115),(R u37 Z1873 37),Z2586⟩,⟨⟨Z462,Z3897,Z462,Z462⟩,(R u85 Z1156 85),Z2046,(R Z2881 u64 64)⟩,⟨⟨Z569,(R Z3980 u127 127),Z569,Z569⟩,Z1372,Z2250,Z3199⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3522,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z812,Z4115,Z812,Z812⟩,(R u37 (R u1 Z1666 1) 37),Z2390⟩,⟨⟨Z288,Z3760,Z288,Z288⟩,Z1036,(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z486,Z3919,Z486,Z486⟩,Z1195,(R u121 Z2096 121),(R u57 Z2919 57)⟩,⟨⟨Z613,Z4001,Z613,Z613⟩,(R u124 Z1430 124),(R u124 Z2268 124),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3611,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z894,Z4136,Z894,Z894⟩,(R u100 Z1752 100),(R Z2434 u127 127)⟩,⟨⟨Z360,Z3820,Z360,Z360⟩,(R u85 Z1066 85),(R u37 Z1959 37),Z2776⟩,⟨⟨Z508,(R Z3939 u127 127),Z508,Z508⟩,(R Z1230 u96 96),Z2148,(R u121 Z2944 121)⟩,⟨⟨Z660,Z4023,Z660,Z660⟩,(R u85 Z1490 85),(R u101 Z2320 101),Z3340⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z929,(R Z4164 u127 127),Z929,Z929⟩,Z1809,Z2483⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1107 85),(R u101 Z1998 101),Z2815⟩,⟨⟨Z543,Z3959,Z543,Z543⟩,Z1305,Z2194,(R u121 Z3138 121)⟩,⟨⟨Z716,Z4044,Z716,Z716⟩,Z1525,Z2347,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z770,Z4085,Z770,Z770⟩,(R Z1579 u27 27),Z2375⟩,⟨⟨(R u100 Z185 100),Z3725,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1001,(R u37 Z1882 37),(R Z2592 u122 122)⟩,⟨⟨Z470,Z3901,Z470,Z470⟩,(R u85 Z1166 85),Z2052,Z2887⟩,⟨⟨(R Z589 u28 28),Z3984,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1379,(R u100 Z2254 100),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z828 u96 96),Z4120,(R Z828 u96 96),(R Z828 u96 96)⟩,(R u101 (R u65 Z1692 65) 101),Z2401⟩,⟨⟨Z293,Z3764,Z293,Z293⟩,(R Z1040 u116 116),(R u37 Z1913 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z495,Z3923,Z495,Z495⟩,(R u32 Z1200 32),(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨Z618,Z4007,Z618,Z618⟩,(R u124 Z1440 124),(R u37 Z2281 37),Z3320⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z899,Z4142,Z899,Z899⟩,Z1756,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z391,Z3826,Z391,Z391⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),Z2792⟩,⟨⟨Z513,Z3943,Z513,Z513⟩,(R u57 Z1245 57),(R Z2164 u122 122),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z681,Z4028,Z681,Z681⟩,(R u32 Z1501 32),Z2330,Z3359⟩⟩,⟨⟨⟨Z149,Z3668,Z149,Z149⟩,Z933,(R u100 Z1846 100),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),Z2011,Z2842⟩,⟨⟨Z547,Z3963,Z547,Z547⟩,(R (R Z1314 u28 28) u58 58),Z2207,Z3167⟩,⟨⟨Z720,(R Z4049 u127 127),Z720,Z720⟩,Z1543,Z2353,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z4093,Z774,Z774⟩,(R (R Z1603 u96 96) u127 127),Z2381⟩,⟨⟨Z258,Z3742,Z258,Z258⟩,(R Z1013 u28 28),(R u101 Z1891 101),(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨Z474,Z3908,Z474,Z474⟩,(R u85 Z1171 85),Z2061,Z2899⟩,⟨⟨Z594,Z3990,Z594,Z594⟩,(R Z1390 u123 123),(R u124 Z2259 124),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4125,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1712,Z2413⟩,⟨⟨(R Z323 u5 5),Z3780,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1046 21),(R u101 Z1934 101),Z2753⟩,⟨⟨Z499,Z3929,Z499,Z499⟩,Z1214,Z2132,(R u57 Z2927 57)⟩,⟨⟨(R Z642 u5 5),Z4013,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1455 21),(R u37 Z2291 37),Z3325⟩⟩,⟨⟨⟨Z113,Z3620,Z113,Z113⟩,⟨Z920,(R Z4147 u127 127),Z920,Z920⟩,Z1783,Z2464⟩,⟨⟨Z400,Z3831,Z400,Z400⟩,(R u21 Z1081 21),Z1983,Z2797⟩,⟨⟨Z521,Z3948,Z521,Z521⟩,(R u121 Z1271 121),(R Z2169 u122 122),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨⟨(R Z695 u16 16),(R Z4033 u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u32 Z1511 32),Z2339,Z3384⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3707,(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R Z962 u27 27) u51 51),(R u100 Z1855 100),Z2557⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),Z2025,Z2860⟩,⟨⟨Z555,Z3970,Z555,Z555⟩,Z1328,(R Z2220 u123 123),(R Z3182 u64 64)⟩,⟨⟨Z724,(R Z4055 u27 27),Z724,Z724⟩,(R Z1547 u96 96),Z2361,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z805,Z4100,Z805,Z805⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2386⟩,⟨⟨(R Z270 u5 5),Z3752,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1020,(R u101 (R Z1904 u69 69) 101),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z479,Z3914,Z479,Z479⟩,Z1189,(R u57 Z2074 57),(R Z2907 u116 116)⟩,⟨⟨Z600,Z3997,Z600,Z600⟩,Z1422,(R u100 Z2264 100),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4131,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1735 u36 36),Z2426⟩,⟨⟨Z335,Z3799,Z335,Z335⟩,(R u85 Z1060 85),(R u101 Z1939 101),Z2767⟩,⟨⟨Z504,Z3934,Z504,Z504⟩,Z1221,(R Z2141 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z647,Z4017,Z647,Z647⟩,(R u85 Z1481 85),(R u101 Z2311 101),Z3333⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,Z4159,Z924,Z924⟩,(R u115 (R u100 Z1799 100) 115),Z2472⟩,⟨⟨Z404,Z3840,Z404,Z404⟩,Z1102,(R u101 Z1988 101),Z2803⟩,⟨⟨(R Z538 u27 27),Z3953,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1282,Z2189,(R u57 Z3112 57)⟩,⟨⟨Z706,Z4039,Z706,Z706⟩,(R u32 Z1515 32),Z2343,Z3410⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3713,(R u100 Z176 100),(R u100 Z176 100)⟩,Z970,(R (R u100 Z1867 100) u116 116),Z2564⟩,⟨⟨(R u65 Z450 65),Z3885,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1142 21),(R Z2034 u36 36),Z2866⟩,⟨⟨Z560,Z3975,Z560,Z560⟩,(R Z1338 u122 122),Z2227,Z3187⟩,⟨⟨(R Z747 u16 16),(R Z4060 u27 27),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1552 u96 96),Z2367,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z761,Z4082,Z761,Z761⟩,(R u32 Z1562 32),Z2372⟩,⟨⟨(R u100 Z182 100),Z3721,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u115 Z982 115),(R u37 Z1874 37),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z463,Z3898,Z463,Z463⟩,(R u85 Z1157 85),(R u100 Z2048 100),(R Z2883 u64 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3981,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1373,(R u100 Z2251 100),(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z814,Z4116,Z814,Z814⟩,(R u37 (R u1 Z1672 1) 37),Z2392⟩,⟨⟨Z290,Z3761,Z290,Z290⟩,(R Z1037 u116 116),(R u37 Z1909 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z489,Z3920,Z489,Z489⟩,(R u32 Z1196 32),(R u121 Z2100 121),(R u57 Z2920 57)⟩,⟨⟨Z614,Z4002,Z614,Z614⟩,Z1434,(R u124 (R u100 Z2269 100) 124),Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z896,Z4137,Z896,Z896⟩,(R u100 Z1753 100),Z2435⟩,⟨⟨(R Z378 u16 16),Z3821,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1068 85),(R u37 Z1960 37),Z2778⟩,⟨⟨Z509,Z3940,Z509,Z509⟩,(R Z1232 u96 96),Z2154,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z669 u69 69),Z4024,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3341⟩⟩,⟨⟨⟨Z139,Z3663,Z139,Z139⟩,⟨Z930,(R Z4167 u127 127),Z930,Z930⟩,(R u115 Z1810 115),Z2484⟩,⟨⟨(R u1 Z417 1),Z3873,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R Z2829 u51 51)⟩,⟨⟨Z544,(R Z3960 u127 127),Z544,Z544⟩,(R (R Z1310 u28 28) u58 58),Z2195,(R u121 Z3150 121)⟩,⟨⟨Z717,Z4045,Z717,Z717⟩,Z1532,Z2348,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z4086,Z771,Z771⟩,Z1591,Z2376⟩,⟨⟨(R u100 Z186 100),Z3726,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1008,(R u37 (R Z1888 u5 5) 37),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z471,(R Z3902 u27 27),Z471,Z471⟩,(R u85 Z1167 85),(R u100 Z2054 100),Z2888⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z3985 u27 27),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1381,(R u124 Z2255 124),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z829 u96 96),Z4122,(R Z829 u96 96),(R Z829 u96 96)⟩,(R u101 (R u65 Z1698 65) 101),Z2408⟩,⟨⟨(R Z295 u69 69),Z3775,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1041 u116 116),(R u37 Z1915 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z496,(R Z3924 u27 27),Z496,Z496⟩,Z1201,Z2112,(R u57 Z2924 57)⟩,⟨⟨Z619,Z4008,Z619,Z619⟩,(R Z1441 u96 96),(R u37 Z2284 37),Z3321⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z901,Z4143,Z901,Z901⟩,Z1758,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z392,Z3827,Z392,Z392⟩,Z1076,(R u37 Z1970 37),Z2793⟩,⟨⟨Z516,Z3944,Z516,Z516⟩,(R Z1256 u27 27),(R Z2166 u122 122),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z690,Z4029,Z690,Z690⟩,(R u32 Z1503 32),Z2332,Z3372⟩⟩,⟨⟨⟨Z152,Z3670,Z152,Z152⟩,Z934,(R u100 Z1848 100),Z2541⟩,⟨⟨(R u65 Z437 65),Z3877,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1112 85),Z2019,(R u115 Z2851 115)⟩,⟨⟨Z550,Z3964,Z550,Z550⟩,Z1316,Z2214,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z721,(R Z4051 u27 27),Z721,Z721⟩,Z1544,Z2354,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,Z4095,Z775,Z775⟩,(R u32 Z1608 32),Z2382⟩,⟨⟨Z262,Z3746,Z262,Z262⟩,(R Z1014 u28 28),(R u101 Z1894 101),(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨Z475,Z3909,Z475,Z475⟩,Z1180,Z2064,Z2900⟩,⟨⟨Z595,Z3992,Z595,Z595⟩,(R Z1391 u123 123),(R u100 Z2260 100),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4127,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1729,Z2415⟩,⟨⟨(R Z326 u5 5),Z3783,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1050 21),(R u101 Z1936 101),Z2764⟩,⟨⟨Z500,Z3930,Z500,Z500⟩,Z1215,Z2135,(R u57 Z2928 57)⟩,⟨⟨(R Z643 u5 5),Z4014,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1461 21),(R u101 Z2304 101),Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z921,Z4154,Z921,Z921⟩,(R (R Z1788 u36 36) u51 51),Z2467⟩,⟨⟨Z401,Z3832,Z401,Z401⟩,(R u21 Z1084 21),(R u101 Z1985 101),Z2798⟩,⟨⟨Z525,Z3950,Z525,Z525⟩,(R u121 Z1274 121),Z2170,Z3105⟩,⟨⟨(R Z697 u16 16),(R Z4034 u27 27),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u32 Z1512 32),Z2340,Z3385⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3708,(R Z164 u36 36),(R Z164 u36 36)⟩,Z967,(R u100 Z1859 100),Z2560⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1131 21),Z2026,Z2862⟩,⟨⟨Z556,Z3971,Z556,Z556⟩,Z1331,(R Z2221 u123 123),(R Z3183 u58 58)⟩,⟨⟨Z741,(R Z4056 u27 27),Z741,Z741⟩,(R Z1548 u96 96),Z2362,Z3447⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z807,(R Z4101 u127 127),Z807,Z807⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2387⟩,⟨⟨(R Z272 u5 5),Z3756,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1023,Z1905,Z2660⟩,⟨⟨Z480,Z3916,Z480,Z480⟩,(R u32 Z1190 32),(R u57 Z2076 57),(R Z2908 u116 116)⟩,⟨⟨Z605,Z3998,Z605,Z605⟩,Z1423,(R u124 Z2265 124),(R u124 Z3301 124)⟩⟩,⟨⟨⟨Z87,Z3602,Z87,Z87⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4132 u127 127),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u100 Z1749 100),(R Z2429 u127 127)⟩,⟨⟨Z343,Z3810,Z343,Z343⟩,(R u85 Z1062 85),(R u101 Z1941 101),Z2768⟩,⟨⟨Z505,Z3935,Z505,Z505⟩,Z1224,(R Z2142 u58 58),(R u121 Z2941 121)⟩,⟨⟨Z648,(R Z4018 u27 27),Z648,Z648⟩,(R u85 Z1482 85),(R u101 Z2313 101),Z3335⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z925,(R Z4160 u127 127),Z925,Z925⟩,(R u100 Z1800 100),Z2475⟩,⟨⟨Z405,Z3854,Z405,Z405⟩,(R u85 Z1103 85),(R u101 Z1995 101),Z2804⟩,⟨⟨Z539,Z3955,Z539,Z539⟩,Z1288,Z2191,(R u57 Z3117 57)⟩,⟨⟨Z708,Z4040,Z708,Z708⟩,(R u32 Z1516 32),Z2344,Z3412⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3715,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u115 Z971 115),(R (R u100 Z1868 100) u116 116),(R Z2565 u58 58)⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,(R u21 Z1143 21),(R u100 Z2042 100),Z2869⟩,⟨⟨Z562,Z3976,Z562,Z562⟩,(R Z1339 u122 122),Z2230,Z3188⟩,⟨⟨(R Z748 u16 16),(R Z4061 u27 27),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1553,Z2368,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z762,Z4083,Z762,Z762⟩,(R u32 Z1563 32),Z2373⟩,⟨⟨(R u100 Z183 100),Z3722,(R u100 Z183 100),(R u100 Z183 100)⟩,Z983,(R u37 Z1878 37),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z465,Z3899,Z465,Z465⟩,(R u85 Z1158 85),(R u100 Z2049 100),(R Z2884 u64 64)⟩,⟨⟨(R Z587 u16 16),Z3982,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1375,(R u124 Z2252 124),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z816,Z4118,Z816,Z816⟩,(R u37 (R u1 Z1677 1) 37),Z2394⟩,⟨⟨Z291,Z3762,Z291,Z291⟩,(R Z1038 u116 116),(R u37 Z1910 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z491,Z3921,Z491,Z491⟩,(R u32 Z1197 32),(R u121 Z2102 121),(R u57 Z2921 57)⟩,⟨⟨Z616,Z4005,Z616,Z616⟩,(R u124 Z1435 124),Z2276,Z3318⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z897,Z4139,Z897,Z897⟩,(R u100 Z1754 100),Z2437⟩,⟨⟨(R Z379 u16 16),Z3823,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1069 85),(R u37 Z1961 37),Z2790⟩,⟨⟨Z511,Z3941,Z511,Z511⟩,Z1235,Z2158,(R u57 Z3011 57)⟩,⟨⟨Z671,Z4025,Z671,Z671⟩,Z1496,Z2325,Z3351⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,Z931,(R u115 Z1811 115),Z2487⟩,⟨⟨(R u1 Z421 1),Z3874,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u115 Z2838 115)⟩,⟨⟨Z545,Z3961,Z545,Z545⟩,(R (R Z1311 u28 28) u58 58),Z2196,(R Z3155 u127 127)⟩,⟨⟨Z718,Z4046,Z718,Z718⟩,Z1533,Z2349,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z4087,Z772,Z772⟩,Z1596,Z2378⟩,⟨⟨(R u100 Z187 100),Z3727,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1010 u28 28),(R u101 Z1889 101),(R u115 Z2636 115)⟩,⟨⟨Z472,Z3905,Z472,Z472⟩,(R u85 Z1168 85),(R u100 Z2055 100),Z2893⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z3986 u27 27),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z1384,(R u124 (R u100 Z2257 100) 124),Z3226⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z830,(R Z4123 u127 127),Z830,Z830⟩,(R u101 (R u65 Z1703 65) 101),Z2409⟩,⟨⟨(R Z296 u69 69),Z3776,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z497,Z3926,Z497,Z497⟩,(R u32 Z1202 32),Z2117,(R u57 Z2925 57)⟩,⟨⟨Z621,Z4009,Z621,Z621⟩,Z1447,(R u37 Z2285 37),Z3322⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z903,Z4144,Z903,Z903⟩,Z1763,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z393,Z3829,Z393,Z393⟩,(R u21 Z1078 21),(R u37 Z1972 37),Z2794⟩,⟨⟨Z517,(R Z3945 u27 27),Z517,Z517⟩,(R u121 Z1265 121),(R Z2167 u122 122),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R Z692 u16 16),Z4030,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u32 Z1504 32),Z2333,Z3378⟩⟩,⟨⟨⟨Z155,Z3680,Z155,Z155⟩,Z936,(R u100 Z1849 100),Z2551⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1128,Z2020,(R Z2856 u127 127)⟩,⟨⟨Z551,(R Z3965 u27 27),Z551,Z551⟩,Z1317,(R Z2217 u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z722,(R Z4052 u27 27),Z722,Z722⟩,Z1545,Z2356,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,Z4096,Z776,Z776⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2383⟩,⟨⟨Z264,Z3747,Z264,Z264⟩,(R Z1015 u28 28),(R u101 Z1895 101),(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨Z476,Z3910,Z476,Z476⟩,Z1182,(R u57 Z2067 57),Z2905⟩,⟨⟨Z597,Z3995,Z597,Z597⟩,(R Z1392 u123 123),(R u124 Z2261 124),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4128,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1732,Z2417⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,(R u21 Z1052 21),(R u101 Z1937 101),Z2765⟩,⟨⟨Z502,Z3931,Z502,Z502⟩,Z1218,(R Z2138 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z644 u5 5),(R Z4015 u127 127),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1475 85),(R u101 Z2307 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,Z4155,Z922,Z922⟩,(R u100 Z1796 100),Z2469⟩,⟨⟨Z402,Z3833,Z402,Z402⟩,(R u21 Z1085 21),(R u101 Z1986 101),Z2799⟩,⟨⟨Z530,Z3951,Z530,Z530⟩,(R u121 Z1277 121),Z2171,(R u57 Z3106 57)⟩,⟨⟨Z702,Z4036,Z702,Z702⟩,(R u32 Z1513 32),Z2341,Z3390⟩⟩,⟨⟨⟨Z172,Z3710,Z172,Z172⟩,Z968,(R (R u100 Z1865 100) u116 116),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1133 21),Z2031,Z2863⟩,⟨⟨Z557,Z3972,Z557,Z557⟩,(R Z1336 u122 122),Z2223,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z742,(R Z4057 u27 27),Z742,Z742⟩,(R Z1549 u96 96),Z2365,Z3449⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z808,(R Z4102 u127 127),Z808,Z808⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2388⟩,⟨⟨Z284,Z3758,Z284,Z284⟩,Z1026,(R u37 Z1906 37),(R (R (R Z2668 u36 36) u51 51) u60 60)⟩,⟨⟨Z481,(R Z3917 u127 127),Z481,Z481⟩,(R u32 Z1191 32),(R u57 Z2080 57),(R Z2910 u116 116)⟩,⟨⟨Z606,Z3999,Z606,Z606⟩,(R u124 Z1424 124),(R u124 (R u100 Z2266 100) 124),(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z88,Z3608,Z88,Z88⟩,⟨(R u85 (R u65 Z875 65) 85),Z4133,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u100 Z1750 100),(R Z2432 u127 127)⟩,⟨⟨(R Z349 u69 69),Z3816,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1064 85),Z1957,Z2770⟩,⟨⟨Z506,Z3936,Z506,Z506⟩,Z1227,(R Z2143 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z651,Z4020,Z651,Z651⟩,(R u85 Z1487 85),(R u101 Z2316 101),Z3337⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z927,(R Z4161 u127 127),Z927,Z927⟩,(R u115 (R u100 Z1801 100) 115),Z2477⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,(R u85 Z1104 85),(R u101 Z1996 101),Z2806⟩,⟨⟨Z541,Z3956,Z541,Z541⟩,Z1293,Z2192,(R u57 Z3118 57)⟩,⟨⟨Z713,Z4041,Z713,Z713⟩,Z1519,Z2345,Z3417⟩⟩,⟨⟨⟨Z179,Z3716,Z179,Z179⟩,(R u115 Z972 115),(R (R u100 Z1869 100) u116 116),(R Z2566 u58 58)⟩,⟨⟨Z459,Z3895,Z459,Z459⟩,(R u21 Z1144 21),(R u100 Z2043 100),Z2878⟩,⟨⟨Z565,Z3977,Z565,Z565⟩,(R Z1340 u122 122),Z2236,Z3192⟩,⟨⟨(R Z749 u16 16),(R Z4063 u27 27),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u32 Z1556 32),Z2369,Z3460⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
