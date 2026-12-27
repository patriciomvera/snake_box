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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11274813480) (lf 155655) (lf 155655)) (lf 7315267629) (lf 132505178579145) (lf 2040041)) (node (node (lf 112710479093893) (lf 15436636262) (lf 112710479093893) (lf 112710479093893)) (lf 1499191) (lf 6376104027) (lf 3473689)) (node (lf 118208171532423) (lf 1144019321196298414) (lf 15101321433) (lf 3277149)) (node (lf 794641) (lf 8560262142083443769540) (lf 893035) (lf 10469531676))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 14295916691) (lf 16980484317)) (node (node (lf 936828446616682632) (lf 13422649416) (lf 936828446616682632) (lf 936828446616682632)) (lf 12215287976) (lf 139103322218715) (lf 3195179)) (node (lf 120407060603027) (lf 13758963909) (lf 1892455) (lf 3408241)) (node (lf 11342749829) (lf 1053962173398220994) (lf 15906480301) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 116560447045686) (lf 11208302727) (lf 11208302727)) (lf 35737416572945) (lf 990909030104334484) (lf 17114833145)) (node (node (lf 1220629) (lf 14362173526) (lf 1220629) (lf 1220629)) (lf 35738222026805) (lf 9298167940976811278492) (lf 3375425)) (node (lf 103914386137229) (lf 56630687883271) (lf 1071983720075411622) (lf 3375485)) (node (lf 127005338443943) (lf 14832738445) (lf 9372026984762366017710) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 15435874368) (lf 92918464454791) (lf 92918464454791)) (lf 12550856883) (lf 999917878962077846) (lf 3187075)) (node (node (lf 810733704834072708) (lf 138553901154406) (lf 810733704834072708) (lf 810733704834072708)) (lf 69823350956091) (lf 123710025162911) (lf 3162443)) (node (lf 999903581552459918) (lf 1646665) (lf 15638257833) (lf 109960827043856)) (node (lf 11879653543) (lf 8781650092566125265038) (lf 2056419) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 132505178579089) (lf 16980598971)) (node (node (lf 87420906365063) (lf 16107044931) (lf 87420906365063) (lf 87420906365063)) (lf 1396149973036613654) (lf 14832853147) (lf 3277083)) (node (lf 963857191810515078) (lf 1597507) (lf 15101305041) (lf 3408225)) (node (lf 1351843) (lf 8560262142083443769480) (lf 1925347) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 8043744303020015894674) (lf 210015244632158)) (node (node (lf 936845489248239752) (lf 139651399532616) (lf 936845489248239752) (lf 936845489248239752)) (lf 4228358203) (lf 139103053766813) (lf 3178801)) (node (lf 981886983952629915) (lf 13490495621) (lf 1612345848116068390) (lf 3506545)) (node (lf 12148056197) (lf 7315529805) (lf 69826572574823) (lf 109961766567966))) (node (node (node (lf 13355835527) (lf 12214689846) (lf 13355835527) (lf 13355835527)) (lf 91880723694654925561987088) (lf 188022797295686) (lf 17114800353)) (node (node (lf 5704491029) (lf 138552827412566) (lf 5704491029) (lf 5704491029)) (lf 68723839311917) (lf 69825498701911) (lf 3547567)) (node (lf 990878240020267148) (lf 113812943986823) (lf 62129454243881) (lf 3383707)) (node (lf 127005875364007) (lf 6376005711) (lf 1974385) (lf 524323))) (node (node (node (lf 110510650499205) (lf 16643981376) (lf 110510650499205) (lf 110510650499205)) (lf 1482805) (lf 136903762043093) (lf 3326211)) (node (node (lf 5838659603) (lf 16643981419) (lf 5838659603) (lf 5838659603)) (lf 69823350956063) (lf 140202699612375) (lf 3293515)) (node (lf 253969) (lf 12101424440460528091144) (lf 136904835915977) (lf 126453501706256)) (node (lf 8560081976655523119240) (lf 62127843418185) (lf 1859763) (lf 1335403)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 132506252353681) (lf 9372081034554964132026)) (node (node (lf 113811198713999) (lf 16912449603) (lf 113811198713999) (lf 113811198713999)) (lf 12819292327) (lf 16846119067) (lf 3309863)) (node (lf 172041) (lf 1630403) (lf 15906709669) (lf 3424615)) (node (lf 1351717) (lf 12175328519692063703106) (lf 68727060930605) (lf 131951865233436))) (node (node (node (lf 7231862348606289805445) (lf 131953475846196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 121510330785989) (lf 1720444884026638398)) (node (node (lf 12013707411) (lf 14227955796) (lf 12013707411) (lf 12013707411)) (lf 12685107355) (lf 139103322218701) (lf 3408183)) (node (lf 4093878299) (lf 14295801989) (lf 131407277777063) (lf 3408249)) (node (lf 56628003282983) (lf 14027432133) (lf 140203907735783) (lf 126454441230366))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 1540282755446259734) (lf 16980517089)) (node (node (lf 83418980840616371454885892) (lf 15772418144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 139100906021045) (lf 69825364418639) (lf 3342661)) (node (lf 87421577519247) (lf 127008023109831) (lf 66528037642313) (lf 3539327)) (node (lf 8486285992611741450374) (lf 14027448519) (lf 13577312605488510992432) (lf 1597603))) (node (node (node (lf 900812293645844612) (lf 13423370312) (lf 900812293645844612) (lf 900812293645844612)) (lf 12148170917) (lf 123709622493385) (lf 3514795)) (node (node (lf 5838921751) (lf 17046683755) (lf 5838921751) (lf 5838921751)) (lf 69823216607263) (lf 122609976598687) (lf 3391829)) (node (lf 6509813777) (lf 12101532530700077006856) (lf 16175145161) (lf 138548129792016)) (node (lf 1532077) (lf 101553901350691461298487312) (lf 991317) (lf 16643981347)))) (node (node (node (node (lf 1089541) (lf 139649252048936) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 8855446076609906933904) (lf 16980599005)) (node (node (lf 927837191354310790) (lf 116561655005256) (lf 927837191354310790) (lf 927837191354310790)) (lf 12282405033) (lf 53332555767885) (lf 3457321)) (node (lf 87421711769747) (lf 46734412161093) (lf 129757943185572) (lf 3178857)) (node (lf 10773132750418740527108) (lf 1925325) (lf 16175177901) (lf 10603487262))) (node (node (node (lf 2617434119) (lf 12214337590) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 121510330671253) (lf 140204578824415)) (node (node (lf 14161207443) (lf 138552693194836) (lf 14161207443) (lf 14161207443)) (lf 12550824091) (lf 121510330736797) (lf 3522871)) (node (lf 86322065875085) (lf 56630151028807) (lf 1071984270166999238) (lf 3506553)) (node (lf 56628540137479) (lf 14832738501) (lf 140203773452463) (lf 138549069316126))) (node (node (node (lf 2751602697) (lf 13422362688) (lf 2751602697) (lf 2751602697)) (lf 1080961228892078224) (lf 122609976533143) (lf 139654890127584)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971869) (lf 140202833862875) (lf 3424585)) (node (lf 105014031999119) (lf 7896134315035445444742) (lf 13282196222757367775272) (lf 92368640737296)) (node (lf 10920940888539839889416) (lf 16040714439) (lf 16175194349) (lf 14228414548))) (node (node (node (lf 95117487743109) (lf 14362894422) (lf 95117487743109) (lf 95117487743109)) (lf 12685058197) (lf 1117012018962530504) (lf 3326229)) (node (node (lf 100615985488019) (lf 139654083887216) (lf 100615985488019) (lf 100615985488019)) (lf 105015642808479) (lf 9371954918371161129118) (lf 3473751)) (node (lf 794653) (lf 119310502125705) (lf 15638012073) (lf 92369446043676)) (node (lf 1532067) (lf 132506252353743) (lf 696373) (lf 17046683683))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274838056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 114912724066449) (lf 2040025)) (node (node (lf 112711552966797) (lf 876611) (lf 112711552966797) (lf 112711552966797)) (lf 170428463505446) (lf 14967087323) (lf 3490073)) (node (lf 118209782210711) (lf 4362592317) (lf 15101321425) (lf 3211615)) (node (lf 794689) (lf 7969930299079227113608) (lf 909419) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 14698602707) (lf 16980484285)) (node (node (lf 7674638247921714299016) (lf 131954818023496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 136351657132200) (lf 123709890977949) (lf 3244331)) (node (lf 102815008776339) (lf 112713432342661) (lf 61029808136231) (lf 3441009)) (node (lf 99517413499013) (lf 1679437) (lf 139104127393965) (lf 10603724830))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 62126769446953) (lf 990910679573102740) (lf 17114833137)) (node (node (lf 3556941843) (lf 15772336214) (lf 3556941843) (lf 3556941843)) (lf 68723839311931) (lf 9298167940976408625308) (lf 3440961)) (node (lf 121506572181645) (lf 98531217785703672605851654) (lf 1908841) (lf 3391869)) (node (lf 127005875314855) (lf 15906480269) (lf 8855513644349823500462) (lf 12080930868))) (node (node (node (lf 110510650499207) (lf 876608) (lf 110510650499207) (lf 110510650499207)) (lf 12282388627) (lf 999917328870719638) (lf 3227907)) (node (node (lf 954848892909928580) (lf 139653412798566) (lf 954848892909928580) (lf 954848892909928580)) (lf 35738356211743) (lf 140202833862863) (lf 3195211)) (node (lf 999903581552427150) (lf 40136939708425) (lf 136905372803303) (lf 116557896908816)) (node (lf 11342766217) (lf 1712209) (lf 2056403) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 11879686285) (lf 132506252353737) (lf 17114816731)) (node (node (lf 113809185431687) (lf 16107724912) (lf 113809185431687) (lf 113809185431687)) (lf 12819292339) (lf 16846151899) (lf 3178789)) (node (lf 963870385950048390) (lf 565315) (lf 15101272273) (lf 3490145)) (node (lf 1368227) (lf 8560262142083443753096) (lf 2056427) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 1744981) (lf 210015244632126)) (node (node (lf 1234000593027235859) (lf 117661971955796) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 4094124059) (lf 123709890928845) (lf 3391797)) (node (lf 981886983818403986) (lf 14295867589) (lf 13208364209916567142438) (lf 3539313)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 62129856897071) (lf 116558836432926))) (node (node (node (lf 11208417415) (lf 15772074038) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 188022797295638) (lf 17114734817)) (node (node (lf 3556941829) (lf 139652339056726) (lf 3556941829) (lf 3556941829)) (lf 68723839311901) (lf 69825498701903) (lf 3178821)) (node (lf 990895282651873428) (lf 127008023060679) (lf 66527500755017) (lf 3441023)) (node (lf 127005338427527) (lf 5302181903) (lf 62129856913457) (lf 1335360))) (node (node (node (lf 110512261111941) (lf 16912449600) (lf 110512261111941) (lf 110512261111941)) (lf 33538661720085) (lf 123709622509769) (lf 3350935)) (node (node (lf 3691241495) (lf 16644923512) (lf 3691241495) (lf 3691241495)) (lf 69823216705591) (lf 122610245099679) (lf 3342667)) (node (lf 532511) (lf 99135754491495030974873608) (lf 136904835915945) (lf 9664552976)) (node (lf 10994736881380318609442) (lf 62128917192777) (lf 1728691) (lf 1925283)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 8855446076609906966728) (lf 2072701)) (node (node (lf 96217938911367) (lf 16913031292) (lf 96217938911367) (lf 96217938911367)) (lf 12819292311) (lf 9224371956933029675162) (lf 3375401)) (node (lf 153933104447496) (lf 1728707) (lf 15637979301) (lf 3457383)) (node (lf 29140078370853) (lf 1695949) (lf 13429788191944845393964) (lf 136349911810076))) (node (node (node (lf 1105927) (lf 136351522422836) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 117112149942421) (lf 17114816751)) (node (node (lf 14161191059) (lf 15772319828) (lf 14161191059) (lf 14161191059)) (lf 16845873339) (lf 123709890863261) (lf 3424567)) (node (lf 4093878293) (lf 7822338331541218279556) (lf 128108608413863) (lf 3424633)) (node (lf 30239321546759) (lf 14832771277) (lf 132507192058063) (lf 10604077086))) (node (node (node (lf 2751537157) (lf 139650191573046) (lf 2751537157) (lf 2751537157)) (lf 132503030800529) (lf 119311441649815) (lf 16712081633)) (node (node (lf 99516339626131) (lf 131956428636256) (lf 99516339626131) (lf 99516339626131)) (lf 139100906021021) (lf 69825364418591) (lf 3162439)) (node (lf 105014032031887) (lf 118211393151111) (lf 66528037642281) (lf 85771570872336)) (node (lf 1384489) (lf 14966989007) (lf 13577312605488510795824) (lf 13422362659))) (node (node (node (lf 900812294115631238) (lf 14227767363) (lf 900812294115631238) (lf 900812294115631238)) (lf 12148170901) (lf 136904298930389) (lf 3547567)) (node (node (lf 47832446984211) (lf 17047576702) (lf 47832446984211) (lf 47832446984211)) (lf 105015911309471) (lf 140202699579551) (lf 3539285)) (node (lf 6510092319) (lf 114912455614661) (lf 16175145129) (lf 139647641436176)) (node (lf 1433763) (lf 123709085573321) (lf 991285) (lf 16644333688)))) (node (node (node (node (lf 4630814725) (lf 100067638165556) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 8855446076609772716176) (lf 16980598973)) (node (node (lf 5435957257) (lf 117661166649416) (lf 5435957257) (lf 5435957257)) (lf 16711606453) (lf 105180088500219139439820828) (lf 3506473)) (node (lf 102815008792731) (lf 46734143692805) (lf 127558517031076) (lf 3309933)) (node (lf 99517413531813) (lf 1695939) (lf 139104396091565) (lf 10940039198))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 990910679573217476) (lf 140204578824383)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (lf 16845856923) (lf 139103053717661) (lf 3391803)) (node (lf 103914386186389) (lf 56630687899719) (lf 1071984270166999206) (lf 3539321)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 131407143362735) (lf 139648580960286))) (node (node (node (lf 4899086345) (lf 14227767360) (lf 4899086345) (lf 4899086345)) (lf 12282405043) (lf 999917878962176198) (lf 139654621692128)) (node (node (lf 117108525670533) (lf 15772467302) (lf 117108525670533) (lf 117108525670533)) (lf 139100905906333) (lf 123710025195679) (lf 3457353)) (node (lf 855771350710796430) (lf 8486430125394151096454) (lf 16175145191) (lf 98965710602256)) (node (lf 10920940892388331929608) (lf 13893165199) (lf 16175194321) (lf 14362001443))) (node (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 12148056213) (lf 1117015867454570696) (lf 3375385)) (node (node (lf 118208171532435) (lf 138555109113976) (lf 118208171532435) (lf 118208171532435)) (lf 140200551833775) (lf 1843297) (lf 3490135)) (node (lf 6509797393) (lf 128106595147913) (lf 136905372803273) (lf 98966515908636)) (node (lf 1925307) (lf 123709085573265) (lf 2039929) (lf 17046986878))))) (node (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 132506252353741) (lf 17114833147)) (node (node (lf 918828891648401540) (lf 1925187) (lf 918828891648401540) (lf 918828891648401540)) (lf 170428463505430) (lf 14832853203) (lf 3522841)) (node (lf 118209782145159) (lf 4362592305) (lf 123709890961617) (lf 3318163)) (node (lf 303139) (lf 8560226109437932765320) (lf 1941739) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 14430134419) (lf 1139548160517701820)) (node (node (lf 936845489248256140) (lf 136352864600136) (lf 936845489248256140) (lf 936845489248256140)) (lf 16644489384) (lf 139103053766869) (lf 3309867)) (node (lf 120407194820755) (lf 14295834821) (lf 1612349146718330950) (lf 3457393)) (node (lf 12148121765) (lf 5436448837) (lf 9298240007368015970476) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (lf 62125695639569) (lf 1761367) (lf 17114833121)) (node (node (lf 5704425491) (lf 131955757547606) (lf 5704425491) (lf 5704425491)) (lf 35738221977645) (lf 1826911) (lf 3506497)) (node (lf 121508719730829) (lf 118211393167559) (lf 66528037642343) (lf 3416479)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 9372026984762365821102) (lf 12214255651))) (node (node (node (lf 110512261111943) (lf 1925184) (lf 110512261111943) (lf 110512261111943)) (lf 12550824083) (lf 123709622509781) (lf 3252619)) (node (node (lf 1237015) (lf 16107044971) (lf 1237015) (lf 1237015)) (lf 69823350956087) (lf 123710025097375) (lf 3244363)) (node (lf 253981) (lf 44535120437257) (lf 132506789404873) (lf 117657408552976)) (node (lf 97318121808009) (lf 53331750412361) (lf 2056371) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 123709085524113) (lf 17114816699)) (node (node (lf 96217938927759) (lf 16643981379) (lf 96217938927759) (lf 96217938927759)) (lf 12282388647) (lf 14967070875) (lf 3309861)) (node (lf 188437) (lf 581699) (lf 1013431976714764496) (lf 3514795)) (node (lf 1466531) (lf 647235) (lf 1941613) (lf 126454307012636))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 51132995510293) (lf 210015244501054)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (lf 1414164371881811994) (lf 139103322218709) (lf 3522869)) (node (lf 981886983952621714) (lf 117111747289221) (lf 1612349146650951718) (lf 3252619)) (node (lf 1368103) (lf 7315497029) (lf 69826572574799) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 188022327394326) (lf 16980582641)) (node (node (lf 5704425477) (lf 126458870415456) (lf 5704425477) (lf 5704425477)) (lf 95509714830349899516968988) (lf 69825498701855) (lf 3227973)) (node (lf 990895282651873420) (lf 118210990497927) (lf 66527500754985) (lf 3473791)) (node (lf 127005875298439) (lf 7449862223) (lf 62129856716849) (lf 548899))) (node (node (node (lf 110512261177481) (lf 17046683712) (lf 110512261177481) (lf 110512261177481)) (lf 1387141674136010772) (lf 136904298930391) (lf 3449251)) (node (node (lf 5838725143) (lf 16912449643) (lf 5838725143) (lf 5838725143)) (lf 69823216672815) (lf 140202699612319) (lf 3359055)) (node (lf 794655) (lf 12101532526851584983048) (lf 128108608430249) (lf 131951059927056)) (node (lf 1433773) (lf 62127843385361) (lf 137454121795762) (lf 16107044899)))) (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 8855378520966094717072) (lf 1711436585126035516)) (node (node (lf 113810124955783) (lf 17046683715) (lf 113810124955783) (lf 113810124955783)) (lf 12282290327) (lf 1810525) (lf 3408169)) (node (lf 10404368998033204142098) (lf 1859779) (lf 15906414757) (lf 3506535)) (node (lf 29139809902597) (lf 1679555) (lf 16980517101) (lf 138548935098396))) (node (node (node (lf 1543577607) (lf 138550545711156) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 121510599237829) (lf 17114816735)) (node (node (lf 10403111059) (lf 131955623329876) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 139103322218653) (lf 3473719)) (node (lf 6241361941) (lf 1630279) (lf 127008828350631) (lf 3449251)) (node (lf 56628540153895) (lf 15906513101) (lf 132507192058031) (lf 131951999451166))) (node (node (node (lf 4899020805) (lf 548928) (lf 4899020805) (lf 4899020805)) (lf 1080961229026328744) (lf 122609976631495) (lf 139654890193136)) (node (node (lf 117108525670547) (lf 136354475212896) (lf 117108525670547) (lf 117108525670547)) (lf 103915996946589) (lf 105784551419033653416149022) (lf 3375433)) (node (lf 122606218076303) (lf 127007486173319) (lf 62129453998121) (lf 86871082516496)) (node (lf 10920688686960707141640) (lf 16040730831) (lf 13577312605488242360368) (lf 13423108168))) (node (node (node (lf 900812294115631236) (lf 14228676692) (lf 900812294115631236) (lf 900812294115631236)) (lf 99517816152213) (lf 136903762026697) (lf 3383707)) (node (node (lf 47832447049751) (lf 136355548954736) (lf 47832447049751) (lf 47832447049751)) (lf 140200551866551) (lf 140202699514015) (lf 3359063)) (node (lf 237585) (lf 119310502125765) (lf 16712016073) (lf 86871887822876)) (node (lf 1532079) (lf 132505178595529) (lf 1024085) (lf 16912449571)))) (node (node (node (node (lf 9463472261) (lf 12080119860) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 14430150867) (lf 139105067180253)) (node (node (lf 114910844559501) (lf 123158724870216) (lf 114910844559501) (lf 114910844559501)) (lf 16711606441) (lf 105181121531399715726917660) (lf 3522857)) (node (lf 120407194837147) (lf 11953868503918561476612) (lf 129757540286628) (lf 3285391)) (node (lf 11611218085) (lf 1794255) (lf 16980484301) (lf 92369580261406))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 62125695672361) (lf 990910679573217428) (lf 140203773386943)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 9224227824150620029082) (lf 139103053652125) (lf 3309885)) (node (lf 103914386186381) (lf 47833655336967) (lf 1044962122311188646) (lf 3187075)) (node (lf 88859811120685952352403462) (lf 13758931085) (lf 140203773255855) (lf 11274616867))) (node (node (node (lf 40134926016521) (lf 14362001472) (lf 40134926016521) (lf 40134926016521)) (lf 12550840499) (lf 999917878962176150) (lf 138555110064352)) (node (node (lf 117110136348821) (lf 131956831289446) (lf 117110136348821) (lf 117110136348821)) (lf 1135011022429847708) (lf 123710025162959) (lf 3490121)) (node (lf 999886538786652302) (lf 8486466154191170060422) (lf 16712016103) (lf 9664200720)) (node (lf 10920940892388331913224) (lf 16040845519) (lf 16175177937) (lf 14362632278))) (node (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 103915996881045) (lf 1117015867454554312) (lf 3408153)) (node (node (lf 118209782145171) (lf 139654620758136) (lf 118209782145171) (lf 118209782145171)) (lf 140200551833759) (lf 1585320401457348688) (lf 3539287)) (node (lf 6510092317) (lf 128107132035269) (lf 136904835670185) (lf 100066027552796)) (node (lf 1053944579064430754) (lf 132505178595473) (lf 25233924200) (lf 98967321215016))))) (node (node (node (node (node (lf 1204357) (lf 109962437656616) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 123709085556881) (lf 16980599003)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 170427993604118) (lf 16846135515) (lf 3244315)) (node (lf 819742003734659206) (lf 1441187619047702576) (lf 15101305049) (lf 3375457)) (node (lf 319523) (lf 8560262138234951729288) (lf 1958123) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 14698569875) (lf 2089087)) (node (node (lf 936845489248256136) (lf 138551887888456) (lf 936845489248256136) (lf 936845489248256136)) (lf 16644473000) (lf 121510733455517) (lf 3326251)) (node (lf 981871590655615122) (lf 117111478853765) (lf 1612349146718330918) (lf 3482023)) (node (lf 11611185285) (lf 6241787981) (lf 1957999) (lf 13087522846))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 62126769446929) (lf 52232641372183) (lf 17114800369)) (node (node (lf 3557007381) (lf 136353804124246) (lf 3557007381) (lf 3557007381)) (lf 68723839311925) (lf 69825498701915) (lf 3522881)) (node (lf 846763051944411276) (lf 127007486189767) (lf 62129454243913) (lf 3359103)) (node (lf 100617059360903) (lf 5436465223) (lf 9372022478413690945710) (lf 12215148598))) (node (node (node (lf 92918464454789) (lf 16107044928) (lf 92918464454789) (lf 92918464454789)) (lf 6863008549520194945170) (lf 119311441764553) (lf 3293443)) (node (node (lf 3691175955) (lf 16108052592) (lf 3691175955) (lf 3691175955)) (lf 69823350956079) (lf 140202833862815) (lf 3260747)) (node (lf 6509813789) (lf 12101532530700077023300) (lf 132506789404841) (lf 123154966773776)) (node (lf 11342749833) (lf 62127843434569) (lf 1859795) (lf 1925155)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 132505178546321) (lf 16846119099)) (node (node (lf 113810124972175) (lf 16644595832) (lf 113810124972175) (lf 113810124972175)) (lf 12282388631) (lf 14698569883) (lf 3162407)) (node (lf 188425) (lf 1614019) (lf 1892579) (lf 3359079)) (node (lf 1859747) (lf 745539) (lf 68727060930637) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 15772057652) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 1531274456545656852) (lf 1720444884026638398)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 12819341499) (lf 123709890928797) (lf 3359031)) (node (lf 1286173) (lf 13758931077) (lf 131407277777095) (lf 3375481)) (node (lf 30239724216359) (lf 7315628109) (lf 69826572574767) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 97318390276241) (lf 1540282755446259734) (lf 16980582625)) (node (node (lf 5704687637) (lf 15033262176) (lf 5704687637) (lf 5704687637)) (lf 103916399665309) (lf 69825364451415) (lf 3293509)) (node (lf 990895282651824268) (lf 127007083520135) (lf 57731273269289) (lf 3506559)) (node (lf 6715398561535624495238) (lf 100949364644900102929432590) (lf 13577312605488510992464) (lf 1335363))) (node (node (node (lf 756683911430455428) (lf 13422362691) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685058227) (lf 136903762043081) (lf 3482023)) (node (node (lf 5838659591) (lf 16913358972) (lf 5838659591) (lf 5838659591)) (lf 69823216672799) (lf 140202699579599) (lf 3211601)) (node (lf 4362330129) (lf 12101532530700077023240) (lf 16712081641) (lf 136349106503696)) (node (lf 1417379) (lf 101553310987325458780586000) (lf 1024121) (lf 16107462768)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 8855446076609906966672) (lf 16980599021)) (node (node (lf 113811198828687) (lf 17047249022) (lf 113811198828687) (lf 113811198828687)) (lf 855784546461073558) (lf 53332555817045) (lf 3424553)) (node (lf 10404369013426501156891) (lf 1613893) (lf 129757943185604) (lf 3539303)) (node (lf 10773096719422698307588) (lf 1794253) (lf 16175177933) (lf 139648446742556))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 119311307415701) (lf 17114718431)) (node (node (lf 12013723795) (lf 136353669906516) (lf 12013723795) (lf 12013723795)) (lf 16845889723) (lf 139103053717709) (lf 3506487)) (node (lf 6241624093) (lf 47834058006599) (lf 131407143297191) (lf 3473785)) (node (lf 56627600613383) (lf 14027432077) (lf 140203773452495) (lf 136350046027806))) (node (node (node (lf 40134925950981) (lf 1597504) (lf 40134925950981) (lf 40134925950981)) (lf 1080961229026295952) (lf 118211661586583) (lf 139654890193120)) (node (node (lf 117110136283283) (lf 138553498501216) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 123710025195735) (lf 3408201)) (node (lf 122608365592731) (lf 127008023044231) (lf 66527500509225) (lf 9663963152)) (node (lf 10920940892388331929636) (lf 14966972615) (lf 13577312604388730732592) (lf 14227767331))) (node (node (node (lf 86321394720901) (lf 14362001475) (lf 86321394720901) (lf 86321394720901)) (lf 12685058213) (lf 136904298930377) (lf 3490067)) (node (node (lf 47832446984199) (lf 138554572243056) (lf 47832446984199) (lf 47832446984199)) (lf 140200551866527) (lf 9371954918371161194702) (lf 3424599)) (node (lf 532509) (lf 110514274869385) (lf 16712016041) (lf 10940022812)) (node (lf 1925295) (lf 114912858284177) (lf 1024053) (lf 16912769148)))) (node (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 14698586323) (lf 139105067180221)) (node (node (lf 792713258540826760) (lf 126457259802696) (lf 792713258540826760) (lf 792713258540826760)) (lf 16711590057) (lf 123709890978005) (lf 3162411)) (node (lf 102814874558611) (lf 117111747322053) (lf 129757942939812) (lf 3375473)) (node (lf 12148088997) (lf 1794243) (lf 16980484269) (lf 98966650126366))) (node (node (node (lf 10134560903) (lf 109963377180726) (lf 10134560903) (lf 10134560903)) (lf 62126769446957) (lf 972894631594852500) (lf 1148555359906676926)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1548349) (lf 9298167940976811344028) (lf 3350935)) (node (lf 121508719730843) (lf 56629748359175) (lf 1071984270166769830) (lf 3219847)) (node (lf 96218610196615) (lf 15906611405) (lf 9372026984762366017742) (lf 11275624488))) (node (node (node (lf 4899282953) (lf 15033172032) (lf 4899282953) (lf 4899282953)) (lf 12148170899) (lf 972895731106496662) (lf 3162371)) (node (node (lf 117110136283269) (lf 136354877866086) (lf 117110136283269) (lf 117110136283269)) (lf 1564735) (lf 140202833862871) (lf 3539273)) (node (lf 999903581552459926) (lf 8486466157489704943750) (lf 15638257865) (lf 9664225296)) (node (lf 11342766245) (lf 16040714383) (lf 8892402629997261095088) (lf 15033172003))) (node (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 846776247694688404) (lf 1794139) (lf 3424537)) (node (node (lf 100615985488007) (lf 139654889193596) (lf 100615985488007) (lf 100615985488007)) (lf 140200551768223) (lf 15101321437) (lf 3178845)) (node (lf 532497) (lf 128107668906181) (lf 9150666052579047833768) (lf 10469507100)) (node (lf 1417261) (lf 123709085556937) (lf 16712016089) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18b2480c33b0891 0x8440a3490385de 0x1341f0420f841e 0x89c09684e502c6) (w 0x212482c1f50446 0x1d2437a4085877a 0x14a2484c6d5120f 0x19be37c866f0e26)) (q (w 0x19ec485c7490d5d 0x1d143a1490d850a 0xbb40d782828e87 0x1a2c351819703d6) (w 0x197c33186610cca 0x17a429d41978006 0x243e2d4862a8d17 0x17ac219819f04fd))) (q (q (w 0x53c158812c9223 0x1d2c31649138292 0xe82336c6f70cda 0x5a48ac4e509b6) (w 0x10ec21e802d01aa 0x24662f1843c922f 0x1d1a48dc0f50509 0x34c0a3491d8e92)) (q (w 0x19b4225491f8232 0x248e07a84d31243 0x249626e834508c1 0x249e06f8327087d) (w 0x24a613182610255 0x24ae41885951069 0x21ac496c64f10bd 0x216423a885a925f)))) (q (q (q (w 0x1904435493190d2 0x1b8a49ac86d1267 0x15142ea49378e7e 0x24ee49a88689273) (w 0x24f638987270df1 0x145a49fc7450de1 0x14f24a0c3250b2a 0xd2c29e49438386)) (q (w 0x1c2e386870a928b 0x11724a3c34b08bd 0xc7c21d494989c2 0x25361a684609297) (w 0x1b024a7c2e50c59 0x182415e49518e92 0x255618f844292a7 0x1c3c4abc7490e3d))) (q (q (w 0x1a9438286e892b3 0x5a4adc1eb0722 0xf2c224495d81ae 0x7ac33586a68797) (w 0x257e20e843c8d4f 0xe824b0c4bb0879 0xe224b1c4a70972 0x7f24b2c3870762)) (q (w 0x1d143554967840e 0x1fcc44780168d57 0x25a61a6845e911f 0x7f24b5c119002d) (w 0x25443a342f585ea 0x9fc2f5844092a3 0x1cca4b6c19f064a 0x1c3a399c6c30e6a))))) (q (q (q (q (w 0x181c249496f8e92 0x1a9635281ea92e3 0xe823a3c9570e8d 0x124a4abc4830772) (w 0x112a090c4270242 0x5a37ac6750dea 0x226a3d3c79b0f4e 0x5a4b9c351068e)) (q (w 0x258c48b49758662 0x257606f895c92c7 0x110c20f83bf0741 0x84c0d5802b087e) (w 0xc9428b851b03be 0x9fa4bbc8c30316 0xecc16e838b0042 0x5c18f8443096e))) (q (q (w 0x17ac20f84210742 0x97c24385ec92f3 0xc9c18f80170742 0x25744bc843f087a) (w 0x73c0f681f512f3 0x4bc4bb829f0536 0x110a4bbc8c30316 0x5c25c831f01b6)) (q (w 0x258c20f84210742 0x25de4bb878912f7 0xe844aac4b912a9 0xc9421f497d883e) (w 0x2606198843e92ff 0x255e21f89570879 0x7d424586350c21 0x37c4c0463583ee)))) (q (q (q (w 0x107418880fb002e 0x26161da85169307 0x10ea4c3c4130762 0x18641d089898656) (w 0x263617282829317 0x56c1eb848d09ed 0x186421e44f782c6 0x19cc37e498f8bda)) (q (w 0x146a4c8c6b908a2 0x107c1d04993864a 0x265e30785ec932b 0x25e44b180dd12f9) (w 0x25e60e781ed03ea 0x108422180db002d 0x25e24bec9630972 0x11d40c5829f0536))) (q (q (w 0xb4056801692f3 0x122c21d843d08ba 0x258a4ccc41d090e 0x62c1888359083a) (w 0x1cd437b499b809e 0x11244cec74b0def 0x268639a86d8933f 0x1d2c359c7350d65)) (q (w 0x269631682831347 0x145c28d82130b49 0x26a616b81fc934f 0x1c8c34bc7350d2d) (w 0x26a616889a89357 0x26b633a86af050d 0x11224d7c331134d 0x1d1436b49b18992)))))) (q (q (q (q (q (w 0x12a424946f18de2 0x167428b49b3823a 0x26de2ce8518936b 0x7f413286090bd9) (w 0x1464197819d002e 0x7f24dcc59d0a2e 0xc02169c2d305b6 0x26ee0b1815d056a)) (q (w 0x2fa334c66b0cd1 0x9842f6466b84be 0x1d3c38584fc937b 0x26fe38686fa8e17) (w 0x181c2f649c18d6e 0x133417789a49387 0x19c437d844c938b 0xa1a4e3c2890d6e))) (q (q (w 0x1bee37d86710d6e 0x7840e749c9889e 0x18340fe49cb8442 0x273e0c1885c939b) (w 0x1b7a4e4c0f11391 0x13dc3d149d18ce6 0x1b724e9c4fb02da 0x275e34d89d58e1a)) (q (w 0x15541f581db06de 0x272441c49d98486 0x276e0c1886c9393 0x1a124eec18310b5) (w 0x198c00146858ce6 0x1bc41b446638cca 0x46c0af4665885e 0x2786211899693bf)))) (q (q (q (w 0x1ae24f1c6730d39 0x7040fe46b98ce6 0xfac2aa836e93cb 0x1ab24f4c05f13cf) (w 0x6043ae46738ce6 0x27ae1f583668d5b 0xdb2351c6a303d5 0x1b941c849ed80be)) (q (w 0xb5416781fc8dcb 0x27c6432877f13df 0x23da392c7270e49 0x47424949f38c8e) (w 0x27de30584ed13eb 0x20da4ecc05f13b1 0x278c0ec49f98bf2 0x17c2aa89e70dbe))) (q (q (w 0x60c42c880110ce 0x64432681df13f7 0x27f619a81ad0696 0x26324ffc02100e1) (w 0x1b6a33ac6750d5e 0x2ec13346db8e4e 0x17b415c81fc9403 0x188430b859f0926)) (q (w 0x16144dc85190742 0x20724dcc3110a32 0x26dc1d04a038bf2 0x108c18885f9105e) (w 0x14cc027818b1372 0x26e60e083510a6a 0x60c502c16d0f45 0x28262fc881a940f))))) (q (q (q (q (w 0x16141d084eb140d 0xa7c4dc8519136e 0x27f41a885350622 0x5e43bf49b98a66) (w 0x167c3124a078306 0xa420980a89417 0x146c4db83330046 0x76c0c082370eba)) (q (w 0x172421584fb0622 0x1b74338869b0aaa 0xcd4400805f13ce 0x14d429981ad0306) (w 0x26e44fe83510696 0x17c02d87588ce3 0x279e2cf85189373 0x21624fec0eb0511))) (q (q (w 0x19c61a586710306 0x1992506c18310cd 0x193450646658192 0x197c00146718ce2) (w 0x17e441a465f8cc2 0x27f617789fc8cc3 0x19c4507c18310d5 0x1bec22646718bea)) (q (w 0x2144509c0f11423 0x232414d81ad066a 0x1c9c34c4a158ce2 0x198650a86608d33) (w 0x19824e6c58b1399 0x3c414346618bea 0x13240d689c8942b 0x19c442e8613126a)))) (q (q (q (w 0x280a330c3350cc2 0xe82330c6610536 0x1cd433f4671823a 0x19860c186608cff) (w 0x27224e5c18b1395 0x2722501c85d0992 0x19844ee49c98306 0x286626489ce942f)) (q (w 0x7ee13381fb0741 0x10f41dc80b7094a 0x17b250dc43f131e 0x186425b84a503f6) (w 0x2b400b802d0876 0x11a420e845d1436 0x13c0c5831106a2 0x7ee2628a190a6a))) (q (q (w 0x27644b989771135 0x217446188c51016 0x6b40c583350622 0x25ce29a8533009e) (w 0x25cc4bbc41d08b9 0x226a4b9c1c3052a 0x2174462880b13b2 0x25cc23484751433)) (q (w 0x131426481fb0386 0x7ee32681ad066a 0xd641ed818313a5 0x262a4e9c311088a) (w 0x11542f6858b0c0e 0x274c4b98a1907ae 0x13c0d683350622 0x285c32686410a6a))))))) (q (q (q (q (q (q (w 0xa3414882950386 0x252c1d044558c06 0x18662f686070c32 0xe661cc897d140d) (w 0x145a30cc9950c31 0xc941cc86190b0a 0x180c1468455068e 0x14cc027818b0622)) (q (w 0x273a1ccca170a6a 0x281c25d8917083a 0x2724027818b0622 0x285c0fd81ad066a) (w 0x60c50141fb8732 0xcd41cc81fb08d2 0x24d20fdca17035a 0x7ee30981fb0306))) (q (q (w 0x13c188834712f1 0x281a1ccc5350a66 0x10844ba44558976 0x257422a843d0886) (w 0x180c188818b009e 0x73a0fdca1703f6 0x60c40044558536 0x1ea248bc29f0c33)) (q (w 0x58435687b513b2 0x51409f816d014a 0x18443018647087a 0x7ec0d683350bc6) (w 0xd641eb83d1073a 0x146a0a2c04f0622 0x25ce00b86ad8662 0xb740a285ed0842)))) (q (q (q (w 0x14d4299826f04ee 0x245c0fd818b12ba 0x8a411581f503da 0x7dc1cc83110442) (w 0x97c4b94145809e 0x10744b182dc84df 0xc440a2835108d2 0x7b40fd804f0316)) (q (w 0x41a0a2c1f703ea 0x121c2f6825f1306 0x10fc22e83b90742 0x11a420e8957087a) (w 0x13c4ae853506a2 0x7dc0e483110316 0x9be138826e922f 0x10fc28a85df13f5))) (q (q (w 0x6440d480170842 0xcd4301826f04fe 0x14d429b8533035a 0x88414f818b12ba) (w 0x245c1ac83d1028a 0x13c0fb83990622 0x13c0c5829f08aa 0x9be072844c828b)) (q (w 0xb7610b82b305b9 0x516330814513b9 0x21aa1ccc2fd0c7d 0x17dc42844558bee) (w 0x245e0c184548cc3 0x4640a541fb83f6 0xd6423a897a92af 0x2576027818b0622))))) (q (q (q (q (w 0x266a4b1c07b0149 0x25764ae834b08d2 0x53c0a5807712d5 0x2924b5c437086a) (w 0xcc4220497384a2 0x25e6198844292eb 0x10ea4bdc3250715 0x98c2f6497d864a)) (q (w 0x46405f49838842 0x1084131898b81aa 0x60c0fd881c932b 0x60c40e4145828a) (w 0x266e0bc877a83f7 0x22e24e4c58d0c29 0x1d2434949cf8bf2 0x2582357c6af13a7))) (q (q (w 0xbbc49149d98842 0x27ee2fc88409247 0x572501c11d0295 0xae42f64a17815e) (w 0x24dc38142bb8576 0x17d441249378722 0x18a43a385d09433 0xc5c1c989a69437)) (q (w 0xcd4236836d06b2 0xf6c3384a1d8622 0xc4448a816302be 0x2456270850c8ce3) (w 0x287e32785f711fd 0x1462510c14511b2 0xdb2511c51b0776 0xc5c22149d793ae)))) (q (q (q (w 0xf5c1e8850c944b 0x5dc3cb895d095e 0x51446c886d11e6 0x289e2fa88fe92bb) (w 0x2364327895d1176 0x274450e495d828a 0x17c2aa81db0d3a 0x22a447c88f30486)) (q (w 0xa7c40c469d88ee 0x288441b895d0d3a 0x14d4299804f035a 0x236443686530c9e) (w 0x26ac0ed469d828a 0x19042fb88d692bb 0x51434e89ab8c92 0x274414d882893a3))) (q (q (w 0x28760a2869d0c92 0x28864ff83c30145 0x211419a8a131179 0x1a7432481ad143a) (w 0x288428b4a13828a 0x10fa510c9a70a36 0x28843b34a29883a 0xdbc18b83e307da)) (q (w 0x1a6c38686dd06da 0x227402f855503b6 0x14cc19a8a130696 0x88412188d10a6a) (w 0x217c50e81cf0456 0x6b432388d30c82 0x1924027818b03a6 0x20a229ac1450d3a)))))) (q (q (q (q (q (w 0x14d440689d1053e 0x14d634e8649028a 0x1a7626982e90c59 0x15544e8c05f03b5) (w 0x28761f6836e9427 0x29a510c09702c1 0x16a43144a2b811a 0x18a43a385d4945b)) (q (w 0x28be39a874a8e8f 0x28c62ae850f0a79 0x28ce00380050211 0x7f251ac07b029d) (w 0x1bc41b84a378b72 0x28e626e845a8de3 0x28ee21184d708b5 0x28f607e842508bd))) (q (q (w 0x28fe02f80590ec1 0x1132520c70d0e29 0x1b7249ec52b127a 0xf642e246dd9482) (w 0x17444ac85249483 0x290e484836c92b3 0x1c8a522c50f0a75 0x1c442e88a478e6a)) (q (w 0x292e38f85d49493 0x240a524ca490a4d 0x1d2c3184a4d89a6 0x1c42318c7110e6a) (w 0x9f428e4a2f945e 0x1c4e393871284fb 0x10fa387c9d30e1d 0x291c36c47278a26)))) (q (q (q (w 0xfb41b885d70db3 0x23411a49d380ba 0x293e19a853c948f 0xaf2528c9070e5d) (w 0x26742254a538236 0x25de232897694ab 0x227a52bc11b0295 0x22e252cc5570a9a)) (q (w 0x29762f78a5b8be2 0x297e45a85a9115d 0x14f24b3c22312cd 0xfb41b84a618086) (w 0x19a6334800294c7 0x14f2532c4df08c1 0x1472533c50f0ab6 0x1741b84a69841a))) (q (q (w 0x29b620680a694d7 0x29a537c08d02c5 0xbec17a4a718112 0x175436c836e85eb) (w 0xe2217dc3ed0b52 0x26fc2284a73869e 0x16a42e84a758e9e 0x9f613e862494ef)) (q (w 0x29e612182410ed9 0x1b1a53dc2b30bd9 0x295434e46c78d92 0x81c12a46c989a6) (w 0x29f604783e094ab 0x24f62d4833b1279 0x10f2388c7350e21 0xc8428b4735895a))))) (q (q (q (q (w 0x143c29c4a7f8b2e 0x1d7412288669503 0x229c16587849507 0x155c2a988a2950b) (w 0x2a262f0851c950f 0x212545c4d30c59 0x63413340858052 0x18462c5861084cf)) (q (w 0x16fa2e3c5870b8d 0xc441af45bf8b0e 0x170e2c385c286bf 0xd6a2e0c5870b81) (w 0xc441ac435b8622 0x10a6189842886b3 0x2492199c30f0665 0x62c0e7492588d6))) (q (q (w 0x7460c581d0839f 0x17121aec31106b9 0x16142d245c58b0e 0x6ae0c481aa8b4b) (w 0xb7215cc2b91401 0x6244b342dd8c3e 0x28062c38a4092cf 0x6f22c9c5810b25)) (q (w 0x61c0dd41bd830e 0xc76185831c8377 0x6621a1c30d0685 0x1f2c4f84199830a) (w 0xf2e26883ca93e3 0x274a4ccc39f1331 0x151c49e49d3848a 0x24161128904927b)))) (q (q (q (w 0xbea4b5c30f12d5 0x6140cb42fb8a8e 0xe3338002832f 0x7aa055c6770155) (w 0x1a840f546678d3e 0xab635d82ac83d7 0xe4233bc6e10721 0x1b9c1c8469f8dc6)) (q (w 0x1aee37483908d43 0xf3a1c8c6eb0721 0xab21e7c7490dda 0x1c3434142ad8e8a) (w 0x2ae38680aa8d07 0x1b4a347c73d0d1d 0x1cf433346d38e7a 0x19de39e86768ccf))) (q (q (w 0x1a7a0f5c73f03d5 0x1cb4366469f8e7e 0x1a8638e86a08d9b 0xa367c7050d9d) (w 0x1c1435d40038e0a 0x19e635f86788d77 0x5a1cdc39b002d 0xc3c00b43138626)) (q (w 0x1afe4438016861f 0x5a184c309002d 0xc5400b43118622 0xe561ca8016862b) (w 0x5a1cfc39f002d 0x21c400b46e1900a 0x1b9e43a80168dc7 0x5a374c857002d)))))))) (q (q (q (q (q (q (q (w 0x225c00b46eb9126 0x1c1644580168ddb 0x5a386c879002d 0x220400b471d907a) (w 0x1cf643e80168e5b 0x5a39fc821002d 0x541d040178f06 0x1d163e883a0802b)) (q (w 0xe82005c00b0741 0x1fac3a240118022 0xae60c682b88743 0xc2235fc7e90d7d) (w 0x63c18a43098f9e 0x1b863df86e0862b 0x1b9a371c7d50dc5 0x1f2c37446e78fb2))) (q (q (w 0x1bae3fb86ea8dd3 0x1c12376c7fb0dd9 0x1f7438647058fde 0x1c763e3871c8e1b) (w 0x1cf2396c7e50e59 0x1f0c39f473d8fc2 0x5e3bb80168e7f 0x24123a2c55513a5)) (q (w 0xc9c1894749801a 0x12b421e84430842 0x102c2b8897a8f07 0x4400a888e8fa3) (w 0xa123f5c8eb0016 0x20863a888058d72 0x20f626c84e30021 0x20aa42bc2ef1235)))) (q (q (q (w 0x20aa438c8230676 0x1dea43ac8310b52 0x18aa43cc2c70596 0x17842a0887d8b4e) (w 0x221e233843e9103 0x1b9a445c3eb06e1 0x178c22f489381a6 0x241612e8a52912f)) (q (w 0x25ee2c085830ba1 0x274e0c3818503ad 0x181c27584231365 0x109407d80be9367) (w 0x34c08c825f1483 0x1aec38d8592951b 0x1c6e07382848b27 0x9fa547c6990e6d))) (q (q (w 0x23c0524a918322 0x2a5604481629527 0x14a254bc3bd010d 0x13343174a99836a) (w 0x37c1844a9b85de 0xd241c14a9d81ae 0x2a8606e843c953f 0x12dc4a54aa38976)) (q (w 0x2a9e06f843c954b 0x2c00880150dd1 0x2c00886ec9553 0x1a40544aab91e6) (w 0x18c5384aad80ee 0x2abe2d4852494e3 0x2ac6044807b013d 0x1e8a068c0d10225))))) (q (q (q (q (w 0x3ac1424ab38206 0x2536080894c956b 0x10f255bc91d0c59 0x4044b44ab98182) (w 0x2ab4538888e92d3 0x9fc12d82a494e3 0x2aee1a5845a955b 0x26a2523c2f9148d)) (q (w 0x2af60c58587045a 0x2afe0c3818503b1 0x2b063d184f310d9 0x9fa561c05f03b1) (w 0x190c4334ac59352 0x14e2563c86b10da 0x16c42b28ac98696 0x2b3620e84409597))) (q (q (w 0xc3a567c05f06dd 0x119c4a34ad1805e 0x1cdc2fe4947883a 0x275439c4ad38d32) (w 0x2b5e0e6829695ab 0x2b6620e80dd0881 0x17f2568c18915a1 0x40c14b47338e66)) (q (w 0x2aa64328aa895b7 0x2b7604783fd0149 0x2ab256fc0150621 0x14ea570c0dd05b2) (w 0x1c32571c5b50392 0x230c00a800b0022 0x2b962f0863e9187 0xa12573c6090c49)))) (q (q (q (w 0x107455d4ae99216 0x169c3144abb88ce 0x39419a846095d7 0x15941a5838895db) (w 0xfd420087ea95df 0x2bce2da853e95e3 0x2aaa57ac31706d9 0x10f2555c8f3002a)) (q (w 0x1e9257bc41d08d2 0x117a57cc89509e6 0x37c00b4afb86ae 0xd3456f4afd81ba) (w 0x9340524adf868a 0x2c0657486c095ff 0x249a581c0d70621 0xc8c1c54b05883a))) (q (q (w 0x18c1c44b078806 0x2c2e1fb83889613 0xe8257ec0d715f9 0xc54188818d1386) (w 0x14e411681ce961b 0x1a45834b0f8a7a 0xe240118380960f 0x2c4e06b843e9623)) (q (w 0x184258ac03f0705 0x10941894b17890e 0x2c6e03e814e9633 0x2c76126808d0149) (w 0x171258fc5eb04fd 0xb8c1424b2187aa 0xd9c4374b2381d6 0x292592c30d0616)))))) (q (q (q (q (q (w 0x116a593c0a7003a 0x14d429d4b2989d2 0x2cb63138b2b8a72 0x127c056800b0621) (w 0x13421d843f0956 0xf5c22c8358965f 0xe5c25f4459809a 0x7404344bf8986)) (q (w 0x286a00ec0a5014e 0x50c04344c38b52 0x29c10580250782 0x12b422141438142) (w 0xf0639285ce8417 0x298250dc33b05f5 0x10c3704a618082 0x11741eb835a9663))) (q (q (w 0x2cd6212845f1667 0x133459bc5a90c5d 0x143c53044cd85d2 0x201c2a5880e9673) (w 0x2cf620f84409677 0x2cfe2cc81a50a31 0x14ea5a0c5511025 0x14625a1c539028a)) (q (w 0x143c28b4b458a1e 0x16345a4c55d168f 0xcd45184b4b862e 0x3e407f86e0969b) (w 0x2d4620e845e969f 0x11d45a9c3250885 0x2d5e517852696ab 0x2d662ae850f1685)))) (q (q (q (w 0x16b419b83cb079d 0x107421d43cb920e 0x2d6e238897c879f 0x2d4a5aec05b1435) (w 0x11944af4b5388e2 0x298e02d8a6292bf 0xdba5afc9070899 0x28bc3154b618daa)) (q (w 0x2d96262844a96c7 0x441f98b151249 0xd3424f84390956 0x2d9e078844c962b) (w 0x22525b4c50f0bd9 0x17d44394b6b85ca 0x1e040b287a496db 0x12342488121024a))) (q (q (w 0xb421e4b6f8912 0x5dc3c04b718876 0x1174083811d16e7 0x2dbc42a848d091e) (w 0x2dbe2fa8890820f 0x11b45bac18310f5 0x207a083c855020e 0xa7c4014b778bf2)) (q (w 0x1e0408e87a496f3 0x2df614f881e96f7 0x2dfe0b6817916f5 0x11cc5c0ca9d0879) (w 0x2dae5b588549707 0x2dfc43d82850c92 0xc345b386fd0d72 0x19b25bfc87701e2))))) (q (q (q (q (w 0x207a5c2c4c905ca 0x41c5bf4b878bee 0x169c5ac41079076 0x29d25c4c62f16ff) (w 0xc3407a869d09a6 0x2e2e1868b6694eb 0x58a5c6c8050df9 0x17c44394b8f8466)) (q (w 0x2e4e2f788909723 0x2e5606d83270885 0x2a745cbc5f3103d 0x5cc0be8b7a9733) (w 0x21cc5c0881e82fb 0x17f25bdc5f10be6 0x1544528cb6714a2 0x2d6c232886f10ee))) (q (q (w 0x22242f88b7b10e6 0x1224247830d0ca2 0x20ec0be887b1122 0x17bc42a8107111a) (w 0x18fa083c107111a 0x6a413f417d8c0a 0x2e062f9881f16f7 0x16dc5cdc3470a71)) (q (w 0x2e7e04b8162973b 0x2e8615882d90255 0xdb25d1c0811225 0x2c1844ba595aa) (w 0x2ea61fc8ba7802a 0x17c444884ad10e5 0x155c1b64bab8bde 0x6aa5d6c30b061a)))) (q (q (q (w 0xc3454c4baf8426 0x10162028ba89533 0x2eb456acad50bf9 0x2e7a5d4c05f0aae) (w 0xd2c1c34b9f89ca 0x2ec625d8624975b 0x2ece397890716cd 0x67c1524bb590ee)) (q (w 0x2bc2fd82d904fe 0x11945c840bb8176 0x16a45b18524976f 0x215405d8b7296c7) (w 0x25d205dcb971726 0x2e8440f49759732 0x17ac5cc85f31702 0x2e4418484ad12ea))) (q (q (w 0x2dd405d8b93020e 0x193c5ba40bb90aa 0x25d606c8b7a820f 0x2ec446810710a9) (w 0x3c45c68b8a820f 0x2e06300851896f7 0x117a5ccc029029d 0x11725d0c45d07ae)) (q (w 0x11b44a44bb988d2 0x2eee25d8af69293 0x10fa5dec5771005 0x21525dfc43d0772) (w 0x28c443f4bc196ea 0x2f162a78a989787 0x2d8a202c8850809 0x253c42a4b63861a))))))) (q (q (q (q (q (q (w 0x2e1a5e3c7130e9a 0x2f2e4018bc9853e 0x2f36448847316d9 0xc240d486ad16d9) (w 0x5ac3c087a50232 0xb9436383070596 0x1354222810a8613 0x1e9408c870302c6)) (q (w 0xb0c0b5878103d6 0xe3418382cb0592 0x22441c788830f9a 0x42e5e084fb020e) (w 0x3c4437834b10ed 0x242c34b82891426 0x8a408586c10d86 0x14ec0d681cf0456))) (q (q (w 0x253c31585a70b5e 0x143c58783090ea2 0xa7c40182430c02 0x17dc5b1881f10fe) (w 0x194c444885505ca 0x223408388911782 0x1142085c83b0176 0x138443b81eb81e2)) (q (w 0x1d2c37b816b0f4a 0x8a61868855129e 0x20ec5e0810b098a 0xb0e5c588768217) (w 0x152443f850f0611 0xbbc55a42c98486 0xb2616488888613 0x200a1c6c2e5121d)))) (q (q (q (w 0xa7c32988550592 0x150c37e85f7103e 0xe3e25584428593 0x143c587834b0585) (w 0x15242aa887f10de 0xa7c32988031112 0x224408582c90a86 0x223441d8bc1020e)) (q (w 0x41c4488b870176 0x42e2ae887e820f 0x2252161c5f71121 0x22345e081070c92) (w 0x13422e40bb8176 0x2a64085410788b6 0x17c1b686d512de 0xc2c186857510de))) (q (q (w 0x42e5de85431076 0xb26185830d13d5 0x1146080835308c1 0x21bc3d2846f1299) (w 0x222442a82c9099a 0x2754327864d10f6 0xb26389874d0e2a 0x41a266c29f16ed)) (q (w 0x14b2381c41d08d2 0x22542d485490592 0xc3432686411112 0x21cc2668803036a) (w 0x15245b142c98e06 0x21cc1648b6e899b 0x2f1443742c98e06 0x1e9457c8969178e))))) (q (q (q (q (w 0x21cc20e846902d6 0xb245e584c50bea 0x18c4292452d90aa 0x215444a85a905ca) (w 0x18c632686411112 0xd341928065070d 0x151c2fc886f10e6 0x207c32688890542)) (q (w 0x220e1728b628f9b 0x1f344448855112a 0x21cc234864d0c82 0x1f3641d881f0bf2) (w 0xa7c44485491005 0xc3431849698c9a 0x131441d87cd12d2 0x20ec164852d1122))) (q (q (w 0x1712164c10b0176 0x14f429c81cb07ba 0x18c60e2853c8a5b 0x2c823e6c3571461) (w 0xe2429c84610c6e 0x1554437850f08de 0x72c02081c51006 0xd5c44487cd0096)) (q (w 0xf4c21180108f9b 0xe244b2845f08c2 0x25a6020804b08de 0x18ac3a886b91319) (w 0x21ec1728b590b4e 0x191c3298855112a 0x118a3e6c7cd035a 0x1f3451849eb8202)))) (q (q (q (w 0x194c29647cd86ae 0x12c2368a6508c2 0x2dba532c3570a7a 0x117c20e88730c9a) (w 0x2be62ca8518956b 0x7642fa81911122 0x17c1b686df13c6 0xc3455a846910e6)) (q (w 0x2ad629e81ad0616 0x26dc5b1c3330a35 0x7642fa81911122 0x21cc36f805f13c6) (w 0x2dbe4378469164a 0x2dbc23086370a59 0x21ec55a888907d6 0x25a4401886f14ca))) (q (q (w 0x14e40d6804b038a 0xd5c3e6850f0a7a 0x221408582c910fe 0x42e05d80051076) (w 0x6aa164c32516d9 0x19245ba47cd8b42 0xb945c44ab590aa 0x13244df874f10aa)) (q (w 0xe225b7c30d1362 0x298429c81cb1642 0x15a41a7850f1462 0xdb44848b6696ef) (w 0x200c2aa805f1713 0x2e2e185830d053e 0x17dc40f8b7710de 0x193c32988911112)))))) (q (q (q (q (q (w 0x2ad444a8b6f10f6 0x42c43b80bb1076 0x151c4414ab58c06 0x194c44a888910aa) (w 0x1ae450a48838c92 0x28560da8a990e2e 0x207c54cc4cd16f1 0x222442a85f705ca)) (q (w 0x193c32988951122 0xb942664b6f8c92 0x20ec5b7887a899b 0x22425b7cab510fe) (w 0x13244a74b799792 0x2674323889510aa 0xc3432388951362 0x2f062648a2c977b))) (q (q (w 0x2f025bcc64116f1 0x2de444a89b1133a 0x26761868bbd1112 0x2ef444485491429) (w 0x21fc5b7899d1006 0x20ec0858877156a 0x26760c188548217 0x221e192841d110d)) (q (w 0x26c620e84671549 0x4aa50ac35308c5 0xe2a55ac6090922 0x1cbc2fe4b6f87ea) (w 0xad404a816296f3 0x49c09580110202 0x22541728b7a977b 0x267443d883b0c8a)))) (q (q (q (w 0x143c3184bc190aa 0x2dac5bd4631869e 0x13840934b6b8c8a 0x12c45de448d891a) (w 0x2dee006848d0912 0x18941a9859d0021 0x4041588bb708c2 0x123455a81270256)) (q (w 0xac64428b7b001a 0x342468bb7020d 0x21da158c2b1091e 0x42c4468bc1176e) (w 0x2e5a246c99d10f6 0x17c4439841d1546 0x178c0834ab590ee 0xac42468ab496f7))) (q (q (w 0x267443d8bc110ee 0x2e4c05d810b111a 0x143205dc10b111a 0x2edc23c410b87fe) (w 0x12362388b908563 0x21dc2f78b6b1121 0x17ec1588465133b 0x1012158c48d1076)) (q (w 0x19445c944058022 0x2ad6210843c891b 0x10125b5c011174d 0x2daa1fcc3f9110a) (w 0x8642d24405910a 0x2e9e210897e96d7 0x10ea5dbc50f0a35 0x2a744ce841d162a))))) (q (q (q (q (w 0x2eac221499d910a 0x17c44398325133a 0x14324cec2b11076 0x135c4b84a9d89ca) (w 0x10745da85fc962b 0xc342f888730e6a 0x123444485510562 0x2e4c4ce886f1076)) (q (w 0x1e040bb88548563 0xac61588b9101ba 0x123626b84dd0809 0x267626c860b0925) (w 0x2e4627284db0809 0xe02158c2b1172d 0xc941c04b93868e 0x3d44c88856972f))) (q (q (w 0xb0e32782c290af 0x131432482291129 0x2646259850c8453 0x2234114885516e6) (w 0xa12114c83b0562 0x2eae0788b7385ca 0x2ed612383ed0ba9 0x136c44a88570f49)) (q (w 0x2e443d244d989b2 0x1e96246887714ea 0x222242bc2170b49 0xb244374a759532) (w 0x221428789a71716 0x21fc44488910aba 0xb0c40f82e514ea 0x194c324889510aa)))) (q (q (q (w 0x2234327883b0452 0x26645b642c98562 0x2c3c1a884050f9e 0x157414f850f14ca) (w 0x207c1728a7510fe 0xb2443b86530586 0x2254327889110aa 0x8a4158888d0c92)) (q (w 0x127c5b649999076 0x101421189990926 0x21dc5328b0f06a2 0x157414f850f0592) (w 0xb943d28a7510fe 0x22544488855103e 0x192432786530586 0x223405d883b0452))) (q (q (w 0x19943c042298562 0x125424f84a310e6 0x2e1a164c30b061a 0x17d4439841f1706) (w 0x17c16482b1111a 0x41a164c22907c6 0x24241b446658846 0xb24332887716ce)) (q (w 0x20ec185830d00be 0xb26437822907c6 0x269c5bb8373161d 0x225442a84cd10fe) (w 0x102c44485750c92 0x223441d88850592 0x184c0e982290562 0x6b42a0887e8593))))))))) (q (q (q (q (q (q (q (q (w 0x278c4b781db178a 0x1741b586df0daa 0x21bc3af8555048a 0xfec1ea83d11112) (w 0xb2420283f907e6 0xf8c41d830b061a 0x6b45e142c98452 0x278c4b781db178a)) (q (w 0x1741b586df0daa 0x21bc3af8555048a 0xfcc1fd83d11112 0xc2c186840507f2) (w 0x1424249436b87c6 0x2ec16485e10bce 0xac4446822906d6 0x193c44840bb9076))) (q (q (w 0x2ee158888d0176 0xf4c43b84d90809 0xc3405d84c5091a 0x2df205dc2291076) (w 0x200c158888d0586 0x275459240bb8176 0xb0e2a385250e2a 0x1b0a164cb4910fd)) (q (w 0x220c164436b9342 0xffc1d883b510de 0x223441d82290176 0xac44468bcd0562) (w 0x2ee158888d0c9e 0x2dd2114c2430ba9 0x2c3a05dc8550176 0x15a41a58a3112d2)))) (q (q (q (w 0xb0a164c50f0563 0xb0e437830d0b52 0xa121fcc2e50c55 0x1f4054440581ca) (w 0xc945a3448d8812 0xfd42b88b96899b 0xd6c22d44d9868a 0x26a450581fc8ebf)) (q (w 0xf3e19283ce8f03 0x145a3d2c42308b9 0x2ebc28b48038bce 0x10ea41dc5e70a36) (w 0x8dc1834877895a 0x220e483826e90ff 0x6aa186c30d155d 0xbf414b48858422))) (q (q (w 0x2c00a86e69113 0x241244ac8b30022 0x27344f788b385ee 0x2416128824d03fa) (w 0x118422e83571631 0x12cc03e81489213 0x266611385c492d3 0x282e17582ed12b5)) (q (w 0x1dfa017c02f0355 0x143c4a14a7585b2 0x29f61fb8a7c9533 0x2abe0fe82d315cd) (w 0x19aa573c5510bf9 0x285a58cc42101ae 0x108c58a4a17815a 0xbcc3c04b158942))))) (q (q (q (q (w 0xad4095478185f2 0xfcc1ff8010964b 0x179c2f1827c968f 0x152c2a888dc84fb) (w 0x242c078828496db 0x2ca62118b2896eb 0x1472592cb2502b9 0x158454c4b778b42)) (q (w 0x252e255894a9533 0x170e11983df0b85 0x112a5bec4c90895 0x246c07a86b7137e) (w 0x2e1e2fb87c09707 0x1a725c5c751121d 0x1c3c2934b91923a 0x2ebe2f787f08e1f))) (q (q (w 0x2b0e0c281871585 0x1f4c12185710fd9 0x1cec4f18ac313a6 0x2c162338b04977b) (w 0x17f25e0c5f10fad 0x1ef42a187c9177a 0x2ef614d87f10532 0x1b225e1c5ef0fe9)) (q (w 0x72452246c981da 0x2b0e5698ac2978b 0x177c569c5951785 0x169c3f68757081e) (w 0x149c11b82430482 0x1cbc4f1896f13a6 0x2f1e3f881870e76 0x17c43fa89410fad)))) (q (q (q (w 0x270c00a47d78bde 0x145c5688321084a 0x1f5a4a0c5950a32 0x15343f1850f177a) (w 0x154c3f685570fa6 0xa6c3f882990f7a 0x2f0e3288bc28faf 0x24743ef84c90c51)) (q (w 0x16c43fc85a70e5e 0x1643ab840f0bbe 0x8dc0c2818703b2 0x278c4e982430fda) (w 0x1f245e387e30e76 0x1f5c56187d30bfa 0x2ef414c87bd0fe2 0x90c3f68bc30536))) (q (q (w 0x1cec4f189d30f92 0xa643de87d70bfa 0x1fb25e1c29b0fe2 0x2b4e3e4824315a6) (w 0x1cec4f189d31786 0x1f5c14d87f10bfa 0x274a5e1c2990f7a 0x17f439d89e315a6)) (q (w 0x1ef43eb829b0fe2 0x250432b4ad38532 0x16cc533846b039a 0xd2c2878aef1596) (w 0x250429387e29283 0x1fb420785df0b4e 0x1f9c0c387c90486 0x2ef414d825b046e)))))) (q (q (q (q (q (w 0x2b4c3eb82990f7a 0x1f4c3ab8bc30fb6 0x7640288ac300b2 0x1cbc4f1896f13a6) (w 0x6140c385fd0e76 0xa643de829b0fe2 0x1abc4c647d78fae 0x154c12189d29283)) (q (w 0x1ad438985269587 0x1f4c2bd87ec8e27 0x1fe44a08ac28af7 0x61c32886450fda) (w 0x26344858b789283 0x264c5e04ac3830e 0x1f4c3f1850f033e 0x2b0c2a185510a8a))) (q (q (w 0x1f243fc89410f7a 0x194432287f10fda 0x25063eb87c50c9e 0x279a37dc6fb0895) (w 0x60c3e44ac3834a 0x14b45874acb8fbe 0x143c5644ad38c02 0x243c2d48b5695df)) (q (w 0x2b2a5dec18716f3 0x60c3ef49419282 0x1f4c34c8a128fbf 0x90c4c682c90d6a) (w 0x194c32487ed0ff2 0x1f5c3e287e7030e 0x1f9e3e4829f0f7a 0x1fb417285491779)))) (q (q (q (w 0x1f1432486530ff2 0x1f2414f87bd0fae 0x17c121857a977b 0x2ef43f1457b93a6) (w 0x268c31547e78fce 0x26345e0c2e513a7 0x2f0e3eb87c5030e 0x1f9e3e487e70fbd)) (q (w 0x28b25e3c3bb0665 0x2345364bc9898a 0x13c3ab81cf1396 0x14e402880590fa6) (w 0x169c0ea8a130a76 0x29345e182430f32 0x1f8c3fc87ed0a1e 0x6145de86490ca6))) (q (q (w 0x1a643e4829f0f7a 0xa1c35c87510d6a 0x1f143f387db01e2 0x2afa0c2c1870fae) (w 0x1a640c285430af6 0x1f2407882870d6a 0x1f140c3829f0f7a 0x2b2c3f387db0fae)) (q (w 0x61e54781d8830b 0x25043fa8185175d 0x15ee0e08af2830b 0xd623abc185170d) (w 0x1ef629d879987b2 0x250a3e2c3250881 0x11d44be47d38f7a 0x9be19a826e8faf))))) (q (q (q (q (w 0x1fd23edc3b50715 0x1f243ef87570c9e 0x1f265c28b7c8eaf 0x92c51547df81e2) (w 0x1f9e1308a528fc7 0x1f043ab85f30fe1 0xc5c5a44185830a 0x107423287348eaf)) (q (w 0x1fb61e18b6a8f83 0xf3a3f8c41d1771 0x11c43e843cf88ce 0x136623384d88fa3) (w 0x1e0a2bdc5670af5 0x3459a478388e2 0x1d261ce87488feb 0xf2a2c9c5810b25))) (q (q (w 0x1403a43cb89a2 0x7b412c407380e6 0xe4c20c407584ae 0xf9c1e542578836) (w 0x2054036876e84b3 0x2054032888e8797 0x106e52c8b3a8833 0x217a3fccab31071)) (q (w 0x3a4226494182f2 0xcec292497d8676 0x293607881129397 0x113252cc6050bd9) (w 0x37c5814a6d8676 0x11041ba843c951f 0x18cc2f64ab3951e 0x2b2e269844a957f)))) (q (q (q (w 0x17bc46440f581ea 0x1d540bd877495e7 0x59c0b8875282f7 0x161c51b416782f6) (w 0x12d431241718a82 0x28de232887682f7 0xc1a510c2ff1441 0x1182580c2e51602)) (q (w 0x18a2581c03f0086 0x3b45654b35899e 0x101c1fd800a9597 0x2dae2f384409677) (w 0x19a232fc1850cbd 0x6143314669830a 0xe0c280028cc7 0x1a9a352c1850d49))) (q (q (w 0x61435146a7830a 0x199e0c286668d47 0x282a4adc18512b5 0x1a440dd4185830a) (w 0x157c57741bb8006 0x70c2b0853a8d23 0x81c2ef4a0b8a1e 0xfac2ea4aef8426)) (q (w 0x2c008873c970f 0xe425d7c8d1002a 0x3f422e4bb98cd2 0x5d43ba4bbd884a) (w 0x85c0a74bc382d2 0x62c4f24bcb8432 0x19dc37f849a93cb 0x24241ad84608937))))))) (q (q (q (q (q (q (w 0x2f361ab853c8dff 0xbd431f4bcf838a 0x2f4e18c8bb897a3 0x1d2a5eac0df0881) (w 0x6d431581d70d2e 0x15025ebc5a90a92 0x10c1ac4bd9835a 0x2f762ad853a97b7)) (q (w 0x14e25efc5ef11dd 0x161c5f0c53b009e 0xd5c4f54be38b12 0x2f962f9882e93d7) (w 0x44a141c1b50505 0x10743af4be78d0a 0x16444ad475f8e06 0x256e19d83668b23))) (q (q (w 0x26b25f4c3350a7d 0xcd429c49ad81e2 0x1464017851697d7 0x2fb619a8448805f) (w 0x2fbe01680af0621 0x113e2648b85089d 0x28da5c2c18310c9 0x10745b84a37883a)) (q (w 0x6d44c64bf1895a 0x2fce39d86b9131b 0x14625fac19503b9 0x7725fbc5890b0a) (w 0x13c1ad4bf980be 0x14ec5f181ce97f7 0x7de2c481f70b0e 0x272a2c3c5f7105d)))) (q (q (q (w 0x2084317458992de 0x18be26480f105ca 0x193c417cb8511a1 0x113c29189a497c7) (w 0x3c4172862f0992 0x20be324882e8c5f 0xb9446d824317ad 0xa7c42581f71022)) (q (w 0x20bc47988650536 0x2e14468865311ce 0x23bc2c38bf70322 0x64413641f797c6) (w 0x6d4078893c8b0f 0xfac26484fc9023 0x3c4410894e905f 0x267c516484b85ca))) (q (q (w 0x18040fb48db8676 0x243c4a8830683ef 0x23be024835a91cf 0xc720f5c4c903d5) (w 0x1432479c6690da2 0x262a49ec4e108ca 0x253e210826301f2 0x162c0bd82d917c9)) (q (w 0x16160fb88eb0b0a 0x1e3a2c5c2e10c55 0x161646881770b0a 0x11223c7c46b1229) (w 0x16145ef43c7878e 0xdc20fbc1f711d6 0x1034286444980be 0x7de0fb88648b0b))))) (q (q (q (q (w 0x219635181b30cc5 0xc1a0fbcb8503ed 0x3bc33448d18486 0x2adc39740e981d2) (w 0x175410085ce81df 0x245648e8a2c91d7 0x175a077c0ef0bf9 0xb843524951874e)) (q (w 0x36c4bc498b85ce 0xdec1bb851e933f 0x1cce399830686f7 0x17524d2c04902b9) (w 0x7421e6c3cd0792 0xbf40b180470456 0x12725c2c4e71112 0x77224ec6a10e02))) (q (q (w 0xec0ec405980b2 0x1c0612181da8077 0x2f5e31585230511 0x20d44148645106d) (w 0x2f8e32288a897bf 0x2f962b2840b0701 0x14f25fbc24312f5 0x19144224bfd839a)) (q (w 0x300610081dc97ff 0x2a020cbc193032d 0xbd2601c55b0b62 0x1a8a602c1f70f96) (w 0xa5a351c23d0472 0x15c428f4c05980a 0x12d43ba4c078b2a 0x2b144354c098f72)))) (q (q (q (w 0x2b160fb881d0f96 0x161a023c04703a1 0xdc01d4587857e 0xe401a81d8806f) (w 0x217a01ac037089a 0xebc4a840378ca2 0x9c442403b893a 0xf34240803a910b)) (q (w 0x2546322885e8077 0xe643d14c0b90da 0x2f721ccc6051072 0x14aa5eec50f0b62) (w 0x1b3c3464c0d836a 0x303e2ad85168d9f 0x6aa608c0f30509 0x90c2eb4c138b3e))) (q (q (w 0x303e2878c0e982b 0x24ae415892b1062 0x26ba0fec1f703f9 0x7dc16949af83ee) (w 0x27be0fb89ee85a7 0x19c24d3c1f7134d 0x7dc4b3467183ee 0xbd60fb82f492cf)) (q (w 0x2a4d4c1f71351 0x7dc008400b83ee 0x560fb80148023 0x2cba41ec1f71079) (w 0x7dc56f4b2f83ee 0x1e060fb878095bf 0xb22158c1f70561 0x7dc48242c983ee)))))) (q (q (q (q (q (w 0x2d1e0fb8b46920b 0x2cea557c1f7155d 0x7dc5e84b3b83ee 0x7de0fb89e497a3) (w 0x1c724f2c00b0e7d 0x1baa60bc00b002a 0x2d1c0058c19802a 0x2aaa60dc3ff07e6)) (q (w 0x1cb260ec3ff07e6 0x307e00580150022 0x279600a801113c9 0x15cc0ce85990a31) (w 0x2c00a86e09843 0xeb61d685ce9847 0x58a612c2ff03f9 0x1dc0184b25964a))) (q (q (w 0x30a62b08bb6984f 0x306600580111831 0xb0616082c50d49 0x20a2162c2cb0ef1) (w 0x165428f40cf819e 0xcf42264c2b8ae6 0xf0439b4c2d81ee 0x30be0cf8c288783)) (q (w 0x7f2618c08d013d 0x53c0a5807b0236 0xbcc0fe4c3385a6 0x13d45544c3585f2) (w 0x2f2c3124c3789da 0x5400880169797 0xf8c1b84c398016 0x30ee2b0853886e3)))) (q (q (q (w 0x305a611c0111845 0x16ac2ea4c178022 0xb4c52b81fc8b57 0x30f6056873e94af) (w 0x30fe07f80f90dd1 0x7f2620c2df02c5 0xc6c5e94c43857a 0x3e407f873c8637)) (q (w 0x314066866897a7 0x311e2d7862a988b 0x282a5dbc19f176d 0x2792624ca991402) (w 0x7f2625c4db09ca 0x2f2a4efcc3513be 0xa5c17c8c3505a6 0x2e3a5e5c5e10bd2))) (q (q (w 0x250c29d8a0105f2 0x3fc07c888e971f 0x1ef63de853c989b 0x280429d4c4f8ad6) (w 0x314e064879298a3 0x58262ac0c90f15 0x6744f34c578b86 0xa7414c883298b3)) (q (w 0x16d429d4c5b8be2 0x317e25187ea98bb 0x31861fd84070fd5 0x22ce0fe89cd1165) (w 0x2d9a37cc7250df1 0x13943f5466f8cde 0x319632888fa98c7 0x2d82558c0611561))))) (q (q (q (q (w 0x1462633c259066e 0x7f2634c5950ae6 0x88c0b14c6b8b3e 0x31be1dc833298db) (w 0x21a4638c1770f25 0x146263ac2d918e7 0x14ea63bc51b178e 0x31ee3158c798b4e)) (q (w 0x18ac02a85af0375 0x2f9e5f386fc8b5f 0x1bce37986b91755 0x146c28c802d178d) (w 0x31f62fa8850978f 0x6e61a081b9138d 0xd0639e80330005 0x1642558c24f1561))) (q (q (w 0x17d446b45918b1e 0x128c259801498ff 0x269602689a49903 0x30ea641c2d504fd) (w 0x173c19a88df0b4e 0xf8c1b38c3b94da 0x143436d8725137e 0x131435a86b70b1a)) (q (w 0x17a4490828502f6 0x191413f88fd0bca 0x10b432882d911ea 0x17c407880c118a6) (w 0x11141b08479033e 0xcca216c4950856 0x101c16c8bc71732 0x1e4c2b0850f176e)))) (q (q (q (w 0x5dc46f876f0a1a 0x26fc0898a6d00b6 0x131414286b70d06 0x235447d819f01e2) (w 0x10ac222836108f2 0x191447e4b99892a 0x10b45cc8921190b 0x17c446a88fb01e2)) (q (w 0xf8c61d8b66885b 0x16342868725137e 0x5ec26286b50d6e 0x17942f48921050a) (w 0x23d4322827f11fa 0x314c32882d9096a 0x67c2f880f10182 0x10ac222836108f2))) (q (q (w 0x44c1b18b669877 0x24fc34189bf085e 0x30ec14286b10d6e 0x235447d80f1085a) (w 0xb9464243638be2 0x235447d8363085b 0x92c04243638be2 0x10640df81e9029e)) (q (w 0x146c0fe8329111e 0x17a412e825f13ce 0x314c16c84b504fe 0x67c3f981d30182) (w 0x2a0446f40858af2 0x2d9c48785a7066a 0x1c944df87510b9e 0xa1435a86b70d72)))))))) (q (q (q (q (q (q (q (w 0x134424e83af074e 0x194432288f511fa 0x235447d80f1025e 0x31c424085790be2) (w 0x6fe2f88363114a 0x10660788b8d0895 0x243c18b8bb711bd 0x1ae449f8751085e)) (q (w 0x23d447e82850d62 0x120607886510c8a 0x23ec0428419037e 0xd8c452857911aa) (w 0x23ec46a842d0be2 0x16f431f41bf8be2 0x17d40c181be86c7 0x2ec14f8869109e))) (q (q (w 0x290a0dfc5f118b6 0x2e2220ccc2d067a 0x10646228391066e 0x106619989a6866f) (w 0x20a42fa864f1069 0x10b62f881bf1066 0x20da521c16b0f3d 0x5dc3bd4bb78c92)) (q (w 0x20740c1842c9877 0x12cc62f41bf837e 0x165c190851e885b 0x316e2878c68988b) (w 0x317262fc25d03f9 0x29b2643c1fd03ee 0xf441af4b8d971a 0x18fa644c3870716)))) (q (q (q (w 0x223a645c1630b86 0xffc3f54c8d8232 0x6fe2fc81be991f 0x324607c80ff0dd5) (w 0x2d82171c2e31705 0x53a5b0c33b16be 0x2d2c2e74b838fda 0x324e26488da9697)) (q (w 0xa5a64ac16d0f75 0x70c6248c9785f2 0x14419a83849933 0x18c62bc86309937) (w 0x3276312859d0fd5 0x2cda64fc3590a81 0x91c50d4ca185d2 0x62463487ee9947))) (q (q (w 0x6560ca819698d3 0x65e0d9833d1421 0x14e40d683351421 0xf7c4dd4a118a76) (w 0x28c2652c5bb07ba 0x8c4653c23309ee 0x32a665285c5045a 0x28c23ccc799161d)) (q (w 0x32ae2e28359045a 0xc6a5f3cbe70895 0x2dfc430430b8616 0x26fc3a78a2d0c52) (w 0x20e218dc4c90896 0xe12314c0f10536 0xc6c433474f87ee 0x184c49a892d0c9a))))) (q (q (q (q (w 0xc6e2fc881d0c52 0x7f2314c5b30a7d 0xf744ef4a5394a6 0x329e0e48ca696ff) (w 0x30d46538b7f0b89 0x329e11984f696ff 0x146a656c5f91065 0x146a609c5171826)) (q (w 0x14f2657c3290352 0x2a1c4034cb18096 0x32d62dc853a9967 0x237262dc19f18b5) (w 0x30a265bc80f0aa6 0x23a2194c3290342 0x1d445164c298be2 0x32ee1138bc49973))) (q (q (w 0x2482628cc510a79 0x136c4944cbd8992 0x294a494c16302b6 0x14f2529c2970392) (w 0xa3434581fd194e 0xbc30b8a5304c2 0xfdc5384ca78a1e 0x47408c807d0fd6)) (q (w 0x32f265fc14b029e 0x1c4c1434cbd81e2 0x2c00886e28e27 0xd1c3144cc1802a) (w 0x7f40fb8cb48c53 0x26d619089b4996b 0x7f40fb85bb0a75 0x1f2c30386091552)))) (q (q (q (w 0x33162f888689987 0x30d4529431b8636 0x2abc2f08ae294a7 0x16cc5cd4aaf8c4a) (w 0x1f9e3f381fc9737 0x6aa663c1770f15 0x60c4144cc9800a 0xbc10385189997)) (q (w 0xbde17b8c24999b 0x17843048ae303f9 0x333e61a8162984b 0x51a5a2c55b1689) (w 0x6b45244cd18432 0x28411282549493 0xc16042258152 0x30d43f34cd3835e))) (q (q (w 0x2cda3f3c6250b3e 0x33561418b379346 0x2c3a524ca49052d 0x60c18d4cd7866a) (w 0x17e4327882919b3 0x3376002879899b7 0xd6266fc1c9192d 0x171429d8539039a)) (q (w 0x9642d68a4a99c3 0xc5c609425987ce 0x338e32288288b5b 0x2f12672c64f1051) (w 0x1f41e24ce78b72 0x167419084bd0806 0x33ae66d8cac99d3 0x2922676ca9d0b89)))))) (q (q (q (q (q (w 0x1f9c0bd82f90b1a 0x5ee25a85e10bd2 0x84403f83330a39 0x123c214407f8106) (w 0x26f415e8083817a 0x185c03f40bd84c2 0x143c2f28cdf03fa 0x24c1198c9e80ff)) (q (w 0xa454b448f812e 0x2a5e2328bf09493 0x18a25f8c5711889 0x13d451046298aca) (w 0x2fde2a98bf69443 0x2e6a622c18f18d1 0x151453b4b9b8aca 0x1d7e234875e98d3))) (q (q (w 0x22ca495c6131255 0x16dc65248b393de 0x16062c08590993f 0x123a0dcc0f70371) (w 0xf9c633422b8456 0x16462f08cc2891f 0xea1e3c3c9078d 0xb4c3f3403b92f6)) (q (w 0x1f9e0c78bca8793 0x23624bdc29b19b5 0xc6c3278bcb8306 0x60c4064c678c82) (w 0x330e02f8a4c994b 0x2332677c1770f2d 0x5dc3c24cf18306 0x33d6327880c99e7)))) (q (q (q (w 0x211267bc1831089 0x32a267cccd90c9e 0x29f45188b0f0096 0x32a62878569068e) (w 0x224518804b02b9 0x474090839f069e 0x32a45d786070952 0x48632787e119d2)) (q (w 0x24843b384c5198e 0x143c657864d02fe 0x11142b4864f0f5e 0x1f240b582e50c4e) (w 0x32a618d8cf901e2 0x1d44487864d11a5 0x23340da82890d72 0xc6c07887c905ca))) (q (q (w 0x32a667c8ca90c9e 0x1f2467dc64f1139 0x33e4654831b01e2 0x32a666d8c6712f6) (w 0x33d267cc1770ef1 0xa6c3ff80f10f92 0x319c66d8ca90636 0x33f60bb877c9953)) (q (w 0x193c18d829b19ed 0x3c44868cc299ff 0x243618d8cff05ca 0x15e1f480571771) (w 0x241c60880350615 0x1cac38f86b913c6 0x3044616830a806b 0x774349890b120e))))) (q (q (q (q (w 0x64401a8c1506ca 0xc5c28b851b0b1a 0x237201ac2430aaa 0x1ffa1b2c5550a9e) (w 0x24346524bb98536 0x319c654864f0636 0xa74504490d99b6 0x17e44144a09921a)) (q (w 0x27e2633c31b0306 0x206a4fccc670c92 0x17e46724c67853a 0x282418d80f10f92) (w 0xd241c249f993f2 0x243414f89f89413 0x268c2698ca0921b 0x32b248dc2e51236))) (q (q (w 0x70c5c749a3921a 0x2e3e2f2829693f3 0x2352631c4db18c5 0xc6c4868ca18306) (w 0x32b63098c649953 0x2f2672c90d1952 0x26a461a81fd0c12 0x96c2878cdf1586)) (q (w 0x29bc4ef4cff8abe 0xdfc28e4a6f986a 0x29bc0d2859f1586 0x237c2d4854902f6) (w 0x143416c87f319fe 0x12d42068ce918c6 0x5ec4ba8c4c82f7 0x5fc3c9876f05b2)))) (q (q (q (w 0x1edc121825b02ee 0x111414c881502d6 0x23f44d1831b0856 0x339447a8ca9109e) (w 0x55c286417b921a 0xccc0e683b1052e 0x69406c851d111e 0x7f448f814f029a)) (q (w 0xf24304861700fe 0x237c072850f19be 0x96c3f988db17ce 0x11e447e8ce511ea) (w 0x5ac3db842b088a 0x205402f8ca9096a 0x5dc3c982d90532 0x22944d1884f0636))) (q (q (w 0x58203fc90d02f6 0x4743c083c9011a 0xfec20387eb0c0e 0x12d403f84c50a1a) (w 0x5fc3db87930ede 0x5ec23c816b02ee 0xc6c3f9842b088a 0x32a4486884f1346)) (q (w 0xc6c42588fc80ff 0x23520bdc90d00fe 0x3c41bfc7c9195a 0x243403f831b11fa) (w 0x2f9e14082a492eb 0x174a654c07f121a 0xd0c2d38b670df2 0x8dc0f080330a7e))))))) (q (q (q (q (q (q (w 0x9fc0698a71111e 0xdd436981fd04ba 0xca461787191586 0x1fcc46f85590a1e) (w 0x67c2bc81d306c2 0x3c4402872a83c3 0x32fc0698a708687 0x16a41a185d3046e)) (q (w 0x12741d383af03c2 0x120420687e30a1a 0x1e4c3b783cb096a 0x6fc2bc817702fe) (w 0x23d463a8ca903a6 0x131426884cf12ea 0x1f243db88d502f6 0x23a430980f102d6))) (q (q (w 0x1fc17289a3111a 0x78648688fd0636 0x23f446a84c902f5 0x25d447a4343921a) (w 0x4dc01d43af921a 0x1b0401dc42f060e 0x1ad4485893f0e4a 0x15c1b641378d62)) (q (w 0xea02bc55506ce 0x2754363893f0e52 0xc2c02b86df0dae 0x155407980f7088e) (w 0xaac08b403b8486 0x1a8405586890262 0x1b0418c830b060e 0x65c35b890b026e)))) (q (q (q (w 0x5ec267803b050a 0x184c2aa824304b2 0x13ec172888d11d2 0xc6c1d789230686) (w 0x23f40f088a500fe 0x1bcc217403b921a 0x30bc18b817b1732 0x20540df854711be)) (q (w 0x23a430983af0076 0xc6c03f82e51346 0x24340f088a511fa 0x1eda01dc34309f6) (w 0x191446a405782d6 0x243401d8cd900ff 0x2ae08e815e8077 0x3ce1a781cb1461))) (q (q (w 0x66207bc17f0ecd 0x1b040eb83070406 0x1ad4485868d0d32 0x15240dc82890006) (w 0x48208bc8cd036a 0x45c2ba850f195e 0x1ebc262817f0ece 0x234c49189210486)) (q (w 0x31417280f10c9a 0x203446c8845019a 0x9a405d8cd918aa 0xec2228cdb12f6) (w 0x201436f41178636 0xd419b83e90892 0x133c466855d0a1e 0x24842aa8811091e))))) (q (q (q (q (w 0xb94078864d11a6 0x203446c884500be 0x2ec66c889d119e 0xc6c08b8cdb0536) (w 0x336446a40358076 0xd8a01ac035022f 0x2cb2090c4f505fe 0x4c6287855d0b6e)) (q (w 0xd466c864111a9 0x6d419d866e806b 0x5ee3278034826f 0x26ea0cbc2e519a9) (w 0xfec3f541b998da 0x78626288da837f 0x33a465f87490fd5 0x7f45a3817f0ede))) (q (q (w 0x47408c811b111e 0xb6425a87f30296 0x58c0f088de8557 0x96c6268c3519be) (w 0x2eac42741e18fe6 0x24c349890b03c2 0x155444781fd03ba 0x229408c811b00be)) (q (w 0x5ac3db82ab0296 0x2ab40c881a50352 0x30462984b505b2 0x191447e87f30076) (w 0x23d440a88690486 0x33ac0bd80350ca2 0x5ee55b8692806b 0x33a0f0c90f11bd)))) (q (q (q (w 0xa7c327803b19b2 0x8ec35340cf806a 0x33c08b423b847e 0x8fe2dd8358822f) (w 0xd46758085022d 0x6fa042c0cf0076 0x5fc286876f076e 0x53c08e808508f2)) (q (w 0x24843db84c50296 0x191447e82e51246 0x213c16c84b501e2 0x10ac222829918a6) (w 0x33c01a803b0182 0xd667581170636 0xee406854d1199 0x2162a2854d1025))) (q (q (w 0x33e406855311a5 0x45e5438b411965 0x6fe1b983b10665 0xd2155c3f31539) (w 0xd3c18840358be2 0xcde00a87a68637 0x63c3fd85b10a75 0x2c18a43438316)) (q (w 0x20aa1b1c011002a 0x227a1d7c8310a8a 0x22b21e5c8a30a8a 0x127645b84818c9e) (w 0x156647a864f11a5 0x22622e9ccf51029 0xac5aa468980be 0x264c28b8c130c42)))))) (q (q (q (q (q (w 0x143c24e868d864a 0xcd457a449d8aba 0x14ec4f38b7e8d43 0x77407281ad0322) (w 0x19f434a81131426 0x155402f855d0a1e 0xdb42cf87568cfb 0x5ec262844714de)) (q (w 0x1a0c4ea811301ca 0x5ee02f81dd0d36 0x1a0e61a8bd3194d 0x5ec0c889e70d5a) (w 0x143c22282bf0606 0x5ac3d787e10aba 0x5dc3c5817f0ece 0x188c341417b91b2))) (q (q (w 0x64428c89e70d5a 0x19f4355817b04da 0x21143f087af0f16 0x12042aa855d0a1e) (w 0xd4121816b02ee 0x15643278641088a 0x60c24e8cfb0c9a 0x127467d417b806a)) (q (w 0xc0e1fd850c84db 0x174a0bdc17b054d 0x332a0bdc17b0306 0x5ee0bd88330c9e) (w 0x260c5b8834f1619 0x724303841f0a7a 0xf542018b211552 0x15a432684750c82)))) (q (q (q (w 0x174e06a89d8893b 0x33845908ccd1525 0x143c0f6859f00f6 0xf242dd8caa8cfb) (w 0xbc5bf861701fe 0x281c3d184bb0cfa 0x24cc0c0875d02da 0x184c22287cb1072)) (q (w 0x143c42d868d0c9e 0xd42ae892d16b2 0x110a33ec17b0c9a 0x1a0e19886ad0056) (w 0x5ee33e817b10d1 0x206a33ecaeb148d 0x17cc40e468d8be6 0x1a9e2fd82a68d2b))) (q (q (w 0x5ea355c5f31049 0x17cc41b417b8d4e 0x1ac60e481fc8d4f 0x1b4e03b80db029d) (w 0x4740a88b3b0141 0x1bce047816282a3 0x157c4c946f989ca 0xcac28e47198a1e)) (q (w 0x17cc41447298b3a 0x129425b87ea8e57 0x20160c188688eaf 0x7f2408c17b053a) (w 0xa7446a490d8446 0x20e2408c17b1022 0x25d6422893f8306 0x70c3e948119022))))) (q (q (q (q (w 0x25ee07f850f0fa7 0x98c4a18b710635 0x11c464c85e90bd6 0x268e14e87f3095a) (w 0xe2c20f8347191d 0xc9c0358b71070e 0x12b423889a3189a 0x268e01a829d116e)) (q (w 0x1406d87e70fa5 0x1f8c67047e78386 0xa5c37c85030bd2 0x2ac40308c3514de) (w 0x70c4ca87e7111e 0x194432284ad0fe6 0x1dbc45b844518e2 0x25ec01a829d02fe))) (q (q (w 0x194432284451346 0x15c2b0829d10d2 0x213a3f3c29d10d2 0x5ec40887e70c9e) (w 0x12ec0c1878a8fcf 0x1a542f98cca9023 0x143c0d086ac92f7 0x3fc07c873f132b)) (q (w 0x25ee4bd87e69347 0x276625684b50f0d 0x1d6c3f1850313f1 0x17ac5ad8bdb02fe) (w 0x19444d18c491932 0xf642878645095a 0x208a3f1ca0b1532 0x11143f149a396b6)))) (q (q (q (w 0x290c01a85f3104a 0x5ec3f386950be6 0x1dc0a8469592f6 0x5ec2b0869482a3) (w 0x337a0bdc7e70d1a 0x16bc526468d81fe 0x247419e82891822 0x1cbc5d986b90d0a)) (q (w 0xa0405d8ae70e76 0x194441445af81e2 0x20c43f1c1830d2b 0x17cc40e82e50b5e) (w 0x338a3f3c1d30a42 0x25ee40e88370306 0x1f9e3f38a0b8be6 0x11c4192840d0715))) (q (q (w 0x1440bf88290eb6 0x2dd433d8a4d0306 0x207441182e50ada 0x1f9c50585f3104a) (w 0x1cfa3f3c17b006a 0x1f9c1514a0b81aa 0xa8e0bd82810bf6 0x223a3f3c0d512ad)) (q (w 0x7040e28a5701aa 0x143c62c89950a7e 0x18ac22685a7066a 0x1edc32787f3095a) (w 0x1d442b0864f0f26 0xb9435b86b9137e 0xa8c5b9816b02ee 0x21a24abc17b01e2)))))))))) (q (q (q (q (w 0xa8c4ab8a718c9e 0x2a1e1fd889492af 0xa8c4ab864f116d 0x143c5084957806a) (w 0x1d442b5862b0b4e 0x60c17286b911aa 0x1bd2549c0f116e6 0x12427b46f581e2)) (q (w 0x28c416f8c4f009a 0x1bec33681ad0a1e 0x13240b687a30896 0x1114549886910be) (w 0x255c1b080f10c4e 0x321227bc17b0546 0x190446c49578c9e 0x2bae0c188d5156f))) (q (q (w 0x2baa57ac183156d 0xa8c27b8aeb92ae 0xa8c30984f71276 0xe2c18f8c6289ef) (w 0x1584238840d0a1a 0x22dc3db88a50ede 0xd4549864f13b2 0x5dc0b584f70546)) (q (w 0x3c40bf811300a2 0x2a4e1518aeb02f6 0x242c5b989571941 0xa8c0788a930cf6) (w 0x2dcc4ab8af502f6 0x3c4549867b1216 0x28c2549c17b0546 0x1bec0d683290636)))) (q (q (w 0x132437a431b8f96 0x281c2e9831a95d7 0x216442f893b0992 0x21a442d8a711262) (w 0x3c430984f71526 0xa8e0bd80350546 0x193c18dcccb1039 0x5ec14082a089ef)) (q (w 0x142d6417b8546 0xf641ac855506da 0x28c42ac853b066a 0xd84287855d0c9a) (w 0x547 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,62871669684270893469147278),(23,8707908162161353261224),(26,16979255381),(27,139104394936384),(29,8486511172590022500448),(35,1035923583082487951),(43,136350046027841),(44,10920940892388331913233),(57,109962438246537),(58,131953274978448),(63,1148557009844371552),(65,117661972979867),(66,1080956277666685031),(85,8191340761509711290518),(93,1491011),(94,619038331847659695132846284983),(103,8855446054064213532768),(104,5679758057313514048020738541158404),(116,1842020080779714564),(119,572023680109625406),(121,1121523314298577031),(122,1540300897387995167),(123,123154966773825),(131,999917878962176135),(133,8302034753247350726857),(139,1080973873006977129),(144,1148555357825917087),(152,140204444541135),(155,3837386685926861103145),(161,8154397711225463095432),(162,1121523314164293729),(168,557121078272726585324201902213),(179,86871888756833),(184,631419243840446821342454792354),(189,1139537711398051860),(190,1148557009174118590),(194,2576128490155799620174094440783916),(195,13909313428480787251208),(202,421971238626495623837783361260723659489286),(203,38387564200847577683779625),(204,1315079681447600132),(213,810742502202318980),(220,76774980719650129266786446),(221,252559716987521837668862312452),(222,10847144912193109417990),(223,954878033323925636),(231,819750800968704134),(232,1035923583082487942),(240,115461566394155387459608638),(245,12618144956902162350135),(251,1040433780048076967),(253,12080390196),(254,102266259734690),(261,9335065929974743072916),(263,779213455781740692),(274,72543223797123918272233608),(276,111225344864159681416273961),(277,69823804974946434722029711),(285,15089945617330784911409),(287,72241841081616431777702022),(299,1080987069898621072),(300,38387564205347329960124464),(307,837769598330101906),(310,5132066193685544403917639156138056),(311,188029844250711),(318,76473265944736015861588117),(321,1396172513494884393),(337,29963604948510747199517306771005989306892967813128),(341,8302025743848468717727),(342,1878035133500973082),(344,75264155684704446714396840),(348,100067639189659),(349,124258908332187),(352,14905446628856040955950),(353,7379269648765816537155),(354,6198808639032118452264),(356,9187518998432269648040),(361,1139514621251829917),(366,138004615635100),(369,423386198091161631),(378,1148522920622260386),(379,1148522919883980959),(381,314470925933248783541657018376),(385,8302034753247350743185),(388,170432825581599),(389,262470492295739760873408970758),(390,13208440776058102145091),(391,887298196832829572),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(397,15033860148),(398,1459212463857246212),(404,127007083274373),(409,954875284611965060),(411,65894058146376852752597022),(416,1002799137054100239357063610372),(417,1085495069048594558),(428,963883583378350214),(429,1035941177416278150),(430,1035945575462789254),(431,1035945575865442438),(433,124809201172684),(434,1080990361453142057),(437,2695489),(440,12102005421855090442248),(445,1062960026334036105),(447,5132063720825824811130922945929238),(454,14093884491596093202487),(455,8302007727800557535380),(456,15053020595190753755202),(458,923326993851793540),(460,77078356124912668320907294),(461,932334193106534532),(463,986377388634980484),(464,119860593524899),(470,111225344864159681416372293),(471,8855473082259047522356),(480,13909353998815282921552),(483,188022327484495),(484,626473225859519980254772060317),(485,8855473093254163800136),(486,13577312602189103489072),(487,120960709206217),(508,1720444884026400823),(514,170434436251703),(524,623994323909315716578583052420),(525,1035937876733272169),(532,981902380739747986),(534,9150598491985956544632),(548,12101532530700077006889),(551,38386973832966430800666646),(552,8191327264457945768071),(554,16911958069),(556,122608969900183),(576,1139547609150259284),(582,8892253978219175354504),(583,38387564205347329960124424),(589,2150173130585465956269840052797468),(590,2821383228566949252422079657793214607170609216),(607,1135030266232471708),(609,38387564223371075929227312),(614,1062977070912151753),(620,1085485721992159433),(635,139104932495412),(662,628946084066479763374172848263),(666,1121523314164293758),(701,1085494517078286505),(704,309519165997544756919495245870),(706,8302034753247350694033),(707,1387212600152334356),(708,15237506058024617959497),(709,1720444884026400827),(712,626473528533912930956554346560),(713,37480722203628425615786028),(722,1135039063399170220),(725,111225344837137533896097839),(727,21103948884452861031427615557324963860),(735,1144046262788341966),(736,1144046262788341934),(737,131957436235919),(738,1144046262788145326),(739,1144045712428351662),(745,1139529467276009619),(776,1144052860663316666),(780,11275083816),(788,1085494517682479270),(791,4685936918815998222391),(792,127007083274375),(794,138555311251631),(815,1751936540138848260),(816,138550679355445),(817,1787965337157812228),(818,999919528296767623),(819,1751958533056086060),(820,1842008532686258180),(821,7748447747163028619411),(822,188574767759422),(823,3837386685926659776550),(824,68009604521225754697244822),(825,3547445),(826,1860056469454905382),(827,14352044320389790793794),(828,3350805),(830,7748333607848509722282904150597726),(831,3449113),(833,8560307184677793996933),(834,3547417),(836,954873077802803209),(837,1071984270166614182),(838,8523220018653901873287),(839,3186983),(840,130857387614409),(842,1139543208956264500),(843,3449129),(844,3481897),(846,1720444882482896927),(847,14499618272979467206722),(848,12101960436988187844616),(849,14610330271413866733609),(850,1819512527466643500),(851,139650057355385),(853,116560313131092),(854,1044959372659425413),(855,2548009),(856,8523233532201361793186),(857,3449143),(860,3547447),(861,14942340130748496445506),(863,80273342496875),(867,3547457),(868,69824827367455),(870,3252549),(871,2662693),(873,8117526762517462917253),(876,3023177),(877,3481929),(878,2941257),(880,756685010740740136),(881,900800198816596040),(882,14610298737421724516418),(883,954843394345042004),(884,80273342496832),(885,1134987379439861884),(886,1143994578694602878),(888,12581147876616525348872),(889,8191286718314182787217),(890,227055460081719),(891,3449175),(892,8301967182756440096913),(893,423386197419933718),(895,4503229787095005882048728666259588),(896,89464680084053315413131272),(897,1121518367436087431),(898,1080944183911415920),(901,1724931989905834064),(902,963850593599782998),(903,1337629569448730662),(904,3449191),(905,4058752127205888016406),(908,127007888842916),(909,170428463505427),(910,819735405523927094),(914,3481969),(915,8597155632980245651604),(916,1139534964834541732),(917,123157382897760),(918,1035908187637710950),(921,4464580475937247166512),(922,9335065929974743187604),(926,1008886589873487968),(927,810728206269186100),(929,3416445),(930,4169450589554852831249),(931,38387564232378274579873840),(932,68009752131199995640766599),(935,70125335395027397794472072),(939,9335169515514951745656),(943,75264118773201901591314632),(960,626473225859556014000868442271),(961,76472860084835697019748486),(967,8302025743298780012703),(972,4848070369274782622717381442863238),(978,999919528296767638),(979,711649014467035166),(990,70126220951341722898841734),(992,1139534415213011092),(994,990909030104375444),(996,4685909891719199383574),(998,8744680027829260558468),(1000,1085491219550249096),(1001,574474002033391393988452622470),(1003,1121517267790217417),(1005,71637415074307212777652360),(1007,572010484829003831),(1009,1139543208956010548),(1011,8117526762517597233299),(1013,1117012568181407864),(1014,138554573168781),(1016,1121518367436087446),(1018,8486475169636828758163),(1020,968356937307963422),(1025,129757943062724),(1026,16643981409),(1032,9335061429123893698588),(1040,210560637919254),(1047,106390158108042179981795401),(1053,8560239617486827618436),(1054,1148541615004549255),(1061,572008835561562167),(1067,1135039063399170237),(1074,17613609726801645310645872814238875652),(1080,8486403092793753395252),(1082,8855473082259450224692),(1083,9335065929974743187652),(1084,810733703222796349),(1086,210022760964158),(1087,1441249191900201020),(1088,115461677079162465094197310),(1089,227059285286982),(1090,98967322140813),(1091,118211795820692),(1092,9408663734191356371094),(1093,99136086640987943144554504),(1095,1116972980930379896),(1097,64079746868077093224218708),(1098,981901280825409620),(1099,1130522268155822230),(1113,77075699505508196780597405),(1121,981902380337037398),(1128,11806425149670295044137),(1133,4685981958111276752969),(1139,38387564200831634563891248),(1141,13577312605488242360365),(1143,1035941177416278159),(1145,25390246427791075900964868),(1152,1540287703718486089),(1153,1720444882952577055),(1154,631422264494694302494345109649),(1155,3383639),(1156,69823657410009289765077124),(1157,3383607),(1158,860289795288826018),(1159,1720444884228038718),(1160,7859263343236157448361),(1161,66498963570875804693971084),(1162,1860056472676524126),(1163,16912228405),(1164,1130524467246309524),(1165,38387564200843729393082399),(1166,3383679),(1167,6936791010669057171596),(1168,572008835561537558),(1169,69824827285535),(1170,1013428127551529110),(1171,7969952822025367494789),(1172,557130448407167381323044274318),(1173,9334935305787561263156),(1174,139104931807296),(1175,136897519943744),(1176,977347095474798656),(1177,140204443664448),(1178,136897654390848),(1179,12950091770787864870978),(1180,111225640025578959729721392),(1181,69277555032128),(1182,8302025743299115614367),(1183,12214607926),(1184,15032909853),(1185,8560329705973257527465),(1186,8560329705974398525606),(1187,1040449725718405270),(1188,9187491976835109216406),(1189,8302007727800893153481),(1190,8191327264457543114887),(1191,959367336615452819),(1192,140204711870528),(1193,9334908288592877338778),(1194,7969952819276588228756),(1195,139103321440376),(1196,34156213174255431560249392),(1197,99135754595085519656919108),(1198,13614165527149926465544),(1199,1013430876867567764),(1200,9335025395928627650708),(1201,7674638263315883761806),(1202,8560262140434176327816),(1203,105015844151461),(1204,8301958157414907936913),(1205,4401810305995681375456423547379846),(1206,66498779297106896220397716),(1207,3383655),(1208,9335052421375286984858),(1209,8892267487367984693388),(1210,15033876534),(1211,1013431976379195542),(1212,990910679572709509),(1213,139100301541428),(1214,1540287703248609299),(1215,972894631594893460),(1216,972894631594459269),(1217,1126024165952250003),(1218,1044959372391325892),(1219,72544109484064626829803720),(1220,990910679573217485),(1221,14905541226988472623148),(1222,11437553339481809412137),(1223,76472896991841243612201108),(1224,8302034751047790600349),(1225,1044959372659728548),(1226,1044962121438535813),(1227,1017933926403367090),(1228,1144046262788145329),(1229,98966516277300),(1230,9408852908469007302810),(1231,990910679572783237),(1232,3449161),(1233,68010194880097504710950964),(1234,999908529354784903),(1235,9298240004618700030148),(1236,1139514621721690274),(1237,140204443435061),(1238,227054990057510),(1239,76171182117836391251017861),(1240,1139528917520589001),(1241,1139531116677685405),(1242,1139538264241840329),(1243,1139538264241840292),(1244,92368641007625),(1245,76774980719648479999344782),(1246,1126024165750956215),(1247,3514711),(1248,2810167),(1249,1139534965237235890),(1250,572010482681298975),(1251,3210048754887929675798),(1252,1711498158918041660),(1253,13208364209916567281737),(1254,1148555905367113890),(1255,138552693194805),(1256,10920940906132697063462),(1257,170982581846078),(1258,3514697),(1259,10957834394281592782856),(1260,1139534415614607388),(1261,17046683745),(1262,14227873876),(1263,549700692219197857197899096214),(1264,1017933926738911410),(1265,3547433),(1266,981897982156111924),(1267,1139538264241578148),(1268,12101573072442572193833),(1269,8523395679382683246727),(1270,12101532526851584983081),(1271,851279847053607069),(1272,851279847052804124),(1273,1148556460155699312),(1274,75566055071195379098968221),(1275,9408830389920510238877),(1276,42207857218949957399025034942892728470),(1277,116560446799925),(1278,1396185707164516383),(1279,900812295524917382),(1280,1144046262788087982),(1281,8117553784115361456276),(1282,10603995200),(1283,1278049),(1284,70125372315538792245166215),(1285,64381941429492603098791988),(1286,16107044961),(1287,16912449633),(1288,71939646596776401702412310),(1289,10920981438529343397926),(1290,8191322758109539254407),(1291,999886538451083406),(1292,116560313163828),(1293,314470925933311835585707646984),(1294,99136086640974748803276808),(1295,1144051209650290741),(1296,1148531716178305178),(1297,127558517104804),(1298,990910679572709445),(1299,139654889193557),(1300,972895731307806868),(1301,7674638264415529607304),(1302,1720444884228038750),(1303,3137895),(1304,136904701427878),(1305,117658348609669),(1306,8117414164280441471121),(1307,1139534415213011140),(1308,8302007728900404797638),(1309,1013430327178879174),(1310,972895730301067411),(1311,109960826789897),(1312,7932901679850289528979),(1313,98966650232884),(1314,130857454854310),(1315,71937838568131166416920721),(1316,108313439338637),(1317,15200626083974682902576),(1318,1261055728110698504),(1319,1044962122310926407),(1320,544992735355519031),(1321,41543060570417834259477853543242899606),(1322,1080961229026295973),(1323,626464157218722869561510830228),(1324,1148557008368713906),(1325,138552693194873),(1326,16913170553),(1327,8855473099851636269140),(1328,1044962122310688903),(1329,12101573076290862874641),(1330,75264192600716641195188359),(1331,132506654916774),(1332,1017921279804940452),(1333,99135754491495030840434705),(1334,1540287703248609302),(1335,549700692145365843257385468049),(1336,139103321391168),(1337,70126220906302428157116551),(1338,1139514621720789020),(1339,111225861386506744800010288),(1340,1080943079768596521),(1341,1017928977191755954),(1342,71939277553794800009076881),(1343,1085495068713394377),(1344,130857454854342),(1345,1080943079701487657),(1346,9298059818841827450941),(1347,68010121088617062100770900),(1348,138004548583588),(1349,1720444882482872351),(1350,968373436358566035),(1351,7859209291242790887558),(1352,846776247694557221),(1354,8191210140077483237511),(1355,1139534415213011077),(1356,127006882062505),(1357,14093884489946423025695),(1358,8302025743848535875743),(1359,65289669037080275546341511),(1360,8117540287063797440669),(1361,9335025395928627847325),(1362,9335025395928628043977),(1363,8117540287063797440645),(1364,119860593524800),(1365,1144034165945630846),(1366,9150431836806961201300),(1367,344405803104585886079212463322358718152861),(1368,6383334645262242160775),(1369,544758000333999643855835906182),(1370,990910679572709523),(1371,1139547609955811424),(1372,990910679573217301),(1373,1040453574143418569),(1374,1139542110049312935),(1375,1148549311787319474),(1376,1004420922859847710),(1377,1139538264241643693),(1378,53803619178460360269627444),(1379,69277554966592),(1380,8781695141208057897161),(1381,188025011888159),(1382,990910129817288852),(1383,12101532530700077023273),(1384,108312969494662),(1385,5152348606011160997635430507004072),(1386,22079807592),(1387,8523251546600273789063),(1388,8117535783463230546077),(1389,7932955736241568268447),(1390,8892262985418564313228),(1391,65894390187793823386845316),(1392,76473708635052092945629341),(1393,8892375605650314944687),(1394,1148548762098712766),(1395,206716307120201),(1396,227053312335894),(1397,1860056471602651191),(1398,999917878961037335),(1399,8892402627796626940069),(1400,9150670547930928717944),(1401,138552827387990),(1403,1121517267924459668),(1404,1139543212446990500),(1405,8523368657784918950023),(1406,959366236432547868),(1407,8892267488467496321164),(1408,4685765761687045406742),(1409,999917878961578119),(1410,968391031363379333),(1411,8560262140434175893637),(1412,70125667467947571359654023),(1413,70125667463443971732283528),(1415,70126220951332925597876358),(1416,8560262142083443769477),(1417,7969952822025031950483),(1418,1139534415481462938),(1419,1144052860663341242),(1420,959366236768223379),(1421,8117490733720443977873),(1422,8892267488468435869836),(1423,950362887616233620),(1424,1144046262788169902),(1425,170428664832031),(1426,67103426485186169287098510),(1427,936845489248256133),(1428,1148538315999994054),(1429,9187550532977523703934),(1430,9408961004756541432034),(1431,4564077015301645584507787325751447),(1432,7342560826347343609896),(1433,569517707998579934010404946054),(1434,1720444884026613847),(1435,11474446833129337110590),(1436,127558852092039),(1437,1013429776952729733),(1438,990912328840544404),(1439,1085495068713197741),(1441,9187550532977523703905),(1442,132506990731428),(1443,1013429776953188487),(1444,136905037242564),(1445,911199133069215622283706105925),(1446,136904701165639),(1447,6752265023136403062824),(1448,972895731307823254),(1449,1013430876733251732),(1451,1724939137402593318),(1452,136905171460193),(1453,1013430876733325513),(1454,38387564200843729929895953),(1455,227054990180374),(1456,31435871731116695655464968),(1457,70126036420845093461983364),(1458,188031454339094),(1459,188022327394359),(1460,137454457340082),(1461,1022438075987951764),(1462,1080990362527146057),(1463,72846340893922941463986312),(1464,990910679573217413),(1465,1396185707835744278),(1466,227054990114871),(1467,1017926228882333860),(1468,4685981958661636341798),(1469,1130525566757953671),(1470,1540300898059345942),(1472,136905037201572),(1473,76171182140351089174880404),(1474,631418941572030871145016451222),(1475,111225344864159682557190192),(1476,31435281372250444273213448),(1477,1945624865596563518),(1478,3800421132488084480022),(1479,1130507972356915350),(1480,1860056470931382303),(1481,70126220906302428560302276),(1482,8117540287063193264261),(1483,8560262144832692625606),(1485,1085494518957596873),(1486,9408884439714182586569),(1487,8301967182757513912470),(1488,972895731106570390),(1489,544759511306613043529272934533),(1490,13909313446075121041416),(1491,972894630990479507),(1492,66525352976425),(1493,1396185709312221239),(1494,70126220906306276448305288),(1495,1008926177124515936),(1496,9335178530960543547549),(1497,207263780880439),(1498,111225344864159680946511889),(1499,1121520014354006068),(1500,1121495824292298792),(1501,9335174015816043831444),(1502,999917878961954963),(1503,972894631594926228),(1504,1400689310483095607),(1505,10604478481),(1506,1071984270166646959),(1507,8560307180278673342613),(1508,1720497661725778023),(1509,139653010145345),(1510,8560329705974398238855),(1511,8560329705974398263431),(1512,77078245444448234050519202),(1513,8264965591174996852832),(1514,8117526774614708363397),(1515,945879886450987568304639893526),(1516,1071983720075411495),(1518,140203907670182),(1519,810717210481524788),(1520,1071984270166999175),(1521,1139534414205665352),(1522,72846304040972138493558980),(1523,16644374583),(1524,1071984270166507591),(1525,1071984270166999111),(1526,188029843783767),(1527,7342691439533838475398),(1528,132504910110884),(1529,13909417045358889328681),(1530,89464347812967061796225029),(1531,13577348635934729969705),(1532,10920940906132697063460),(1533,1035941177416278183),(1534,8560329705973257527431),(1535,1148557005414989878),(1536,89464532510089730620424200),(1537,140203907670214),(1538,77075773310498890396647488),(1539,1139543210366369956),(1540,8302030215556687446044),(1541,139096677417024),(1542,108202919607636518030991401),(1543,132506990731460),(1544,1396163717401862163),(1545,76473118397796776538341508),(1546,111225344855152482161532969),(1547,981897982156128310),(1548,1135026966690889852),(1549,9298172442926567202940),(1550,9371959419221405409406),(1551,1035947774888738918),(1552,132506319167657),(1553,981897982156013608),(1554,626473528865958842727098843298),(1555,59243416400319521383055493),(1556,16643874901),(1557,1139543210030604452),(1558,1540278906215915527),(1559,127006747828393),(1560,6494042131301458346120),(1561,626464157218677831915835392145),(1562,860288145685758111),(1563,1148540514217484352),(1564,981897982155915292),(1565,98966516015156),(1566,6641507992001781465140),(1567,824246153117728832),(1568,999886538518151231),(1569,619027450555899340452879679642),(1570,139099563647088),(1571,1720444884227702831),(1573,8302039248048468779060),(1574,9150409306713055330424),(1575,616563963369094323334083297414),(1576,76775645027646455489609894),(1579,72544367756494956485927066),(1580,1139538264241578153),(1581,1139543212379513001),(1582,8892375605650314879142),(1583,815249950523097250),(1584,9150598490336890331256),(1585,9150598493085333971064),(1586,1117025213839540344),(1587,1121495274603593780),(1588,111225861422538290866479152),(1589,1139541010336301218),(1591,995412079304810628),(1592,136349911810113),(1593,16644276344),(1595,8560307180278673342596),(1596,1044962122310926447),(1597,115460976102903057294024766),(1598,138550679609398),(1599,138553498271829),(1600,1013431426018943123),(1601,6678523090535292575892),(1603,596757225156504618829234905250),(1604,574473699433001609407595872390),(1605,631424986754742959875395149974),(1606,74959267587872811111186552),(1608,9297983259302731743356),(1609,4685981958111478079561),(1610,139648580960353),(1611,6752310067929776644246),(1613,8560226109437797523465),(1614,626473226892704305760928497784),(1615,8818584112558756847766),(1616,136354475212865),(1617,314470925933311835586848497672),(1618,123156577132584),(1623,1044959371854258309),(1624,8560329705973257265287),(1626,631419546256495266526410383522),(1627,8855473075661977755750),(1628,1945624865596563550),(1629,1044962119425335471),(1630,572010484828979255),(1632,981897982156275784),(1633,10330568534580795875348),(1634,16643694656),(1635,123155772080193),(1636,810742502202318983),(1637,123157382438964),(1638,8707908162161353302184),(1639,67102135271651103913197710),(1640,8744603462786566275220),(1641,144290691023950803611259243151416832868356),(1643,70126220951324128565051463),(1646,4848070369274782622717381442863237),(1647,8523220018653901873302),(1651,1148545463831945391),(1652,1139523419156750481),(1654,5152326322788001017932495130575007),(1655,139648446742593),(1656,126458870415425),(1657,109961632350273),(1659,123157516656694),(1660,92369446248488),(1662,100066027642934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31ea2acc90716f9 0x441ac45ad8bc2 0x1f4c02689f89527 0x27e62b0850f1532) (w 0x14f429d83d91525 0x181c22081f70656 0x158428785e30c12 0x250c1ba84409527)) (q (w 0x2bd62b685e10bc6 0x2352586cbed1531 0x541874b418be6 0xcc419583a10022) (w 0x2dfe2f988b696ab 0x2daa5ccc5f31009 0x179c4a14bdb862e 0x15b43c18961069e))) (q (q (w 0x2d54221456d88e2 0x1f4c1aa850109b6 0x143c2b08a9913f2 0xd44ec8627088a) (w 0x31c3c987f30ada 0x213c43480570182 0x189c32d817b0be6 0x8fe11f853c8f07)) (q (w 0xd45bf8783054d 0x1e0c3288b408f07 0x250e2ec86248f07 0x317429d8a9985a6) (w 0x14fa5f6c5e30bce 0x2bd41ba857b1532 0x2fb4220896108f6 0x17cc3f987930976)))) (q (q (q (w 0x159c27d84450386 0x70c2f9884e8387 0x13ec32d80c70182 0xa9c01a8b7f0c4e) (w 0xc720e1c17b0f06 0xdd632f83ab0d96 0x53c03b81190dcd 0x4340bd43ab8296)) (q (w 0x222c23d8a248af7 0x1e0e1b0805f0aaa 0x27e2512c4c51619 0x289406087c30ada) (w 0x208c573872f120e 0x189c06084450ada 0x20c4364879f0f86 0x5dc3bd8035104a))) (q (q (w 0x189c0bd865b054e 0x70c419881d1036 0x70e0e1881d0fc6 0x27d22b6c16d0f3d) (w 0x1f8e25d8607083e 0x1fac2dd8be916cd 0x92c04680a500fa 0x143c2b08c5914ae)) (q (w 0x1f8c63084bb0fe6 0x26fc34e87b7098a 0x2dcc35c87510d6e 0x1dbc01a88b70f26) (w 0x70446a80f102fe 0x1edc0bf876f1866 0x2dcc35c87510d3a 0xd445b84bb01e2))))) (q (q (q (q (w 0x26fc22587f30f26 0x2df40788b730d6e 0x21a45b986b7137e 0x334a4fcc0f10be6) (w 0x9ac08881d50366 0x90c35a8b010d32 0x21a447a881516e6 0x3044fc85f311d2)) (q (w 0x31c14080bb01e2 0x2df20eac0c30196 0xdfc434426b81e2 0x75607881d50be6) (w 0xb945738b750e5d 0x20a42568b5286ff 0x3041bf88230306 0xdfe4188035104a))) (q (q (w 0x1adc4df826b0d29 0xdfc17280f1050a 0x5ec0ea8833103a 0xa7442241c38386) (w 0xa740e141d58c9e 0x7560e181d5127e 0x25842f38a4f0899 0x1d9c61981c90c06)) (q (w 0x1e2c25d87e102fe 0x1574060864f018e 0x241c327869d0f5e 0x6b4151437f923a) (w 0x9b440685fb1426 0xdfc34986d50222 0x217c40682430af6 0x1114327884511a6)))) (q (q (q (w 0x70c2fd817b006a 0x9b60e1864d03aa 0xc42086c10d0ab1 0xc7c210841f0742) (w 0x10f41a3834f064e 0x15a423a83890716 0x20bc19e83748547 0x17c2aa89e91116)) (q (w 0xa8a1bac7070daa 0x2d0c189849d14c2 0x110c2e985e7064e 0x21644988569087a) (w 0x12ec0c0875d06ea 0x1f2c3bf88671002 0x30401a818310aa 0x30c06580c70bf6))) (q (q (w 0x62c189410d821a 0x179c210853d14c2 0x10f4221802306ee 0xa8e2b484750546) (w 0x70c0bd810d0541 0x70c326826d03aa 0x60c01a8480821b 0x70c01a810d10b6)) (q (w 0x7565a6836e821b 0x18aa136c5cb0c55 0x75613681d50b9a 0xb0436987e70681) (w 0x752136c8cf057e 0x7041368b010222 0x5fc3b38c33043a 0x2ec06180cb0182)))))) (q (q (q (q (q (w 0x1e2c25d87e10502 0x1ebc35a86db018e 0x26fc35c875101ea 0x217c1728b730d6e) (w 0xf545d741d581e2 0x110c2f3831f1422 0x227423a82a312c2 0x112c26287e303aa)) (q (w 0x1adc4df80f50f5e 0x3042b5885f16e6 0x31c3c584bb01e2 0x43414088d30542) (w 0x7560bd81c30c9e 0xda20f5cb4d03d5 0xcc19e8c4f17b6 0x1bf435c82870376))) (q (q (w 0x30cc10e81c103d6 0x5b43e5875d0f46 0x12540888a070306 0x30422283eb105e) (w 0x1b5414080bb01e2 0x2bac383818106c2 0x219a019c52103a6 0x30c06580330f92)) (q (w 0x16ec590403381e2 0x107c18f85391552 0x258422183730bce 0x216449884bb0546) (w 0xcc088c5fb0efe 0x189c06080350ad6 0xce07887c9018e 0xbac0ca86a303b9)))) (q (q (q (w 0x198c37e866d0d72 0x15544f4833d0896 0x200434986d500be 0x32c43188670ab2) (w 0x132414080bb0186 0xce01980f10f92 0xcc088856910b1 0x30401a81d50f92)) (q (w 0x5ec06381c30c4e 0x70c326810d01e2 0xd424081c28067 0x1f2442d40c38066) (w 0xcc08680f10186 0x13dc0e14033806a 0x19143c540338066 0x17cc4ab40c38f2e))) (q (q (w 0x31e5cc80331682 0x21a2086c5b716a9 0x276c46c411180ae 0xcc063864f02f7) (w 0x145a063c0c70c82 0x12dc4f2419596d6 0x31c019897a8377 0x6ee25281ba8067)) (q (w 0xa40e1c0230141 0x90c123875883ab 0x22041aa8b5483d7 0x224050421d8c0e) (w 0x9b62f9888e848f 0xc7e1d883d50021 0x24a4312822b18d5 0x143c14b8b8f04c2))))) (q (q (q (q (w 0x98620f843c8457 0xc942b8880312fd 0x107c21d433d8b2a 0xaf21bac4a50683) (w 0x16c452437f824e 0x107c2f6405b8ede 0xc4c07084408897 0xe8400a800b0022)) (q (w 0x2eba240c59d16aa 0x19ba24ac4a5096e 0xd542a0449d836a 0xf2a2acc5bb0396) (w 0x2b407043cb96da 0x29e451f81dc8ad7 0x172e1d083128af7 0xd944518549113d))) (q (q (w 0x17362a7813686cb 0x1e32336c09507c1 0x5e43be466f82f2 0x1a7612681fc8d2b) (w 0x1e5a351ca751039 0xcc43046fd82f2 0x200e5fb88e48e0f 0x2182074c0e90899)) (q (w 0x13362ca8859099a 0x147428f850f0afd 0x77418b858d0322 0x91402e8a6b0bae) (w 0x197c365405d86c2 0xb6455788388cbf 0x143c0198aeb1586 0x165448088610ab6)))) (q (q (q (w 0x184c56388670992 0x20be25d87cb120e 0x1e0c19d80dd0e0d 0x281c25d882f13d2) (w 0x13ec2fd84451002 0x17f439c89d50e5e 0xe642de83c88e0f 0x18143d187cb1072)) (q (w 0x1e8c61b87e31552 0x50458e43998976 0x17845b583c90c4a 0x16542b8840f0a2e) (w 0x1f2c41c83990cb6 0x33a425d87a3064a 0x604503875d17ce 0x17ec383885902da))) (q (q (w 0x1334433414189f6 0x20042a9854d0aae 0x5060c181410a86 0x9d62f682750f89) (w 0x20721ccc0110625 0x20c2266c8390532 0x20fa383c84d0532 0x3c453647838532)) (q (w 0x2a8c4888442905f 0x11ea440c0dd0976 0x12ec06e888112da 0x5e4351877f103a) (w 0x13ec2fd84450be6 0x1cba0a0c1830282 0xe1237ac5fd0dea 0x1c12440c579064a))))))) (q (q (q (q (q (q (w 0x264a494c06500d6 0x37461949578af2 0x1514433496d8976 0x154442c497b90c2) (w 0x25ec0cf871910ce 0x97448885ec93f3 0x24463028cb505a2 0x28463c285510f21)) (q (w 0x208a512c00b0625 0xca527c82b0a96 0x27b2535c719033e 0x9045fa49ed8676) (w 0x1bbc36683f1063a 0xdbc1d2869f0dca 0x90626884cf06da 0x331a1f8c1410e55))) (q (q (w 0x5dc4084a9981ba 0xc5c54c84431023 0x275423d805f06da 0x22742fe833b0e72) (w 0xdc40685fb088a 0x652557c3f10282 0x3742ca83250ae2 0x50401b81770f16)) (q (w 0xdc1f88aaf1022 0xde0a088cd0076 0x1e320cac2411201 0x194401b424182ee) (w 0x20460a0885e806f 0x64422186210a3d 0x27b423d81dd062e 0x27541f8805f1532)))) (q (q (q (w 0x17f439d873913c6 0x234c44e88110486 0x50422288cd101a 0x17ec01b857f022e) (w 0x272e2d489ca955f 0x16a42c44ac79032 0x21642fe872f0b13 0x504605886110ce)) (q (w 0x23e2575c037022e 0xd44188645032a 0x2b1c40941958676 0x6c4794ac792de) (w 0x284c0ee83e9036e 0x25f402f89ed159e 0x23e4479c2430676 0x241c39d89e3006a))) (q (q (w 0x17f439c89d50e5e 0x3fc5374af59752 0x64428083130af6 0x11041058211004e) (w 0x3743f3814f155a 0x6540bb879105b2 0x213402f89ed062e 0x5042fd87ef0f6a)) (q (w 0x241c39d89e3095a 0x2ea4401873913aa 0x2b1c57a8bf31722 0x191439787370e4a) (w 0x2ea447981170bfa 0x278c48389d5158e 0x17f439d872f0e72 0x6563228117006a))))) (q (q (q (q (w 0x8141f7809b03b9 0xf1c34f85930dde 0x31a4114809b8752 0x241c48e8725166a) (w 0x1cec397873713c6 0x22a42d482430bfa 0x201c43788a31142 0x5043098645032a)) (q (w 0x2bac5578037022e 0xa9c5708240832b 0x278c02f81dd0322 0x227c12185fd0e76) (w 0x2bac0ca880f11ba 0x65601b85fb022e 0x147431285870ff9 0x3042f385e304fa))) (q (q (w 0x16741558c22840b 0xdd40b5879d040a 0x20041928b5b16a6 0x11c42fe873b0ce6) (w 0x6540a0880d095a 0x1752102c037010a 0x1cec4f18c690136 0x2cd439b8725120e)) (q (w 0x17f4397891d0b52 0x82e20f89f68137 0x2ebc02883e31411 0x107c18981dd182a) (w 0x14442c6859d0842 0x18943e281910352 0x1e2c16c80dd15c2 0x18142f9882902ee)))) (q (q (q (w 0x17ec40882430cb6 0x278c0a088d30fc2 0x17f439b87250e76 0x29f2120c325010a) (w 0x8441bd85c11792 0x7405380a503da 0x9143b3808f07ee 0x2b2c04d87af046e)) (q (w 0xd843098c0b12a2 0x241c46988cf10f6 0x5dc2fe872f123a 0x12dc24a86210f16) (w 0x6540a082410976 0x761028037010a 0x9061c580430701 0x103428684c51229))) (q (q (w 0x219c04d82450eba 0x1cbc605885510c6 0xd840a086130bfa 0xaae2568471010a) (w 0x71c1bdc0ff052d 0x267c1e4870505f2 0x5dc3c843a98fde 0x2fcc42683a9078f)) (q (w 0x17f40b588f90f6a 0x26e186809a8753 0x169c1a484e50cd9 0x1bb42e88011061b) (w 0x9f406f858d0b3a 0x30743dd85f3106e 0x200c1d482430136 0x1cdc4b7872502d6)))))) (q (q (q (q (q (w 0xaac32285fd0e5e 0xdd42f185eb0842 0x11c41928b5b16a6 0x214102801d095a) (w 0xd8401b81410c26 0x9a4153401d832a 0x2d1c18640858bf6 0x167418985d1183e)) (q (w 0x20ac13e80df0b1a 0x1c940b587b1010a 0x218412185fd0e6e 0x2d6c5a983750842) (w 0x23742568471064a 0x233465b880f0fca 0x50401b8195003a 0xb945eb8bb2803b))) (q (q (w 0x247439d86b901e2 0x100400540378e5e 0x179c4ab408587ea 0xcec528409b96b6) (w 0x12ec06e8b6a832b 0xc944ab81770f16 0xa644228195113a 0x17cc414819f1022)) (q (w 0xa6442241958282 0x30ac0cf872a840b 0x152c469889d064a 0x6560a081950a8a) (w 0x17cc19d8a510999 0xaae0cf809a84fb 0x9f4186c81d10b2 0x740ca84ad0be6)))) (q (q (q (w 0x740ca865112f6 0xea60f3838a84fb 0x214a1f7c907105d 0xfbc5ef829917fe) (w 0x17f439781410c26 0x2d4c3c18822892b 0x2f7c1558be2899b 0x12b40a08613092a)) (q (w 0x103444042ab832a 0x1e1224ac8230eb6 0x12540cf80dd0136 0x44c19a805102fe) (w 0x12560608b5f02ee 0x125429284471229 0x1c1c2d48589099a 0x25bc2f982ab006e))) (q (q (w 0x17f439d872f0d0a 0x740ca8651095a 0x2d1c1c5403784fa 0x684494870504fb) (w 0x2d6c04d83750842 0x15141e58471064a 0x12b432880370a86 0x211a01bc01d032a)) (q (w 0x238a0cac0f10532 0xdc0a088cd0c8a 0xa645b988468557 0xaac2f9882b032a) (w 0x21842fe873b0d72 0x9f20cac037003a 0x10840d0872d00ca 0xc945ad809b06ea))))) (q (q (q (q (w 0x150c32883cb08e2 0xdc46684ad032a 0x16200ec141003a 0xb945ba4037848a) (w 0x1e745a78cde80b3 0x29401e89fe8137 0x191440c41958152 0xaae1218bf884fb)) (q (w 0x30e0a081770185 0xdea223c0dd19f1 0x1f4c3e3437b839a 0x7a224ac00f031e) (w 0x145413f44cd84ee 0x2f9a2c3c6250af7 0x1454221466d8bf6 0x12ec16c8ae11762))) (q (q (w 0x263c2f181770f16 0x11ec336884504b6 0x7428785fb088a 0x2a640a0881107e2) (w 0x14560a083f11022 0x244446c80590409 0x234c2a885fd0e5e 0x20441f88c5b185e)) (q (w 0x227428a856118b2 0x7428781410fc2 0xfc6019801c840b 0x1ba428ac3310a39) (w 0x1e8c66f80ff04ee 0x26a453a898302ca 0x7428786230c36 0x3fc374467384b6)))) (q (q (q (w 0x30d461f822a8d3f 0x111409781650f46 0x1f9c34f8cde8ddf 0x1dfc56587a312da) (w 0x7643ae81ad0dde 0x6440d281a9006e 0x278c483867304fe 0x96c2fe873b0e5e)) (q (w 0x20e408b886700be 0x5043288c0b1002 0x7410283f1095a 0x185c28e46738cda) (w 0x9ec16f8781043a 0x3fc48e8297043b 0x5942fe87a30e5e 0x1dfc08b825b039a))) (q (q (w 0x194460588390dd2 0x19cc06b80df01ba 0xfc4256850f0282 0x1f2c336801d040a) (w 0xb6467e467390b2 0x6a428a469f87e2 0x1b2412d809a8a2b 0x1dd204dc27d0ffe)) (q (w 0x260c0bb80170d1a 0x14540b5869f04b6 0xb644d486230c36 0x7433983f10a1e) (w 0x2b5c189461b8cda 0xbcc4de8b4f1306 0x96c0fe879d0c12 0x9f43ff809b0d92)))))))) (q (q (q (q (q (q (q (w 0x1c1204dc01d0a1e 0x1e4414b87e701fe 0x1ed412d8177186a 0x76412181ad109a) (w 0x26c02f816b03ba 0x6a42fe873b13c6 0x2ab408b8191034a 0x17ec336861b0ca2)) (q (w 0x81433983f1095a 0x9f613c83f08137 0x1dd40e6821d0455 0x5dc0728afd0efa) (w 0x5ac223805f0226 0x1cec3978685123a 0x194408b80c30bfa 0x30406e866d04fa))) (q (q (w 0x12b428784450136 0x74102867307e2 0x2b840bb87768137 0xfc42fd809b0312) (w 0xb64679409b8ce6 0x3e407f86e28187 0x75c61a81ad052e 0x1f540c881a50352)) (q (w 0x2b84679421d84b6 0x1cec3d489e3043a 0x22a42fe82430d92 0x194432281171146) (w 0x26c403866d107e 0x8142fd867307e2 0x29402883708137 0x1d74125808d099a)))) (q (q (q (w 0x26a40fb8a4902ea 0xc5c16882d914ea 0x1a2c11381e8843b 0x8ae0fb81fd14c2) (w 0x9f612f825d0dd2 0x275407a821d0f45 0x2b9c3978739120e 0x316414c85871072)) (q (w 0x1f2c617850f0ac2 0x3d421985ec81eb 0x1644488886d04fa 0x19443e5886713f2) (w 0x12b46178c59132a 0x1584287819f0e52 0x74102809b07e2 0x17f40bb8a1081eb))) (q (q (w 0xb6467780590e5e 0xc3a10ec2d919fa 0x8ae12f825d0456 0xa64549821d0b0d) (w 0x244407a84ad088a 0x30bc11582050ca2 0x265462c83f1033e 0x74287809b0ac2)) (q (w 0xb942d783c6843b 0x3040e9852119de 0x87406e829919fa 0x30bc62c86511222) (w 0x26c1f885610a1e 0x87607a801d040a 0x1cbc02c86450ff5 0x311424a85510bfa))))) (q (q (q (q (w 0x158422280f5043a 0x3d600e82050136 0x111454980c30b0d 0x9a418689950456) (w 0x8140cf87d5095a 0xfc4617856118b2 0x3d400e850f0136 0x30c06e8cf28187)) (q (w 0xfc413480f5061a 0x26e10284ad0136 0x29845d7834f0e9d 0x9d4210841f0626) (w 0x1cec4f180370ece 0x234c31086170bfa 0x6240a0880d019e 0x16544da8a6b0322))) (q (q (w 0x143c2af83250a2e 0x26c38c83f10352 0xd3c1c04037803a 0xdd406b8313168e) (w 0x12b42388b5316b6 0x6241f881a9006e 0x26c38c83250abe 0x199c354401d803a)) (q (w 0x206417287fe806f 0x19042fb88ec8137 0x33e0c188628187 0x20b207ac5f51161) (w 0x17c445841418536 0x8762f788ec840b 0x20b2115c9770409 0x23a2061c29b0186)))) (q (q (q (w 0x30e06182758bde 0x9f620e846508b5 0x23b2061c0c31091 0x33c46780c30c8a) (w 0x40c37c40c391e2 0xb7c174876b0f66 0x2474392862b176a 0x1544573872f0e6e)) (q (w 0x160c32788e910c6 0x22c43278c2885e7 0xbcc450834504fa 0x2304061865111ca) (w 0x16cc54040c39092 0xc362ae853885e7 0x87447485f70281 0x30e42480c311da))) (q (q (w 0x1c0c59783310d7d 0x1fa420e897704fa 0x11b45de80f508da 0x2304476827511da) (w 0x812061c0c31092 0x41407e86bf152e 0x30c42488c10456 0x3d432788e881eb)) (q (w 0x5ac43140c38186 0x5065aa843a81eb 0x3d43d94205883a 0x30e46080c309c2) (w 0x3d6121854912b1 0x30e06180cf119d 0x2bba067c5690a71 0x7b41c984010b8e)))))) (q (q (q (q (q (w 0x8ae0d78864843b 0x235c13ac65311ed 0xfc62fb881686e3 0x2e1a181c4e50605) (w 0x1f4445344478aaa 0xd6a24ac8d71172 0x133622e845f09e2 0x14ec29c804f039d)) (q (w 0x164614a853a8b0f 0x16be42d801d10b9 0x17b22e3c1770f11 0x1d5230dc18d031e) (w 0x1d72311c17f02d6 0x5a631187a302d2 0x199e4128035104d 0x19b600e80350dcd))) (q (q (w 0x1cd2339c34508b5 0x10742328a9701c2 0x1a7e2f8888e8d1b 0x84628c8211005d) (w 0x19ca354c59d1185 0x1ac2339c4dd08d6 0x1ac628785410316 0x1afe4dc8a3f100d)) (q (w 0x1bbe46180351129 0x1cfa383c5f11065 0x17c4355472b8be6 0x1d3e2fc873e8d57) (w 0x147a105c4a70415 0x256a3aac3250af2 0x114c1ae476b8a8e 0x16dc1a8853886bb)))) (q (q (q (w 0x41407e830e88a7 0x96c62682968f07 0x1ece2fb88fa8f63 0x1f2e31286050cb5) (w 0x2f72186c50f0619 0x10ea3e9cc03009e 0x257a3f2cb550956 0x3f405f47e981ba)) (q (w 0x116a401c42504c6 0x1b82408c3110626 0x1c14375872d18b6 0x17bc39f854b0aae) (w 0x20be2f985fd15ce 0x1b9a424c5ef0dd5 0xd442048558be2 0x17c42d748659086))) (q (q (w 0x1761f6805c90df 0x422450c55d0a35 0x744564109815a 0x63c29e48b1806a) (w 0x1f741a588c18316 0x209c00e866691bb 0x23962ca8b448ccf 0x1f62479c4071321)) (q (w 0x3c3de49118bea 0x1fda3dec18f0316 0x1f7433689158bde 0x135649b84d49253) (w 0x146249bc4070a19 0x14724a8c18f0312 0x165428e49578b3a 0x42a4acc18f0312))))) (q (q (q (q (w 0x15c44c9410b8966 0xd6a4adc18f0312 0x24443fb495f87a2 0x63c0c48a229223) (w 0x25ee28c85a512db 0x1c720bec17d0cb9 0x7bc4bd498f8536 0x223a0f7c18f0312)) (q (w 0xdc124497b8bde 0x1f0c57e827e806f 0x186c1ce86108493 0x27de20e81f90ebe) (w 0x7ba4fcc2eb0c55 0x60c37449ff8aea 0x3c00480131413 0x288e26f89769423))) (q (q (w 0x7e44fb84d70c21 0x28020fcc41d0c36 0x1574518853b0c92 0x63c0c585c90c37) (w 0x7ce50887e103e6 0xafc16382cb0491 0x6360c4800f031a 0x1f82124c16b0f4d)) (q (w 0x3d24fbca110c92 0x96407ac4cf0b02 0xcec46d82e105ce 0x1fec3ee85a911ce) (w 0x24440c689f703f2 0x150c2bb86e10486 0x1fdc4ff81ef0dc6 0x28443f087cf0b92)))) (q (q (q (w 0x4c0f9872d0dd2 0x1f84327800f0012 0x5dc374418d9422 0x24009800f002e) (w 0x1f640c6869e802f 0x7be0048013001e 0x7bc0f9c4af0fd1 0x24a400b8a110fc2)) (q (w 0x4c004818d111e 0x634447872b001e 0x5e0098009001e 0x29ba0c6c40d0f1d) (w 0x11b422d41ef8206 0x1e9c270869f03f3 0x1b9c189831102d6 0x160600b830f146e))) (q (q (w 0xc4c18881f912f5 0x16062c086eb002e 0x9262c084e10491 0xe7c1248183175d) (w 0x92600b83950736 0x160637585f50dcd 0xa359c6b30509 0x1712395c0c5019a)) (q (w 0x1f3e29e8539045a 0x2aa23eec469087d 0xe7c1ca839b0492 0x1ae465c47e9802e) (w 0x239e410862c8ff7 0x1b82488c849111d 0x17d43754929985e 0x27fe2ae8b0e93ef))))))) (q (q (q (q (q (q (w 0x51a508c569161d 0x15d44d34a4980f6 0x17242f787eb14d7 0x12bc21d4a75862a) (w 0x17243098a6a94fb 0x5c1878395062a 0x1bac2ba8c129503 0x9a418783151502)) (q (w 0x3304136801703a6 0x5c1ca839b073e 0x11d4336888e9503 0xc542bc843b134e) (w 0x230c189830f0b92 0xe6c1cf8cc10fd2 0x2a043708017072a 0xe1c03684169527))) (q (q (w 0xc3c2e485790702 0xe6c1cf8cc10622 0x2a043708017072a 0x1b425780e080db) (w 0x9a4189830f087e 0x269a036c0171526 0x11d4447866d0af2 0xc3c18a85c900da)) (q (w 0xe7c66087e91186 0x1b8400b83950736 0x29ac136406d9502 0x330418783150b92) (w 0xe7c3f4806d0dde 0x1b600b839b072a 0xe7c660830f14e9 0x184c00b83950736)))) (q (q (q (w 0x29ae23a843a84db 0x21dc57e8179175d 0x1bbc3f58475087e 0xc3c13686eb0cda) (w 0x33043f488c30626 0x5c1ca839b073e 0x1cb2036c06d0e7e 0xc3c2a385551252)) (q (w 0x269a136c06d002e 0x4dc4c745778aee 0xa6c4ff41378dc2 0xc4418a81370e5a) (w 0x230c036829f04da 0xe7c1ca839b0fd2 0xc544ff406d802e 0x9b6036874e826f))) (q (q (w 0x1baa103c20714d1 0xc3c23988770bee 0x1b439f80170626 0x2aa2036c26d0dce) (w 0xe540368baf0306 0x1b600b839f0736 0x223c136c66d1091 0xe543f488c300da)) (q (w 0x1b600b839f0736 0x41a336c4dd020d 0x124400a472d89ae 0x1d3e28783510bda) (w 0x2ab428d855b10ad 0xa6419881a90a2a 0xb7428e48498a1e 0x107c64e42dd84ee))))) (q (q (q (q (w 0x9dc3ab84410bc6 0xd401988b704f6 0x2c6421082ba9253 0xd42fa88fa931f) (w 0x16ec5aa892894d3 0x182430381fd0d62 0x12b432d4a758fe6 0x144449486250b6e)) (q (w 0x150429e855b0a26 0x29d44c1888f039a 0x9dc0d281a90a1e 0x1ec2494c19f054a) (w 0x15c3d8c7f3186a 0x29d60d4888f039a 0x21a2225c60b0895 0x26144d34a8182d6))) (q (q (w 0x91a549c381130b 0x101c5554a9980c6 0x11cc0bd4aab87f6 0x2b1e1a882f2955f) (w 0x2a7256bc5cd1151 0x52c08e8b551556 0x1dcc25780dd0886 0x5ac0bf87970f76)) (q (w 0x276c46c886d02ee 0x23f441b8277155e 0x20ec5ad47bb9176 0x12ec37e49db864a) (w 0x2abe50f8bca953b 0x23640c185f71275 0x20ea49dc8fd143e 0x2abc4364a1f864a)))) (q (q (q (w 0x2b862cb8516955f 0x287c4bf4aeb8ade 0x2bd627587a4943f 0x1eea3eec41d0fb9) (w 0x9ec35347bb9276 0xf5c5aa46a78f76 0x1074484845f0906 0x14e41ee845a87af)) (q (w 0x2c362f788fe9277 0xf742304b2f8e6a 0x2a7432b4b3587b2 0x10f43dd85fb09f6) (w 0x195e45d86a7083a 0x107432b8b2f11b1 0x195e3dd86a71176 0x195c45d846502f5))) (q (q (w 0x17962f280be8caf 0x2a353ccb1161d 0x28e254ec4b9094e 0x2d40a34a3986a2) (w 0x12240964b2f815a 0x2c4e2108b12825b 0x103c1a780630709 0x2d362ab8bf89683)) (q (w 0x2c325a7c4710a19 0x22ec32b88cb003a 0xe9418e46578f76 0xa4016814e863b) (w 0x18942f0851d0666 0x1eee26b87a4874b 0x2d52450c50f1141 0x17741c54b0d89d6)))))) (q (q (q (q (q (w 0x2df6253843c96a7 0x15d44bf85e70a35 0x2d3a5c3c475064a 0x35c21e4b4f895e) (w 0x143c5954b918842 0xa0e14188e09657 0x10f45b8856b0f75 0x2e66211849f08ca)) (q (w 0x13025d9c5ef1065 0x2e5a5e4c393073a 0xd140054b978aea 0x116c1ba834595be) (w 0x208a56fc9b1064a 0x17242a883af1576 0xf4c1d989e49797 0x2b44434bd78906))) (q (q (w 0xe3e195838e97b7 0x27925efc49f13c9 0x2e8a5f1c40707f6 0x2625d1c3970966) (w 0x266c41440998466 0xa825f3c4ad0976 0x24744874be983a6 0x13de27b883497db)) (q (w 0x1fee0da87fb050d 0x319a5f9c4bb1335 0x20aa5fac83705ca 0x3ec4084bf79462) (w 0x3825ffc9090202 0xb9440d4c0b800a 0x30560bf875a9827 0x30d440881a71701)))) (q (q (q (w 0x19c44f285e706a6 0x1eec0d3c45d08c2 0x5ac3cf81031322 0xf8c5de81770ef6) (w 0x130c3a3881b0b1a 0x21d423687c3032e 0x90c41585490b92 0x11fc0d341978ffa)) (q (w 0x13545de81031322 0x206c2c6858f07c6 0x26342e885d5079a 0x207c3e1874d0e4a) (w 0x111427b84fb105a 0x15242e4887508da 0x65c3fe82431056 0x42c5fd41978f3e))) (q (q (w 0x17ac33883db052e 0x40c22e846102c6 0x42e16f82e51036 0x243c3a886b9032d) (w 0x1e7c415846d0216 0x25da085c16b1876 0x17bc41a41978206 0x27a436e852a834f)) (q (w 0x17d427b43cd8a9e 0x135650c84f68987 0x18aa295c4f11619 0x169c522458f96ae) (w 0x199c0d346dd835a 0x13644a58bde8e8f 0x20b6232841d079e 0x10f24a5c7e513c9))))) (q (q (q (q (w 0x252c24f87bb015a 0x1ff45e789950e7e 0x293c2ab850f1472 0x1074232882d1046) (w 0x122c2f6482d8a86 0x122e05680b108ba 0x121c1eb80b70bd9 0x1074245843d087e)) (q (w 0x165c60743d78a1e 0x27944c6cb550917 0x265439f83d7158e 0x143c3fe8831179e) (w 0x208c52785570aa2 0xe023e1c5430f86 0x291655d834b17ae 0xf3c26c81bb034d))) (q (q (w 0xc941e78a45075e 0x15b20ddc5430f86 0x179424947c381f6 0x10d45aa84eb024a) (w 0x69a092c41d086e 0x4942b644359256 0x1f0c563854b086a 0x150c5e789950e7e)) (q (w 0x154441885570ffa 0x119c527850f1046 0x135c4a541258376 0xebc5e58a390377) (w 0x20a4232882d1062 0x30f2092c41d024a 0x1eec396843d16e2 0x107451c894b093e)))) (q (q (q (w 0x19941ad43af88ca 0x8dc2ef44359652 0x15b60818462886f 0x1aaa04cc3df0131) (w 0x1f4c1ac45e597ce 0x315c31f46659806 0x17962f281a68d57 0x20a427b849f1431)) (q (w 0x30522f2c5e51066 0x20a440e85e517c6 0x107422d45e583f6 0x166460747c388d2) (w 0xe7426b875e8fa7 0x24ae2c48836905b 0x268a4a5c5e516b5 0x1f5c20949a38a8e))) (q (q (w 0x107c1cb839d0bca 0x192449547d78b92 0x209c43883670daa 0xf8c4a58823105a) (w 0x11cc1a083170a42 0x1f5c4d185e5083e 0x20945d9841f0bca 0x2c54057868c8faf)) (q (w 0xf3c209468d8cce 0x17f2416c397073a 0x4ec312858d0782 0x119458a87350d1a) (w 0xf8c41b85a9105a 0x181c2e4841f0bca 0x4ee41986670a8a 0x119c1ba83731651))))))))) (q (q (q (q (q (q (q (q (w 0x199c09d86450826 0x1f5c41a84f71066 0x17241cb839d104a 0xafc36988788277) (w 0x13ac27889e48783 0xc941a283808bcb 0x14f2333c4671362 0xd2c287855f045a)) (q (w 0xf122dfc5bf0b8a 0x2b1a346c3230102 0xf9427e47d78ab6 0x15845e743e58996) (w 0xd2444044cb8a1e 0x1cd40d3482d80ca 0x6ee26e81ba90e3 0x260243cc4af133d))) (q (q (w 0xebc32c4881883a 0xebe31384f70c26 0x206c172882107f1 0x1fc408580e5053a) (w 0x184c32c8831103a 0xebc43a862709ee 0x189c20e86590376 0x282a085c4f70c26)) (q (w 0x2b418841bb81b6 0xebe3e187030fe2 0x207408586531995 0x48e0918a408217) (w 0x20cc2f78bf31069 0x107421e88290216 0x42c419841d10e2 0x20cc25b81a69043)))) (q (q (q (w 0x10744c448718216 0x129c4fa487190e2 0x2dec1a989e51257 0x1e7c2f2810108c2) (w 0x208420e81bb02da 0x3460545e590e2 0x10ec5f784929297 0x17962f2899a9303)) (q (w 0x262626b84dd13c9 0x2f8c04781431279 0x44c0ba80510eb6 0x17f439d86850182) (w 0x285c5924125824a 0x494072846107b6 0x4bc41981650f3e 0x2624410810b13ca))) (q (q (w 0x2e6443885e51052 0x42e2f28829025e 0x42c3bd81070375 0x21c42f288291312) (w 0xc6a085c41d1042 0xdb2085c10b08ca 0x292092c36f063a 0xcc456645e58112)) (q (w 0x2dc41d78af69043 0x2432438c41d08d2 0xb945bc42b5856a 0x262611885c4921b) (w 0x266e287856118b1 0xef601483bd0665 0x79c29e83771141 0xdde287857503c6))))) (q (q (q (q (w 0x17f24d1c4031531 0x6b463c49e58aae 0x76c2d38bd893eb 0x44a505c2430452) (w 0xd3c5fe46bf8d7e 0x121c5cd8c18942f 0x69422083bf0b4a 0x108406b89830a2e)) (q (w 0x32bc37583250e32 0x23ea522c50f142e 0x22e414d8a4f8be2 0x265a522c55f148a) (w 0x262429d4997884e 0x2b1e05e829105ea 0x31da586c2950cd5 0x2c5628781a5148a))) (q (q (w 0x2f14592c231052d 0x29fc5634b578392 0xf64157801506b2 0x96c287853d052e) (w 0x178c0f88013001a 0x109c05c84250842 0x16945cd8014958f 0x14641dd833316f7)) (q (w 0x2f416882770a36 0x178c0f880070a1e 0x2f621384250842 0x2f41488ac70a75) (w 0x29fc1ac40bd8a1e 0xf6450080fd002a 0x3429e853b052e 0x17b44e682b70c1e)))) (q (q (q (w 0x4c287825b017a 0x2dea53fc1f103ea 0x2f1c28d85190776 0x29fc58680d704f6) (w 0x17b415d86090c1e 0x96c28781f1017a 0x216c1658786817b 0x2c542f78c728577)) (q (w 0x9fc14d80d301ae 0x6945618519042e 0x96c28781c903fa 0xb2e05e8013000e) (w 0x18ec28c85991311 0xa5c2f681fd04f6 0x96c05680b316ae 0x14f41ec80bd0026))) (q (q (w 0x2ce28782cb0a76 0x69428c821704fd 0x26d4303801494ff 0x17bc2fa88b6958f) (w 0x2c3452d88fa961b 0x17b45638b171566 0xa6c07e80b906b2 0x29fc0fe8ce716ae)) (q (w 0x14f429d83d90166 0x3400980bd0596 0x29ea059c25b0a1e 0xe7413f81fd0852) (w 0x14641ac8bc70b32 0x2f600281a9195e 0x30944a18c6f0a2d 0x2d5c2e289a90b2a)))))) (q (q (q (q (q (w 0x14f429d804d06aa 0x2b0c12d8a17039a 0xd438642cb8a1e 0xb2e05982cb0dce) (w 0x62400b88e50fdd 0x22ac2fa88c891cb 0x239647287f69287 0x26a40e4823f1789)) (q (w 0x6a46578bc704fe 0x96c28782cb000a 0x169416881fc847f 0x2f1c1978a7f04fe) (w 0x32bc05e851b0a32 0x62c0e683110352 0x143c29d8539178a 0x310a05ec0b304b6))) (q (q (w 0x16e417a80831352 0x2b0c11f8a590c0a 0x62e05e825b0a1e 0x6a45688a170665) (w 0xe5c2d289a70a32 0x143c4e685ed0852 0x16c40c580b304b6 0x285c187423f817a)) (q (w 0x29fc28d802d178e 0x2cc12d850f034a 0xccc2ec85168597 0xadc2f68429072e) (w 0x14f40268a01052e 0x96c2878a17039a 0x2cc2c080bd0166 0xb2c11f81fd0316)))) (q (q (q (w 0xcbc2ec85a4847f 0x8fc0d4851b0a32 0xb2c0c580bd0a1e 0xc4465783588317) (w 0x16ec5ab853d009a 0x96c287818b0392 0x1fca05ec0bd0166 0x2f4472829b0bde)) (q (w 0x1fbc4ad87bc817b 0x2b84008418b802e 0xadc2f6841f16aa 0x14dc1ac804d052e) (w 0x2b8c59f81fd04b6 0x16cc05e818b0a1e 0x7340d48910847f 0x146c356830e8a6f))) (q (q (w 0x165414d85368b03 0x8fc29e81cd0b02 0x2f40c5850f0166 0x7342c08ad10a2e) (w 0x2cc287823f0a7a 0x160211fc0bd0316 0x14e40e683110352 0x62c059850f0a76)) (q (w 0x1b43824537817a 0x1604472c1a90f7b 0x29fc219851a94b3 0x18ec17a85ed034a) (w 0x1345ab82971402 0x143c52c81cd0a7a 0x2f40c580b304b6 0xa6c4bd418b8a6e))))) (q (q (q (q (w 0xc9428b8595148a 0x62c11f8a17195e 0x2cc28780bd0a6e 0x40c5f284f8817b) (w 0x29641cf839b1806 0x23744a384671576 0x285c657834b064a 0x2f422280b30a1e)) (q (w 0x155c0c3882e8317 0x6b402f829b111e 0x1b8418886e314ce 0x29640c8819f0352) (w 0x62c28780b30b02 0x155c5d289e4830f 0xa64370423f80be 0xc5c14d87f3047e))) (q (q (w 0x23043ea851b066a 0x2cc0c380090312 0x2ff20c3c18b0a1e 0x16cc2d2418b86ae) (w 0x9fc28c800b05a2 0xc3c0168ad1065e 0x16544fb44f98a1e 0x6a43f486e70e0a)) (q (w 0x278427c851b0a2e 0x23040e482cb03fa 0x2cc12d853d0a72 0x143c05e818b030e) (w 0x317430f85a489f3 0x108c0fe85ed0392 0xcbc13f800b13c2 0x6a428d8519178e)))) (q (q (q (w 0x2cc12d82cb0622 0xd2c287818b030e 0x2ce05e84f906a2 0x240c4896d16c5) (w 0x61c27c834b0166 0x2ce28780bd0316 0x23da05ec0170fdd 0xbd430841878bde)) (q (w 0xe5c15b85a10b3a 0x13e613d88028597 0x157429bc5f111e9 0x270a2c0c0b30ab6) (w 0xcbc4ab463b8846 0x160445a47d58016 0x1f522c0c0b30ab6 0x247c3c947d58352))) (q (q (w 0xc1c0bb87b7057e 0xdb436f86c702d6 0x2054452824300be 0xc5c1de85f110d2) (w 0xf1403e875c8dbf 0x2b3c5fc83e30486 0x200e20380a6878b 0xdbc1f683c50eb1)) (q (w 0x5bc3d443c59372 0x200c1e2876110b2 0x1cec39c89e313aa 0x12f43e581110bfa) (w 0x7f4335822f0252 0x9dc13d8967186a 0x1b7c28e8191034a 0x167403882df056e))))))) (q (q (q (q (q (q (w 0x109400a82970bda 0x18ec3ea87e901fa 0x157c2a1825b0a1e 0x156c05e85610aba) (w 0xd5c0598533066a 0x21620b7c58106a2 0x2b541b7422f82fe 0x8be11783ed1372)) (q (w 0x8be117817f10d1 0x17b21b7c0d90061 0x3f421282970596 0x14743f6836f0fd2) (w 0xc5c4f181dd0322 0x90c2fe823f0e76 0x1dbc3ac875d147e 0x143c039822f0ec2))) (q (q (w 0x15742af854304b6 0x14cc1ab83350ac2 0x8be059855b017a 0x184417a81a51905) (w 0x19ac14b85ed023e 0x143c07e842501a6 0x2cc2ad80bd04b6 0xdbe2f7886a823f)) (q (w 0x1f41cb8c351225 0xf1456d8912878b 0x9fc28e82d5077e 0xc440d4832f01b2) (w 0x143c117807d023e 0x14cc2ad80bd04b6 0x47e1cb83570166 0x1574117c5f118e5)))) (q (q (q (w 0x16040b7811f0166 0xf1642b851c823f 0x19521f6c0a302d1 0x2c21185ed0c16) (w 0x15742ad825b0a1e 0x5bc08f83510166 0x1d3c27c851c8cd7 0x19ac3f48333084a)) (q (w 0x2cc2af825b0a1e 0x13e608f858106ae 0x8ba335c0d3045d 0x19ac18886df81b2) (w 0x13e4288885704fe 0x2f42ae825b023e 0x5bc1ab80b30ab6 0x664367831c823f))) (q (q (w 0x2d34567801b0406 0x1b1c4f189d5060e 0x8fc2fe873b0e72 0xa5c42d82df0486) (w 0x5be12d826901fa 0x1f540ccc5ef1171 0xf9c365867708fe 0x2754567831d07d2)) (q (w 0x143c11f85fd0e72 0x5bc188801910e6 0x47c4048899116e 0xd5c1a880c30b02) (w 0x157c2a18281088a 0x156c05e85610aba 0x47e0598533066a 0x6c18e80e90da1))))) (q (q (q (q (w 0x241c4ea8b4d159e 0x1cec397873913c6 0x3a6121823f0bfa 0x22ac439833510b6) (w 0x150c4048899116e 0x2cc2b0855d0abe 0xef40e1416f823e 0x215c11a851d00ea)) (q (w 0x9fc11782d913de 0x2f418881a90dbe 0xd641e883db0726 0xb641e241c3809a) (w 0x157408843c584ee 0x3e41f3c5f107a3 0x96c28782930386 0x14bc2b0855d0abe))) (q (q (w 0x47c059855b0a66 0xf1413f41c382de 0xe4c199822f01a6 0x11fe003800d06b2) (w 0x83410c809f0edd 0x21a43db87b102fe 0x2cc299855d1502 0x47426d815c89f3)) (q (w 0x10c2f884f88a5f 0x8bc06c83110092 0x157408f816f08fe 0x2f4287825b0abe) (w 0x226a024c0b30ab6 0x13e640588c7047e 0x184454088890f6d 0xadc27c80350be2)))) (q (q (q (w 0xccc1cb84290bda 0x364024851d062e 0x8bc0e18297066a 0x14cc08f816f08fe) (w 0x157c2ad855d0ac2 0x126287825b0166 0xb5461a85f10221 0x1574117804904fe)) (q (w 0xa5c0b7855b017a 0x96c05985330386 0x69461a83e68093 0x5bc0e182970092) (w 0x156c05e853304b6 0x14dc45a40498166 0x2cc2ae855b0092 0x13407c83108093))) (q (q (w 0x6a40d28c35052e 0x740c3411f84b6 0x156c2ae88f50092 0x2cc2ad88c50166) (w 0x1e74545881882df 0x1b1c48e83070486 0x15c2fe873b0e5e 0x7b416f82f505f2)) (q (w 0x17f45af872e830f 0xcd42ae85430222 0x2cc299829701ca 0x4ac0b041c384b6) (w 0x3e41888331078a 0xe4c1ce83db0386 0xa5c22c804d06b2 0x96c28781f5030e)))))) (q (q (q (q (q (w 0x15842ae855f0a86 0x156c05e85330092 0x4ae15f816f0166 0x212418880f90385) (w 0x9e402683590726 0x15742af825b052e 0x4ac4d485330092 0x61e059855b017a)) (q (w 0x17c183836b06d9 0x70e3998815114a 0xc5c0e1824319f1 0x7f40d282170a3a) (w 0x27bc0c382df055e 0x150c28782bf0256 0xcd42b0855d0abe 0x5bc059855b017a))) (q (q (w 0x61e2f788168257 0x90c40a81c3803a 0x12405985610aba 0x21c11242af82de) (w 0x1cbc483826e856f 0x9be05985430bfa 0x3a65428ba901d1 0x9fc0c8810f03b9)) (q (w 0x1ccc22680e901ba 0x70c137829705be 0x1cec39789e3120e 0x150c12d801d0bfa) (w 0x14cc19a85610abe 0x5bc024842b0166 0xf42074c2af0256 0x156c05e8533023e)))) (q (q (q (w 0x374638410f8166 0x3a408781c384fe 0x1242ae825b0256 0x5dc06840e98166) (w 0x87c0de80010072 0x163434786790ba2 0xc7428e86cb0da2 0x2fe456781910036)) (q (w 0x278c4ea87251426 0x1cec39c87370d0a 0x90c02f83170bfa 0x202c463889b09f2) (w 0x143c290828101d2 0x15742af854304d2 0x12421583350ac2 0xdba000c16f0166))) (q (q (w 0x157400088690b5e 0x6024842b0166 0x145424383bf0015 0x47c09440399042) (w 0xb2c220851d0972 0xa5c3a784910656 0xc4407e8b19131e 0x107454785ed0072)) (q (w 0x124000835706a2 0x2f412d850f0a66 0x4a2000c0b30ab6 0x12dc25c861109e6) (w 0x124420e832b0882 0x167c25d87ca8073 0x1ac4308812905b6 0x541ee84ef09e2))))) (q (q (q (q (w 0x118c24884650072 0x3f458c898f147a 0x4059855d0ab6 0x143c12d841d0bda) (w 0x1263f487048073 0x9fc30e83bf10ad 0x34641081a90a2a 0xa5c1ee86391311)) (q (w 0x4140e684630a82 0x34606f80d081d3 0x34402480d70071 0x143c20e85ed01d2) (w 0x4059855b04b6 0x69416b827e8073 0x1ac40e48b248093 0x156c05e825b03fa))) (q (q (w 0x1d4a068c0010166 0x21a2074c17f02ee 0x142405480e906de 0x5fc3b6410f8cba) (w 0x298c3ae411f90ce 0x275408f80e910b2 0x3a443441298e72 0x142c05481290bfa)) (q (w 0xc5c32e810f1722 0x82410a80710a3a 0x12413f821705aa 0x96c4c780d1034a) (w 0x15742ad855f0a86 0x3400380b30ac2 0x52087c50f01ae 0x16ec32a86070e52)))) (q (q (q (w 0x150405e81fd02e2 0x15740878001052a 0x260c15980b30ab6 0x27a094c2770a1e) (w 0x1c40948209042a 0xa542a08099000e 0x5a400680010a1e 0x157c2b0810f01f2)) (q (w 0x141415b41298166 0x110423d84ab095e 0x9fc28981a50e4e 0x156c12d81690252) (w 0x3e421080390aba 0x342b0810f00e2 0x35c00380b30abe 0x21c1128168821f))) (q (q (w 0x4a63068170810f 0x1e8c0e680ff1111 0x27c428a816500da 0x7b40d2827f042e) (w 0x219c087825b0a1e 0x1712095c0b30ab6 0x4320b2c611073a 0x7342a081650c16)) (q (w 0x85c16e8515061e 0x7c40d2827f05aa 0x2f412d850f03da 0x43c00080b30ab6) (w 0x15742ad8654821b 0x156c05e81290166 0x96c2f680010166 0x239413f41298a1e)))))))) (q (q (q (q (q (q (w 0x14c40e686b10566 0x2cc2ad810d0252 0x96c2f6810f0002 0x12dc22041298a1e) (w 0x7f42dd8b551186 0x1824024801d0d62 0x156c05e81290c0e 0x17b401c80010166)) (q (w 0x1faa094c50f04b6 0x1ac40fe87290b76 0x181c30480491252 0x156c05e825b0a1e) (w 0x157401c88c70002 0x21243d841658166 0x18440b583970f6e 0x1ac40fe85310b72))) (q (q (w 0x15742ad8001017a 0x7343d8416f8166 0x9fc0d483d1111e 0x594086816f0566) (w 0x2cc2ae812910d2 0x143c12d85ed021e 0x1f543948398821b 0x107c05e82770caa)) (q (w 0x59625b86248253 0x5be2f786c91191 0x241c0b78acb10b9 0x1ea20b7c5fd0e5e) (w 0x1e743d187b50556 0x17f439d89e302de 0x3fc00883d102ca 0x6a428886570626)))) (q (q (q (w 0x16ec094827f0322 0x1ac406881fd0b72 0x157c2a1825b0a1e 0x156c05e85610aba) (w 0xe421580010166 0x43420f85e3021e 0x6f62f787b88253 0xdba104c7ad003a)) (q (w 0x8240b5821590de 0x87e05983d10072 0x29d413f82cf18e1 0x21a4059855d04b6) (w 0x4a408780b30aba 0x9be0bb8794844b 0x7413f82cf0bde 0x202c38088c48557))) (q (q (w 0xa5c0d6836f0556 0x14420f83930faa 0x15840d483c30062 0x17f439d89e30072) (w 0x96c1bd83130a2a 0x156c05e810d021e 0x2cc2a1832b0a1e 0x4d409989c8855f)) (q (w 0x1dfc18981130a2a 0x3014459837b01ca 0x7d410f85c5186a 0x156c05e825b03e2) (w 0x15040868393021e 0x216402f80010a1e 0x2cc2b088010abe 0x7b409585c48267))))) (q (q (q (q (w 0x1a143a181330252 0x21ac573873b0e62 0x157c437885910ce 0xe4c01c80b30ab6) (w 0x4ae000850f0a82 0x87a099c1a516ed 0x15042e282f506f6 0x156c05e825b039a)) (q (w 0x7d41c980010166 0x143c19581330252 0xade12185d0826b 0xa5409582ab0b8d) (w 0x89461a82cf055e 0xc4c0d4821f04fe 0x96c0868129026a 0xe4059855b017a))) (q (q (w 0x143c1958133021e 0xdec13c837e821b 0x7d42e2860d05ea 0xfb2095c0bd04b6) (w 0x9ec28e83b50786 0x266407f803f008a 0x1504095817101a2 0x37c06e8395039a)) (q (w 0x2cc2ad80bd021a 0xe5c1c9810f0002 0x436287832b0266 0x2622095c21510d1) (w 0x1952099c0110896 0x18ac09ac8cb003a 0x5c62fe872f123a 0x96c49489a90385)))) (q (q (q (w 0xe446380bd0002 0x1954059855d0ab6 0x4ac09985b702e2 0x150c12d82df0462) (w 0x15042d3810d0ab6 0xe4000850f039a 0x822095c0b30aba 0x15c09a817105d2)) (q (w 0x5ac3ba41338b4e 0x150c099413582ee 0x428785410ab6 0xdec059855d0072) (w 0x4ce12d81cd0256 0x21bc3d1816f10d9 0xe42a1813310d2 0x4ac1bd80b30aba))) (q (q (w 0x112c008403984b6 0x150401c812b8b6e 0x96c0868001039a 0xb4409440398a1e) (w 0x1454424827f0b3e 0xe43de80df0352 0x156c12d850f021a 0xe608780b30aba)) (q (w 0x342086c5f11169 0x2972087c2cf05aa 0x17bc45341298072 0x5be2f888088267) (w 0x17c3d481031135 0x1a14072811302d6 0x1ef20b8c5fd0e76 0x294a0e1c0d301b2)))))) (q (w 0x9fc05f81a50bc6 0x2f412d810f0232 0x22da05fc0b30ab6 0x2fc1e84209845e) (w 0x157409480390412 0xbf8166 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127006949171381),(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1335409),(14,139102516093015),(23,8707908162161353261224),(25,139103724535895),(26,16979255381),(27,262462633281657466569179332624),(28,127007888695477),(29,8486511172590022500448),(35,1035923583082487951),(36,1139510223473844372),(43,136350046027841),(44,1860056470931382327),(45,1117002668415320073),(46,500950148459655933251004264184224936173585),(54,80273342496881),(57,109962438246537),(58,131953274978448),(63,1148557009844371552),(65,117661972979867),(66,1085487370991116421),(67,4868293349594306856940751627026564),(76,131402243891334),(77,9371765736939972976680),(85,8191340761509711290518),(89,127558852468917),(93,1491011),(94,1966243),(95,76170849855741939497992339),(97,7181353014),(99,1139537711398051893),(103,9187550532427432140998),(104,8523233532201965813910),(116,10470162497),(119,572023680109625406),(121,1121523314298577031),(122,95044101707488124106487779339273394569988446848663593),(123,123154966773825),(131,999917878962176135),(132,963857191810539654),(133,968391029953650740),(134,131955623403632),(135,8523247043000847802518),(136,16644292728),(139,1080973873006977129),(143,16107307120),(144,1148555357825917087),(145,7932942222692631871635),(146,812186592599899355134134648836),(148,1135034111972778105),(149,631421661876679606973020651655),(150,995397782834733202),(152,140204444541135),(153,138551887863880),(154,10604478529),(155,616563962335932522424542740612),(157,66196400173633820154298420),(160,8117549295912521187534),(161,8154397711225463095432),(162,1121523314164293729),(168,557121078272726585324201902213),(178,9335178530960543686844),(179,86871888756833),(180,1294480),(183,116559507824680),(184,4056935052426126804909797002256404),(189,17047486590),(190,77078171666487937311948990),(194,2576128490155799620174094440783916),(195,138549740380200),(197,8560329705974398378119),(198,8302025743298309906577),(202,62871522110316105373458572),(203,8302034750498370150559),(204,138552693170260),(211,138550545686580),(213,810742502202318980),(220,76774980719650129266786446),(221,7859123709654858776628),(222,138549069291550),(223,954878033323925636),(225,1080963426908545158),(231,819750800968704134),(232,1035923583082487942),(234,936857034120347781),(240,115461566394155387459608638),(245,756683909819277361),(247,549710363957796167558068674705),(249,1013428127954018461),(251,1040433780048076967),(252,9187491980683735875782),(253,12080390196),(254,102266259734690),(258,8117549295912655429838),(259,124257968726189),(261,1148538315798208669),(263,779213455781740692),(264,8707908162161353228429),(270,628946386297930151885490462885),(276,111225344864159681416273961),(277,2150098843603716459575852614696964),(285,15089945617330784911409),(287,544975691784421417),(288,8560262142083443753095),(291,7674561686727914750087),(292,7932757550916841644097),(299,1080987069898621072),(300,38387564205347329960124464),(304,990912329042010260),(307,837769598330101906),(309,1540300898059345975),(310,657599221734514775),(311,138548935098433),(314,1135044010395533424),(318,1013431976379195590),(321,93701049215042998831079465),(337,75264155657681749908463764),(342,1878035133500973082),(344,75264155684704446714396840),(346,860284847150874779),(347,111225344864161882050142249),(348,100067639189659),(349,954848891298807869),(352,14905446628856040955950),(353,7379269648765816537155),(354,6198808639032118452264),(356,9187518998432269648040),(361,1139514621251829917),(369,423386198091161631),(377,1085495069048955078),(378,1148522920622260386),(379,1148522919883980959),(381,314470925933248783541657018376),(385,8302025743848468373649),(388,170432825581599),(389,262470492295739760873408970758),(390,136905171460294),(391,887298196832829572),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(397,15033860148),(399,1076480171736342663),(404,127007083274373),(409,954875284611965060),(411,65894058146376852752597022),(414,9335137987568781041812),(416,990912329042010308),(417,1085495069048594558),(418,8043748802220925706402),(428,963883583378350214),(429,1035941177416278150),(430,8486479664990051819654),(431,1035945575865442438),(433,124809201172684),(434,1080990367828746281),(439,16912425024),(440,1135044003617439840),(442,1139531116745236676),(443,1121523314298527881),(445,8523251546600273862791),(454,14093884491596093202487),(455,1013428677710028948),(456,15053020595190753755202),(458,923326993851793540),(461,932334193106534532),(463,986377388634980484),(464,119860593524899),(466,5132034003921157733884552184889501),(468,70125667467947571225632933),(469,4462655056205404788154478449705044),(470,111225344864159681416372293),(471,75263823593770421912248452),(478,116561655931021),(480,544757999226942761566487453757),(483,131951865233473),(484,626473225859519980254772060317),(485,1080990367828877417),(486,279807698139001512914401435686),(487,120960709206217),(491,571994494808431418821982707844),(498,12987079838376689000521),(503,1860043276791914551),(504,138549739823144),(508,1720444884026400823),(514,170434436251703),(524,623994323909315716578583052420),(525,1035937876733272169),(534,9150598491985956544632),(538,631418941461512557183219908808),(539,8892402629997261094961),(547,111225344864155832655675433),(548,12101532530700077006889),(551,38386973832966430800666646),(552,8191327264457945768071),(553,9408884439714182652111),(554,16911958069),(576,626469296850763880140341936284),(581,132506654974148),(582,8892253978219175354504),(583,38387564205347329960124424),(586,76171218578922891496816712),(589,2150173130585465956269840052797468),(590,3837386685926659776553),(607,1135030266232471708),(609,136901277950004),(613,127008022798471),(614,569517707998579934007720591494),(618,136903426211892),(620,1085485721992159433),(635,136901278269492),(661,1004420928699408543),(662,628946084066479763374172848263),(663,8302021208909404094606),(666,1121523314164293758),(684,1040455772629491847),(693,810733704968315012),(694,8191322758108935544991),(699,76171514195258514437865641),(701,8744644003431160627348),(706,8302034753247350694033),(707,71939646596776408078729384),(708,124826276857169123924959305),(709,1720444884026400827),(711,4685968447862754230310),(712,8781695141208057634967),(713,37480722203628425615786028),(722,1135039063399170220),(725,111225344837137533896097839),(726,115461677083684206663426110),(727,1139528361589768256),(735,9372026984761090752713),(736,1144046262788341934),(737,131957436235919),(738,1144046262788145326),(741,65894242622850078675615876),(742,463918595274367017),(745,1139529467276009619),(754,7674638255618497020039),(776,1144052860663316666),(780,11275083816),(781,75264487748621820547678374),(785,10604380225),(788,1085494517682479270),(791,4685936918815998222391),(792,127007083274375),(794,138555311251631),(797,1139534965237276850),(811,139649050722388),(815,1463706163987136516),(816,138550679355445),(817,1787965337157812228),(818,9408924972110023606472),(819,626467785619688874760287625378),(820,1842008532686258180),(822,8302007728900404797575),(823,126454307012705),(824,68009604521225754697244822),(825,1013428127752904905),(826,1860056469454905382),(830,7748333607848509722282904150597726),(831,3449113),(833,8560307184677793996933),(834,3547417),(836,954873077802803209),(837,1071984270166614182),(838,71334740861516989435453573),(840,130857387614409),(842,100066027905078),(843,3449129),(844,3481897),(846,8892168410377017901201),(847,1116972980930379861),(848,12101960436988187844616),(849,1139514613868953628),(850,1819512527466643500),(851,70126220951332925597876375),(852,9335119974269850337366),(853,631424986754742959875395149978),(854,1044959372659425413),(855,2548009),(857,231451358846998),(860,3547447),(861,14942340130748496445506),(863,10331077493571463594004),(867,3547457),(870,3252549),(873,8117526762517462917253),(876,3023177),(877,3481929),(878,127558851878951),(880,756685010740740136),(881,900800198816596040),(882,14610298737421724516418),(883,954843394345042004),(884,80273342496832),(885,1134987379439861884),(886,1143994578694602878),(887,9335034403677772824780),(888,12581147876616525348872),(889,8191286718314182787217),(890,544992735825420343),(891,3449175),(892,8301967182756440096913),(893,423386197419933718),(894,139648446742625),(895,4503229787095005882048728666259588),(897,1121518367436087431),(899,136351522136116),(901,1724931989905834064),(902,963850593599782998),(903,1337629569448730662),(904,3449191),(905,4058752127205888016406),(908,127007888842916),(909,170428463505427),(910,819735405523927094),(914,3481969),(917,1824004582758588422),(918,8302021240249378291847),(922,9335065929974743187604),(926,1008886589873487968),(927,810728206269186100),(930,4169450589554852831249),(931,117659824758836),(932,68009752131199995640766599),(938,1062966623538061476),(939,9335169515514951745656),(943,75264118773201901591314632),(949,99136086636478846428848196),(960,626473225859556014000868442271),(961,7932987261437885997188),(967,8302025743298780012703),(972,4848070369274782622717381442863238),(978,999919528296767638),(979,711649014467035166),(984,614073574520292050723610329208),(985,138555109081141),(989,1013430327178879126),(990,131951194325124),(992,1139534415213011092),(993,1121518367436087494),(994,990909030104375444),(996,4685909891719199383574),(997,76473708756679523212951740),(998,8744680027829260558468),(999,76775645027646455489872070),(1000,1085491219550249096),(1001,132506654900397),(1002,9335070434673412186245),(1003,132506655056079),(1005,71637415074307212777652360),(1006,1121514519011033236),(1007,572010484829003831),(1009,9335052420825128099997),(1010,68010121106633660036661453),(1011,8117526762517597233299),(1013,1117012568181407864),(1014,138554573168781),(1016,1121518367436087446),(1018,8486475169636828758163),(1020,968356937307963422),(1021,38387564200847577012576278),(1025,8301958167859664371848),(1026,16643981409),(1032,67103352950414751847989380),(1046,7859249837935705792647),(1053,8560239617486827618436),(1054,1148541615004549255),(1061,572008835561562167),(1066,954843394345042041),(1067,1135039063399170237),(1074,1139528367697477686),(1079,139102583201856),(1080,9187478468785342161058),(1082,8855473082259450224692),(1083,9335065929974743187652),(1084,1013428677709635717),(1086,210022760964158),(1087,1441249191900201020),(1088,972895731307413637),(1089,227059285286982),(1090,98967322140813),(1091,118211795820692),(1092,9408663734191356371094),(1093,99136086640987943144554504),(1095,1116972980930379896),(1097,64079746868077093224218708),(1098,981901280825409620),(1099,1130522268155822230),(1104,136904701411492),(1112,1139533859148005463),(1113,77075699505508196780597405),(1120,127558852591779),(1121,981902380337037398),(1128,11806425149670295044137),(1133,4685981958111276752969),(1139,572008833883758614),(1141,13577312605488242360365),(1143,1035941177416278159),(1145,8302034751047588880529),(1152,1540287703718486089),(1153,1720444882952577055),(1154,631422264494694302494345109649),(1155,3383639),(1156,69823657410009289765077124),(1157,3383607),(1158,38387564205356125113475110),(1159,1720444884228038718),(1160,1135043455338201220),(1161,66498963570875804693971084),(1162,16912769145),(1163,16912228405),(1164,1130524467246309524),(1165,38387564200843729393082399),(1166,3383679),(1168,572008835561537558),(1169,69824827285535),(1170,1013428127551529110),(1171,7969952822025367494789),(1173,75566055066688480936714397),(1174,139104931807296),(1175,136897519943744),(1176,977347095474798656),(1177,140204443664448),(1178,136897654390848),(1179,8302034753247350726801),(1180,111225640025578959729721392),(1181,574474002033400409435856822470),(1182,8302025743299115614367),(1183,12214607926),(1184,15032909853),(1185,138552828133462),(1186,8560329705974398525606),(1188,9187491976835109216406),(1189,98966516703367),(1190,8191327264457543114887),(1191,959367336615452819),(1192,15839592611),(1193,9334908288592877338778),(1194,7969952819276588228756),(1196,139104395755683),(1197,132505446981795),(1198,13614165527149926465544),(1199,1035942826683719814),(1200,9335025395928627650708),(1201,7674638263315883761806),(1202,8560262140434176327816),(1204,8301958157414907936913),(1205,4401810305995681375456423547379846),(1207,3383655),(1208,9335052421375286984858),(1209,8892267487367984693388),(1210,15033876534),(1211,1013431976379195542),(1212,990910679572709509),(1213,1116972980930379901),(1214,1540287703248609299),(1215,972894631594893460),(1216,340319257460493890709275695937201821098118),(1217,1126024165952250003),(1218,9298240004618700071108),(1219,72544109484064626829803720),(1220,1144046262788145343),(1221,14905541226988472623148),(1222,8892371094902989766861),(1224,8302034751047790600349),(1225,1044959372659728548),(1226,1044962121438535813),(1227,1017933924859789459),(1228,1144046262788145329),(1229,139103724478633),(1230,9408852908469007302810),(1231,990910679572783237),(1232,3449161),(1233,7564070381166923972743),(1234,999908529354784903),(1235,9298240004618700030148),(1236,1139514621721690274),(1237,140204443435061),(1238,227054990057510),(1239,76171182117836391251017861),(1240,1139528917520589001),(1241,1139531116677685405),(1242,1139538264241840329),(1243,1139538264241840292),(1245,76774980719648479999344782),(1246,1126024165750956215),(1247,3514711),(1248,2810167),(1250,572010482681298975),(1251,3210048754887929675798),(1253,108203546837467972772749385),(1254,1148555905367113890),(1255,138552693194805),(1256,10920940906132697063462),(1257,170982581846078),(1258,3514697),(1259,10957834394281592782856),(1260,1139534415614607388),(1261,574472188423296540110103052420),(1262,14227873876),(1263,549700692219197857197899096214),(1264,1017933926738911410),(1265,3547433),(1266,206716306792489),(1267,1139538264241578148),(1268,12101573072442572193833),(1269,8523395679382683246727),(1270,99135754595085519187116073),(1271,851279847053607069),(1273,1148556460155699312),(1274,1044962122310475815),(1276,1720444884026351671),(1277,116560446799925),(1278,1396185707164516383),(1279,75264155684695099590377606),(1280,1144046262788087982),(1281,8117553784115361456276),(1282,10603995200),(1283,1278049),(1284,80273342496865),(1285,500944830229261687292675226320011211907080),(1286,16107044961),(1287,16912449633),(1288,616563963369035775440288284806),(1289,10920981438529343397926),(1290,8191322758109539254407),(1292,116560313163828),(1293,314470925933311835585707646984),(1294,99136086640974748803276808),(1295,574469468081893935421320233092),(1296,1148531716178305178),(1297,1148541614467752086),(1298,65894242622850079749456006),(1299,139654889193557),(1300,972895731307806868),(1301,7674638264415529607304),(1302,1720444884228038750),(1303,3137895),(1304,136904701427878),(1305,117658348609669),(1306,8117414164280441471121),(1307,1139534415213011140),(1308,8523409190731657134287),(1309,1013430327178879174),(1310,972895730301067411),(1311,109960826789897),(1312,7932901679850289528979),(1313,98966650232884),(1315,71937838568131166416920721),(1316,6936754980772325261457),(1317,15200626083974682902576),(1318,1261055728110698504),(1319,138555109113941),(1320,544992735355519031),(1322,1080961229026295973),(1323,626464157218722869561510830228),(1324,594281344893407867997734977670),(1325,138552693194873),(1326,16913170553),(1327,8855473099851636269140),(1328,1044962122310688903),(1329,12101573076290862874641),(1330,75264192600716641195188359),(1332,136347495620693),(1333,9187469457737461080260),(1334,1540287703248609302),(1335,549700692145365843257385468049),(1336,139103321391168),(1337,70126220906302428157116551),(1339,111225861386506744800010288),(1340,1080943079768596521),(1342,8302007727800893079709),(1343,8560307163234766790804),(1344,16643981343),(1345,1080943079701487657),(1347,68010121088617062100770900),(1348,138004548583588),(1350,968373436358566035),(1351,7859209291242790887558),(1352,846776247694557221),(1353,623994323909315718777404965060),(1354,8191210140077483237511),(1355,1139534415213011077),(1356,7674750845609181282439),(1357,14093884489946423025695),(1358,995412629462950021),(1359,65289669037080275546341511),(1360,8117540287063797440669),(1361,9335025395928627847325),(1362,9335025395928628043977),(1363,8117540287063797440645),(1364,119860593524800),(1365,9371959419221404950654),(1366,9150431836806961201300),(1367,139654687866933),(1368,6383334645262242160775),(1370,990910679572709523),(1371,1139547609955811424),(1372,990910679573217301),(1373,1040453574143418569),(1374,1139542110049312935),(1375,1148549311787319474),(1376,1004420922859847710),(1377,1139538264241643693),(1378,53803619178460360269627444),(1380,8781695141208057897161),(1382,990910129817288852),(1384,108312969494662),(1385,5152348606011160997635430507004072),(1387,76774168810668620150923305),(1388,8117535783463230546077),(1390,8892262985418564313228),(1391,626464763231352861892646871202),(1394,1148548762098712766),(1395,206716307120201),(1396,227053312335894),(1397,1121528813534683332),(1398,999917878961037335),(1399,8892402627796626940069),(1400,9150670547930928717944),(1401,138552827387990),(1402,986407080079646870),(1403,1121517267924459668),(1404,1139543212446990500),(1405,8523368657784918950023),(1406,959366236432547868),(1407,8892267488467496321164),(1408,4685765761687045406742),(1409,999917878961578119),(1410,968391031363379333),(1411,8560262140434175893637),(1412,70125667467947571359654023),(1413,70125667463443971732283528),(1414,16644735101),(1415,70126220951332925597876358),(1416,8560262142083443769477),(1417,972894630655205523),(1419,1144052860663341242),(1421,8117490733720443977873),(1422,8892267488468435869836),(1423,950362887616233620),(1424,1144046262788169902),(1425,170428664832031),(1427,936845489248256133),(1428,1148538315999994054),(1429,1121527164670107774),(1430,9408961004756541432034),(1431,846763051743076492),(1432,7342560826347343609896),(1433,569517707998579934010404946054),(1434,1076479072627450006),(1435,11474446833129337110590),(1436,127558852092039),(1437,1013429776952729733),(1438,990912328840544404),(1439,1085495068713197741),(1440,72846340961473637003698311),(1441,9187550532977523703905),(1442,132506990731428),(1443,1013429776953188487),(1444,136905037242564),(1445,911199133069215622283706105925),(1446,10921017467326362361892),(1447,8302034749398523125917),(1448,972895731307823254),(1449,72846525433426220399755400),(1450,119861063303365),(1451,8560329682332415287446),(1452,136905171460193),(1453,1013430876733325513),(1454,38387564200843729929895953),(1455,227054990180374),(1456,31435871731116695655464968),(1458,188031454339094),(1459,188022327394359),(1460,137454457340082),(1461,1022438075987951764),(1462,1080990362527146057),(1463,72846340893922941463986312),(1464,990910679573217413),(1465,1396185707835744278),(1466,227054990114871),(1468,4685981958661636341798),(1470,8080646798916378140820),(1471,136353669611573),(1473,76171182140351089174880404),(1474,631418941572030871145016451222),(1475,1121513418693836948),(1476,31435281372250444273213448),(1477,1945624865596563518),(1478,3800421132488084480022),(1479,1130507972356915350),(1480,990910679572979859),(1481,70126220906302428560302276),(1482,8117540287063193264261),(1483,9187451443338817380550),(1485,1085494518957596873),(1486,9408884439714182586569),(1487,8301967182757513912470),(1488,972895731106570390),(1489,68009641230048174714011781),(1491,972894630990479507),(1493,1396185709312221239),(1494,70126220906306276448305288),(1495,1008926177124515936),(1496,9335178530960543547549),(1498,111225344864159680946511889),(1499,1121520014354006068),(1500,1121495824292298792),(1501,9335174015816043831444),(1503,972894631594926228),(1504,1400689310483095607),(1505,10604478481),(1506,1071984270166646959),(1507,8560307180278673342613),(1508,1135030266232430748),(1510,8560329705974398238855),(1511,8560329705974398263431),(1512,77078245444448234050519202),(1513,8264965591174996852832),(1514,8117526774614708363397),(1517,968391031363133587),(1518,140203907670182),(1520,1071984270166999175),(1521,8302016732799110881332),(1524,12215287849),(1525,1071984270166999111),(1526,1860056472676524094),(1528,132504910110884),(1530,76775976834818505972375604),(1531,9187370360400763469876),(1532,10920940906132697063460),(1535,69823657410009289765150852),(1536,89464532510089730620424200),(1537,140203907670214),(1539,1139543210366369956),(1540,8302030215556687446044),(1542,108202919607636518030991401),(1543,132506990731460),(1544,1396163717401862163),(1545,6715425560586554433588),(1546,98965710708788),(1547,981897982156128310),(1548,1135026966690889852),(1549,9298172442926567202940),(1551,1035947774888738918),(1552,132506319167657),(1553,981897982156013608),(1555,59243416400319521383055493),(1558,1540278906215915527),(1559,127006747828393),(1560,6494042131301458346120),(1561,626464157218677831915835392145),(1562,860288145685758111),(1564,981897982155915292),(1565,98966516015156),(1568,999886538518151231),(1571,1720444884227702831),(1573,8302039248048468779060),(1574,9150409306713055330424),(1576,76775645027646455489609894),(1580,1139538264241578153),(1583,815249950523097250),(1584,9150598490336890331256),(1585,9150598493085333971064),(1586,1117025213839540344),(1588,111225861422538290866479152),(1592,136349911810113),(1593,16644276344),(1598,138550679609398),(1599,138553498271829),(1600,1013431426018943123),(1603,596757225156504618829234905250),(1604,574473699433001609407595872390),(1605,631424986754742959875395149974),(1606,74959267587872811111186552),(1608,9297983259302731743356),(1609,4685981958111478079561),(1610,139648580960353),(1611,6752310067929776644246),(1613,8560226109437797523465),(1615,8818584112558756847766),(1616,136354475212865),(1617,314470925933311835586848497672),(1618,123156577132584),(1623,1044959371854258309),(1626,631419546256495266526410383522),(1629,1044962119425335471),(1630,572010484828979255),(1633,10330568534580795875348),(1634,16643694656),(1635,123155772080193),(1636,810742502202318983),(1637,123157382438964),(1638,8707908162161353302184),(1639,67102135271651103913197710),(1640,8744603462786566275220),(1643,70126220951324128565051463),(1646,4848070369274782622717381442863237),(1647,8523220018653901873302),(1651,1148545463831945391),(1652,1139523419156750481),(1654,5152326322788001017932495130575007),(1655,139648446742593),(1656,126458870415425),(1659,123157516656694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef40e687b10221 0x15742ad81a9034a 0x43c63941118166 0x96c05f811104fe) (w 0x2fe059855d0252 0x31cc4f785b90ca9 0x143c13f82950a82 0x156c00080bd04b6)) (q (w 0x2fc059855d0252 0x6a46268056821f 0x4a443480bf021e 0x147205fc0b30aba) (w 0x1744050858d077a 0x70c2d3803f008a 0xf8c0c887930a82 0x2fe40bb876f035a))) (q (q (w 0x1c9402e89d11416 0x44c34086990db6 0x23d4121850f01ca 0x304452881500be) (w 0x2941998206821f 0x1714590807b0726 0x2242a088890f62 0x337c06c81c3039a)) (q (w 0x5dc3b787b70f26 0x2fc087817f02d6 0x96c287812910d2 0x15742ad855f0a86) (w 0xe400080b30ac2 0x167c1c983a4817f 0x22243d884b50b8a 0x5ac0c187b711aa)))) (q (q (q (w 0x96c14b823105b2 0x70c08881cd0a82 0x1edc3c98a8d01b2 0x4287816b02ee) (w 0xd446388690ab6 0xe42ae88b7017e 0x442087c0b30abe 0x182413f85ed084a)) (q (w 0x43c02480d105a2 0xd4463825b0a1e 0x157405f8039116e 0x40c02b410f8166) (w 0x21a401a88c7021e 0xe4059855d116e 0x254c0fe410f817e 0xa4c093851d0b3e))) (q (q (w 0x26a413f81c3005a 0x1f5414a85410b76 0x41408187bd0352 0x2f412d850f0c76) (w 0x2fc00080b30ab6 0x44c01a8688805b 0x1cec34280e502e2 0xb6454841118bfa)) (q (w 0x226c3c48243169a 0x30401a80c9118a 0xb6425a83aa8193 0x1eac3c388ad01fe) (w 0x5ac0bb81830ec6 0x32444c88b500ba 0x278c12d81110182 0x1c9439c89d50e76))))) (q (q (q (q (w 0x202a02ec5fd0e6e 0x174064c809006a 0x150c016805d90de 0x15842ae855b0abe) (w 0x43c05f80390166 0xb407e805c805b 0x15742ad855f0a86 0x2fc01c80b30ac2)) (q (w 0x33b42a0402d821e 0x6b466f8889096a 0x1eac3c388ad07c6 0x5dc0c18a0b1426) (w 0x22d402f824302d6 0x96c23c85f11132 0x1cdc392873b13c6 0x176064886f0bfa))) (q (q (w 0x28f4231850108f9 0x43c016805d084a 0x15742b080010072 0x2cc2a1855f0ab6) (w 0xa5a088c50f017e 0x1ef40e685411312 0xb402e863b0faa 0x15840008039021e)) (q (w 0x150c2af855b0aba 0x143c12d80bf0166 0xadc47c41298222 0x18920b8c62b10da) (w 0x5c40b742078a0e 0x26a416f82070b1a 0x169c29885bb052e 0x118c2f180bd04b6)))) (q (q (q (w 0x1cdc392872f123a 0x4a426e84610bfa 0xe405f802d00ba 0x143c2af855b0aba) (w 0x2cc2b085430002 0x29e45414171821e 0x85651f81db0413 0x87e04783fb0145)) (q (w 0x854400817f0eb1 0x7c15e8127043e 0x34412a81c3004a 0x6a42cf827f0522) (w 0x7344d487bd040e 0x5c42a081ad0392 0x178c2fe873b13c6 0x2f426e846308c2))) (q (q (w 0x43c016805d0c76 0x15742b080010072 0x2cc2a1855f0ab6 0x444287825b017e) (w 0x156c2ae865b0252 0x18f414b40258166 0x1f543de81cd0a82 0xb402e863b09de)) (q (w 0x15840008039021e 0x150c2af855b0aba 0x143c12d80bf0166 0x11f2068c0250222) (w 0x9406884610c8a 0x2fc087802d00ba 0x15742b080010072 0x2cc2a1855f0ab6)))))) (q (q (q (q (q (w 0x2d5428b40018a1e 0x2322016c5a1004b 0x17d447b40398bee 0x22dc01a88c680bb) (w 0x2fe2fc88b68167 0x10fc21d84a71295 0x1f3445040d1883e 0x15742878b55004a)) (q (w 0x28040fa8610821f 0xa5c12d82a68223 0x127c2558c228253 0x81e19287d282e3) (w 0xc3c3de8565070d 0x157459542158622 0x5c4ad87ee843f 0x16542b88518844b))) (q (q (w 0x5c3f7818f0312 0x127c25587ea802f 0x63e07889c68313 0x2f2117c11b02c1) (w 0x256405e42798686 0xa4e2f88a688523 0xd72153c5611329 0x13840cb42ab809a)) (q (w 0x6ee06e81ba832f 0xbca091c2650245 0x108c39642af8ab6 0xaf62398a7c856f) (w 0x2e5a165c5651681 0x107c49542d788ea 0x1e0038ba285bb 0x27b2179c3511275)))) (q (q (q (w 0x151c4e5431d8a9e 0xd762a385888687 0x2d821b5c50f0c35 0xca410a437f8a8e) (w 0x154c47b42158c62 0xc842454399902e 0xf0e00587bc874b 0x205a1e2c11d0232)) (q (w 0xe021e8c8a70aae 0x2d0c1a385bb1642 0xb640a743dd8ad2 0xaa414243e7896a) (w 0x143c2af89448553 0x23342e6889c87db 0x1f744508b87117a 0x10a60d4833101be))) (q (q (w 0x269c157c355055d 0xefc20f83130022 0x143c221843f1626 0x2bac15780108897) (w 0x1f44d142af8a1e 0x116626f8106889b 0x44a23ec0d51569 0x2bfa029c053019a)) (q (w 0x74457447f8822 0x8c42e0448b806a 0x4041a9816307c2 0x70c03b83e689f3) (w 0x1432282ca8d0f7a 0x237a283c3fb09ba 0x144645f848b0c9e 0x17cc45781f31055))))) (q (q (q (q (w 0x193c46f85110be2 0x205c00e88088a23 0x232427087b88a27 0x2d9228acbab0612) (w 0x145407886b7137e 0x14c60b587b88a2b 0x25243dc453389c2 0x15961728b8c8a6f)) (q (w 0x21c42c0c4af04dd 0x273c43585330fee 0x162640b829f106a 0x2ac447081f70b59) (w 0xc5c30786eb0ed6 0x107c1a082dd16e2 0x10341fd88a71832 0x11f430083e3080e))) (q (q (w 0x1b6c23984af0a1a 0x1ee435c87510d6a 0x1dc40bb879502d6 0x232428a8bab02fe) (w 0xa7442882e50b12 0x20d44e7881710d6 0x23fa0fbc817053e 0x9d40fb82dd8c92)) (q (w 0x139c17187b883ef 0x21fc05242e3898a 0x12cc0a78155057e 0x1e54203807d12d2) (w 0x5fc0bb8c190ee2 0x330c26d84e50182 0x5ac360867b0f72 0xb8c47f82e516ea)))) (q (q (q (w 0x14c334415583ee 0x19fc1c88c11185a 0x1b0c267890b120e 0x22e418389210d82) (w 0x11cc2aa8243091e 0x2244476899106e2 0x3c41d1815509f6 0x14e0fb805f05ca)) (q (w 0xb8e203817f0ee1 0x14e171805304dd 0xee41a0c3bf1691 0xe8e0fb85cd11c2) (w 0x91a029c05305b9 0x1f40a781c31672 0x1dc43ca86530bfe 0x1ee40bf81770a1a))) (q (q (w 0x23840aa816b05c6 0xafc1d181f70b9a 0x1466b405380a6 0x269c18b83331712) (w 0x2240e589ba85c7 0x1dc458786a71462 0x26fc5b3817f066a 0xe8e2ae850f0502)) (q (w 0x189c1d186b70509 0x5ac3dc80f105ca 0x7dc0e985cd11c2 0x1554171415582aa) (w 0x199415088f700a6 0x2384098850f0aba 0x7dc0e985cd00be 0x23fc1b08281088a))))))) (q (q (q (q (q (q (w 0x2432029c42b02aa 0x2384171c549036a 0x10f420f8c1a8747 0x1c62151c4730546) (w 0x1604151848f84f6 0x7dc0e982810542 0x7dc1d18155114e 0x394075853682ab)) (q (w 0x23240f9826e8547 0x74c14082a102aa 0xb7427d837103ee 0x179c29981f882ab) (w 0x7dc0e982b10696 0x2d40b041f98502 0x23411886eb02c6 0x14f41b5853b069e))) (q (q (w 0x327a118c50f0ad2 0xcd43e780cf0d4e 0x32bc11881ad031e 0xa040fb81d30a1e) (w 0x1ee43b884c50ad2 0x3c4491817f1242 0x23840fc82a11192 0x74c31382e505c6)) (q (w 0xb740fb85c90502 0xa82067c4fb06e2 0x63e5ff88a10352 0x63c47081b516f1) (w 0x118419a836d062e 0x39407587b909c2 0x17c14081d30fee 0x9d42aa82e508da)))) (q (q (q (w 0x192447f89d503ee 0x33c45380531192 0xa220fcc1551172 0x28c2118ca130d5e) (w 0x6d4470818f0d42 0x1ee42708231035a 0x90c2aa81f902d6 0x74c3fb89d504ea)) (q (w 0xb94236805f0502 0x14c464864911fe 0x55445c80cf114e 0x70c58f418f83ee) (w 0xb0415484f70546 0x1400c80030456 0xafc2708bff0f2a 0x64410187b902ee))) (q (q (w 0x5ac18381b3035e 0x90c2aa8a1317f2 0x2244476865311ee 0x1a6c362846d0fee) (w 0xb940c786b70e36 0x14c464864911fe 0x55445c80cf114e 0x63c35b828303ee)) (q (w 0x7dc32488ff05ca 0x13da001c4fb125e 0xc42880198536 0x14e23988b90bf2) (w 0x33e001829b10a1 0xbec2628a950ee1 0x146a0aac33b11b6 0xbc0d585a50656))))) (q (q (q (q (w 0x23842ae836b03da 0xa2c14686eb02aa 0x17c0e985e904c6 0x33c0fb82430b92) (w 0x21444358c91114e 0x7341b540cf8006 0x292a0aac55d16ae 0x1314286835d07c6)) (q (w 0x55447085a911b6 0x9bc257894f0dd6 0x90c2aa85c9019e 0x229c0fb805310d6) (w 0xb7400188511922 0x33c43c826e819f 0x492029c05310d6 0x14c29840cf8cbe))) (q (q (w 0x65c298405390d6 0x214443580531192 0x17e400c40538006 0xc42880531172) (w 0x29da029c4fb06e2 0x2e5441d41558a92 0xc9413784af057a 0x21ac13481f703a6)) (q (w 0x273c02984770aea 0xe00188510032 0x6620f849f16b5 0x27fa0c7c1810ee1) (w 0xc52741af8bce 0x6cc0c188d68367 0x1420c41b390d6 0x143c3e78b0f0726)))) (q (q (q (w 0x3c426487fa83ef 0x182c08e86aa83f3 0x6b43148c188407 0x5e43ca86fb094e) (w 0x300c07888ff0992 0xde442888c911ae 0x43e2888708e2 0x6ac21080d7174e)) (q (w 0x81c38c80690dd6 0xf4419282cb074a 0x205c2a688e10732 0x121c12f8b688457) (w 0x32bc5478b3d0dd6 0x107c192850f0fee 0x129c0bc87948463 0x8c40d5802b0f8a))) (q (q (w 0xe141a38c19083e 0xe94165822b092a 0x10ac38c8325040e 0x153447085570a86) (w 0x205c1cc83d1081e 0x60446b420794b6 0xf4410387710816 0x81c0c7422b8732)) (q (w 0x11c45c98c18831f 0x8ac0c788d70032 0x6cc45c8325074a 0x23841e883990a86) (w 0x2b620c7c8170a9a 0x17d40d942078976 0x12bc5ca89da8457 0x20cc14e877b08e2)))))) (q (q (q (q (q (w 0x1a2a118c81d02ee 0x55c1bd81cd0c02 0xafc1e0814d0e7e 0x9d61a78b0882af) (w 0x2fda141c1b50b1d 0x14bc09d804d0096 0x11cc257850d17c6 0x2f8a09dc0890856)) (q (w 0x4ec28681bb04c2 0x212a09dc4af08e6 0x192441b813b098a 0x1e7c3bd84c3104a) (w 0x5fc0b581770eb6 0x207440d81fb1052 0x986196844283f7 0xc1a0ddc1bb0e7e))) (q (q (w 0x266446d882b02ae 0x11340528823046e 0x1d4436381bb0112 0x20dc203807d0c5a) (w 0x20743248c4b09ca 0x13140fd84f70b92 0x55e23984af08fa 0x30540ab8a431039)) (q (w 0x30ec40e4157903a 0x1d6c09d879e8377 0x6ec0ab817f02d6 0x1a84450413b903a) (w 0x2fe40d681911462 0x17c4d0869703b6 0x4ee09d84d482af 0x2fd20ddcc13106d)))) (q (q (q (w 0x6ea0edc81d0c92 0x76c09d41bb8c92 0x207411881ba83b7 0x8440ca41bb8bf6) (w 0x1d6c1f18519199a 0x17445da85d50b1a 0x6563fe85550486 0xcec12c80f511b5)) (q (w 0x1ff42a48243103e 0xb8417384f703b6 0x286207ac13b103a 0x3d441185750376) (w 0x4ec27b85c910ea 0x19c207acbb71056 0x73414a83590726 0x6542d3830d0a76))) (q (q (w 0x55c39181770ef6 0x207412183610aaa 0x6563fe855d0a1e 0x65441181bb09a9) (w 0x192441b82e90f3e 0x111416f8be9103a 0x76c3fe80f50aba 0x94434e40f58276)) (q (w 0x3d432988308277 0x20dc0858a1881eb 0x13dc07a88270c92 0x79c1da851e81eb) (w 0x65619089650702 0x264a07ac0f50635 0x6ee2f3883b0042 0x20e04182b90bd9))))) (q (q (q (q (w 0x169c11481570e45 0x155412183eb16b2 0x76e03d8972839b 0x26f20fdc4110a19) (w 0x20ca108c1fd139a 0x1c1a118c0f50e8e 0x42c118428b81ea 0x69a085c28b104a)) (q (w 0x332c08588370c8a 0x3d640e80f51066 0x2d3a085c4af0a19 0x80401b41a789ce) (w 0x1cba01bc5cf0baa 0xf6c4774201935a 0xa2e2fb80f48463 0x42141c2e50505))) (q (q (w 0x2cfa151c2b70cda 0xab2154c50f0ab6 0x4f458e42ad85d6 0x29a09ec08d02c2) (w 0x280a158c3fb0e92 0x407a42b9894e 0xb062558260857b 0xb2e5c88b710dd1)) (q (w 0x22d416ec0350455 0x6cc45c42e1918a 0x36c06a87bc85d3 0xbee2fc88ac85d7) (w 0x22b218dc5f70005 0x17d4174436d8bea 0xde627487a486e3 0x1ef21a4c3490701)))) (q (q (q (w 0x1e1a1bdc10501fa 0x17bc60c43858be2 0xe8e2f888ae8733 0x235a1dac5f11159) (w 0x7c1cd43c18bde 0xf6e24588be87a3 0x3d2243c8b11179 0x3164330448b8cc2)) (q (w 0xa7c07a855d0a1e 0x146419585a4892b 0x130e2ae850f1142 0x1356428829f0515) (w 0x305c01283bf0901 0x2f3c03683d70ba6 0xf6426a80331086 0x143c0ef8a310a76))) (q (q (w 0x213414f87c70aba 0x2c42f643bf854e 0x2f3c20e8af700da 0x185c31080331086) (w 0xa9c1df85190986 0x125414f855d0a1e 0xa7c07a89fb109a 0xefc3268660877f)) (q (w 0x130a1dfc29f01ea 0x85c66844818356 0x2102107c20f0a32 0x112c5a4421798fa) (w 0x1c641928caf04f6 0x26ea225c55d0a1e 0x156404a84e50d4e 0x1c7420f8c1706aa)))))))) (q (q (q (q (q (q (q (w 0xe3c4cf847d087a 0x1e843be80dd095e 0x2114324816b02ee 0x20e42ae850f039a) (w 0x112c41f83bf0ffe 0x122c3e3884d042e 0x85e3298cf6812b 0x20fa04ac839012a)) (q (w 0x2194164838f839a 0x21341df87ff0856 0x20e432788450c9a 0xdd460b448b812a) (w 0x143c19289b507ba 0x21142ae86410c9a 0x122c42080950c9e 0x213441c8845071e))) (q (q (w 0x1ffc04a864d0c9e 0x7343ff4095877e 0xe3e326884d053e 0x25423488430066) (w 0x17e407a43bf9072 0x20fc1df884107bb 0x20e41c7883e877f 0x11bc432438f877e)) (q (w 0x11b443243bf88ea 0xefc1c7884508e6 0x11cc4208c7d012a 0xba04ac095108a) (w 0x169419985190352 0x72c1ac8393134e 0x161c29d853903da 0x24fc04a438f8a1e)))) (q (q (q (w 0x15545a5888a812b 0x143c5a185a707d6 0x265c00a43938aba 0x26bc1988340877f) (w 0xd062ae850f0d06 0x122e28789830f7a 0x182c24ac42716d1 0x13de2d2802e89ab)) (q (w 0x2eb228ac3d50825 0x41ee453188de 0x14ce14a8b3487bb 0x2b44131842516d1) (w 0x98e2ae850f0316 0x21aa1eec3dd10b5 0x193422a45378516 0x60c00080f508ab))) (q (q (w 0xcc29b4557812a 0xb455445598002 0xe4a016c9cd0c16 0x1d344d083938e4a) (w 0x1b6c1c9455b8e96 0x2ae27680aa8727 0x15542e786d913d1 0x163442c833507d6)) (q (w 0x16ec01785bf0f9e 0x169c28781ed0b72 0x252276c80110ce 0x122a1eec18307ba) (w 0x13b42e2802d0c82 0x11a420e829d05e6 0x156442e818b07ba 0x143c5a180950002))))) (q (q (q (q (w 0x155c05e81830aba 0x19642fb8052805b 0x6ac010853101ea 0x22840008b490426) (w 0x28c07b40538aba 0x8cc327885f130e 0x26f40fe8cbb178a 0x167400586070846)) (q (w 0x14c444280bd0a1e 0x2d2410981ab0042 0xd442ae88a10002 0x17ac22b829687bb) (w 0x339c10882f50a6a 0x143c1ee80530c4e 0x228410980bd0aba 0xa5423040539692))) (q (q (w 0x14e429e86030c6e 0x217a108c50f0aba 0x28c299846d01ee 0x8443e78b2107be) (w 0x14f429c81c914aa 0x84c0d5802100a6 0x143c5a488a1110a 0x13da029c55d0002)) (q (w 0x2afc31d8a0103da 0x28c41a884570016 0x1574287828f052a 0x1eba0e4c37b0002) (w 0x7242c8421182d6 0x1574287837b065e 0x1eec32c41c980a6 0xcbc005428f8c76)))) (q (q (q (w 0x24b405480f6865f 0xbc0f886110c9e 0x10941dd85ed199a 0x1ef41998071037e) (w 0xa3c5aa83bd065e 0x14c000818b051a 0x2cb429d8ac90392 0x143c2ae853906a2)) (q (w 0x15544eb8a1280e3 0x217c44e824300be 0x1c4236880d11a6 0x14ec29c81ad066a) (w 0xc5c2ae850f1592 0x11a417d407180a6 0x18cc50040f788da 0xbc13181ed112e))) (q (q (w 0x42ae850f0a32 0x2ebc57a8210805f 0x7b4500418b90be 0x193c32484f70f9e) (w 0x2cd401783bb0316 0x14c0e4807101ee 0x407a855d0a1e 0x2022017c095005a)) (q (w 0x17d442d40538bea 0x193c145800280e3 0xcc32c40f78002 0x26ac00080f7117a) (w 0x22f207bc00101ea 0x235a0c5c0330c9e 0x1d143b341bf8006 0x98e01a88bc8393)))))) (q (q (q (q (q (w 0x254016802f01ed 0x183c2428b68805f 0xa2e2fb81be81ef 0x407a802f0c9a) (w 0x25414e802d012a 0x1b4c3f3806c805b 0x2561db8514805f 0x1b65ca847d00d9)) (q (w 0x28e423085e70d4d 0x2bea146c35109ba 0xd43c4428f8202 0x4b40a3437b8f0e) (w 0x12cc251800a825b 0xede4f7814e828f 0xf763c380d91125 0x12161c485db1641))) (q (q (w 0x28c4508822d0082 0x8b6287802d0502 0x292245c2dd1195 0x16343b98b49077a) (w 0x17445da823307c6 0x26643918a010baa 0x55c0fb828d0b4e 0x10ac140855d043e)) (q (w 0xa7c40c85550486 0xb4236865311f2 0x122c2fc80f510da 0x23e2119c64f1152) (w 0x289a276c8d9039a 0x8cc45484ed0c9a 0xa7c07a423390da 0x8cc40c85f909db)))) (q (q (q (w 0xddc0e084848467 0xd2c10f82c907da 0x122c119856908de 0x9fa119c02d0502) (w 0xa82242c25f01ae 0x1c62245c44301be 0x13de11988bb0cae 0x1dcc5558ad30a19)) (q (w 0x17c5c4817f066a 0x10f446585e7083e 0x1554016828115ee 0xa7c40c84f71152) (w 0x22ec239865311f2 0x37467744f78466 0x5ec436831709ee 0x3d227bc2331176))) (q (q (w 0x21b227bc4f7155e 0x28e051877302fe 0xb41408b0f14c2 0x14540f180a28a2b) (w 0x28042e28a3107be 0x16940f6820d1642 0x87c28c86210fda 0x8cc32b850f0aba)) (q (w 0x5ea051c4f70772 0x10ea051c0a30ca6 0x22820bdc41d08d2 0x28e11986570146) (w 0x28c320829f0a6d 0x2c54e826083c7 0x78e0c181e2843f 0x2da2119c91d07f1))))) (q (q (q (q (w 0x22b2130c60904ca 0x2804116426384c6 0x143c01682810b0e 0x17142c344f78aba) (w 0x17d40df451583da 0x7ae0f583068a67 0x43e0958397021d 0xc1e01682810591)) (q (w 0x112a29ac2690541 0x107c5be444b88ea 0x16e462f8abe8a6f 0x155e5308a728a7b) (w 0x1252183c29f060d 0x1bbc3de860704be 0x13dc4da80f30b76 0xa7c2878b59195e))) (q (q (w 0x98c2b486410c9a 0x582079c64f060e 0x292224ac08d05fe 0x46424a88b313de) (w 0x1134374449581a6 0x17d44ee44f7960e 0x156607a80f305d2 0x8b62b4822d0619)) (q (w 0x18aa2c0c0f31285 0x242c48e82890dba 0x162617280f10d82 0x16460a38c810621) (w 0x5ac2d0c5f50f55 0xffc34683948b5b 0x1fb42d683c50232 0xafc2c8814f0296)))) (q (q (q (w 0xd3c0e1858911a2 0x8b417280bd068e 0x1604174829f005a 0x3cc2b486590146) (w 0x17d415d458981ea 0xba412185891602 0x3d42c080f101e6 0x8b215dc0a3005a)) (q (w 0x16441e34589868e 0x9d42868589045a 0x5fc262876d081a 0xa7c17282bb1242) (w 0x28c016858101e2 0x3cc2b48659017a 0x3cc174807101ea 0xba414f805301ea))) (q (q (w 0xdb213ac0f501e6 0x3cc17482750ca6 0xdb213ac0f50ab2 0xba42ac82750c92) (w 0x3d418380f501e6 0x2f4327844a81e7 0x9d607a80f30ca6 0xffc1f98b471449)) (q (w 0xd3c53083868577 0xf1e00585ca860f 0x281c2acccc710bd 0xd1c1e384b90b03) (w 0x108421883071422 0xb414085e7083e 0x113a183c569053e 0x1cf4386827901e2))))))) (q (q (q (q (q (q (w 0x2c4c54783478dd2 0xc42227c335087e 0x113a1a3c335068e 0xb41a5834f064a) (w 0xc1e18389270ad2 0x1e8a162c2c5102d 0x60c0b68a070232 0xecc0318416889f)) (q (w 0x112a20bc381070e 0x230414f822d0c82 0x3cc13a83070ad2 0xc9c245422d81ea) (w 0x107c18f8538860f 0x123c21e84430bce 0x284216bc2d70ad2 0xc1c5c882d7062a))) (q (q (w 0xb5e0168281053e 0xb5c1a5834f068d 0x9d41168b91060e 0xb4140856901e6) (w 0x2542079c0f5053e 0x5142b1853b0bb2 0x1cf418a87bd0622 0x51406f8978828b)) (q (w 0x6bc55341459722 0x51414f802d0502 0xb41408145026e 0x196209bcb91053e) (w 0x2da428c86170bb2 0x10f4139827b157e 0x2d5415741458a1e 0x10cc2bd41af8b66)))) (q (q (q (w 0x9ec450422d8bd6 0x8b431242738886 0x4ac0fe865905a2 0x9cc219832b14fe) (w 0x178c2f5841f035e 0xc3451881cb028a 0x4dc007855d0a1e 0x107c5aa82728257)) (q (w 0x6be09b812b06aa 0x143c2ae81450a75 0x4dc095804f035e 0x10f413d84c28257) (w 0x2d541b5841f03da 0x143c52c8355009e 0x9cc32980bd1722 0x1432027c55d0c9e))) (q (q (w 0x1f3c186852d07aa 0x157452c8649009e 0x194c05e8b910a1e 0x7ac08f404f8256) (w 0xfe417287510d8e 0x4ae1628800823f 0x2c5a027c04f01e9 0x97c2c38b6903ea)) (q (w 0xb414087bd0f32 0x21a09bc55d0a1e 0x21e2ae850f14c2 0x146410c80a102d1) (w 0x1a9c64f8087034a 0x2f84530835507be 0x10c45aa8a39026e 0x143c2ae8341134e))))) (q (q (q (q (w 0xb414086490a12 0x12ac24f8653053e 0xf0a043c4ad095e 0x21c2ac41378022) (w 0x9c407b4145940e 0x25445a2802503fa 0x143c2b185b50bb2 0x51402740f78552)) (q (w 0x2da20a2c0f501e6 0x7d412f8421162e 0x16cc5f085870e7a 0xa044068429175e) (w 0x5a62878563005a 0x5a45ac85b301ed 0x3de043829f0c8e 0x269c32c813116a9))) (q (q (w 0x12e407b850f0aba 0x21c0a284bb094e 0x13e07980f5009e 0x12cc64084a3026d) (w 0x3de00a8136810f 0x143c1c78cdd0831 0x3241158808826f 0x51602783708193)) (q (w 0x3240a281cd1159 0x51607a829f009e 0x13c0a282dd10b5 0x5a60e6885c828b) (w 0x13c0648145117a 0x13c17080f5053e 0x6be2fa8898828b 0x3cc02782e9028a)))) (q (q (q (w 0x21643ef889a828b 0x5a60b488c48397 0xd442d81cd1169 0x190405181cb02d2) (w 0x324016814504c6 0x3d414f80f3009e 0x1d8c47987868193 0x5fc0bb8137098a)) (q (w 0xa0442d88ab1096 0x193c14f80f3005a 0x32432480a3009e 0xdc209bc55d01ea) (w 0x4dc02780c90c9e 0x4de35384608193 0x5160d4832f1141 0x229a0b4c3791212))) (q (q (w 0x4c40b441af835e 0x20340e488d282d3 0x1d143ae41c98306 0x2a40e4880110ce) (w 0x1fb410683170046 0x146445088110b1a 0x14f455f81a504be 0x4dc0b4835708ae)) (q (w 0x4c459689870c6e 0xa0414f80bd0c92 0x4c628781af005a 0x2da431a81110b0d) (w 0x1ef437f825f084a 0xa3405e87bb028a 0x299414f802d0502 0x7d42c341378a1e)))))) (q (q (q (q (q (w 0xe5c5b481110c22 0x143c3de841904be 0x446016828103ee 0x14641cb85150b49) (w 0x115c08881a9028a 0x7dc1468a65026e 0xa0428781310cb2 0x1052088c29f005a)) (q (w 0x141e2814900ee 0x13c07981108263 0x44606480f50aba 0x216409bc1831139) (w 0xd443ea87bc828b 0x21f4287830d17c2 0x5dc3c58a8d1366 0x55c3a5816b0f5e))) (q (q (w 0x60c46985550486 0x3cc32781450192 0x28c01682e501ea 0x32942ae81110c82) (w 0x3d414f81110c9e 0x5a64d98a0682af 0x6be1a886a71669 0x9ec138844f1481)) (q (w 0x2aa41ab89b70f7a 0x5a40d787d50f9e 0x156c2d38a9b0f46 0x20044338b5900be) (w 0x143c0a2815710be 0x44432786410146 0xb4140855d0192 0x32607980f5053e)))) (q (q (q (w 0x1934329836d037d 0x5e40a7877e8223 0xccc1dc83bd0306 0x2d140d4827b04ee) (w 0x4445ac85d91692 0x32402780f501e6 0x32613d8bc6809f 0x3ce42d803510b9)) (q (w 0xf1a027c603009d 0x60c49841118022 0xba423a88a6828b 0x77c66481ce82af) (w 0xa041ec85bb1462 0x5a60278269005a 0x6be20f860716d1 0x99c0d786a90049))) (q (q (w 0x7262108260835f 0x72e25484bd01ed 0x73625284b701ed 0x73e3a886b90611) (w 0x1cf40efc3d716a9 0x73426582a702f6 0x143c2ae82f30542 0xa04327818b083a)) (q (w 0x2f40278269005a 0x230a0c5c6030c9a 0xddc0b483750a62 0x31c38c8325136a) (w 0x1574287804f04d2 0x6ba0b4c99b0c06 0x17141ac81f5001a 0x1c320d7c50f0f9e))))) (q (q (q (q (w 0x31440fe81c50392 0xb414081af0b76 0x2f40278269018e 0x266c2ae850f0c9a) (w 0x5ea0b4c169054e 0x132c0e687bd03be 0xa9c0b4841d05e6 0x143c2ae8b590542)) (q (w 0xb4140818b0c82 0x193405e804f04d2 0x277445641698c06 0x13a0b4c1690c9e) (w 0x5a60b4818b8bf2 0xf545908b2901ed 0xddc0e083890bb6 0xb2434883ed032a))) (q (q (w 0x15a401682810696 0x32d410784be832b 0x20c05882650926 0x3dc19284d5084e) (w 0x2e740ca81690aee 0x143c59686370c66 0xa841bb82150ad2 0x13c134802d0502)) (q (w 0x1f6c5a44083817a 0xa841bb80830642 0x13c134802d0502 0x20e0b486590ad2) (w 0xddc2b48b531691 0x9a401682810542 0x176c18640b1809e 0x9941df41af86e6)))) (q (q (q (w 0xe241a38013190e 0x308405881af0aae 0x2e6c15083770652 0x143c0ca8083074a) (w 0xb402782690502 0x13c0b4831b0ad2 0x2c61ff80f68107 0xd8404185f702ad)) (q (w 0x13a041c169009e 0x5a414541578bee 0x2dc1244195809e 0x18dc49987030fe2) (w 0x143c1a08b59157e 0x172420e846902d2 0x17641eb8024816f 0x2d643eb84cb0dd6))) (q (q (w 0x5a43fb850f054e 0x9a401682810542 0x6be2348563009e 0x6bc47b80b70cb1) (w 0x22e205bc4fb02d2 0x17dc0b480b70316 0x5a401c8195009e 0xf640874039809e)) (q (w 0x99c0f68a3118a2 0x5a4002848103e2 0x1e64006804f04d2 0xe422280830aba) (w 0x2de01682810a1e 0x6b414383930d69 0x3c40e9805f016e 0x20c45385c9005a))))))))) (q (q (q (q (q (q (q (q (w 0x6fc5ac803905d2 0x21aa041c16902ae 0x205c0f180b78f92 0xe401680f10106) (w 0x27cc0b48157037e 0x2dc051408382d2 0x3c40b481bf0106 0x13c2fb802d0072)) (q (w 0xb9459b8baa805b 0x109407d845c8073 0x3ec08086e8809f 0xc841d48bf08107) (w 0x5ac40040a38802 0x12ec5ca40b78f3a 0x12944c0843c821f 0x4ec59341578c0e))) (q (q (w 0x62e159861082d3 0xd7a0cac1710281 0x236c40341af934a 0x77e3858a2c8393) (w 0x2a6a0f1c227164d 0x17c428941cf839e 0x1bca0f5c80b0bde 0x32c08941f589ea)) (q (w 0x1f5c20d405580aa 0x27c021895e8197 0x44e118807b12c6 0xe041c586831661) (w 0xc9421d84210bce 0x83e119872e83ef 0x3d20c3c735030d 0x37407a41f383e6)))) (q (q (q (w 0x184c09582c7042b 0x3c45dc42199002 0x8c614d80f48457 0x13a421a42338bee) (w 0x97c07a4249873a 0x37606e83b684bf 0x1892130c2fd0549 0xc0432a856d0bc6)) (q (w 0x17f2130c47904c2 0x2942131c1b50402 0x121a132c33b0a96 0x148c10042678ca2) (w 0x1cbc48e80f307f2 0x22bc22285fd14a2 0x18bc1334201806a 0x151445a80f3088a))) (q (q (w 0xd422288af0402 0x27640e18a568403 0x5dc0e281c106f6 0x14fc45a85530a26) (w 0x121c19a85a70ca2 0x2b0c1358b6707f2 0x1ae428789bf0ea2 0x3cc17282850d6e)) (q (w 0x1f6422286130a86 0xd449187ab01e2 0x1cba079c2010066 0x3cc43785fd00b2) (w 0x168c13040f3888a 0x1840218223056a 0x46c54c8247014a 0xf9c0a681c302a6))))) (q (q (q (q (w 0x4bc4ec80f505b2 0x1404327807d0fb2 0x88e3278b7e8403 0x30cc03d8a990385) (w 0x3cc42082f9186a 0x27643ec846b1156 0x464f4261825e 0xd4c08084f907c2)) (q (w 0x23c13084790a0a 0x88c07a8201112a 0x142c28088bb116e 0x4040b186450c9e) (w 0x13844d985050112 0x193c23c42018ca2 0x99e2038a868447 0x88e07a82010445))) (q (q (w 0x3da135c1c30755 0x210407f86f90a5e 0x113445b826101e6 0x2241118477081a) (w 0x22ec10088ab04d6 0x276407a82d90c8a 0x22dc2f98651025e 0x33a407b42018c9e)) (q (w 0x194409789d90606 0x2102111c20109b6 0x1cec3428001149a 0x304123805115ce) (w 0xcc16c83e704d6 0x88c44c88db115e 0x22ac03e864f116e 0x138445d826701ee)))) (q (q (q (w 0x22d426284e709b6 0x276410083030ca2 0x9944574001825e 0x12c4c488410a82) (w 0x14bc0b08781009a 0x3d416c826b0112 0x226418186510fb2 0x22dc3228607081a)) (q (w 0x179c4d988ab0c9e 0x1434133811d12e2 0x409789d90402 0x632788b70be6) (w 0x3d2019c2d501e9 0x66c07a404b8346 0x66e13f80f482c3 0x3d2070c26901c1))) (q (q (w 0x34c07a40d981b2 0x35e06b80f481a7 0x3d206fc0df01e9 0xa6407a41a384f6) (w 0x88e12d80f48403 0x3d212dc25d01e9 0x67c07a425d859e 0x6960d280f4833f)) (q (w 0x6aa0d4c1a901e9 0x9dc07a41ab84d2 0x99e16c80f484c3 0x3d2135c9ef01e9) (w 0x2a8c07a42719352 0x9d654680f484e7 0x3d213bcaad01e9 0x2af407a427b924e)))))) (q (q (q (q (q (w 0xa1e57e80f484ff 0x20ea146c78101e9 0x2c1407a429984d2 0xa7e48280f48537) (w 0x3d2150ca8f01e9 0x30bc07a42a797aa 0xace45980f4855f 0x3d215acac301e9)) (q (w 0x9a406342c5995e 0xb26134856a818f 0x3d2167cb1301e9 0x12407a42d194b2) (w 0x34613480d08093 0x252a0e1c1c301e9 0xf9c07a42d584d2 0x81e10380f485af))) (q (q (w 0x3d20ddc2690375 0x121407a42cb8596 0xb761ee80f485b3 0x3d2134c269143d) (w 0x125407a42a98552 0x8b611680f485c3 0x3d2064c0c901e9 0x8ac07a42f39542)) (q (w 0x37606e80f48457 0x3d645b802d115d 0xc0607f80f90e19 0x15242d4870f03b1) (w 0x440058336860f 0x7401a87aa8613 0x183412d85ec861b 0x2c61f980b08637)))) (q (q (q (w 0xc7e1358a350565 0x97612d825d0335 0x25fa102c4650409 0x10c15082d10bce) (w 0x10e16783810716 0x1cd405681071021 0x288c26f841d152e 0xfc5a8432788ca)) (q (w 0x545ed89248653 0xcbe1e784ab093e 0x25fc1c18b0307a1 0xd1426e841d064a) (w 0x11ac05e80f70162 0xcbc1e784ab093e 0x62219bc4d9065f 0xcbc32983370732))) (q (q (w 0xf3c256849f0956 0xcbe08c87bc8313 0x214219bc4450b5d 0x235c3dc88c9032e) (w 0x65c2d743419172 0x217c41c885b0f46 0xcdc43543418682 0xd40d943378682)) (q (w 0xbb42f88336806b 0x2d520d9c2e705e2 0x119451b8ba10f76 0x1f9455442e7883a) (w 0x10742328a3909ae 0x12ac24f8aa885db 0xbc42f982ca85e3 0x119451c82ed020e))))) (q (q (q (q (w 0xb2e0168869083a 0x53a176c5bf0d21 0x64c600412d825a 0x165c2b885168327) (w 0x67c28f42f18642 0x2141c543378af2 0x6043b240858ae2 0xd1e2f987b28683)) (q (w 0x16aa1a7c3b30981 0xfdc54f43538472 0x6be0d7816686ab 0x13041b185950049) (w 0x17740f38754804b 0x107c4bf801f00de 0x102c20783f5004a 0xc941c383810766))) (q (q (w 0xdd401243578ae2 0x13642b883251362 0xdae256848686b3 0x1ac00f81bb12fd) (w 0x7940d5406b864a 0xe2c2ee851e8377 0x15c4192801f0056 0xebc3d941e5910e)) (q (w 0x796443822503ca 0x191c10e80a30355 0x843d98bf10ae2 0x13041a78bf10716) (w 0xd2c1ac81e50906 0xd5c2b883250312 0x6ec2ef40a38be6 0xac1ec8c8915de)))) (q (q (q (w 0x16543ab80c715e2 0xc941a38375067a 0x17cc46383570ae2 0x301c3d9402b8146) (w 0xae2f983250056 0xd7c329864d1791 0xd5c051802b005a 0xbc43e884c08057)) (q (w 0xcf413485e700ca 0x1416a80d112fe 0xae2b883250056 0x179c210868301c1) (w 0xc94015843b0886 0x2dbc008402b8ae2 0xa6418982f100ca 0x267c23e85e7083e))) (q (q (w 0x15c419282250876 0xfd441640a38056 0x108408882990626 0x3462b88325044a) (w 0x6ee00883f50691 0x264c20781e700dd 0xc4418a83870702 0x894068897f01aa)) (q (w 0x28c25c84a70376 0x1be19285710056 0x129c037806b0109 0x15c4192802b0146) (w 0x6ec162839a8057 0x25fc29b85e70222 0x15c4112821512aa 0x1ae192802b059e))))))) (q (q (q (q (q (q (w 0xe0421d840b0049 0xc441ca839b0626 0xac1678571044a 0x902012c06b064a) (w 0x9ea037c1bb0802 0x92042c2c50bce 0xac042832500de 0x17bc42840258ae2)) (q (w 0x28e0ba876680df 0xe7403581af0f16 0x90420784890032 0x2141cf81070a1e) (w 0x120c16782250ae2 0x107c192802b0876 0x59c3b340d1804a 0xf40ae80d59786))) (q (q (w 0x1ac0688387007e 0x10ec24484830032 0xe7c120840f083e 0xb3c1128085004a) (w 0x1ae19285710056 0x25fc03581a31325 0x15c40158025083e 0xae2f78770804b)) (q (w 0xd02035c40f0302 0x94233806b003a 0x17cc19b406b881e 0x108420f8110810b) (w 0x119c24383c081a3 0x94238806b0223 0x94238811080d7 0x16640d2851e8223)))) (q (q (q (w 0x17bc0c786f482cf 0x5d608884c90b2a 0x94233859515e5 0x119c0ba8af2831f) (w 0x21aa0bac595004a 0x17cc15788e10c5e 0x16540ba818f0bde 0x2140bac111064a)) (q (w 0x326c2944085864a 0x1cbc4f1896f03b2 0x15340da85fd0e76 0x98a0c7c80b117e) (w 0x17bc47041af8a9a 0x18bc40041af835e 0x63c00e81af101e 0x303c28f8191010a))) (q (q (w 0x119c2b8832502ea 0x216088806b004a 0x4440bac5ef141d 0x190c579418f803a) (w 0x9423380851196 0x740374085831e 0x9404284671086 0x75c2d3843680df)) (q (w 0x30d409481ad0a4e 0x278c4b787ad0602 0x17f439d872f02e6 0x6440d4880b0a9a) (w 0x301c00e85af07b6 0xaf410081750b2a 0x119c112842b00de 0x94088806b08ea))))) (q (q (q (q (w 0xc942b885f302ce 0x10ac1b0814480d7 0x11d4035847111aa 0x33a432a4025804a) (w 0x2c418181a701ee 0x1edc2388019095e 0x5ac46a87930ede 0x21a40c1817702fe)) (q (w 0x18c1aa406b804a 0xa6c06b87bc80df 0x308a042c025110e 0x4a620d80cb131a) (w 0x2dc421e80ad1021 0x5c43dd82b709ae 0x1efc08b80cb0252 0x2b6232841d0312))) (q (q (w 0x32e55c81fb0d7d 0x1b8416085f301bd 0x240c3ff810501fa 0x137440c879d1846) (w 0x119426284df09c2 0x2b42fe872f123a 0x1de40bb8800822f 0x1afc208810b0253)) (q (w 0x61a0a2c4650312 0x1a1407281450182 0x107405685fd0e76 0x32a08bc11708ca) (w 0x39408b849f09ae 0x1cec3428465083a 0x25dc0c480ad0bfa 0x137426b81948197)))) (q (q (q (w 0x119420e80cb022f 0xa840ab83f08197 0x101c07b827d020e 0x10743df86bf127a) (w 0x3040b8818908ca 0xf8c28640c189c2 0xcd421d831706ce 0x138406080e508c2)) (q (w 0x6244038465083a 0x1cec34280b702e2 0x2b42fe873913aa 0x10740b8843d0196) (w 0x7c0a140c188ca 0x141c3ac401f811e 0x28dc256831714c6 0x204c06085ef102e))) (q (q (w 0x17f439c89d50196 0x6242328807015a 0x12c0cd40ad83d6 0x32e25c8b1a8183) (w 0x2b640080ad1949 0x1efc43884af0251 0x2b440a8619101a 0x2034234841d022e)) (q (w 0x45e05688150c32 0x50e05682331029 0xbcc49b830301a1 0x50c3ff8535023e) (w 0x11cc4008129095e 0xb440785a90b92 0x204a068c0ad102a 0x2b440a80d10ca6)))))) (q (q (q (q (q (w 0x1ffc04d8b8c81a3 0xaec11888070456 0x12bc23e82f30a1a 0x86409582c70a6e) (w 0x203c3df862701a2 0x45c4058801005a 0x184c056881508e6 0x26c32488188137)) (q (w 0xa04dc0ad102a 0x205404d80038c9e 0x203204dc0b7015a 0x7da04dc09b0c32) (w 0x13fc28184730aea 0x2b440a8619101a 0x206440981c90136 0x186440686490ca6))) (q (q (w 0x45c405809b098a 0x2b440a802d101e 0x5ba029c0530137 0x193c40a409b8136) (w 0x329402988170136 0x3640a740539002 0xadc1ad409b80ee 0xb41ce846d1476)) (q (w 0x2de0d4819a815b 0x307a068c4250ce5 0x49a08bc7eb005a 0xe7405780e3003e) (w 0x2be0788564803f 0x14c0338061111d 0x4140e38c9681c7 0x49e2358584823f)))) (q (q (q (w 0x3d2094c20100a5 0x17c4420412b8bea 0x22fc17188c48287 0x60c45e4145805a) (w 0x67c02941678c9e 0x59e0b3885c82df 0x286a0b8c5f111a9 0x233444e8767048a)) (q (w 0x1e4a0b9c8d311b2 0x13b402941758bde 0x28b45178c0c830f 0x2eba0c7c5a90a92) (w 0x25340cac4f109d6 0x22b44d88467010a 0x67e24385f30be2 0x10744d881570689))) (q (q (w 0x2246464157869a 0x311a0afc16302be 0x154446f41a98366 0x2240e841af8a8e) (w 0x13cc0f7816303da 0x102432e41b385fa 0x3740468221014a 0x11ec10f41bb8972)) (q (w 0x291c04f85bd00d2 0x726046820b00ee 0xfec008850b0a6d 0x2f420e8c803014e) (w 0x20f40f682270922 0x101c06e81491226 0x854257800d013a 0x2f443058010801b))))) (q (q (q (q (w 0x192c12a822707c2 0x28403d807d107a 0x3610a81d1001a 0xcc03d8b2f0259) (w 0x234023409d83e2 0x1edc32281bc808f 0x3761118b850462 0x372096c5f10f55)) (q (w 0x3409640dd82d6 0x80406e400d8f6e 0x17c40dd88ac81bb 0x23545d7848700fa) (w 0x8c40fa82010366 0x1ebc17e88890156 0x3743c587e10ece 0x5ac0c1817f0446))) (q (q (w 0xa7c32e40ab82ee 0x37611880d90392 0x374159826b0181 0x235424385f1115a) (w 0x1f8411182950462 0x1ebc0818bd301b2 0x1ef2060c78b0ece 0x36405b40dd8c96)) (q (w 0xf8403482aa816f 0x4fc59d81510606 0x25c11a8a2100ea 0x139c31980b704d6) (w 0x12c13b40758012 0x1d409082b304d6 0x192c10180d90012 0x2dac168404b89ce)))) (q (q (q (w 0x244c88479065a 0x1cc018407581b2 0x15fc03a84070762 0x1d8a039c08101b2) (w 0x1a403ac76f0be2 0x2c45a783230062 0x2040a7826100e6 0xa54025800b028e)) (q (w 0x36410082230462 0x3e406e864b0406 0x304273810301fe 0x60c0b581770156) (w 0x4b2018c2fd02fe 0x192415587b7169e 0x2442de850d07c2 0xc2413584e307f6))) (q (q (w 0x2e44b4814b133a 0x1e6c3d38109016a 0x8c4006404b9466 0x12c022804d007e) (w 0x12bc2d0400d8f36 0x804006403f9812 0x2640f1400d807e 0x182c124863f0a16)) (q (w 0x26c093891304d6 0xfe03b80d909be 0x28457280210a39 0x137c04885bd03aa) (w 0x2c9a010c79b05ea 0x18fc100809904aa 0x192c2d28021139a 0xfc25181471676)))))))) (q (q (q (q (q (q (w 0x27400382d705ea 0x4143d380d900ee 0x1e6c00684df01fa 0x2ac06080310c46) (w 0x5fc0c1816b02ee 0x1e541188174800f 0x2ac06080070c8a 0x5fc0c1816b02ee)) (q (w 0x360c18210800f 0x1a010c183198d 0x17c416e4007857a 0x91a01fc0ff0063) (w 0x60c3b340418082 0x10340438130808b 0x2c9c23f83fb080e 0x12e04680d900ee))) (q (q (w 0x1e145738bed0e5d 0x136208840d0f22 0x1ce3c4801d0709 0x31c203bc2bd0f19) (w 0x58a040c2310bde 0x11e0818297008e 0x6342f0857f0191 0x8c41008651051a)) (q (w 0x88c61a8049032e 0x23c00f815c810f 0x21c25884a11872 0x30d40cb81030092) (w 0x88c10084e1008e 0x11c16f804d0eee 0x3a410082230a42 0x2043ca807309c2)))) (q (q (q (w 0x1c0bb87970042 0x5dc03b823118e2 0x11e10a8048803f 0x2a62000c5f10001) (w 0x15fc1be807500f6 0x2a242f081c313ce 0xaf40d2859f0092 0x7b432880470792)) (q (w 0x5fc11882010446 0x2ca023c01f096a 0x592000c0750002 0x71c07b8b8f0b3a) (w 0x85415c8a57173e 0x3fc25a82670002 0x9c1974001986a 0x70c16b82770296))) (q (q (w 0x277a013c4b504ce 0x3fc00084e1023e 0x11c3288223004e 0x7c0bf82310402) (w 0x432880bc8003 0x29bc019809a8003 0x104447402782be 0x1f458e826b0136)) (q (w 0x1be4216802718c6 0x9e2088223052e 0x2b740a9842d0299 0x9ac03d825103b6) (w 0x10620882f9186a 0x10404d8c4d004d 0x11fc03e8c62804f 0x1044135813d011a))))) (q (q (q (q (w 0x31341178168808f 0x10b463186f9011e 0x52a024c4110966 0x9c026c11901a6) (w 0x1dbc02080470092 0xfc044815a804f 0x4bc0a582150062 0xc409c85e4807f)) (q (w 0x42018c12f042a 0x1b9a020c0ff0df2 0xc3c18985f10882 0xc40a7807d0082) (w 0xfc08e811b0276 0xfe026809b0822 0x9440a780310299 0x104401f8c3500f6))) (q (q (w 0x5418985ec8063 0x1f400883630316 0x11fc02584e509b6 0x30d4126813d011a) (w 0x1044111803304d6 0xc42578a5c807f 0x5fc0138001007e 0xac0038231003e)) (q (w 0x5fc00f8231004e 0x24543f940278002 0x19540008231004e 0x600380010462) (w 0x16a4013c2bd1199 0x67c46b402b91a6 0xc657385ef113a 0x18ac0ca808f1881)))) (q (q (q (w 0x1f2c08184bd0396 0xf0446a8267090e 0x11400f858d0056 0xc4397891d02fe) (w 0x235400388d911a6 0xae0c180010462 0x1c940158c69004d 0x234c12180310e6e)) (q (w 0x1c46c820100a6 0x60c118800111aa 0x9ac09d867c804f 0x6440d6819b04ba) (w 0x278c48e8b4d13a2 0x22744f2873b0e5e 0x14c11182150222 0x8c446a87e10402))) (q (q (w 0x5fc022801f076a 0x446a800711b2 0xae01381830462 0x2364015830501dd) (w 0x8c400088d5000e 0x12f461940078306 0x86c56e81a3175e 0x7b42cd807b04a2)) (q (w 0x99c24389b303de 0xf043f0823111aa 0x11400f8007098a 0x8c400088d502fe) (w 0xea003c0270306 0x446a8007057a 0x611882010306 0x8c400085ef00ad)))))) (q (q (q (q (w 0x1eb40f9812c800f 0x5ac00387b9061a 0x4006813500ae 0x2a5c44e40018462) (w 0x41c22d881102ae 0x744324007883a 0x13bc07b401f9086 0x13741d0402789d2)) (q (w 0xe9c24d402b89ae 0x5c32989108063 0x25ea00bc30f0f7a 0x2be437587bd0ca6) (w 0xee56883150f7a 0xac11f833504f9 0x15cc02983170656 0x194c447830f0076))) (q (q (w 0x215400b86e30f7a 0x5e3de8653111e 0x1fcc015c6530f79 0xc3c00b870d04da) (w 0x5c504873c802f 0xee3758291002f 0xe7c00e864d0fd5 0x1ef401d83950736)) (q (w 0x12ec070403b8dd6 0x1cf201fc43f0876 0x5c3748a370306 0xee01d870d0dd6) (w 0xb72020c40b0161 0x13c42284047850e 0x1160bf80448093 0x1d7a025c02d0fe9)))) (q (w 0x74079404d805a 0x1de2a4835280eb 0x199a040c0bd05a1 0x2441584087844a) (w 0x24600982e0811b 0xa0a04bc02d02f9 0x998a9a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12281454644),(1,16711950460),(3,5131999340391242644598171198292040),(5,119860593524869),(6,15033679937),(8,119860593524871),(10,119860593524883),(11,108311694327940),(12,123709756711113),(14,139102516093015),(15,1139528365683712054),(16,15033663553),(18,16174981321),(19,1148549861341847756),(21,1121520012072370308),(22,2040039),(23,544757999522153730336105742449),(24,2150173130585465956271489454456860),(25,103915459944500),(26,8322211925),(27,500914421684389411279827512961182669799440),(28,38387564200847579160256567),(29,959346993972412540),(31,626462949731920448158346281013),(32,123709689569481),(33,4868352774344482827219505771724852),(34,15033565249),(35,671110017394835484),(36,972895730904850567),(37,9187451444437791719571),(38,9187478466036428816584),(39,999917878961758355),(41,1376296),(42,1261048031395102725),(43,136350046027841),(44,1860056470931382327),(45,1117002668415320073),(46,138554572144725),(53,136353737678968),(54,66498890031621679220834417),(55,7969925795479465107591),(56,14228103232),(57,1139528363938881564),(58,1139480532833984567),(59,13577312601638340780073),(63,1148557009844371552),(64,72544109484058575287402548),(65,968361341193584704),(66,968391031362994228),(67,76473118361778427094761673),(70,68009715093584563504480391),(72,77077212070959999209316404),(74,8855513638850856026253),(75,77077876509571710413684926),(76,38387859380282902230523945),(77,8117414155483543019572),(81,123154966773789),(86,1121520016971981000),(87,4685936913317500559415),(89,1139547059529613432),(93,1491011),(94,1966243),(95,136353669906485),(97,7181353014),(99,139103723774005),(101,7859236316688510255249),(103,54500457405776322641773450942004379652),(104,1013428127551529107),(106,123155906789520),(107,117107988783156),(111,117107988668468),(113,9150242665829321605160),(122,116556286443604),(123,131956026753228),(131,999917878962176135),(133,8302034751048126169245),(134,131955623403632),(135,9335025395928023670917),(137,69520614221783755847344273),(139,981897982155620454),(144,1148555357825917087),(145,968376734893375635),(146,812186592599899355134134648836),(148,12281348136),(149,116556622135398),(153,138551887863880),(154,10604478529),(155,123158724673601),(160,8117549295912521187534),(161,116560447348790),(162,616566683009074722633972899881),(170,111225861386506744732450857),(176,95119098552372),(179,139104932773974),(183,11073388584),(184,136354475016277),(185,42207857213996080662117167804149211144),(189,1121517267924459716),(194,2576128490155799620174094440783916),(195,16710533160),(196,123709488275657),(199,38387564200847578019323945),(201,89464532510094128935411720),(204,138552693170260),(205,846774597487591476),(209,11074183220),(211,77077322994646862515134621),(212,115457101804704690242060335),(213,774711505958502453),(215,1117019159009239113),(220,76774980719650129266786446),(223,138555176222816),(230,1139542661952872654),(231,572017632325591071),(237,8892267487368790024334),(239,38387564200849228897681488),(240,115461566394155387459608638),(247,549710363957796167558068674705),(249,1013428127953821748),(252,38387564200849228427616297),(254,102266259734690),(258,8302025744948517314766),(259,9335020892328060756020),(260,131951059410985),(261,1148538315798208669),(263,1697926885889548343),(264,123155906297921),(266,117108525670452),(267,1121528810580746294),(276,111225344864159681416273961),(278,8744716073670656098356),(280,16711606324),(285,15089945617330784911409),(287,544975691784421417),(299,1080987069898621072),(300,38387564205347329960124464),(301,12550823988),(303,12013690932),(306,544992185599729719),(307,139100905775156),(309,851275997957562420),(311,138548935098433),(312,1139514621251829812),(313,9335025395928627650612),(314,968361341596360756),(316,127558852305022),(317,7969952822025367101492),(318,1013431976379195590),(319,1139542110049198132),(325,138555175993397),(327,8523368657784919023751),(329,16643711061),(336,7859209280796557885492),(337,8302007728900404772999),(339,8117526774614707970100),(340,132506654711860),(342,15385156547615750807578),(346,1139538264241578036),(348,8080633274370178130068),(350,15503646772),(353,7379269648765816537155),(356,702644564997996597),(357,1040455223410860096),(359,972894630654926900),(361,1139514621251829917),(364,959370085729984564),(369,4685981958109330333737),(371,1139534415213011094),(372,16913170556),(373,1080981019094589574),(374,9372026980363044241609),(377,8117540287063797243956),(379,1148522919883980959),(381,123159530176565),(387,38387564200818438813548552),(389,262470492295739760873408970758),(392,896305396087570564),(394,124804368744580),(397,1148542163887808564),(398,12101528030948740333609),(399,5172559195142712139902418035023924),(403,9408979012007084335266),(404,7969961830873687990407),(409,954875284611965060),(417,13208440776058034905161),(418,8043748802220925706402),(430,15237582624166085582921),(434,1080990367828746281),(437,9335047914476721348704),(439,16912425024),(442,1139531116745236676),(447,34155954825249611298553864),(454,14093884491596093202487),(456,15053020595190753755202),(461,932334193106534532),(465,126458065264742),(470,111225344864159681416372293),(471,75263823593770421912248452),(474,123159530381408),(478,116561655931021),(480,138553498476640),(485,1080990367828877417),(486,279807698139001512914401435686),(487,120960709206217),(493,1139537163924217958),(498,12987079838376689000521),(503,1860043276791914551),(508,1720444884026400823),(514,170434436251703),(523,39881545947239462095957930867391234183),(547,111225344864155832655675433),(548,12101532530700077006889),(553,9408884439714182652111),(554,136905371418677),(556,9408852906269715611783),(582,8892253978219175354504),(590,3837386685926659776553),(614,569517707998579934007720591494),(635,4706053880109023385160557377232960),(648,1139537164662710374),(661,1004420928699408543),(665,138555175993429),(667,986407079945412756),(683,70126220951342822947627143),(684,15033663584),(694,8191322758108935544991),(704,1835164),(709,1720444884026400827),(711,4685968447862754230310),(713,37480722203628425615786028),(722,1135039063399170220),(727,1139528361589768256),(735,9372026984761090752713),(737,131957436235919),(742,463918595274367017),(745,1139529467276009619),(791,4685936918815998222391),(817,1787965337157812228),(823,126454307012705),(826,1860056469454905382),(840,130857387614409),(842,100066027905078),(843,3449129),(847,1116972980930379861),(849,1139514613868953628),(850,1819512527466643500),(854,1044959372659425413),(857,231451358846998),(860,3547447),(861,14942340130748496445506),(870,3252549),(882,14610298737421724516418),(883,954843394345042004),(884,80273342496832),(885,1134987379439861884),(886,1143994578694602878),(888,12581147876616525348872),(891,3449175),(894,139648446742625),(897,1121518367436087431),(902,963850593599782998),(904,3449191),(905,4058752127205888016406),(908,127007888842916),(910,819735405523927094),(914,3481969),(917,1824004582758588422),(922,9335065929974743187604),(926,1008886589873487968),(949,99136086636478846428848196),(961,7932987261437885997188),(967,8302025743298780012703),(985,138555109081141),(989,1013430327178879126),(990,131951194325124),(992,1139534415213011092),(993,1121518367436087494),(997,76473708756679523212951740),(1006,1121514519011033236),(1007,572010484829003831),(1009,9335052420825128099997),(1011,8117526762517597233299),(1016,1121518367436087446),(1020,968356937307963422),(1026,16643981409),(1061,572008835561562167),(1067,1135039063399170237),(1079,139102583201856),(1080,9187478468785342161058),(1083,9335065929974743187652),(1088,972895731307413637),(1089,227059285286982),(1091,118211795820692),(1095,1116972980930379896),(1133,4685981958111276752969),(1139,572008833883758614),(1141,13577312605488242360365),(1152,1540287703718486089),(1159,1720444884228038718),(1163,16912228405),(1164,1130524467246309524),(1165,38387564200843729393082399),(1166,3383679),(1169,69824827285535),(1174,139104931807296),(1176,977347095474798656),(1177,140204443664448),(1178,136897654390848),(1180,111225640025578959729721392),(1182,8302025743299115614367),(1184,15032909853),(1191,959367336615452819),(1198,13614165527149926465544),(1200,9335025395928627650708),(1202,8560262140434176327816),(1205,4401810305995681375456423547379846),(1207,3383655),(1210,15033876534),(1211,1013431976379195542),(1213,1116972980930379901),(1214,1540287703248609299),(1215,972894631594893460),(1218,9298240004618700071108),(1221,14905541226988472623148),(1225,1044959372659728548),(1232,3449161),(1240,1139528917520589001),(1241,1139531116677685405),(1247,3514711),(1248,2810167),(1250,572010482681298975),(1256,10920940906132697063462),(1257,170982581846078),(1258,3514697),(1262,14227873876),(1264,1017933926738911410),(1265,3547433),(1266,206716306792489),(1268,12101573072442572193833),(1269,8523395679382683246727),(1274,1044962122310475815),(1276,1720444884026351671),(1278,1396185707164516383),(1282,10603995200),(1283,1278049),(1286,16107044961),(1290,8191322758109539254407),(1294,99136086640974748803276808),(1300,972895731307806868),(1301,7674638264415529607304),(1307,1139534415213011140),(1308,8523409190731657134287),(1323,626464157218722869561510830228),(1326,16913170553),(1327,8855473099851636269140),(1328,1044962122310688903),(1329,12101573076290862874641),(1333,9187469457737461080260),(1334,1540287703248609302),(1335,549700692145365843257385468049),(1336,139103321391168),(1344,16643981343),(1353,623994323909315718777404965060),(1355,1139534415213011077),(1362,9335025395928628043977),(1371,1139547609955811424),(1373,1040453574143418569),(1376,1004420922859847710),(1378,53803619178460360269627444),(1382,990910129817288852),(1387,76774168810668620150923305),(1391,626464763231352861892646871202),(1395,206716307120201),(1396,227053312335894),(1398,999917878961037335),(1402,986407080079646870),(1404,1139543212446990500),(1413,70125667463443971732283528),(1414,16644735101),(1416,8560262142083443769477),(1425,170428664832031),(1433,569517707998579934010404946054),(1448,972895731307823254),(1450,119861063303365),(1454,38387564200843729929895953),(1455,227054990180374),(1459,188022327394359),(1460,137454457340082),(1462,1080990362527146057),(1465,1396185707835744278),(1473,76171182140351089174880404),(1477,1945624865596563518),(1482,8117540287063193264261),(1488,972895731106570390),(1493,1396185709312221239),(1496,9335178530960543547549),(1501,9335174015816043831444),(1503,972894631594926228),(1504,1400689310483095607),(1507,8560307180278673342613),(1508,1135030266232430748),(1510,8560329705974398238855),(1518,140203907670182),(1525,1071984270166999111),(1555,59243416400319521383055493),(1560,6494042131301458346120),(1561,626464157218677831915835392145),(1574,9150409306713055330424),(1576,76775645027646455489609894),(1584,9150598490336890331256),(1586,1117025213839540344),(1592,136349911810113),(1593,16644276344),(1599,138553498271829),(1605,631424986754742959875395149974),(1609,4685981958111478079561),(1610,139648580960353),(1616,136354475212865),(1617,314470925933311835586848497672),(1630,572010484828979255),(1634,16643694656),(1639,67102135271651103913197710),(1656,126458870415425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x14a04ec24f00a5 0x15f402940a182c2 0x2c62b980528157 0x14a05ac56100a5) (w 0x159c02940b78af2 0x30614e80528173 0x14a064c25300a5 0x19c02940d38496)) (q (w 0x186030805280cf 0x14a032c06500a5 0x71402940d98382 0x3860ce805281bb) (w 0x14a074c1a100a5 0x74c0d5405383d2 0x3ce0e982a481df 0x165428b856f0d3d))) (q (q (w 0x1b9c3de8017062a 0x17bc01dc6eb0076 0x1ef42b7897a81f3 0x5bc28d40fd8076) (w 0x4262fb803a820b 0x41201dc5f50075 0x3f400b83150212 0x1b9c0d187dc8223)) (q (w 0x84c08880ef0076 0x3e444785170a36 0x5e07e8017062a 0x145c28d821301dd) (w 0x3be058851a8077 0x14e200bc0170e19 0x1ef42d882790622 0x1ef405c86ed062a)))) (q (q (q (w 0x191c3ef86ec8173 0x61a07ec7bd0dd2 0xac39e41118b9a 0x8c438e402b81fa) (w 0x5c084888f0056 0x25a015c0f9002f 0x1eaa07cc2ff0b72 0x287207ec8ab09c2)) (q (w 0x426452876f00b6 0x7740db801b019d 0x1bdc34b897d13a2 0x268418e805f0676) (w 0x33e094884e8037 0x213c26280e514dd 0x1fcc5b3890114da 0xf405241198676))) (q (q (w 0x7444c403d8152 0x46e24f80f6814b 0xaa08ec2cb10c1 0x16fc1ea85571622) (w 0xd2c348855f0a1e 0x49e5998b50823f 0x2d428780e90d59 0x4c61a68328825b)) (q (w 0x131422f8335031d 0x4e620e87030202 0xbbc07589d30509 0xee2f3803a8277) (w 0x2eec2e980db002d 0x36e20e8126802f 0x5542ea83e90b25 0x29aa093c5a90a9e))))) (q (q (q (q (w 0xee2ba83250076 0x4f65aa84b91599 0x2c00880150055 0x2c40b7851e8017) (w 0x10f45df811a8023 0x25404f40158542 0x170c49c8237014e 0x27410d40958b4e)) (q (w 0x146203dc0e100f6 0x4a2070c59f01c2 0x8ec1c8411b8be6 0x2540338082827f) (w 0x219c430863f1916 0x51e2f5819a812b 0x29c03e808b01ed 0xfec07b403d807a))) (q (q (w 0x2a01ec03d080e 0x3c015407d811e 0x1e3a004c0130012 0x167c03d400f8082) (w 0x17c40c188ac8027 0x22e1dd885680f7 0x2b020a4c31b03f9 0x96c4f0414d82da)) (q (w 0x17c403d885a829f 0x1ec32288b880f7 0xc7a03dc5ef0be2 0x40450a415185fe) (w 0x484169802f02a7 0x2d5425d8605083a 0x8402282070416 0x234c59187af09e6)))) (q (q (q (w 0x17f439d86b90306 0x17cc1e580bd00f6 0x1162fd865d12ea 0x12ec3d181510129) (w 0x5b40a6875d042a 0x1cdc3928181140e 0x217c42c83eb0bfa 0x18142f9804510ce)) (q (w 0x1ec31385fb0cba 0x1ef2022c3cb017a 0x2b7a030c06100ce 0x2f420e89b1004e) (w 0x17ec022865d08ce 0x2a022c11b00f6 0x2c40294095894a 0x3ec01540bd82de))) (q (q (w 0x60c32183c08237 0x9bc4354121808a 0x19142f981f30bde 0x7f2022c07b008a) (w 0x35c09182d90142 0x4b405c40a18012 0x3e44f582710142 0x11420e8627001a)) (q (w 0x48e004807b0be6 0x8dc20980a90eb9 0xcb401480230302 0x163405c85d7054e) (w 0x27ac13887cb0142 0xfac0b687a301f2 0x48c42c886710be 0x107431385fb039a)))))) (q (q (q (q (q (w 0x1c942f980451576 0x2403d85fd0e6e 0xdbc0c183c08053 0x27404f40298052) (w 0x2e412b806700f2 0x56417b80fb07c2 0x118c2db862702a6 0x34033c00906a2)) (q (w 0x2aec01485b7012e 0x1e603d841d008a 0x1e43d1816d10bd 0xa42db809700ce) (w 0x1ec0228abb083a 0x9f451c80148053 0x2420e846508b2 0x19e06e8bcc802b))) (q (q (w 0x182c5b4825f0172 0x143c229851b16aa 0xa42a1812d02de 0x189c02285f3002a) (w 0x21aa00ac07b083a 0x17bc00a86430242 0xaa406c81488053 0x17cc0048bdd0a1e)) (q (w 0x1ec00a841d0052 0x118a00ac0150c96 0xcd40c1816d0ff2 0xa639c89d513d2) (w 0x52022c1130ad9 0x3ca03cc5fb01e6 0x443340978bf6 0xa0420e89e50052)))) (q (q (q (w 0x21aa014c01500f6 0xa601486430002 0xa404ec00110b1 0x212014c5f300f2) (w 0x10740148467020e 0xa62f785f300f6 0x17cc03c800110bd 0xc5c11f40298052)) (q (w 0x542f982a11452 0xcd4232841d08b2 0x2403d802904fa 0x1e60048326802b) (w 0x1e40c480150265 0x3200ac07b0052 0x3600a84f309be 0x189c006814d10bd))) (q (q (w 0x2a006c01509be 0x1f40534015827a 0xff40054029891a 0xa6064848d0052) (w 0x23c0ed84f1199d 0x1e6004810307fa 0x241a28b0b01ed 0x23e03588a480fb)) (q (w 0x2d428c409f835e 0x9e32380268143 0x842054c5111199 0x4a05cc64f0a56) (w 0x1140f7401385b6 0x116004842309d6 0x3de1fd84070015 0x325207cc0d31861))))) (q (q (q (q (w 0x21c4195852b004e 0x812013c00902f6 0x2a07dc4d709ba 0x2352089c4b9094e) (w 0x240fe4121900a 0x4b6004826a8247 0xe6a099c00912d5 0x241a2413d8012)) (q (w 0x5460048a568293 0x30ca0a9c00914dd 0x243c141578012 0x56e00483ae82b3) (w 0xc7a021c0090085 0x24003415d8012 0x2a5c16482e6800f 0x1ecc09080bf0f82))) (q (q (w 0x3ec08382ea8013 0x22dc20e84650f82 0x242fc8121096a 0x194409040098f66) (w 0x111a004c7b30012 0x15542d481b512ba 0x2bd40e68140817f 0x2572083c41d1742)) (q (w 0x1de03b82390362 0x173c18c84c70b25 0x11241f284fd11d6 0xfac36b87090e42) (w 0x11a42fc89dc8283 0x586378842e82bf 0x11b4234815f05f5 0x404083415f8012)))) (q (q (q (w 0x60c50387a3002e 0x57c00489dd02da 0x4f200bc9170bf2 0x190445441018092) (w 0x39408387ae827b 0x2e2c35c8b731646 0x211446688d905ca 0xb4060864f125a)) (q (w 0x41e320864f11a6 0x5c083864f05f5 0x22083c00902be 0x41c14541638516) (w 0x842083c009002e 0x2e401f41658206 0x1fc402580db000a 0x217c171884502ca))) (q (q (w 0xb446688d311b2 0x3ec0ad4005883a 0x1cd401fca97095a 0x2a002c41d000a) (w 0x12e26e80fb0956 0x5c0af80050515 0x22002c1070012 0x5c00282fb0c9e)) (q (w 0x1600480170516 0x5c002864102c5 0xf4c3e140058012 0xdd40e680870292) (w 0x10745528325079e 0x15d432782fb08de 0x5c00480050516 0xe2c2018208800b))))))) (q (q (q (q (q (q (w 0xc1c4f1805103ae 0x147c29381910e2e 0xc842d485490b3a 0x1422a8008802f) (w 0x19340c1828a810f 0x11412881528173 0x2e4004404589d6 0x31c2002c087000a)) (q (w 0x1c540ff89bf0232 0x23a448783431316 0x309a004c005118e 0x3134175833101d2) (w 0x21e4a7806101fe 0x4e043801302a5 0x4fc5ae80090edd 0x1edc43485a90b16))) (q (q (w 0x236c26886bb09a6 0x31c46f88f5114a 0x23f400288c711f6 0x31c2004c88d11d2) (w 0x1d2c4d081090026 0x213c262833b0012 0x21a4059809f015e 0x229446d84d30f6e)) (q (w 0x23ec06388df11ea 0x2647e8005118e 0x64c0a988830d25 0x49c0aa8c7103fe) (w 0x328c00d876f0e46 0xd4446805f0486 0x213c26884c50676 0x1edc059809f015e)))) (q (q (q (w 0x237c45288db09a6 0x1446388fb018e 0x23f447a88690012 0x1c7c1d6876a8013) (w 0xfa438a896f13aa 0x8a400d87228027 0x4c292401b8486 0x27c19d85a90012)) (q (w 0x31c46f88a50166 0x231c47a88fd11f6 0x23ec059806b000a 0x236c0474009800a) (w 0x2cc46f8009099e 0x23f447a88fb018e 0x262fb8005118e 0x69a009c50f0141))) (q (q (w 0x201403f40878082 0xa2004c7b30012 0x3194004402981c6 0x55a004c5f70242) (w 0x324c42c408f8976 0x211204fc86710c2 0x27c43640a1815e 0xe0018008813f)) (q (w 0x232205cc5f70b02 0x27c42f40c782ce 0x2449980c7005a 0xb443040db800a) (w 0xdd4037800a81c7 0x1d7427b832500df 0x174c0e787a30302 0x1b443685a910d6))))) (q (q (q (q (w 0x21ac41c84bb0c82 0x30423a80e310be 0x2405c80db0156 0x24063803510b6) (w 0x43c01d40e3800a 0x2423a80b90976 0x216c07180db10d6 0x1400480c7006a)) (q (w 0xb467840db90ce 0x324c060883e81c7 0x30405040e98c5e 0x28607180e9113a) (w 0x2adc074c18301b5 0x2406380db0142 0x60c0df40a1800a 0x36c00480a101ff))) (q (q (w 0x41e1fb800a8143 0xcd43b3838912ca 0x1f8c4df8b6702fe 0x2eac3d784c50d6e) (w 0x2364422891b0072 0x190403680650306 0x2ac00280c70976 0x3fc00484750182)) (q (w 0x2e406d80e30142 0x2e5401d40398012 0x15436681248077 0xfa433d86d50dca) (w 0x9641bf8b5f099e 0x17c19d854911b6 0x2334467887b156e 0x11d401d4055805a)))) (q (q (q (w 0xd402a803b913a 0x12ec00280c70486 0x49a02ac009037e 0x54c0ff835d0e3e) (w 0x9640b984c5099e 0x21ec121862711b6 0x17c1b088cd0a92 0xec0df802d156e)) (q (w 0x3c407688450f5e 0x6fc25d805501ca 0x1406380b901d2 0xe606d80390012) (w 0xd401c80e91159 0x160028009018e 0x1406d818311a5 0x2b5c47140038006))) (q (q (w 0xf8c161801a800b 0x16a446d84c50a1a 0xe2fb80028037 0xc01cc64d10d5) (w 0x2201dc5f70012 0x2414580030c9a 0x2272001c03b0306 0xa004c0250ca6)) (q (w 0xf6c47040038be6 0x1e5400e87888077 0x23c41fc886280ab 0x6a2036c5830186) (w 0xb9a050c72f123a 0x2ae51b8a9702b2 0x2e6436800d10b9 0x30645e800d11b1)))))) (q (q (q (q (q (w 0x5200fc01f10a1 0xaa00ac079008a 0x12dc04a40458546 0x2384054878c80f3) (w 0x21e1058086812b 0x28aa054c403020d 0x26cc00740c381a6 0x296052889a801f)) (q (w 0x36e3cb800d0f11 0x47a03dc07b1175 0x34623582ed01a2 0x2a071c7bb0095) (w 0x2ec2005c2b90196 0x53a065c00304ce 0x52072c1230006 0x560018103057a))) (q (q (w 0x235c46481f304dd 0x2d9a074c0030306 0x2f044df85a717d6 0xec28782850d6e) (w 0x9405888a704ca 0x3a407882e5088a 0x16a410785fc81db 0x2b9a083c5450207)) (q (w 0x1c6402c88a70e5e 0x3b447b81070076 0xc0b780e9088a 0x60c32588d680b3) (w 0x229a076c05911fe 0xfbc3dc8055010e 0x1cbc35c8b2302ee 0x235c2a285fd0e76)))) (q (q (q (w 0x14a02ac8ff088a 0xb6404080dd14c2 0xeec2d28857041a 0x143c05a8013020a) (w 0x3b447b80550076 0x11140c1816f00b2 0xa04079800301d2 0x4a400f403b8bf6)) (q (w 0x7e000801e80ab 0xc07484450076 0x1941c3403b90d6 0x21423380b7069a) (w 0x83a02cc003064a 0x2bb429240658b52 0x1d2c35c8711050a 0x10e40cd40878ea2))) (q (q (w 0xb6430f8b6881bb 0x16409b40e984be 0x35c07d800681db 0x13ec3e084ad08ca) (w 0xec42c800301da 0x374312400780b2 0x250435140598006 0x16406586510042)) (q (w 0x2c457c85e10bd2 0xc0b785950022 0xa3c032878c8023 0x119402387910eea) (w 0x2c8c32d87c103e6 0x17f439d86b902ee 0x3420e85fb0856 0xc07440478006))))) (q (q (q (q (w 0x164033808080b3 0x150c5b6850f0026 0x166001841d02de 0x23640f9817701b5) (w 0x3400e80470306 0x1c01d801100b2 0x17ec32d40478006 0x24f2032c00d09f6)) (q (w 0x2843d1803707c6 0x16a4531813b13f2 0x28dc08e8867062e 0x194036885f095a) (w 0x1cbc48e800d003a 0x1cdc392873913aa 0xec00880590bfa 0x11c05c8047000e))) (q (q (w 0x4a2003c03b003a 0xcac022400d8006 0x2a5c2328a3701ae 0x10740c188450f82) (w 0x3441c80118006 0x21da003c03b000e 0x60c2d7400d88e2 0x264c2f3800d117a)) (q (w 0x10ac0528325016e 0xec00e800702de 0x84437400d8006 0x2be423d85e704e6) (w 0x1c0b786510162 0x341b0803b0bf6 0x51c13940218006 0xde001821504ce)))) (q (q (q (w 0x142c0698093014d 0x1f9c017803700c2 0x1d9410a8267011e 0x23140bb817f00e6) (w 0x22f41b58003003a 0x5bc59187ad0306 0x2314573873b0d72 0x842d78003003a)) (q (w 0x1c01d842b001a 0x1e001800700aa 0x352006c281012d 0x85403c806f0092) (w 0xf3c192808508ce 0xc0c488871362 0xbe00680068043 0xbc010809d107d))) (q (q (w 0x2010c0030076 0x85400a40458006 0x5b43d18a070006 0xd8441c81810eba) (w 0x840038183001a 0x4008400780ca 0x2ac42f400d8006 0x1c017800d1072)) (q (w 0xbc00f40078076 0xec00e800710ba 0xc0c340078006 0x1c07f88fa801b) (w 0x4c41c3401190d6 0xc94042834d0aea 0x220200ac00308d2 0xcac151401d81be)))))))) (q (q (q (q (q (q (q (w 0x119451b80d7111e 0x7e46a87c1152e 0x2012010c03f0f81 0x1c00f802f800e) (w 0x7e0018011083a 0x11a420e8273140d 0x8c4422403b8006 0xec0108558807f)) (q (w 0x107400f846904e6 0x33a00fc0030022 0x1ac45288df015e 0x18404640218006) (w 0x4cc0a5800b02a2 0x12b413380370fce 0x1dbc63882150006 0xad4491817f0f6e))) (q (q (w 0xaf405a884f020a 0x235432880210a1e 0x23ec00f88c70306 0x2e001816f000e) (w 0x2c47e802f00fd 0x2e003886911f6 0x2584065822d0885 0xc25d821504ce)) (q (w 0x2c02280f28043 0x82003c00710d2 0xc25d82151232 0xc0c380068017) (w 0x2274317883e8043 0x7e4433402f913e 0x2c34a40378c5e 0xdc118883f08ea)))) (q (q (q (w 0x6043b440378006 0x15d402183750152 0xdc44f8475064a 0x28a01bc003005a) (w 0x2c1ba878b0152 0x11d419285750086 0xc3278037113a 0xd840c1809e806f)) (q (w 0xfa01dc627005a 0xdc01d88cd0b9a 0x31c01680210c9a 0x44003864f003e) (w 0x190437e40218006 0x2e09e84750016 0x2e005864f156d 0x214a01bc0030221))) (q (q (w 0xdc32080030462 0x31c00880210016 0x238a005c007003e 0x44010800b0c82) (w 0x17bc003c007005a 0x4c045851a8017 0x5bc0038613016a 0x3dc08540118006)) (q (w 0x57403080c2803f 0x139c10a84af0122 0xc00e40218006 0x4c0088b82803b) (w 0x5bc00386130a1e 0x3282008c003042a 0xde00588690016 0x14402d80c90179))))) (q (q (q (q (w 0x7cc639403b8006 0xc00588c7006e 0xb9432588fc807f 0xb6415c8028808f) (w 0x462014c003042a 0xa401982851382 0x5fc3b7805718e2 0xfc00180f1114a)) (q (w 0xdc0b7804700d6 0xda2019c0030016 0x1d0436a86150062 0xec29f833515d2) (w 0x176415f812d01b2 0x31c40bb876f0052 0x134426787b702fe 0x23f418b88e71246))) (q (q (w 0x4c32580ef0b1a 0x11c01988df0a1e 0x2ec003842b0162 0x2294474816f0502) (w 0x2c035803f01e2 0x4e001803709f6 0x23f41058c610041 0x12bc00888df015e)) (q (w 0x5fc02b8c710ede 0x1ac01f88a50026 0x2c43480370016 0x119407189768023) (w 0x4414080f28027 0x44000884e8023 0x2c43480030016 0x4e408d84cc8003)))) (q (q (q (w 0x9d408081128017 0x46001841d05e6 0x5dc0b5878b0f5e 0x4234801d0306) (w 0xac02781348043 0x2b40f9804b0e06 0x11a400e80150042 0x2010c0030002)) (q (w 0x194c45e4029801a 0x22f2018c0010306 0x51446581830c92 0x8442180290062) (w 0x443d140218002 0x5e44e2877f0023 0x21b441c8861036a 0x194c323801d10be))) (q (q (w 0xa4000802d08d2 0xc6010885d0042 0x1dd2008c4690021 0x5e43c8403382f2) (w 0x271400880330016 0x11a400e802d083a 0xce0da8001002a 0x163c177800b0f5d)) (q (w 0x6d401988d30b52 0xd94234801d083a 0x2e000802d002a 0x23340b680110cdd) (w 0x11a400e802d0016 0xbbc2c7400b8002 0x20c0da85a90f46 0x2c009811d10ce)))))) (q (q (q (q (q (w 0x541b28469003a 0x42005c001005a 0x534026401182da 0x13ec01380111792) (w 0x54234801d0c26 0x4600580070002 0x4e000864910d9 0x2c009801110bd)) (q (w 0x20e401080290062 0x2e010885d0042 0x2332008c0090001 0xb400885cd0ca6) (w 0x2c0008029197a 0x1734466401185ca 0x640204013805e 0x419285750086))) (q (q (w 0x228c46980158006 0xa2435c8751121e 0x32f407885cd036a 0x85429b801e8033) (w 0x5fc262878d0ed2 0x64466884b02ee 0xb9465e8001005a 0x11d400940198006)) (q (w 0x4465e801908e6 0x2c000802d05ca 0x60c00440118052 0x400580290b9a) (w 0x94002864b19e2 0x440148001005a 0xcd420b40098016 0x127410a802b1792)))) (q (q (q (w 0x15244bf827b14d6 0xb3c4c288d30bce 0xc942ba8043002a 0xc00080070c26) (w 0x14324889c8027 0x401681830026 0x2c2e680090022 0x11d409b40058052)) (q (w 0x42e6800508e6 0x2332002c00b0052 0x4447181830c92 0x16000802d000a) (w 0x25fa004c001042e 0x6c4294011842a 0x5dc3be84af0c92 0x21142398015107e))) (q (q (w 0x2442685490306 0x10ac0148005108e 0x160058001005a 0xa442c85cd10c1) (w 0x26000802d004a 0x281a009c00b000a 0x15d454985e70022 0x1c3098475064a)) (q (w 0xcd442c80030002 0x17344338549093a 0xa4009800b000a 0x14000802d10c2) (w 0x24c400a885e800f 0x42fd842b10b2 0xa400580090b9a 0xb44308005000e))))) (q (q (q (q (w 0x1441c80050002 0x600180010462 0x452e4005961a 0x26000885a800f) (w 0x20140c1800b8be2 0x440c180388023 0x60c00080708027 0x42009ca0d0026)) (q (w 0x31a00ac003030e 0x1a40154019806a 0x9d4502401b80c6 0x26cc502401d8006) (w 0x1d7400e801b00fa 0x11bc32c80170302 0x242e484fb0032 0x17d40da86270aea))) (q (q (w 0x281c01688610012 0x6e2fa8934802f 0x163a00bc009002e 0x7624b8499030a) (w 0x58418580e70e25 0xb3408a82ac803f 0x198c35e86a50d0e 0x7c06680c50e56)) (q (w 0x740a081df098e 0x2fc19c833f047a 0x17c1e6816d00ee 0x6d4431885907d6) (w 0xd9409780030b52 0x242e48017005a 0xb443080090bea 0x6c0044017940e)))) (q (q (q (w 0x4405d8015002e 0x60c41c81830026 0x4e001819a8023 0x99a00ac00304b5) (w 0xc11840178006 0x7600182748037 0x2b1200fc00304fd 0xc04d40218006)) (q (w 0x9e0018104804b 0x5c2001c00302dd 0xed2014c8cd005a 0x31fa017c0110002) (w 0x400888ad0c9a 0x44469802f11aa 0x194400388fa8063 0x1aca003c0310ca6))) (q (q (w 0x12019c2e501d6 0x1600380310ca6 0x3a003c5f110b5 0x14086400f896a) (w 0x193c02e40358002 0x22d4018803511ea 0xa2002c001000a 0x3446a402985c6)) (q (w 0x12017c011005e 0xbc00088ad0052 0xa6008885f0022 0x17c41c680fd010d) (w 0x11142d485450276 0x1c23583a305ca 0xbe00080050052 0x1edc434800f18e1))))))) (q (q (q (q (q (w 0x22dc2fa88fb1502 0xa40068001005e 0x2c0818004801f 0x3c00285c90796) (w 0x12005c0010746 0x3443482e503c2 0x2240dc400f8016 0x1014030802b007a)) (q (w 0x5c4d9801d004a 0x1edc63884e1096a 0x1ae40bf876f0066 0xb9400787510e96) (w 0x189c2e488fb10d2 0xa400680050016 0x400588b70bea 0x54009400b801a))) (q (q (w 0x17c444c400f8246 0x27d44fe40138002 0x6b433a40178276 0x1cbc10785a70a76) (w 0x48c00a8020803b 0x21ac3ae80e101f2 0x298c00b801d0f46 0x1cec39c86b913aa)) (q (w 0x2f1c009855115ce 0xccc01183bd062e 0x400185190776 0x1724014862701a2) (w 0x143c05a8027000a 0x39408b40138016 0x14e429d835101b2 0x36400740158a42)))) (q (q (q (w 0x89c029400f803e 0x38400a800f18a2 0x2f1c006801311f6 0x14641dd83330046) (w 0x189c06880010006 0x9c00285c90052 0x2c34005850f016a 0x262001c001001a)) (q (w 0x42f888af14be 0x1c00180050b92 0x5dc04a40078002 0xc002801105c6) (w 0x3e0df88fa8017 0x44003800b14e2 0x3cc00140078052 0x17bc003c007005a))) (q (q (w 0xc00082e30256 0x1a001c005000e 0x4001885b0bea 0x22ac03a81988007) (w 0x1e00185f10002 0x2e000800d116d 0x17d417480190165 0x2c0008003001b)) (q (w 0xb8c42d400b800e 0x32009c00101ea 0x2c00380130002 0x22da001c0050006) (w 0x30446a400580f6 0x2e2fa8004800f 0xc00085f10009 0x3c000800a801b))))) (q (q (w 0xc00388fd0c8a 0x141498011001a 0x31fa002c0030002 0x1400188d90c82) (w 0x1e0088001115a 0x22ec008864f0a65 0x1c00180050002 0xe00280070c92)) (q (w 0x1600180010285 0x213c2fa864f10a1 0x21140008841000a 0x114000c0110006) (w 0x3312002c0090007 0x400d80050006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h12 h16 h28 h44 h58 h59 h64 h92 h96 h114 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4019 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1080 21),Z2049,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨Z291,Z4090,Z291,Z291⟩,Z1341,(R u37 Z2278 37),Z3436⟩,⟨Z556,(R Z1601 u96 96),(R u128 Z2467 128),Z3746⟩,⟨(R u16 (R u12 Z795 12) 16),Z1865,(R u37 (R u21 Z2710 21) 37),Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4037,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u121 Z2100 121),(R u128 Z3198 128)⟩,⟨⟨(R Z401 u80 80),Z4108,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R u92 (R Z1441 u76 76) 92) u96 96),Z2358,Z3519⟩,⟨Z651,(R u114 Z1750 114),Z2594,Z3827⟩,⟨(R u114 Z925 114),(R u101 (R Z1904 u69 69) 101),(R u114 Z2798 114),Z3965⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1199,(R Z2168 u122 122),(R u128 Z3291 128)⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,Z1501,Z2379,Z3614⟩,⟨Z714,Z1785,(R Z2646 u123 123),Z3873⟩,⟨Z969,(R u101 Z1940 101),Z2854,Z3983⟩⟩,⟨⟨⟨Z173,(R Z4072 u96 96),Z173,Z173⟩,(R u121 Z1274 121),(R Z2221 u123 123),Z3318⟩,⟨⟨(R Z506 u76 76),Z4152,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1557,Z2415,Z3661⟩,⟨(R Z774 u80 80),Z1818,(R u114 Z2677 114),Z3906⟩,⟨(R u92 Z1020 92),Z2009,(R u121 Z2939 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4023,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),Z2053,(R u121 Z3138 121)⟩,⟨⟨Z331,Z4095,Z331,Z331⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2311 101),Z3446⟩,⟨(R Z560 u76 76),Z1659,(R u128 Z2475 128),Z3759⟩,⟨(R u85 (R u65 Z862 65) 85),Z1869,(R u101 (R u85 Z2745 85) 101),Z3951⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),Z2112,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4113,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1449 21),Z2365,Z3545⟩,⟨(R Z668 u69 69),(R u114 Z1754 114),(R (R Z2618 u49 49) u59 59),Z3831⟩,⟨(R u114 Z929 114),(R u37 Z1908 37),Z2811,Z3969⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1203,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 Z3296 128)⟩,⟨⟨(R u12 Z472 12),Z4131,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1515,Z2388,Z3620⟩,⟨(R Z719 u80 80),Z1798,Z2654,Z3881⟩,⟨Z980,(R u37 Z1960 37),Z2859,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z180,(R Z4076 u96 96),Z180,Z180⟩,Z1288,Z2252,Z3327⟩,⟨⟨(R u12 Z516 12),Z4156,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1563,Z2420,Z3668⟩,⟨(R u16 (R u12 Z782 12) 16),(R Z1840 u44 44),Z2681,Z3911⟩,⟨Z1038,Z2023,(R u121 Z2943 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),Z2057,Z3155⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,(R u92 Z1372 92),(R u101 Z2322 101),Z3505⟩,⟨(R u16 (R u12 Z576 12) 16),(R u101 (R u65 Z1698 65) 101),(R u114 Z2580 114),Z3787⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),Z2768,Z3957⟩⟩,⟨⟨⟨Z87,Z4046,Z87,Z87⟩,(R u85 Z1170 85),Z2148,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1481 85),Z2369,Z3574⟩,⟨(R u16 Z674 16),(R u114 Z1758 114),Z2627,Z3859⟩,⟨Z943,(R u101 Z1932 101),Z2837,Z3974⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,Z1224,(R (R Z2196 u41 41) u59 59),(R u128 Z3304 128)⟩,⟨⟨Z484,Z4136,Z484,Z484⟩,Z1533,Z2399,Z3641⟩,⟨Z761,Z1808,Z2664,Z3886⟩,⟨Z985,(R u101 Z1985 101),(R Z2881 u64 64),Z3992⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4080,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u92 Z1316 92),Z2260,Z3337⟩,⟨⟨(R u12 Z522 12),Z4160,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1573,Z2426,Z3708⟩,⟨(R u16 Z786 16),(R Z1844 u44 44),(R u114 Z2685 114),Z3916⟩,⟨(R u85 Z1062 85),Z2035,(R u58 (R u57 Z2949 57) 58),Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,Z4033,Z35,Z35⟩,(R u85 Z1112 85),Z2062,(R u128 Z3187 128)⟩,⟨⟨(R Z352 u69 69),Z4103,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u92 Z1422 92),Z2340,Z3512⟩,⟨Z645,Z1723,(R (R u114 Z2589 114) u122 122),Z3793⟩,⟨(R Z908 u50 50),(R u101 Z1892 101),(R u114 Z2792 114),Z3961⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4050 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2161,Z3251⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1490 85),Z2373,Z3579⟩,⟨Z702,Z1771,(R Z2641 u123 123),Z3863⟩,⟨Z956,(R u101 Z1936 101),Z2850,Z3979⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4067 u96 96),(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1234 u96 96),Z2214,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,Z1545,Z2411,Z3654⟩,⟨Z767,Z1813,(R Z2671 u50 50),Z3900⟩,⟨(R Z1013 u28 28),(R u101 Z1996 101),(R u128 Z2887 128),Z3996⟩⟩,⟨⟨⟨Z285,Z4084,Z285,Z285⟩,(R u92 Z1326 92),(R Z2273 u76 76),Z3420⟩,⟨⟨Z550,Z4164,Z550,Z550⟩,Z1596,Z2432,Z3721⟩,⟨(R u16 (R u12 Z790 12) 16),Z1853,(R u114 Z2689 114),Z3943⟩,⟨(R u85 Z1069 85),Z2045,(R u58 (R u57 Z2956 57) 58),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4020,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),Z2050,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨Z293,Z4091,Z293,Z293⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2304 101),Z3437⟩,⟨Z557,(R u16 Z1609 16),(R u128 Z2469 128),Z3752⟩,⟨(R u16 (R u12 Z796 12) 16),Z1866,(R u37 (R u21 Z2716 21) 37),Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R u128 Z3199 128)⟩,⟨⟨Z402,Z4110,Z402,Z402⟩,(R u92 (R Z1444 u76 76) 92),Z2359,Z3521⟩,⟨Z656,Z1751,Z2613,Z3828⟩,⟨Z926,Z1905,Z2799,(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1200,(R Z2169 u122 122),(R u128 Z3292 128)⟩,⟨⟨(R u12 Z462 12),Z4128,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1504,Z2381,Z3616⟩,⟨Z715,Z1788,Z2647,Z3874⟩,⟨Z971,(R u101 Z1941 101),Z2855,Z3984⟩⟩,⟨⟨⟨Z174,(R Z4073 u96 96),Z174,Z174⟩,(R u121 Z1277 121),(R Z2222 u123 123),Z3321⟩,⟨⟨(R Z507 u76 76),Z4153,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1559,Z2416,Z3663⟩,⟨(R Z775 u80 80),Z1822,Z2678,Z3907⟩,⟨(R u92 Z1023 92),Z2011,(R u121 Z2940 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4024,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1105 85),Z2054,(R u121 Z3143 121)⟩,⟨⟨Z333,Z4096,Z333,Z333⟩,(R u92 Z1368 92),(R u101 Z2316 101),Z3488⟩,⟨(R Z562 u76 76),(R u37 (R u1 Z1666 1) 37),(R u128 Z2478 128),Z3762⟩,⟨(R u85 (R u65 Z868 65) 85),Z1870,(R u101 (R u85 Z2746 85) 101),Z3952⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),Z2117,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4114,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u21 Z1455 21),Z2366,Z3564⟩,⟨(R Z669 u69 69),(R u114 Z1755 114),(R Z2619 u59 59),Z3832⟩,⟨Z930,(R u37 Z1910 37),Z2813,Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 Z3298 128)⟩,⟨⟨(R u12 Z473 12),Z4132,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1516,Z2390,Z3632⟩,⟨(R Z720 u80 80),Z1799,Z2655,Z3883⟩,⟨Z981,(R u37 Z1971 37),Z2866,(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z183,(R Z4077 u96 96),Z183,Z183⟩,Z1305,Z2254,Z3328⟩,⟨⟨(R u12 Z518 12),Z4157,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1566,Z2421,Z3670⟩,⟨(R u16 (R u12 Z783 12) 16),Z1841,Z2682,Z3912⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2028,(R u121 Z2944 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),Z2058,Z3158⟩,⟨⟨Z343,Z4100,Z343,Z343⟩,(R u92 Z1373 92),Z2325,Z3508⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),(R u114 Z2583 114),Z3789⟩,⟨Z894,(R u101 Z1889 101),(R Z2778 u50 50),Z3958⟩⟩,⟨⟨⟨Z88,Z4047,Z88,Z88⟩,(R u85 Z1171 85),Z2152,(R u128 Z3239 128)⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1482 85),Z2370,Z3575⟩,⟨(R u16 Z683 16),Z1760,Z2630,Z3860⟩,⟨Z944,(R u101 Z1933 101),Z2838,Z3975⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4064,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1227,Z2205,(R u128 Z3307 128)⟩,⟨⟨Z491,Z4137,Z491,Z491⟩,Z1536,Z2401,Z3642⟩,⟨Z764,Z1809,Z2665,Z3896⟩,⟨Z989,(R u101 Z1986 101),(R Z2883 u64 64),Z3993⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4081,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u92 Z1317 92),Z2261,Z3339⟩,⟨⟨Z528,Z4161,Z528,Z528⟩,Z1591,Z2427,Z3715⟩,⟨(R u16 Z787 16),Z1845,(R u114 Z2686 114),Z3917⟩,⟨(R u85 Z1065 85),Z2042,(R u58 (R u57 Z2950 57) 58),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4034,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,Z2063,(R u128 Z3188 128)⟩,⟨⟨(R u16 Z371 16),Z4104,(R u16 Z371 16),(R u16 Z371 16)⟩,(R u92 Z1424 92),Z2351,Z3514⟩,⟨Z647,Z1727,(R (R u114 Z2591 114) u122 122),Z3816⟩,⟨Z920,(R u101 Z1894 101),Z2794,Z3962⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R Z2164 u122 122),Z3252⟩,⟨⟨(R u65 Z449 65),Z4123,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1493 85),Z2374,Z3591⟩,⟨Z703,Z1773,(R Z2642 u123 123),Z3864⟩,⟨Z959,(R u101 Z1937 101),Z2851,Z3980⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4068 u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u121 Z1265 121),(R Z2217 u123 123),(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨Z503,Z4149,Z503,Z503⟩,Z1546,Z2412,Z3656⟩,⟨(R Z771 u80 80),Z1814,(R u114 Z2674 114),Z3901⟩,⟨(R Z1014 u28 28),(R u101 Z1997 101),(R u128 Z2893 128),Z3997⟩⟩,⟨⟨⟨Z287,Z4085,Z287,Z287⟩,(R u92 Z1328 92),(R Z2274 u76 76),Z3432⟩,⟨⟨Z551,Z4165,Z551,Z551⟩,Z1597,Z2435,Z3722⟩,⟨(R u16 Z792 16),Z1854,Z2690,Z3944⟩,⟨(R u85 Z1073 85),Z2046,Z3052,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4021,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z2051,(R u121 Z3132 121)⟩,⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2307 101),Z3439⟩,⟨Z558,(R u16 Z1614 16),Z2472,Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),Z1867,(R u101 (R u85 Z2736 85) 101),Z3949⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4039,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨⟨(R Z403 u80 80),Z4111,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R u92 (R Z1445 u76 76) 92) u96 96),Z2361,Z3524⟩,⟨Z657,(R u114 Z1752 114),(R (R Z2615 u49 49) u59 59),Z3829⟩,⟨(R u114 Z927 114),(R u37 Z1906 37),Z2803,Z3967⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1201,Z2170,(R u128 Z3293 128)⟩,⟨⟨(R u12 Z463 12),Z4129,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1511,Z2382,Z3618⟩,⟨Z717,Z1796,Z2652,Z3875⟩,⟨Z972,Z1957,Z2856,Z3985⟩⟩,⟨⟨⟨Z177,(R Z4074 u96 96),Z177,Z177⟩,(R u121 Z1280 121),Z2250,Z3322⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1560,Z2417,Z3665⟩,⟨(R u16 (R u12 Z778 12) 16),Z1831,Z2679,Z3908⟩,⟨Z1027,Z2016,(R u121 Z2941 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),Z2055,(R u121 Z3144 121)⟩,⟨⟨Z334,Z4097,Z334,Z334⟩,(R u92 Z1369 92),(R u101 Z2317 101),Z3495⟩,⟨(R u16 (R u12 Z566 12) 16),(R u37 (R u1 Z1672 1) 37),(R Z2483 u80 80),Z3763⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1878 37),Z2753,Z3954⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),Z2135,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1470 u25 25) u61 61),Z2367,Z3570⟩,⟨(R Z670 u69 69),Z1756,(R (R Z2620 u49 49) u59 59),Z3854⟩,⟨Z936,(R u37 Z1911 37),Z2814,Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 Z3301 128)⟩,⟨⟨(R u12 Z474 12),Z4134,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1526,Z2392,Z3635⟩,⟨(R Z721 u80 80),Z1800,Z2656,Z3884⟩,⟨Z982,(R u37 Z1972 37),Z2869,Z3989⟩⟩,⟨⟨⟨Z186,(R Z4078 u96 96),Z186,Z186⟩,(R (R Z1309 u25 25) u28 28),Z2255,Z3333⟩,⟨⟨(R u12 Z519 12),Z4158,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1571,Z2424,Z3680⟩,⟨(R u16 (R u12 Z784 12) 16),(R Z1842 u44 44),Z2683,Z3914⟩,⟨(R u85 Z1060 85),Z2030,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),Z2060,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z344,Z4101,Z344,Z344⟩,(R u92 Z1375 92),Z2329,Z3509⟩,⟨(R Z640 u5 5),(R u101 (R u65 Z1704 65) 101),(R u114 Z2586 114),Z3791⟩,⟨Z897,(R u101 Z1890 101),(R u114 Z2790 114),Z3959⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,Z2154,(R u128 Z3240 128)⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),Z2371,Z3577⟩,⟨(R u16 Z684 16),Z1765,Z2636,Z3861⟩,⟨Z945,(R u101 Z1934 101),Z2839,Z3977⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4065 u96 96),(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1230 u96 96),Z2207,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,Z1543,Z2404,Z3652⟩,⟨Z765,Z1810,Z2666,Z3897⟩,⟨(R Z1010 u28 28),(R u101 Z1987 101),(R Z2884 u64 64),Z3994⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4082,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1322,Z2263,Z3341⟩,⟨⟨Z531,Z4162,Z531,Z531⟩,Z1592,Z2428,Z3716⟩,⟨(R u16 (R u12 Z788 12) 16),Z1846,(R u114 Z2687 114),Z3940⟩,⟨(R u85 Z1066 85),Z2043,(R u58 (R u57 Z2952 57) 58),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4035 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,(R u121 Z2093 121),Z3192⟩,⟨⟨Z395,Z4105,Z395,Z395⟩,(R u92 Z1429 92),Z2353,Z3515⟩,⟨Z648,(R Z1737 u50 50),(R (R u114 Z2592 114) u122 122),Z3823⟩,⟨(R u114 Z922 114),(R u101 Z1895 101),(R u114 Z2796 114),Z3963⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1195,(R Z2166 u122 122),Z3257⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1496,Z2375,Z3603⟩,⟨Z705,Z1774,(R Z2644 u123 123),Z3866⟩,⟨Z962,(R u101 Z1938 101),Z2852,Z3981⟩⟩,⟨⟨⟨Z160,(R Z4069 u96 96),Z160,Z160⟩,(R u121 Z1268 121),(R Z2219 u123 123),(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨Z504,Z4150,Z504,Z504⟩,(R Z1550 u96 96),Z2413,Z3658⟩,⟨(R Z772 u80 80),Z1815,(R u114 Z2675 114),(R Z3903 u96 96)⟩,⟨(R Z1015 u28 28),(R u101 Z1998 101),(R u128 Z2899 128),Z3998⟩⟩,⟨⟨⟨Z288,Z4086,Z288,Z288⟩,Z1331,(R Z2275 u76 76),Z3433⟩,⟨⟨Z554,Z4166,Z554,Z554⟩,Z1598,(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨(R u16 Z793 16),Z1856,Z2693,Z3945⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2047,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),Z2052,(R u121 Z3137 121)⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2310 101),Z3445⟩,⟨(R Z559 u76 76),(R (R Z1628 u28 28) u64 64),(R u128 Z2473 128),Z3758⟩,⟨(R u21 (R u1 Z842 1) 21),Z1868,(R u101 (R u85 Z2742 85) 101),Z3950⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u121 Z2109 121),Z3211⟩,⟨⟨(R Z404 u80 80),Z4112,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),Z2362,Z3525⟩,⟨(R Z666 u69 69),Z1753,(R (R Z2616 u49 49) u59 59),Z3830⟩,⟨(R u114 Z928 114),(R u37 Z1907 37),Z2806,Z3968⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1202,Z2188,(R u128 Z3295 128)⟩,⟨⟨(R u12 Z471 12),Z4130,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1513,Z2385,Z3619⟩,⟨(R Z718 u80 80),Z1797,Z2653,Z3880⟩,⟨Z979,(R u37 Z1959 37),Z2858,Z3986⟩⟩,⟨⟨⟨Z179,(R Z4075 u96 96),Z179,Z179⟩,Z1282,Z2251,Z3325⟩,⟨⟨(R u12 Z515 12),Z4155,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1562,Z2418,Z3666⟩,⟨(R u16 Z781 16),(R Z1839 u44 44),Z2680,Z3909⟩,⟨(R u92 Z1029 92),Z2017,(R u121 Z2942 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),Z2056,(R u121 Z3150 121)⟩,⟨⟨Z335,Z4098,Z335,Z335⟩,(R u92 Z1370 92),(R u101 Z2320 101),Z3498⟩,⟨(R u16 (R u12 Z570 12) 16),(R u101 (R u65 Z1692 65) 101),(R u121 (R u114 Z2516 114) 121),Z3784⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1882 37),Z2767,Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R (R Z2139 u41 41) u44 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1475 85),Z2368,Z3572⟩,⟨Z671,(R u114 Z1757 114),Z2626,Z3858⟩,⟨Z941,(R u37 Z1913 37),Z2815,Z3972⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1220,(R (R Z2195 u44 44) u59 59),(R u128 Z3302 128)⟩,⟨⟨(R u12 Z475 12),Z4135,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1532,Z2394,Z3639⟩,⟨(R Z723 u80 80),Z1801,Z2657,Z3885⟩,⟨Z983,Z1983,(R Z2880 u64 64),Z3991⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4079,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 Z1315 92),Z2257,Z3335⟩,⟨⟨(R u12 Z521 12),Z4159,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1572,Z2425,Z3690⟩,⟨(R u16 Z785 16),(R Z1843 u44 44),(R u114 Z2684 114),Z3915⟩,⟨(R u85 Z1061 85),Z2033,(R u58 (R u57 Z2947 57) 58),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),Z2061,(R u128 Z3186 128)⟩,⟨⟨Z346,Z4102,Z346,Z346⟩,(R Z1393 u123 123),Z2330,Z3510⟩,⟨(R Z642 u5 5),Z1712,(R (R u114 Z2588 114) u122 122),Z3792⟩,⟨(R Z906 u50 50),(R u101 Z1891 101),(R u114 Z2791 114),Z3960⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2158,(R u128 Z3245 128)⟩,⟨⟨(R u65 Z446 65),Z4121,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1488 85),Z2372,Z3578⟩,⟨(R u16 Z687 16),Z1770,Z2639,Z3862⟩,⟨Z946,(R u101 Z1935 101),Z2849,Z3978⟩⟩,⟨⟨⟨Z157,(R Z4066 u96 96),Z157,Z157⟩,(R Z1233 u96 96),Z2211,(R u128 (R Z3313 u96 96) 128)⟩,⟨⟨Z495,Z4139,Z495,Z495⟩,Z1544,Z2409,Z3653⟩,⟨Z766,Z1811,Z2667,Z3898⟩,⟨(R Z1011 u28 28),(R u101 Z1995 101),(R Z2885 u64 64),Z3995⟩⟩,⟨⟨⟨Z284,Z4083,Z284,Z284⟩,(R u92 Z1325 92),Z2266,Z3408⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,Z1595,Z2429,Z3719⟩,⟨(R u16 (R u12 Z789 12) 16),Z1848,(R u114 Z2688 114),Z3942⟩,⟨(R u85 Z1068 85),Z2044,(R u58 (R u57 Z2953 57) 58),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R u121 Z2096 121),Z3193⟩,⟨⟨(R Z400 u80 80),Z4107,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u92 Z1435 92),Z2356,Z3517⟩,⟨Z650,Z1749,(R (R u114 Z2593 114) u122 122),Z3826⟩,⟨(R u114 Z924 114),(R u101 Z1898 101),(R u114 Z2797 114),Z3964⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4053,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1197,(R Z2167 u122 122),(R Z3263 u123 123)⟩,⟨⟨Z455,Z4126,Z455,Z455⟩,Z1500,Z2378,Z3613⟩,⟨Z707,Z1775,(R Z2645 u123 123),Z3868⟩,⟨Z968,(R u101 Z1939 101),Z2853,Z3982⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4070 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 Z1271 121),(R Z2220 u123 123),Z3317⟩,⟨⟨Z505,Z4151,Z505,Z505⟩,Z1553,Z2414,Z3660⟩,⟨(R Z773 u80 80),Z1817,(R u114 Z2676 114),Z3904⟩,⟨(R u92 Z1017 92),(R u101 Z2000 101),Z2908,Z3999⟩⟩,⟨⟨⟨Z290,Z4089,Z290,Z290⟩,(R Z1339 u122 122),Z2276,Z3434⟩,⟨⟨Z555,Z4167,Z555,Z555⟩,Z1599,(R u128 Z2464 128),Z3742⟩,⟨(R u16 (R u12 Z794 12) 16),Z1858,Z2698,(R Z3946 u96 96)⟩,⟨Z1076,Z2048,(R u128 Z3095 128),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
