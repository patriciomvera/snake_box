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
private def s2611324 : Store4 := (node (node (node (node (node (lf 57349) (lf 16711590057) (lf 15638257865) (lf 117658348077086)) (node (lf 87420906365063) (lf 8560262142083443769480) (lf 991317) (lf 116560447045686)) (node (lf 120407194837147) (lf 1531274456545656852) (lf 3473689) (lf 16643981419)) (node (lf 127005875364007) (lf 69825498701911) (lf 3228009) (lf 127005875364007))) (node (node (lf 4630814725) (lf 565315) (lf 1925347) (lf 13423108168)) (node (lf 10403111059) (lf 15906513101) (lf 1711436585126035516) (lf 15033983072)) (node (lf 4228112407) (lf 1540282755446259734) (lf 3309867) (lf 4228112407)) (node (lf 1532079) (lf 140202699612319) (lf 3187075) (lf 1532079))) (node (node (lf 11208417415) (lf 14295801989) (lf 69826572574767) (lf 17046683683)) (node (lf 117110136283283) (lf 16040714439) (lf 17114800369) (lf 131954818023496)) (node (lf 1297089471254331408) (lf 1117015867454570696) (lf 3424585) (lf 1297089471254331408)) (node (lf 130853629116558) (lf 15637979301) (lf 109960827043856) (lf 130853629116558))) (node (node (lf 92918464454789) (lf 127007486173319) (lf 13577312605488510992464) (lf 12080144436)) (node (lf 47832446984199) (lf 123709085556937) (lf 3195139) (lf 131955757547606)) (node (lf 11611185285) (lf 105181121517887267174711324) (lf 3473751) (lf 11611185285)) (node (lf 12148056213) (lf 1071984270166769830) (lf 116558702215196) (lf 12148056213)))) (node (node (node (lf 1204357) (lf 4228358203) (lf 136904835915977) (lf 136350046027806)) (node (lf 96217938911367) (lf 1679555) (lf 696373) (lf 15772074038)) (node (lf 1286173) (lf 119311307415701) (lf 3178789) (lf 17047576702)) (node (lf 1384489) (lf 69825364451415) (lf 3441009) (lf 1384489))) (node (node (lf 11074117765) (lf 1728707) (lf 68727060930605) (lf 14362632278)) (node (lf 1946329107) (lf 13758931085) (lf 2089087) (lf 16107724912)) (node (lf 122056462254230) (lf 999917878962176150) (lf 3522869) (lf 122056462254230)) (node (lf 3288703013) (lf 140202699514015) (lf 3416479) (lf 3288703013))) (node (node (lf 1122313) (lf 56630151028807) (lf 132507192058031) (lf 11274838056)) (node (lf 117110136283269) (lf 8781650092566125265038) (lf 16980582641) (lf 117661971955796)) (node (lf 1368227) (lf 16846135515) (lf 3162443) (lf 1368227)) (node (lf 11215841098488869093392) (lf 127558517031076) (lf 131951059927056) (lf 11215841098488869093392))) (node (node (lf 756683911430455428) (lf 8486466157489704943750) (lf 13577312604388730732592) (lf 117659824472116)) (node (lf 100615985488007) (lf 132505178579089) (lf 3293443) (lf 126458870415456)) (node (lf 30239724216359) (lf 139103053766813) (lf 3277149) (lf 30239724216359)) (node (lf 170428463505446) (lf 62129454243913) (lf 15771861020) (lf 170428463505446)))) (node (node (node (lf 1335431) (lf 137451504287898) (lf 16712016073) (lf 11275624488)) (node (lf 936828446616682632) (lf 1794243) (lf 17114833147) (lf 139650191573046)) (node (lf 6241361941) (lf 972894631594852500) (lf 3375401) (lf 138555109113976)) (node (lf 11342749833) (lf 123710025195735) (lf 3252619) (lf 11342749833))) (node (node (lf 13221798021) (lf 117111747322053) (lf 16175177901) (lf 1335403)) (node (lf 3557007381) (lf 5436465223) (lf 210015244501054) (lf 16913031292)) (node (lf 6509813789) (lf 123709622509781) (lf 3506487) (lf 6509813789)) (node (lf 15906218125) (lf 6510338141) (lf 3441023) (lf 15906218125))) (node (node (lf 4899020805) (lf 118211393167559) (lf 140203773255855) (lf 117659019165736)) (node (lf 3691175955) (lf 62128917192777) (lf 2072801) (lf 15772319828)) (node (lf 29140078370853) (lf 9224371956933029675162) (lf 3293515) (lf 29140078370853)) (node (lf 12550856883) (lf 1612349146718330918) (lf 86871887822876) (lf 12550856883))) (node (node (lf 112709673787525) (lf 12101532530700077023240) (lf 2056419) (lf 15772057652)) (node (lf 819742003734659206) (lf 8855446076609906966672) (lf 3482023) (lf 138553498501216)) (node (lf 56628540203047) (lf 139103322218653) (lf 3440993) (lf 56628540203047)) (node (lf 12282388647) (lf 57731273269289) (lf 139648446742556) (lf 12282388647)))) (node (node (node (lf 873787397950718084) (lf 69823216705591) (lf 893035) (lf 12215148598)) (node (lf 1204243) (lf 7315497029) (lf 17114816699) (lf 14228676692)) (node (lf 120956816408724) (lf 52232641372183) (lf 3522857) (lf 120956816408724)) (node (lf 1417379) (lf 123710025162911) (lf 3449251) (lf 1417379))) (node (node (lf 11208302727) (lf 13490495621) (lf 9298240007368015970476) (lf 16643981347)) (node (lf 5704687637) (lf 14966989007) (lf 140204511707358) (lf 123158724870216)) (node (lf 237585) (lf 136903762043081) (lf 3178821) (lf 237585)) (node (lf 4228259887) (lf 1892579) (lf 85771570872336) (lf 4228259887))) (node (node (lf 4899282953) (lf 118210990497927) (lf 1974385) (lf 136350717116456)) (node (lf 3691175943) (lf 132505178595529) (lf 1974497) (lf 139652204838996)) (node (lf 11611218085) (lf 53332555767885) (lf 3391829) (lf 11611218085)) (node (lf 1482805) (lf 127008828350631) (lf 100066027552796) (lf 1482805))) (node (node (lf 774704907479523460) (lf 8560262142083443769540) (lf 1859763) (lf 139650057355316)) (node (lf 172041) (lf 14698602707) (lf 3211535) (lf 138553901154406)) (node (lf 127005338443943) (lf 139103053652125) (lf 3359079) (lf 127005338443943)) (node (lf 1499305) (lf 66527500509225) (lf 100066161770526) (lf 1499305))))) (node (node (node (node (lf 548869) (lf 2039977) (lf 15638257833) (lf 123155906297886)) (node (lf 113809185431687) (lf 8560262142083443753096) (lf 991285) (lf 117659958689846)) (node (lf 120407060603027) (lf 117112149942421) (lf 3490073) (lf 16644923512)) (node (lf 127005338427527) (lf 53332690001951) (lf 3285391) (lf 127005338427527))) (node (node (lf 9463472261) (lf 581699) (lf 2056427) (lf 14227767331)) (node (lf 12013723795) (lf 14027432077) (lf 16980599021) (lf 15436636262)) (node (lf 87421577519247) (lf 122610110881991) (lf 3178801) (lf 87421577519247)) (node (lf 1532067) (lf 140202699579599) (lf 3219847) (lf 1532067))) (node (node (lf 13355901063) (lf 7822338331541218279556) (lf 69826438291503) (lf 17046986878)) (node (lf 99516339626117) (lf 13893165199) (lf 2089209) (lf 136352864600136)) (node (lf 303139) (lf 1117015867454554312) (lf 3457353) (lf 303139)) (node (lf 62125695688745) (lf 15906414757) (lf 116557896908816) (lf 62125695688745))) (node (node (lf 110510650499205) (lf 127008023044231) (lf 13577312605488510992432) (lf 13087703092)) (node (lf 100615985488019) (lf 132505178579145) (lf 3227907) (lf 136353804124246)) (node (lf 12148056197) (lf 123709890978005) (lf 3490135) (lf 12148056197)) (node (lf 99517749035156) (lf 1071983720075411622) (lf 117658213859356) (lf 99517749035156)))) (node (node (node (lf 1335429) (lf 1414164371881811994) (lf 128108608430249) (lf 138549069316126)) (node (lf 113811198828687) (lf 1794253) (lf 2039929) (lf 131953610063926)) (node (lf 1946378261) (lf 121510330671253) (lf 3195173) (lf 136355548954736)) (node (lf 10920940888539839889416) (lf 69825364418639) (lf 3457393) (lf 10920940888539839889416))) (node (node (lf 13221601413) (lf 1859779) (lf 62129722466349) (lf 15033720928)) (node (lf 3556941843) (lf 15906611405) (lf 69826438225983) (lf 16643981379)) (node (lf 122056462254222) (lf 972895731106496662) (lf 3359031) (lf 122056462254222)) (node (lf 4094042157) (lf 9371954918371161194702) (lf 3506557) (lf 4094042157))) (node (node (lf 2751537159) (lf 56630687899719) (lf 140203773452495) (lf 13087604776)) (node (lf 810733704834072708) (lf 1712209) (lf 2072825) (lf 123159530176596)) (node (lf 1466531) (lf 14832853147) (lf 3195211) (lf 1466531)) (node (lf 11216124826914795126800) (lf 129757540286628) (lf 136349106503696) (lf 11216124826914795126800))) (node (node (lf 900812293645844612) (lf 1646665) (lf 16175194321) (lf 123157382692916)) (node (lf 118208171532423) (lf 132506252353737) (lf 3326211) (lf 15772418144)) (node (lf 56628003282983) (lf 123709890928845) (lf 3211615) (lf 56628003282983)) (node (lf 170428463505430) (lf 62129454243881) (lf 131951865233436) (lf 170428463505430)))) (node (node (node (lf 1597575) (lf 33538661785629) (lf 16712016041) (lf 12080021539)) (node (lf 114358941237388) (lf 1053962173398220994) (lf 16980599003) (lf 13422362691)) (node (lf 121506572230797) (lf 990909030104334484) (lf 3424553) (lf 139654620758136)) (node (lf 1044928033423917192) (lf 123710025195679) (lf 3375481) (lf 1044928033423917192))) (node (node (lf 1105927) (lf 13758963909) (lf 16980484301) (lf 1925283)) (node (lf 5704491029) (lf 5302181903) (lf 1720444884026638398) (lf 17047249022)) (node (lf 253969) (lf 119311441764553) (lf 3522871) (lf 253969)) (node (lf 129753983254668) (lf 1585320401457348688) (lf 3473791) (lf 129753983254668))) (node (node (lf 2751602697) (lf 127007486189767) (lf 9372026984762366017742) (lf 123156577386536)) (node (lf 5838659603) (lf 53331750363153) (lf 16712081633) (lf 131955623329876)) (node (lf 29139809902597) (lf 1810525) (lf 3342667) (lf 29139809902597)) (node (lf 12282388627) (lf 1612345848116068390) (lf 10940022812) (lf 12282388627))) (node (node (lf 95118293082253) (lf 12101532530700077006856) (lf 2056403) (lf 131953475846196)) (node (lf 963870385950048390) (lf 14430150867) (lf 3514795) (lf 139653010145376)) (node (lf 88859811084653856798556166) (lf 139103053717709) (lf 3490145) (lf 88859811084653856798556166)) (node (lf 100617260679318) (lf 66528037642313) (lf 10940039198) (lf 100617260679318)))) (node (node (node (lf 1409359877) (lf 69823216672815) (lf 909419) (lf 1335363)) (node (lf 10134659219) (lf 100344827939109294114897932) (lf 16846119099) (lf 14362001475)) (node (lf 120956816408716) (lf 188022797295686) (lf 3162411) (lf 120956816408716)) (node (lf 1532077) (lf 123710025097375) (lf 3473785) (lf 1532077))) (node (node (lf 13355786375) (lf 14295867589) (lf 1957999) (lf 16644333688)) (node (lf 83418980840616371454885892) (lf 16040730831) (lf 17114833145) (lf 126457259802696)) (node (lf 794653) (lf 123709622493385) (lf 3227975) (lf 794653)) (node (lf 7449485359) (lf 15906660517) (lf 86871082516496) (lf 7449485359))) (node (node (lf 92918464454791) (lf 127007083520135) (lf 62129856913489) (lf 138549740404776)) (node (lf 5838659591) (lf 114912858284177) (lf 1144052860462170336) (lf 123159664394326)) (node (lf 12148088997) (lf 68725987057749) (lf 3359063) (lf 12148088997)) (node (lf 1387141674136010772) (lf 1071984270166999238) (lf 10469531676) (lf 1387141674136010772))) (node (node (lf 918828891648401540) (lf 7969930299079227113608) (lf 1728691) (lf 12214362166)) (node (lf 153933104447496) (lf 14430134419) (lf 3490065) (lf 139653412798566)) (node (lf 127005875314855) (lf 9298167940976811278492) (lf 3424615) (lf 127005875314855)) (node (lf 2039991) (lf 13282196222757367775272) (lf 13087522846) (lf 2039991))))) (node (node (node (node (lf 9518817198302440767492) (lf 136351657132200) (lf 132506789404873) (lf 126454441230366)) (node (lf 96217938927759) (lf 12175328519692063703106) (lf 1024085) (lf 123157516910646)) (node (lf 120407194820755) (lf 121510599237829) (lf 3522841) (lf 16912449643)) (node (lf 127005875298439) (lf 69825498701903) (lf 3375473) (lf 127005875298439))) (node (node (lf 10000343173) (lf 1614019) (lf 1941613) (lf 14228414548)) (node (lf 7748434236364146507923) (lf 14832738501) (lf 16980484317) (lf 1597547)) (node (lf 87421510402190) (lf 119311441649815) (lf 3244337) (lf 87421510402190)) (node (lf 1053944579064430754) (lf 122609976598687) (lf 3375485) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 1630279) (lf 140203907735783) (lf 98967321215016)) (node (lf 117108525670533) (lf 16040845519) (lf 2089201) (lf 138551887888456)) (node (lf 319523) (lf 1558297154291458074) (lf 3490121) (lf 319523)) (node (lf 62125695672361) (lf 129757943185604) (lf 117657408552976) (lf 62125695672361))) (node (node (lf 110512261111941) (lf 7896134315035445444742) (lf 13577312605488510795824) (lf 109963242962996)) (node (lf 118208171532435) (lf 114912724066449) (lf 3252619) (lf 138552827412566)) (node (lf 6641602578041397330052) (lf 139103053766869) (lf 3539287) (lf 6641602578041397330052)) (node (lf 1499191) (lf 1908841) (lf 123155772080156) (lf 1499191)))) (node (node (node (lf 1597573) (lf 12550824091) (lf 16175145161) (lf 139648580960286)) (node (lf 82209907429028706310520840) (lf 1695939) (lf 25233924200) (lf 136351656640566)) (node (lf 1946329101) (lf 990910679573217476) (lf 3227943) (lf 138554572243056)) (node (lf 10920940892388331929608) (lf 69825364418591) (lf 3482023) (lf 10920940892388331929608))) (node (node (lf 11074183301) (lf 1613893) (lf 16980517101) (lf 15435874339)) (node (lf 5704425491) (lf 15906480269) (lf 210015244632158) (lf 16644595832)) (node (lf 122056462221454) (lf 999917878962077846) (lf 3424567) (lf 122056462221454)) (node (lf 11611185293) (lf 9371950412022486253726) (lf 3359103) (lf 11611185293))) (node (node (lf 4899020807) (lf 47833655336967) (lf 140203773452463) (lf 109962437656616)) (node (lf 954862087049461892) (lf 62127843434569) (lf 16980517089) (lf 126458065109076)) (node (lf 1859747) (lf 16846151899) (lf 3244363) (lf 1859747)) (node (lf 12550840499) (lf 129757942939812) (lf 138548129792016) (lf 12550840499))) (node (node (lf 1155085) (lf 12101532530700077023300) (lf 16175177937) (lf 126455917625396)) (node (lf 118209782210711) (lf 132505178546321) (lf 3350935) (lf 131956428636256)) (node (lf 30239321546759) (lf 139103322218709) (lf 3318163) (lf 30239321546759)) (node (lf 170427993604118) (lf 66527500755017) (lf 136349911810076) (lf 170427993604118)))) (node (node (node (lf 1335443) (lf 11658900734477227884572) (lf 15638012073) (lf 12080930868)) (node (lf 114358941237384) (lf 1679437) (lf 16980598971) (lf 13423370312)) (node (lf 86321998758028) (lf 990910679573102740) (lf 3457321) (lf 139654889193596)) (node (lf 10994736881380318609442) (lf 123710025162959) (lf 3408249) (lf 10994736881380318609442))) (node (node (lf 9597689991) (lf 14295834821) (lf 16980484269) (lf 16107044899)) (node (lf 3556941829) (lf 100949364644900102929432590) (lf 1720444884026638398) (lf 116561655005256)) (node (lf 794655) (lf 136903762043093) (lf 3391803) (lf 794655)) (node (lf 1433647) (lf 15101321437) (lf 3506559) (lf 1433647))) (node (node (lf 4899086345) (lf 113812943986823) (lf 9372026984762365821102) (lf 126455112319016)) (node (lf 3691241495) (lf 62127843385361) (lf 2040049) (lf 136353669906516)) (node (lf 10773096719422698307588) (lf 53332555817045) (lf 3490125) (lf 10773096719422698307588)) (node (lf 12550824083) (lf 13208364209916567142438) (lf 92369446043676) (lf 12550824083))) (node (node (lf 112710479126669) (lf 119310502125705) (lf 2056371) (lf 136351522422836)) (node (lf 188437) (lf 14698586323) (lf 3547567) (lf 131956831289446)) (node (lf 88859811120685952352403462) (lf 121510330736797) (lf 3514795) (lf 88859811120685952352403462)) (node (lf 1499317) (lf 66528037642281) (lf 92369580261406) (lf 1499317)))) (node (node (node (lf 4630585349) (lf 69823216672799) (lf 1941739) (lf 1597603)) (node (lf 10403094675) (lf 14027432133) (lf 9372081034554964132026) (lf 14362894422)) (node (lf 120956816359564) (lf 188022797295638) (lf 3244331) (lf 120956816359564)) (node (lf 1925293) (lf 140202699612375) (lf 3506553) (lf 1925293))) (node (node (lf 11208351879) (lf 117111747289221) (lf 69826572574823) (lf 16912449571)) (node (lf 99516339626131) (lf 14027448463) (lf 17114833137) (lf 13422649416)) (node (lf 6509797393) (lf 136904298930389) (lf 3375433) (lf 6509797393)) (node (lf 16040452263) (lf 15906709701) (lf 92368640737296) (lf 16040452263))) (node (node (lf 110510650499207) (lf 127008023109831) (lf 62129856716849) (lf 139649252048936)) (node (lf 5838921751) (lf 123709085573265) (lf 3162371) (lf 126458199326806)) (node (lf 11342749829) (lf 68725987057741) (lf 3408215) (lf 11342749829)) (node (lf 12148170901) (lf 1071984270166999206) (lf 13087506460) (lf 12148170901))) (node (node (lf 918828892453707908) (lf 8560226109437932765320) (lf 137454121795762) (lf 13087719478)) (node (lf 87421711769747) (lf 1744981) (lf 3277077) (lf 16107044971)) (node (lf 127004935774343) (lf 1826911) (lf 3457383) (lf 127004935774343)) (node (lf 1482921) (lf 16175145191) (lf 109961766567966) (lf 1482921))))) (node (node (node (node (lf 1106053) (lf 1531963) (lf 132506789404841) (lf 131951999451166)) (node (lf 113810124972175) (lf 1695949) (lf 1024053) (lf 126456051843126)) (node (lf 981886983818403986) (lf 121510599237781) (lf 3211553) (lf 16913358972)) (node (lf 6715398561535624495238) (lf 69825498701855) (lf 3408241) (lf 6715398561535624495238))) (node (node (lf 11074084997) (lf 1630403) (lf 68727060930637) (lf 14362001443)) (node (lf 1220629) (lf 15906480325) (lf 139105000063196) (lf 16107044931)) (node (lf 999886538786652302) (lf 999917878962176198) (lf 3375413) (lf 999886538786652302)) (node (lf 1417261) (lf 140202699579551) (lf 3391869) (lf 1417261))) (node (node (lf 7305658333200028598407) (lf 47834058006599) (lf 132507192058063) (lf 100066832859176)) (node (lf 117110136348821) (lf 16040714383) (lf 2089185) (lf 139651399532616)) (node (lf 1351843) (lf 14967087323) (lf 3539273) (lf 1351843)) (node (lf 62125695639569) (lf 129757943185572) (lf 123154966773776) (lf 62125695639569))) (node (node (lf 110512261177481) (lf 8486430125394151096454) (lf 13577312605488242360368) (lf 116560312827956)) (node (lf 118209782145171) (lf 123709085556881) (lf 3260675) (lf 139652339056726)) (node (lf 1368103) (lf 121510733455517) (lf 3440987) (lf 1368103)) (node (lf 34638307581975) (lf 66528037642343) (lf 126454307012636) (lf 34638307581975)))) (node (node (node (lf 1204359) (lf 16845856923) (lf 16175145129) (lf 11274616867)) (node (lf 79724123619464) (lf 1794255) (lf 2040041) (lf 138550679928886)) (node (lf 4093878293) (lf 990910679573217428) (lf 3309863) (lf 139654083887216)) (node (lf 10920940892388331913224) (lf 105785658228184424664121374) (lf 3506545) (lf 10920940892388331913224))) (node (node (lf 13221666949) (lf 11953868503918561476612) (lf 16175177933) (lf 15436374118)) (node (lf 1946329093) (lf 8707854109071898083468) (lf 210015244632126) (lf 16912449603)) (node (lf 253981) (lf 999917328870719638) (lf 3473719) (lf 253981)) (node (lf 15906218149) (lf 1843297) (lf 3383707) (lf 15906218149))) (node (node (lf 2751537157) (lf 98531217821735768159698950) (lf 131407143362735) (lf 116559507521576)) (node (lf 1237015) (lf 62127843418185) (lf 2072817) (lf 14227955796)) (node (lf 1351717) (lf 14967070875) (lf 3260747) (lf 1351717)) (node (lf 12148170899) (lf 1892455) (lf 139647641436176) (lf 12148170899))) (node (node (lf 86321394720901) (lf 12101532526851584983048) (lf 1085498367919587536) (lf 12080472116)) (node (lf 118209782145159) (lf 8855446076609906966728) (lf 3449251) (lf 136354475212896)) (node (lf 56628540153895) (lf 123709890928797) (lf 3375457) (lf 56628540153895)) (node (lf 1396149973036613654) (lf 66527500754985) (lf 138548935098396) (lf 1396149973036613654)))) (node (node (node (lf 1597587) (lf 34638576148511) (lf 9150666052579047833768) (lf 12214255651)) (node (lf 114358941221000) (lf 6241755205) (lf 17114816731) (lf 14227767363)) (node (lf 990878240020267148) (lf 1761367) (lf 3506473) (lf 990878240020267148)) (node (lf 1433773) (lf 140202833862871) (lf 3424633) (lf 1433773))) (node (node (lf 10134560903) (lf 117111478853765) (lf 15906480301) (lf 16107462768)) (node (lf 5704425477) (lf 14027448519) (lf 17114816751) (lf 117661166649416)) (node (lf 6509813777) (lf 123709622509769) (lf 3277117) (lf 6509813777)) (node (lf 3288719399) (lf 1013431976714764496) (lf 3539327) (lf 3288719399))) (node (node (lf 40134926016521) (lf 127008023060679) (lf 9372022478413690945710) (lf 131952670539816)) (node (lf 5838725143) (lf 123709085573321) (lf 2040033) (lf 138552693194836)) (node (lf 10773132750418740527108) (lf 68725987057755) (lf 3359055) (lf 10773132750418740527108)) (node (lf 6863008549520194945170) (lf 128108608413863) (lf 98966515908636) (lf 6863008549520194945170))) (node (node (lf 112711552868493) (lf 128107668971721) (lf 1859795) (lf 138550545711156)) (node (lf 188425) (lf 14295916691) (lf 3383707) (lf 136354877866086)) (node (lf 96218610196615) (lf 139103053717661) (lf 3539297) (lf 96218610196615)) (node (lf 16711606453) (lf 62129453998121) (lf 98966650126366) (lf 16711606453)))) (node (node (node (lf 2483200005) (lf 1597507) (lf 1958123) (lf 13422362659)) (node (lf 12013707411) (lf 14832771277) (lf 2072701) (lf 15033172035)) (node (lf 1302559) (lf 188022327394326) (lf 3260715) (lf 1302559)) (node (lf 1433763) (lf 122610245099679) (lf 3539321) (lf 1433763))) (node (node (lf 13355835527) (lf 13758931077) (lf 69826572574799) (lf 16912769148)) (node (lf 117108525670547) (lf 14966972615) (lf 2089213) (lf 15772221512)) (node (lf 794641) (lf 136903762026697) (lf 3408201) (lf 794641)) (node (lf 16040452239) (lf 15906709669) (lf 98965710602256) (lf 16040452239))) (node (node (lf 110512261111943) (lf 118211393151111) (lf 62129722499121) (lf 100067638165556)) (node (lf 47832447049751) (lf 132505178595473) (lf 3187075) (lf 15772336214)) (node (lf 12148121765) (lf 68725987057693) (lf 3424599) (lf 12148121765)) (node (lf 99517816152213) (lf 1044962122311188646) (lf 109961632350236) (lf 99517816152213))) (node (node (lf 9961593105864873598982) (lf 8560262138234951729288) (lf 1024121) (lf 109963377180726)) (node (lf 102815008792731) (lf 51132995510293) (lf 3375385) (lf 16108052592)) (node (lf 100617059360903) (lf 69825498701915) (lf 3506535) (lf 100617059360903)) (node (lf 2039989) (lf 16712016103) (lf 116558836432926) (lf 2039989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6a13bc27705dd 0x87425847178496 0x1c6e1c183208e33 0x156a38ec3a3064d) (w 0x15f41e9471f8b5e 0x14aa278c56109e2 0xe1c38c47218b5e 0x169e2d485a68e33)) (q (w 0x65410d816903d1 0x1394284851d02aa 0x1426e84e309be 0x142623c83dc82ab) (w 0x12c2391c43d095d 0x13be2af84ef0b62 0xc3c01780bf0031 0x11cc1874725861a))) (q (q (w 0x16b62d785ac8e4f 0x37c1c684ef0639 0xe54128832c8e53 0x32411b83108e57) (w 0x161e2d385868e5b 0x19da2d3c0d70e35 0x1bc238dc673085a 0x1cc6265872f89ae)) (q (w 0x1cce26184cb0e29 0xa1427c85a30a95 0x6001800100fe 0x1c44001c4bf0e25) (w 0x16a42ac407f8e66 0x1cd611a827e89f3 0xcaa2b9c5750ae5 0x8c4186473784ae)))) (q (q (q (w 0x1cee12c832c8e73 0x154239ec2310629 0x65414285210ada 0xace159831a8a43) (w 0xc3a2a8c2590031 0xddc187473f85e6 0xd9c1ba82928e83 0x9fc14e82808e87)) (q (w 0x18ec3568018853b 0x1d1612c832a8d5b 0x15423a3c0fd0031 0x16642cb4551844e) (w 0x1d262d785788b2f 0x1d2e1a382a50525 0x156e27b855b0639 0x17ce2f985fb0031))) (q (q (w 0x7fc0c381a103ad 0x622fdc1490406 0xd2423e80a30482 0xc3c18882a50526) (w 0xf223a6c6bf0292 0x26c00c802f005a 0xbcc0a483290e9a 0x1c963a187248e9b)) (q (w 0xa4c15582a50789 0xa4a3a1c6bf068e 0x27c23e834d0476 0xc3c186802f0032) (w 0x1ad4179874d0e86 0x52411386bf04ca 0xf5e1ec83d7008a 0xdd411880c50629))))) (q (q (q (q (w 0xbd417b82930032 0xdd439e46bf8e4a 0x1d0e11a83108e7b 0xc3a3a6c2410621) (w 0xf123a5c3110e96 0x8ec186474f8542 0x1d2e3a583288ea3 0x49415f834f0755)) (q (w 0x8d41e4434f825a 0x1d5624d847c8ea7 0xca4017809b0031 0xd241a6830d061e) (w 0x27c3a5475785e6 0xbcc0f885fb0146 0x130c0d0849c8bf7 0x1c923a5c149030e))) (q (q (w 0x524113826505e6 0x53c1e34725808a 0x157e2cc855e8eb3 0x15023adc31b0b62) (w 0x1d7e2b8875d8b32 0x14b62d885990a59 0xf123b0c4b103d2 0x14e41174763845a)) (q (w 0x1d96142854909be 0xf141e481af0871 0x16242cc85128ecf 0x1da623a84b88a27) (w 0x1dae27b852b03d9 0x15662ac85a90a7d 0x1db6080836906a1 0xf1a3b7c4330789)))) (q (q (q (w 0x13b427547718866 0x16d42b983b289d7 0x1dce2ba856289db 0x11f23bac0a101e5) (w 0x8b41e447778926 0xe1c10e87608ef3 0x1dee24386668ec3 0x158c279853103d9)) (q (w 0x6923bec3210ac7 0x3743be477f8932 0x15d42a2477d8702 0x141627a85048f03) (w 0x138e27284e30009 0x1d52272c0ff0251 0x13d428c475585f2 0x14ce27a85328a33))) (q (q (w 0x9c23c1c1790349 0x1643c2c2d107ee 0x13d627a85288f0f 0x11f2294c14f0ef1) (w 0x9b224cc49903aa 0x14740ca477985a2 0x15362a682848a3b 0xd422c5c58d0b15)) (q (w 0x125c1d087898202 0x1e362c685428f17 0xf1a3c7c0730365 0x54c0aa4791886a) (w 0x137c26e80048f27 0x137e244867689bb 0x4a23cac1350c15 0x7fc26f479781fa)))))) (q (q (q (q (q (w 0x1e6624284cb09bf 0x14523cdc563063d 0x1e7628085158b1a 0x17e23bfc4230efd) (w 0x7143c940d781ae 0x62c06880d90432 0x145c0f681e9031a 0x151427b84f30a56)) (q (w 0x1641fb87850a7a 0x13de179832889e7 0x1dea3c9c2410791 0x1e6426586d703fe) (w 0x1e7e24386d68ef7 0x135432d84f30e19 0x1c1431e86af0406 0x13ce0b38245090e))) (q (q (w 0x17ec23e87570e95 0x89c27986890406 0xbcc19a80450292 0x17ee243868e89e7) (w 0x97419a84f307ad 0x132c3cc83d904ae 0x1df434743d78ef6 0x3f408c43d98dca)) (q (w 0x99419f86be89e7 0x1a260228149044e 0x9141eb848707b1 0x24a1ebc4cb02ce) (w 0xcd439243d980e6 0x1d1a344c68904ae 0xc1408e811900de 0x121c39946bf8612)))) (q (q (q (w 0x1c960fd83d787ae 0xa0a3a3c2410629 0x8d4186474b846a 0x19441c0865c8eaf) (w 0x2fc07e80a48efb 0x1e8e17b81d30f43 0x169c067812d0bed 0x150c2c685610642)) (q (w 0x19e433983810f0e 0x199432284c309aa 0x7fc12287250cd2 0x94c12e82c3057e) (w 0x4ac3ba812c8a87 0x5ec1eb81350bee 0xafc0ff80450a86 0x175a1ebc25d0586))) (q (q (w 0x19c434485438276 0x1dec1eb81ff0e4a 0x169e24486d687af 0x14ac338c5af0a21) (w 0x1a2617b87408a57 0x1b62392c21d0e51 0x122434047298912 0x1dee08081188eeb)) (q (w 0x11f23d2c09d024d 0x199a106c20f041a 0xa9c1e3420f890a 0xc523d3c3c9054f) (w 0x135c37947a9845a 0x144c0c647ab87ae 0x1eb601382828a27 0x1eaa3d7c2f30621))))) (q (q (q (q (w 0x1640c647ab8986 0xb5413847b187ee 0x22e045812a8f67 0x16c23dac43d0959) (w 0xee41ef47b78b32 0x156413947b987fe 0x1eee1ca83268ab3 0x1ef617c8391064d)) (q (w 0x15fa3dfc2fb0655 0x11522a2c5450aea 0x6b408e457f8582 0x16262cc85888f83) (w 0x15ec2cc85b10969 0x1edc2bd44b587a2 0x15f62c6857c8f6f 0x15022bcc6710af1))) (q (q (w 0xb5413984690b12 0x3fc108454180ae 0x13de19884f68b13 0x1b5a2c6c0ff0231) (w 0x1f0e23f86718902 0xf7a3e2c4250795 0x8b413947c78076 0x1f2e16a82728f93)) (q (w 0xf7a275c4eb0009 0x9ca3e6c3b907fa 0x21409647cf80ae 0x1f4e04080948fa3) (w 0x23a014c0290239 0x15ea01ec039007a 0xdb4187457b8b32 0x1f561dc83da8b33)))) (q (q (q (w 0x1f5e1fc83f50d81 0x75a3ecc4710795 0x108c24e41d78296 0x115e20f8456893b) (w 0x9a2229c41f08a5 0x89c1334269844e 0x996113826484cf 0x1caa121c2250485)) (q (w 0x5240c3472b866e 0x115620f8454830f 0x59221cc41d0871 0x107c2bf4165828e) (w 0x5d60a28174883f 0x8ba0b9c14502e5 0x88c127422f8442 0x55e0a18156849f))) (q (q (w 0x1502159c38b0565 0x89435f4541838e 0x5560a181548aff 0x12274c4e90009) (w 0x139c00244e189c2 0x139e28d8194800b 0x82a0cac51f0329 0x1524142420b8a6a)) (q (w 0x147e2a582848a37 0xa1229ac54f0509 0x155414d42858aa6 0xad62ab82b48537) (w 0xad21a2c5670689 0x16a410542b58b5e 0x13ee2ba84fa8417 0xa6a281c5750a05))))))) (q (q (q (q (q (q (w 0x1684273429b8aea 0x146e2d0851a89cf 0x1382285c5a30a15 0x168c28f44e18b46) (w 0x14362c8850c8a3f 0x160229dc5910a75 0x160c00245498b22 0x6562c18194800b)) (q (w 0x13a229ac5830a69 0xa3400c44e98ada 0x8a61148018851b 0x62112c2250031) (w 0x87c00c454b8d4a 0x89e1138018843f 0x62115c22b0031 0xa4400c42898512))) (q (q (w 0x153e32580188523 0x622a9c6950031 0x1ac400c45558d32 0x159e35980188aaf) (w 0x622b6c6a90031 0x19f400c45758d3a 0x160e35180188b03 0x622c8c6a10031)) (q (w 0x177400c45a18cc6 0x5e00b82928033 0xa4a2d1c61d0525 0x4c149400d801a) (w 0xa4e31985a28027 0x87a2a5c6310a95 0x534115421f8c36 0x153e308854e8457)))) (q (q (q (w 0x15522a9c6210aa5 0x18fc2ab45558c4a 0x159e32185668aaf 0x15d22b6c6370ad9) (w 0x18642c045758c52 0x160e31785828b03 0x16822c8c62b0b21 0x174c00c45a18c2a)) (q (w 0x15061fb85408033 0x168e175840d0e95 0x3400980170d59 0x14cc0f545a98e06) (w 0x10f433645af8b6e 0xccc18845dd8ce6 0x186e16882728c33 0x155230ec0d109c5))) (q (q (w 0x11d42534631817a 0x192e239832a8c67 0x1db2331c1cd0b11 0x19f6249839f05f2) (w 0x73c17d80e50149 0x7aa34ac0bd01fa 0x21c049469981a2 0x1a86040812c8d3b)) (q (w 0x12ca002c00509f9 0x9ea27ec21d070e 0x31c18746a384aa 0x94438e46a586ee) (w 0x1ac61b987388d53 0x1ace1d2839f0b51 0x159a35fc16d03d9 0x1c76384800d0026))))) (q (q (q (q (w 0x1d2e0378063012d 0x1a823b6c05d0fa5 0x1cc04746a181d6 0x18723edc0810fa7) (w 0x3540f5461d81b2 0x1cee075873a8fbb 0x1ab23a2c0eb0e89 0x1f7e3a5876d8eda)) (q (w 0x1f8607280eb0d59 0x6e60dc81bb095d 0x6ee0e584e70a45 0xc9a0e5c21903d1) (w 0xccc19444e784ae 0x1405d452385e6 0x2ee02c818a800b 0x1f8e34784cf0d15))) (q (q (w 0x1f9635784cf0d4d 0x1f9e25f84cf0e1d 0x1f9c38684c50e29 0x1fa612b83da8fcf) (w 0xc4a3f5c445080a 0x16413847ed85e6 0x1fc616982728fdf 0x1cde17983330e6d)) (q (w 0x1fce28a859b0919 0x16723cec79d031d 0x31c18947f58f02 0x5c11347f785e6) (w 0x11240c083dc8ff3 0x3400985748ff7 0x9ca36fc6df002e 0x3043a147fd8ebe)))) (q (q (q (w 0x964077832a8fff 0x200e179832e9003 0x20161bc83690b51 0x62a403c495094d) (w 0xbcc273480982de 0xb8c2d444e78666 0x14b438c480b85b2 0xe141bf854c901b)) (q (w 0x1c2400b871c86ff 0xbcc19a830e870b 0x1c7615b82ee8e13 0x33c407c245065d) (w 0x204e131832a9023 0x623fec7fd0765 0x174240ac0c70192 0x205e063881501d6))) (q (q (w 0x1fe612882590ff1 0x1bfc00b80130ad9 0x206e06082269033 0xc9a40ec2f30e59) (w 0x205240fc251074a 0x1ddc14948158182 0x1dde11582270296 0xf7c1ed81bd030d)) (q (w 0x208e06083109043 0x472412c2fb0451 0x204047482780ea 0x20ae18581e29053) (w 0x1fc2416c2bb08a9 0x31c0f147f180aa 0x2540118092905f 0x20ce1ce83269063)))))) (q (q (q (q (q (w 0x12a41ed87ab07b9 0x20d616883b28f57 0x1f241bc5730b39 0x8e04980950046) (w 0xc3203ec0390f8d 0xafc13343bd877a 0x10f425947c78652 0x20e617a83128967)) (q (w 0xf1a41dc4830c89 0x195a41ec43102be 0xf5c1ee483f87e6 0xee41e243d787b6) (w 0x2106116842507fe 0xc52421c2f30655 0x1edc1e84845846a 0xffc1dc83d68f6f))) (q (q (w 0x212606e831c908f 0x10fc12382b30569 0xbcc18642b38e3e 0x10fe19d8756856b) (w 0x1cfa3abc33b1089 0x1543e5473f8662 0x211629e82708f97 0x210a425c37d0639)) (q (w 0x37418f484d81de 0x213e1dc847c863f 0x2146186802f061d 0x19822edc13b0bb5) (w 0x10ec4234853890e 0x1a6e18f869a90ab 0x215e06282370629 0x88411183f30ef1)))) (q (q (q (w 0x1a4c199869a8443 0x167438f87810442 0x1a4a111c2230b26 0x88c24683f3046a) (w 0xf6a34dc30f0626 0x1fd4137477984a6 0x216e0d7816490b3 0x129a3fac7f50919)) (q (w 0x10cc253485d86ee 0xca415f832a90bf 0x218e19a832890c3 0xc42432c3770e11) (w 0x214a152c30f054a 0x1f72429c6af03fe 0xdac18a47dd843a 0xc9c021832890cf))) (q (q (w 0x3ac12f832c90d3 0xbcc19a886890d7 0x21be13187b890db 0xcb415c82f90025) (w 0xce4140829d0656 0xcba14ec0390082 0x10b41e3487181d6 0x21d6020832a90e7)) (q (w 0x214a43bc43702c9 0xfcc3fa48538996 0x56c32442218442 0x8d417986188c93) (w 0xbcc19986b08c33 0x1fd612f832e8d63 0x123243cc2d90505 0x11cc434487b8b26))))) (q (q (q (q (w 0x11fc26886ae90fb 0x220617b830e90ff 0x1d0a441c1b10871 0xee41e4488585ee) (w 0x22261298278910f 0x1aaa445c23504f1 0x208243fc87f09ae 0x102412b87b9053a)) (q (w 0x1d404b429d8772 0x11643f2488d85d2 0x1f9642986ab08fe 0x223e429847f0d55) (w 0x223c35783770bb5 0x21fc34f84810d2e 0xf22447c8530d56 0x12341f283f50c92))) (q (q (w 0x1a6c18a84770446 0x1a5c11a84830cc2 0x1a9c11086930902 0x21fc34f867b0fca) (w 0x88644788530d56 0x198411080c70bb5 0x1a7c24084830d2e 0x88642986ab10fe)) (q (w 0x94416c840d1115 0x176e15c827a8447 0xad2324c267064d 0xbe419442b5846a) (w 0x1a4e23b83c48cf7 0x11dc1e4885b0789 0x1a7e1b6830c8d37 0x4c00680170aa9)))) (q (q (q (w 0x98c41246a78da2 0x14823f2c32d0652 0x592412c2190436 0x3dc13848538062) (w 0x201e40381a490b7 0x1e9243fc3f30919 0xb8400947a58136 0xddc369488b85ae)) (q (w 0x223e05880b90bd6 0x1bfe37f800d1031 0xf2a40cc2f91065 0xdac39c4437886e) (w 0x20ce1c0831c8e73 0xf42448c4870c25 0x10f41e845798af2 0x11fc31c462d8c5a))) (q (q (w 0x50c0a280ba9127 0x50e199881c8177 0xf4205dc7f30175 0x21ea3f9c52f0afa) (w 0x7f4307481d8e42 0x158c18e487b87ea 0x22560af87908ac7 0x164c24684cb0c71)) (q (w 0xee43f448978e42 0x1c8c21e87b68fd3 0x1d2439b862c8e47 0x189c31185930c3e) (w 0x374240848d0176 0x7fc0fe86390c1e 0x33c0fa8617028a 0x2ec25f86408177)))))))) (q (q (q (q (q (q (q (w 0x185c0a2889703da 0x133c31a40bb83ea 0x21ec31c40bb8176 0x2ec26784cb0c6a) (w 0x51629684ae8177 0x2ec31e81ff1125 0x183e17b87fe8177 0x99230bc0bb1121)) (q (w 0x8d4189461f8582 0x189e12d83de8c47 0x185e30b84cb0c79 0x18e2316c4730625) (w 0x2ec30986170906 0x97422783da8177 0xbcc19885988c27 0xab615688828c2f))) (q (q (w 0xad231ac2f310c5 0xcec2d142b58666 0x88e19982228b47 0xaca31cc09b102d) (w 0x1efa159c2cd0716 0x5bc0f6438b8136 0x190606e80fa8c7b 0xe3e28f856b071d)) (q (w 0x55a28fc0c91035 0xe0c37341578352 0xe043064383870e 0x11f21c1c3830c02) (w 0xe3418e44b7896e 0x11fc37240df81be 0x16ec09e85d0871b 0x4c409b85b8827b)))) (q (q (q (w 0xcc434f4131827a 0xdc01d832c826f 0x15ae23b8312827b 0x138226ec0bb09b9) (w 0x2ec27544e18176 0x138e05d84e289d7 0x1472274c0bb09d1 0x2ec0ca451d8176)) (q (w 0x148605d8520832b 0x120ddc0bb0375 0x2ec30e40058176 0x2ee05d88248c03) (w 0x5ce274850f02e5 0x1fa2274c5350ad1 0x6bc237450f8802 0x15a616884668a6b))) (q (q (w 0x5c00680130b21 0x13ac14245918dd6 0x164c3a483d0850b 0x7a2275c48d02de) (w 0x5c4221821b028a 0x110e14f827a82e3 0x8c41528851004a 0x4cc09c85d08c3b)) (q (w 0x6c60d8811c8f7f 0xf7a3c1c1490f05 0x9ea3f4c17d04c6 0x8de11b8315004a) (w 0xf723ffc4810e05 0x11fc383481787fa 0x209613188709037 0x3ea0f4c16f03d1))))) (q (q (q (q (w 0x141407d48638172 0x21b4179864890f7 0x10a621485208c93 0x1daa441c16f0319) (w 0x214c1e2476b81ba 0x10740ce8853878e 0x274113419d8842 0xbcc09b402f805e)) (q (w 0xdb41798850813b 0x108602c818e826f 0x67243ac04510e9 0xc820cec1ff0406) (w 0xb4412583e910b6 0xb441c083b28643 0x92c3ad87b490b7 0x676247819c8eb7))) (q (q (w 0x592133c03f04cd 0xcc41db448f805a 0x38c3d048918732 0x1ffa3d0c2f703a6) (w 0x16413947ff833a 0x1c0c268881a9127 0x17a2375c6eb033a 0x1074211813b10ba)) (q (w 0x1c1c37587ff0da2 0x6760ce870308fe 0x1ed220ec4410a39 0x93427144238b5a) (w 0x17a606287468883 0x3ea368c03f024d 0x5d2025c04b01b6 0x36e0c5818f036e)))) (q (q (q (w 0x1bf2029c053031d 0x55c0c6417588c2 0x65429b41578316 0x7d43474195842a) (w 0x6c00f818e836f 0x7e04080468037 0x1f52104c2090961 0x147210ac3fd088a)) (q (w 0x1bca29bc1c50386 0x76a375c4bf09a2 0x205a0a8c1510426 0xf52109c3b9088a) (w 0x7d4335444582de 0xff41e247038d0a 0x19b410986728e0f 0x10d40b242138cf2))) (q (q (w 0x1c1e1dc87068e8f 0x1ffe336871b0ce6 0x1d9a0d2c19d0349 0x6740064767833a) (w 0x4e0ce8012801b 0x1fe200bc19d002d 0x67414e47f9833a 0x205e0ce888a853b)) (q (w 0x1e0a403c19d100d 0x12fc33c419d833a 0x206e00685a08f07 0x2ec2908217071d) (w 0xe3e00b8556842f 0x3400b80130b05 0x5c009881a8a43 0x56421883c69037)))))) (q (q (q (q (q (w 0x3400b854e9117 0x221e2018886912f 0xe3e0068013071d 0x69244cc15b110d) (w 0x6dc33b489b81fe 0x5dc0448046836f 0x5c0098018808f 0xb9c1c74019801a)) (q (w 0x4c44b417785ba 0x16362c681a4912f 0x1a1244ec09b0b41 0x7d42ec489f83ea) (w 0x139627281a49143 0x38e07480e30d59 0x17b2451c41f07b9 0x16d43da48a58166))) (q (q (w 0x22a618e8773114f 0x1ed425688550cd9 0x112622483dc90ab 0x22ae16e82e70b51) (w 0x1dfe0d2877f0cc5 0x16a218fc4f1063d 0xe842d444f18736 0x22b609f85ca8743)) (q (w 0x21123edc05b0fb5 0xf1a159c2b3048e 0x1592422c42d081e 0x109c214487b90f6) (w 0x5e422a83da8853 0x1dcc2da8854915f 0x1b4602186d09163 0x12e2459c3e10ded)))) (q (q (q (w 0x80c33a445188a2 0x10bc11983cc916b 0x21161dc8844916f 0x11821d0c3a90741) (w 0xe043ad48419082 0x124122827c9173 0x45e08081169177 0x1bba45ec0870129)) (q (w 0x127c03f84d10702 0x230620f8846917f 0x1e6a461c2ff0765 0xf741ed8167048a) (w 0x187e30f88208f37 0x374458c8b10639 0x21ee43d831c918b 0x36c0c7850d0a6d))) (q (q (w 0x14363ce80fa81b7 0x1e760ff81fb0cbd 0xf82463c2db04f9 0x16240d248c9888e) (w 0x22604481a48b13 0x19d2465c1bf069d 0x60c1ef48cd8912 0xf143a383c8919f)) (q (w 0x8e40b183c88e8f 0xecc22d84ac91a3 0x1c7c3b9856f0b6a 0x234e02083de88b7) (w 0xf940a3814d10e5 0x23563eb864c90e7 0x235e2ea83f50bd5 0x2112226c44d07b9))))) (q (q (q (q (w 0xfd437a484582b6 0x57444348d98caa 0x16dc3da48db8472 0x237e26588cc91bb) (w 0xf7a470c8b90ddd 0x6042c448a39146 0x232c1ef418183e6 0x7440f88509034a)) (q (w 0xee442984a30302 0x116c22e818e8303 0x14641a983b3095a 0x16d438f856f0aca) (w 0xb6c3ef41f18ee6 0x3f403a85a90a13 0x162608c811d0202 0x1624252875903e1))) (q (q (w 0x229407c84010772 0x4fc2e5870b014e 0x1d8c18041f1863a 0x6923acc353094a) (w 0x8440b3843b0382 0x16a408081ed095a 0x1ab425182db0102 0x2f43b883c70fbe)) (q (w 0x1d642c481e103ba 0x10041dc88d1112a 0x172c0f8813b0bda 0x14cc27c85b5027e) (w 0x18242b2855d0ee6 0x1a3406e8725063a 0x1b0c31d88df03ea 0x1bbc26788bf0dee)))) (q (q (q (w 0x127c03f84cb09a2 0x19640fe88cc83bb 0x7760ee84cb03e3 0x1a32108c7f303d9) (w 0x4bc30444f983ea 0x13e406e88a88b13 0x22fc24f807f11be 0x132c0ee84cf0e16)) (q (w 0xfd4439863680ff 0x34009855283bb 0x120403f4759802e 0x1d8e24088de80ff) (w 0x1e342b788c31125 0xc7443d85610e3e 0xfdc27c805901ba 0x1c2c37781f105a2))) (q (q (w 0x132c26784d1117e 0x1fe240876300fe 0x11320f8c2531191 0x1dba226c1a5033a) (w 0x111c3bc44f98466 0x124c1b484a68ec7 0x7a429684b28edf 0xf6c0c2826483d3)) (q (w 0xaba259c45507ba 0x8cc1bc82e500ea 0x3f4066452d8866 0x5840d6811d0236) (w 0xcc409b40cd8f22 0x4de20688b68237 0x22a0b0c40503e1 0x10143b1408b8752))))))) (q (q (q (q (q (q (w 0x1d8e1f7888283e3 0x1ffa324c3350c91 0x10642144771893e 0xace16682b28853) (w 0x12d2320c0590c81 0xadc1ed44b5887a 0xfdc1f886f48ef3 0x1fce23a81f28f23)) (q (w 0x1392278c39309e1 0x61411444e58fa2 0x10f41f582108fa3 0xea422847ff82de) (w 0xffc22587aa88a3 0x92c18f47ab8772 0xfbc32b487382de 0xfd4376487b87ce))) (q (q (w 0xfd42fa48838ca6 0x20fc46a48a58c0e 0x774308483f8fae 0x5c006822a83bb) (w 0xf9c33648a98026 0x230e24188b78ce6 0x225a464c2dd076d 0x1a22465c36506e6)) (q (w 0xe043c14689817e 0x23560088554919b 0x1cc259882d0d39 0xa2259c3b9032e) (w 0x8d43a98747005a 0x1a761dc83770802 0x9043c9802d0629 0x61425983dc91bf)))) (q (q (q (w 0x237c07186ad0302 0x1a741dc83770c76 0x11ec1de44b38d12 0x6143f981f3094e) (w 0x12cc2f480e30d5a 0xddc34e83410d12 0x4d409d86090bda 0x133c25f813f0b96)) (q (w 0x1fc36a8317075e 0x1bba071c4cb0d1a 0x132c07184b389a2 0x238e241865e81c7) (w 0x1dc433382350cc9 0xddc2aa48e58906 0x5400580110ba6 0x23a624185d691cf))) (q (q (w 0x199a475c4830bed 0x112c25c48ed8906 0x12341fa88e491df 0x23ce34e86c691e3) (w 0x23c247ac4830cf1 0x24a478c48d07f2 0xecc09282cb0226 0x1b643538381010e)) (q (w 0xddc1bc83690b86 0x23521b4c07f06a6 0xf240c08239002a 0x53c1dc8401019a) (w 0x76c10480da819b 0x186c14b822e81b7 0x137435a853910b6 0xe0406d8153019a))))) (q (q (q (q (w 0x199c36986d907ea 0xebc18b86970d9e 0x16b427a8519099e 0x141402587810b26) (w 0xda407b80d30b3e 0x23c42ce8573019e 0x4fc25f807f079e 0x1a74332404b81c6)) (q (w 0xef41ef40cd8906 0x1fcc1a7847b094e 0x15b40c2808103e6 0x17243d183b90bd2) (w 0x7cc0a487d081a7 0xc5418680c508f6 0xd04069861b045a 0x1e8c066826b07f2))) (q (q (w 0x33c07b83690096 0x133c09f83af062e 0x16742b98781097e 0x122c03f83cf11e2) (w 0x20cc479404b81c6 0xf3c47885930e3e 0x233418e40cd80fe 0x16406688ec81a7)) (q (w 0x141425f804b01f6 0x1fc1e788f10b3e 0x4ec474404b81c6 0x33402588ea819b) (w 0x38c41d813501c6 0x20ea025c0e311c6 0x31408e40cd91e2 0x212c1db40db80de)))) (q (q (q (w 0x606043812c81ef 0x10043a942098736 0xae404a42398772 0xf2a1a7c087025a) (w 0x19aa1b4c4330476 0x38c02583bd8906 0x20cc389404b89a2 0xd941b985a881c7)) (q (w 0x7e4101868c89eb 0x5743c946978096 0xe241a2415d8772 0x238c0fc804a868b) (w 0x1334335404b8d2e 0x1344069866a8d2f 0x120c06e85930e3e 0x133c33940d38096))) (q (q (w 0x4ec33546cf90fe 0x120c06986ce8f47 0x1f4605f85a081a7 0x16d4256843b0f35) (w 0x19ac466831d0ee6 0x102c06e83b909a2 0x34c02584830cca 0x122c10284830f06)) (q (w 0x13ca069c04b03ca 0x3742ad44ad817e 0x12ca2dac38109e7 0x4aa259c3af0406) (w 0xaec15c81c11136 0xfec2a485248383 0x76c0da81ab0392 0x10ec22a846508c2)))))) (q (q (q (q (q (w 0xf842938585029e 0x96c21285b50326 0xbbc3b7826b0816 0x133c38581c10026) (w 0x23c04a80750596 0x1ab40be87db0102 0x18241bb80db095a 0x4fc09a85ed0b96)) (q (w 0xf3c07d80490276 0x18ec254818901ba 0x12cc377807f0daa 0x7042da84fe8383) (w 0x1bba0e0c4b30dde 0x70400141c98276 0x22d402580d30406 0x794102400381a6))) (q (q (w 0xe265804b0006 0x892025c3f308c1 0x8ec1498013002e 0x14e411740d38482) (w 0xbbe34e86c28383 0x1ea207ac0f50005 0x1641fb861b0682 0x14f417783fb84d6)) (q (w 0x7e432c80f50ab6 0x22fc377870b06ee 0x120c34686d50bda 0xc5c05884d1099e) (w 0x3d600180a700fe 0xbbe07a84d10f45 0x199a205c1350bed 0xfec332807f0d3a)))) (q (q (q (w 0x16743c084d10cd6 0xddc0fc8645019a 0xc5c33982ef0bae 0x199c00180a7079e) (w 0x3d433a865f00fe 0xbd43c440cd899e 0x1207ac3770926 0x13bc071400582da)) (q (w 0x38e1c080dd0952 0xcc35680db1159 0x1824256856302e6 0x374071821b043a) (w 0x1bbc1c081e50442 0xddc1e7818909a2 0x17b4102807f0daa 0x2c406681e50906))) (q (q (w 0x2ae00180ab016a 0x59c17b86270b41 0x158c1dc862311b6 0x21fc246866507ca) (w 0x38e2da8592816b 0x2d41a9845b0639 0x19ac46680e3091a 0x374053867309a2)) (q (w 0x239205ac07f0cce 0x1a5a071c3cf0d9e 0x116407185930b6a 0x19d4102807f016a) (w 0xc06681e50156 0x2ae0fd86848007 0xa05ac1fb0d15 0xfdc44940038996))))) (q (q (q (q (w 0x38e2418712819b 0x38a0b9c4830e15 0x35a071c4bf0006 0x127c39940d781ba) (w 0x206a071c00301c6 0xc3c142ef86e6 0x4d4335400381c6 0xbbe1b282ee88b7)) (q (w 0x10721c4c3890639 0xb3c23484670856 0x213a20ec54d0a6e 0x204048442b85ea) (w 0x12ce24186ac88cf 0x1d0a070c0e10d7d 0x10b411a840d0d26 0xd9417a830c89df))) (q (q (w 0x14de41583ca8a4b 0x15262e580550d85 0x75a313c2f508f9 0x1a4e23e8313013e) (w 0x123e1e5848f0625 0x1a5e1b283730b21 0xc7a34ec4830ce5 0x9841f1431f82de)) (q (w 0x32a35fc44f0306 0xddc2f246cf8136 0x1dce14982288e67 0x1e4436083eb0d75) (w 0x1e6e05380fa8f23 0x4b23d4c3f110e5 0x4ec2f347f3807e 0x174e09d85d29057)))) (q (q (q (w 0x4a41dc2d10f91 0x5bc108484b8d7e 0x13a41b048b5887a 0x3740fa867e86c3) (w 0x105a274c6bb0006 0x53c1e583cd0772 0x11a40c7822d084a 0x9ac0e380570f9e)) (q (w 0x7d4424868a80af 0xe0438b86f50006 0x164c38f849f0fce 0x191a0c7c4cf091a) (w 0x195400181f51092 0x1c7c18b877d0642 0x19562ce87810b26 0xfec37d80c70005))) (q (q (w 0xebc18b85f10642 0xd4c3c085930e3e 0x16742b982d10766 0x17a4063869a8643) (w 0x228237dc5e7082e 0xc3437d8003018e 0x224c1fd80dd045a 0xd4c190875b063a)) (q (w 0x1e042c9871f0766 0xb44267859d0ae6 0x122c1a084bf0caa 0xc8613583af062e) (w 0xddc18c879b07f5 0xe042f880590f0e 0x63c32a813b0642 0x1e042cf8505097e))))))))) (q (q (q (q (q (q (q (q (w 0xc5c245848d0b3a 0x133c32b418f875e 0xb9416d83848633 0xfee241866c8643) (w 0xc7232ac3810845 0x1b041c0865509d2 0x133c25f871f0d8e 0x4c067834e89d3)) (q (w 0xddc18982f5063a 0x195c063869c8caf 0x12b4296856d00ba 0xddc30385c901b6) (w 0x17ac1c08135027e 0x8d4267849f0fce 0x195c06388f48b93 0x12b4296856700ba))) (q (q (w 0xddc30685cf01b6 0x12fc2f88135027e 0x16d44504657846a 0x1a76211882b0006) (w 0x1a1a1fdc00307f5 0x9142c68581119e 0xefc0b180dd01ae 0xc7418d8435028e)) (q (w 0x11ec17b885d03c6 0x7d4189856b08e6 0x1a7432a83fb018e 0x13a42e48657046a) (w 0x164c38f818f0276 0x10041e240d7891a 0x129432a882b0772 0x8d432b80d706ee)))) (q (q (q (w 0x63c09d84e90b92 0x35e24685930e3e 0x159c043805d0129 0xc8429680db070a) (w 0xddc07a85cf095a 0xe041c185f1027e 0x4ec27480d706fa 0x12342c98317097e)) (q (w 0x212c11440d7831e 0x31c189858d05ea 0x235c45284a5095a 0xf1427c889511a2) (w 0xee4001813b026a 0x21ec41f88d9046a 0x35c0ee83e5099e 0x11f40ef862281af))) (q (q (w 0x106420d817481eb 0x9b400e822e82eb 0x20dc246401d84e2 0xe040fe88f4831f) (w 0x12342c9871f063a 0x77625f80d701ba 0x77e24684f30b25 0xc6e20a823504f9)) (q (w 0xc2c984230d0d 0xe040fe87e3091a 0x35c24f84bf0d22 0x7e406b41dd83ba) (w 0x133c46141dd83ba 0x35a0eec00303ba 0x199206bc1dd03fa 0xa0eec66d07da))))) (q (q (q (q (w 0xef2190c23902b6 0x1344329438381ae 0x37445a438581ae 0x120c33581f50d0a) (w 0x35c37680d70dd6 0xe161c284cf10f6 0xee141803b04f1 0xe121dec37d0845)) (q (w 0x1344374438589a2 0x18521c2c0d7070a 0xb8c00643fb83fa 0x7f4335441985b2) (w 0x134420dc0d70906 0x6441414385870a 0x14e0e3805289d3 0xf8c16382c50255))) (q (q (w 0x7340f6810702ce 0x992163c479039e 0x13ce1ed83dd008a 0x129c296c3c303c5) (w 0xc3c18a847308f6 0x104079456b8682 0x4ac09683e30142 0x8c15c871d0576)) (q (w 0x98411240a1810e 0xf2c01581cf058e 0x2840af81b30a6e 0x42409c85c70772) (w 0x1ccc06e862b062e 0xd941b98697094a 0x1c7c06f86030ad6 0x21fc2cf85930a66)))) (q (q (q (w 0x122c18b889f03ea 0x1ae41c186eb070a 0x28606b84cf0dda 0x167c2828641113d) (w 0x1bb405080a710fe 0x1ae41c18653099e 0xe12050c41b01ae 0x134405040df8006)) (q (w 0x58c12083ca8143 0x164412d88c681e7 0xbdc17a822900fa 0x146402985c701ea) (w 0x1294251848d0b3e 0x35c32988830dda 0x13e4190814f028e 0x100411a83c5085a))) (q (q (w 0x8e406f81630772 0x9e206bc3850142 0x304114881704b6 0xcec3ab843f0a4a) (w 0x37c0b180d706da 0x8e411a8401028e 0x5d2050c3850142 0xc9a06bc6fd05a2)) (q (w 0x1f5206fc2f30662 0x34c18640f5888e 0x14d20d9c2f302eb 0x65c14382e308ae) (w 0xe4c1b183b68643 0xe161cd88c88707 0x1b121c9c3f70ad1 0x106e37886d70b46)))))) (q (q (q (q (q (w 0xf741ed8045030d 0x61e4088270808b 0x115e0a5814d08f9 0x128e333807f0cd1) (w 0x13e6050807f0aa9 0x1b4a29ac4810d59 0x1fc353453787ea 0x120c2d045698dbe)) (q (w 0x163624088ec8ad7 0xf322e4c4890b41 0x1c422e7c235082a 0xdac1864655890e) (w 0x31c39f465781a6 0x1a5e23d83268d0f 0x1a761138229064d 0x155c2c188450a9d))) (q (q (w 0x16841f683f90ada 0x120c246887f08fe 0x1bae23f85568d4f 0x15a37dc4810aa9) (w 0xffc1e446fd85aa 0x1fc05086ca8e2f 0x5240a683de8e67 0xe8c1ce881a8e7f)) (q (w 0x19a405084a2873b 0x52446087b88747 0xbcc22b44a3833e 0x1d6e23f863e8eaf) (w 0x1d5a3bec62909f2 0x120431244918922 0x5340a383c68eaf 0x1f5617c82928f9f)))) (q (q (q (w 0x1f8e1cf83a50525 0x5340a3840d0ea5 0xecc1be83268fcf 0x20de21484609057) (w 0x1e9a422c4850c7d 0x10e43d3c14d028e 0x1f543bb4849878e 0x2c00a83e304ba)) (q (w 0x1dde0a681490022 0x5340a584b707ad 0xf5c39f841f05e6 0x160225bc19f029a) (w 0x4d42f947d583ee 0x540f980ed1097 0x524008800b0296 0x2c3be86ac90f7))) (q (q (w 0x21ec0fd8011002a 0x54008800b0b02 0x1ee43d582648efb 0x1eae0a480110946) (w 0xc7c43dc2030c21 0x1eac2c183e90496 0x44005801508b2 0x1df618b877d04d6)) (q (w 0x5340a381991091 0x1eae23f86ac8333 0x4400a800b0efa 0x212427c863e9093) (w 0x2c00a877d0d5a 0x1f243f6477d8022 0x185207cc0a701f2 0x15542e98483105e))))) (q (q (q (q (w 0x5400581470296 0x190a0a5c4810022 0xffc2c187b50986 0x2c00a84590332) (w 0x12ec32145d38022 0x9143dc85830846 0x4400580150f0e 0x1d742e9887b0292)) (q (w 0xecc2b785710b5a 0x5260a5863b05a2 0x186c29e85ad0ba5 0xbcc02c830d045a) (w 0x104c2aa854f066a 0x132c31f819906b6 0x2c3be857508b2 0x52c31d8011002a))) (q (q (w 0x90a0a4c14906a6 0x1e9c1e4862f096e 0x2c22c83e507d2 0x524135814d028e) (w 0x1df42ba814b0c76 0x52600880150016 0x2c00a84c30f55 0x12720a5c63f0022)) (q (w 0x68c3248457051e 0x2c00a87ab05e6 0x68e31f826b0022 0x15d40d184a30f55) (w 0x18fc0a586430702 0x44005801508b2 0x3ea0a5c14906fa 0x14143c088e701f2)))) (q (q (q (w 0x12342cf859d0276 0x100c067854f00b2 0xfcc20f873f065e 0x116425186ad0eee) (w 0xbf41be82d1033e 0x52c0a6814706d2 0x190c1c0857505e6 0x4400a800b0292)) (q (w 0x105c24183fa828f 0x162c02584250f9e 0x1164245848d0b36 0x10f41f482d104d6) (w 0x2c00a81470b06 0x18ea0a3c6430022 0x51e0a581470996 0x18a405084bb0c75))) (q (q (w 0x86425741498922 0x52c0a48146829b 0x2c00a8534828f 0x132c0a386250022) (w 0x51e0a38625108a 0x2c00a87e31095 0x1ac412883270022 0xbcc0a386210666)) (q (w 0x5400584f90aea 0xd9415a41498022 0x188435881490526 0x1ab427c8575028e) (w 0x1d5c00880150016 0x4400a800b0d5a 0x5400586ad0eb6 0x10440cc41498022))))))) (q (q (q (q (q (q (w 0x51c31084590996 0xe5c27b41478292 0x51c26b862a8293 0x66610e81e88297) (w 0x51e0a384d10c55 0x54008814b0f55 0x51e0a3863f0016 0x7ca0a5c36f0d0d)) (q (w 0x3b4272419f81da 0x59c1f185828347 0x12bc0f7843b087a 0xcbc06780ed0b02) (w 0x51c11482270456 0xa4e244855483d3 0x116420188af07bd 0x51c14682270456))) (q (q (w 0x5b40ab43698952 0x504283850b09c2 0x2cc05680b70dfa 0x153c02c80fb0172) (w 0xcbc2aa80cf06d2 0x11642c8839901be 0xa341148227043e 0x122c0a382890522)) (q (w 0x1e042cf85190a0a 0x21fc2cd858b0b3a 0x20aa056c21d0be6 0xebc17e82ff0686) (w 0x3e41bb86ea8167 0x4ec00c80b30aaa 0xa34113829101f6 0x14140a382290512)))) (q (q (q (w 0x186c16885730b3e 0x154c353859d0f02 0x840aa40198d5a 0x3443d8818b038a) (w 0x86400c81e701b2 0x1464299821f0a96 0x1e0402c861b0b3e 0x1ab42a986a70b3a)) (q (w 0x1ab40fa856a8033 0xc4200cc0190b02 0x7d42d040b38662 0x29c05985550172) (w 0xcbc1cc85f28167 0x2cc07d80cf0242 0x642c880ad0b02 0x164353859f0a0a))) (q (q (w 0x100c2a986ad0a9e 0x8941f2840107fe 0xa441468229044e 0x115200cc1470512) (w 0x2b61ef83db037a 0x2b2059c3350621 0x89c11584590032 0x662548147051a)) (q (w 0xcba05bc1f50b01 0x12340678593077a 0x89c0ff86ad116a 0x153c1f581470452) (w 0x2dc00c858303fa 0x160a068c56b016f 0x153a06cc019077a 0x33c0f6816f0406))))) (q (q (q (q (w 0x89c39080d9065e 0x16a400c85830452 0xa24148828d01a2 0x16a206cc581028e) (w 0xa4414680d10406 0x2372090c1470512 0xcd414941418a66 0x5560f680cf0656)) (q (w 0x154c2aa805910c5 0x1a740678339066a 0x55e1148227065e 0x5540ab837d0281) (w 0x13fc090854f02de 0x8a4113858101b2 0x2dc2d080190b06 0xa4414680d10b52))) (q (q (w 0x16a40fd81470512 0xa24148828d01a2 0x16bc2584019828e 0x89c19580cf016f) (w 0x7ec2c080190452 0xffc05640d1828e 0x7fc2e440d98b06 0x344090c3350aaa)) (q (w 0xdf4090869c81a3 0x1eac068c14701a2 0x556198830c8243 0x1bea090c1210aad) (w 0x1ab40a38225013a 0x2072090c12101a2 0x160c1ed81e907ca 0xe1c21d843d0be6)))) (q (q (q (w 0x8ac25884af06fa 0x4842c88019044e 0xa3414480d10d5a 0x153a00cc1470522) (w 0x2b42c141219132 0x8ac22c83e507ce 0x12a40a3828d044e 0x620abc0d10d5a)) (q (w 0x1ab424685930b5a 0x159a00cc15701a2 0x1baa068c0190986 0x159c06886ad097e) (w 0xffc41040198032 0x55e204882081a3 0x16a40b6c4110ecd 0x79e115845908fe))) (q (q (w 0x8ac22c849f02d9 0x7a60a382250512 0x7a42ab84110e8d 0x6240ec82250456) (w 0xa443ac84b3028e 0x7a60a38289051a 0x1d9c19f84f90d59 0x11641158415061a)) (q (w 0x6436f8229044a 0xa2414682910eb2 0x87e0f4854f028e 0x9e413f806705e1) (w 0x89c1128459082a 0xa2414682910eb2 0x19e0f4854f028e 0xc44033836f0195)))))) (q (q (q (q (q (w 0x87c0ec8229044a 0x10543b34067828e 0x19c19f86ad09f2 0x1b7c112822b08b2) (w 0xa3414887590032 0x7a42a781470512 0x11640b684b280cf 0x15a43ac82250456)) (q (w 0xa24148801900ce 0x79a033c147051a 0xa341488759044a 0x5b624f81470512) (w 0x16420f3c33f0619 0xc4434f88150276 0x13e42b485a9067e 0x8a4112816d0aae))) (q (q (w 0xa443ac80190dbe 0x16840a38289051a 0x4842c1406780ce 0x51c11283e907ee) (w 0x21cc3ea412180ce 0x7dc068416d8a9e 0x89c115816d0b06 0x1b7c03382010242)) (q (w 0xa44144828d0032 0x4862e480d1828e 0x5b60d887c10795 0xcf434f84870aad) (w 0x16840a38229044a 0x346090855501a2 0x11642b388b901b1 0x6436f82270456)))) (q (q (q (w 0xa2414680d10b22 0x34603381470522 0x92c18f81fb0b01 0x127c3b383ff0b06) (w 0xfdc112822b08b2 0x153c03380190dbe 0xa4414682890406 0x12ec2ab4067828e)) (q (w 0x1baa033c0d100ce 0x1b7c03386ad09f2 0xa4414682890032 0xe444344019828e) (w 0x346242871080cf 0x125c31340d980fe 0x6c63a787668243 0x3d20f4c05d08cd))) (q (q (w 0x8d434d40f584ba 0x25c15e808e83ef 0x7de0fb8742811f 0x2ca100c39f0cf5) (w 0xc61798031005a 0x7ca059c19708a9 0x5ee07381d302f6 0xcac1a382bf01a5)) (q (w 0xc9a0e9c2f30fca 0x1c5210fc3db058a 0x164404429388fe 0x29623a80a4857b) (w 0x2082178c3a50301 0xd9c00642ff91a6 0x9743dd432b86ea 0xef617b882286d3))))) (q (q (q (q (w 0x9f21fdc3631071 0xbb4209c25b00ba 0xede19d83b688af 0x1c5a248c3910cf5) (w 0xe7c06944978772 0x128e1b3830e893b 0x12421dbc36f076d 0xcc418788510d9e)) (q (w 0xdea258c2f906c6 0x32259c287051e 0x199225bc7f904a2 0x11641f988b709ce) (w 0xae414f881a89c3 0x26c30c42b9868e 0x13de11d886689cb 0x206a27cc3631035))) (q (q (w 0x19aa283c2e705ba 0x142e1b683770a86 0x19da29ac40b0cd5 0x5040f6454b8996) (w 0xddc2a1414182de 0x3ac072869c8aa7 0x1c06545558fca 0xcb412287868acf)) (q (w 0x15ae23f86768ad3 0x15c62b785ad10a9 0x15141ea457590b6 0x16fa1eac3f10f0e) (w 0x12142a54545827e 0x160e26186748b03 0x19ca2c8c3a70815 0x19e41c084d51162)))) (q (q (q (w 0x19d43ce80dd0b06 0x5bc1f583d08b5f 0x199414e866d0bba 0xecc2d882d10af6) (w 0x1354339857110aa 0x1e74101864503f6 0x16bc33485830cf2 0x914222429d8cea)) (q (w 0x11161d2849c87a3 0x12760b787610bee 0x21b424e886f0cd9 0x214405f85a110ea) (w 0x175c1798709061a 0xd4c1ad835f0cce 0x90424b435b8a96 0xdf42aa820f0062))) (q (q (w 0xa7430a83870bee 0x16bc334879d06b6 0x160c33c82030c8a 0x12ba018c6750a96) (w 0x18d4333420f8f6e 0x152c1088485019e 0x135433985dd07d6 0xdf4018866d02de)) (q (w 0x16bc334835b053a 0x19e4101879d0c8a 0x19d2018c6750b06 0x40440d421189aa) (w 0x19a41c088c4853b 0xd6e33a86650672 0x161421481c508d1 0x16d410c821b0176)))))))) (q (q (q (q (q (q (q (w 0xacc1ae8357016e 0x19a41c0857501ba 0x1642c08667066a 0x19141ad82d107ee) (w 0x19bc33082030f3a 0x19d42a585830cf2 0xc610886730062 0x19d401884d70cd5)) (q (w 0x15aa05bc47f0063 0x1ce427c42118746 0xcc417982b50446 0xd6e32b881a86af) (w 0xd8c248809b061d 0x1fa40ae85a106b6 0xfe41dc83690c8a 0xcc41ab866503ba))) (q (q (w 0x11f21abc3e505e6 0x26c04f8329069a 0x74c051847c813f 0x27c18783110692) (w 0x1c1a04fc3b905e6 0x74e06980a3885e 0x168404f80f51036 0x191433987e902ba)) (q (w 0x7741fc83f30772 0xd761f286150cca 0x139c12b82b904f1 0x88c177856a8573) (w 0xad415c88b7056a 0xae61f2835d046a 0xd42177c0e50815 0x34c1cf8105014a)))) (q (q (q (w 0x2961798309060a 0x102a082c7710ad5 0x3d41f68105014a 0x1fa40ae85a105de) (w 0x19cc1fc864507ca 0x7741dc866507e6 0x11320eec2b90666 0xe441ad42b98932)) (q (w 0x19cc45b84e106d2 0x774335833106ae 0x214444e41dd85e6 0xd8c2488067061e) (w 0xbbe179836906b6 0x75a182c009013d 0x213423e84550342 0x98c1a6839d07c6))) (q (q (w 0xa2c179887510d2 0x21441b385428343 0x185418281a10b42 0xbbc33583b905e6) (w 0xc341ba85428343 0xbcc0d0881b01a6 0x102a0d0c2ef0cd6 0x68412e8327074a)) (q (w 0x68617982ef0cd6 0x3ec07c83770ad5 0x167c28282d1019e 0x1e0402c813b0bae) (w 0x199443f86450b3a 0x19ac33981dd0666 0x2cc24742ef8662 0x24c01e82a107c6))))) (q (q (q (q (w 0x3142d080810772 0xd4c03a8313017e 0xe941d383b31036 0xbbc197837d073e) (w 0x4d409d85f70bae 0x186c2df8245045a 0x15cc2c580570f0e 0x16742cd85190f02)) (q (w 0x191402c887f0b3e 0xb440ee82f30916 0xcc433583330cca 0x115202bc6730342) (w 0xf6c0bc82c50b22 0x100c1dc832307be 0xa543aa881a8167 0x14e40ce801d03aa))) (q (q (w 0x13421d84dd07ba 0x162c138804b00a2 0x19842ce859b0f02 0x19cc16881dd05fa) (w 0x221c0ac82450132 0x97405283c5084a 0x17dc07282f3065e 0xcc433580b3026a)) (q (w 0x5742d083330cca 0x100c1dc81a10fd2 0x760ee848d00ae 0x17da026c0e50149) (w 0x19ac082804d0e32 0x3d422c83cf0662 0x16b417982b90cf2 0x5ec32f848d0b26)))) (q (q (q (w 0x222c3f4815d0b42 0x18541dc801d07fa 0x34c082405783ba 0x11641e78057013e) (w 0x1fa40ae85a101ea 0x18541dc801d07fa 0x214c23f871a80af 0x741fe84590772)) (q (w 0x13429a409980ae 0xf1406983050662 0xee430a80990862 0x13600e83fd01ea) (w 0x1e040c5852904dd 0x12342cf859d0a32 0x59c332824500b2 0x19e410987eb042a))) (q (q (w 0xff422c83b9079e 0x11641e781048133 0x6a40dc851c813f 0x62c32f814d0a76) (w 0x61421d824f031a 0x1f341ed82b102ce 0x98c02c826f1126 0x8d42d086650066)) (q (w 0x1e0404f822d0482 0x164c2ce85190b5a 0xc5c337848d0b3e 0x1341fe83b9079e) (w 0x7402b86450132 0x3b4197401d83ba 0x15ac285858c809b 0xbcc19340578062)))))) (q (q (q (q (q (w 0x10c43834099866a 0xe7c1d2881a813f 0x2ce07285a0814b 0xee420081bd07bd) (w 0x416229845504ae 0x188a07ac3fd01e9 0xc6a0acc2f7017e 0x15aa0aec05f04aa)) (q (w 0x74336417b8b32 0x616179874c803b 0x1f42018c48b0061 0x26c113419d818a) (w 0x68604c886d0c6a 0x19da059c0eb0165 0xc433a847f0aa6 0x5ec179830f0cd6))) (q (q (w 0x5ee018867505e6 0xc433a83730ad5 0x754179875083ab 0x84e1b3878883ab) (w 0xcb443e825f1036 0x4d42fb80a501d6 0x7540bd82f3033a 0x9c60078566849f)) (q (w 0xbe186802f06a1 0x206a127c24f0a85 0x22f2158c391072a 0x4e402485bf0a0e) (w 0x167c28280a701f6 0x4b215cc1dd091a 0xae4067832d0586 0x206c33a812f0bee)))) (q (q (q (w 0x19ac158817b0062 0x42425881d5049e 0x67215cc24f0cd6 0xac415c85d710d2) (w 0x5ec0ea824f0cd6 0x226c093417b85e6 0x3ac04087db008e 0x18542bf87ec808f)) (q (w 0x1854023819d02f6 0x4d42fb8057008f 0x9cc02487f10b7e 0x224c322826d048a) (w 0x19ac246859d0f02 0xcd433a81dd0662 0x150c0bd83330cca 0x7560bd83310cd6))) (q (q (w 0x93e0bd83310f45 0x11a08bc367022d 0x21c0488057056e 0x16fc02481171036) (w 0x17dc199866500aa 0x5ec198866b026a 0x11a02bc24f0bae 0x3f408985a104be)) (q (w 0x2cc0248087024e 0x199402a85bf00de 0x1fb2089c17b0666 0x15c089881b06ce) (w 0xcc433581350bee 0x175c0ea822d02f6 0xa740934057849e 0x11c075808104be))))) (q (q (q (q (w 0x16fc02b8307033a 0xccc332804900aa 0xcc433581350bee 0x11e12785d702f6) (w 0xbcc023818701f5 0x167c28283330cca 0x774246859d0f02 0x11e0bd83350cea)) (q (w 0x1643f7881101f5 0x199417980470c8a 0x1e042cf85050666 0x19d40ee848d0b3a) (w 0x242023c17b066a 0x2cc07d806f0092 0x20c42d04055819e 0x49c19780fd04be))) (q (q (w 0x1414179808700aa 0x19d40ee848d0b3e 0x49a02bc17b066a 0x1cc08b405580aa) (w 0x204042819d034a 0x404109849b00aa 0xbcc30a80571036 0x774246859f0a0a)) (q (w 0x16fc16583350cea 0xcc4335804705a6 0x150c0bd83330cca 0x102c0bd83310cd6) (w 0x11e0bd83310cd6 0x1bc08b808f1035 0x184053813b0bae 0x11c09a85f70166)))) (q (q (q (w 0x8140bd83310cd6 0x17dc026813f0b7e 0x19ac1798325026a 0x11e0bd83350662) (w 0x4b409480870539 0x4d409d85f70bae 0xcc4335813f0b7e 0x63a023c04702f6)) (q (w 0x5ec19a867503ba 0x5ec1988534809b 0x15e0ce882680ab 0x93c2eb83750d42) (w 0x19ac2a28055008e 0x116a023c17b0662 0x24a02ac17b0662 0x15e02b808f8102))) (q (q (w 0x19cc23f84cf0ced 0x19ac199866505a2 0x5ec19a86750662 0x1d417480568123) (w 0x19cc3da801c80af 0x4ec1a985d700ae 0x17dc05280910766 0x12342c985ad00aa)) (q (w 0xdf4026813f0b7e 0x19d433581dd008e 0x760bd83350662 0x1c22023c2410fd9) (w 0xbcc19a88510342 0xac1548242809b 0x15617281e88057 0xaba02bc3f90919))))))) (q (q (q (q (q (q (w 0x1b52038c23d00e2 0x1e4c1124091890a 0x642b640a58792 0x29605281630167) (w 0x1641fc885900ad 0x45e0a386368227 0xf2a0bdc47f0e19 0x1b5a0c3c163047e)) (q (w 0x2840bd418f88fe 0x75623f865a833b 0x4a0eec15f086d 0x1b4a090c44b0242) (w 0x11fc36241e98902 0x89606983c48427 0x1b1211ec4870dc9 0x121c386423f890e))) (q (q (w 0x1b5403f86e28487 0x34606886d4849f 0x9c212fc4890da9 0xbd4188830d06ce) (w 0x89443b849684db 0x9ce1ff83b901a6 0x18da04fc235013d 0x16a20a3c1470fce)) (q (w 0x36214ec36306d6 0xbe403340d98902 0xaa6202845680cf 0xaf210fc25d043d) (w 0xfdc20e42b187e2 0xae614782c6856f 0x1be215ec1890df9 0x1c32163c6c507da)))) (q (q (q (w 0x1be2169c65b07ea 0x28a174c70d07ce 0xfcc38640a38466 0x3405942ef8d8a) (w 0x1b141fc865a85f3 0x1b341f7864e860b 0x15603a8054860f 0x2202184c39710d1)) (q (w 0x2843664323817e 0x3bc0f9432580fe 0x196c050864e86a3 0x1ec429581ee86af) (w 0xd6e1d7873083df 0x215a1aec1fb0d1d 0xd8c21f435f86de 0x4fc2e6439d85ea))) (q (q (w 0x36626f80d88747 0x50606e83810281 0xd9c0b38161071d 0xe0409d85ef0ac6) (w 0x1bc410a80dd0e2a 0xcec13a868f0dca 0x22140fa86230c32 0x155c0b282f70182)) (q (w 0x28c04f823900c6 0xb4c18282350552 0x18e32d83ef0df2 0x155c1a481cf109d) (w 0x18fc468851f1072 0x58617a82350772 0x188c1b3813b0bdd 0xbd40b08165005a))))) (q (q (q (q (w 0x106c13e8253071e 0x27c05182a900c6 0xf9417e8239046a 0xbb41f786f907f2) (w 0x19c432d82d3060a 0xbac09f86f080c7 0xb4c18280630b9a 0x74424d842a82c3)) (q (w 0x1fec0f881a5071e 0x28c04f83b90c7e 0x18e03183a2813f 0xe7419d8889071d) (w 0x28c0b080630de2 0xf9406c86d7046a 0xfbc37c830505a6 0x27c17f40638cb6))) (q (q (w 0x19c412b83b90e6e 0x1be403186e507ca 0xc14169865b07de 0x27e1bb87f680c7) (w 0x2dc33b801d0f05 0xc5c108401d8b1a 0x2de0b7820e8147 0x11dc34d80270ea5)) (q (w 0x7461fc87ee82c3 0x28e01880a30ce9 0x19d4051801d0cd1 0x1dac2c9401d8062) (w 0x28e16182668063 0x1daa0f8c1fd0039 0xaec3b4420f82de 0x6ee0e581ba8423)))) (q (q (q (w 0x72e1dc83fd1079 0x1dea105c2190415 0xea4095421586ce 0x99e0fa801c84a7) (w 0x1b5a13ac4cb0485 0x72154c6e501b2 0x122436942c383fe 0x31405f80b285a7)) (q (w 0x135413a82c285ff 0xc1624382c284eb 0xdfa1a4c4890d69 0x20343ee437f8c02) (w 0x28403f86d28747 0x5ce13a81728753 0x5ea1d4c3a902f5 0x5ee13a870b09a2))) (q (q (w 0x9e21d4c3a90dc1 0xea4385425584aa 0x1ac438643a984ea 0xd1c1d2847f0dfe) (w 0x183c15a80b30e76 0xea40f4801d0286 0x9d438586c102e6 0x5cc19981e882e7)) (q (w 0xea413a870b0d82 0x5cc09a860682e7 0x720b9c17b0dda 0x7a60fa817b8906) (w 0x39e07780e70165 0x1b2a0fac47f071d 0x11fc378438f8902 0xf6e012828c8753)))))) (q (q (q (q (q (w 0x1b6a192c3250db9 0x17ec00e43dd8e66 0xf1c11d843887bf 0x5941ff83b9092e) (w 0x132c0ff83de87c7 0xf7e021812c83ff 0xb441fb88410c35 0xffc1dc83d70876)) (q (w 0xf9e21c885287af 0xf5e3c6858b07ad 0x1cba0ffc1fb03fd 0x12b400c43ed890e) (w 0xc8c00c440581b6 0x3ac409440b90ae 0x10761d2832e8837 0x18c2215c32b10a1))) (q (q (w 0x20b2218c5e10186 0x6f401c828108d6 0x7fc0f287b902ae 0xed41d541578772) (w 0x3040f141bd858a 0xcd418641cf839e 0x107c0ab428185e6 0xee40ff81e5008a)) (q (w 0xa2c139404587fe 0xe9404c41218242 0x65c1f1415784ba 0xb1617a84a284e7) (w 0x4aa153c2a7092d 0x1cc3bf43ab810a 0x9fa08ac3ab022a 0x1dca12dc25b00fa)))) (q (q (q (w 0xc0c29643ab801a 0x4c17c430388f6 0xed61be809885f3 0xa9a17cc01705f1) (w 0xeaa153c3ff0772 0xce436243ab8026 0xcfc362441f8552 0x140c07d441f883e)) (q (w 0xdcc17c44378a62 0x14cc3ee443986ca 0x1eb40b2443f8b6e 0x214c11982a70542) (w 0x80c022819707ce 0x132c16181d90986 0x11626a83b90812 0x107a153c2e105f1))) (q (q (w 0xb0c1358045090e 0x132c1f640458996 0xf9e09d82e18586 0x10ac430815701e1) (w 0x7fc0f28009000e 0x9ca004c2f3066a 0x87c26184550406 0xee41ff884709aa)) (q (w 0x76419a82f30012 0x1b5a004c4cb0586 0x132c2f780090f32 0xb841f382c3090e) (w 0x2616184cb047a 0x1ee445182c10241 0xf8c0cd81d7032e 0xb0c0ec84cb000e))))) (q (q (q (q (w 0x1141ff861f001e 0x7941dc8009062e 0xf5c297400f83fe 0x164007816703da) (w 0x11640ff80dd0312 0xc5c15480450d8a 0xc1439788470012 0x80c32d40098996)) (q (w 0x2626583050012 0x2426584d50e19 0xc8a004c2c3090e 0x394194400f86de) (w 0x13a409b404585f6 0x215a078c2e30466 0xbc187412186ee 0x9a2017c49306ca))) (q (q (w 0x13b43da41578da2 0x66e21f84fc832f 0x75e18284cb0cb5 0x7fe0eb847f0cb1) (w 0x193c0eb84810cb1 0x194423f8356843f 0xe9c072879684e7 0xb8606280468553)) (q (w 0x11fc17dc48106ad 0x1d401e8404860b 0x11cc188403d86ea 0x75646581d48653) (w 0xf5e0ff84d10cb5 0x7fc1ab82b50ca1 0xd5e17e81d70cb2 0x17541eb813b0ca5)))) (q (w 0x196c1ab837707c7 0xcac02341ff83fe 0xd5e2ce887e8657 0xa9430e838b0a9d) (w 0xdc22142a585e6 0x210c11882a5061a 0xbcc19986a9112e 0x463))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,139103724535895),(2,13958232730964579545593444893926244356),(4,2040039),(6,119860593524869),(7,1013428677709635731),(9,119860593524871),(11,119860593524883),(12,80273342496881),(13,10920940892388331790341),(14,1474612),(15,59847953106111429574983815),(17,7674764363555627212942),(20,990882638268104837),(21,116561655931021),(23,5131999341297973902823682334802054),(24,207263780757542),(29,8560262142083443753095),(30,64382863811737783951827057),(34,999917878961758355),(35,990910129816895621),(37,111225640025578960065265737),(38,9187478468785342161058),(41,10920981455571303825425),(42,7564070381167729320071),(43,206716306792489),(49,1134999473396588649),(51,1013430327178879111),(56,71334740884036637108084869),(62,1044962122310688903),(63,16979255381),(68,6862963503626974257287),(69,1148531716178305178),(71,936836143399403655),(72,136353669947512),(76,1121518367436087494),(78,1139534415213011140),(79,9335020892328060952733),(80,139102516093015),(81,126457260597391),(82,594281344893407867997734977670),(85,136904230830134),(86,76775645027646455489872070),(89,131951194325124),(90,136905304703030),(91,38387453524891682654838825),(93,2576128490155799620174094440783916),(102,12101573063096723341353),(104,138555109834872),(105,119861063303365),(107,13577884560991651110985),(108,138546787311701),(109,990909026547146885),(111,1013431976379195590),(112,1396163716931985415),(113,1139537711398051893),(115,1080982120351064196),(120,8892375597402568597673),(121,1062973771169046661),(122,132506655056079),(123,103371459602794642972270614),(124,812155164624347540534145392661),(130,9372026984761090752713),(137,544975691784421417),(138,5172564149018489465749119089934481),(139,1966243),(141,1139534415213011077),(144,9335025395928023670917),(152,86871888756833),(155,132504910110884),(158,999917878961578119),(160,38387564200849228427616297),(161,968391031363379333),(162,170982581846078),(163,14295834787),(164,1148541614467752086),(165,1013428127954018461),(166,1720444884026351671),(168,11363433064927097757716),(170,8302025743299115630788),(171,69521425946093487897436314),(172,990909029500035219),(174,7859249837935705792647),(176,574468561313742256951499489417),(178,810742502202318980),(182,8338919220998489481364),(184,69825901027375),(185,16107044936),(186,8117549295912521187534),(187,9298172442926566744188),(189,1474681),(192,999912927401263249),(194,972895731307413637),(195,1062973770632175749),(199,138552693170260),(202,37480611392548597035008028),(203,38387564200849228897681488),(204,38387564200847577012576287),(205,572017632325591071),(206,1080981016678367319),(207,968374537145335967),(208,75263823593770421912248452),(209,549710363957796167558068674705),(210,102266259734690),(216,9298240004618700071108),(217,8117549295912655429838),(219,138546787041332),(220,210015244132399),(221,51510160980015761200673883918822588432),(222,9372022472365773111510),(224,1747442840008957956),(228,136354475212829),(229,132506654777517),(231,117110136406163),(232,12101609091893742321705),(233,8892371094902989766861),(234,8154420260561224671272),(235,16711483432),(238,1017926228882399405),(239,544992735825420343),(243,9187469457737461080260),(244,1499257),(247,279796514062347898620161081366),(248,1384500),(250,1135026966690889849),(251,574469468081893935421320233092),(255,117111478616104),(256,986407080079646870),(260,1013423726283374737),(261,15385156547615750807578),(262,124258908332187),(263,1860043276791767081),(264,1148539964797608115),(265,138551887863880),(266,986405427054092436),(267,144295676237479092629783422816950273032236),(271,14228455464),(272,1491011),(273,1085485721992159433),(274,8707908162163903733966),(275,896305396087570564),(276,950348591616016516),(277,124804368744580),(279,1459212463857246212),(280,631415314425772266418519474216),(283,66498890031625530464845957),(284,127007888842916),(286,138552827101237),(287,138551887462453),(289,138554572144693),(295,1139547059529613432),(297,1148531715104522382),(298,70125667467950870096281735),(301,70126220951342822477824135),(303,136353669906485),(306,963883583378350214),(307,1499188),(308,1035945575865442438),(310,8080646798915438805127),(312,98966516703367),(313,963862687354880040),(314,2039920),(315,72544146368541726703468748),(320,1121517267924459716),(322,262470492037476332790507159556),(324,923326993851793540),(326,932334193106534532),(328,986377388634980484),(329,139654889193593),(333,129661279064764051601522700),(334,9150598491986426708088),(338,4381532852988517489972425398468648),(339,8855450585157538005193),(340,1148536113151058067),(342,138554573168781),(344,10920936402533539455012),(345,38387564205347329960124424),(346,120960709206217),(347,539068416266718458408634578121970246172713),(348,51512270585850958381636399791096651798),(350,61151141169391593414181528538412556305),(353,2039860),(354,986407079945412756),(355,9298194951023394496617),(361,131955623329845),(368,990910129816969349),(372,9298240003512342618217),(375,9298239987019668201577),(376,968387730009669777),(380,131956026753228),(381,756672915240050728),(383,1080981019094589574),(385,1067470223836750005),(386,92367097618472),(387,8486457129394494054484),(388,9408852906269715611783),(396,139099496120360),(397,7859249834636969582728),(399,3837386685926659776553),(400,628946386297930151885490462885),(401,990910679572783251),(402,1139537163924217958),(404,1130522268021588116),(405,7933059331675972075653),(418,15495837029652341907482),(420,116561654906933),(423,932332544107618440),(424,968374537145335943),(427,235303609442377),(429,16711950460),(430,138555176222774),(431,8302007727800288780421),(432,2515281262251981731506388558430236),(436,8523409190731657134287),(447,2576128492272046993798201084141572),(449,8302021240249244057759),(450,8302025743848468373649),(452,1540300897656692758),(453,972895730300788883),(454,138552827387990),(455,123159530381408),(457,111225344864155832655675433),(462,123709756711113),(464,9408956492908697215096),(465,69825498374175),(468,138553498476640),(469,981900731069595794),(474,1121514519011049567),(475,8302034749398523125917),(478,972894630655205523),(488,108206203155103788065808425),(490,279807698139001512914401435686),(491,15100870696),(492,936843840786145422),(493,7637681711578803675270),(494,1139533865389334624),(495,999908529354686599),(497,11275567144),(502,138555175993397),(509,1013430326977396884),(514,66498779107938667024400497),(517,66498890031621679220834417),(521,70126220870269782511984775),(524,1085487370991116421),(525,8523368657784919023751),(526,7933045821429597331606),(528,10920940906132697063460),(529,1860056472676524126),(532,309519165997544756919495245870),(536,7822234720708013490204),(539,170975534678024),(540,1139542661952872654),(544,119989097659022580941733892),(546,1004420928699408543),(548,8892375605650314879142),(552,1148555357825917087),(554,1144046262788145326),(563,7674561686727914750087),(584,1013430327178879126),(598,990909026681462931),(601,1135030266232430748),(602,38387564205356127059689510),(603,8043748802220925706402),(622,1751936540138848260),(625,1787965337157812228),(626,968391031363133587),(629,4464607518978239553577),(631,9335137987568781041812),(632,9150598493085333971064),(633,71939646596776410226475208),(634,9335169515514951745656),(635,1013428677710028948),(637,3514641),(641,3514649),(642,3547417),(644,614080828813020949703210180728),(646,31433842382078812067364872),(647,130857387614409),(649,13614165527149926465544),(650,3481897),(652,3547433),(653,14352044320389790793794),(654,1783483730447679532),(655,7859209291242790887558),(656,1035947774888738918),(657,999917329072070806),(658,1139531116745236676),(665,3547447),(667,8855391985029087920169),(672,4169450589554852831249),(676,1117002668415320073),(678,14610298737421724516418),(679,756685010740740136),(680,7933005284632488460420),(683,1134987379439861884),(684,12581147876616525348872),(685,227055460081686),(687,3449175),(689,423386197419933718),(692,6653180060665117642640497196998697),(697,3514721),(700,1337629569448730662),(702,3481959),(703,537330359618496353912682061958),(707,3121521),(708,136350046027805),(709,3481969),(710,14228553849),(715,3449209),(716,9335065929974743187604),(721,1085491219550249096),(723,138552693194805),(724,1117012568181407864),(726,3383679),(730,1860056471602651191),(743,1062966623538061476),(749,67405584369311056089612424),(756,990910679572783237),(768,1787965339640979460),(777,8560329705974398574767),(779,1139534415213011092),(780,118211795820692),(781,99136086640987943144554504),(785,990909030104375444),(790,1130524467044843668),(793,139104060407987),(794,1121518367436087446),(796,64987621932496274090868764),(798,1396172513025007638),(800,10330568534580795875348),(805,1130522268155822230),(810,138555109081141),(811,68010121106633660036661453),(817,1126002723327828125),(824,138552693194873),(830,1139531116677685405),(836,1139529467276009619),(841,5071162016309453935514758474547380),(842,968373436358566035),(843,999917878962077875),(844,170428463505427),(845,8560239617486827618436),(846,67103352950414751847989380),(848,999917325447733383),(849,65289669037080275546341511),(850,9335025395928627847325),(854,1116972980930379896),(856,1139528917520589001),(857,9150589481488032718968),(863,1040455772629491847),(871,810733704968315012),(897,123151745204276),(899,132506990731460),(900,1121517267924459668),(910,8855446076609772716231),(911,3383639),(912,3383607),(913,4685981958661636341798),(914,69824827285535),(915,1130524467246309524),(916,139652204838965),(917,1013428127551529110),(918,7969952822025367494789),(919,138555176222816),(920,16711123040),(922,8560262144832222838920),(926,7969952819276588228756),(928,9335025395928627650708),(929,972894631594893460),(930,7969961829224622055559),(932,3383655),(933,936859233948934277),(937,1044959372659728548),(938,1017933926738911410),(942,3449161),(943,2892105),(944,572010482681298975),(945,89464975227449398050234376),(946,262470492258846274375257702404),(947,9298240004618700030148),(950,614081131044475847313122689144),(951,139104060399773),(954,116560446799925),(956,8781695141208057848015),(959,77075699505508196780597405),(960,3514697),(962,99136086609449551411879944),(963,12101573072442572193833),(965,9408830389920510238877),(966,3481929),(967,1062944630822379665),(968,1080990367828746281),(969,1044959372659425413),(970,138549069316193),(973,153941627289608),(975,138552692867125),(976,959367336615452819),(978,999886538451083406),(980,463918595274367017),(983,972895731307806868),(985,99136086640974748803276808),(986,1720444884228038750),(990,1013430327178879174),(991,10604478481),(993,16913170553),(994,124257968619629),(995,569517707998579934010404946054),(997,12101573076290862874641),(1001,779209056929824904),(1003,1080973869852729385),(1004,138004548583588),(1007,614081131044475853360503857272),(1008,9150553421901131186296),(1014,990910129817288852),(1015,12101532530700077023273),(1017,999908529354752135),(1018,8191322758109539254407),(1019,8117535783463230546077),(1022,257520848090887012944982867976),(1023,4685981958108659130390),(1024,7969961829224622252167),(1025,999917329072046230),(1026,9335169515514481582200),(1027,9335115471767049961634),(1029,9150670547930928717944),(1031,999917328870326343),(1034,959366236432547868),(1035,1013429776953188487),(1036,1148538315999994054),(1039,7969961829225025052831),(1042,8523395679382683246727),(1043,990904628500660369),(1044,716152064741277831),(1048,114358941237381),(1049,1540300898059345942),(1050,12987016787982040137801),(1051,500916415587240220985275169935878724730926),(1052,990912328840544404),(1053,99139185734528572896911368),(1055,1080973873006977129),(1057,972895731307823254),(1064,990910679573217413),(1069,106390158108042179981795401),(1070,1139548160517644445),(1071,139104999932109),(1072,972895731106570390),(1074,9335174015816043831444),(1076,999917878962176135),(1077,8191327264457945768071),(1078,1121518367436087431),(1080,8191322758108935348359),(1084,72846340893922941463986312),(1087,206716307120201),(1090,972894630990479507),(1094,1085480220675416200),(1095,9335133486711153532949),(1096,8302025743299115614367),(1097,12101532530700077006889),(1099,981897982156013608),(1107,1927610467087081566),(1108,124809201172684),(1109,9150598490336890331256),(1110,136349106503777),(1113,74962182511230070920511590),(1116,4685981958111478079561),(1117,8560226109437797523465),(1128,1044959371854258309),(1135,8560307184677793996933),(1136,614085964017460524390579626057),(1143,1148555359436914895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611324,get4 s2611324 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611324 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec1d188170ca5 0x200401b85f50c8e 0x176c44b43e78e8a 0xf9c2a782a5004a) (w 0xbcc19387af0716 0x1862152c3331086 0xc9c1a382a50616 0x197415a833305e6)) (q (w 0xa9440c8230854b 0xad40ea82510666 0x720eac2fd04e6 0x31c00e414b8296) (w 0xdd411d8314818f 0x9461d288968463 0x20cc139c4d107b9 0x164c38f831701ba))) (q (q (w 0x12fc36c42a5891a 0xa9624080a1054a 0x12320bdc1fd02f5 0xf72018c16f0062) (w 0x12342c985b5099a 0x7f42c6430b862e 0xc2c36987ff05f6 0x1fc36680dd093e)) (q (w 0xbec0bd830685f7 0x14dc32742fb80fe 0xc03f81fd099e 0x16d4139400385f6) (w 0xc5c001848d0b26 0x78e0f1801c8007 0x72065c1d90195 0x2f400e40c38186)))) (q (q (q (w 0x306060801c817b 0x72064c0c90039 0x73400e41e183c2 0x56e0ad801c839b) (w 0x720afc15f0039 0x764102416382c6 0x5960ec816483fb 0x72102c6a50039)) (q (w 0x1fdc00e42738d2a 0xc1e396801c85f7 0x72185c8150039 0x76434d438b8c72) (w 0x50e0a1801c87cf 0x721ffc51f0039 0x234400e44098efe 0x38e0ec80e2883f))) (q (q (w 0x72215c1d90d25 0x3cc00e42b98572 0x10fe0ec86ce81e7 0x721dec3bd0039) (w 0x29400e4187830e 0x7760ee801c814b 0x9c2136c1d904d9 0x27c00e427183b2)) (q (w 0x5860ec8160813f 0x720e7c1cf0039 0x7640fb44318862 0x72e0e5801c83b3) (w 0x7208ac1150039 0x198c00e41f78606 0xd9c1ba82f8803b 0x10f42bc818a8607))))) (q (q (q (q (w 0x8f2027c04f07d6 0x7b211ec2c30996 0xb5c15341ed886e 0x6ce19881b2854f) (w 0x166404d88690d39 0x5241cb82f30236 0x4ec2f6409b8662 0x5c272872a85af)) (q (w 0x10de15a836b06c6 0x1d0c13d813d07b5 0x12dc1ca82f3046a 0xcdc08b82f9054e) (w 0x10dc15a836b06c6 0xa7213dc223027b 0x4f4269827b03ea 0xad41b6836306d6))) (q (q (w 0xe00186d8827b 0x34a03fc07f01b1 0xcc404e88610922 0x41428740d985e6) (w 0x7d63e985ca820b 0x8cc217840d0789 0x10540ad83cc8467 0x103420c828284f7)) (q (w 0xd8e09f85c4866f 0xdea1edc4830ca9 0xb6c3514419853e 0x55e0ab8130886f) (w 0xdec454842d0449 0x11b40c885ce8887 0xbd43a1802500d2 0xbac17682d90886)))) (q (q (q (w 0x8d413f8279053e 0x1494221429f881a 0x88c20682350d62 0x940b087428447) (w 0xf32032c23500ca 0x94016828308da 0x9630c840d046a 0x51c01281a10ca9)) (q (w 0x3c40b240258c32 0x4dc20684c10642 0x4dc14180270caa 0x941a3837b0832) (w 0x8d409e82570446 0x96241829f081a 0x13d440582c108dd 0x8d41ed8525085a))) (q (q (w 0x9e241829f081a 0x9a426984c90965 0xa7c01280270012 0x8cc2d1837a804b) (w 0x13bc0ec847700be 0x1c138826d0e86 0x962068235004a 0x11dc17b88df0195)) (q (w 0x8d4012830d062a 0x21e40094025881a 0xf9c114823300be 0x17a4191847705ea) (w 0x103411a8147061a 0xb640ae4027804a 0xbdc1d583e70452 0xb62068235028e)))))) (q (q (q (q (q (w 0x17e00982d904a9 0x1d4c176819100d1 0x89c115827f04f2 0x51c0168743017e) (w 0x9c1ba836700be 0xb611a840d004a 0xd9c0168065066d 0x103411a8025004e)) (q (w 0x17c20f828c804b 0x1d0c16284770756 0x10340a380c70e7a 0x9e11a8025077a) (w 0x9e418682eb0885 0x89c144828d0452 0x941de840d028e 0xea016c027046a))) (q (q (w 0xc1a02fc05f05c6 0xb2032c41f08ee 0x94032823500be 0x11fc347402d881a) (w 0x179409c85c680bf 0x7242f6406982ae 0xa3c01380688197 0xec176834b073a)) (q (w 0x19414888690772 0xd1c1de8147081a 0xbd411a8025061a 0x4c42e34069805a) (w 0xd409380f18f7e 0x9c034827f006e 0xc341a58347073a 0xa4401d82ed05ea)))) (q (q (q (w 0xef40a38065005a 0x9e11a840d004a 0x1d0c01381e10ea5 0x1034012802d05ea) (w 0x4fc23f85cc804b 0x2841b1402785da 0xbb40128333004e 0xb6241827a804f)) (q (w 0x19617b82f50755 0x1a619983dd0751 0x9e012833b004e 0x1a6012833b00d1) (w 0x77a093c1830891 0xe04216847f00c6 0x94199838d00d2 0xb4031c17b085a))) (q (q (w 0x22ec1e9402d846a 0x164c28c87490316 0xfbc0b7848d0b3e 0xc2034c6510dba) (w 0x11fc37c403187de 0x1a405081ff0062 0x1c1c1e6814f005a 0xccc206823500c6)) (q (w 0xe32013c027004a 0xccc01386e7097a 0x1314149402d804a 0x9e01680a1004e) (w 0xccc34180a100bd 0x9e0f48025004e 0x252016c1350c11 0x172c02e827d007e))))) (q (q (q (q (w 0x8d419d86ef027e 0x9c012833f081a 0x1ab406481e28063 0xcfc0138031039e) (w 0x10343a98479004a 0x9c45686ee8063 0xc4176833b067e 0xbb44564031804a)) (q (w 0x17e2628712807f 0x1bbc19986e30702 0x9419f80270676 0x59c0b788b280c7) (w 0x4ac0de82bf0ac6 0x3f41ba85a9010e 0x131410a87df095a 0x4fc09a85cb0c12))) (q (q (w 0x18c09d85ed018e 0xc40ad865901ba 0x1b8c20682670d1a 0x9c19d86ef0666) (w 0x1bbc01f8025067e 0x94013833b067e 0xfe26786548063 0xc4012833f004e)) (q (w 0x4c02a83ac804b 0x118a013c05d086e 0x14c0e3814f0f8a 0x14642c580270b96) (w 0x10f43da85b70b66 0x100420a86f70cb2 0xec23b871307ca 0xdf4356830d098e)))) (q (q (q (w 0xedc1af836f001e 0x4f419d870b046a 0x94377839d054e 0xe74153876c801f) (w 0x10041344027804a 0x9c00388df046e 0xc341c2847705ee 0xa9c09e833b046a)) (q (w 0x182401286ef073a 0x17b409c85cb025e 0xa9c4184027801e 0xa740438025073a) (w 0x4e42e586ef004e 0x3c2f6812f0c12 0x2cc3d288848063 0x21c018809500ba))) (q (q (w 0x9c1b5829d09e2 0x4bc09c86090b96 0xe74153800f0bda 0x3e01286ef0676) (w 0x10da013c0bf1109 0x154032403180ba 0x1424181830d0816 0x943858235004e)) (q (w 0x4d4304813f0b96 0x9e007813b0bda 0x100432c81410ded 0x1c2c11a827d0636) (w 0xccc371800f004a 0x8e437b403b804e 0x1c2c32c81650282 0xccc371800f004a))))))) (q (q (q (q (q (q (w 0x5c40ca4063804e 0x16140ed84650356 0x10ac103855b0a4e 0x1bdc21283bb087a) (w 0x136c24f80e310ba 0x9dc0318193029e 0xd34346803b0596 0x33c07480410086)) (q (w 0x29c063812b0702 0x4043118713024a 0xbe403281f50f16 0x1c040805500ba) (w 0x1c04012870b046a 0x182409f85cb075e 0x3c09d85ed026a 0x142401383330dc6))) (q (q (w 0x172c012870b080a 0x17b409a8609027e 0x1a32003c00f0276 0x1424181402784ce) (w 0x4fc2e58025000e 0x4ec2f681350c12 0x94c26d4007801e 0x5641818377010e)) (q (w 0x18242f6800701fa 0x4fc09a813b0b96 0x1e012800f075e 0x18640a180c10165) (w 0x10cc32a400f804a 0x1060af81e28077 0x209a021c39f04a1 0xddc06d405586ea)))) (q (q (q (w 0x196c43f831880c7 0x10c350406588fe 0x17d42de823b0afe 0x8b441f81350f96) (w 0x81404f84cf0632 0xf5c32982f30c22 0x11fc32d83050ca2 0x1934032859d0f02)) (q (w 0x10e0ea83e30906 0x87c02181d70cb1 0x1bc061811c8087 0x12e168804a80cb) (w 0x72034c16303c5 0x2429040bf892a 0x7c402140db8b52 0x40615d877881d3))) (q (q (w 0x7ca095c0c50655 0x1a02077c0ef02fe 0x56c02141318902 0x50e2d584a0826f) (w 0x36a0a3c2030085 0x30c0f140db8cae 0x1ac401784b682af 0x1bda017c25905e6)) (q (w 0x4620adc3e907e6 0x1ae205ec0fd017a 0xc9c34e802f0236 0x129a017c2f310d2) (w 0x133c059415d8fb2 0xc2c21841618aae 0x5c61d2886a82cf 0x2920bdc28703a5))))) (q (q (q (q (w 0x103c02140a5822e 0x5fe2018042822f 0x10a0c1c4070085 0x184021418b83f2) (w 0x16e02d804280c3 0x10a0bcc1790085 0x6240b2404382fa 0x5f60c4841682cb)) (q (w 0x7f2035c18900d5 0x116415e41898312 0x64e23f81608323 0x5820cac1370791) (w 0x12140b041a1890e 0xf240d7816482c3 0x45c0ca41ab878a 0x1ab400c8274822f))) (q (q (w 0x6320c9c193035f 0x794110801b000a 0x82c1a282b6800b 0x43c08580a909c6) (w 0x6e0f28221015e 0x3e40a582d10de1 0xbec20e830281f3 0x91424086d705e6)) (q (w 0xfd444981d1045a 0x1b9406785ef0e1a 0x19c20dec0d50c16 0x6f416886f10296) (w 0x1e0407d86410dca 0x17bc02c870d0a06 0xd820dec70d06ae 0xf320e4c61b052e)))) (q (q (q (w 0x5520e9c42f0476 0x284109415585e6 0xdac11d81550d6e 0x120c09b41d58676) (w 0x7541fc83e503a6 0x74c0ce86e083a7 0x8ec0aa81d507e6 0x195409b419d86d6)) (q (w 0xf141e483f70866 0xa2c0bd83b90e16 0x674361823b07ca 0x1c2a09bc33d0676) (w 0x4dc0ad81d389b2 0xcf419d819d0d86 0x56e2688654826f 0x6762e585490f65))) (q (q (w 0x1b0a0eac33d02b5 0x62c346419d833a 0x7560ea80e88317 0xcec36187a9004d) (w 0x99a0ebc33d0dee 0x7543d4868d0076 0x1b8c37b833b0d86 0xcf41b5823b02aa)) (q (w 0x14640a7805283b3 0x6740be8547079a 0x4dc0e985cb08b2 0xcec36181d50496) (w 0x8ec0aa86e30dee 0x6760ec833d06d6 0xcec1e684d902f9 0x5940eb41d3867a)))))) (q (q (q (q (q (w 0x1c4157807703a6 0x7540ec819d05ce 0xdac11d81550dc6 0x31c08e4071867a) (w 0x89401d819480ef 0x195201dc28702fe 0xd4049416581c6 0x5943714035812e)) (q (w 0x1c41b5823b02aa 0x8ec01d4097867a 0x64a01dc3b90516 0x172a047c7a1011e) (w 0x64c2f68139006a 0x78a0b2c0c1018e 0x5920bfc31308f6 0x119c30441658192))) (q (q (w 0x65609c812f0b96 0x1f40ca811d0bd9 0xbdc0b183bf0326 0xab40b2831302fe) (w 0xee4145817b0866 0x8ec19e8071012e 0x40e0407d86d6 0x1f2c0da82b30a36)) (q (w 0x6943898389011a 0x131c38f84fb0f02 0x18242888517003a 0x71c16a813300a6) (w 0x31c03a862d0b96 0x18ec38082fd052a 0xa2c0bd870b0d56 0x1b0c09b803b00b2)))) (q (q (q (w 0x1a3406e81dd0676 0x554371809704ce 0xee41e5814f067a 0x1f4157806d00e2) (w 0x252000c23b06d6 0xde096801d806e 0x20406e831d06fa 0x6e088801a80db)) (q (w 0x157c282858b0c82 0x1b42b2855d0ac2 0xce17b82290066 0xacc01981e10625) (w 0x4bc30484c70e26 0x1c0400085ed00f2 0x5ec38586e30c76 0x4dc01d80590516))) (q (q (w 0x1a340ee833b0d86 0x61c0aa833d04ce 0xf2c1b582af012e 0x8ec03883b900fa) (w 0x4e403b85ec8003 0x445582a30b96 0xcf41b5828b012e 0xce05086b48003)) (q (w 0x7aa01dc7c71085 0x1b610e80d5028a 0x4b2038c2450769 0x6aa03bc32d0146) (w 0x3140d7407988ee 0xea03ec8650d12 0x2240d7403b85e6 0x4a409680fd01fe))))) (q (q (q (q (w 0x23602d88288113 0x104411a807903cd 0x25e08f879480f3 0x1122051c025058d) (w 0x64a062c18302f2 0x360068013002e 0x4e37c87a90d1d 0xbe200bc0d70d79)) (q (w 0xd404a80750106 0x35e043800c8107 0x5400580110325 0x2c0088160823f) (w 0x120c074400b802a 0x2e00586248023 0x10c02d80eb003d 0x1544438401584c6))) (q (q (w 0xa40f1401f8166 0xd0c43440298186 0x2e00580b3003e 0x1e3a00fc1cd0ea9) (w 0x15a2021c15f086a 0x30e36586b50686 0x11fc24084bf0dad 0x4ce07587f48253)) (q (w 0x16e02d80610165 0x232030c3650019 0x4ac006819300ea 0x4ae0728192811b) (w 0x1012059c2e10165 0x8444184015802a 0xc0c091816303c6 0x39407c81150032)))) (q (q (q (w 0x17bc0de838b01d6 0x9142e6813b065e 0x122c38687850322 0x1641fc812905e6) (w 0x16743c0859f0a32 0x182c02b859b0b16 0x131408f8011097e 0x120c25f86c5012e)) (q (w 0x6624184bf036e 0x641998869001d 0x11fc241812905e6 0x6425f83a88033) (w 0x1ebc11681128033 0xc24008848307fe 0x37c122833105e6 0x4608f81290032))) (q (q (w 0x84a04bc11f0135 0x6404b813d0022 0x34c3f640118252 0x12fc3ca86f08033) (w 0x11fc00883a7072e 0x223406b80948023 0xbe41d281a2812b 0x47c21984350cfa)) (q (w 0x26e00386c2812f 0x10fc13882b50075 0xbcc19a870910a2 0x35e24385a68077) (w 0x1e1a01dc0090075 0x178206fc8a70f02 0x121c3ca40f98276 0xd4c0268281088a)))))))) (q (q (q (q (q (q (q (w 0x132c1f684cb023e 0x1a42026c4cb01ae 0x7d440340d7897e 0xd4404080ef0072) (w 0x172c04b84050c66 0xd4c09a8609027e 0x1bbc0c4811f0e16 0x1bbc16b804d099e)) (q (w 0xd3c0464097809a 0x3ac456867d00b6 0xd4c02dc4ad0166 0x32c37784cf005a) (w 0x13412f804d012e 0x1acc0c085a8805b 0x1952046c67d01da 0x200a016c04d005a))) (q (q (w 0xaa43f081930fe6 0xe540d9404d874e 0x56c01640978722 0xb6243802d06b6) (w 0x106a076c3870331 0x184c00640ef88e6 0x129c3b7880708e2 0x16c3044115823e)) (q (w 0x1c2c37b843d0336 0x1bbc25f871306ee 0x182400a85ca80b7 0x1c2c02d8135027e) (w 0x97c0c586ef06ee 0x5601f86550196 0x16e1ba83670019 0x18ca091c1e50311)))) (q (q (q (w 0x1d40cf808f0542 0x48c346808d007a 0x4fc30485cb00c6 0x543778377026a) (w 0x97c065870b0caa 0x47c0d24015807e 0xfe08f828c807b 0x1022031c11f07fd)) (q (w 0x47c017408d823e 0x22608f8088805f 0x185c08d843f01b1 0x23e32a801504be) (w 0x185c04b886905fd 0xdc436a82f30662 0x19540478489002a 0x23c2668014811f))) (q (q (w 0x144c1c940158caa 0x23e1fb843d02de 0x2184100843902e9 0x132c3cf40cb85e6) (w 0x63208dc48901b3 0x46a08fc16b0372 0x15641804123866a 0x48e0918014826f)) (q (w 0x32a0a2c1470029 0x1c2203ec07d01d6 0xeca0aac0a7111e 0x1e342bb878700e2) (w 0x1c616885010a0a 0xdf430680df0c09 0x210c31a80cb048a 0x5c401f415b8012))))) (q (q (q (q (w 0x174421c8445008a 0x61418888650e12 0x56c06780fb014e 0x16409a813b00e2) (w 0x1224366403f85e6 0xf5421e8728808b 0x7b4067832d048a 0x56e3ba805902de)) (q (w 0xecc2b784230e51 0xb44022815b06fa 0x36405c800903f6 0x32a01fc4bb007e) (w 0x5bc30381ed019e 0x1bd402c80b5026a 0xfc16981550012 0x1e1c3af83b2807f))) (q (q (w 0x210c31a824506fa 0x18f42fc404585a2 0x21b40d080e50c0a 0x1ff42a3837d0a66) (w 0xc44073822d1126 0x33c07d80a7030a 0x240388135008a 0x1e4417982d100b2)) (q (w 0xfc121811b0012 0x48c00a802d028a 0x15f41e88098805b 0x18f421c852f074a) (w 0x32c03e80cf0076 0x1e44091819b0bfa 0x2435d843d028a 0xee01686c1002a)))) (q (q (q (w 0xb401d81fb0cfd 0xee0168349002a 0x5401d84bb0d8d 0xb6016823f005a) (w 0xb41f684cb0029 0xdac006402d802a 0x18040a9804e8077 0x8840a8851d0ffe)) (q (w 0x86c10c816f03ca 0xfe1f5843d016e 0x18f41be80cf0a45 0x17ba022c7210846) (w 0x1c1430c803f05fe 0x3b430582f30e8a 0x1be402285270672 0xc0c2f7403f8012))) (q (q (w 0xfc05380b10e12 0x182c19c82f3103e 0x169c00486f901da 0x9ac0b984cb0e2a) (w 0x1cc40a2802d002a 0xd72016c487002a 0x5401684870996 0x5426a80150986)) (q (w 0x6fc1ef8264802b 0x40427980ad08aa 0x134447086f6805b 0xfe00a86e301c6) (w 0x11606d80010b51 0x1c44127803f0135 0xfe389870b002a 0x37410d816903dd)))))) (q (q (q (q (q (w 0x121c01f404f8386 0xfc25f8710807f 0x1c600084f6807f 0x19542678487007d) (w 0x10cc21a807a807f 0x2660fd85d880fb 0x4ec2f381470f52 0x5401f823d0012)) (q (w 0x2b609d85de8137 0x1ea40a3409b8136 0x1ae405580090dd2 0xfc00a823d0136) (w 0x50426185f08137 0x2640a380090bce 0x5409d85e30bd6 0x18f40a34099807e))) (q (q (w 0x2437484ff0e42 0x104439a40b781ba 0xcfc1f5831f048a 0x1ba403f86cb028e) (w 0x3ec02484870012 0x2ac05880dd016e 0x26437686db0bca 0x12601f80150136)) (q (w 0x12404cc35b007d 0x51c01f4049890e 0x2426586f88137 0x1494018800c8157) (w 0x2ae055803e8063 0x1ea434288b901ad 0x1b1c0a0867e8163 0x12fc0fd80b10d72)))) (q (q (q (w 0x1b140fd80128163 0x26c00a823d0162 0x4e055803f0012 0x1241bb812100f1) (w 0xd72024c03f067e 0x130c39787150282 0x26c00980ab0092 0x4e00a803f047a)) (q (w 0x1fc00984cb0dad 0x4e00a803f047a 0x5cc0a387a90169 0x8f400480130dea) (w 0x32004c015007e 0x264004401385b6 0x2601f84d5090e 0x5630587250d1d))) (q (q (w 0x186a004c4830011 0x1be2010c0510042 0x2842f1403f864a 0xb340e840498bde) (w 0xe0c01d4051848e 0x210a01dc60b1122 0x3ec08980cf048a 0x185c04e80a7045a)) (q (w 0x1ef203cc0590662 0xb2c0bb81d1048a 0x26e26886d68133 0x9ba04ec4d10dc9) (w 0x2ae3b2854d0882 0x1b92058c8250325 0x1bca05ac7150022 0x18205bc6db0022))))) (q (q (q (q (w 0x27436d406186e6 0x26e04d86ca813b 0x2e637080110e1d 0x19fa009c2e50025) (w 0x4cc0c940cb83d2 0xbcc0698047088a 0xce01986b681af 0x20a051c0a305d1)) (q (w 0x4c3a5819300ba 0x1adc00886c68027 0x17c400885e280bb 0x85402a800c8107) (w 0x36e21e84ea81b3 0xf400fc009003d 0x3d4062811701a6 0xfe400483b90396))) (q (q (w 0x28e36282ef0146 0x6ea062c00901d1 0x5bc2998705027e 0x6a42c985ad023e) (w 0x146402c87630562 0x1bc2069c0570b3e 0x116406980e389b2 0x173406380d881a7)) (q (w 0x4ec09f860b0bde 0x3d407180090746 0x1b1405180d30df2 0x31405a86e5004a) (w 0x1c341fa80da8147 0x41406384b281a7 0x2409e8619056a 0x122c1d784da81cf)))) (q (q (q (w 0x4bc01d40ed8022 0xcc41b480990bde 0x173407686f10296 0x1be407386c50322) (w 0x14643c0858b01a6 0x12342cf859d0b36 0x122c051870d07ea 0x1b9400882f3016a)) (q (w 0x240db8009018a 0x1c542da80e28023 0x1b1402b84c50b26 0x99c34780e9004a) (w 0x1a3a012c0090022 0x12342c98267041e 0xee00480e907ea 0x188c20982f70325))) (q (q (w 0x1d9c02982ab0b9a 0x7840b183c50362 0xee411c8401029e 0x146411a803b007e) (w 0x1c341fa848d0b3e 0x4418b80e9004a 0x4ec0e4403b8012 0x14402c83f510b6)) (q (w 0x21c00e8208807f 0x85406c840502ee 0x6c024401d86de 0xe2401f86f1003a) (w 0x1c1435782fd002a 0x162c2b985970b2a 0x164c38f80e10b36 0x16743c080510a66))))))) (q (q (q (q (q (q (w 0x167c2828641014e 0x37407483f5091a 0x2418b82670d1e 0x1144020808c802b) (w 0xc4419480d908f6 0x4ec1a0822d0092 0x29c1d787950c36 0x1a3c28280590c82)) (q (w 0x6442e680150e2a 0x162c245859d0f02 0x12342cf85190b36 0x1b14012870d07ea) (w 0xc5c07482670076 0x1bc200ec0090022 0x5438a801d098e 0xec36281910b9a))) (q (q (w 0x166c28c87810b16 0xfd4246859f0b3a 0x4407480250e1a 0xba008c0090916) (w 0xdb419880c1012e 0x4fc2dd40158c2e 0xccc030803102e2 0x1ac415a8235001e)) (q (w 0xee412d401d8012 0x1bd411a800f0666 0xf941fa83ef0fae 0x4d400e40258012) (w 0x31c06b809e803b 0x240e7867d06ee 0x1ffc1bf8422805f 0x2c201dc1e50442)))) (q (q (q (w 0xfe1798241088a 0xe8c2fe802f0159 0x12600e80a100ba 0x2cc06c80eb05e1) (w 0x241bb80c704e6 0xbc4412812a80a3 0x1440564057874a 0x1240a780530b82)) (q (w 0x7402e83a30bfa 0x12342cf81730a32 0x7626780250142 0x184018817101e1) (w 0x8d40078333018e 0x4f430c86b1056a 0x5435c400f8012 0x314008801d001e))) (q (q (w 0x3c06540158012 0x41a007c011002a 0x56092839f041a 0x181a00ec4cf0021) (w 0x27c017822d0c36 0xa6401d40258012 0x10f430d80210096 0xac40a780250bd6)) (q (w 0x1e0428c859300b2 0x4ec2cf83a30b3a 0x12342cd858b002e 0x27a00bc26b07f2) (w 0x1bd42f3861b045a 0xf0c08a40218012 0x9411d83c1035a 0xddc063809f023a))))) (q (q (q (q (w 0xae40f140258012 0x15c1788163019e 0x2417987ed00c2 0x560408014805f) (w 0x3041c58167065e 0x186c122822d005e 0x17ac2e885b90f0e 0x841dc813f004a)) (q (w 0xbf41d1813b002e 0x167c299805905e6 0xfe4246859d0f02 0x20ec34540178012) (w 0x860048267013e 0x4ec00482670bb1 0x1e0402c80170042 0x5e1fc848d0b3a))) (q (q (w 0x8b404f813b0105 0x7400b80b90c36 0x1e0402c80110142 0x3c1fc848d0b3a) (w 0x1200bc009018a 0x1b407d869908ba 0x14430180d5043a 0x8b40c880cd0b8e)) (q (w 0x4240a5809f0dda 0x14cc02c848b05fa 0x1e042cf85190a0a 0x12342cd858b0b3a) (w 0x36a002c00907f2 0x394407402187f2 0x8b4222803f0226 0x54412402585e6)))) (q (q (q (w 0x32407d8193019e 0x2417980a70182 0x1fb412e8060802b 0xee40128015005e) (w 0x171c30180210dd2 0x1bb42f28191025e 0x44245800509a2 0x1464282853300b2)) (q (w 0x162c2ce87810b3e 0x3c1fc848d0b36 0x1600e8017018a 0x1426880090e05) (w 0x2da002c011002e 0x141400b800500f2 0x3c1fc848d0b3e 0x1606280110142))) (q (q (w 0x4c23d802900f9 0x18b4311811d10ba 0xddc06381591072 0x178a007c009046a) (w 0x1400e800f0276 0xc52007c0110142 0x8b42f18377018e 0xd0402c861b0276)) (q (w 0x122c17e800f0066 0x12342ce8781075e 0x31400e86e107ea 0x2400880a1000a) (w 0x440508005013a 0x141618710800b 0x3240c2400f8012 0x5600482668023)))))) (q (q (q (q (q (w 0x27c139867d01ad 0x4ec2f68377018e 0x134437781350c12 0xb0c0048005001e) (w 0x7dc18a400f8012 0xddc063874110ba 0xddc06387270012 0x1bbc1a082d70012)) (q (w 0x14388800709a2 0x241614005801e 0x11fc002c005001f 0x240b18792802f) (w 0x460048010803b 0x18241cc87e100ed 0x49c0c94021843a 0x46400f8103007a))) (q (q (w 0x72c063805b0032 0x3d41dc83fd003a 0x113c01e40198012 0x3fc13080730592) (w 0x4741cd82dd010e 0xdbc06c8119080a 0x22200fc009018e 0xb7c1ec88310fc2)) (q (w 0x15406c86b3010e 0x1d84304813f0b96 0x17b40a586ef018e 0x9602f800902de) (w 0x31401280190ded 0x136a00cc0170bda 0x78a012c49f0952 0x1340b1879308f2)))) (q (q (q (w 0x9438981350c12 0x31400283cf02fa 0x1c0a586ef018e 0x2400b85ed0032) (w 0x6401280048053 0x2400b85ed0296 0x16c23a88ee8033 0xe9c0b1804703c6)) (q (w 0x1c4c09a8609009a 0x1bbc01486f70032 0x5c2f680c70296 0x1b8c09d80198012) (w 0x1c8c3854029802e 0xf3c198802109b2 0x8636183f102de 0x1c4c0a487e10b11))) (q (q (w 0x6400380c50042 0xa437783310022 0x1ef2008c0170dc6 0x114187806700c6) (w 0x4437b8369053a 0xbcc01486ef0662 0x4600480170dc6 0x1ac01c826107c1)) (q (w 0x172c16f80948033 0x17c3928609027e 0xff4223801d0032 0x3143d486f70772) (w 0x8c4162800d0d86 0x4418b83af0682 0x240638017000e 0x641d780248033))))) (q (q (q (q (w 0x3f40524021800a 0x2341e086bf0116 0x11d4194804103c6 0x1c4c22583a10972) (w 0x6409a86090042 0xd0411882c5001a 0x1bdc1dc8317075e 0x1b0c06280110f52)) (q (w 0x240638017000e 0x8626c86ee8033 0x2ea012c0170032 0x14cc38f81eb0712) (w 0x15042a3853d084e 0x69c0b6822d1126 0x7c2e5807b05aa 0x88439282b30c12))) (q (q (w 0x37402c870103ca 0xab4079870b07ee 0x31c038836f023a 0x127c01280190dde) (w 0x1ea437b83b9000a 0x1c36180c50022 0x1c4a00fc009002e 0x64377801f098e)) (q (w 0x4ec0104019802e 0x7e00b80190bda 0x794110821703d5 0xb3c14d81428043) (w 0xe241424025884e 0x884390871f01c2 0x117c449402983ca 0x144429e84a10842)))) (q (q (q (w 0x43c01280290b4a 0x2a4057810d0222 0xfdc02c82b301ba 0x224c1678020804b) (w 0x1c7c2ad878d0712 0x13fc28081c50e42 0x37401286410a1a 0xfdc02c82b3009e)) (q (w 0x1ab401680348043 0x53c1e382ad039e 0x8b409c85cb0042 0x1c0424f801d0ece) (w 0x1ea437b83b9062e 0x182403884f10952 0x1409d86ef025e 0x642f6801f0e16))) (q (q (w 0x31400386c30022 0x8a00ec009002e 0x7ac04080bb034e 0x9041e081cf0d5a) (w 0xacc38081e50442 0x1c7c1c48721003a 0x182416582cf09fe 0x172c06e8059025e)) (q (w 0x1e341fb858b0322 0x1bbc03885010a2a 0x17b400f870b0276 0x1c36180110032) (w 0x760048017018a 0x163c070801b01f5 0x1e043ae85330a0a 0xacc06e85470a7e))))))))) (q (q (q (q (q (q (w 0x118200dc3f700b2 0x8bc21384a10b0e 0x44408784dd0a72 0x20da010c0a9015e) (w 0x16b42c58389029a 0x190427f85010e3e 0x21c164843b0042 0x9341fd88ab001a)) (q (w 0x3343f7822d048a 0x3740f2822105fa 0xfdc02c82b3009e 0x8609c85cb09e2) (w 0x2ac1c4855f0689 0x2a4057810b0222 0x240af8022804b 0xf2c15680928047))) (q (q (w 0xfec00680870046 0xb3c0128641003a 0x172c00d80210596 0x127c17e80710272) (w 0xee438081e50442 0xfdc15987a90dee 0x4bc09d86ef0c12 0x1400f870b00b2)) (q (w 0x37400c85ed018a 0x5c00380110d86 0xdac17380f68037 0x12ac18e40018002) (w 0x7ac10c842908c2 0xacc02781e50442 0x3741c483f700b2 0x741658036803b)))) (q (q (q (w 0x172c040800109e2 0x14543c6858b0322 0x13fc28087210e3e 0x30406486410d5a) (w 0x4ec377801b014e 0x1c2c1fb812f0c12 0x17b40628005003e 0x4436180dd0032)) (q (w 0x60048017000e 0x1c4c09d84c70ddd 0x5c00c85ed0002 0x400b80268003) (w 0x600482c30012 0x404840058f86 0x4267818e800f 0x217c00640118902))) (q (q (w 0x4c1a182f10c96 0x433e80eb04c6 0x2405e80650326 0x5c15286c8802f) (w 0xec42e184230d9a 0xe8c2ff83af027e 0x12342c981290db2 0x1436980c507ea)) (q (w 0x4407c83530002 0x2405f40198002 0x1e6c03481928037 0x30c34b80cf01d6) (w 0x20d43c2837d048a 0x4c1a186b500b2 0x1b4c1d7867d04e6 0xa00ec0090002))))) (q (q (q (q (w 0x7407c40038252 0x4fc2e180030d92 0x1e042b980050032 0x12342cf859d0a0a) (w 0xe8c2ff80c507ea 0x409486d90da6 0x4a001c4810022 0x1600482730cfa)) (q (w 0xe00080030261 0x133c001800101a1 0x2a008c0030e16 0x423c847702ae) (w 0x22b2005c00904e6 0x116409a8609000a 0x1b5403f87110dc6 0x1c00180110002))) (q (q (w 0x1600182d70006 0x12d40e282490175 0x1bdc0b7808f01be 0x4fc1d885cb002e) (w 0x1b541a9835506b2 0x18241fb80590e02 0xebc25f8713026a 0x192009c00108b2)) (q (w 0x2c3f083cb094a 0x572005c009025a 0x2c359843306f2 0x2014413800c8017) (w 0x58c0f0819302e2 0x10c01e80850016 0x4fc09b85cb045a 0xfdc02c86d50026)))) (q (q (q (w 0x182433e82730036 0x422c83af026a 0x1da009c00905a2 0x1d400b87e10d66) (w 0x4fc08e85cb00de 0x116409a860906a6 0x1fc3718013014e 0x41a187110daa)) (q (w 0x1a5a00bc6c3075e 0x24c1be83790e3a 0x8b401587fd023a 0x10c01e80850016) (w 0xd0c0f1813f0b96 0x1b0c02c83af0002 0x1bda005c0090036 0x10cc0cb84a701de))) (q (q (w 0x224402800d06fa 0x58c0c987e102e2 0x29c00b800b02be 0xd0c139867d0026) (w 0x1c4c09a860907ee 0x1b8c1d78711097e 0x422c86d500fe 0xb5c00486c305a2)) (q (w 0x143468221018a 0xc00380030022 0x41c74003801e 0x120404d40058006) (w 0x3c37740078002 0x1a002c003000a 0x1cbc38840078006 0x14001800709a2)))))) (q (w 0x1b52002c47f0007 0x12140014007801e 0x540008005000e 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u92 Z1639 92) 96) 128)
  have u94 := (R u128 (R u96 (R u92 Z1645 92) 96) 128)
  have u88 := (R u128 (R u96 (R u92 Z1650 92) 96) 128)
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
  have good : Claims4 f s2611324 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 Z1435 92),(R u114 Z2676 114),Z3971⟩,⟨Z331,Z1869,(R u58 (R u57 Z2949 57) 58),Z4054⟩,⟨Z648,(R (R Z2139 u41 41) u44 44),Z3436,Z4156⟩,⟨Z980,Z2388,Z3795,Z980⟩⟩,⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),Z3994⟩,⟨(R u65 Z443 65),(R u101 Z1934 101),(R (R Z3182 u61 61) u64 64),Z4086⟩,⟨(R u16 Z730 16),(R (R Z2195 u44 44) u59 59),Z3524,(R u16 Z730 16)⟩,⟨(R u85 Z1066 85),Z2424,Z3866,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u114 Z1758 114),Z2815,Z4015⟩,⟨Z495,(R u101 Z1996 101),(R u128 Z3295 128),Z4110⟩,⟨(R (R u16 Z801 16) u32 32),(R Z2274 u76 76),Z3654,(R (R u16 Z801 16) u32 32)⟩,⟨(R (R Z1180 u88 88) u95 95),(R u114 Z2583 114),Z3906,(R (R Z1180 u88 88) u95 95)⟩⟩,⟨⟨Z179,Z1810,(R Z2880 u64 64),Z4036⟩,⟨Z532,Z2048,Z3319,Z4129⟩,⟨(R u114 Z928 114),Z2354,Z3721,(R u114 Z928 114)⟩,⟨(R u92 Z1328 92),(R Z2645 u123 123),Z3950,(R u92 Z1328 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),Z2681,Z3978⟩,⟨Z343,(R u101 Z1890 101),(R u58 (R u57 Z2956 57) 58),Z4060⟩,⟨Z671,Z2158,Z3488,Z4161⟩,⟨Z989,Z2394,Z3828,Z989⟩⟩,⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1703 65) 101),Z2768,Z3998⟩,⟨(R u12 Z460 12),(R u101 Z1938 101),Z3211,Z4096⟩,⟨(R (R Z773 u80 80) u95 95),(R Z2219 u123 123),Z3570,(R (R Z773 u80 80) u95 95)⟩,⟨(R u21 Z1077 21),Z2428,Z3875,(R u21 Z1077 21)⟩⟩,⟨⟨Z141,Z1771,Z2839,Z4020⟩,⟨Z505,Z2009,(R u128 Z3301 128),Z4114⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2310 101),Z3661,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1203 u32 32),(R (R u114 Z2591 114) u122 122),Z3914,(R Z1203 u32 32)⟩⟩,⟨⟨(R Z188 u76 76),Z1817,(R Z2885 u64 64),Z4040⟩,⟨Z555,Z2053,Z3325,Z4134⟩,⟨Z941,Z2365,Z3746,Z941⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2653,Z3956,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1496 u94 94) u95 95),(R u114 Z2687 114),Z3982⟩,⟨(R Z401 u80 80),(R u101 Z1898 101),(R u121 Z3132 121),Z4064⟩,⟨(R u16 Z684 16),(R Z2167 u122 122),Z3508,Z4165⟩,⟨(R u92 Z1029 92),Z2409,Z3854,(R u92 Z1029 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1749,(R u114 Z2792 114),Z4007⟩,⟨(R u12 Z471 12),(R u37 Z1959 37),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4100⟩,⟨(R u16 Z781 16),Z2250,Z3578,(R u16 Z781 16)⟩,⟨(R u85 Z1112 85),(R u16 Z2439 16),Z3883,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1796,Z2852,Z4024⟩,⟨(R u12 Z515 12),Z2028,(R u128 (R u96 Z3306 96) 128),Z4119⟩,⟨Z894,Z2325,Z3668,Z894⟩,⟨(R u121 Z1274 121),(R (R Z2616 u49 49) u59 59),Z3940,(R u121 Z1274 121)⟩⟩,⟨⟨Z286,(R Z1843 u44 44),(R u121 Z2939 121),Z4045⟩,⟨(R Z559 u76 76),Z2061,Z3335,Z4139⟩,⟨Z954,Z2371,Z3760,Z954⟩,⟨(R u92 Z1369 92),Z2657,Z3960,(R u92 Z1369 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1566,(R u37 (R u21 Z2710 21) 37),Z3986⟩,⟨Z406,(R u37 Z1911 37),(R u121 Z3144 121),Z4082⟩,⟨(R (R Z720 u80 80) u94 94),Z2188,Z3515,(R (R Z720 u80 80) u94 94)⟩,⟨(R u85 Z1061 85),Z2415,Z3861,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u114 Z1754 114),Z2803,Z4011⟩,⟨(R u12 Z475 12),(R u101 Z1986 101),(R (R Z3263 u95 95) u123 123),Z4105⟩,⟨(R u16 (R u12 Z788 12) 16),Z2257,Z3632,(R u16 (R u12 Z788 12) 16)⟩,⟨(R u21 Z1131 21),(R u121 (R u114 Z2516 114) 121),Z3896,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z161 12),Z1800,Z2859,Z4031⟩,⟨(R u12 Z520 12),Z2043,(R u128 (R u96 Z3310 96) 128),Z4123⟩,⟨(R u114 Z922 114),Z2340,Z3708,(R u114 Z922 114)⟩,⟨Z1288,Z2636,Z3945,Z1288⟩⟩,⟨⟨(R Z294 u69 69),Z1865,(R u121 Z2943 121),Z4049⟩,⟨(R u16 (R u12 Z576 12) 16),(R u121 Z2102 121),Z3384,Z4152⟩,⟨Z969,Z2375,Z3784,Z969⟩,⟨(R u96 (R u92 Z1425 92) 96),Z2667,Z3965,(R u96 (R u92 Z1425 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u96 (R u92 Z1438 92) 96),(R u114 Z2677 114),Z3972⟩,⟨Z333,Z1870,(R u58 (R u57 Z2950 57) 58),Z4055⟩,⟨Z651,Z2152,Z3437,Z4157⟩,⟨Z981,Z2389,Z3823,Z981⟩⟩,⟨⟨(R u65 Z62 65),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z3995⟩,⟨(R u65 Z446 65),(R u101 Z1935 101),(R u128 Z3186 128),Z4090⟩,⟨Z761,Z2201,Z3545,Z761⟩,⟨(R u85 Z1069 85),Z2425,Z3868,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1760,Z2824,Z4016⟩,⟨Z502,(R u101 Z1997 101),(R u128 (R u96 Z3297 96) 128),Z4111⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2275 u76 76),Z3656,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1189,(R u114 Z2586 114),Z3907,Z1189⟩⟩,⟨⟨Z180,Z1811,(R Z2881 u64 64),Z4037⟩,⟨Z550,Z2049,Z3321,Z4130⟩,⟨(R u114 Z929 114),Z2356,Z3722,(R u114 Z929 114)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z2646 u123 123),Z3951,(R (R Z1339 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1470 u25 25) u61 61),Z2683,Z3979⟩,⟨Z346,(R u101 Z1891 101),Z3052,Z4061⟩,⟨(R u16 Z672 16),Z2161,Z3489,Z4162⟩,⟨(R Z1013 u28 28),Z2399,Z3829,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1704 65) 101),Z2769,Z4000⟩,⟨(R u12 Z462 12),(R u101 Z1939 101),Z3231,Z4097⟩,⟨(R (R Z774 u80 80) u95 95),(R Z2220 u123 123),Z3572,(R (R Z774 u80 80) u95 95)⟩,⟨(R u21 Z1078 21),Z2429,Z3878,(R u21 Z1078 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1773,Z2849,Z4021⟩,⟨(R Z506 u76 76),Z2011,(R u128 (R u96 Z3303 96) 128),Z4115⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2311 101),Z3663,(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1206 u32 32),(R (R u114 Z2592 114) u122 122),Z3915,(R Z1206 u32 32)⟩⟩,⟨⟨(R Z191 u76 76),Z1818,(R u128 Z2893 128),Z4041⟩,⟨Z556,Z2054,Z3327,Z4136⟩,⟨Z943,Z2366,Z3752,Z943⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2654,Z3957,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1517,(R u114 Z2688 114),Z3983⟩,⟨(R (R Z403 u80 80) u88 88),(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),Z4079⟩,⟨Z706,(R Z2168 u122 122),Z3510,Z4166⟩,⟨(R Z1038 u88 88),Z2412,Z3858,(R Z1038 u88 88)⟩⟩,⟨⟨Z88,(R u114 Z1750 114),(R u114 Z2796 114),Z4008⟩,⟨(R u12 Z472 12),(R u37 Z1971 37),(R (R Z3236 u59 59) u64 64),Z4102⟩,⟨(R u16 (R u12 Z782 12) 16),Z2251,Z3579,(R u16 (R u12 Z782 12) 16)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z2456 u44 44) u64 64),Z3884,(R (R Z1128 u88 88) u94 94)⟩⟩,⟨⟨(R u12 Z158 12),Z1797,Z2853,Z4025⟩,⟨(R u12 Z516 12),Z2029,(R u128 Z3307 128),Z4120⟩,⟨Z897,Z2329,Z3670,Z897⟩,⟨(R u121 Z1277 121),(R (R Z2618 u49 49) u59 59),Z3942,(R u121 Z1277 121)⟩⟩,⟨⟨Z287,(R Z1844 u44 44),(R u121 Z2940 121),Z4046⟩,⟨(R Z562 u76 76),(R u121 Z2093 121),Z3337,Z4140⟩,⟨Z959,Z2372,Z3762,Z959⟩,⟨(R (R Z1393 u95 95) u123 123),Z2664,Z3962,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1571,(R u37 (R u21 Z2716 21) 37),Z3991⟩,⟨(R u65 Z434 65),Z1931,(R u121 Z3150 121),Z4083⟩,⟨(R (R Z721 u80 80) u94 94),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3517,(R (R Z721 u80 80) u94 94)⟩,⟨(R u85 Z1062 85),Z2417,Z3862,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u114 Z1755 114),Z2806,Z4012⟩,⟨Z484,(R u101 Z1987 101),(R u128 Z3291 128),Z4107⟩,⟨(R u16 (R u12 Z790 12) 16),Z2260,Z3645,(R u16 (R u12 Z790 12) 16)⟩,⟨(R u21 Z1133 21),(R u114 Z2574 114),Z3897,(R u21 Z1133 21)⟩⟩,⟨⟨Z173,Z1801,Z2865,Z4032⟩,⟨(R u12 Z521 12),Z2044,(R u128 Z3311 128),Z4124⟩,⟨(R u114 Z924 114),Z2341,Z3716,(R u114 Z924 114)⟩,⟨(R (R Z1309 u25 25) u28 28),(R Z2641 u123 123),Z3947,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨(R Z296 u69 69),Z1866,(R u121 Z2944 121),Z4051⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u121 Z2106 121),Z3397,Z4153⟩,⟨Z971,Z2379,Z3787,Z971⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z2671 u50 50),Z3968,(R u96 (R u92 Z1427 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 (R Z1444 u76 76) 92),Z2679,Z3974⟩,⟨Z334,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2952 57) 58),Z4056⟩,⟨Z657,Z2154,Z3439,Z4158⟩,⟨Z982,Z2390,Z3826,Z982⟩⟩,⟨⟨(R u65 Z63 65),(R u101 (R u65 Z1692 65) 101),Z2753,Z3996⟩,⟨Z455,(R u101 Z1936 101),(R u128 Z3198 128),Z4093⟩,⟨(R (R Z771 u80 80) u95 95),Z2205,Z3547,(R (R Z771 u80 80) u95 95)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2426,Z3873,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1765,Z2837,Z4017⟩,⟨Z503,(R u101 Z1998 101),(R u128 (R u96 Z3299 96) 128),Z4112⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2299 u41 41) u61 61),Z3658,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1195,(R (R u114 Z2588 114) u122 122),Z3908,Z1195⟩⟩,⟨⟨Z183,Z1813,(R Z2883 u64 64),Z4038⟩,⟨Z551,Z2050,Z3322,Z4131⟩,⟨Z930,Z2361,Z3724,Z930⟩,⟨Z1341,Z2647,Z3952,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1490 85),(R u114 Z2685 114),Z3980⟩,⟨Z376,(R u101 Z1894 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4062⟩,⟨(R u16 Z682 16),(R Z2164 u122 122),Z3501,Z4163⟩,⟨(R Z1014 u28 28),Z2401,Z3830,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1712,(R u114 Z2790 114),Z4003⟩,⟨(R u12 Z463 12),(R u101 Z1941 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4098⟩,⟨(R (R Z775 u80 80) u95 95),(R Z2221 u123 123),Z3575,(R (R Z775 u80 80) u95 95)⟩,⟨(R u85 Z1108 85),Z2434,Z3880,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z150 12),Z1774,Z2850,Z4022⟩,⟨(R Z509 u76 76),Z2017,(R u128 Z3304 128),Z4117⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2316 101),Z3665,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u121 Z1268 121),(R (R u114 Z2593 114) u122 122),Z3916,(R u121 Z1268 121)⟩⟩,⟨⟨Z247,(R Z1839 u44 44),(R u128 Z2899 128),Z4043⟩,⟨Z557,Z2056,Z3328,Z4137⟩,⟨Z944,Z2367,Z3756,Z944⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2655,Z3958,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1524 u32 32),(R u114 Z2689 114),Z3984⟩,⟨(R (R Z404 u80 80) u88 88),Z1905,(R u121 Z3138 121),Z4080⟩,⟨(R (R Z718 u80 80) u94 94),(R Z2169 u122 122),Z3512,Z4167⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2413,Z3859,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u114 Z1752 114),(R u114 Z2797 114),Z4009⟩,⟨(R u12 Z473 12),Z1983,(R (R Z3237 u59 59) u61 61),Z4103⟩,⟨(R u16 (R u12 Z784 12) 16),Z2252,Z3591,(R u16 (R u12 Z784 12) 16)⟩,⟨Z1129,(R u128 Z2464 128),Z3885,Z1129⟩⟩,⟨⟨(R u12 Z159 12),Z1798,Z2856,Z4027⟩,⟨(R u12 Z518 12),Z2030,(R u128 (R u96 Z3308 96) 128),Z4121⟩,⟨(R Z906 u50 50),Z2330,Z3677,(R Z906 u50 50)⟩,⟨(R u121 Z1280 121),(R Z2619 u59 59),Z3943,(R u121 Z1280 121)⟩⟩,⟨⟨Z288,Z1853,(R u121 Z2941 121),Z4047⟩,⟨(R u16 (R u12 Z566 12) 16),(R u121 Z2096 121),Z3339,Z4150⟩,⟨Z962,Z2373,Z3763,Z962⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2665,Z3963,(R u96 (R u92 Z1421 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1572,(R u101 (R u85 Z2736 85) 101),Z3992⟩,⟨(R u65 Z437 65),(R u101 Z1932 101),Z3155,Z4084⟩,⟨(R (R Z723 u80 80) u94 94),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3521,(R (R Z723 u80 80) u94 94)⟩,⟨(R u85 Z1064 85),Z2420,Z3863,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1756,Z2811,Z4013⟩,⟨Z491,(R u101 Z1988 101),(R u128 Z3292 128),Z4108⟩,⟨(R u16 Z792 16),Z2261,Z3652,(R u16 Z792 16)⟩,⟨(R u85 Z1168 85),(R u114 Z2579 114),Z3900,(R u85 Z1168 85)⟩⟩,⟨⟨Z174,Z1808,Z2869,Z4033⟩,⟨(R u12 Z522 12),Z2046,Z3317,Z4126⟩,⟨(R u114 Z925 114),Z2343,Z3718,(R u114 Z925 114)⟩,⟨(R u92 Z1317 92),(R Z2642 u123 123),Z3948,(R u92 Z1317 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1867,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4052⟩,⟨Z645,Z2117,Z3417,Z4154⟩,⟨Z972,Z2382,Z3789,Z972⟩,⟨(R u96 (R u92 Z1431 92) 96),(R u114 Z2674 114),Z3969,(R u96 (R u92 Z1431 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1447,Z2680,Z3977⟩,⟨Z335,(R u101 Z1889 101),(R u58 (R u57 Z2953 57) 58),Z4058⟩,⟨(R Z669 u69 69),Z2156,Z3470,Z4159⟩,⟨Z983,Z2392,Z3827,Z983⟩⟩,⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1698 65) 101),Z2767,Z3997⟩,⟨Z459,(R u101 Z1937 101),(R (R Z3209 u94 94) u122 122),Z4095⟩,⟨(R Z772 u80 80),(R Z2217 u123 123),Z3563,(R Z772 u80 80)⟩,⟨Z1076,Z2427,Z3874,Z1076⟩⟩,⟨⟨Z139,Z1770,Z2838,Z4018⟩,⟨Z504,(R u101 Z2000 101),(R u128 (R u96 Z3300 96) 128),Z4113⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2304 101),Z3660,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1201,(R (R u114 Z2589 114) u122 122),Z3909,Z1201⟩⟩,⟨⟨Z186,Z1814,(R Z2884 u64 64),Z4039⟩,⟨Z554,Z2052,Z3323,Z4132⟩,⟨Z936,Z2362,Z3737,Z936⟩,⟨Z1358,Z2652,Z3954,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1493 85),(R u114 Z2686 114),Z3981⟩,⟨(R (R Z400 u80 80) u88 88),(R u101 Z1895 101),(R u128 (R u92 Z3096 92) 128),Z4063⟩,⟨(R u16 Z683 16),(R Z2166 u122 122),Z3505,Z4164⟩,⟨(R Z1015 u28 28),Z2406,Z3831,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1737 u50 50),(R u114 Z2791 114),Z4004⟩,⟨(R u12 Z470 12),Z1957,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4099⟩,⟨(R u16 (R u12 Z778 12) 16),(R Z2222 u123 123),Z3577,(R u16 (R u12 Z778 12) 16)⟩,⟨(R u85 Z1109 85),Z2435,Z3881,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1791,Z2851,Z4023⟩,⟨Z512,Z2023,(R u128 (R u96 Z3305 96) 128),Z4118⟩,⟨Z883,(R u101 Z2317 101),Z3666,Z883⟩,⟨(R u121 Z1271 121),Z2594,Z3917,(R u121 Z1271 121)⟩⟩,⟨⟨Z284,(R Z1842 u44 44),(R Z2908 u88 88),Z4044⟩,⟨Z558,Z2058,Z3333,Z4138⟩,⟨Z945,Z2368,Z3758,Z945⟩,⟨(R (R Z1366 u28 28) u59 59),Z2656,Z3959,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1565,Z2698,Z3985⟩,⟨(R (R Z405 u80 80) u88 88),(R u37 Z1910 37),(R u121 Z3143 121),Z4081⟩,⟨(R Z719 u80 80),Z2170,Z3514,(R Z719 u80 80)⟩,⟨(R u85 Z1060 85),Z2414,Z3860,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1753,(R u114 Z2798 114),Z4010⟩,⟨(R u12 Z474 12),(R u101 Z1985 101),(R u128 Z3239 128),Z4104⟩,⟨(R u16 Z786 16),Z2254,Z3602,(R u16 Z786 16)⟩,⟨(R u21 Z1130 21),(R Z2483 u80 80),Z3886,(R u21 Z1130 21)⟩⟩,⟨⟨Z160,Z1799,Z2858,Z4030⟩,⟨(R u12 Z519 12),Z2042,(R u128 (R u96 Z3309 96) 128),Z4122⟩,⟨(R Z908 u50 50),Z2332,Z3680,(R Z908 u50 50)⟩,⟨Z1282,Z2630,Z3944,Z1282⟩⟩,⟨⟨Z289,Z1861,(R u121 Z2942 121),Z4048⟩,⟨(R u16 (R u12 Z570 12) 16),(R u121 Z2100 121),Z3341,Z4151⟩,⟨Z968,Z2374,Z3764,Z968⟩,⟨(R u92 Z1424 92),Z2666,Z3964,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1659,(R u101 (R u85 Z2742 85) 101),Z3993⟩,⟨(R u65 Z440 65),(R u101 Z1933 101),Z3158,Z4085⟩,⟨Z724,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3522,Z724⟩,⟨(R u85 Z1065 85),Z2421,Z3864,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u114 Z1757 114),Z2814,Z4014⟩,⟨Z492,(R u101 Z1995 101),(R u128 (R u96 Z3294 96) 128),Z4109⟩,⟨(R u16 (R u12 Z795 12) 16),Z2263,Z3653,(R u16 (R u12 Z795 12) 16)⟩,⟨(R u85 Z1171 85),(R u114 Z2580 114),Z3901,(R u85 Z1171 85)⟩⟩,⟨⟨Z177,Z1809,Z2875,Z4034⟩,⟨Z531,Z2047,Z3318,Z4128⟩,⟨(R u114 Z927 114),Z2345,Z3719,(R u114 Z927 114)⟩,⟨Z1322,(R Z2644 u123 123),Z3949,Z1322⟩⟩,⟨⟨(R Z326 u5 5),Z1868,(R u58 (R u57 Z2947 57) 58),Z4053⟩,⟨Z647,Z2135,Z3432,Z4155⟩,⟨Z979,Z2385,Z3791,Z979⟩,⟨(R u96 (R u92 Z1433 92) 96),(R u114 Z2675 114),Z3970,(R u96 (R u92 Z1433 92) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
