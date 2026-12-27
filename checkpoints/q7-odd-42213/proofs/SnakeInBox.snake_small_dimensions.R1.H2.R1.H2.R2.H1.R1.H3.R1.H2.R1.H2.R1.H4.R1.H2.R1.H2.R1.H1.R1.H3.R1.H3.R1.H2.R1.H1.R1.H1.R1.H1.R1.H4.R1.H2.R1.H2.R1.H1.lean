import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2613595 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910173) (lf 1581121) (lf 17248821457)) (node (node (lf 110511187370117) (lf 15771828248) (lf 110511187370117) (lf 110511187370117)) (lf 792726454291169416) (lf 12101532530700077023240) (lf 16040911055)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849681) (lf 62128917192781) (lf 1153060608667254972)) (node (node (lf 7969822190145161576596) (lf 131956428636256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 1117015867454455960) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 7121298999747529801888) (lf 61029808136231)) (node (node (lf 95117487743109) (lf 131951865233436) (lf 95117487743109) (lf 95117487743109)) (lf 7315267629) (lf 972891882211803272) (lf 141303419347153)) (node (node (lf 99516339658901) (lf 12885778496) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827363070096) (lf 123709085556881) (lf 17249018081)) (node (node (lf 51131384569869) (lf 138555109113976) (lf 51131384569869) (lf 51131384569869)) (lf 35738221977645) (lf 68725987057749) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (lf 12148121765) (lf 11953868503918561476612) (lf 66527500509225)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 7315497029) (lf 991319)) (node (node (lf 17044108140551) (lf 1597547) (lf 17044108140551) (lf 17044108140551)) (lf 846777897163571348) (lf 1531274456545656852) (lf 3162371)) (node (lf 10551816850933027127318) (lf 139101174472885) (lf 123709890928797) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 136349106503696) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 47833655336967) (lf 132507057627309)) (node (node (lf 1234000593027235859) (lf 11274838056) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62125695688745) (lf 14027448519) (lf 2072701)) (node (node (lf 10330320810210796666888) (lf 14227783764) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711622837) (lf 5839052823) (lf 3326221)) (node (lf 53328528793625) (lf 12953575611) (lf 1843407) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 11806208975238779502624) (lf 123709890896033)) (node (node (lf 110512261177481) (lf 86871887822876) (lf 110512261177481) (lf 110512261177481)) (lf 385069) (lf 110514274869385) (lf 8855513644349823500462)) (node (node (lf 46732801187861) (lf 12080472116) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 62128917192721) (lf 2105583)) (node (node (lf 1269787) (lf 15772467302) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 1810651) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 9445602264933327044768) (lf 130857387704486)) (node (node (lf 112710479093893) (lf 92369580261406) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 1794253) (lf 1085498367919390896)) (node (node (lf 117110136316053) (lf 138551351017536) (lf 117110136316053) (lf 117110136316053)) (lf 1532083) (lf 132505178546321) (lf 17248821441)) (node (lf 103914386186389) (lf 68723839311901) (lf 68725718556749) (lf 3375413))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 117111478853765) (lf 1958123)) (node (node (lf 82208726765350394861289480) (lf 1597475) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702695) (lf 14832771277) (lf 141303956054201)) (node (node (lf 10256524826167014998022) (lf 16644595832) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12416606375) (lf 1531274456545656852) (lf 3252619)) (node (lf 10805829775) (lf 103915996946589) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 10200834072) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331929636) (lf 113812943986823) (lf 139104127393965)) (node (node (lf 10403111059) (lf 11274993704) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 1695943) (lf 208915598639164)) (node (node (lf 1261025489527685128) (lf 131955623329876) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12416524441) (lf 123709622493337) (lf 3178773)) (node (lf 18143888220177) (lf 12953575583) (lf 1695903) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 106115691421857) (lf 15906660517)) (node (node (lf 7379454317793297612932) (lf 105563585773596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1433773) (lf 119311039013061) (lf 62129722499121)) (node (node (lf 83418980840616371454885892) (lf 138550545711156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607913) (lf 114912858284177) (lf 16846282943)) (node (node (lf 102814874558611) (lf 16107044971) (lf 102814874558611) (lf 102814874558611)) (lf 16845889723) (lf 14698569883) (lf 3424553))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (lf 10773132750418740527108) (lf 1614019) (lf 62129454243913)) (node (node (lf 17043571204103) (lf 13087522846) (lf 17043571204103) (lf 17043571204103)) (lf 12684992677) (lf 1925327) (lf 2056419)) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (lf 169328817643556) (lf 8855446076609906966672) (lf 141304224686305)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 123709890978005) (lf 3506485))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 13758931077) (lf 68727060930637)) (node (node (lf 6493974569610265067656) (lf 15033172003) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 15906480325) (lf 16711876792)) (node (node (lf 87421443301511) (lf 13422477384) (lf 87421443301511) (lf 87421443301511)) (lf 104465954128038) (lf 117112149942421) (lf 3350935)) (node (lf 7010483411371519295630) (lf 7084401006900703232156) (lf 9298167940976811344076) (lf 3342661))) (node (node (node (lf 110510650499207) (lf 10201096216) (lf 110510650499207) (lf 110510650499207)) (lf 101716168335525) (lf 1035937878814244998) (lf 62129856897071)) (node (node (lf 1220629) (lf 15771959336) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 16040714383) (lf 139105067049149)) (node (node (lf 119307817394327) (lf 15435874390) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703129) (lf 136904298930377) (lf 3375385)) (node (lf 53328528777233) (lf 12953575583) (lf 1585320401323032608) (lf 3424597)))) (node (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (lf 123708011454621) (lf 141300197728441) (lf 15168209060)) (node (node (lf 9887797112474236461060) (lf 10469687324) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128655344124076) (lf 7969930299079227113608) (lf 13577312605488242360368)) (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497320616) (lf 123709085556937) (lf 17249050865)) (node (node (lf 1286173) (lf 16912449643) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 53332555816989) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (lf 99517145063557) (lf 1613893) (lf 57731273269289)) (node (node (lf 113809185431687) (lf 123155906297886) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 5436448837) (lf 1859763)) (node (node (lf 7822230220957683957892) (lf 15033983072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136010772) (lf 981901281160872082) (lf 141303956250817)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 121510733455517) (lf 3326271))) (node (node (node (lf 22541129293831) (lf 9664380944) (lf 22541129293831) (lf 22541129293831)) (lf 11745419399) (lf 47834058006599) (lf 16175177933)) (node (node (lf 7674638256168252850312) (lf 16643981347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 15906480269) (lf 16980598971)) (node (node (lf 10671546503) (lf 15772221512) (lf 10671546503) (lf 10671546503)) (lf 104465551376534) (lf 990910679573217428) (lf 3547567)) (node (lf 35736342749213) (lf 1564735) (lf 9298154428528259072156) (lf 3424585))) (node (node (node (lf 84122371432581) (lf 10201251864) (lf 84122371432581) (lf 84122371432581)) (lf 101716705222821) (lf 44535120453641) (lf 132507192058031)) (node (node (lf 29139004465171) (lf 105565196386356) (lf 29139004465171) (lf 29139004465171)) (lf 97318524493969) (lf 62128917192783) (lf 1153060609606910172)) (node (node (lf 119309428007061) (lf 16643981398) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 1117015867454554312) (lf 3490073)) (node (lf 53330676293657) (lf 12819226783) (lf 1585320401323032608) (lf 3359063))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (lf 123705863954589) (lf 35738356260897) (lf 123709890961617)) (node (node (lf 110512261111941) (lf 131951596797976) (lf 110512261111941) (lf 110512261111941)) (lf 828755251310133384) (lf 12101532530700077006856) (lf 16040911023)) (node (node (lf 29138736029701) (lf 12080300084) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 62128917192777) (lf 17249034479)) (node (node (lf 7969822186296669536392) (lf 136354475212896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405299277976) (lf 1794139) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 9445602264933595545776) (lf 127008828350631)) (node (node (lf 112709673787525) (lf 136349911810076) (lf 112709673787525) (lf 112709673787525)) (lf 3020201997) (lf 12175328519692063703106) (lf 141303419347121)) (node (node (lf 117108525703317) (lf 15772155968) (lf 117108525703317) (lf 117108525703317)) (lf 1482931) (lf 132505178579089) (lf 17249018049)) (node (lf 85837127663781805736280084) (lf 35738221977629) (lf 53332555767837) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (lf 11611185285) (lf 117111747322053) (lf 893035)) (node (node (lf 44531361882121) (lf 11274616867) (lf 44531361882121) (lf 44531361882121)) (lf 4228243495) (lf 7315628109) (lf 843863)) (node (node (lf 47830836387863) (lf 16107044931) (lf 47830836387863) (lf 47830836387863)) (lf 828761849185206420) (lf 186923151433748) (lf 3187075)) (node (lf 88521357615255) (lf 106115557073053) (lf 139103322218701) (lf 3473729))) (node (node (node (lf 40133852209157) (lf 138548129792016) (lf 40133852209157) (lf 40133852209157)) (lf 57727649128485) (lf 56629748359175) (lf 16980484301)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 1712335) (lf 68726792364093)) (node (node (lf 10330320810210796666888) (lf 123159530176596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953526441) (lf 188022327394326) (lf 3457297)) (node (lf 35736342749201) (lf 106115691405471) (lf 15101190303) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (lf 106113677910161) (lf 1441187619047604256) (lf 123709622460577)) (node (node (lf 110512261243017) (lf 10469269532) (lf 110512261243017) (lf 110512261243017)) (lf 483373) (lf 119311039013063) (lf 1974385)) (node (node (lf 46732801122309) (lf 15772057652) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 17248936127)) (node (node (lf 87421711769747) (lf 131956831289446) (lf 87421711769747) (lf 87421711769747)) (lf 12685107379) (lf 16846135515) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 29140078370853) (lf 9445602263833815416992) (lf 127008761233574)) (node (node (lf 112711552966797) (lf 98966650126366) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 1925325) (lf 9445818464107209818288)) (node (node (lf 99516339626117) (lf 13422362691) (lf 99516339626117) (lf 99516339626117)) (lf 1466515) (lf 132506252353681) (lf 141304224751857)) (node (lf 103914654638229) (lf 68723570810925) (lf 68725718556701) (lf 3391797))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (lf 56628003282983) (lf 13490495621) (lf 1925347)) (node (node (lf 82209907429036952849072136) (lf 13422362659) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819243183) (lf 15906513101) (lf 17181909208)) (node (node (lf 10256777031044682629126) (lf 16912449603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819308711) (lf 121510599237843) (lf 3260675)) (node (lf 87421577519247) (lf 139100905971885) (lf 121510330736797) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 10920940888539839889416) (lf 127007083520135) (lf 9298240007368015970476)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (lf 62126769446957) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 1261025489527668744) (lf 136353669906516) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711622825) (lf 136903762026697) (lf 3277077)) (node (lf 35736342732825) (lf 1581247) (lf 123159933730974) (lf 3178833)))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 141300197744817) (lf 15906414757)) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (lf 1532077) (lf 119310502109321) (lf 13577312605488510992464)) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 132506252353743) (lf 1958079)) (node (node (lf 120409073885339) (lf 16108052592) (lf 120409073885339) (lf 120409073885339)) (lf 12550824091) (lf 1810525) (lf 3457321))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (lf 99517413531813) (lf 1630403) (lf 62129454243881)) (node (node (lf 25840603766799) (lf 109961766567966) (lf 25840603766799) (lf 25840603766799)) (lf 11611185293) (lf 1794243) (lf 2056403)) (node (node (lf 6641530511650192507012) (lf 704579) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328817643540) (lf 14698586323) (lf 141304224686273)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 139103322218715) (lf 3522869))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766215) (lf 14295801989) (lf 68727060930605)) (node (node (lf 7674566190327676371080) (lf 15435874339) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 13758931085) (lf 140754200232120)) (node (node (lf 10671562903) (lf 123158724870216) (lf 10671562903) (lf 10671562903)) (lf 104465954128022) (lf 121510599237829) (lf 3416479)) (node (lf 1318945) (lf 9298023808194401697964) (lf 8265136760400524181660) (lf 3342663))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (lf 92919941079177) (lf 1035941177349128326) (lf 13503516619794991923246)) (node (node (lf 15944596496403) (lf 131952670539816) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446929) (lf 1712209) (lf 141304224653533)) (node (node (lf 119307280507017) (lf 876630) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184565) (lf 123709622395033) (lf 3408153)) (node (lf 53330676293661) (lf 12819325087) (lf 193520556802080) (lf 3473749)))) (node (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 141300197728433) (lf 129757540286628)) (node (node (lf 9887797121270329483268) (lf 123155772080156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 936859236700815496) (lf 13577312604388730732592)) (node (node (lf 117108525670547) (lf 12885606464) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 132505178579145) (lf 17249050849)) (node (node (lf 33537050976269) (lf 16913358972) (lf 33537050976269) (lf 33537050976269)) (lf 35738222026805) (lf 68725718605909) (lf 3195179))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 12148088997) (lf 46734412161093) (lf 66528037642313)) (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 6241787981) (lf 1728691)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 1744981) (lf 141303956119745)) (node (lf 1302559) (lf 139100906021021) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 22541666164743) (lf 123154966773776) (lf 22541666164743) (lf 22541666164743)) (lf 15503581351) (lf 56630151028807) (lf 16175177901)) (node (node (lf 7674638256168252833928) (lf 16912449571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 8707854109071898083468) (lf 2056411)) (node (node (lf 711652314142883974) (lf 131954818023496) (lf 711652314142883974) (lf 711652314142883974)) (lf 12953526453) (lf 972894631594852500) (lf 3383707)) (node (lf 53328528793629) (lf 35738356244511) (lf 9298167940976408625308) (lf 3457353))) (node (node (node (lf 92918464454789) (lf 123155503644696) (lf 92918464454789) (lf 92918464454789)) (lf 101716168319113) (lf 12101532530700077023300) (lf 16175194319)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 53331750412305) (lf 1153060609606910140)) (node (node (lf 119309428072601) (lf 16912449622) (lf 119309428072601) (lf 119309428072601)) (lf 106115288604825) (lf 1008925627771322520) (lf 3522841)) (node (lf 53330676293649) (lf 1564847) (lf 15101305049) (lf 3473751))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (lf 88521357598865) (lf 1441187619047702576) (lf 141302345474265)) (node (node (lf 92919001391241) (lf 136349643374616) (lf 92919001391241) (lf 92919001391241)) (lf 828759099802173576) (lf 114912455614661) (lf 131407143362735)) (node (node (lf 46730922074117) (lf 123157382692916) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 53331750363153) (lf 2105595)) (node (node (lf 7969822190145161576584) (lf 138553498501216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 6241869851) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3539313) (lf 11074084997) (lf 11074084997)) (lf 303139) (lf 9445602264933595545760) (lf 131407143297191)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 1695949) (lf 1153054011731837136)) (node (node (lf 99516071190661) (lf 131954281152576) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 132506252353737) (lf 17248952545)) (node (lf 85837127663781805736230924) (lf 68723839311925) (lf 68725987057741) (lf 3522861))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 12148056197) (lf 13758963909) (lf 909419)) (node (node (lf 26940249612297) (lf 12080021539) (lf 26940249612297) (lf 26940249612297)) (lf 7449468967) (lf 7315496973) (lf 2039929)) (node (node (lf 47830433718279) (lf 16107724912) (lf 47830433718279) (lf 47830433718279)) (lf 846776247694688404) (lf 186922681532436) (lf 3195139)) (node (lf 10805829787) (lf 139101174472877) (lf 123709890863261) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 85772107743256) (lf 22541666230281) (lf 22541666230281)) (lf 57727112224777) (lf 98531217821735768159698950) (lf 16980484269)) (node (node (lf 12013707411) (lf 109962437656616) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 16040730831) (lf 208915598770268)) (node (node (lf 1261025489527685140) (lf 126458065109076) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953526425) (lf 123709622493385) (lf 3522833)) (node (lf 53328528793617) (lf 12953575611) (lf 1843359) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (lf 123708011454623) (lf 1441187618913386528) (lf 9445746396616225063072)) (node (node (lf 6198790635083801870468) (lf 92369446043676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 876591) (lf 114912455614601) (lf 62129722695761)) (node (node (lf 83417800140907063963435012) (lf 131953475846196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030833297) (lf 123709085573321) (lf 2105535)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 12685107355) (lf 14832853147) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 29139809902597) (lf 565315) (lf 130857387475110)) (node (node (lf 918828891648401540) (lf 105563719991326) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 1695939) (lf 1153054011731607728)) (node (node (lf 117108525670533) (lf 13423370312) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 8855446076609906966728) (lf 141304224751841)) (node (lf 121506572181645) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3424565))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 11208417415) (lf 11208417415)) (lf 10847144907794593103878) (lf 14295867589) (lf 2056427)) (node (node (lf 82209907429036952849055752) (lf 14227767331) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702671) (lf 14027432077) (lf 17181909176)) (node (node (lf 87421443301523) (lf 16913031292) (lf 87421443301523) (lf 87421443301523)) (lf 12416508055) (lf 119311307530437) (lf 3293443)) (node (lf 10671579287) (lf 139100905971869) (lf 139103053717661) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 98966247473176) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 127007486173319) (lf 1957999)) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 13893165199) (lf 1711436585126035516)) (node (node (lf 84122774184073) (lf 138552693194836) (lf 84122774184073) (lf 84122774184073)) (lf 16711622809) (lf 119311307448473) (lf 3211543)) (node (lf 53328528777241) (lf 106115691307167) (lf 1843297) (lf 3375445)))) (node (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 141300197744801) (lf 15839543492)) (node (node (lf 15944059559941) (lf 109961632350236) (lf 15944059559941) (lf 15944059559941)) (lf 1925293) (lf 119311039013001) (lf 13577312605488510992432)) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 123709085573265) (lf 140754267521214)) (node (node (lf 981886983818403986) (lf 16643981419) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845856923) (lf 53332555817045) (lf 3506473))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552453) (lf 1728707) (lf 66527500755017)) (node (node (lf 43432789811215) (lf 116558836432926) (lf 43432789811215) (lf 43432789811215)) (lf 15906218149) (lf 1053962173398220994) (lf 2056371)) (node (node (lf 7822122132367603810436) (lf 1597526) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 169328347742228) (lf 14295916691) (lf 141304224555201)) (node (lf 8117414157133615939724) (lf 139101174472891) (lf 123709890977949) (lf 3326269))) (node (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (lf 15503532199) (lf 7822338331541218279556) (lf 13429734148749316948012)) (node (node (lf 7674638247921714299016) (lf 1925155) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 15906611405) (lf 2072827)) (node (node (lf 10268893319) (lf 126457259802696) (lf 10268893319) (lf 10268893319)) (lf 101167016493206) (lf 121510599237781) (lf 3449251)) (node (lf 18144022470681) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 3375433))) (node (node (node (lf 110511187370119) (lf 109961363914776) (lf 110511187370119) (lf 110511187370119)) (lf 97318121824393) (lf 1646665) (lf 16175194343)) (node (node (lf 29138736029715) (lf 136350717116456) (lf 29138736029715) (lf 29138736029715)) (lf 91882494582086001678942224) (lf 53331750412361) (lf 141304224653501)) (node (node (lf 119309428007063) (lf 1925206) (lf 119309428007063) (lf 119309428007063)) (lf 101716973658265) (lf 136904298930329) (lf 3424537)) (node (lf 35736342700049) (lf 1564859) (lf 1585320401323032608) (lf 3490133)))) (node (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 141300197695665) (lf 15839297700)) (node (node (lf 9887797121271134789636) (lf 126454307012636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703013) (lf 972888033719779464) (lf 141303419363565)) (node (node (lf 117110136283283) (lf 123158187999296) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497320592) (lf 114912724066449) (lf 17249050817)) (node (node (lf 51129237020685) (lf 136355548954736) (lf 51129237020685) (lf 51129237020685)) (lf 68723839311931) (lf 68725718605853) (lf 3244331))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 11342749829) (lf 46734143692805) (lf 66528037642281)) (node (node (lf 113810124972175) (lf 131951999451166) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 7315529805) (lf 137454121795762)) (node (node (lf 17044108140563) (lf 15436636262) (lf 17044108140563) (lf 17044108140563)) (lf 103915996881045) (lf 51132995510293) (lf 141303419248833)) (node (lf 34636831121435) (lf 106115557138605) (lf 123709890928845) (lf 3375425))) (node (node (node (lf 40133852209159) (lf 126453501706256) (lf 40133852209159) (lf 40133852209159)) (lf 15503515783) (lf 43435608825863) (lf 139104396091597)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 1695823) (lf 2056379)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 12416622761) (lf 990909030104334484) (lf 3178765)) (node (lf 18144022437905) (lf 35738356146207) (lf 1843419) (lf 3490121))) (node (node (node (lf 110510650499205) (lf 126454038577176) (lf 110510650499205) (lf 110510650499205)) (lf 6789194545579406164104) (lf 99135754491495030974873608) (lf 16175194287)) (node (node (lf 15944596496389) (lf 13087703092) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783057) (lf 53331750395977) (lf 1153060609606779068)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 1117015867454554264) (lf 3522845)) (node (lf 88521357631641) (lf 1564831) (lf 15101272273) (lf 3490139))))) (node (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 1441187619047702560) (lf 123709890961569)) (node (node (lf 110511187435657) (lf 138548666662936) (lf 110511187435657) (lf 110511187435657)) (lf 828759099802157192) (lf 119310502125765) (lf 16040714415)) (node (node (lf 46732801155093) (lf 126455917625396) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 62127843385361) (lf 17249034431)) (node (node (lf 7969822190145161560200) (lf 15435915366) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228358203) (lf 190221686366234) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 319523) (lf 9445602264933595480224) (lf 130857387704518)) (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307602444) (lf 1679555) (lf 1153054011731837104)) (node (node (lf 117108257235077) (lf 136352327729216) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 123709085524113) (lf 17248952513)) (node (lf 86322065875085) (lf 68723839311917) (lf 68725987057693) (lf 3211569))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 810742502202318980) (lf 14295834821) (lf 1941739)) (node (node (lf 44533509398537) (lf 12885426211) (lf 44533509398537) (lf 44533509398537)) (lf 7449468943) (lf 14027432133) (lf 25233924200)) (node (node (lf 47830836371463) (lf 16643981379) (lf 47830836371463) (lf 47830836371463)) (lf 846777897163456660) (lf 1531274456545656852) (lf 3227907)) (node (lf 10805829783) (lf 139101174472861) (lf 139103322218653) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 86871619387416) (lf 40133852274697) (lf 40133852274697)) (lf 10920688686960707141640) (lf 127007486189767) (lf 15906480301)) (node (node (lf 14161191059) (lf 116559507521576) (lf 14161191059) (lf 14161191059)) (lf 35737416605737) (lf 14027448463) (lf 208915598770236)) (node (node (lf 1261021641035644936) (lf 15772319828) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711688377) (lf 136904298930389) (lf 3391763)) (node (lf 53330676293663) (lf 12953575599) (lf 1794207) (lf 3293515)))) (node (node (node (node (lf 106662426886276) (lf 3514795) (lf 106662426886276) (lf 106662426886276)) (lf 88521223381137) (lf 106115691421873) (lf 1892579)) (node (node (lf 7379382255801213173892) (lf 98966515908636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736881380318609442) (lf 119310502125705) (lf 62129722695729)) (node (node (lf 83418980732527781374738436) (lf 136351522422836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751733905) (lf 132505178595529) (lf 2056431)) (node (node (lf 120407194837147) (lf 138553901154406) (lf 120407194837147) (lf 120407194837147)) (lf 16845873339) (lf 1794203) (lf 3408169))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (lf 10773096719422698307588) (lf 581699) (lf 1071983720075411622)) (node (node (lf 918828892453707908) (lf 10603749406) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 1794255) (lf 1153054011597390000)) (node (node (lf 117110136348821) (lf 14227767363) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 8855378520966094717072) (lf 141304224751809)) (node (lf 6936696433977169445004) (lf 95509714816837451367415836) (lf 105181121517887267174711324) (lf 3473717))) (node (node (node (lf 13355901063) (lf 98965710602256) (lf 13355901063) (lf 13355901063)) (lf 11745435815) (lf 117111747289221) (lf 1941613)) (node (node (lf 97316511015053) (lf 704547) (lf 97316511015053) (lf 97316511015053)) (lf 16040468655) (lf 14832738501) (lf 140754200232120)) (node (node (lf 10268893331) (lf 116561655005256) (lf 10268893331) (lf 10268893331)) (lf 12819161239) (lf 119311307530389) (lf 3326211)) (node (lf 10671579279) (lf 139100905906333) (lf 139103053652125) (lf 3260741))) (node (node (node (lf 92918464454791) (lf 105563317338136) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 927851487757353094) (lf 62129856897103)) (node (node (lf 7748434236364146507923) (lf 11275165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 1958095) (lf 141304224768221)) (node (node (lf 119307280507029) (lf 15033172054) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703145) (lf 136903762026649) (lf 3277079)) (node (lf 35736342732817) (lf 12953575599) (lf 193520556802128) (lf 3391829)))) (node (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (lf 123705863938193) (lf 106115557171377) (lf 15839543460)) (node (node (lf 42333143965709) (lf 116558702215196) (lf 42333143965709) (lf 42333143965709)) (lf 1532079) (lf 972891882211819716) (lf 13577312605488510795824)) (node (node (lf 117108257235091) (lf 109964048269376) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 132505178595473) (lf 17249050873)) (node (node (lf 981886983952621714) (lf 16644923512) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150620029082) (lf 68725987057755) (lf 3522857))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 11611218085) (lf 1859779) (lf 66527500754985)) (node (node (lf 87420906365063) (lf 10603905054) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 1679437) (lf 1859795)) (node (node (lf 7822230218758660702340) (lf 15033172035) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 14698569875) (lf 141303956250849)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 139103053766869) (lf 3277119))) (node (node (node (lf 13745036271623) (lf 116557896908816) (lf 13745036271623) (lf 13745036271623)) (lf 127004935774343) (lf 1630279) (lf 16980517101)) (node (node (lf 7674638256168252850316) (lf 16107044899) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 14832738445) (lf 16980599003)) (node (node (lf 10671546515) (lf 13422649416) (lf 10671546515) (lf 10671546515)) (lf 104465954029718) (lf 990910679573217476) (lf 3514795)) (node (lf 18144022470673) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3408201))) (node (node (node (lf 110512261111943) (lf 116558433779736) (lf 110512261111943) (lf 110512261111943)) (lf 101716168335497) (lf 44535120453701) (lf 132507192058063)) (node (node (lf 46730922074131) (lf 138549740404776) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 62127843434569) (lf 139104127525053)) (node (node (lf 119307817394325) (lf 16107044950) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280873) (lf 136903761928345) (lf 3473689)) (node (lf 53328528744465) (lf 12819325087) (lf 193520556703776) (lf 3539285)))) (node (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 141300197695649) (lf 1892455)) (node (node (lf 86321394720901) (lf 15771861020) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 972891882211819656) (lf 132507192107217)) (node (node (lf 86321931657349) (lf 126456722931776) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497287824) (lf 132506252353741) (lf 17249018097)) (node (node (lf 51131384569877) (lf 138554572243056) (lf 51131384569877) (lf 51131384569877)) (lf 68723570860085) (lf 53332555767885) (lf 3260715))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (lf 99517413499013) (lf 11953832472922519257092) (lf 62129453998121)) (node (node (lf 927837191354310790) (lf 136350046027806) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719399) (lf 6241755205) (lf 991335)) (node (node (lf 47830433718291) (lf 1925187) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571364) (lf 186923151433796) (lf 9482761497348356702400)) (node (lf 34636831121431) (lf 106115557138589) (lf 139103322218709) (lf 3408193))) (node (node (node (lf 40134925950983) (lf 131951059927056) (lf 40134925950983) (lf 40134925950983)) (lf 1035923583082487942) (lf 56630687899719) (lf 139104396091565)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 7449747535) (lf 16846119099)) (node (node (lf 18143619751945) (lf 138551887888456) (lf 18143619751945) (lf 18143619751945)) (lf 12416622745) (lf 990910679573102740) (lf 3244301)) (node (lf 35736342749209) (lf 1432179320012783646) (lf 15101288607) (lf 3539273))) (node (node (node (lf 92919001325701) (lf 10201423896) (lf 92919001325701) (lf 92919001325701)) (lf 828759099802173604) (lf 12101532526851584983048) (lf 132507191861423)) (node (node (lf 29139004497941) (lf 109963242962996) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 62127843418185) (lf 1139548160517701820)) (node (node (lf 7969714099905612644488) (lf 15772418144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184537) (lf 1117012018828214424) (lf 3359007)) (node (lf 88521357631633) (lf 12819226783) (lf 15101272225) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe8c37f85cd1145 0x20b440449a38732 0x17cc4d3c775134b 0x8fc1e483469353) (w 0xc8c1a9423f8256 0x4ac11c83469357 0xf941f78298935b 0x26be394860c87cb)) (q (w 0x26c63ad87f90ac5 0x26d60b489b38ee2 0xcca4dbc4d30159 0x21143fc49b9820e) (w 0x158c3eac7d51377 0x26fe41e883a937b 0x17cc37289c1900e 0x271635c86289387))) (q (q (w 0x1b5c4e3c6570df1 0x6e41c681969393 0x46c00749cb8362 0x27362ab85590062) (w 0xd024e7c6d50df1 0x156a4e8c34504f6 0x275609889d38892 0x1a4c37289bf1035)) (q (w 0x276607f833293af 0x65619583290329 0x237a4edc1430ac5 0x273a4eec9270702) (w 0x243c48889df8e2e 0x1cbc396891c93c3 0x261439d892893c7 0x8240c249e593c6)))) (q (q (q (w 0xf8c1f682988413 0x23fc2b5890087db 0x15ac48c49e7921e 0x253a4f4c927122e) (w 0x25aa4f5c56f0aee 0x27ae4f5895d0ada 0x221443a856b10ed 0x15d44a949ed93d6)) (q (w 0x15cc4ae49ef8aee 0x21ea4f8c9ef1306 0x27c444288750ae2 0x1b5438e86fc93e7) (w 0x22fc106892693eb 0x20f43df49f79306 0x27ee1bf89dc93f3 0x27f639187171251))) (q (q (w 0x27744fd837b11e9 0x27ee36a86fc93bb 0x23d24ffc8451009 0x1bf2500c37506f2) (w 0x280e38d86d50796 0x1eb2502c7170d95 0x15cc4a84a07905a 0x1c744934a0992de)) (q (w 0x1c52505c9fd1342 0xff41ab4a0d8cea 0x28461fe81d0941f 0x1fba509c3fd06a5) (w 0x285e4038a15907a 0x18aa4ffc9ff0ff1 0x203c4064a1984aa 0x17dc50ec7c51437))))) (q (q (q (q (w 0x1eaa510c409143f 0x201c2fa4a2393f2 0x289e3d58334944b 0xdf44424a298ea6) (w 0x28ae4ee886b10de 0x243a516c82d0fe1 0x28be50088dd0702 0x27ea518c6d50df5)) (q (w 0x1db40a44a338e36 0x1db60fe81d08293 0xa6251ac5850be1 0x15dc4874a378606) (w 0x110c2af4a3991fe 0x28f632b87009477 0x128c3d088030fcd 0x94c1aa4a3f851e))) (q (q (w 0x47419383409483 0x291608e800e9487 0x10a2523c233068d 0x1e8a524c20707e2) (w 0x20a23d1c28f0ea2 0x1bf2525c7ab107a 0x1b6414c4a4d879a 0x29460fe817e949f)) (q (w 0x12d2529c5cd0ab1 0xa6252ac5b90b96 0x20f43d54a578552 0x25264a4800e94b3) (w 0x296e2e7865d0e01 0x1fd452ec80f0f61 0x29862a2833514bf 0x298e4a8857712f1)))) (q (q (q (w 0x3a532ca170bf1 0x9543164a678656 0x29ae1e6834094d3 0xa62536c24f06ad) (w 0x288c2064a6f87ea 0x29ce35d855c94e3 0x151253ac80f0fe9 0x1c5c3664a7794be)) (q (w 0x25bc10f891a94f3 0x29f6327870094f7 0x1f04415c82d1055 0x2a0635d835494ff) (w 0x28ca3d0c7a1051d 0x171c5264a838b7e 0x11ac5338354950b 0xc442144a6784aa))) (q (q (w 0x22c6458800e950f 0x29aa544c5a70349 0x281c41f4a6b8646 0x2a2e3748333140f) (w 0x2a3607f85a7075a 0x1ba24e6ca551399 0x2a3e19c8a55940e 0x1ba2522c1311489)) (q (w 0x4b42af4a918b4e 0x12d400785cb0886 0x27364e685330a6a 0x156a549c5cb1475) (w 0x288c1994a95888e 0x2a5e26586149447 0x2a6e2968a99898e 0x2a761b6836110d9)))))) (q (q (q (q (q (w 0x246254fc6ef0d79 0x27e441d4aa18e46 0xcc2552c4071547 0x47c0c34aa7940e) (w 0x1e4441687c09553 0x2ab6268866a9557 0x3c4557ca230819 0x1862558c2f303f6)) (q (w 0x2ad61148ab3888e 0x2ade2af802f1565 0x172419c8a55110d 0x156c2ab80f10b26) (w 0x157c55888829573 0x1474264851b108e 0xcc2558c4430942 0x945594abb94aa))) (q (q (w 0x15ac1d18ab1157b 0x2afe1b086d09563 0x2ac44374ac18ad6 0x21b42b586d106ce) (w 0x3c29a8ab89563 0x21bc1d18ab51562 0x144219844306ce 0x2ac6436856b0da2)) (q (w 0x14cc36d83490d79 0x21945608ab1096a 0x119c2b586d1139a 0x220431180510866) (w 0x2ad63d583389563 0x11ba55cc7530452 0x2b162198ac389d2 0x2ac65588ac780a2)))) (q (q (q (w 0x6ca564c1e710cd 0x20b43ec4acb832e 0x1204567c809159b 0x211a569c5f715a3) (w 0x10e430a4ad580d2 0x1f2c2204ad78c9e 0x2b6625187e10e86 0x185430c82b50cd5)) (q (w 0xabc15a828695b7 0xf2c14c4add8cd6 0x2b86416879095bf 0x164c2ae4ae3903a) (w 0x2b7e1dc8ade95cb 0x193c3734ae78682 0x1af4383835295d3 0x20ec37447078656))) (q (q (w 0x27043744aeb8ea6 0x2b6a577c5f915db 0xe941984af188a6 0x2bd641387e295e7) (w 0x185257bc3230685 0x2b5c3724af98c9e 0x285c29f4afb8a7e 0xa1a57fc5f915fb)) (q (w 0x198c30a4b0180f6 0x2c1633186169607 0xcfa583c0a701a5 0xf3c14c4b098482) (w 0x8ec30b4b0b8776 0x1d3e3a8874e961b 0x2ab23a8c32701dd 0xa1c30c82af0d46))))) (q (q (q (q (w 0x1a8e1bb823b0c2e 0x14fa556c6db0d79 0xa62587c7530fde 0xd0c1a083f30562) (w 0x3a588c3231356 0xd040958b138232 0x21b454e88650646 0x2c561cc83a50752)) (q (w 0x1b9258bc3290d79 0x20e457d4b1995f2 0x10fa58dc5a10fda 0x1f8458ec7430f96) (w 0xca414c4b1f8946 0x2c8e0958a6a9643 0x2c964368a9d1355 0xcc4593c2290c31))) (q (q (w 0x14fc21c8b251653 0x20fc3aa87ad0fe2 0x158c09d8b150dd2 0x2c6c386875b0ff2) (w 0x1442198717110e 0x21e4391886f0c46 0x1d6e22b8ab110ee 0x1d6c2d08717110d)) (q (w 0x150a3adcab110ee 0x18623fcc5a30212 0x27042fc4b158872 0x2cae1f084249637) (w 0x20fc3aa87ad1651 0x13a423786e9090e 0x21bc0288433074a 0x16843118367153a)))) (q (q (q (w 0x1b343658ab110ee 0x28742034ab18eb6 0xd2c38a4b298be6 0x221a596c6d50d9a) (w 0x18943ad8b2d1562 0x2ac650b85f28eb7 0x1fc43aa883f0dc9 0x2a943744b2d8a86)) (q (w 0x2cbe0838542954b 0x12d2598c5030bf1 0x1ab435384e10cc2 0x2cbc47c4b338866) (w 0x201c3f885f303f2 0x20ec41f87530eaa 0x17ca58cc5a11632 0x2cd61d28b2f95da))) (q (q (w 0x1b2c2bd84871631 0x14ec2f6836706c2 0x1ab415786a49633 0x2ce64ff85f2966f) (w 0x1b3259dc1e113b6 0x2c663ad86231632 0x1d4c41d8af90dcd 0xbbc1d2840d0f7e)) (q (w 0x239c4f489e703f2 0x121c12a836706c2 0x1b3456384750ad6 0x2be631186c50d96) (w 0x15ac24586ad12d1 0x1a944b44b3d8d96 0x2cf4157856b0916 0x1b7423782990d96))))))) (q (q (q (q (q (q (w 0x10cc38a84e90c9a 0x2cf41a586cc967b 0x2be4312805104b6 0xa6257cc75b1632) (w 0x2a8c3734b198dba 0x7e459ec3a5081a 0x2d0632986e6967f 0x1f725a1c1431369)) (q (w 0x2d1e3ca8b45901e 0x18fc281826d0902 0x1d643bd4b4985de 0xfb25a5c16b0ef7) (w 0x80421584290786 0x2d3e28485f6969b 0x223a5a8c0bf01b1 0x28b441f4b538202))) (q (q (w 0x10e4372854116ab 0x2d5e30b86190c9e 0x2d661d28a551371 0x1d1e3a487470001) (w 0x2a2a3a4c22916ad 0xd9c3664b57874a 0x1b9456b854896b7 0x1d543ab883f0fea)) (q (w 0x1d2419a87ad0f62 0x1d6c2d08623020e 0x1eb6114861c8a93 0x2d7616882c90845) (w 0x1ba25afc3610d99 0x1fc429f4b618732 0x1b925b1c83f0eaa 0x204c32a4b658982)))) (q (q (q (w 0x2d9e25187e10e86 0x2da612d8b2106a5 0x213a5b5c323067d 0x26943c84b6d8a0a) (w 0xca41c886bc8f23 0xe4612d829916d2 0x9b43cbc7590f2d 0x9461288298934b)) (q (w 0x2dbe281863f0901 0x6340da4b7180d6 0x2dd6083833496e7 0x2daa3acc7590f65) (w 0xd8457b47b38482 0x2de656785f896ef 0x2432513c107144d 0x2dee03588f91692))) (q (q (w 0x150458ac2291629 0x289e08387ef144e 0x5ac5b781f91249 0x289c3a987730fae) (w 0x16840358b7b020e 0x237c5ac88dc944f 0x23fc5ac891696f7 0x1c8c38f8b7b144e)) (q (w 0x1fbc2a14a278b42 0x2df64038b7b8ea6 0xa3a5bfc50308f5 0x954472479d8f3a) (w 0x1f8e3f184a29703 0xa625c1c3b10531 0x22441dbc3c9076e 0x2a8c3764b859246))))) (q (q (q (q (w 0x207e410881e970f 0x17e434d8b899016 0x140c5bc8b6e9717 0x1c5c38f899e96f3) (w 0x2d260358b48971b 0x2e3e3d5883d0ee5 0xd02514ca290ee5 0x940484b91805e)) (q (w 0x2e5615883409727 0x1f6a1c8c2410721 0x2e5e3bb87db9042 0x5aa5a9c10716a5) (w 0x73c0684b99972e 0x2e7604f81b89737 0x21325cfc36116d5 0x2dba5d0c06b00ce))) (q (q (w 0x2d6a5ccc06b1732 0xd844d54ba38e5e 0x2e9e3328616974b 0x2ea630c84390a89) (w 0x2eae0fc81ed1121 0x15145d6ca150ee5 0x1d0c3a08000975f 0x2ec62d185428e87)) (q (w 0x2e7c1a0802f1625 0x2c4e1918361076e 0x3c07380e30721 0x188c5cf8341005e) (w 0x1444cd83610646 0x3ac35e43918866 0xa641c4838f174a 0x18641228241001e)))) (q (q (q (w 0x1b442bd84870722 0x10cc12d83610646 0x14ec31180510bda 0x20843c943919336) (w 0x1d025d9c7770f27 0x167c3a0c001163a 0x1ac02d8061027e 0x5ac0b285430a8a)) (q (w 0x1d4c3ab87730fea 0x236c5ba87ab0f62 0x1d5e0fc81071296 0x9541b388f71252) (w 0x2ab629b8aac963b 0x119c22584b5001e 0x1dcc0b5806b12be 0x13442a287ef0ea6))) (q (q (w 0x23dc30c86170872 0x10cc0fc82550692 0x41c4cd862300a2 0xe444888b1d0452) (w 0x24a258ec75b12f6 0x2c7658e8bb586ce 0x23da5dbc9fd0d99 0x2edc59382550eae)) (q (w 0x2c74368857b090e 0x188c2f683911222 0xe464bd853b0eb6 0x17e23abc1ed0be5) (w 0x38c383468d8d1a 0xd04017800f01ce 0x1c1e1918361173e 0x1efa58cc64d1631)))))) (q (q (q (q (q (w 0x2ee62068b1d95d6 0x1d4c3f7883b15f5 0x188c2d085f3100e 0x2eb40b2483b83f2) (w 0x40409d8afb8a86 0x2eb42a14bbb83da 0x284c5dd8890977b 0x22b458983610646)) (q (w 0x96c391892311f2 0x144219883b0b42 0x20ee22b85a11676 0x22b25ddc22516e9) (w 0xd9c25a8bbf8bce 0x119c12386d1052a 0x289c2258487088a 0x10cc32786150c2e))) (q (q (w 0xcb4311824908ae 0x1b9412a85a116b2 0x150c3f88755107e 0x115c59d883b020e) (w 0x104c5a847558b42 0x101a209c3e9082a 0xf64209891b0752 0x4ec0328ba510b2)) (q (w 0x1dcc3df816502d6 0x123c0f6846716f6 0x1b4444c857b0916 0x96c1b08b1311d2) (w 0x1442f6843304aa 0x240c4ba85a10a76 0xe4457c87550a92 0x96c58944138eb6)))) (q (q (q (w 0x104c0808899082b 0x1d544ba85491206 0x2be43ad80510866 0x1b844fe43918722) (w 0x15260f08b428827 0x10e43aacb2716e9 0x20b43ba47f18a8a 0x59441dc7c10eeb)) (q (w 0xe5a589c40b144f 0x2dec3df4b438652 0xe425e0c40b16a3 0x1b5438a4bc38e2e) (w 0x1fbe4fc87ee978b 0xd2c5e249f9881a 0x2f0c5e3c6cd0c4a 0xd9c48d43918722))) (q (q (w 0x2f262b5846e9787 0x2b9a5e3c717178d 0x15ac3684ae78646 0x14d4122800e9797) (w 0x114c30c4bcd8d7a 0x2f4641d8168979f 0x2f325e9caab04cd 0x11bc2588299071e)) (q (w 0x1b441a082b10ad6 0x96c1b0832316ee 0x188c0288433148a 0xea42d38bb88963) (w 0x1c7c4b44a4583f2 0x2be452282ef179b 0xe44258896d0eb6 0x9544734a45978e))))) (q (q (q (q (w 0x29161c884b1148a 0x259c5228415112d 0x12c41c8843300a2 0x12c44b68af91542) (w 0x12d2258c391178e 0x253c2338445155a 0x115c2198aa11692 0x259c3ad86230492)) (q (w 0x2f1c1c8896d15f2 0x2f56243857a948b 0xcc007832b1489 0x10cc32786150c2e) (w 0x188c12a88e700a2 0x10045504a458722 0xe445e3896d15f2 0x7e41778b3c97af))) (q (q (w 0x239c5eb891917b3 0x24045e3896d04aa 0x29143ad83910962 0x2f5e081816a948b) (w 0x25b457c8a451799 0x6ca1c8cbc70722 0x15ac4e64a458316 0x2736028843308de)) (q (w 0xcca57cc0a501ad 0xcca3d5c7530f56 0x2f363bc8a5d94ba 0x2f7609d8bdb82ca) (w 0x2f7e2b189ff0bed 0x22ca5cbcb9702d1 0x13a44e64be18286 0x248c1c8875b1756)))) (q (q (q (w 0x1d4c5938ab497c7 0x17cc25a88070886 0xeb459d88ad0bce 0x11bc44880ff0b4e) (w 0x246c5f184e9139a 0x188c02884570866 0x1c8c49183910eb6 0x5ac57587728887)) (q (w 0x1d4e07f85a7075a 0x157a221c44313f9 0x2d245c64ab588a6 0x92422b846712be) (w 0x95447b875b0886 0x111c2504b3b978e 0x1efc55c8ab29693 0x3fc5c682ef081a))) (q (q (w 0x273423788a50746 0x188c02884331676 0x1d6c22181f90722 0x2f1c12a88f71336) (w 0x2cee40385f69573 0x1af25f1c4470aad 0x3ba5f2c5350656 0x2f9e08d80ef8316)) (q (w 0x1b2a5f4c25511bd 0x20425e4c4331792 0x11ba5f5c0f11696 0x193c3754bed8866) (w 0x213c48685290d52 0x103416e82ed05de 0x203440787c51082 0x223c2d383a90be6)))))))) (q (q (q (q (q (q (q (w 0x237447c89cd03f2 0x12c43ad86251216 0x1b441b3836b09d2 0x2fbe1c88ac70ad6) (w 0x1d6a5f8c7b10665 0x22825f9cbef151a 0x2fd638f8bb905de 0x11245fa8593156d)) (q (w 0x1c144468be5001e 0x188c21989cd17e6 0xe943ad81f906d6 0x1442748bc90886) (w 0xe44563856b0da2 0xbbc4c9470597de 0x227a55bc71f1772 0x164c2d3855f025a))) (q (q (w 0x2f940078449156e 0xe94382864d11e2 0x10cc5f7844303f2 0x13a45e4875b0c46) (w 0x15ac368836b00a2 0x2442221c391158e 0x13a45e484431572 0x1445e384b10722)) (q (w 0x364053852c8723 0x17e2221c20f01a2 0x57454e44b1943a 0x1d6e2818bde8e0b) (w 0x34a3eac7d516dd 0x15bc368489f80f2 0x2ae62bb86d0956f 0x36406884cd0a59)))) (q (q (q (w 0x2f1e39586ac958f 0x168c532ca650ff1 0xeb40848a8a9793 0x2fce0f38b2e97df) (w 0x76c5974bf5874a 0x2fe61c08ab697ef 0x1af25fdc36d156d 0x1b421c9c3950726)) (q (w 0xdb41c8439586da 0x1fd652e87f497fb 0x227a52ec2d301a1 0xe341e94bff813e) (w 0xe0404581869803 0x140c5e44c038aee 0x203c3e2840c980b 0x301e2fc880d901a))) (q (q (w 0x2242604c2ed0819 0xff44564c0b875a 0x15dc5fe86d0981b 0x14421984e908de) (w 0xde436843918722 0x303e0a9818497fb 0xf525c1c3bd1705 0x9141a143d58562)) (q (w 0x304e33386149823 0x1b2c25a846f090e 0x193436d8b1909d2 0x10cc12d834b0e2a) (w 0x1b34312862300a2 0x305621c855e8c9b 0x2b0a60bcae304d9 0x10cc1b686d10aee))))) (q (q (q (q (w 0x188c56d4ac380a2 0x10e4252871712fe 0x1e5440787dd08fe 0x2474177806b04da) (w 0x1c7c4c0863f0e46 0x2b0c43d846712a6 0x1c841c8824908ae 0x9425047dd8c9a)) (q (w 0x199c5b482470d92 0x111430c86150996 0x50c45c85e7096a 0x144219896f08de) (w 0x21ec130897f0c46 0x193439087dd1586 0x25ba60cc13b0722 0xff460dc8b90286))) (q (q (w 0x1c84561887b1832 0x306a60cc3910c9a 0x30641b083231426 0x1c84561887b0276) (w 0x258a60cc3910c9a 0x3fc083889b139a 0x10324e6c39112fe 0x179c25a4a27944e)) (q (w 0x1c844bf8433088a 0x306e3ee83910c9a 0x1474333831901b5 0x306c56d8615014e) (w 0x59c02a806b12a6 0x22e444d885b179a 0x74c0ef81eb03ea 0x188c1d289cd144e)))) (q (q (q (w 0x98438b898512fe 0x247438f898105de 0x1c84561887b0e46 0x96c3ee83910c9a) (w 0x4044b149cd9832 0x7ac2378a271582 0x1054383889b0732 0x14421989cd120a)) (q (w 0x2604177897f0c46 0x21ec391891d0e3e 0xe4432687211586 0x103220acc190fba) (w 0x23aa237c3a903d6 0x2fba20ac41504aa 0x1c8420a46238b56 0xd4a20ac3910c9a))) (q (q (w 0x1ba2326c36d02a6 0x1c1e2d5854316aa 0x5aa3eec2d3017d 0x1ac31f826d1766) (w 0x2b06233857a939b 0x18fc561c06b04d9 0x2fbe2b886d096ab 0x30665c187b30531)) (q (w 0x10a421282fd1705 0x30762d585429837 0x1094215830907c9 0x308605d80d8983f) (w 0x18aa611c5670d9d 0xc0ad4c258c1e 0x1a0c14c4c27800a 0xb3c155831a9853)))))) (q (q (q (q (q (w 0x2e7a615c429084a 0x21525c8c3231722 0xa6242ac06b00ca 0x186a616c3b30786) (w 0x2ef40b14c2f8872 0x50c50988ac977b 0x4043834c318276 0xf841f38c189867)) (q (w 0x1441aa4c1986a2 0xacc0dc4c35809e 0x30e63078628986f 0x97a416c82d1039) (w 0x1aec540835305a2 0x30f602281849877 0x30b261fc3ad066d 0x3106214842b07ce))) (q (q (w 0xbfc14c8c2d1655 0x1832595cc410616 0x31162e18c438a32 0x1094215830b07d9) (w 0xb240aa825e988f 0x2aa2624c35106a6 0x115c3174c4b8102 0x6140118180989b)) (q (w 0xd041c483d4989f 0x20b43ec43d58686 0x1a428384830d36 0x20b616484288fb3) (w 0x1094215830907d9 0xf9c185829898a3 0x314e212842b07c2 0xd4262ac18d072d)))) (q (q (q (w 0x193c30d4c5787d6 0x316e32b86fa98b3 0x18aa52bc2cb14ad 0x4a42ad4c5d808e) (w 0x3186358871498bf 0x120a631c6b9067d 0x1ae41a14c658a0e 0x10a4167871498cf)) (q (w 0x1d3c0004c6987ca 0x31ae157861a8e9f 0x2e0a636c0690905 0x20b41a84c6f85fe) (w 0x1b044bd4c7187ce 0x10a41f38b8298e7 0x2dc06c4c758856 0x29be1fd8a6e98ef))) (q (q (w 0x1c5463cc2d506a1 0xd5263dc6d507f6 0x31f619189ab05a2 0xd0a63fc6d90532) (w 0x1fbc2044b95972a 0xbbc176885e8fdf 0x320e1c786bc9903 0x1f1a642c1251821)) (q (w 0x321e20487c78f92 0x26aa644c2c906ad 0xaa418c4c8b94de 0x323e1f589aa991b) (w 0x2b7a648c45f08fd 0x1c5263dc32318f6 0x1cec3674c939632 0x11402480d0992b))))) (q (q (q (q (w 0x240018134992f 0x326e02683509933 0xa6264ec507108d 0x307264fc3c5076a) (w 0xa5c1eb4ca18212 0xb3c5e243d78522 0x1ad438a4ca3993e 0x329e3078626994b)) (q (w 0x32261f38c890851 0x102a654c1530301 0xea444a4cab94fe 0x2bd43e64cad92be) (w 0x18f44ad4af58946 0x54c5094caf8c82 0x31bc6294cb18646 0x1ac430d4c5398ea))) (q (q (w 0xb44db4c6f8df2 0x1f7602487dc936f 0x1a22239c43308e5 0x10d429c46898c92) (w 0x115621884548a73 0x19aa238c43308e1 0xd6c647466b8c8e 0x323e1af8cb098eb)) (q (w 0x93232ac6430ca9 0x10b4220424d844e 0x10fe216843e8883 0x19ca232c42f08c9) (w 0x89411746738c8a 0x8c61128230845f 0x2ffa5c8c3611721 0xdcc64a4bff841e)))) (q (q (q (w 0x2cce14a8b329963 0x314256ec64715b9 0x10cc5334c518416 0x1f6617887d894cf) (w 0x2c4220dc41b1945 0x1d340004b1198fa 0x1d163a280008e9b 0x382000c74b0001)) (q (w 0x1e6414740e18ece 0x1d9e3cd828e8e97 0xa9a147c79f051d 0x1f8425142a78f4a) (w 0x1e6e3f284a28f33 0x128a3cfc7e70945 0x1ff42c344a38fd2 0x1dfe422877e8b0f))) (q (q (w 0x1d8a070c83d01c1 0x203c3bc47639042 0x161e40785868ef3 0x1d923bec7c90ef9) (w 0x1f2415347658f92 0x1d2e41a874a854f 0x1d123ccc8350f31 0x20dc3b34745906e)) (q (w 0x1e0e41387828ecf 0x1f323c4c8270f11 0x205c3e747a5904e 0x640b80008f93) (w 0x1e6a147c817051d 0x200c3a6479b902e 0x1e7e401879e8e9b 0x1e323dcc7bb0f71))))))) (q (q (q (q (q (q (w 0x1eec3da478d8f76 0x1d863dd87608f6b 0x3a256c4ad001d 0x10c40074435886a) (w 0x1eee464800e8863 0x3a3e6c941001d 0x10dc00744338866 0x129e253800e886f)) (q (w 0x3a259c4b3001d 0x24b400747cf91c6 0x1f96498800e8fc3 0x3a3f3c915001d) (w 0x251400747e9929a 0x200e49a800e8ffb 0x3a407c93d001d 0x24e4007481790e6))) (q (q (w 0x209e47e800e9043 0x3a41ac853001d 0x3425a400f9126 0x1e00384b4801b) (w 0xd5a005c00b0969 0x18fc3ec44b596d2 0x103e207841a8fb3 0x106e0aa814f0fcd)) (q (w 0x164c35b8c590dd9 0x229241bc55f0ab6 0x2d2241ec3a3074a 0x344a448458a4a) (w 0x214e4cb80070016 0x21ce0aa814f0861 0x224e08483a3155d 0x23260aa814f1291)))) (q (q (q (w 0x238e32c851f0d49 0x23f62ee85e10015 0x245611d83270685 0x101a496ca6f06a5) (w 0x149424f493194fe 0x23fc22f8906926b 0x24f611c83429273 0xea444749418646)) (q (w 0xfd452b4945874a 0x2714142828306a2 0x27124a6c2550cea 0x9543144b698cea) (w 0x328e307867518b3 0x14241378ae30d35 0x1c02659c2f100ca 0xfbc2144cb58b9a))) (q (q (w 0x103e64f840f07df 0xfba538ca710661 0x32de60f8c9f05fa 0xd52207c40f0849) (w 0x140c2414c97992e 0x5ac5d685409973 0x293a65dc5a30202 0x293e38086fd055e)) (q (w 0x32f618482fd0531 0x32fe27c85010945 0x3152660c0fd02d5 0xbbc2064cc3864a) (w 0x190c3228694998b 0x89c1128268998f 0x332e3bd88249993 0x33364cb8cbd10c1))))) (q (q (q (q (w 0x52e0a580010edd 0x17ca04cc099054d 0x4f40b242a78b2a 0xd6c5b5476f81ee) (w 0x2df65be85f2999f 0x2242000c0010ed5 0x12623b5c85103fe 0x135437e4cd188d2)) (q (w 0x13542db885299a7 0x335636a8a310dfa 0x1c005800d0fcd 0x336604f80da99af) (w 0x336e04f807d01b5 0x150a63bc07118ed 0xfc42134cdd8b26 0x1c28880da99bf))) (q (q (w 0x342670c09f00fa 0x14042fc4ce3814a 0x16c0a0816899cb 0x33a6035816899cf) (w 0x212a572c0f115c9 0x17e2675c2150402 0xfac2104ced8b42 0x336c63b894899df)) (q (w 0x336e216853e98ef 0x337a678c3230689 0x1e643f54cdf8e4e 0xd6c1a0450b8a16) (w 0xa7c37647eb8646 0x33d61ce86e899e7 0x5aa000c0010221 0x1faa088c061020a)))) (q (q (q (w 0x1dec4194cf78782 0x33ee33a86ac99f3 0x2daa67ec06b04d5 0x16ba67fc35b0782) (w 0x1d1c40080f701e6 0x1bf22d7c7e30f36 0x33e4363479b8d6a 0x340632786f899f3)) (q (w 0x1202681c06b0901 0x37c0004d0589ea 0x342601984309a0f 0x101a685c06b02d5) (w 0x120a686c39d07b6 0xa846794d0f8a0a 0x5ac5d9826e99e7 0x344e5a288309a23))) (q (q (w 0x65a68ac6750c59 0x29fc3634d178402 0x248c66b4a7f881a 0xf2c32f8a3099af) (w 0x2f428b80d68797 0x12f625e86e49a33 0x5a268dc4f3093d 0xb9c3d04d1d934e)) (q (w 0x96c3144d1f85be 0x1c641e546798cf2 0x1c00588028797 0x120a690c975001a) (w 0x348e2fb8acf959e 0xf7a63bc1ff18ed 0x2aac13647b78f6e 0x2b442fc4d258816)))))) (q (q (q (q (q (w 0x1dd43e0840695a3 0x20ee41d816a9a4f 0x34a62e785bb10a5 0x34ae3bb87db0905) (w 0xc2c17f83e51925 0x4bc3f54c938e4e 0x146c4294d2d877e 0x7fc0694d2f8a1e)) (q (w 0x12bc05e85170bae 0x34ce36c86fa9a63 0x339c3b781110e8d 0x339e21c847e8edf) (w 0x17ca69ac00b1a11 0x1c5c5184d37943a 0x34ee5d981689a73 0x14b2692c2491a49))) (q (q (w 0x16842f94d3d89c2 0x35062d385f29a7f 0xc2e18582ff0531 0x5ac6a1c9a70bed) (w 0x2b3e56785ee9a8b 0x351e0978131001d 0x264c006800b0ff9 0x17d65c485f49a93)) (q (w 0xe9c3298b870819 0x352e1928344970f 0x156a6a3c11d1a8d 0x334c69c4d4d823a) (w 0x353e50d85f299a7 0x1c526a8c0a70371 0x17244e74d538cfa 0x2ec06b4d558cba)))) (q (q (q (w 0xffc38a4d578602 0xedc1a04d598cfa 0x1c7c3654d5b825e 0x357e22b849e9abb) (w 0x17da687c0671a1d 0xba42064d6189ea 0x359612783509ac7 0x105631384150c51)) (q (w 0x2b126b3c3a50dcd 0x140c2f74d69809e 0x176c25485d49ad7 0x176e50d88308bab) (w 0x2ba369c56b0da5 0x35b606b80d90042 0x1c526b7c1210681 0x1cb43674d718d12))) (q (q (w 0x35d639086ce9ae7 0xa426b81ad015d 0xa606980d9055a 0x1be2057c4e908e5) (w 0xad451841ad8e62 0x35de2ba8d72855b 0x103a6bcc5bf0abd 0x29d42a3440f87d6)) (q (w 0x324e33a8c929af7 0x1aba62ec04518b9 0x15d46ba4d7d8cb2 0x360639186ce9aff) (w 0x360e1aa80450305 0x1c026c2c5db0bed 0x28546504d878cca 0x36262d085f3100e))))) (q (q (q (q (w 0x97a207c71d081d 0x189602882d50c4a 0x61a6c5c71d1789 0x1cbc3674d8d80f2) (w 0x36462d18b7c9b1f 0x31a61e18c691859 0x10d204dc7610135 0x14245c5476180ea)) (q (w 0x17d434c4d9385e6 0x60402181868beb 0x29263938a489b2b 0x1bb26cbcc670c31) (w 0x18ec4794b1b9636 0x366e0f98bc89b33 0xe4631383910c51 0x185a6cec1e70bed))) (q (q (w 0x1c7c3664d9f8c1e 0x47c03c817c9b43 0x369630786149b47 0x36a621c8da78c9e) (w 0x36ae05d82c901a1 0x304263cc2d718f1 0x111c2af4dad8262 0x30926d8c56b1b5f)) (q (w 0x326c5d24db384ba 0x1cac3664c9b8646 0x36de22f85629b6b 0x96c3418ca518ad) (w 0x36e6026825e994b 0x2d326ddc24906ad 0x27d26dec3b3197a 0xe426dfc3c70b9a)))) (q (q (q (w 0xabc2114dc18c1e 0x36f66de8c509b87 0x2f8a6e2c12b1821 0x15946d74dc78aca) (w 0x37262df87009b5f 0x32da6e5c5250d5d 0x3c45ca4cb78442 0x373e1e487b29b9b)) (q (w 0x71e0e381cd0361 0x194459889c10dd9 0x33cc20649c18b4a 0x183c35e4cf3874e) (w 0x155c01885589ba3 0x32ee0f68cba9ba7 0x17e2554c07f1551 0x168466d4dd583da))) (q (q (w 0x375e07f816499b7 0x15026ecc1f902c9 0x2fc22a0c1010b46 0x19b46e04bf19af6) (w 0x2d3e0f28b4e9af7 0x157a6edc6c11265 0x2a926eec12d0892 0x119c3134aa58b56)) (q (w 0xd1a6f0c6811bbf 0x2a44e54de38476 0x379636a89c68153 0x11fa6f3c1090665) (w 0x37a6216842f0c82 0x1c026f5c2b5048d 0x1a043174ded878e 0x37c61e386fc9bdf))))))))) (q (q (q (q (q (q (q (q (w 0x344c3634df38e3a 0x344e03586411bd2 0x1bea6f4c5cd0dfd 0x37d633286d5078a) (w 0x1b426fbc783045d 0x1f1c2064df98702 0x41c53b89b89bf7 0x37f61b9834094ef)) (q (w 0x37fe102808502f9 0x38062ac84cf0ab5 0x102a701c1e70be5 0x16f42af4e0585da) (w 0x10b42178b7e9c0f 0x382652d845496ff 0x91a705c6570c2d 0x41c2a24e0d8cce))) (q (q (w 0xcec30b4e0f885a 0x384e03381689c23 0xcca6fcc5771bf1 0xe8c1994e1581e2) (w 0x386628784a09c2f 0x59270dc46b0939 0x15625d7c42d175e 0x195c6994e1d8a6a)) (q (w 0x388616586aa9c3f 0x2a52711c2bb0cd5 0x183c30c4e258a6a 0x1fd63fa85449c4f) (w 0x1be2714c447092d 0x132c2ab8e2b8d66 0xde43674e2d898e 0x2d061d38b409c5f)))) (q (q (q (w 0x38c617985070d31 0x1f02719c2b90cd5 0xbbc34c4e35959a 0x38e6361893a9c6f) (w 0x38ee29180a701b5 0x1b325d6cbad02cd 0x19d46e0437386e6 0x38fe28786ac9c7b)) (q (w 0x390635784e50d4d 0x101a721c67f0d4d 0x1adc30a4e4583e6 0x392632c86149c8f) (w 0x392e30c8deb0c29 0x1b044a34e4d8d6e 0xa0a727c93306da 0x394e11e8e5184aa))) (q (q (w 0x61208bc1171c49 0x360a72ac15500ea 0x376c4a34d8382aa 0x395e72786d11bb7) (w 0x244a72cc23d0c31 0x1c8c2818bdf03ce 0x24dc49586cd1286 0x251c2ba85771b42)) (q (w 0x54c49988af0d82 0x395c217813b02ea 0x1c2c15a84b482eb 0x36946e086cd0c32) (w 0x24cc361893b0c1e 0x24fc1b68575126e 0x5d66ed81751cae 0x1be2457c7311479))))) (q (q (q (q (w 0x244e36a86570e32 0x18c472bcda11285 0x397638b86ce9cb7 0x340272fc56f0d9d) (w 0xfac1ab4d018b26 0x398e2df85569cc3 0x16fc732c71b139d 0x39a612a83549ccf)) (q (w 0x39ae01380310305 0x3602736cab71bb5 0xe9470a4e6f86ca 0x39b67278e6c9ce3) (w 0x39726e1cdc31461 0x252a739c36d0ade 0x1f5c50a8cdb14f2 0x24bc6d0894316fe))) (q (q (w 0x24da497c92b1cda 0xe52497c92f1afe 0x24be4978b7f8aee 0x250c31f8e5111c1) (w 0x9c01986170d3a 0xb5c14c4cdb8c1e 0x8dc1aa83570652 0x395a49fc93f04aa)) (q (w 0x185c49f88e10c7e 0x336c439845509a2 0x24ec6e0860f0d9a 0x15dc49b892b1cb6) (w 0x5d449783950aea 0xd0a0bacddb1cda 0x612497c23b022a 0x24fe2b989378116)))) (q (q (q (w 0x9320bace4f02e9 0xacc12347898f12 0x376e1fe835899b7 0x2bda727c35d0681) (w 0x21c272bc35d0476 0x376a689c1751a26 0x20c1414e5b8d76 0x39d61d284069cdb)) (q (w 0x1f9273bc07d0931 0x259c0058007001a 0xfde1fb8cc29cf3 0x330e08a81250fc9) (w 0x39ee089811f0fc9 0x39f62e280a70361 0x39fe11d8325067d 0x11ca51bc2f7146d))) (q (q (w 0x125c25084eb008e 0x1fe40ed8ab09d03 0x159c3654e838b46 0x3a1e01982469d0b) (w 0x185c744c6150562 0x195c51e86f90d62 0x183c50c4e8b8e56 0xd8409783429d1b)) (q (w 0x7e45644e8f8646 0x3a462d08b0e9593 0x205a749c63b0d8d 0x2204003800b001a) (w 0x14d408e87509d2b 0x143428c800a8ea3 0x3a665378bc49d2f 0x1be415c83890531)))))) (q (q (q (q (q (w 0x1c6a44e9b8dfa 0x7546eb4d499326 0xbc011827c9baf 0x29460a88a509d3b) (w 0x15e274fc3ad1521 0x3a860be8181010e 0x1ec11a83050501 0x3a9635a8c709d47)) (q (w 0x1ca42128c2d18d2 0xf4a634c36507d6 0x2bca1e9c291052e 0x131404e4af3844a) (w 0x3aa639088d09d4f 0x2cba755ce571185 0x158a756c5a70752 0x38c3dd4eaf88ae))) (q (q (w 0x2b7c758cb910682 0x2e9464d8351049e 0x3ace1b0832311aa 0xa124a0ce9d1281) (w 0x38c48a4eb58086 0xd844a08eb50f76 0x53c64287ba9283 0x234a642c32302aa)) (q (w 0x2b8466486331872 0x21a40ef840b0f82 0x36d446b82ef190a 0x229c4a088c306c2) (w 0xfe416882cb118e 0xc8c1f38c7d18f2 0x27324a0c3d906c2 0x9045374eb585de)))) (q (q (q (w 0x23544a08adf067e 0x289a4a0c3610646 0x222c46381eb05de 0x2e4459183990782) (w 0x326c07880e30f76 0x235c75988c30276 0x2e9464288691b6a 0x233a591c3611282)) (q (w 0x96c759c8d30d86 0x23545918ae71d6f 0xd844a0832306a2 0x56409587ba9283) (w 0x77c0f588a71116 0x373c5374ae781c6 0x235409587bb1936 0x592591c0e306c2))) (q (q (w 0x3c409d8d279a4e 0x2c8c44583a915ce 0x326c1ec894111b6 0xaac74e4eb986c2) (w 0x1dcc50a8c1c9d3b 0x4c44668ebb82ca 0x2c8c4458eb90f76 0x236c07880e315ce)) (q (w 0x2d7a573c13b1282 0xe3c58b4b238e42 0x96c3dd829901d6 0x326c1a882450c1e) (w 0x101c31c83d911a6 0x1de43c987c504d6 0x89c03581690eee 0x7e45ca822511aa))))) (q (q (q (q (w 0xd041cc8b2311a2 0x2b9c1b08b770646 0xe3e5738eab0276 0x286c376868d1991) (w 0x1f043e289bf15c2 0x230c177840d0f7e 0x168438f88d71cae 0xe3c4658bcb119a)) (q (w 0x2c8c46881f916be 0xc8c57383410732 0xe3e4a088db06c2 0x1a36035845f0a91) (w 0x231c46a8eb71705 0xc8c0268eb1071e 0xc8c46a8c1906c2 0xe3e1c788c706c2))) (q (q (w 0xa1a573c3e71ac9 0x10e430e4c198046 0xf6455288da9d57 0xedc44581eb0732) (w 0x2e0c4638941174a 0xd841c78c7d11aa 0x1eec12e8eb2954b 0x2a94466811d0262)) (q (w 0x23545c183b707aa 0xc8c1aa8c7d1282 0x2a961c78ba506c2 0xcfc46a82411915) (w 0xe3c1b08323154a 0x322c6e68542871f 0x380c4038c85142a 0x23542b788cd0b42)))) (q (q (q (w 0x250446d83610646 0xe3c4348c8f114e 0x1b445af8723118e 0x35fc468494186c2) (w 0xe3c43483611282 0x25062b78c5e871f 0x2a96112822719f9 0x33fa098c1311279)) (q (w 0x8c1414c858476 0x3a40ad4cfd8472 0x96c61c4dcd84a6 0x3ac667c81649873) (w 0xe3c46c86c1119d 0x14ac10e80d8871f 0x3ade032816a9d67 0x2e9a75cc5710d95))) (q (q (w 0x81c2124ebd8482 0x3b0635b8ab29d7f 0x1bfa761c6751789 0x29fc2c9864f0732) (w 0x14240fd85f90d36 0x134422a4ec585e6 0x3b2639086cc9d8f 0x17e2765c72306e5)) (q (w 0x16842a14ecd8b4e 0x3b4628285f89d9f 0xec61b783b11cfd 0x2a52769c1e902d5) (w 0xfac5434ed58ada 0x18a42758bec950f 0xe3c57988c49daf 0x3b6e223855c9db3))))))) (q (q (q (q (q (q (w 0x38fa76ec1e10be5 0x1c8c3654e3f8cf6 0x1b2a770c56b1dbf 0x10342b581f91d52) (w 0x3aa631f82ef1196 0x232c31c8e3d11a5 0x3574742856b11a2 0x38f675488d70e3e)) (q (w 0x235c754c56b1ab9 0x332455282ef1196 0x1c8c3664aa59c7a 0x3b8e33a84149c7b) (w 0x3a32772c32906a1 0xdac3684ee788ae 0x3bae3ac83309dd3 0x3392776c731138d))) (q (q (w 0x1c6462d4eef8b3e 0x3bce1b586cc9de3 0x1bf26bbc36d1aed 0x17344454ef58b8e) (w 0x222e1cc83a30dfa 0x157277bc5531b49 0xdec75f4ef98d66 0x3bee2e686fc9d7f)) (q (w 0x222e1c7888b1189 0x5fa610c2f91841 0x138c3064efd8116 0x3c061948c549dff) (w 0x2d6a781c3eb1b15 0x1b0446c8f058e46 0x2fb411e8e6c9e0f 0xd5c195804f0f76)))) (q (q (q (w 0x1a0412a8e8d06a2 0x1b0c4698dc10e16 0x23643668ec911a2 0x16844f647bb8d82) (w 0x1034374863f03f2 0x1e4c3df88431992 0x3b643d78a590eb2 0xe943dd88c305de)) (q (w 0x3b2438b88d111b6 0x368446b86cd0da2 0x1b0446c838f118a 0x36923ddcf07118e) (w 0x57c32785450872 0x2a9420686e7119a 0x29d43df884304ce 0x1ec452c87590f26))) (q (q (w 0x89c1d28af30f5e 0x234c1c788c5044a 0xbbc1b688690d86 0x23643dd836b1186) (w 0x57e78388c70d82 0x15c446881f90819 0x1efc5aa86cb1196 0xcc43d78a590f26)) (q (w 0xe3c4628225044e 0x230c177836d10d2 0x3c1c46387bb06d6 0x23640af88db0e2e) (w 0x297c2a142258d82 0x164c0838bbb044f 0xe6444586fd119a 0x236c36a8717044a))))) (q (q (q (q (w 0x231c1c788c502be 0x1eec1b688691e0e 0x232a0afc6c111b2 0x115c24589b500d6) (w 0x345459b814303be 0xff41a58a6f114e 0x357420a86b10e2a 0x57c46b871f0cea)) (q (w 0x231c36188d311aa 0x21a41b588c31e0e 0x1b0446c87bb06da 0x89642186e882bf) (w 0x10520afc15f119d 0xdfc6c7438f8e12 0x1eee2d08a8a8f5f 0x1152434c7171de5))) (q (q (w 0x1a0c61c488b8066 0x230e52586c6914f 0x388a0bac17510e1 0xd8464d487189b2) (w 0x231e7078174918b 0x3b0a465c71d1be9 0x4a466148cd8e32 0x45e2b68116919f)) (q (w 0x38b2422c5651089 0x85c73e48d18992 0x23561ba892e91a7 0x1b2a46bc6d519a5) (w 0xd6c62948d98e5a 0x24be5d7817491b7 0x31a2525c735196d 0x12946984aa58422)))) (q (q (q (w 0x2e1e1758b8695e7 0xc7e18f82910641 0x235a190c32711a9 0x159c46c48d58e2e) (w 0x23661fd8ca491af 0x21825d7c5a90979 0x25225ddc8f50112 0x128a629c8f500ee)) (q (w 0x34d2634c5950b3e 0x2b5443a4c9b801a 0x57c3a04ad590aa 0x197c18686ae8e83) (w 0x297e52f8338994b 0x1bec2c983990a86 0x80c0cb4cb78df2 0x330e1b08db48407))) (q (q (w 0x1b3a664c4d10e01 0x149c3064cd386c2 0x34c6267888a9a2b 0x49420d4d358c2e) (w 0x383e361898c9beb 0x1b5435e4e238d82 0x35be1ba8d6e9c5b 0x39f603982530505)) (q (w 0x3b0e00480030271 0x28542d48b650a7d 0x1da40864ed9937e 0x3632086c15f0e86) (w 0x27fc2b14d8d824a 0x30a63248c2893ff 0x1b8c2a14f078c5e 0xfa41b183569e13)))))) (q (q (q (q (q (w 0xafc16286989e17 0xd8c12a8c569e1b 0x393e1918e4e9e1f 0x39da6b1c1f51ac5) (w 0x199437c4e778892 0x3c4e35b855c9e23 0x3c560a181df02d1 0x12ee2fb84bb0be5)) (q (w 0x1d123a1c15f0e85 0x57c3a7474582be 0x1d1e0af87468e9f 0x1e823a6c15f0e99) (w 0x57c3d147a182be 0x1e760af879c8f47 0x1d9a3a5c15f0e95 0x57c147476782be))) (q (q (w 0x52e0af814a851f 0x347a51fc15f147d 0x57c3b74d1f82be 0x16be0af85ae8edf) (w 0x341a000c15f0001 0x13d451f415f82be 0x25e42b788789a0f 0x220c2b789689e2f)) (q (w 0x3c6e3958ef29e33 0x3c76089811f1291 0xba628582e9147d 0x3c5e3628f1712c1) (w 0x316278fc9c506a9 0x93c14c4c598c1e 0x3c8635a86d906aa 0x1aa615a82a90d51)))) (q (q (q (w 0x3c8e117874d0f09 0x2df2792c5030d31 0x2c4104f278b2a 0x3ca64bf800d000e) (w 0x3a52795c74f0945 0x3502796c5cf0b76 0x8542134d4183e6 0x20ae41586c69e5f)) (q (w 0x6e2798c5e11d29 0x33220e2c1b7038a 0x1b5c2e94cc9899e 0x9fa799c6fb0e02) (w 0x1be279ac285004a 0x327443a4f378d6a 0x3fc44b4c9d9106 0xaec15c81b89e73))) (q (q (w 0x3cee1af8c7c8577 0xcc4199801b1e45 0x32f405080d09e7b 0x90c30e4f3f80f2) (w 0x5263a281489e83 0x3d0e148829707a1 0x4327a2c35d16d5 0x93c590410d81be)) (q (w 0xdac590c35706a6 0x4941af8c109e8f 0x379e1d18de69e93 0x12627a5c5a11c05) (w 0x3d36224855f0046 0xe5a098c35d0261 0x31327a7c6b10d72 0x222c30b4c4d8492))))) (q (q (q (q (w 0x192c32384ab0c2a 0x2d1e5a3826e8957 0x61a7a8c04717d9 0x18727a9c18501c6) (w 0x41c0b34f5588aa 0x3d662d0853e9eaf 0x1c527adc653147d 0x36e41a94f5d8e46)) (q (w 0x117c23d4db986a2 0x185421c89751ebf 0x18327b0c64b0c8e 0xc422a4f638442) (w 0x185c74386149ecb 0x192c32382951d0f 0x3d9e08f817c852b 0x265a61ec04d1879))) (q (q (w 0x32ac36349978d82 0x192c3238b0c9957 0x3da62b88bec961b 0x5f2104c1530411) (w 0xe843d14f6b82a6 0x16845ac4f6d8736 0x3dbe1d38a3e96b3 0x37fa7b8c1f90815)) (q (w 0x7427b9c113029a 0x34c0be81a70e1a 0x1b920d3c0b702a2 0x1ac1374f758b36) (w 0x11413a825e9eef 0x20663d1881884eb 0x185a7bcc32f0819 0xa527bdc64b0c8e)))) (q (q (q (w 0x1b345af8f7d86d6 0x12aa7c0c7231eff 0xde414a44ab9572 0x1c5c7bf42958702) (w 0xa5455b84aa86f3 0x1ac5a38d02852b 0x25d44ac850308be 0xbbc14a88811796)) (q (w 0x12ae3198f811246 0x2ade50a88071a7d 0x12ac4b385a10a7e 0x3dec47884390452) (w 0x266c3238b0d0c2a 0x192420a898906f2 0x7e438f89930c96 0x248c7bf872112fe))) (q (q (w 0x12ae14a88811f02 0x3d841148eeb0fbd 0x256428186311ef6 0xe945ac89671796) (w 0x3e0449184ab1216 0xa5444083791336 0x192c32484151312 0x1c7c4c9872112fe)) (q (w 0x3df41b082959efe 0x41c3d54295852a 0x12ae091818086f3 0x1032323cd370819) (w 0x2aac13746499076 0xbc123464b881a 0x22061cc83329077 0x204a0afc01d02bd)))))))) (q (q (q (q (q (q (q (w 0x55c5f3474b8e96 0x120a409c5350656 0xbbc20248f180d6 0xa5614a89969217) (w 0x17cc2fb8597197d 0x4fc0a2874e9247 0x259e116826a92b3 0x26aa4bfc39f0dcd)) (q (w 0x13c5f6498986ba 0x265e0fc8e749327 0x26e23abc5a70ead 0x3c472b499b8732) (w 0x2ae6013855e9557 0x2c3639a85c71bd9 0x187255ac12d1569 0x1fc7b34b478912))) (q (q (w 0x31a627c8c6897cf 0x1152498c9310d8d 0x8442554d03804e 0xa5614a89748957) (w 0x17e2077c32b01dd 0x42c3a349758b26 0x2ebc328869a9a6f 0x39d61fe88cc9bdb)) (q (w 0x3bae48e85e51159 0x9ac13782bf0499 0x33fc0178134857f 0x1941374f6199ee) (w 0x3df6144824c9ef7 0x9b27bfc6931321 0x6340e84f8185de 0x3e16179869a9f07)))) (q (q (q (w 0x25643a084590945 0x3e1e2178145027e 0x125a7c4c5e51165 0x177474a4f8b8a4a) (w 0x4841af8a6a9f1b 0x3e3e1af835494d7 0x3caa7c8c39d0dcd 0x3982795c43d08b2)) (q (w 0x1e243ce4f9386ca 0x3e5e35c83589f2b 0x3e661b283eb06a5 0x31fa6f9c6d51be5) (w 0x9743154c7f852a 0xa541f283529f37 0x3e7e1af88869f3b 0xafa7d0c3231f1d))) (q (q (w 0xe8419c42bf8f0e 0x2dc02947878456 0x329e33a8ca680a7 0x116421f4fa3931e) (w 0x1ffc40087990f92 0x6022d6c4bf0b5a 0xa5453747c986ca 0x16a42cd87e28fff)) (q (w 0x29be1cf83309003 0x3e961ed83dd0f39 0x117c251878d0499 0x3794492424d88b2) (w 0x244c486478d9252 0x11847954fa79222 0xac66d443b8876 0x18a2795c61b19b7))))) (q (q (q (q (w 0x1fa27d4c60f0cea 0x1ac430a4fab82aa 0x3ebe33282469f5b 0xf927d8c2ef0d35) (w 0xa5414c43e5852a 0xfb614a83ec8533 0x12d2578c29515e1 0xa5458844b5852a)) (q (w 0x2d3614a8b4c9623 0x2c2a351c2950d45 0xa541db4b0b852a 0x2b6e14a8ada876f) (w 0x30b25c1c2951705 0xa546204c2d852a 0x311e14a8c469883 0x295a46dc29511b5))) (q (q (w 0xa546284a57852a 0x327e14a8c9e98a3 0x31ea56fc29515bd 0xa546454c7b852a) (w 0x306e14a8c1a9917 0x2532496c2951259 0xa54003494d852a 0x307e14a8c1e800f)) (q (w 0x32f2527c295149d 0xa540054cbd852a 0x3614a800c8017 0x338247ec29511f9) (w 0xa546ad4ce1852a 0xc2e14a830a9ab7 0x103a649c2951925 0xa54595440f852a)))) (q (q (q (w 0x36f614a8dbc9657 0x2a92525c2951495 0xa5474d4aa5852a 0x3a6614a8e989d37) (w 0x3a5a51bc295146d 0xa5464d4e97852a 0x3d1e14a8f469937 0x94279fc2951e7d)) (q (w 0xa545904251852a 0xa5614a8f209643 0x522790c1f10bf1 0xd1a06fc17501be) (w 0x1fa20a4cb8306b6 0x1cf446d4fb3829a 0x36ee6dd826a91b7 0xd5a7dac007104d))) (q (q (w 0x323c4444fb782b2 0x5d40a3810c9f73 0x51e00687e8821b 0x1c006800b101d) (w 0x52611c81489f77 0x21227dec3231e1d 0x1dae3b5820b0402 0x10ac424c3bd07c9)) (q (w 0xf942124fbf8852 0xbdc1818b831f83 0x2c647804fbf9f7e 0x33bc17b8303146e) (w 0x3ed27e1c20107e2 0xf927dac00d0016 0x3f16212842b0606 0x3f1e11b865b0c2d)))))) (q (q (q (q (q (w 0x3f2611b865b0c39 0x3f2e0a983fd1641 0x1f3a7e6ca370841 0x10a27e7c007001a) (w 0xfba7e8c3e5146e 0x3f141da8c9f146e 0xd440e18dcc9fa7 0x2c8414c8329072e)) (q (w 0x373604f80348387 0x365a376c3a50dd9 0x2c0a34d978476 0x15cc77e4147800e) (w 0xe6c1d087a09dfb 0x21ec08389049fab 0x15cc04589349faf 0x3f6633e8ade926b))) (q (q (w 0x24327edc6570c39 0x21b27eec883020e 0x3f7e5a988650212 0x3d127f0cb0b13f5) (w 0x8ec7134fe38476 0x3efe3948fbe9fcb 0xf245c287ff1ac9 0xedc5234b858646)) (q (w 0x3e3a523c3fb0ffe 0x15cc0c14f8f84a6 0xf0c7e84fe78116 0x1ca47e2cfc50766) (w 0x2c2c17c80d09fa3 0x27c0d881b90396 0x3fa605d80d08397 0x5a27f5c71b1fc1)))) (q (q (q (w 0xd8c7e8405780ae 0x115c74689389fdb 0x44c08f88209fdf 0x3fce746897c9fe3) (w 0x3fd617d83070531 0xa626ebc1431bad 0x6e40d980a5031a 0x8647f64ff79616)) (q (w 0x3fe62f288a89fdb 0xa627fdc3bf1fc5 0x3f321f9c3f907e6 0xf346f14fcd831a) (w 0x30c663a8c309bc7 0x108c17b83030385 0x42c06f41c387d6 0x2f1427785ea81bf))) (q (q (w 0x2c863ff8b209ffb 0x335a7ffc5bb19ad 0x1aaa800c5e70bd2 0x8cc7a250038cfa) (w 0x34005800e9e8b 0x17a46b8400f800e 0x284c50786b504aa 0xac43804d7187fa)) (q (w 0x4ec1918c30a00b 0x401e265849a9863 0x219408c812b102d 0x402e1918f8ea013) (w 0x40362f385e91e51 0x38c2807c5250d59 0x10c13e50118cda 0x4056746898ea027))))) (q (q (q (q (w 0x1a9a80bc32b1cd1 0x3f3a80cc675060e 0xe847914fcf8016 0x19c434c4f23803e) (w 0x406e1918e688ce3 0x407673486b91431 0xa6280fc2531f6d 0x28dc1435021872e)) (q (w 0xfb2811c23b0762 0x3afe75f842b0606 0x208272ac5731ca9 0x1d3a812c15702b2) (w 0x2c7a813c0f7020a 0x95c1414b1f885a 0x40ae39e8b2aa053 0x10927e6cc2d1f99))) (q (q (w 0x195c7d6502d993e 0x299c80e502f938e 0x40ce746898aa063 0x30b277ec2131df9) (w 0x8447e2503585ee 0x5640ab8948a06f 0x40ee3618906a073 0x3b5c315503d84aa)) (q (w 0x228c08088849daf 0x93c1db8e4ea07f 0x41061918a4706a2 0x395c821cec9121d) (w 0xfec74d50458d82 0x93c1fd8350a08f 0x15ec3685049876e 0x41364388034a097)))) (q (q (q (w 0x2e2434c504f8c3a 0x414e15587fea0a3 0x2b4a82ac35104fa 0x213c02a81fb1fde) (w 0x23fc0fe8dff02fa 0x41664648c8aa0af 0x158a822c0f12089 0x3d2c40289bb1fde)) (q (w 0x416e43489109fdf 0x4ec0a988ab1fde 0x2db482b505d9bf2 0x2c3a5b6c8ff1bfe) (w 0x3d2c0868807003a 0x22ac82d85a11fde 0x5746fc905d16da 0x664360890f01e2))) (q (q (w 0x286200ed045120a 0x158c483810d88ae 0x14ec8254b6d8d86 0x241c3078b6c9bff) (w 0x34fc40289bb0d86 0xb946f6874096db 0x5143a38b870f3a 0x207c29f8cf516da)) (q (w 0x201c4058a15137e 0x243448885a11a7e 0x11d4366871f0e2e 0x3dc08281f91bfe) (w 0x4114482801d10da 0x1b04555890f11f6 0x2fb47a89028803b 0x370474682370d02))))))) (q (q (q (q (q (q (w 0x417459086c3120e 0x3f7c82189051bf2 0x1b04555890f003a 0x23241278148803b) (w 0x249c81f8c7518ae 0x52619180f12082 0x2aae0cc83bf1709 0x322c080841b10dd)) (q (w 0x2b9c5c14b859122 0x8e45558b8515cf 0x5245bb8341172a 0x3bca0a4c0f10646) (w 0x37b647c8b858e46 0x1b0400e8149121e 0xfcc1db8f44803b 0xea4383414987f2))) (q (q (w 0xd446e787fe9bff 0x464095894904a6 0x3d1636083232082 0x4544648f8f1291) (w 0xc8c3608e57024a 0xd4412a8e229f1f 0x38c09a8c2707fa 0x388a7f7c3230a76)) (q (w 0x3e3c72b8fef2036 0x41246b74f459e8a 0x404c0ad4d6f8646 0x93c1a881490596) (w 0x46419e8323076e 0x8cc64541499fc6 0x52463e83b7173e 0x35be7a28d6f1cae)))) (q (q (q (w 0x3a761a78e9d07e5 0xcf4191816d20a9 0x4d474e815a82db 0x1ffa0b6c0e302da) (w 0xd440b68b9f0466 0x1b0c407416d8646 0x1b0c383889c9f1f 0x1b0c4c747078732)) (q (w 0x93c56f87071fdf 0x7472b816d04aa 0x1c1e29d8f451ade 0x9543838b911f1d) (w 0x395c071853b02da 0x4d20b6cf451ade 0x1c1e071800302aa 0x35bc29d8e5702da))) (q (q (w 0xd0456f83d482db 0xa1c249857a87ab 0x454764861d0da2 0x10c430d50138a76) (w 0x30641aa8253086e 0xa6415582b92026 0x31f41ea833d0712 0x3f8c1918401174a)) (q (w 0x5b67a28d6f02da 0x249a19ec23307c9 0xd021eac6c11ff6 0x522555c3231556) (w 0xcf43f341498242 0xd541db8253173e 0x4ac0a48ba518fa 0xc8c1ea8aab0232))))) (q (q (q (q (w 0x2d84727414982da 0x16ac60e8a751082 0x3f8a19eccf71342 0x307453a884116c2) (w 0x4947b089a10b56 0x14ec07187071292 0x1b0449388a3067a 0xcf6360892718ea)) (q (w 0x9541eac6c3123d 0x4d45c88e9d06a2 0x37d4071870702b6 0xcf4191853b1cae) (w 0x2e0c1f28d649557 0x2d861918dfd172a 0x2ff2573c32315cd 0x2b9c5c8813502de))) (q (q (w 0x14ec5558b6101c6 0x406c1ea4135867a 0x3e741198b9e9557 0xcf409a8aab15ce) (w 0x74191816d0292 0x4d638b89fa803b 0x41745b681f910d9 0x3b2438b89051222)) (q (w 0x1b0400e890f1de6 0xbc73641498276 0x3b240b781370af6 0x3bd20b6c0e30da2) (w 0x3d44142433d8e5a 0x27143858ef29557 0x243c1aa83572076 0x5260a486c1003a)))) (q (q (q (w 0x52249bc577126d 0x243c6f6801d207a 0xd5a00ec6c1003a 0xa0c1658c5301c6) (w 0x395c1308cfd04fe 0x3f8c56f824f0476 0x2e9a0a4c9a112ba 0x2d8635c8ae7846e)) (q (w 0x741b5835d121d 0x5444a4401d8d82 0x2eb42a2414d829a 0x1454290885296db) (w 0xa6458c83f6975b 0x17742e2885287ef 0x30660fd8ed097fb 0x1aaa67ec71b1461))) (q (q (w 0x7ac57d467f8cfe 0x1aae44288a3207e 0x21826b2c5e710a5 0x168c3554d6f81b2) (w 0x2e9c14c4ded9146 0xb2456f8e7f18c6 0x22c6fac283050e 0x8542104dfd8476)) (q (w 0x39fe76386169c9f 0x3a7609083b7068d 0x37d2768c7c71049 0xc47634df58476) (w 0x2552763c6190c2e 0x1c8c48f4ef58d86 0x3f9424986a29e8b 0x19447ad4ffb8c1e)))))) (q (q (q (q (q (w 0x16d42e2800c9eb7 0x1a6c26f8694a027 0x40a63bd8f14a037 0x40f62f385e910a5) (w 0x2b6a695cd2b02d1 0x1f6c240504188aa 0x32c62ba8cb0a087 0x10da822c2191f89)) (q (w 0x37d4705807f00e6 0x1872190c23b0642 0x214a824c659088a 0xc82825c5dd0bc2) (w 0x35fc4c0432186ea 0x416e3078ee2a0af 0x41762d985c31f69 0x27142758ff51555))) (q (q (w 0x954734901d0652 0x2aa446481849557 0x17b44f8808b0426 0x210437649f192ba) (w 0x407665085ab14ea 0x11ca7d9c1511f65 0x417e24e84a109c2 0x2182830c04f0fd1)) (q (w 0x1fc729506383ea 0x1b044648e2320cb 0xf6464387dea0cf 0xbcc28383530902) (w 0x2524430832b03c6 0x115c02a807f010a 0x1b0c4c68e8d1ca2 0x2c84834c2371cfa)))) (q (q (q (w 0x741d2895d20ce 0x1c942f288bf133a 0x3e9420450678d82 0xa1c11782dd0f06) (w 0xcdc0d282290032 0x295432987c70efa 0x16ac80e81d90fee 0x27c445181091942)) (q (w 0x22fc83384750116 0x741d282610bca 0x29563608725133a 0x3164027868117d9) (w 0x419e711901d9d1a 0x95462c870b06ad 0x419e8338e2320d7 0x41b611e844b0c39))) (q (q (w 0x1ea44d8c4571361 0x4ec71183331d1a 0x41be00e8107074a 0x3a3412a8e6d14cd) (w 0x41bc59082371c46 0x268452a888520ce 0x77c5ed4a558d82 0x179445f8a678286)) (q (w 0xda4442810720df 0x1b044d083a514aa 0x41348364a55803a 0x3b5a826c23d0896) (w 0x41c6307906d84aa 0x1fa252ac72114a9 0x394482f4aa99552 0x23240aa823d0896))))) (q (q (q (q (w 0x228a839c08b06d2 0x3bf607881091dfa 0x1fc83ac94d1c45 0x2d6444283691192) (w 0x1f5c648895ca0ef 0xa1c74880550116 0xc1c7e482370872 0xda46518b21131a)) (q (w 0x221483b8c918d82 0x268439f898316b2 0x2954200801d0d82 0x364e0fd8d928e7f) (w 0x208283bcb8f02c9 0xd44247832b209a 0x13c0b6870b1dae 0x183c12a8c5920d6))) (q (q (w 0x1b0c6d0897d1fe6 0x295400e832d0a76 0x5b639f8ee906d6 0x54c0aa90711175) (w 0x396440b4ff39bf2 0x21f40ab81590c1e 0x14fc21c8ff310ce 0x1b0c374883f145a)) (q (w 0x2d642d083a517e6 0x22740fe8be69cb3 0x140c1958d9b101e 0x40cc45d89551426) (w 0x39f46fc8e0308e2 0x210411b887d1436 0x1ba46d08b2120d6 0x16845ac8e590d86)))) (q (q (q (w 0xe9439f836b02da 0x41c47f7416d803a 0x263a238cb7f02aa 0x11c45f3c6c320d6) (w 0x11c639f836b02da 0x1b0c4c7860f0ea9 0x296450a85450872 0x41c09d81650ee6)) (q (w 0x11c444381f917ce 0x261439f801d06d6 0x249a0b6ca5502da 0x11c636089830e52) (w 0x11c439087231239 0x1cfe11e827c88e3 0x1262238c16d08e1 0x3f0c45144ed89da))) (q (q (w 0xd8c4d08399075a 0x95479a88c88eab 0x1d5445f4a5586c6 0x201c4208edd0dd2) (w 0x41c2a18a1514ea 0xca451b8a55110a 0x249c00e8e231e1e 0x1b044d085a102da)) (q (w 0xd8c730475588e2 0x1d54711825514ab 0x1d560b686c1124e 0x1a4a3a5c74b0ca9) (w 0x14242fc4be79b52 0x7b45584da983ee 0x106a558c7f90b46 0x2f546d2441ba0ca)))))))))) (q (q (q (q (q (q (w 0x2cb43278c250da2 0x41ac20d886f020e 0x98429d8be906d6 0x3d142d0872313fa) (w 0x17b43aa86c313fa 0x5b60b6801d08e2 0xda411e8e511c1d 0x221436088c900fe)) (q (w 0xda483a441b8d82 0x1abc28f845488e3 0x11c403f865b1f92 0xda4590853b060e) (w 0xe94834447188ea 0x22fc1b48b21003a 0x268423886c1133a 0x1b044c189270bca))) (q (q (w 0x38fc239447182da 0xda41838935129a 0x37dc7d247558116 0x26741798409066e) (w 0x1df40d280950eaa 0x21843fb87c70eb2 0x74c10e8ca10b56 0x3f9c77e88a31d86)) (q (w 0x11c44ae89f1127e 0x2c8414d85e5117e 0x98429d83690836 0x26841d2816d065a) (w 0x249c4428983003a 0x54c45f43378d82 0x741d286c117e6 0x1d1c7d244718b42)))) (q (q (q (w 0x1b0423889a08eab 0x1b0464889a088e3 0x16845fa493588e2 0x2c841488d7093e3) (w 0x27c445f8b2d86d2 0x221419b8471126a 0x1b044d0892702da 0xfe41ac4337803a)) (q (w 0x1b0c651898c88e3 0x2f562f288be926b 0x26841d2906f1305 0x1b044938337020e) (w 0x249c19b8b59003a 0xcde36089a1003a 0x28ac31190371145 0x2684442840104c2))) (q (q (w 0x150c50b85ee97d3 0x5b45f48336942f 0x18325f4c6c1003a 0x7744304bf38a3e) (w 0x16ac0ea8afa97eb 0xd8c5434c919146 0x16ac0338bbc950f 0x86411088a310c2)) (q (w 0x22fc0a18a8703a6 0x2a1e08386c10bca 0x3286188899b19bd 0x28d40b18f870901) (w 0x14146878097012a 0xeb40d281a300ce 0x80410588a310c2 0x1d643bd8ca103a6))))) (q (q (q (q (w 0x1fcc3ed87f70efa 0x41c2a18a15100e 0x7454389830b42 0x11e42f840958d82) (w 0x50c0f089db177a 0x26ec4038095117e 0x16842a187ed142a 0x41c3608a871306)) (q (w 0x1c4c2134095803a 0x41c648867d185a 0x228a04bc1430622 0x25c0e982191d76) (w 0x403c2f288bf0286 0x17c204bc311020e 0x146c35740c38186 0x4ec59082b9207a))) (q (q (w 0xd8c21180c302c6 0x228c43083ad1512 0x32840e982010416 0x1df43ac877b07e2) (w 0x150c50a88070fee 0x25c4c185a1020e 0x346a061c3111342 0x2ef42f8845700aa)) (q (w 0x22fc0a181e113b6 0x28544dd88070186 0x15f42d085430fda 0x2544ae80971306) (w 0x1b044d0816d0a76 0x2fa4083815d066e 0xd8c8224095803a 0x30e2ee8852812f)))) (q (q (q (w 0x50c0838fed1921 0x1b042f288bf1342 0x58e00e8be9066e 0xc3c105899b084d) (w 0x36a445f886107e2 0x28543ac88071dba 0x260c2d085430fee 0x41c04a899d02c6)) (q (w 0x5b400e833717d2 0x59204ac6c11342 0x2d2c3fb416383be 0xcde5c789b88347) (w 0x379a23cc14317b5 0x3bca2bec77314b2 0x6c204ac09502da 0xff4326499b831e))) (q (q (w 0x221c1c086cc946b 0x2d320b6c16d150f 0x8647e84a89a06a 0x844616842a9697) (w 0xca461489c4977b 0x388a5f4c7ff06a2 0x1b0404588c91ca6 0x164c57e8d9c9853)) (q (w 0x218437f88bf0a12 0x10e418282ab1426 0x185c30e82870d72 0x1b545908665046e) (w 0x260c4ce8afd9852 0x22c505871b0e32 0x221404a86e120ce 0x2f406c4c298d82)))))) (q (q (q (w 0x22141b48c289923 0x3c8c5ba4c298d82 0x5aa650c1070666 0x1c6c4c14cdf83d6) (w 0x2d0a687c6c1012a 0xc0c51b8fcd052a 0xfa4100842114da 0x26c4746429586c6)) (q (w 0x7e40b28e230ee2 0x1b8450589b1820e 0x25640098b749a37 0x201c0b585f7197e) (w 0x1fdc50a877b0eb2 0x4e0838f27128e 0x185434086631ac9 0x10e4711860f18b2))) (q (w 0x1c644ce80130a8a 0x50c45f810703f2 0xf1c14a40139a36 0x50c45f8013124e) (w 0x2ac44518d1b0276 0x25400e8c291a1e 0x2958d82 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(9,2865990164976004957105423467228965206866960409),(14,6235476935654773530676),(20,66800826099900788803485832),(41,59847953106111429574983815),(43,10330320810210796642311),(74,9297920179767735935061),(75,1153045212618367133),(76,589413590835612635616317265528719797256196),(77,15089778950056423038980),(84,4462669916623847844076646281920645),(87,15436669062),(97,1117016416472105080),(111,25691629156803867679301638),(112,1878015339741216787),(119,7748348669620493910163),(134,127008760995911),(136,10330559509787811454981),(139,117111478493331),(152,959366238378991749),(154,139104932823228),(163,1135026966690889852),(164,74960190033170583555866696),(165,25994340227052891329839108),(166,9150301217023463555192),(175,207994783005536658841307095046),(177,10330469432297236119572),(182,5111783765341476214898710633160728),(186,548888),(202,119858781192347),(209,1535745066797269000),(211,42705668561398279321059273873145528455),(214,9335178533710866424028),(225,633900865099130605420015788184),(226,8117414156583860076684),(227,8117283551094752051340),(229,344402312521997222101737868195732145635461),(257,68010120971497080356036754),(260,8302007711854551572616),(274,237502900961340),(275,169880721203220),(279,1315075283132653572),(280,1315079681447600132),(287,828761848849604741),(294,17614096576439003086086871210206224390),(296,1040433780048076967),(314,1035925232752582793),(327,1806001728584532012),(330,77682634256467102534393941),(332,12483674284),(339,1585320401255964704),(342,1153060605445644453),(349,8744747577974843482260),(351,970634455147771775115824529414),(372,1248986025796747394734326425294449235749904430),(389,132504104681649),(399,1080969475564830864),(400,1139543209023971481),(411,1265558228562255897),(414,9335178538108174434461),(441,140754200043701),(444,1878047777884643353),(455,141303956168930),(456,1121527164602957921),(457,124258908332187),(458,16711876761),(472,106115422920873),(475,103915996954781),(485,139104395632813),(489,1135012671898681519),(490,126456722808896),(491,1135011022027219100),(498,12953575596),(502,106115691282591),(503,9445602261634255282336),(505,12819202207),(507,6936791018916401111197),(519,139101174431904),(521,141304224751680),(522,136905171460322),(525,1116985626454581272),(536,108311694327940),(537,109411205955716),(538,116008275722372),(539,124804368744580),(541,2150158273491421285300415744196626),(543,1459208065542299652),(544,1459212463857246212),(545,39881383643390443131807643919503704200),(554,954875284611965060),(562,12027736550504854511622),(567,11806479192864883712025),(568,801736952080752790),(569,126457663250566),(572,26296350424615404213313556),(593,15053020595190753755202),(595,112709740839044),(597,65289853441461269392728214),(598,113809252466820),(600,1445708812874547232),(601,120406322233476),(602,1040435979876663446),(605,193520556679200),(606,1711436584052203597),(630,65289669037080275546398856),(645,2271892346101135253292025345753104),(668,119860996235410),(672,12544222866020157857817),(676,3579060201952221798408),(702,1265558228897800221),(707,235851418918938),(726,168797668211071234015058216751266124759044),(727,168797668150216573936684183442075429158916),(746,1135030266232471708),(749,3088737),(762,279807698175895011507852148768),(785,68725181423645),(786,131404995559591),(803,3579082717203525926944),(804,19647258394216945212882952),(805,257511175429753319072771342344),(806,1121500772766572697),(810,1639371844329504812),(821,1135039063399170220),(824,111225344837137533896097839),(825,1648378493358686254),(828,132506655146159),(831,77380144848943670346776751),(836,1080995317645164718),(838,31133418915280303409061913),(849,77682782190773638266167432),(852,1085498366040055973),(853,614065413200864267834006970390),(873,1153058408100339896),(886,14020088505352482988085),(898,136901614051380),(899,954848893044170887),(927,6789194545579405934725),(928,22972247214609227875139588),(929,1751936540138848260),(930,1769950938648330244),(931,1787965337157812228),(932,8338491321853378076692),(933,33853944816841031409844268),(934,1823994134176776196),(935,1842008532686258180),(936,959366236768223379),(937,37782510770015835745624072),(938,2150098845719631791801134055735300),(939,1585335794820947993),(940,3547445),(941,34155733464316878291992598),(944,7785431306752970793092),(945,3481873),(946,3547409),(947,1769972931565568044),(949,725166955476254736),(950,57429843203460139597349006),(951,983009019136208714960300400665),(954,3449113),(956,3514649),(957,3547417),(958,3547421),(959,3383583),(961,3252517),(963,11363487112520941248532),(964,1787985130246430726),(966,9445723863218750619712),(968,2892073),(969,3481897),(971,3547433),(972,14352044320389790793794),(973,1153060607593250995),(974,1783483730447679532),(975,14942340130748496445506),(976,1819512527466643500),(977,1842030525603495980),(978,3252549),(981,229252201357332),(982,15839297573),(983,1139547609419489433),(985,103366442524845),(986,3350845),(987,1801474489457164318),(988,3350847),(989,4612122914324513988628),(995,3547457),(996,7969862722541807911060),(998,80273342496875),(999,756685010740740136),(1002,103669558433004410817028104),(1004,4169450589554852831249),(1005,3481929),(1006,113260906135695),(1008,900800198816596040),(1009,14610298737421724516418),(1010,954843394345042004),(1011,864771401797632064),(1012,1134987379439861884),(1013,106115490029716),(1015,12580972226334580670496),(1016,102770058879453133520707604),(1018,382843355748802580),(1020,1531277205324603421),(1022,1080944183911415920),(1023,1564844),(1024,119688268305299409180672066),(1025,80273342496854),(1030,1589806406616612896),(1031,1035908187637710950),(1033,117108659953811),(1035,684627416702812184),(1036,1652879341253935148),(1039,3481969),(1040,1008886589873487968),(1043,810728206269186100),(1045,28253823080),(1046,77378373754333815083688096),(1050,657604719426961424),(1051,940899719710343969995888762940),(1053,810742502202318997),(1054,1134992872366907445),(1058,1085491219550249096),(1060,106115691421877),(1065,1117012568181407864),(1066,900799093062967305),(1076,16980582569),(1080,138554573168781),(1081,108312164229252),(1088,169337474686996),(1093,954875284611965093),(1097,3136239255646682480669),(1103,62870046267194771252543621),(1107,1892527),(1111,1139543211977179324),(1112,711649014467035166),(1121,20737630312),(1122,136901949825159),(1123,186922681524277),(1124,1116976830361927800),(1125,16980123821),(1126,139104396042430),(1127,815235655193903188),(1128,9445872495206566863053),(1129,8301958157414907936913),(1130,139104932700348),(1131,139104932864213),(1132,1153048511153373359),(1133,1085491218207908000),(1137,1153054011731747021),(1144,99135754491495030840434713),(1150,15101165703),(1157,11806425149670295044137),(1161,16980517084),(1162,828761848581095571),(1169,1010265462141191375150966652960),(1174,101167016542358),(1175,382842804113686548),(1176,4464580475937247166496),(1178,1117025210081411159),(1179,75263048690883548272599190),(1180,8486403092793753395252),(1182,6789217068525546537093),(1183,68009493773195773224362134),(1184,9187437930889862357145),(1186,810733703222796349),(1188,1116972980930379896),(1190,1085494516138713224),(1196,15089828501747556081668),(1203,89464347812963213304201221),(1210,1585388571379499040),(1215,1711436585125765173),(1220,104465752727702),(1225,113263121064087),(1227,96718677692073663508422681),(1229,66499000473372251483439244),(1233,5132068674705623946038599567777845),(1234,15975348768584749072392),(1235,2892057),(1236,154487894016032),(1237,104465954152598),(1238,6936804533563372576901),(1239,8302025743848535761056),(1240,5030456034758553965637123182895126),(1241,154487222747158),(1242,3210048738393241862152),(1243,108313439240333),(1244,1387155418501259289),(1245,3383639),(1246,180875501813782),(1247,3416445),(1248,37783101264009320020279328),(1249,563009333559525408),(1250,130857387319462),(1251,1153060609606951132),(1252,1153060609002799323),(1253,544759509646406076895413289100),(1254,279796513545776008663348224020),(1255,140754468831452),(1256,6936791021115222950025),(1257,7969952822025367224453),(1258,7969952822025367494789),(1259,37783101322573159686963280),(1260,1387141674135953433),(1261,1540278906014392345),(1262,833250051756654632),(1263,139104932954332),(1264,8707854093673298853940),(1265,1157564209166024768),(1266,1157562001754161216),(1267,8006697641899207491636),(1268,8006751685094735937600),(1269,977365239832674376),(1270,977347095474798616),(1271,1121515614495309896),(1272,4612122914324849532959),(1273,977347096280104984),(1274,139102986444988),(1275,9150310206077084893214),(1276,1535763211088166944),(1277,140754468700348),(1278,141303955292224),(1279,194069641347094),(1280,833265447134494760),(1281,1139534415548293293),(1282,16980582616),(1283,3121461),(1284,977365238222078024),(1285,141295566651456),(1286,1153058959735447742),(1287,101166211129494),(1288,720663361889681550),(1289,101167016435862),(1290,3416405),(1291,436899747094724628),(1292,127008761233577),(1293,3514721),(1294,2892097),(1295,176478126473248),(1296,29319402897474615681351712),(1297,176475643224084),(1298,1873550777474744352),(1299,19647258394216945212899348),(1300,154484940767252),(1301,833231906056503320),(1302,3449173),(1303,833250051756556328),(1304,140754468831420),(1305,139103322210492),(1306,136901144338585),(1307,106115355779241),(1308,8006697660043565269044),(1309,8117540287063462060180),(1310,1153060609002799292),(1311,262470492037476332793191841836),(1312,828760199313670279),(1313,959370087072440467),(1314,66497856775239681491239059),(1315,7047484998005629886612),(1316,8892199939422968602777),(1317,1139534413736378513),(1318,9445872513898734067869),(1319,9445872497403912134830),(1320,65287861030954679141466247),(1321,9335025395928627650708),(1322,106114214838422),(1323,105015844151461),(1324,3416373),(1325,9445872508949925167261),(1326,53199193175658590463164552),(1327,1535760461839237140),(1328,382843355278901268),(1329,977365239832690760),(1330,29319845709414272392757277),(1331,26296534923592883572514836),(1332,130857387475113),(1333,139100368904345),(1334,855785096015585430),(1335,1387177408666705956),(1336,2398346974700163596320),(1337,990909029164671124),(1338,3514709),(1339,382843355748802585),(1340,16980582584),(1341,725163659089330240),(1342,1153060607593250925),(1343,4464580475937112850464),(1344,116010826121366),(1345,139103322153148),(1346,9445872513899069612189),(1347,9445868009745927864344),(1348,77378373749830215053598877),(1349,563000534983155732),(1350,563003283292266521),(1351,4612100382582011887636),(1352,1711436584387575837),(1353,7969952819276588228756),(1354,972894631594893460),(1355,124258841370820),(1356,15168315597),(1357,8855455092055700259016),(1358,136901613223960),(1359,9482765988852080984242),(1360,1157562007659642944),(1361,3121473),(1362,123708011421849),(1363,209460992057380),(1364,41875063323312256233845407101609885820),(1365,8892371085005438656662),(1366,124259512238227),(1367,2398346974700163563540),(1369,124259109773476),(1370,990910679572783237),(1371,1535796198920331296),(1372,8117540287059636330629),(1373,563000534983155748),(1374,1017930627264094341),(1375,16711876789),(1376,69823731201487537983512728),(1377,89464347903039054343880729),(1378,13423403142),(1379,4868332964281059952614886513688712),(1380,711652310518341665),(1381,4462669911486872350414054800654482),(1382,3449161),(1383,31435650392705809278074888),(1384,257520848017045989606123896840),(1385,31435650338658765257310216),(1386,900803498021822473),(1387,15167496261),(1388,262470492258846274375257702404),(1389,1135039062660972740),(1390,76171182140342292813521032),(1391,139100905971886),(1392,3449129),(1393,3023145),(1394,959382182504931349),(1395,139103388934313),(1396,208923115102268),(1397,229256563753020),(1398,194072191664188),(1399,4612122918174146920480),(1400,9298240001319292731525),(1401,5111763974927156791759565879345288),(1402,11990861078954968186946),(1403,101167217803412),(1404,62870636653085369849487502),(1405,3394583733124747935764),(1406,23112760206317118867808968313081228029041142571073),(1407,3579082728199984545824),(1408,6789194545579271790725),(1409,139103389196484),(1410,139103389196452),(1411,62871706505693199774892168),(1412,846777897163571373),(1413,139100905914525),(1414,1139540463197888669),(1415,229254349103172),(1416,828761847910023316),(1417,19647332181193240051105812),(1418,15167168549),(1419,137454121795771),(1420,16845750444),(1421,37782916796576829731733536),(1422,176480005619772),(1423,32039854985043498058162180),(1424,101166613864598),(1425,16711950517),(1426,9187334316209507565592),(1427,15168208933),(1428,3579082717203660242976),(1429,9445818439364708139165),(1430,9445813922569263456406),(1431,563003285909766176),(1432,12987016787981905764384),(1433,77380144857956366622785709),(1434,4612122918173140230176),(1435,1153054011731607725),(1436,188572754477088),(1437,228704928792608),(1438,4612172442924828983328),(1439,37782916796561984512720921),(1440,1711436585461358637),(1441,1126004373065261210),(1442,3514697),(1443,1062960026334036105),(1444,972894631460675720),(1445,1013416031379857565),(1446,9445602261634255151261),(1447,1585329197751197713),(1448,176477790969876),(1449,810733700538114069),(1450,89464679944432381115809817),(1451,563000535318700052),(1452,4612122914324849532953),(1453,17181909185),(1454,9445602263833815408807),(1455,17181909173),(1456,139100234817705),(1457,209463139803204),(1458,1711436584052170821),(1459,277331515939624790701357154348),(1460,132506654761126),(1461,103366442524836),(1462,3136252751050656874504),(1463,99136086609449551411879944),(1464,99136086609449551411879961),(1465,66497856896837421320347788),(1467,136901345706132),(1468,279803768724151307705702940680),(1469,229254349103124),(1470,436899747094331412),(1471,16711753881),(1472,1040441476293132328),(1473,106115557138606),(1474,16711688361),(1475,4612194975767178092576),(1476,3023201),(1477,279807093712985204193264795680),(1478,141303955292272),(1479,2531609),(1480,136901815607429),(1481,7379454324941129851014),(1482,828761849185280148),(1483,1481701871268839432),(1484,279803768023161506162335227924),(1485,53198639737304833378582664),(1486,66497856775238581375606917),(1487,136901815607460),(1488,756683907134595081),(1489,16980582593),(1490,136901949825174),(1491,139103388934308),(1492,1531348129126457364),(1493,864776896871931929),(1494,9150598490336890331256),(1495,1711436583582441549),(1496,1531277205324406804),(1497,2433305),(1498,1135044007711178816),(1499,136901546704960),(1500,4612100385331260817440),(1501,9150490359409638965264),(1502,77378373727307819205763225),(1503,120409408667678),(1504,27808430090397065503047700),(1505,136901613502528),(1506,140754468847806),(1507,9335174030111373131952),(1508,3579051200252001648669),(1509,136903493492920),(1510,154485410668564),(1511,124259109470341),(1512,1445673074249875464),(1513,11843025890646184722440),(1514,136354542321694),(1515,10330415389651463372805),(1516,309519165960682786821769601049),(1517,2213847997219260776468),(1518,5571186955377132642324),(1519,3579060207452397240342),(1520,7379409246058533036055),(1521,990910679573217481),(1522,137454121820307),(1523,111229698309275175898185797),(1524,127005942448294),(1525,1589852584225742856),(1526,113263121064070),(1527,136904298799288),(1528,3394583752918306299924),(1529,77380144799410672119685280),(1530,9150233644879191466009),(1531,4612122918172804505629),(1532,136903493230745),(1533,16711852185),(1534,9150598491985956544632),(1535,7674552683927042113669),(1536,9298023808193998979227),(1537,9187383865151929393300),(1538,34155733455309677896400925),(1539,29319845686888028388589600),(1540,11806208974137992675345),(1541,7084252354570109820981),(1542,105565934583838),(1543,7969822190145564254344),(1544,828761849185075333),(1545,124258572861613),(1546,990910679572709445),(1547,13614165527149926465544),(1548,12986944727637813633041),(1549,77378373754333815486283921),(1550,1531292598487195668),(1551,9445602263833815285905),(1552,62870599741582824055120008),(1553,1153058408905744568),(1554,15503769766),(1555,86871620378757),(1557,5192891141994123632034088530215056),(1558,106115557081245),(1559,129757540024389),(1560,6789217018490720034839),(1561,562996686692261913),(1562,109413756452999),(1563,66497856833789775383339156),(1564,15973802159),(1565,8486452634594114191494),(1566,7969822193993922060423),(1567,11363757328497979400212),(1568,9445602261634255159453),(1569,77379554481080115515695264),(1570,77380587521266241387438240),(1571,77380144655277889709932703),(1572,69520245219349387025907865),(1573,65289410679057909577621637),(1574,1071983720074371111),(1575,7969822190145161576581),(1576,9445602263833815277713),(1577,74960817064825511073480744),(1578,75564874335441879278280861),(1579,106115221569702),(1580,15973802153),(1581,1153060609606951100),(1582,127008760733831),(1583,7969952822025031950489),(1584,140753462124734),(1585,1022420481855627428),(1586,99136086640974748669059080),(1587,1022418282630906004),(1588,1010193228122421061515146305602),(1589,1017921279804940452),(1590,99135754491495030840434705),(1591,9445872506202152796324),(1592,9445602261634389500064),(1593,16912449657),(1594,12953493654),(1595,5030552625516973389041000359534712),(1596,131403989008559),(1597,1153060605512843445),(1598,101167217893526),(1599,9335183005970720981142),(1600,1080943079768596521),(1601,1017928977191755954),(1602,139101174407337),(1603,15975173135897138167840),(1604,9445602261634188050582),(1605,101167217868950),(1606,8855301943827497287845),(1607,12148007065),(1608,62871780364728738858016904),(1609,132506654875825),(1610,1121520016770474168),(1611,455615738149967364520397602951),(1612,954848893111279751),(1613,981897982156251301),(1614,8855337958878606925848),(1615,139101174472878),(1616,51177002013391246594504169009017143302),(1617,16175128745),(1618,9445872508950126370961),(1619,16175128774),(1620,7969822190145564254356),(1621,4464580475937247068192),(1622,9298059818841827450941),(1623,1080973869852729385),(1624,1121520015226871961),(1625,279807093712985176152765308945),(1626,9445872506201682968733),(1627,633901773896640259143288258580),(1628,99136086640987943144554504),(1629,3579051193653321211912),(1630,106115355779217),(1631,123314603042287727034376258),(1632,10330320812410021150725),(1633,139104932995253),(1634,11806425149670160670752),(1635,1657386792460812336),(1636,1153060606586691772),(1637,3023129),(1638,9150454357554480742416),(1639,106115490029732),(1640,65289669037080275546341511),(1641,140754200232117),(1642,77380587624847383616520312),(1643,981897982156210240),(1644,62870636594536924620849285),(1645,98967322140813),(1646,186931808477204),(1647,10330469431197724475400),(1648,539803519761609985081052635269),(1649,53199119357155448965939336),(1650,12987016787981905797152),(1651,12101951378659562012680),(1652,10330505466592283009046),(1653,869283249304879120),(1654,12987070831176964505632),(1655,869298094524989600),(1656,103366241058964),(1657,114859759342597481028755488),(1658,1711436584052072507),(1659,139101174407316),(1660,18858582120),(1661,1153054011261845680),(1662,139104060448956),(1663,139101174407332),(1664,1153060609605869661),(1665,954875284611965065),(1666,99135754568059523376398344),(1667,17614238560735380151456110419145769004),(1668,108312969494662),(1669,10330505466592283009044),(1670,11806479192865621934111),(1672,257506036793989633953746812936),(1673,66525352976425),(1674,77379554481080115246923921),(1675,65893578449967793822720146),(1676,72845418376549429549342860),(1678,1589788262325731336),(1679,14905446628855839596585),(1680,119860593524822),(1681,31435650338658765123092488),(1682,413503407590982971325019324424),(1683,19647332235236435579551764),(1684,9335169515514481582200),(1685,257515709381282286892631638024),(1686,117110941851805),(1687,9150670547930928717944),(1688,995412079304810661),(1689,1153060608666992827),(1690,8707881137816957681861),(1691,119989023840511190087385094),(1692,139104932954300),(1693,1337586683192983560),(1694,8855446076609772716231),(1695,1585335794821406752),(1696,1585335794821242909),(1697,154487893917728),(1698,3579028655863706583048),(1699,959366236432547868),(1700,1080983771162443888),(1701,846779546430898324),(1702,7969952822025031950483),(1703,235851754471456),(1704,66498484090639526938181777),(1705,1153058959735111855),(1706,1153060609002741965),(1707,72845455265533977341075596),(1708,1153058959734988959),(1709,7859141737249454276765),(1710,16712081624),(1711,972891882211311687),(1712,1585320400450560032),(1713,11806208974138261053457),(1715,1711436585125814325),(1716,13423403159),(1717,1585329197751697481),(1718,515044718053547161499015979150),(1719,614081130122143145027645145104),(1721,1139547610023657656),(1722,136904298922168),(1723,139104932864153),(1724,9335065929974743072916),(1725,136904700715105),(1726,1153054009718317232),(1727,136904298659993),(1728,136903694753976),(1729,7969822200040766210183),(1730,207264452050976),(1731,1153060607593250989),(1732,4612122914324044054557),(1733,139104194404542),(1734,65288783476248604302254213),(1735,1139547609419489464),(1736,436895895246839828),(1737,34156139369260889183625233),(1738,7969822190145161560199),(1739,882806694182461588),(1740,8855193826645483528232),(1741,3579051200252807127069),(1742,1585320400517603359),(1743,15839584420),(1744,16712081592),(1745,55616491367525793297211525),(1746,15839584452),(1747,15503753325),(1748,12987016787981905371153),(1749,52896666541324006669254792),(1750,959367887847833733),(1751,1013430876733251732),(1752,1121517267790143636),(1753,15503769735),(1754,139104932995256),(1755,1540287703248609302),(1756,8486358059002610696360),(1757,732917934022454233872657055752),(1758,9445602261633114284177),(1759,139102516682909),(1760,136905171460193),(1761,77380587377136758519431341),(1762,828761849185149061),(1763,1013430876733325513),(1764,9445872506202488479932),(1765,9445818463006959935664),(1766,59243416400319521383055493),(1767,101167217877149),(1768,137454457340082),(1769,990910679573217413),(1770,12986944727638283100185),(1771,10330568523584068886553),(1772,10330613566177009647636),(1773,97867676246166),(1774,8117540287063193264261),(1775,1071983720075485385),(1776,127008761307337),(1777,9334881263145614286996),(1778,140754468872412),(1779,1387155418836803613),(1780,9335178530960543547549),(1781,1067452079008948356),(1782,614065413200864270582786039830),(1783,1040455772629680294),(1784,9445872513898734166173),(1785,139102986444957),(1786,1139511872942579848),(1788,136902687924377),(1789,1950094376806252576),(1790,9334957825989352431769),(1791,562996687027806228),(1792,972894631594926228),(1793,1585320401322909727),(1794,11806208975237504303121),(1795,8302007727800557535380),(1796,5192923329040308983046495899197572),(1797,139104396001444),(1798,8744680027829260558468),(1799,136354877866071),(1800,1062973769558466741),(1801,10330505461644010897425),(1802,169334790389813),(1803,1387144422915022868),(1804,8892303534860459868296),(1805,8523368650087397916807),(1806,990910679572709523),(1807,1153060609002537147),(1808,77380144857966262831538351),(1809,16644882519),(1810,972894630990479507),(1811,15503753380),(1812,972894631460675782),(1813,1153060608667254995),(1814,139103389237426),(1815,1153058408301502617),(1816,111225344864159680946511889),(1817,1135039063399170237),(1818,2695489),(1819,111225344864159681416273961),(1820,15435751491),(1821,72845344589573134576918664),(1822,16711688376),(1823,1153054009651175600),(1824,1153054011597381808),(1825,9445818463005751771311),(1826,11806353092076257116189),(1827,15839420612),(1828,132506319429828),(1829,1017921280006226052),(1830,950367285595668612),(1831,58337681405931764137042065),(1832,1040432680335081608),(1834,8301940157860208124039),(1835,12148088980),(1837,116009618104470),(1838,139104932790456),(1839,1153058408100200601),(1841,9335065929974743187652),(1842,139104060448988),(1843,139104060448981),(1844,1040432680939102358),(1845,7969880750134456926341),(1846,7416419872882549883013),(1847,136903694753945),(1848,1387190607235522613),(1849,139104932765849),(1850,139104396042399),(1851,65289853509024612403519621),(1852,981901280825409620),(1853,7822126636516986896468),(1854,828755251175825543),(1855,8338883194402104443012),(1856,8818579613908676976836),(1857,436895896656142365),(1858,140754200305877),(1859,1062973768954380456),(1860,8707881120222623891621),(1861,9335174030110164943016),(1862,15503769769),(1863,1121513417351659677),(1864,1878069770600489028),(1865,206716307120201),(1866,981897982155882520),(1867,1013429776953188487),(1868,140754468847788),(1869,9445872513898734149806),(1870,6789217066326187810969),(1871,1711436584387518493),(1872,5030592242923071677556607587352721),(1873,779215655408902277),(1874,9445863475360981967008),(1875,9887945740058838016004),(1876,136905372639433),(1877,15839035461),(1878,563003284097597469),(1879,188029843726358),(1880,4464580457792821968916),(1881,72846082459332233862955144),(1882,279796514172965307169472978964),(1883,10330361346455935025169),(1884,140754200305865),(1885,37782067953580825005703188),(1886,139103388999853),(1887,633883637721715633571730022553),(1888,117112149975204),(1889,954862087519248519),(1890,61151627840759837748313717404443615249),(1891,1017930077441392789),(1892,16711950520),(1893,16711688373),(1894,12987070831176628568093),(1895,1531292599292960788),(1896,3023169),(1897,10330307299411780313096),(1898,959382182840967316),(1899,1040455772159656070),(1900,229256563695693),(1901,990909030104375444),(1902,1585320401322631193),(1903,16711876801),(1904,136903493492929),(1905,136905372786914),(1906,104466155503782),(1907,15503532103),(1908,16711876777),(1909,105559559241758),(1910,1139548160853287132),(1911,12987016787981436035104),(1912,139105000104124),(1913,17181909161),(1914,126457259679816),(1915,1062976520485282005),(1916,1130524467044843668),(1917,9445872513898264363165),(1919,9445746396616225054880),(1920,9224227824150619873437),(1921,16980492481),(1922,2040001),(1923,8523413684433733386406),(1924,12544348980005004877844),(1925,869287647956426902),(1926,13577312602188096593959),(1928,1153060609606779053),(1929,1022438075987951764),(1930,10330568530181138620424),(1931,1121515609998917656),(1932,9187559531922454118424),(1933,139104932995241),(1934,9150292209824074612856),(1935,1071983717256577174),(1936,12986944727638283100177),(1938,111225344864159682557190192),(1939,436899197338517524),(1940,1008926177124515936),(1941,8707881124070914588813),(1942,9335047910074916995096),(1943,77378373754336014173970577),(1944,1013429776617242648),(1945,633901773380077451713015414940),(1946,828759099802173573),(1947,1153060608667254963),(1948,7822122094977765023765),(1949,99517547618454),(1950,762591013689665894536580317190),(1951,477901076598062975933941399685),(1952,129755526832261),(1953,864795044384989340),(1954,1157562008867749952),(1955,1121500772364001430),(1956,99517748945029),(1957,12987070831176964382751),(1958,66498890031625530464845957),(1959,1022421581635739802),(1960,113263121064073),(1961,7969822190145161552008),(1962,8707818078075520057476),(1963,10330559516384411435016),(1964,1531292599292960836),(1965,2535581007852476998544656895000622),(1966,1126036812013772990),(1967,99135754595085519656919108),(1968,76472380379406792505098386),(1969,77379554481080115716956305),(1970,954875284611965077),(1971,55616491367525793297137797),(1972,9187491977934352736390),(1973,6789122482486937550984),(1974,15089914069593136472110),(1975,20771337592410081520240230993746149422),(1976,11806353092076257017881),(1977,55616823417928518548480145),(1978,1711436585126027349),(1979,89464347903039054343864345),(1980,96716463884617087231197205),(1981,89464347790445215033270289),(1982,1324114368560160774),(1983,111230030337156604477898832),(1984,89464680084053315413131272),(1985,57430876234641815261855886),(1986,111225344855152482161532945),(1988,123708480487454),(1989,8892344072204908544196),(1990,1013423179547475992),(1991,1035908187637710935),(1992,1711436585125814331),(1993,106114013405334),(1994,32040297616812779986280454),(1995,124807321796758),(1996,106114818711702),(1997,127008761233543),(1998,869295895099048086),(1999,1135008823070654488),(2000,99516943638678),(2001,1135039610537082982),(2002,14610298723676822274079),(2003,990890882390425652),(2004,16175128742),(2005,9297848146915528573052),(2006,16846258372),(2007,9335119953376042066052),(2008,111225344855152482161532969),(2009,9297875169613139968124),(2010,981897982156111924),(2011,855785095411523719),(2012,815237304728928284),(2013,1035947774888738918),(2014,127006546501801),(2015,8301904129064598577312),(2016,9445602263833815384224),(2018,9445602261633785397405),(2019,132506319167657),(2020,132504305901737),(2021,828756900778860697),(2023,981897982156013608),(2025,9445872482560236658848),(2026,14905446628856040955950),(2027,8264952076524132671509),(2028,1139543212916449461),(2029,139104395755684),(2030,8855247886883912065045),(2031,810733705034899477),(2032,1153060607593136285),(2033,12617949353),(2034,127006747828393),(2035,68009493773195772754575508),(2036,53199193144132843315757192),(2037,1139534415548235933),(2038,123708011520157),(2039,138553901154391),(2040,8264848494286016135264),(2042,132503634845865),(2043,626464157218668824716580651153),(2044,123706332741662),(2045,636377351706840182467937607849),(2046,9445872499604948762782),(2047,76472712479359561232523328),(2048,112163072237632),(2049,9445818463005818880175),(2050,9445872506202152607909),(2051,8744680039376146169992),(2052,6678405983748827086872),(2053,815244451555491975),(2054,123158993821792),(2056,111229993457177054635630609),(2057,1013431426018943123),(2058,1135015969090928742),(2059,1040432680334966931),(2060,9445818463007362359465),(2061,13577312604388730724400),(2062,127007016165527),(2063,855785095612850311),(2064,75564874335436931207626906),(2065,869295895300350088),(2066,1008893737839919200),(2067,15089819494548301324294),(2068,15975272216736261414920),(2069,8892344059559383662749),(2070,77380587377136758250913952),(2071,1153060609002799300),(2072,8523301086745326698628),(2075,9445602261633785372825),(2076,1116980128896811128),(2077,126455917502516),(2078,136353133355128),(2079,9150287705672744869909),(2080,76171182090807096301387908),(2081,15680200880999730036744),(2083,1153060609606779071),(2084,132504910110884),(2085,136354543009912),(2087,76171181955672715442585733),(2088,13023910283276955811888),(2089,12819341489),(2090,57128534180344007165771912),(2091,9187559513783263952992),(2092,74960190033172234769563768),(2093,16712081639),(2094,9335065932723052249140),(2095,8486475161939978813574),(2096,9298055312498387615868),(2097,9150233644881338966041),(2101,1157552110176641174),(2102,1040455772159680646),(2104,127007016165510),(2105,74961370714863295460991096),(2107,1391629878721429524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613595,get4 s2613595 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613595 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac62d985c310a5 0x260c4ae89f31889 0x1774334885296eb 0x2c842e389cf0bc2) (w 0xffc5e24c2986d2 0x171c7f543ff8d06 0x388c3408c58988b 0x1be42d985c310a6)) (q (w 0x106c36a8b210cca 0x1b0444283691306 0x343e1cc81b88837 0x106e04a82950835) (w 0x228c08482271bcd 0x382a113c5930b8e 0x2cb450982370d72 0x1cfa596c1531f96))) (q (q (w 0x93c46482cf00fe 0xf3c5858b211d32 0x16ec3ff8ffc8e7f 0x28c437e86651a37) (w 0x2cb436a873f1acb 0x1cfc74188a28e7f 0x741b48b2d117e 0x1b044428295012a)) (q (w 0x390a20dc41b0bda 0x1cfe1dd8b0b1fea 0x1cfc70f8ff51c81 0x198c81e473f8cae) (w 0x260a596c6d50df2 0x37de3608d718bca 0x1dcc5198a591101 0x39060a181df02ca)))) (q (q (q (w 0x41c2e38df7117e 0x260c04a801d0836 0x3eb437c4e438d82 0x592729c663088a) (w 0x37dc45f81430afa 0x41c72188a303d6 0x15f6360801d0836 0x41c596859316f9)) (q (w 0x50c4d84df783f2 0x26c46fb88be9363 0xa5404a86c10afa 0x70a2bec01d0836) (w 0x70e1b18fd30daa 0x388c0e188d9193d 0x2bea6fbc15d06c6 0x249a721c5a303da))) (q (q (w 0xa5420d857d1bee 0x1c5c14ac0950d82 0xe645944095812a 0x25477982948837) (w 0x58e0a181629bef 0x38272cc5e51175 0x11842d68ca10b0a 0x379c2a28563087a)) (q (w 0x1dc452c8a151376 0x58c4978afb0ee6 0x16b6083814303be 0x3cb2497cb0b0df9) (w 0x328658586fd0bd2 0x17da6acc6d51ab2 0x32825c4c6931712 0x3cb47294ca18daa))))) (q (q (q (q (w 0x39862f385e91d2a 0x1b3277ec5cf1ffd 0x293a04ac36b012a 0x1e441374f0f8596) (w 0x3c8e2bb86ca8f23 0x31b2632c06918c9 0x232c1f24f878a0a 0x3f0e1bf86cc9f5b)) (q (w 0x1c525b7c06916dd 0x29e27e6c6d509de 0x162466b4fd186da 0x3fae36a88d50dfa) (w 0x2d6e5ad8fd110dd 0x2d6a7f9c81f1e49 0x3ada5adc6e113fa 0x170c4454ff583ee))) (q (q (w 0x195c7458da50c2e 0x115c1248c249ffb 0x215652588549fff 0x307c21483b51979) (w 0x3ed2807c3e90416 0xfec7e650338b12 0x1e3462d8efd1616 0x40d636a86e1124a)) (q (w 0x3faa822c6630df1 0x370434086831616 0x419644883d5209b 0x133c3d650679c86) (w 0x198c37c9069996e 0x419c0a188ad2002 0x2e8c37089fd0daa 0x1fc2833cb5b020e)))) (q (q (q (w 0x247c52c8a150c1e 0x1ac0b386c30ee6 0x41c46f8eb9122e 0x24744f1809516b6) (w 0x3baa3f8cba320ce 0x2d6c83387f10286 0x2b7c3d947f19746 0x2d6c08090648f67)) (q (w 0x7846064eeb9746 0x164c77e8afb1f9a 0x1b547218891149a 0x1fc447c8b5b1dd6) (w 0x2b7c5194a4d9746 0x150c20a85930d06 0x1dcc48f8a150c1e 0x245c03581670d86))) (q (q (w 0x224408088df1d72 0x293436a891d150a 0x1fc447c809516b6 0xd8461840959746) (w 0x1fc447c8b5b012a 0x248204ac4131746 0x1a2204ac0951746 0x197c1f2441385aa)) (q (w 0x249482d891e8fe3 0x15dc48b863f0c72 0x27f436686cb1456 0x25436286e110de) (w 0x99419c4a2b9746 0x1dec3ac88df02d6 0x23e43fc87f71de6 0x4047f5839915be)))))) (q (q (q (q (q (w 0x2eac44886810d06 0x293604a904d1b82 0x150c5d582650345 0x23e40839035196e) (w 0x1e3466186570b26 0x3bcc46f8633124a 0x27f436a8a4d123e 0x2543708ba31456)) (q (w 0x1e365c781668347 0x18fc4928cc31ff9 0x28ae307891704c2 0x14ec5158ef311bd) (w 0x278c365891d0ae2 0xf545d180950346 0x15dc47240959746 0xac412341a390d6))) (q (q (w 0x23343f88a3093c7 0x28ae2c488528fe3 0x327c51889f509aa 0xf946c58fcd0d06) (w 0x1b044c688cb9196 0x2047b34a4d812a 0x303603a817c96b7 0x1b843608a0b1499)) (q (w 0x18547d78618949b 0x1b8450588ca9863 0x330e03a89489197 0x3bae22582450c31) (w 0x239270fce1f0615 0x28dc1424efd995e 0x327c3418d8a9ecf 0x1a0c3144d8b9f5a)))) (q (q (q (w 0x112c11e8e269f5f 0x3ccc26486ae9fd7 0x2932799c657147a 0xb3c61c4a4d8d86) (w 0x40d60a188be9ffb 0x1f82832c3e506a1 0x1f8600680070016 0x40625c7cb8f0671)) (q (w 0x9447d750198cbe 0x111458142518532 0x293436089269607 0x16ec37e4095812a) (w 0xc061808bc6949b 0x1a9e32f82ab0d4d 0x214a5e3c6751d32 0x6cc0dc818f0156))) (q (q (w 0x330e0408cc29f5f 0xa626efc6771bbd 0x7e45be4f019e02 0xb243565067820e) (w 0xa641f9835905aa 0x35641e78d1aa0df 0x1bdc65b81071fbe 0x346e33e8e988def)) (q (w 0x346a37bc6f70df1 0x28aa68dcb0b079e 0x197474c867b8cf6 0x1b5451886fd0cbe) (w 0xaa43574a2b8e32 0x124674386170922 0x174a6acc60f1b4a 0x346c11485892092))))) (q (q (q (q (w 0x15ec36a8a31196e 0xdb436586570a76 0x174e745872b0d9a 0x3ae47c4816313e5) (w 0x1b2c04a85d30bda 0x150c3fb877b0e56 0x21d22e9ce8b0b26 0x174c083887d1ab2)) (q (w 0x195c36686cb06da 0x356469a45d38e56 0x34d63078da50d96 0x174a248c4910c29) (w 0x3a2c69a903b0d86 0x174e32b853b0e56 0x195c5188bc71c45 0x2ac62f08ab0978f))) (q (q (w 0xaa430b4d599bca 0x174c5e350759d0e 0xdb42bd45d38e32 0x28ca5e3c6cd0d96) (w 0x332444550798b8e 0x316c35886150c2e 0x34a445c6570e56 0xb4013800709e2)) (q (w 0xc5c114861d08aa 0x1a943578cb70556 0x180c3038fdf1e86 0xdb42e185b30b8e) (w 0x195c04a8401178e 0x1bc439586cd0d96 0x11d4745853b1116 0x195c7458d352076)))) (q (q (q (w 0x1bc639585d30a76 0xac40198e091e65 0x3a1c30a861720ea 0x14ec71186570c1e) (w 0x1c642e984750de2 0x1cc41138de48ba7 0x254378890f0ba6 0x1bc61b686ce8ba7)) (q (w 0x1cc674c86831615 0x3a6265bc34b0c59 0xf3c3984de58d06 0x38263448bc48e63) (w 0x36c06982cd0631 0x41ee1f984b49e67 0x32a2607c36d181d 0x198c8344ca986da))) (q (q (w 0x17a46a44e539ca6 0x1cc437e4d498bce 0x2bec4c588a10b26 0x22f40a186c31c86) (w 0x220c0fc8e531a92 0x1b2c75c85771302 0x352604a895b0daa 0x1b5437e8399155d)) (q (w 0x7e48338593012a 0x2abe04a82ef012a 0x7cc5648e6110c9 0x21f2721c6cb0aee) (w 0x3a643418e618d86 0x3c444328b0b20d3 0x2df42c985a30dfa 0x1b5436585771c86))))))) (q (q (q (q (q (q (w 0x2abe6a48aaf012a 0x17b46a4c53b178d 0x220437e4aaf955e 0x1dcc57d8a590b26) (w 0x390e0b1814303be 0x394c75c900d1172 0x390a83ec0950daa 0x41f44a98f890daa)) (q (w 0x27cc3654e43812a 0x174c5578e431f13 0x19941f98f00955f 0x1c5c5574e438dfe) (w 0x19943ff8fcc955f 0x1b5437e86fb1e5a 0x2c2c1e790689e03 0x1b2c2bb8fdf1e02))) (q (q (w 0x359636a8d649e03 0x17b429d8f01178d 0x198c2e786f89e03 0x179c2f487e09e5b) (w 0x3e240838f00a0d3 0x2abe38b8aaf020e 0x3f3445485e71f9d 0x3c441cc87ff14ce)) (q (w 0x1c5c36a85930dfa 0x394c8338107012a 0x3ae40d188eb020e 0x239436a87170d96) (w 0x31a20d1c095155e 0x4442f985f712b2 0x1f143ba8a1b02ca 0x40cc37e48e58f82)))) (q (q (q (w 0xf641cc8fcd11aa 0x7e436a8f71081a 0x21b40fc88e5155f 0x23ec48486cb1472) (w 0x23742e9890d05de 0x2412472c0950346 0x23fc4728c699d72 0x16c0b448e58346)) (q (w 0x32fc2d789591e03 0x17cc2fb859509f2 0x1f143ba8a1b1dde 0x7e455781050f82) (w 0x1b843658a3910da 0x25417788fb1212 0x68c46e85d3121a 0x68c47f8c6911ca))) (q (q (w 0x1b0c4c541a38e2e 0x239623a8d488b5f 0x1ac6a24a398bda 0x7e45cc4aaf83f2) (w 0x58c1d18bcc9733 0x179462288bd1142 0x15d420a88830d06 0x31a604a86cb0c1e)) (q (w 0x3f746a4c5750d95 0x31a651c898118d2 0x7ac19bc33702d5 0x3627c4c06b0746) (w 0x29347944fdd842e 0x1b547968c451616 0x183c20a86830d02 0x2db458a8d10a067))))) (q (q (q (q (w 0x2194035814303be 0x2c56177863f1112 0x17742fd90451d29 0x15d42f28b151f12) (w 0x1054340903311ca 0x1b5404a86cb0c1e 0x3f7c2ba889a91cb 0x239408486cb2066)) (q (w 0x25f2472cc691472 0x1b0c45d4b158d86 0x17947308a6716db 0x1b5419e8399012a) (w 0x3962634cb151aee 0x21f444e83a314ce 0x3f347044f89812a 0x35dc3618f889c13))) (q (q (w 0x3e32634cc69162a 0xf3c79687ff1f9a 0x2c5408386d5067a 0x3e266348b151aee) (w 0x3e247ef8d771135 0x28e44728c690212 0x31141488de491cb 0x1b842d68ff898d3)) (q (w 0x16b604a88eb11de 0x23ac2d68d4910d5 0x3ec22d6c8e51472 0x96c23848e58c9e) (w 0x1ac0f5864888e3 0x19948028ba68c93 0x28e6158861a91df 0x16b26bbc2e51fa9)))) (q (q (q (w 0x1c1436645ad8e2e 0x17b438b86cb0af6 0x2fb27c4c4750a76 0x9243318c2511fa) (w 0x7ac82e89cd13c2 0x15d420a886d0d02 0x40cc365860f111e 0x1b847c489052076)) (q (w 0x25448682ef08ea 0x68c2d6871711ba 0x31a47ef4f8d8ba6 0x40ec38b8d490e2e) (w 0x16b47c68f89120a 0x3f820d1c1a30ba6 0x64c1cb45ad8b8e 0xa643ff88530652))) (q (q (w 0x352637f86650cc6 0x3e2636a8e532079 0x173c30b8c9b0c29 0x27e264dc6f30b76) (w 0x27e63fc83a303e6 0x1b544538b0b1a91 0x3e362e7903c9a93 0x3e246f08c9b1a91)) (q (w 0x27e4451895d0c1e 0x23d42e9899d05de 0x326e0d18095121e 0x1e261ee87891f49) (w 0x3e263078de11a91 0x22fc0f38b7d0b26 0x27e4451895d1936 0x23d42e9899d05de)))))) (q (q (q (q (q (w 0x326e0d18095121e 0x388a7eac6211c6d 0x30a64dc1a31936 0x25743078e531bc2) (w 0x326c4c1871b0daa 0x345264dc1a3121e 0x27cc45188610b8e 0x74c0ef81d903c6)) (q (w 0x388a68ac98312ba 0x1e2264dc1a31936 0x34a46a440398072 0x424451860f1bc2) (w 0x10323c4c1a3121e 0x394e0fd8a1f943e 0x388a7fcc22b0661 0x68c64d895d0f12))) (q (q (w 0x2e7608f8b9c8f13 0x3e345be81e7117d 0x40f445f4c9b8b26 0x3ec44118a1b1b3a) (w 0x1b5437f864f0cc6 0x40ce04a8c9b200b 0x174c4ce863f0a06 0x228c1cc878911ea)) (q (w 0x68c48780950746 0x411483c8982a08b 0x243c1cc83a31146 0x30ba822c1a3012a) (w 0x2fb400187f5048e 0x2f1431786f509d2 0x2c2c3ff868304b6 0x18fc23a9033079e)))) (q (q (q (w 0x228c3c485030c1e 0x174c4ce82ef13f2 0x68c04a890f11ea 0x1c6c63446f5a08a) (w 0x3a6c7e680c28feb 0x28cc37c8f430cc6 0x89c4fcc71b0daa 0x100437a89830fea)) (q (w 0x388c0d18095121e 0x163c0cb42278346 0x3b42c885388deb 0xca458b839701db) (w 0x260c28190048b23 0x1fd631f85e51f1a 0x102c134803904dd 0x367440887c70f2e))) (q (q (w 0x18fc177850303ce 0x1fd445f90791306 0x424451899d132a 0x2541d0832f0732) (w 0x243c3c488f50c3e 0x388c2e981a3044e 0x1b44a440398346 0x79c4068d9c985f)) (q (w 0x41e445f89830a06 0xc7a3fac2ef0fea 0x12c0bf82db041e 0x35a45f68f510af2) (w 0x2f1478384e90e36 0x2c2c3ff868304b6 0x183c3fa83cf0776 0x267447a84010a76))))) (q (q (q (q (w 0x22140788475012a 0xe408488a3020e 0x174c4878789044e 0xe60d18e0f0346) (w 0x39ea13ac2c904e9 0xc8c098431f8246 0x174e1918f488263 0x24da3c4c3691cf9)) (q (w 0x10b43a047f58702 0x1d061b79022885b 0xfda406c3691f95 0xdbc7df43f7876e) (w 0x31a610c902a926f 0x37a6b4c3631f89 0xdac83540df820e 0x37f61ba8dfc9cf7))) (q (q (w 0x319273ec37b206d 0xd8c7e94c658c7e 0x346e38c8d1a9e93 0x10ea7dfc5e52019) (w 0xd740a4443b885e 0x291e1ae8a468293 0x3d6a75fc2071d7d 0x1c740e14f5b8c86)) (q (w 0x69e0ff81a68387 0x308a126c4610499 0xd942074fc58e5a 0x3cfe10d8f3e9f97) (w 0x69a75fc37b1d7d 0x10bc12641a780da 0x10be5858e42849b 0x29e20e5c1ff0395)))) (q (q (q (w 0x68e0d18e4386c2 0x35ca7e9c72d1d71 0x18e44c550058ae2 0x21a40d1500d8c7e) (w 0x1b645738298a047 0x1872815c42f0d62 0x19c0b544938926 0xd9c802503383ea)) (q (w 0x299c59688bea00b 0x419c2c986fd0732 0x4c36a80952046 0x260c8118095132a) (w 0x3902009d023110a 0x34540a18afb0b26 0x25438d8d71117e 0x89c00985ed08ea))) (q (q (w 0x4e811890f110a 0x40aa533c6b506b1 0x366c45388a31f1a 0xff4466899d0a06) (w 0x8a42678fda965b 0x1c6451586f7207a 0x18c44ce86571226 0x243c36a8b2d131a)) (q (w 0x260c4ca80950afa 0x408c009895d044e 0x31144fc40138bca 0x26344d888a71306) (w 0x77c57d85930d86 0x100400988bf0286 0x243c4428095044e 0x2d845094013a046)))))))) (q (q (q (q (q (q (q (w 0x54c1138369101a 0x1cfc69446f78026 0x264a39fc9130e32 0x31647468aab09d6) (w 0x408c49a82269327 0x2540458afc926b 0x31643408d489363 0x26c44ae8631131a)) (q (w 0x3a0c5be88a30b26 0x79c1b48935133a 0x22fc48780131306 0x254113857d0dee) (w 0x2c8237bd023132a 0x1c6c6ac4935809e 0x3944057849e9557 0x3b0c11b89f90c12))) (q (q (w 0x3f9c5908c29127e 0x1c6c045857320e6 0x24d45f6460986d2 0x31647468ae70d02) (w 0x2574318898d0c1e 0xda4555899d0c12 0x4c2be86f70c13 0x408c4ca853b044e)) (q (w 0x357a009c0950802 0x342c47a422780aa 0xcfc1208c7e8def 0x2b7a49ac32318b6) (w 0x1b642c8493f9e76 0x3af456f83f30532 0x27e6191860f08e2 0x3f946fa8b051a05)))) (q (q (q (w 0x3a62555c60f0476 0xf2c38c8a2b1fb2 0xf2e8118013133a 0x4c29d89f91c45) (w 0x2c224fcc13b2046 0xd7c79d8c8b15be 0x27e445f8143110a 0x4ec00990230646)) (q (w 0xf7c14483ae93f3 0x165465f87b90f6a 0xe1c2f985f70b46 0x289c3e288111ee2) (w 0x7e40b287790ef6 0x323c2f288851306 0x251c4ca86e10376 0x2541778013065a))) (q (q (w 0x3e22144d0230796 0x408c7118ded1936 0x36444514387812a 0x2540f3838714d6) (w 0x27e414488bf0026 0xa26811895d11ea 0x28cc5018de515bd 0x408c35585931c46)) (q (w 0x1c6c36a8a85012a 0x90464543878026 0x174c63d88c9067e 0xc8c811838706be) (w 0xe1e4c1871b0026 0xa264fc90230512 0x408c00986e10291 0x1ecc64541498512))))) (q (q (q (q (w 0x2212144c35f1e76 0x408c2818289155e 0x5241e58013012a 0xab45b543af8276) (w 0x22141af8c8b18f6 0x179438d88bf0286 0x4c81183af1306 0x206433942ad8276)) (q (w 0xf7e2818aae875f 0x221414485d31191 0xf2c009809507be 0xab41c390230292) (w 0x352a144d02311ea 0x2e9c76382510772 0x18c44c6823b0c1e 0x52423a82890afa))) (q (q (w 0x408c4ca853b0796 0x942009c013012a 0x2aac4c64149864a 0x31c2144c4750c62) (w 0x3bfc06142ad8d72 0x260c38d8b751562 0xe1e7f590308187 0xf2e0f981f910c9)) (q (w 0x126a2bec0450935 0xa622cac16900aa 0x183c2c88673914e 0x14ec71186ab8ffe) (w 0x33c412083cd0daa 0x4c078903f079a 0x2e5482c47b38072 0x1ed61af83230ba6)))) (q (q (q (w 0x10523dcc07902fd 0x1ab240cc60f0d02 0x17ec2fe8e9b0596 0x1cb446686750d96) (w 0x68c3d942cb8daa 0xd04464893e8f67 0x3c41af83230ba6 0xe40d187b30026)) (q (w 0x68e39586ca8073 0x37d422580770861 0xe23d9cd97122a 0x243c083888506d2) (w 0x253248ad0230026 0x4c08388850116 0x243c4ae80392046 0x408c71189152046))) (q (q (w 0x22144d88982927f 0x267401c8013020e 0x24fc811890f2046 0x2456811895d122a) (w 0x24fe17582e50f45 0x24543d9835d0071 0xe400980f112ba 0x1cfc45147b3a046)) (q (w 0x408c01c80130212 0xc8439f903e922b 0xe40098915121e 0xeec3554321a046) (w 0x42445186d504a2 0x2b9c009853b121e 0x2674318898d0c1e 0xe414a87b30642)))))) (q (q (q (q (q (w 0xd121ddd023132a 0x280481f83cd0292 0x2b9c1dd82890476 0x2674318898d0c1e) (w 0x3c429d87b30642 0xe414a82610026 0x22120a4d023132a 0x10040a481070c12)) (q (w 0x4c01c8995052a 0x408c48780950a76 0x52601c835d012b 0xe400980f11bc5) (w 0x25721ddc149012a 0xc844ce82891bfa 0x2540a483bb207e 0xe4009853b052a))) (q (q (w 0x3bf2009d023132a 0x1bea01cccaf1b32 0x19d43ff865f0d4e 0x25636a8719119a) (w 0x52624284c708a9 0xd4a009c6c10025 0x3a246cf42898d72 0x40643ff43218c1e)) (q (w 0x2c821ddc719119a 0x177479843cd86d2 0x340038436890b 0x1ac437e46098016) (w 0x1a9e19482508cbf 0x9543ff83510d72 0x1cfe2b586ca8d57 0x254a3d9c06510c1)))) (q (q (q (w 0x24564ae894f1d0a 0x1a042338cb71f99 0x235437e85bb1cf2 0xcd24a6c6cd0daa) (w 0x5924d8c13f20ee 0x173444a49b39366 0x3f4c4b149f98dfa 0x41e44514a0192d6)) (q (w 0x2602501c3990746 0x28ae4ce896911ae 0x24564a9872d1229 0xffc7df8b0b11a9) (w 0x28ce38b88b91136 0x68c39586570921 0xbc6d844918c1e 0x1cfc30a8c310de6))) (q (q (w 0x225a535c4471566 0x1c5c1cc83a3129a 0x50c2f388b4929b 0x206473c894d144e) (w 0xbbc3078b030026 0x4c2488a6b12d2 0x15ea4a6c1f90c1e 0x68c32b8e8b1dee)) (q (w 0xe1416f8a3e950b 0xe6414c85990c92 0x3f8437e88ef1142 0x17cc25d84f50b26) (w 0x2e3436a88a7155e 0x1dec52c88110f0e 0x2644035816b0ee6 0x183c370895b1286))))) (q (q (q (q (w 0x3ffc4e6494383f2 0x2aae17781f91732 0x27e61cc83a313f1 0xce483482291609) (w 0x50c3df88b314b2 0x1c5c4fc8a27081a 0xbbc555894f0daa 0x7e44a68a851286)) (q (w 0x250e30780130bda 0x25363078a6b1401 0x3a2c5428e851a69 0x339a4fcc72b0cae) (w 0x309430c8a8588ae 0x1ddc12482290fb6 0x183c0b589cd1a22 0x22d2557c63f00d6))) (q (q (w 0x28ca558c9630bca 0x77c0f58ab111ae 0x27e451582ef155e 0x4c4a1894d122a) (w 0x2c5c2998852922b 0x25362998b169287 0x229c6f089430531 0x2acc30a82b50daa)) (q (w 0x25ac3078b03088e 0xf7c4ce49438026 0xf7e4a1895d012a 0x1594618802f1af1) (w 0x250e30784471566 0xc8632b8321115d 0x1de43e28a030819 0x2f5237bc2ef0dee)))) (q (q (q (w 0xc844ce86f703be 0x260c2df894312ba 0x2454009896b07be 0x16dc2e48fce8643) (w 0xa644a68fce87bf 0xf7c37c88ef0cc6 0x1b5445388190e2e 0x4c19088f511ce)) (q (w 0x2aac48643218c1e 0x235c47f89f9120a 0x243c48088dd14d6 0xc8630780130642) (w 0x219445387171941 0x367443385f703e6 0x19b434c88231436 0x3704177863f0a06))) (q (q (w 0x21d44fc887b1106 0x21ac43b8a6b11ae 0x4c3078321110a 0xf7e5d189188643) (w 0x294a37bd0510bed 0x14a457c11b0a6a 0x11ac0ac805380e2 0xd9c6c748ef84ba)) (q (w 0x250e1f58fcc922b 0x1b3474283671239 0x253637089e507be 0x24144f2c3671f89) (w 0x592501c90111f2 0x28ae0a185f7134e 0x2eaa555cba311bd 0x245c2818d45209a))))))) (q (q (q (q (q (q (w 0x27f4009894d124a 0x2aac370891700d6 0x4c30783df14d6 0xf7c53589f91746) (w 0x253619080130c1e 0x21ba4fccd8b13e9 0x2536190894d1746 0x2aae03585031a89)) (q (w 0x253419088cb124d 0x232e017855e8643 0x31ba4a6c453179e 0x1a6c21c82290c9e) (w 0xbc42838c651a22 0x3b72557c63f00d6 0x5aa558c163134e 0x1ac3208afd99f2))) (q (q (w 0x2c2636a8f10960b 0x347a590c74f197d 0x11ac0294b2d8736 0x3bec432405384ba) (w 0x2dd612d829896c3 0x250c2db85c91d29 0x101c6bb840a974f 0x27c09681b89853)) (q (w 0x16cc2e18e7898cb 0x31c63078ab298df 0x31ee331844d0c35 0x10aa63fc22918e1) (w 0x3492215c4251e1e 0x1b041904c9b87b2 0x4c434896a8643 0x32be70b88a29943)))) (q (q (q (w 0xcca65bcef3124e 0x1bcc73d89271346 0x173409d8cb70dde 0x1bbc4d481648ddf) (w 0x1bbe2c985cd1756 0x1bce836804f1431 0xdac73d8bcb2039 0x19a6334903c9347)) (q (w 0xcd41148c7b2079 0x22fc1fe83590d72 0x2eae12a813b0286 0x1ae43348eaf1e0d) (w 0x276a334c3590652 0x1bfc33488bf021a 0x9541ac8a670d72 0x7e40b287711376))) (q (q (w 0x161465f410d924e 0x2ac46ce81c10f46 0xff44ce88bf05ca 0x3dc41d0839b0776) (w 0x251c4ca83d91a4e 0x1de43e287710efe 0x7e40b2877b1022 0x257404481ca8383)) (q (w 0x17dc284850310c2 0x40e41dd899d025a 0xa3e14787b68397 0x1dec40881cb195d) (w 0x276a0e5c1f902ca 0x4340e588bf1dce 0x5943b889bb0382 0x268c49381f91756))))) (q (q (q (q (w 0xc8465086ef13f6 0x16dc2e48852821b 0x436440810c8383 0xa641e881ff1841) (w 0xd641948f370572 0x101c06383d910c2 0x13cc4fd8399081a 0x22fc02a813b0b26)) (q (w 0x5ac0b285f30bee 0x3bcc49381f902c6 0x7e450540c784aa 0x72e73d813b02ca) (w 0x14c1288ea31291 0x1424281886112ba 0x267435c83290656 0x9542fb83bb1bb6))) (q (q (w 0x58c0b288bf0276 0x31c0e5892703f2 0x29643bc8a1b0f7e 0xc84370810d0f62) (w 0x14c434898280a7 0x21a448740538642 0x3bca029c32100a6 0x1dec5eb40c78e5a)) (q (w 0x72e28c84a0821b 0x22040098a8312d5 0x2f540b1877314b2 0x31e063890f124e) (w 0x19c28390430eed 0x31c02943bba066 0x1cbc77940538642 0xca451b8f34818f)))) (q (q (q (w 0xfa478583512072 0x41c21e8c25506c6 0x88c7b3808900de 0x3d240e183c7076a) (w 0x31c1e8825506c6 0x88e20086e11416 0x25ac11185bf13f1 0xc840298013018e)) (q (w 0x31e157828080a7 0x88e2df85c7112d 0xf4621b84331431 0x37922c2c2351ca1) (w 0x16fc38d8c451612 0x14e36080528cd3 0x1bbe3ff832906b1 0x14c36088691109))) (q (q (w 0x37c409940538642 0x371c2af86b30a6a 0x111c39a85650b7e 0x1dfe08d88268643) (w 0x10323dbc11b1489 0x268e1d08339053a 0x3ec24fdcfcd0381 0x2246484a458a06)) (q (w 0xe641d18b609563 0x24be2e6892e96c3 0x10c25d5c2ed04dd 0x114c226800b001a) (w 0x311612e83569843 0x26d2650c04f06ad 0xafa657c05d08c2 0x13bc31342bf8e8a)))))) (q (q (q (q (q (w 0x163c26c8e7909d2 0x2c3432f81b30372 0x225c1e382230432 0x3343b288108367) (w 0x32e42c08c148b1f 0x197e23a806b0c7e 0x1d1674985031b09 0x32ba60ac1451e01)) (q (w 0x16fc6d74caf828a 0x339e73d8ef2996f 0x1f1467ccf7904dd 0x5a43bb87790f26) (w 0x293473c4d0385de 0x342e31f88f0949b 0x228a68ac6c11305 0x14cc6104d258d82))) (q (q (w 0x1ffc7e68a530abe 0x11d433485811612 0x1c6c68a4d298b9a 0x3fc0788d251a52) (w 0x9541c14d2980a6 0x39e269ac3531bb6 0x3bfc30685dd0a42 0x3c540338857042e)) (q (w 0x6cc45a877b1232 0x1c6c11185e51066 0x258c4b4857f1d26 0x11d4694896b112e) (w 0x14c07f80f10026 0x226c65b88948367 0x2c246f2892e8447 0x3452497c6d50b9a)))) (q (q (q (w 0x3fc0d982230cd2 0x25aa0d9c05301e2 0x4c0d982238d82 0x19742ee800e8367) (w 0x197644d8e670bc2 0x1974694c5cd1225 0x6ce02980ff0366 0x88a32ecd1b14b5)) (q (w 0x34920d9c0130366 0x2ad481c4a5b81fe 0x23d268dc3fd1a6a 0x115c566865f1d1a) (w 0x50c6ce8bdf1012 0x140c0fc8d1b117e 0x36fc360899d124e 0x11d42c08a530d76))) (q (q (w 0x296c2e680f10bda 0x340a0d9c0530366 0x3e2232fc06b0c7e 0x1b040d9895d0b9a) (w 0x4c111805314b6 0x228c38c892e8367 0x6cc02980ff0d82 0x33e20d9c0130446)) (q (w 0x17da529c7c70f2e 0x7e41778a531022 0x296e31f806b0a06 0x296c46a8d8b1121) (w 0x22844468895001e 0x3f342f3892f01fe 0x6ec73a83fd1466 0x3bcc39f88d701fe))))) (q (q (q (q (w 0x24bc44d4a338e2e 0x340e6a1816899f3 0x50c0f0806b0a06 0x2284444888d112a) (w 0x33e404a80ff125e 0x235c07f8ef31466 0x17aa519c7170e7e 0x14a67cc4a50952)) (q (w 0x2932519c1b31466 0xffc2f48b0b11aa 0x25a21ffc7170daa 0x2804165894f0cbe) (w 0x22d40ef86c512c6 0xb2e07f889707fe 0xb2c2f687311ac9 0x1c5c77983df11ce))) (q (q (w 0x225c1ff88b50286 0x4c0d9805301fe 0x17247da40539466 0xb2e360890e8367) (w 0x198c7da43df80a6 0xffe37089e10bce 0xffc0d9c5b70365 0x23721ffc6c50bd2)) (q (w 0x1dec38b8ef319d2 0x23fc28185f71022 0x7840a187170e7e 0x235c48283ff1156) (w 0x14c009890107be 0xf7c04a890c87bf 0x9c06943df80a6 0x1da408743ff805a)))) (q (q (q (w 0x3fda087c1750e86 0x2e9c4fc465f83fe 0x1b0444247318e3a 0x287a500c3df0ed3) (w 0x220a50fc50305de 0x2d840f98a1f012a 0x24bc435886f10ca 0x21d436a8ef30e62)) (q (w 0x21ec43687170e7e 0x4c43b8a0111ae 0xbcc42643df87be 0x53c80b473185de) (w 0xd940c2484d86d2 0x280605b80d2925f 0x2a52519c3e50969 0x293632b84471c8e))) (q (q (w 0x1fc25b0c5330aad 0x1aec1a847f19b16 0x21742828954974f 0x34960b884b49a37) (w 0x34d6188836f0845 0xcfe1b78233067d 0x350e430806712b9 0x15726a2c5330d79)) (q (w 0x1c00584350266 0x35263318c21001a 0x5aa6a5c06b0a91 0xe8c07f8b8f971e) (w 0x357e2e68df09ab3 0x37625cbcb970901 0x35961d180ff179a 0x19dc2a989c91841))))))))) (q (q (q (q (q (q (q (q (w 0x68c32b8dc11b4a 0x19de35985568347 0x20ee30d883b0ab9 0xed464f830b0cfd) (w 0x25740358f148617 0x19fe0f48e12876b 0x15a44e4c21f135d 0x35e607181329aef)) (q (w 0x6da6c2c4e50c4d 0x15bc3784d179a2e 0x3a2c3588e109b1f 0x195c4e38db5147a) (w 0x1b3e1b386ce947b 0x30846a48e2b1cc5 0x2c21a4d918b7e 0x22bc55a86b31e5a))) (q (q (w 0x16fc6108d911cc6 0x256c31989549b23 0xc4c1424d97a01a 0x31bc289830a9b33) (w 0xc2e32b8a3d1116 0x1ffa180c67d0601 0x7b443e488b966e 0x1a45d54c6f913a)) (q (w 0x35c15b8d6c9757 0x21940f888469adb 0x376615583189b63 0x378e223856d0aad) (w 0x29fa33bc6770df9 0x5f26f2c2ef0c7a 0x1846604ded80da 0x37c60308bd69983)))) (q (q (q (w 0x9bc21c864f0f59 0xbc40348c6d0d36 0x1f2e3a187ca8f5b 0x17dc2f98599197d) (w 0x190c3228f7e8b33 0x11ec00a844098db 0x176c3634df58902 0xcc400d822e8bb7)) (q (w 0x3d43a7422f8666 0x14446484dfd8206 0x3846223849a9923 0x10d2709c3df10f9) (w 0x3fc70b4e2b800e 0x3d9c1f08ee49c2f 0x20ee51c883a9c83 0x28e62508047092d))) (q (q (w 0x1a723c15906b1 0x3dea73ac50f0a36 0xf845a14e7b85e2 0x35c0208b9287c3) (w 0x9747234b4381b6 0x391e1b486aa9727 0x2e5a52dca5b1731 0x1e442fb4e898276)) (q (w 0x7ec176850500d2 0xbe452e827c8f23 0x83c04f82391d3a 0x174274dc375010a) (w 0x6bc26486030b1a 0xa62301c0db0372 0x1b7433c86271666 0x324c38a86b10db6))))) (q (q (q (q (w 0x19e61f587270cea 0x26464c8850318d9 0x27141ab870b0d99 0x31b639086ca9667) (w 0x248274ec3cf1a71 0x29fa751c9091ace 0x3252757c1fb05da 0x1cac0d14c9586ce)) (q (w 0x3b9e08381648347 0x1f8c400859d021d 0x3c92087c1750e8e 0x168458e459d8c7e) (w 0x3bde19183549003 0x1b3277dc1fb0bed 0xb4441646a38d46 0x20b6768869685a3))) (q (q (w 0x2582768c6c11235 0x1b0c4b24efd8d82 0x4f40a0874e9e03 0x2fc0684f0b8946) (w 0x3c4635f89709e1f 0x212a78ac63d12ed 0x2142796c1f503be 0x3cc679688ad03ba)) (q (w 0x240a79ac05106b1 0x5aa7b3c9010026 0x7a60f48f79979a 0x3c02165ca030595) (w 0x9047e04a0387be 0x3dee67f835b0782 0x357c37c89431a91 0x17747bd8a030b7e)))) (q (q (q (w 0x19da501c6d50e6a 0x33fc1e08dc90c26 0x3d3233bc5bf0e6a 0x16fc190850d09d2) (w 0x19c22f89b48643 0x36444c6832112ba 0x177439a867707be 0x17fc36089e5110a)) (q (w 0x27dc44288610286 0x10042f686c113ca 0xc86501822103a6 0xc8439a8ef30445) (w 0x1f6c40f8aae8447 0x1ddc4a7860712d2 0x40141b38d730616 0x1b0407f896b02c2))) (q (q (w 0x1cd420085ed0596 0x50c10c889703a6 0x239c032820d116a 0x280c11088570446) (w 0x39ea165c32110ee 0x1ddc4b286330f26 0x24d40b08a3312d2 0x3c407182290482)) (q (w 0x3d8467f835b0782 0x239c03282cb19ee 0x22d442b81430446 0x88410c832110ee) (w 0x1cd450181d3041a 0xb2e5ae83508447 0xf942118e1f0636 0xc8c1e087350482)))))) (q (q (q (q (q (w 0xc2e1ad8a4b19fe 0xc8635f89f912e1 0x25e233bc22312c1 0x19dc2df89e50642) (w 0x29b464f42238446 0xe645ee83630822 0x40464289030386 0x25c7a4889903a6)) (q (w 0x88c009873510f2 0x240c5a981e8812f 0xe641e383c11132 0x181c3cd41c38026) (w 0xf9c5ae842506a2 0x181c52741e98e6a 0x7a439a8423205a 0x337439a8d8683d3))) (q (q (w 0xf940b58773142a 0x292c42c81c303d2 0x21e4474900510aa 0xd9c39a86cf012e) (w 0x240a0e1c2230026 0x4c078810719ee 0xc2e04b830a83d3 0x150c4b8859313f1)) (q (w 0x1dcc50a80130d7e 0x185c1598e868643 0x10443078f108823 0x105c6998cbc8c0f) (w 0x19dc30380da8cef 0x181e39a85270442 0x19de33189431a41 0x292c02a85dd0c0e)))) (q (q (q (w 0x19442c806b12a2 0x25e4185832102d6 0x23a443c81e90386 0x1cd41118013012e) (w 0x70e2f288b6812f 0x21e4586889903aa 0x25e04b82230026 0x19da0f4c65712ed)) (q (w 0x88c00985dd0e6a 0x2dd43174097812e 0x87c7e542238c1e 0x4c73c4097812e) (w 0x3bf44b5430b9a42 0x181e0358d1c8643 0x361233bc6311ebd 0x1b3e263852d1a7a))) (q (q (w 0x3352063c0c70cd5 0x19ac128838b0e12 0x11343098281055e 0x1b6c35e8b69008e) (w 0x95c3148c210a66 0x8dc35342578c1e 0x1af412b838b8c2e 0x3084299860f0db6)) (q (w 0x276212bc44717da 0x194c79e4613875a 0x1cd65628ca68d4f 0x7e417383a70c95) (w 0x1e6e36a86fe8c97 0x14665380511f51 0x215661085bd0aad 0x3fe249ac36518d1))))) (q (q (q (q (w 0x1aec70049d98756 0xb8c172850a93cb 0xb9628387ac85c7 0x1f92285c36d1afd) (w 0x2e54645814f0ba6 0x1eb6191836d1b06 0x1c1c1aa825d1e01 0xdb43d68121119e)) (q (w 0x2e52383c9610646 0xd441aa87ff02de 0x35ec71b47ad8646 0x259412a88e70c7e) (w 0x17dc405881f0d86 0x2a844b481e70a06 0x22d43d68bc70e3e 0x258c191836d146a))) (q (q (w 0x1b144f689610a16 0x1c1e383857702ba 0x140c1d182ef1441 0x36847cc89691232) (w 0xf64383890103b6 0xdb473488e706a6 0x258c0ae86c513da 0x28d445a47ad8aea)) (q (w 0xc7c44b86d10f5a 0xc7e1b6835504ba 0x9743f2802f1d8d 0xc7c19586b91666) (w 0xc7e1ca857706da 0xdb418f816f0da1 0x5cc2c287e4863f 0x339c4268e4702aa)))) (q (q (q (w 0x1f922c2c39506da 0x69c0be832b00f2 0x225c42b81530c9a 0x74c0f981fb116a) (w 0x1f1c50d840d1b3a 0x1c2c71b88251046 0x20646e08a9b0cda 0x2a841d282ef0c1e)) (q (w 0xc7c38389010d9a 0x239c31f85030aee 0x57436289ed0b0a 0x15d44b18a7912da) (w 0xdb46d08969072a 0x25943618960863f 0x368218fc31f0b0b 0x1cdc378470786da))) (q (q (w 0xe9420247ad8aea 0x15d439d86f0919f 0x1d6e22f875a8de3 0x56a501cc2d0849) (w 0x7d46044a2181c6 0x292e1b58e50946b 0xcca527c02715b9 0x1fc1e84aa1874a)) (q (w 0xda412a82830f12 0x1b04481484d909a 0x2b7638b8e08955f 0x37d2586c6571b3d) (w 0x1b547784b5d8d22 0x2dd607d8d3696d3 0x3b32503ca071d3d 0x16f46214bc78a06))))))) (q (q (q (q (q (q (w 0x321639c86cc9887 0x252264fc6510dc9 0x2ba430d4cff8d82 0x34ce35f880e95d3) (w 0x34de0fc82ef1a21 0x20ae374882b107d 0x34f617981f50819 0x1ba26a4c1f51d6d)) (q (w 0xc8c7164d5f8b36 0x327e2d48c9e9ae7 0x3de07b81050e99 0x1f3a6bfc06b1ead) (w 0x16842f74d859fca 0x10dc3458ada9b0f 0x1b8456d4d918862 0x10c425384370d16))) (q (q (w 0x367461887e89b3b 0xcb421884371b93 0x15ac67f4e0184c2 0x10d421885571c3f) (w 0x12b425987e11a42 0x2242984e47894e 0x10c43458497093a 0x12b425987e10866)) (q (w 0x22670087cf094e 0x1704099808b0939 0x10cc218855b0112 0x1f3c19687e1086a) (w 0x129c2568e471c02 0x1f846908e1f0966 0x22625384ad0966 0x12cc044830b1b21)))) (q (q (q (w 0x1572044c4ad094e 0x14c62c985a71a8e 0x155a700c5771b01 0x2a7c6694e1f8ad6) (w 0x214c2b58e1f0646 0x36743f486c10616 0x348421a8431086e 0x129c25684b30fc2)) (q (w 0x203a044c089104e 0x10c4318863f1b0a 0x159c6ba47e18112 0x2b4402a86a2953f) (w 0x3a351c50306ee 0x7e40f68cd71a5a 0x38b43f485310d46 0xf44407845f086e))) (q (q (w 0x743f28941102e 0x10d43f0832d0f9a 0x12b469080890862 0xf4619184b3094e) (w 0xf4479485671dd1 0x34843e6801d0fca 0xcb425984a7095a 0xd846ba43d18fc2)) (q (w 0x88a3e6c5670d47 0x356c5ca829718f2 0xc8c1b0800f1a8e 0x2cc45f5855c801f) (w 0x66437085310bae 0x3c6b987e903da 0x1f3c0358433086e 0x10d44a0881707a2))))) (q (q (q (q (w 0x1f3479480890862 0x3e3c25984a7095a 0x12cc25384ad1a42 0x12b43618d20801f) (w 0x88e40784b3094e 0x16842818d7b13ad 0xf445918f2887a3 0x1f8421882231b4e)) (q (w 0xc2c3f480890fca 0x12b425384b3001e 0x186c1588c36801f 0x4c6c840898576) (w 0x12cc25384ad1a42 0xf461548c6a8447 0x1f947c78bf907bd 0x12b4690800f0446))) (q (q (w 0x36743f484b3094e 0x10c421b800f1b92 0x12b42538d2119fe 0x57c0b5400f8966) (w 0x1b6c6a2415f82d2 0x214c5f6800308aa 0x3bac55684328447 0x1344429822308d6)) (q (w 0xe0c19186190c2e 0x31a111c15d0c1e 0x3f9430b84d10912 0x41c5ed40c78c1e) (w 0x31c48783a50913 0x25ac00989a11f52 0x249c0ef814318e2 0x25ac12b8618818f)))) (q (q (q (w 0xa0416e8a27020e 0x9541d2804708da 0x243c1ef89a120da 0x77c0a1815d0c1e) (w 0x95e1ae8979124e 0x25e412b8255018d 0x95e31f899c818f 0x1ddc3ed847f0e6a)) (q (w 0x25741da843900d6 0x88c23684670c32 0x25e430780c711ea 0x9f2063c92708ae) (w 0x126a111c35d04a6 0x2a5c56d42818a3a 0x1e2c7be8230876b 0x4fc3a1874d0f02))) (q (q (w 0x5ac0b4803b0036 0x18fc0358ac304de 0x9424d453185de 0x185415a84cb048e) (w 0x14ac7b1473595b6 0x49c2ad47438e7a 0x31d40268c568f03 0x200a3c5c32306b6)) (q (w 0x402a3e6c115024a 0x55440147cf82aa 0x1b440147e1829e 0x1c4500480f80f2) (w 0x275e08384789283 0x2a5e3758aa31989 0x1032551c1fb1811 0x9ba556c2ed03c6)))))) (q (q (q (q (q (w 0x16942fc4b239a76 0x340a27ec4fd17d7 0x30260f08bf980d6 0x2baa61bc1eb1ab1) (w 0xcc4654c6b874a 0x31e62238e4c9197 0x2e3a465c8cb17c6 0x3425f1c1f9074a)) (q (w 0x854669c0db09ce 0x35161b38c849a77 0x30b26a3caed1661 0x31e454a4d5985fa) (w 0x356e52c833098f3 0x12c628284b11545 0x2f7a6b9c2ef119d 0xac41f64d7589ea))) (q (q (w 0x82c628830f0852 0x3e74194829898a3 0x36162de8ada9af7 0xee02e803b02d1) (w 0x172c2dc8d3b000d 0x172c2dc80069a77 0x3540e480da9b23 0x2fce2de8bf29b3b)) (q (w 0x369e07180e9035d 0x65a61fc0ff187d 0x14d46a6458d8b1a 0x51402b82f49a9b) (w 0x1e843b3874d0f4e 0x15e20684070582 0x6e217ac6411eed 0x1102203c1b11802)))) (q (q (q (w 0x7bc20647678972 0x1d6455047a78752 0x11243c04aa19066 0x30062dc85588f03) (w 0x111c54a86b70c31 0x15bc0c04dc98ad6 0xa7419c4e4786da 0x183c20a429d853e)) (q (w 0xbc0728432853f 0x3ade1248a809cd3 0x102a67dc72519f5 0x12bc2eb4ecd9f4a) (w 0x13247da4ef1894a 0x381a794c58909c6 0x17140544e07889a 0x47c0bf40a98952))) (q (q (w 0xb6616c80be9e93 0x1c527a6c01d1201 0x13b45ff4c2b9856 0xf7a276c0810a22) (w 0x106c69c4bff9b1e 0xf643ff88f90cca 0x223c7e6894303da 0x16fc2e681b3120a)) (q (w 0x6ce43687170b26 0x50c3ad873f11fd 0x179c48288ab03c2 0x1ffc7e68fb50bba) (w 0x27845848fa70cc6 0x241c6c7886d0366 0x1c5c362890317fe 0xb5c14c41b39222))))) (q (q (q (q (w 0x24440d98f668837 0x278636189028367 0x57a584c0030265 0x5ac561853d0076) (w 0x21b403581f911e2 0xbbc281863f11f6 0x20943cb877b11ba 0x3ed201dc81d159a)) (q (w 0x34aa0afc5130a3e 0x106a289c50703ba 0xe2435786ad0572 0x159c7a689028837) (w 0xc3c5804bff9212 0x18642688a4e9603 0x2df2527c23d0c2e 0x38f44874d2b8b42))) (q (q (w 0x2bb657685ee9e9b 0x31841c84f578b42 0x3d7e616842698c3 0x23fa7a6c3671e99) (w 0x2ef27b0c63f1d72 0x243a1f7c21107de 0xbfc6164f4d9e9a 0xbfe5a68201188e)) (q (w 0x307a623c73b1d71 0x35f2620cc411ab2 0xe645974d598a36 0x3d8e3b787e29afb) (w 0x30847bdc6591b49 0x3dfe0f68b049efb 0x1d1a16cc4f105b1 0x17e202ec06300ba)))) (q (q (q (w 0x8f455945db8bb6 0x329c0288bec9f13 0x3e7632d8da49f1b 0x3e9e6d48a1d1a79) (w 0x111c7dfc6b715b5 0x35b27e0c56b152a 0x35b617e820b0176 0x1d827e2c71d1285)) (q (w 0xc5479747618102 0x10f400d85449e5f 0x1b4500401b8462 0x10f603d8cd88463) (w 0x336629a811b1db5 0x384603b84691c21 0x36a55cc1271571 0x1dfa7e7c21b062a))) (q (q (w 0x1cf45f9477f825a 0x2c260048b0897e7 0x11fa4cdc5b91335 0x35a3b3c4810ece) (w 0x30b45b94fd3816e 0x3dba5b9c2fd197a 0x34347b8840d07ba 0x196426d4f6f83f2)) (q (w 0x35527ecc0a71842 0x47c0544d558e32 0x2b9a7edc213000a 0x134c22a4ae78c1e) (w 0x3a40d84fe7805a 0x23dc1c088869fef 0x8c02187e49ff3 0x26fc5a047e581c6)))))))) (q (q (q (q (q (q (q (w 0x14744a04b419052 0x32f41f18f829283 0x190436343e383fe 0x3cae79584da9f07) (w 0x401643c80ff1131 0x3ab23b4c76910f1 0xe046cc4ead83e6 0x28c26d4d99810a)) (q (w 0x5043aa40a3889e 0x5a41738755827a 0x20cc3e3877b081a 0x19040ef8f831262) (w 0x4f40a08746a017 0x150c25f842ca01b 0x11ac7cd50178a8a 0x40663ff85909f37))) (q (q (w 0x96c61c82d706b1 0xd641c4901885af 0x1acc14983230c1e 0xd0280cc0eb0a6a) (w 0xd2e19183890696 0x11543358ddf0019 0xcec30c861709a2 0x183c2c889ab0772)) (q (w 0x14d43598293000a 0x406219dc53701d6 0xcee073833b0696 0xc8c19d8b190d79) (w 0xa5e14982970c1e 0x1af46f086db0019 0xd1408e80e71d8e 0x186430b84d10572)))) (q (q (q (w 0x183c12d82990482 0x1af219dc2970646 0x39c1a5c3590e22 0xcec314832301c6) (w 0xae41a2433b8c1e 0x19cc1c4c2410c2e 0xc8c30782970676 0x25bc56a8cba852f)) (q (w 0x23a443c89611132 0xa6429c8c828677 0x3b1c32d84af068a 0x914775861717da) (w 0xee414c46738006 0x11441c483450cd6 0x19cc30c86171d8e 0x97421982451dd6))) (q (q (w 0x183c31486271872 0x40821dcc2970646 0x1a0c3ff80ed15be 0x183c75e8e2d0daa) (w 0x1152339c3b90646 0x185c1228d091f36 0x14e4254866b15b6 0xc8c3078b190d7a)) (q (w 0xee433a8673052e 0x3b1c7cd84308ce7 0x9041c486190062 0x19cc14b83230c1e) (w 0x10cc7758bec8ce7 0x1a1416b862b009e 0xc8c307867304b6 0x10c216bc3b9052e))))) (q (q (q (q (w 0x9141dcc619179e 0x18a4313825d0866 0x189e16b82970c1e 0x914339c00f0ff9) (w 0x154430c42458772 0x1ffc35e82410712 0x18ac02783590e22 0xc8c307824504ba)) (q (w 0x19d431382d7052e 0x14847ee42978c4e 0xe26177864885af 0x22fa1dccbd11989) (w 0x31c45f45519bb6 0x1b044ce40c7910a 0x1b0447a462792ee 0x1a1676889268c93))) (q (q (w 0x1bfa359c6c110f1 0x1b0445b47118b92 0x2f4636089508ffb 0x30e64748f8112ed) (w 0xf945c18241199d 0x32ee0ef88889907 0x3312667c6c112ed 0x2e544964ebd8732)) (q (w 0x4ac3394f818646 0x4c4bc412b8232 0x4c43c4fdd92d6 0x4c474501990ee) (w 0x181437f502191ce 0x278c38846058df6 0x1ffc573853918f6 0xa5c3078e2d06b2)))) (q (q (q (w 0x2b9e33186d504ba 0x181630287110af1 0x1c4630787130c51 0x181263dc6631b3d) (w 0x942302c6d511aa 0x31ec30289e30562 0x198c14b860f08d6 0x1b5438486fa84a3)) (q (w 0x133c38486f88563 0x18bc15889e30c36 0x2b9c19482511d1a 0x1b5412e82970c1e) (w 0x18aa128c00b0cc6 0x9743078251009e 0x20f4605892884a3 0x251466242b18662))) (q (q (w 0x244447c890d11ba 0x20cc3e387590562 0xd9467746058d8e 0x1bee38983568df3) (w 0x185241ecdb30ce5 0x2b9e33389459842 0xd9c34182990afe 0xd641ab87150652)) (q (w 0x183c1f5872914ce 0x31ee37782989817 0x33be71388a7046e 0x2ac0da860b09b5) (w 0x65c3338b091076 0x283c19487ff0aba 0xe0c61a83571502 0x15fc61085bd19de)))))) (q (q (q (q (q (w 0x13c60582970c1e 0x182e12e800b08d6 0x240c4bd86231131 0x50c289483b92c2) (w 0x21dc45a885715aa 0x144e473894f12d2 0x23fc43683bb109d 0x3f7c53088f9121a)) (q (w 0x3d8446e43bb8a26 0x188c44a4513921a 0x223245ac94f12be 0x223647388f70c46) (w 0x25a44cf86231141 0x22d4446863f1b3f 0x8a441d83bb0a26 0x41d406889cb0872))) (q (q (w 0x17ec30a86170822 0x179414c86670bfe 0x4dc453834b0652 0x1c8477984150a72) (w 0x183c605860b0ace 0x944005825d052e 0x13c023846b08ae 0xeee339883d0096)) (q (w 0x30847138deb1b49 0xeec2c0857b19ce 0x20f4027846b052e 0x304c12343bb8ce6) (w 0x19cc00582970c1e 0x183c61086191842 0xdb45998c348a27 0x1bea305c04f04ba)))) (q (q (q (w 0x183c12e8629009e 0x23d412b895c8df7 0x188c45140398072 0x243c446c9a104af) (w 0x1d6415848b592d6 0x22d43638aaf1066 0x133c11489e30372 0x199c30a86170822)) (q (w 0xa5c30783290532 0x25ec6b9891a8563 0x1f1c360897711d2 0x2cce3638aaf1066) (w 0x228c5fe80ab1395 0x25ac48789a10c46 0x376c1ec87ff1666 0x5ec0bc82b106b2))) (q (q (w 0xa5c45386fb06ca 0x13c128800b04ba 0x182c01c85130af2 0x19cc41e846b0776) (w 0xac6557890e84a3 0x144e1e682370f11 0x20f402783bb04a2 0x87c37c42518ce6)) (q (w 0x1814446896a8df7 0xe415881d30426 0x5fc0da8138907b 0x183c30a84cf107a) (w 0x19cc235804f008e 0xa5c66d89e30452 0x179437d8cfd032e 0x13c28989e30c16))))) (q (q (q (q (w 0x22d20cbc2970ce6 0x28443b681d30c0a 0x2182302c3fd0072 0x257449389830f22) (w 0x230c19a46fb91ea 0x35452880f10df6 0x376c54d8605032a 0x974025804719f2)) (q (w 0x182c23580390562 0x144c14b8cdb0452 0x25141548197009e 0x94414986670c1e) (w 0x1bfa0cac6730016 0x65436a8c31099e 0x144c14b860f13c6 0x199c12e804f1f26))) (q (q (w 0x199c30b86730016 0x31ec30786730016 0x19cc027825d114e 0xe0c1c786ca832b) (w 0xd5a0cbc2970c1e 0x94412e81970e22 0x65e0ca8673009e 0xe3e10582210bd5)) (q (w 0xe3c06884cd01b1 0x1334795438f997a 0x144e26b84d909a6 0x1a0c38a841d05b5) (w 0x18163079074883b 0x345c45a86c11075 0x183c30b89e3084e 0x18141b38329026e)))) (q (q (q (w 0xd644fc829706ae 0x19cc027825d07d6 0x22d4360833a8c0b 0x107c39484190372) (w 0x27e479584390c0a 0x144c2358367026e 0xa64333860f052e 0x12c5338357083a)) (q (w 0x9741f583590652 0x185209bc673009e 0x185219dc60f099e 0x199c19d81370292) (w 0xca41c7841d0532 0xfac533835906ae 0x2c12e860f032e 0x19cc025804f008e))) (q (q (w 0x172c5844137832a 0x52635d89e50aae 0xd643ff86671b49 0xa5c09b8c210292) (w 0x13c128800b04ba 0x33ba09bc1950ce6 0x13441c541959842 0x31643078cef0696)) (q (w 0x13c09b81950a72 0x4de339800b04ba 0x65612e846d1bdd 0x156c2ab85b91611) (w 0x383471341978a66 0x9463078c21128a 0xcee26c84d31b49 0x295a1a5c64911d1))))))) (q (q (q (q (w 0xbb43d3438b8652 0x10662238f9c871f 0x2c3220ec0ff1da5 0x107e32b8da51a62) (w 0x341a289c1511bd9 0x12ec2f985f70b2e 0x16c42de88528977 0x19260a9892e8c0b)) (q (w 0x3cfa37dc12f0efd 0x83c5ce47118526 0xcfe1de833e8edb 0x320a3bfc56b1c51) (w 0x81c324479187ce 0x1e9e38e87f08c93 0x2a23f8c56b1195 0x414c20d40a9800a))) (q (q (w 0x30e4f980c28837 0x2dca41dc4591ae9 0x784515483d842a 0x22d607a89b0911b) (w 0x12c2146c28d05c5 0xa3417442e383f6 0xba63478b5c851b 0x2fa258c06b2015)) (q (w 0x1a3e06d80d3059a 0x1aaa461c52519f5 0x2442465c84d046e 0x2baa487c887020e) (w 0x101a29ec3a50a7a 0x101a15dc8710576 0x196c6e5492f936e 0x30b40c983e09363)))) (q (q (q (w 0x190c75146df8dbe 0x27ce2228f7a936f 0x2ac2508c7ff1dc9 0x324c67d4a2b8626) (w 0x2c64164862894a3 0xc09b4a678d62 0x183c746906d0012 0x19ca557c4a9094a)) (q (w 0x8ec73f4ab1800e 0x2682599c60f1fca 0x1ce41b94b5d8d82 0x2dce1ad906486e7) (w 0x2e7600280090121 0x3ad25fec44b0c31 0x83c48e887b1fae 0x23ac30181d3042a))) (q (q (w 0x29c4a04c0b92c6 0x304e08d8e1c9283 0x186261ac1ef1c09 0x31ee11e84531e26) (w 0xa245368fc70531 0x320e5858de894db 0x29b61a9832914d9 0x3b22677c7211d71)) (q (w 0x369267ec8f706d6 0x2047a44d0789aa 0x6cc14b8fee9a2f 0x3fbc4bd4d3192f6) (w 0x77c2f288c09ae7 0x6bac50b110e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,80273342496881),(9,16979255381),(13,102769467948628630219096101),(14,6235476935654773530676),(20,66800826099900788803485832),(28,1117024662406365289),(29,502286684613031514020238134393329458511900),(40,16175128711),(41,76473081297118850762317849),(43,1961803823414759016182111563419314597774636487886028029956),(46,14647043593583743614985),(68,68312426258419626032734356),(74,16980517095),(75,16980385985),(76,589413590835612635616317265528719797256196),(77,15089778950056423038980),(81,71334740884036637108084869),(84,68009641239055924328562821),(87,15436669062),(97,76473708396327772757753880),(99,5030609570154908019634129245241464),(111,3136185199805092503558),(112,1878015339741216787),(118,14228807835),(119,7748348669620493910163),(123,14942245541958624911366),(134,15975119076206586167301),(135,20771337599837721755763337266649415684),(136,10330559509787811454981),(139,117111478493331),(149,1080963426908545158),(152,117110136447109),(154,139104932823228),(155,72544072554537786115506308),(163,1135026966690889852),(164,534854479835226632475915780231),(165,25994340227052891329839108),(166,9150301217023463555192),(175,8892344073304956895284),(177,10330568530181138620436),(182,5111783765341476214898710633160728),(186,548888),(202,127008761307271),(203,66196658576715274691739783),(209,9335174030110903410785),(211,636364051124423399803033100423),(214,9335178533710866424028),(217,136901278269492),(224,9335169515514951745656),(225,15100198942),(226,8117414156583860076684),(227,8117283551094752051340),(229,8302007723402242588808),(244,139104126632022),(257,68010120971497080356036754),(260,8302007711854551572616),(273,6678514081137014407303),(274,237502900961340),(275,972891882210779145),(279,11364509433485181943848),(280,62870046294220767264604295),(287,828761848849604741),(290,8855455086006506766470),(294,262470492369517729969126883367),(296,571994192466255513928947007620),(299,9150287690829337894965),(314,126455716831369),(320,7564070402610823307400),(324,124807321944214),(326,152464114477142015958780081212701322723377),(327,3910993502291873857566),(330,9150346227178059522133),(331,1892533),(332,12483674284),(334,1387137825576951828),(335,16712057063),(339,1585320401255964704),(342,9445755388969925075104),(344,16644472884),(349,5111761502976050173715964948095124),(351,49183545467200383874201322732220628996),(357,77378373754336014711013551),(360,9445602261634188107936),(363,68009641311112967805321352),(364,131402243891334),(369,29319845655362830996938769),(370,911223011752229737491532685329),(372,6653432569299380998138330962509873),(378,89464975092337560468619289),(383,9445818439364708130973),(384,9335174030109359595665),(389,1139530566720929996),(399,136903425990740),(400,16644735060),(411,25691887514808089223266312),(413,15503827085),(414,9335178538108174434461),(415,869294245831614633),(421,16644374568),(441,136905372475573),(444,1878047777884643353),(451,1040442027190591638),(452,279796514173050877211459133460),(453,105015374389413),(455,11806479192864413949969),(456,1121527164602957921),(457,124258908332187),(458,16711876761),(471,33551602663459632861003820),(472,106115422920873),(474,1135039062661013700),(475,103915996954781),(476,279794096136858633875023380488),(477,594281042366823087302822215812),(485,702645111263600673),(486,94569342640278),(488,124257968726189),(489,1135012671898681519),(490,126456722808896),(491,1135011022027219100),(495,1139537711398584407),(496,1126006022332702874),(497,58337201659966613343051918),(498,12953575596),(502,106115691282591),(503,9445602261634255134873),(505,12819202207),(507,815247201609703581),(511,7674732831760427630725),(515,5111711971772587458231506138464396),(519,139101174431904),(520,1062973768954347661),(521,1080995317645164711),(522,136905171460322),(524,1085494518085132461),(525,1153054009718202557),(526,10330415388002196004872),(527,9335137995815655211208),(533,77380587498735597725876384),(534,2804229396311381688324),(535,9335178522161833042077),(536,108311694327940),(537,109411205955716),(538,116008275722372),(539,124804368744580),(541,262470492369558262365773406226),(542,62870636635070971340005509),(543,1459208065542299652),(544,1459212463857246212),(545,39881383643390443131807643919503704200),(554,954875284611965060),(562,12027736550504854511622),(567,11806479192864883712025),(568,1040429382202810518),(569,126457663250566),(572,26296350424615404213313556),(578,123708749578264),(580,3136216737647471829014),(584,76473745654668519936524456),(585,1062968822561276041),(593,15053020595190753755202),(595,112709740839044),(597,65289853441461269392728214),(598,113809252466820),(600,20106723552424035064771149813984206852),(601,120406322233476),(602,1040435979876663446),(605,58488567378209362339718681320772436000),(606,1711436584052203597),(630,534852666298923245296348700805),(638,12987070831176427577376),(645,16711950489),(649,55616491376532992417734791),(664,3300891424410898137691506626188913539752919065),(668,119860996235410),(670,126035128763687424691183637),(672,12544222866020157857817),(676,3579060201952221798408),(680,9150386792563141967902),(702,7674750867053080797319),(706,15436775508),(707,235851418918938),(710,995397782834733202),(711,106690655276233193636855816),(712,9224389966931546308795),(714,693309293558915852772340604950),(716,1010265461698437987234662842397),(718,111225344864155832655675433),(726,1153060607928680605),(727,131956831289431),(745,12147957893),(746,1135030266232471708),(749,4464580493531446640672),(762,279807698175895011507852148768),(769,343040685466027991641699281211697637982344),(770,9150598491986426708088),(771,13023730101353877544982),(772,124809201172684),(773,1121523314164179079),(777,1387177408263856153),(785,68725181423645),(786,131404995559591),(787,16644964464),(803,3579082717203525926944),(804,972883633055670408),(805,2535558721303479567159450793091080),(806,1121500772766572697),(810,1639371844329504812),(814,1153060609002676381),(815,76472675441731484377055377),(820,1139537714418983069),(821,1135039063399170220),(824,111225344837137533896097839),(825,131951194325124),(827,99136086636478846428848196),(828,16175128769),(829,9150670559476606140536),(831,10330505459994743455761),(834,16644571200),(836,1080995317645164718),(838,31133418915280303409061913),(839,515045321926098099812703469702),(849,136904298922165),(851,51177813418727112107920468846462517254),(852,1085498366040055973),(853,127005942448297),(857,10201538584),(871,72544072590576479410651333),(873,1153058408100339896),(879,986394433817002141),(886,14020088505352482988085),(887,102815881281686),(888,136904298733721),(889,1040455772159680663),(890,102265185853586),(891,34156213156237183216386080),(892,869298093987987609),(893,959353042293014580),(898,136901614051380),(899,16712081561),(904,7121222419309793493125),(920,756683909819277361),(922,5111761499650803220531328954204325),(927,140754200207561),(928,106115020169352),(929,8892344074404938391697),(930,544997683828957216),(931,1787965337157812228),(932,8338491321853378076692),(933,33853944816841031409844268),(934,1823994134176776196),(935,1842008532686258180),(936,959366236768223379),(937,37782510770015835745624072),(938,2150098845719631791801134525636612),(939,1585335794820947993),(940,3547445),(941,34155954870289455863037974),(944,950370032562618505),(945,3481873),(946,3547409),(947,812186592599899355134134648836),(948,16644243480),(949,725166955476254736),(950,8117414155484079988869),(951,983009019136208714960300400665),(954,3449113),(956,3514649),(957,3547417),(958,3547421),(959,1121513419163902150),(960,7969952822025367265413),(961,3252517),(963,11363487112520941248532),(964,92919739654279),(965,12953493639),(966,1391626030229389320),(968,12953575605),(969,3481897),(971,3547433),(972,14352044320389790793794),(973,139104060407996),(974,1783483730447679532),(975,14942340130748496445506),(976,1819512527466643500),(977,1842030525603495980),(978,3252549),(979,139104396042433),(981,229252201357332),(982,136905372737689),(983,1139547609419489433),(985,9150233644879728287753),(986,1116992223659065464),(987,66498779238544706425299091),(988,65287897906426778783719557),(989,4612122914324513988628),(995,3547457),(996,7969862722541807911060),(997,1463706163987136516),(998,815235655193903190),(999,99517144965255),(1002,103669558433004410817028104),(1004,4169450589554852831249),(1005,3481929),(1006,113260906135695),(1008,84122774044758),(1009,14610298737421724516418),(1010,954846144130785364),(1011,864771401797632064),(1012,1134987379439861884),(1013,106115490029716),(1015,12580972226334580670496),(1016,75263749797780331957649573),(1018,9187383865151929393302),(1020,1531277205324603421),(1022,10604191774),(1023,1564844),(1024,1445724206372921404),(1025,80273342496854),(1030,94569342689433),(1031,689131017068421206),(1033,117108659953811),(1035,684627416702812184),(1036,16711999695),(1039,3481969),(1040,1008886589873487968),(1043,810728206269186100),(1045,563016480854868028),(1046,11843318662559812943920),(1050,657604719426961424),(1051,940899719710343969995888762940),(1053,3579060206902842753046),(1054,66498041319241612252029068),(1058,1085491219550249096),(1060,106115691421877),(1062,127004935749785),(1065,1117012568181407864),(1066,68010121106633660036661453),(1076,16980582569),(1080,138554573168781),(1081,108312164229252),(1088,169337474686996),(1093,1153054011731607743),(1094,3579060207449779937300),(1097,3136239255646682480669),(1103,62870046267194771252543621),(1107,1892527),(1111,1139529467276009619),(1112,711649014467035166),(1114,3209972179399069605907),(1121,1085494518890438832),(1122,136901949825159),(1123,186922681524277),(1124,1116976830361927800),(1125,127005942423705),(1126,139104396042430),(1127,11806479192865823432752),(1128,9445872495206566863053),(1129,8301958157414907936913),(1130,139104932700348),(1131,139104932864213),(1132,1153048511153373359),(1133,1085491218207908000),(1137,1153054011731747021),(1138,111229919670200760267186217),(1143,1040442025512673415),(1144,99135754491495030840434713),(1150,15101165703),(1157,11806425149670295044137),(1159,9297969744653746610197),(1161,16980517084),(1162,139104932790465),(1169,1010265462141191375150966652960),(1174,101167016542358),(1175,41875144485144063923347094947568451728),(1176,4464580475937247166496),(1178,1085491218207711385),(1179,1013416031178530976),(1180,8486403092793753395252),(1182,6789217068525546537093),(1183,15089945617330784911409),(1184,61964864567030738534408327),(1185,140754468593857),(1186,1062973771504853198),(1188,1116972980930379896),(1190,1017934476562047109),(1196,15089828501747556081668),(1203,89464347812963213304201221),(1210,1585388571379499040),(1215,1711436585125765173),(1220,104465752727702),(1224,13577884560991651110985),(1225,1085494517212577961),(1227,96718677692073663508422681),(1229,66196547657539709675143308),(1233,96725429056282854917668884),(1234,15975348768584749072392),(1235,2892057),(1236,154487894016032),(1237,104465954152598),(1238,6936804533563372576901),(1239,8302025743848535761056),(1240,9445818456958035165357),(1241,3210048738393241862164),(1242,3210048738393241862152),(1243,1711473423597674603),(1244,1387155418501259289),(1245,3383639),(1246,180875501813782),(1247,3416445),(1248,37783101264009320020279328),(1249,563009333559525408),(1250,130857387319462),(1251,1153060609606951132),(1252,8302025743848535761049),(1253,544759509646406076895413289100),(1254,279796513545776008663348224020),(1255,140754468831452),(1256,6936791021115222950025),(1257,7969952822025367224453),(1258,7969952822025367494789),(1259,26297272793355832021737497),(1260,1387177408263987241),(1261,1540278906014392345),(1262,833250051756654632),(1263,139104932954332),(1264,12080439348),(1265,851279296895164548),(1266,972894631259168916),(1267,8006697641899207491636),(1268,8006751685094735937600),(1269,977365239832674376),(1270,977347095474798616),(1271,1121515614495309896),(1272,4612122914324849532959),(1273,132506654974153),(1274,139102986444988),(1275,9150310206077084893214),(1276,139103724863681),(1277,77380587624851782132809848),(1278,141303955292224),(1279,194069641347094),(1280,62870046294216368882516103),(1281,77378373754333815016521885),(1282,16980582616),(1283,1391681010844213277),(1284,977365238222078024),(1285,141295566651456),(1286,1153058959735447742),(1287,101166211129494),(1288,102816686637222),(1289,101167016435862),(1290,3416405),(1291,436899747094724628),(1292,127008761233577),(1293,3514721),(1294,2892097),(1295,34155733401262084791279648),(1296,711652314142908550),(1297,176475643224084),(1298,1873550777474744352),(1299,19647258394216945212899348),(1300,154484940767252),(1301,596749970716030616178789703825),(1302,3449173),(1303,833250051756556328),(1304,140754468831420),(1305,1040437629144105110),(1306,11806208974137992618001),(1307,106115355779241),(1308,972891882211803271),(1309,8117540287063462060180),(1310,9445872513350387859624),(1311,262470492037476332793191841836),(1312,828760199313670279),(1313,959370087072440467),(1314,911158025053409143213663985705),(1315,860287045972762772),(1316,8892199939422968602777),(1317,1121523312151003272),(1318,9335137987568781041812),(1319,9298240001317346287749),(1320,1085494518890496193),(1321,8782540869556344792471200375939080),(1322,106114214838422),(1323,105015844151461),(1324,3416373),(1325,279803768023161519357884178457),(1326,53199193175658590463164552),(1327,1535760461839237140),(1328,382843355278901268),(1329,977365239832690760),(1330,29319845709414272392757277),(1331,1130534363857297580),(1332,130857387475113),(1333,76473745587104629921317032),(1334,1085471976150343830),(1335,1387177408666705956),(1336,2398346974700163596320),(1337,990909029164671124),(1338,3514709),(1339,382843355748802585),(1340,16980582584),(1341,725163659089330240),(1342,1153060607593250925),(1343,4464580475937112850464),(1344,116010826121366),(1345,139103322153148),(1346,12101960436988187844616),(1347,9445868009745927864344),(1348,77378373749830215053598877),(1349,563000534983155732),(1350,563003283292266521),(1351,4612100382582011887636),(1352,1711436584387575837),(1353,7969952819276588228756),(1354,972894631594893460),(1355,309519165960660268824102510624),(1356,15168315597),(1357,8855455092055700259016),(1358,136901613223960),(1359,136904298897592),(1360,1697925783357923348),(1361,11806353092076122742801),(1362,123708011421849),(1363,209460992057380),(1364,41875063323312256233845407101609885820),(1365,34155733401248888772567060),(1366,11806208974137992667153),(1367,1080990917920882857),(1368,8855419053362740609158),(1369,124259109773476),(1370,990910679572783237),(1371,1535796198920331296),(1372,8117540287059971874949),(1373,563000534983155748),(1374,1017930627264094341),(1375,16711876789),(1376,69823731201487537983512728),(1377,89464347903039054343880729),(1378,13423403142),(1379,4868332964281059952614886513688712),(1380,711652310518341665),(1381,4462669911486872350414054800654482),(1382,3449161),(1383,31435650392705809278074888),(1384,257520848017045989606123896840),(1385,31435650338658765257310216),(1386,900803498021822473),(1387,15167496261),(1388,262470492258846274375257702404),(1389,1135039062660972740),(1390,9335174029561080299694),(1391,139100905971886),(1392,3449129),(1393,3023145),(1394,959382182504931349),(1395,8338910223147298562221),(1396,14020543417298191360060),(1397,229256563753020),(1398,563003285909930044),(1399,4612122918174146920480),(1400,9298240001319292731525),(1401,5111763974927156791759565879345288),(1402,11990861078954968186946),(1403,101167217803412),(1404,62870636653085369849487502),(1405,3394583733124747935764),(1406,4464580457792821952520),(1407,3579082728199984545824),(1408,7121271967703062683781),(1409,139103389196489),(1410,4464440851152645595156),(1411,62871706505693199774892168),(1412,810733705035423879),(1413,139100905914525),(1414,139104396042404),(1415,229254349103172),(1416,828761847910023316),(1417,19647332181193240051105812),(1418,126458870366295),(1419,137454121795771),(1420,16845750444),(1421,37782916796576829731733536),(1422,176480005619772),(1423,32039854985043498058162180),(1424,2292174757820739162940198124306436),(1425,257506036793989633953746829320),(1426,9187334316209507565592),(1427,15168208933),(1428,3579082717203660242976),(1429,9445818439364708139165),(1430,122105418783588687511167017),(1431,563003285909766176),(1432,12987016787981905764384),(1433,8523350635138126258308),(1434,4612122918173140230176),(1435,1153054011731607725),(1436,188572754477088),(1437,228704928792608),(1438,4612172442924828983328),(1439,37782916796561984512720921),(1440,1697925786579247149),(1441,4219236426774196512525347661684876),(1442,3514697),(1443,1062960026334036105),(1444,972894631460675720),(1445,1013416031379857565),(1446,9445602261634255151261),(1447,1585329197751197713),(1448,176477790969876),(1449,810733700538114069),(1450,89464679944432381115809817),(1451,563000535318700052),(1452,4612122914324849532953),(1453,60755311558116503454924933),(1454,138555109113943),(1455,17181909173),(1456,990912329042010308),(1457,209463139803204),(1458,1711436584052170821),(1459,277331515939624790701357154348),(1460,16980517052),(1461,103366442524836),(1462,126454441107486),(1463,99136086609449551411879953),(1464,99136086609449551411879961),(1465,869294245831606438),(1466,14647097636781151133702),(1467,136901345706132),(1468,279803768724151307705702940680),(1469,229254349103124),(1470,436899747094331412),(1471,16711753881),(1472,1040441476293132328),(1473,106115557138606),(1474,16711688361),(1475,4612194975767178092576),(1476,34156213174255431157678112),(1477,279807093712985204193264795680),(1478,141303955292272),(1479,18135842811238431282331656),(1480,136901815607429),(1481,1040435979473903751),(1482,828761849185280148),(1483,257515709381291294091886379016),(1484,279803768023161519357078741012),(1485,53198639737304833378582664),(1486,900812294652584073),(1487,136901815607460),(1488,756683907134595081),(1489,16980582593),(1490,136901949825174),(1491,116011228922022),(1492,1531348129126457364),(1493,89464347903048400192700433),(1494,9150598490336890331256),(1495,1711436583582441549),(1496,1531277205324406804),(1497,2433305),(1498,1135044007711178816),(1499,136901546704960),(1500,4612100385331260817440),(1501,9150490359409638965264),(1502,77378373727307819205763225),(1503,120409408667678),(1504,27808430090397065503047700),(1505,136901613502528),(1506,140754468847806),(1507,106390084321065883868069917),(1508,3579051200252001648669),(1509,136903493492920),(1510,154485410668564),(1511,124259109470341),(1512,13422764104),(1513,11843025890646184722440),(1514,136354542321694),(1515,10330415389651463372805),(1516,309519165960682786821769601049),(1517,2213847997219260776468),(1518,5571186955377132642324),(1519,3579060207452397240342),(1520,7379409246058533036055),(1521,309514328670786163637647212552),(1522,137454121820307),(1523,111229698309275175898185797),(1524,127005942448294),(1525,12987070831176628936736),(1526,113263121064070),(1527,136904298799288),(1528,3394583752918306299924),(1529,72846082639509208333557920),(1530,9150233644879191466009),(1531,4612122918172804505629),(1532,29319402933491865948987414),(1533,16711852185),(1534,124258304163973),(1535,75263934283223921951834164),(1536,8080646798916378140820),(1537,9187383865151929393300),(1538,34155733455309677896400925),(1539,29319845686888028388589600),(1540,29319402933491865881878550),(1541,103678037007910577467657372109838520218059106835981559974597304358),(1542,60755311558114304230326407),(1543,9187451414198470516872),(1544,828761849185075333),(1545,990910679572783251),(1546,10330568516987066195975),(1547,13614165527149926465544),(1548,12986944727637813633041),(1549,77378373754333815486283921),(1550,1531292598487195668),(1551,9445602263833815285905),(1552,119861063303365),(1553,1153058408905744568),(1554,15503769766),(1555,86871620378757),(1556,1000352269977598010409617891360),(1557,5192915901097140794543243806376080),(1558,106115557081245),(1559,74959046177398833338679416),(1560,9335070422577039343748),(1561,562996686692261913),(1562,11806208975237504278545),(1563,2398315440155648008200),(1564,732933045004696430901782167560),(1565,8486452634594114191494),(1566,7969822193993922060423),(1567,11363757328497979400217),(1568,9445602261633181393041),(1569,77379554463064067738771616),(1570,1040435979876483207),(1571,136904298799297),(1572,69520245219349387025907865),(1573,65289410679057909577621637),(1574,1071983720074371111),(1575,7969822190145161576581),(1576,77378373727303970311102609),(1577,74960817064825511073480744),(1578,75564874335441879278280861),(1579,106115221569702),(1580,15973802153),(1581,1153060609606951100),(1582,127008760733831),(1583,7969952822025031950489),(1584,9445854492903893090401),(1585,1022420481855627428),(1586,66498779238544706290983045),(1587,1022418282630906004),(1588,1085491218207932573),(1589,1878069770264780853),(1590,16711950552),(1591,8486204919017993150497),(1592,127007888842916),(1593,16912449657),(1594,12953493654),(1595,5030552625516973389041000359534712),(1596,65289853477487868126593156),(1597,990909027352477829),(1598,101167217893526),(1599,127007888842789),(1600,1080943079768596521),(1601,9335178530960543432861),(1602,136905372475576),(1603,15975173135897138167840),(1604,9445602261634188050582),(1605,101167217868950),(1606,8855301943827497287845),(1607,12148007065),(1608,62569327548896197049720968),(1609,132506654875825),(1610,136904298922177),(1611,455615738149967364520397602951),(1612,954848893111279751),(1613,472943571497199703477906046984),(1614,8855337958878606925848),(1615,1711436585461522509),(1616,896320791800758407),(1617,16175128745),(1618,9445872508950126370961),(1619,16175128774),(1620,9187451414198470516884),(1621,4464580475937247068192),(1622,9298059818841827450941),(1623,391853301903335431),(1624,1121520015226871961),(1625,279807093712985176152765308945),(1626,9445872506201682968733),(1627,1139534415078695060),(1628,99136086640987943144554504),(1629,5829873724570430832665),(1630,106115355779217),(1631,123314603042287727034376258),(1632,10330361346456203501573),(1633,9150490368207477612664),(1634,11806425149670160670752),(1635,1657386792460812336),(1636,1153060606586691772),(1637,3023129),(1638,9150454357554480742416),(1639,16107118704),(1640,65289669037080275546341511),(1641,7637744768020833730696),(1642,77380587624847383616520312),(1643,981897982156210240),(1644,990909029500035219),(1645,98967322140813),(1646,186931808477204),(1647,10330469431197724475400),(1648,539803519761609985081052635269),(1649,53199119357155448965939336),(1650,12987016787981905797152),(1651,136904701190294),(1652,10330505466592283009046),(1653,869283249304879120),(1654,12987070831176964505632),(1655,16711950537),(1656,103366241058964),(1657,114859759342597481028755488),(1658,1711436584052072507),(1659,139101174407316),(1660,15034065054),(1661,1085494518890496176),(1662,1135044010395533352),(1663,1116972980930379863),(1664,1153060609605869661),(1665,3579028655863706599432),(1666,99135754568059523376398344),(1667,127008425746628),(1668,108312969494662),(1669,99136086532888357612363801),(1670,11806479192865621934111),(1671,8117288054694178029629),(1672,257506036793989633953746812936),(1673,66525352976425),(1674,136354475016279),(1675,65289410570969868984828037),(1676,72845418376549429549342860),(1677,8486403073003550941265),(1678,1589788262325731336),(1679,14905446628855839596585),(1680,119860593524822),(1681,31435650338658765123092488),(1682,69823472825457920598876313),(1683,19647332235236435579551764),(1684,139104395894941),(1685,563003285439774740),(1686,117110941851805),(1687,9150670547930928717944),(1688,138555176222772),(1689,1035908187637710969),(1690,77380144655278989490167977),(1691,2292169806059659504054935750869000),(1692,139104932954300),(1693,4482939943200919493154118489407621),(1694,11806425149670160539665),(1695,1585335794821406752),(1696,1585335794821242909),(1697,9150485859658302169097),(1698,16712081601),(1699,37783101264017566357487648),(1700,10330469437794794242065),(1701,29319661187924841405341721),(1702,972894630655205523),(1703,235851754471456),(1704,66498484090639526938181777),(1705,1153058959735111855),(1706,139104395894989),(1707,72845455265533977341075596),(1708,1153054009516957872),(1709,229252201357348),(1710,16712081624),(1711,1711436583985127484),(1712,1585320400450560032),(1713,11806208974138261053457),(1714,3578961113414436593686),(1715,1711436585125814325),(1716,1153027618821636253),(1717,1585329197751697481),(1718,515044718680813029445344657553),(1719,614081130122143145027645145104),(1720,136350113136736),(1721,16913318012),(1722,9298280533160209424417),(1723,8302025742199268319385),(1724,6641530511650326749316),(1725,869295894830612630),(1726,851249055560073248),(1727,84627943648308485461057558),(1728,136903694753976),(1729,7969822200040766210183),(1730,76171182090814244267925700),(1731,1585335794821406800),(1732,4612122914324044054557),(1733,139103724642493),(1734,65288783476248604302254213),(1735,140754200207513),(1736,995412629462950021),(1737,34156139369260889183625233),(1738,7969822190145161560199),(1739,1080990367828746281),(1740,9187564009137426866321),(1741,3579051200252807127069),(1742,7674638255618497020040),(1743,9298239993618885378101),(1744,16712081592),(1745,55616491367525793297211525),(1746,15839584452),(1747,6936696433976968110220),(1748,12987016787981905371153),(1749,52896666541324006669254792),(1750,959367887847833733),(1751,1013430876733251732),(1752,5756068777312087449624),(1753,15503769735),(1754,139104932995256),(1755,1540287703248609302),(1756,8486358059002610696360),(1757,732917934022454233872657055752),(1758,9445602261633114284177),(1759,139102516682909),(1760,136905171460193),(1761,77380587377136758519431341),(1762,828761849185149061),(1763,1013430876733325513),(1764,1121513418693836948),(1766,59243416400319521383055493),(1767,101167217877149),(1768,137454457340082),(1769,990910679573217413),(1770,12986944727638283100185),(1771,10330568523584068886553),(1772,8855301950424768430248),(1773,97867676246166),(1774,8117540287063193264261),(1775,1085494518957596873),(1776,127008761307337),(1777,990909030104375449),(1778,4464621008333759127584),(1779,1387155418836803613),(1784,10330415394599735599109),(1785,139102986444957),(1786,812186592599899358982828531782),(1787,761166618121920597),(1788,136902687924377),(1789,1950094376806252576),(1790,15089733919008555704326),(1791,562996687027806228),(1792,1121506821087363225),(1793,1585320401322909727),(1795,1013428677710028948),(1796,9445872508401847091374),(1797,139104396001444),(1799,136354877866071),(1800,7859249837935705792647),(1801,9334863232799689334808),(1802,169334790389813),(1803,1387144422915022873),(1804,8892303534860459868296),(1805,8523368650087397916807),(1807,9187469457737461080260),(1808,77380144857966262831538351),(1809,16644882519),(1810,972894630990479507),(1811,15503753380),(1813,8043730788922128744582),(1815,1153058408301502617),(1816,111225344864159680946511889),(1817,1135039063399170237),(1818,2695489),(1819,111225344864159681416273961),(1820,15435751491),(1821,72845344589573134576918664),(1822,16711688376),(1823,1153054009651175600),(1824,869295894495019144),(1825,16980582581),(1826,11806353092076257116189),(1827,9187437903399185727636),(1828,132506319429828),(1829,1017921280006226052),(1830,950367285595668612),(1831,58337681405931764137042065),(1832,1040432680335081608),(1833,3579028674007997480977),(1834,8301940157860208124039),(1835,12148088980),(1836,126458937524254),(1837,116009618104470),(1838,139104932790456),(1839,1153058408100200601),(1840,126454038454296),(1841,9335065929974743187652),(1842,139104060448988),(1843,139104060448981),(1844,896314743211597958),(1845,7969880750134456926341),(1846,7416419872882549883013),(1847,136903694753945),(1848,1387190607235522613),(1849,139104932765849),(1850,1085487370991116421),(1851,65289853509024612403519621),(1852,981901280825409620),(1853,89464680084040120937947153),(1854,1153027618821611673),(1856,8818579613908676976836),(1857,436895896656142365),(1858,140754200305877),(1859,1062973768954380456),(1860,373889326887302676429458841608),(1861,9335174030110164943016),(1862,15503769769),(1863,1121513417351659677),(1864,1878069770600489028),(1865,206716307120201),(1866,981897982155882520),(1867,1013429776953188487),(1868,140754468847788),(1869,6678482549341814923397),(1870,1139547610761502877),(1871,1711436584387518493),(1872,5030592242923071677556607587352721),(1874,9445863475360981967008),(1875,9887945740058838016004),(1876,136905372639433),(1877,15839035461),(1878,68725986828317),(1879,36573843402994766131306513),(1880,4464580457792821968916),(1881,72846082459332233862955144),(1883,116010825990183),(1884,140754200305865),(1885,37782067953580825005703188),(1886,11806767449630455439392),(1887,9445602263832808644761),(1888,117112149975204),(1889,954862087519248519),(1890,61151627840759837748313717404443615249),(1891,1017930077441392789),(1892,16711950520),(1893,16711688373),(1894,980545229090592852047519023135),(1895,1531292599292960788),(1896,12885893184),(1898,959382182840967316),(1899,1040455772159656070),(1900,229256563695693),(1901,990909030104375444),(1902,1585320401322631193),(1903,16711876801),(1904,136903493492929),(1905,136905372786914),(1907,10330559516384881221654),(1908,16711876777),(1909,124258304303237),(1910,1139548160853287132),(1911,12987016787981436035104),(1912,1135030266232430748),(1913,17181909161),(1914,126457259679816),(1915,101167217819798),(1916,1130524467044843668),(1917,1585320400517603345),(1918,14228070484),(1919,9445746396616225054880),(1920,126458064986196),(1921,16980492481),(1922,2040001),(1923,8523413684433733386406),(1924,12544348980005004877844),(1925,2150158270771006118226982751887364),(1926,13577312602188096593959),(1927,4178612185840249384178319526789254),(1928,15436030038),(1929,1022438075987951764),(1930,1080930438069534761),(1931,1121515609998917656),(1932,9187559531922454118424),(1933,139104932995241),(1934,9150292209824074612856),(1935,1071983717256577174),(1936,12986944727638283100177),(1937,140754200109209),(1938,111225344864159682557190192),(1939,436899197338517524),(1940,121510062096436),(1942,711647910324084761),(1943,77380144655278989489971345),(1944,864777999537676313),(1945,4868293345967529398097962876371080),(1946,896320791397974151),(1947,1153060608667254963),(1948,7822122094977765023765),(1949,99517547618454),(1950,762591013689665894536580317190),(1952,129755526832261),(1953,864795044384989340),(1954,1157562008867749952),(1955,1121500772364001430),(1957,12987070831176964382751),(1958,106114952658996),(1959,1022421581635739802),(1960,113263121064073),(1961,7969822190145161552008),(1962,8707818078075520057476),(1963,563003285440167996),(1964,1531292599292960836),(1965,309519165997544756919495245870),(1966,1126036812013772990),(1967,77378373754329416970010781),(1969,381133865048022566926482073413704879431705),(1970,954875284611965077),(1971,139102449467444),(1972,9187491977934352736390),(1973,6789122482486937550984),(1974,15089914069593136472110),(1975,3568289390562598732611920067987327424508715033),(1976,11806353092076257017881),(1977,55616823417928518548480145),(1978,1711436585126027349),(1979,89464347903039054343864345),(1980,2213847997219260760072),(1981,132506654974148),(1982,8892371094902989766861),(1983,36573585040478146920652820),(1984,101167217688724),(1985,206716306792489),(1986,111225344855152482161532945),(1987,99135754568056224505733137),(1988,1017930627264356485),(1989,8892344072204908544196),(1990,132506654982344),(1991,1035908187637710935),(1992,1711436585125814331),(1993,106114013405334),(1994,32040297616812779986280454),(1995,124807321796758),(1996,106114818711702),(1997,127008761258119),(1999,1135008823070654488),(2000,99516943638678),(2001,1135039610537082982),(2002,14610298723676822274079),(2003,34155733486830477711187985),(2004,16175128742),(2005,9297848146915528573052),(2006,16980123839),(2007,41210530509533317509903960959219826808),(2008,111225344855152482161532969),(2009,9297875169613139968124),(2010,981897982156111924),(2011,855785095411523719),(2012,815237304728928284),(2013,1035947774888738918),(2014,127006546501801),(2015,1135039061654339780),(2016,76171514195251367612326036),(2017,140754200043673),(2018,16980238529),(2020,132504305901737),(2021,139101174235289),(2022,140754468593854),(2023,72845455346594921403482248),(2024,16980582553),(2025,62870636594538024132509831),(2026,7464206540028564911541265600159783),(2028,4888605473991654558326919414390929),(2029,8301958157964865118341),(2030,139104865648760),(2032,1153060607593136285),(2033,12617949353),(2035,116561655931021),(2036,53199193144132843315757192),(2037,127007083274373),(2038,123708011520157),(2039,138553901154391),(2040,8264848494286016135264),(2041,128452537793668148296753200),(2042,10330613552982870097937),(2043,66496823744056356223737996),(2044,9298280511169976664088),(2045,636377351706840182467937607849),(2046,15503597743),(2047,15502729255),(2048,112163072237632),(2049,9445818463005818880175),(2050,702645110525304853),(2051,8744680039376146169992),(2052,6678405983748827086872),(2054,14647012049144898576388),(2055,9445872482560236576913),(2056,111229993457177054635630609),(2057,1013431426018943123),(2058,1135015969090928742),(2059,102761830938006179968761860),(2060,139102449238040),(2061,13577312604388730724400),(2062,127007016165527),(2063,855785095612850311),(2064,139102449369128),(2066,1008893737839919200),(2067,15089819494548301324294),(2068,15975272216736261414920),(2071,1153060609002799300),(2074,9150296695277598482455),(2076,1116980128896811128),(2077,126455917502516),(2078,136353133355128),(2080,76171182090807096301387908),(2083,1153060609606779071),(2084,132504910110884),(2085,136354543009912),(2087,76171181955672715442585733),(2089,12819341489),(2090,57128534180344007165771912),(2091,9187559513783263952992),(2093,16712081639),(2095,8486475161939978813574),(2096,9298055312498387615868),(2097,9150233644881338966041),(2103,633898145569429784218070933654),(2106,1062973768954421416),(2109,1040432680536367254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613595 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc1148a151751 0xbbc6ba816b1a22 0xd9c4cf89290c7e 0x33f40358ec91dc6) (w 0x35cc307850b110e 0x142c4438d31020e 0x2ea64af856712da 0x31b23b3c7cb0ecd)) (q (w 0x12a429c47cb9752 0x393456d80051753 0x33bc3e54cfd8d6e 0xc8c1ae893c8f97) (w 0x14cc2d88dc6927b 0xec451b827e8b63 0x218a1d8c36f0476 0xcac3264a3783ee))) (q (q (w 0x34c61b58da08c9b 0x23026b9c7cb16b9 0x10b26bac8a51d06 0x3b9c60a8111027e) (w 0x1f0450a87750a8a 0x285459d442d8f7e 0x4fc4ac9017197e 0x3c9c7738c150222)) (q (w 0x36943338ada9677 0x1dcc50a85450872 0xe642c882991676 0x2df42cf842d198a) (w 0x10b60fc860f0a76 0x51c33384451b49 0x167e40c8b190db6 0x2664488890f0859)))) (q (q (q (w 0x221c4cf88f71296 0x1c4c5af8d73130a 0x167c3848f230cea 0x26146e0868312be) (w 0x1b345da8b5d1ae6 0x35cc4c28dc10e12 0x2e345ae442d96ba 0xa0622282808b3f)) (q (w 0xaac6158ea50635 0x24461f58429084a 0x2d744948367176d 0x2d745af81b29297) (w 0x2cee3458b5d171a 0x26cc36184571f45 0x1c7c33a8c60976f 0x146c59b906e9857))) (q (q (w 0x179c35a86dd028e 0x31861fe85e90e2a 0x15f6312857d04bd 0x196422286151f2e) (w 0x19f42f381470a36 0xff42f48c2b18c2 0x4ec0a188c10e3e 0x221c48781f9176e)) (q (w 0x2cec1968d73130a 0x2d745bf8b5d1296 0x18963838b5c828f 0x14ec312857b1ab9) (w 0x51e0a38b5d1ae6 0x263a312c577181d 0x115c22f8249184a 0x267c1778b99139a))))) (q (q (q (q (w 0x26144a581f9028e 0x243a0a3c8f71ae6 0x221c2bd8147157e 0x11d45ae8d730a76) (w 0x243e3848dc0828f 0xdb46b989850d9a 0x1b0c4c7814716ba 0x5b20a3cfef085a)) (q (w 0x5b60a38b5d1332 0x10b60a38b8516b9 0x185c7f38237080d 0x252e30782bb1b4a) (w 0x3c4763822914c1 0x5c46734a618a76 0x2bfa0b8c14716ba 0x14ec530894b0b26))) (q (q (w 0x2b6a4a5c60f065a 0x5c44a58439155e 0x18c44c7860f0da2 0x22941308ff912be) (w 0x35cc34589851792 0x5b45ae8147085a 0x3d4c554416d910e 0x221c6fc816c82e3)) (q (w 0x35d20b6cb5d028e 0x35cc4c2820f040a 0x3d4c01890609297 0x12844a58c030fea) (w 0x257c0428577093e 0x13cc284850310c6 0x221c6b9898502da 0x2d740a382611ff2)))) (q (q (q (w 0x9847fc86cd0b3e 0x218a0b6cb5d028e 0x79c0f28929061e 0x3ecc02688c1050a) (w 0x22c0e98c4b02e2 0x24a4580886282e3 0x4e40f981f1005e 0x1fd47a98171114a)) (q (w 0x74c04585771806 0xa1c5058c508273 0x23044318085061e 0x7cc0ed81f11252) (w 0x9847fc816d0d8a 0x26145ae8147110e 0x2a2475f41719ae6 0x1fa454d81a6893f))) (q (q (w 0x3dcc40c860f149e 0x18c443188c1131e 0x37dc0fd81e7150e 0x26644cf842d1252) (w 0x9847fc813912be 0x26145ae8147110e 0x51a09cc53b1ae6 0x218c6cc8fef04aa)) (q (w 0x2d740a3888703f6 0x229409c8d73130a 0x10b6196816d02e2 0xb440f28d9910c5) (w 0xc4424f8bbd1182 0x4e421689290e72 0x221c1968d73130a 0x2d740a382611ff2)))))) (q (q (q (q (q (w 0x5c4452816d03a6 0xcac52787e88273 0xff4509901f0512 0x5b609d81431182) (w 0x26cc36184572029 0x24a40fc836b02da 0x41c0a38d73130a 0x2d745c28b5d0272)) (q (w 0x34c45ae4139828e 0x2cca09cc139028e 0x18c44c7860f149e 0x1b420b6c99f12be) (w 0xddc0b686cd1ff6 0x4e40d98999003a 0x3fbc29d814716ba 0x51c0d983771b42))) (q (q (w 0x3eaa09ccb5d0272 0x135c06b4147829e 0x1114803861482db 0x43a7859882e3) (w 0x5747cf8f8085a3 0x174c0a343778252 0x4e44bd414786ee 0x51e0a3837792da)) (q (w 0x25c21e2c3c51b85 0x18dc481842d852e 0x167e12a8e40893f 0x33b23f4c1f91a7d) (w 0x29d44038841097a 0x201a25ec1f9142a 0x14fc25c8ced1db2 0x3d9c09c81f9097a)))) (q (q (q (w 0x99a25cc9011206 0xb0c21f806b0036 0x1e143d08d1f1ee2 0x305481380f70fa2) (w 0x1f1c3bd879719e6 0x12e40fc88fb1212 0x33d42a181050a7e 0x240c7b389010272)) (q (w 0x6c4088d3e8037 0x240c7b3813903f2 0x286c69f401b9202 0x4e40fc801b1082) (w 0x2adc48089031ece 0x7e44808f670272 0x32fc5f5401b9206 0x14240f285f881ef))) (q (q (w 0x20c450d85ee820b 0xb0e0a183b884cf 0x6e29d85a10035 0x3e9221fc76f1d99) (w 0x6c48244b98ede 0x23e447f857113ce 0x1c5225ec6c51e9a 0x1774358815f1116)) (q (w 0x57e39b8ee30cea 0x157a3c2c4591a09 0xadc56547a1889e 0x157c4e5892f0526) (w 0x30945428e268feb 0x9b47bb82490452 0x218e0358acd15c2 0x339c1b58bef2039))))) (q (q (q (q (w 0x2ffc31888fe914b 0x22944838ee90ae2 0x104410b8b42914b 0x213c279861720ea) (w 0x1a5471886990c9e 0x104646e863f05de 0x223c208866d053d 0x218c3e0881d08de)) (q (w 0x3d3447c82ef0c1e 0x12f431f85710d8a 0x2374285886d0366 0x2e5a14fd03b114a) (w 0x31b2208c1430a0e 0x57c486429f853e 0x57e481903b053e 0xa7e25284af0ba1))) (q (q (w 0x243225ecd5d1219 0x23e40fc8d5d16f2 0x57c48286c51e9a 0x1a7448648a580d6) (w 0x1e5c6e08da50a62 0x11dc2fc88110ef6 0x1b2c452893908be 0x240c21c81f911f6)) (q (w 0x24143628f4d11f2 0x393223bc47502be 0x155c2af888f025a 0x10e423b85930b4e) (w 0x23e400d890104c2 0x24140d986c51e9a 0x2d847da447782be 0x213c79484e10a3a)))) (q (q (q (w 0x15403284a1093a 0x3d3447c801b1202 0x57c48281b30d8a 0x387c3f88ec08a63) (w 0x1adc55e8e4c8d3b 0x1de43e2846e8fe3 0x3c437d816b111e 0x128402387f10ab6)) (q (w 0xbbc34e8f290efe 0x6c480826103f2 0x6cc3628f4d11f2 0x11be298815f120a) (w 0x10e423b88ff097a 0x12f677488dc88ef 0x1b8c6fd447788ee 0x18fc4788fb10fbe))) (q (q (w 0x3ba446e803b05de 0x7e40ae81b30b4e 0x11dc3628f4d11f2 0xee0af89050a06) (w 0x20245668d0b0979 0x23e40fc803b1662 0x140c23b86c51e9a 0xee486815f120a)) (q (w 0x6c23784471201 0x1b147a688f90366 0x23fc486815f120a 0xee6ae84bd0076) (w 0xee01d8a9d0da1 0x7cc1d485a7180d 0x11de4ff8e0288df 0x54c3268da3104d))))))) (q (q (q (q (q (q (w 0x213c455888f034e 0x74c0fd81e703e6 0x2a6c336870b0bea 0x1b3440c860f1b82) (w 0x16843628f4d11f2 0x6cc01d856f1202 0x57c482890d0a06 0xbbc31f903b11fe)) (q (w 0x23e454e8da1121a 0x57447f86c51e9a 0x1bcc67341a79206 0x241c298c60f097b) (w 0x7438f890d0c62 0x69c46e8a2f0d9a 0x24242b789031202 0x7647f803b0d8a))) (q (q (w 0x19b471b88631039 0x18fc17785031b82 0x243425e88dd034f 0x3d3447c89051dc6) (w 0x57c43688ff0d8a 0x13d422c8ad28ab7 0x74307855a8c9b 0x339a00ec9032076)) (q (w 0x279c00d88dd0276 0x23e42bb886d08ea 0xec00e86c51e9a 0x241c0af89050366) (w 0x8d4736455b93c2 0x1aac80f8157104e 0xdac1fe825519ce 0x2784483801b11ba)))) (q (q (q (w 0x11dc455857710da 0x11d44f385a10ab6 0x6cc01d801d1206 0x3d3447c815f120a) (w 0x1c2c1a844778d8a 0x286453486b91de6 0x11dc22b836b04aa 0x6c46e89e1120e)) (q (w 0x11d42bb89e710da 0x57c482803b003a 0x1b140d98f4d11f2 0x7611b884c8037) (w 0x2d1c04780271e81 0x9fc7288305055e 0x13c3558237003a 0xac200ec2551d1a))) (q (q (w 0x169c6ea401b8036 0x2c6458b403b8a06 0x47c3dc408f8532 0x6ce620891082bf) (w 0x238a158c7291696 0x1c8c60f44779d02 0x174c3f089aa8ab7 0x25e435f842c8d57)) (q (w 0x1bce2f08d20885b 0x1b5477685b30b86 0x1dfe5c1801a8df7 0x29423dcc8cd12e1) (w 0x170c69048278a4a 0xf0400d484d8b66 0x12fe25f8b648783 0x3e02379c5dd0de5))))) (q (q (q (q (w 0x20f47f4484f86be 0x5c753486d985a 0x335a00bc2a50336 0xa5c00d42a59efa) (w 0x22962de87a0911f 0x3f0a455c5a114c9 0x39bc2bb895b0e72 0x2336765801a8e73)) (q (w 0x228246ecc4712b5 0x367a47ccd691d3e 0x25a44bb80131882 0x23cc7fa885f06ce) (w 0x29d43bd884111f2 0x4e42d085430fee 0x25dc4b481070026 0x260444186cb0ad6))) (q (q (w 0x1ce446e895b0e46 0x46c33948cd919a 0x4b44e948dd825a 0x256c5e5896891f3) (w 0x1eee08387ba91f7 0x22f2466cd451199 0x3fd40a1885f0416 0x1dec5c288f315f6)) (q (w 0x267c2d08ecf0fee 0x23ec0e981070026 0x1ce46a28883119a 0x23ee1b38ecb0036) (w 0x25a407f81431d75 0x308c45088bd133e 0x1cec10c820d012e 0x23340e988fb1302)))) (q (q (q (w 0x6c39c8d451106 0x30fa39cc3671d96 0x1ce44bb48cd940e 0xe7c19947399a8a) (w 0x5fc03a867291f7 0x16f451d48ff9a2e 0x240e23484969203 0x189a482c32b0ce5)) (q (w 0x41c76746278e72 0x241648283528e73 0x21b2483c9ab0035 0x6a484c07d013e) (w 0xd6c77b490d86b6 0x24be0a7867286b7 0x3ce220ec0650839 0x3c4249cc01b16a6))) (q (q (w 0x119c7c5494b8d82 0x26ae36088989333 0x26ce022804306ad 0x25c2480c5651201) (w 0x1afc41389d38d82 0x6a413cbd10c4e 0x169c44b49e19a5a 0x1b044b749e78b42)) (q (w 0x185c226866a93ff 0x281e123860f1c4e 0x2a5c26a81d3080d 0x3a1c32788710cd6) (w 0x28f250cc01b074a 0x20b4206441f883e 0x18fc5f38cb8905b 0x183c1c8866d0a06)))))) (q (q (q (q (q (w 0x68c248841e945f 0xe6e1cd89b88347 0x36ca20fcbfb06ed 0x22da248c25d1942) (w 0x21da51dc89903fe 0xe9455d4a4f863e 0x140c177882c94a3 0x112c4738969129e)) (q (w 0x69c474494f88a6 0x3e6c4a8897714c3 0x114c6834a698c1e 0x2a16307894d15e2) (w 0x26ec4ed85e71165 0x7e466281a70f7a 0x3d479e47bd874a 0x179c4544a878666))) (q (q (w 0x2a1c3d489bb13b6 0x1ea61d287bd11c2 0x36cc4af845714b5 0xa5c00d860f1f36) (w 0x1ef647b905b133e 0x183c5f28a850ce5 0x238648786ca9153 0x206c29ec53d161d)) (q (w 0xe9443a859d1516 0x167643b85a105de 0x2ff467e8243011d 0x3ba414b860f0896) (w 0x2b3423d481b914e 0x38dc56d881d0872 0xeec281863f0952 0x15bc78c89ed10d6)))) (q (q (q (w 0xe4433686c50a76 0x24470905b0c1e 0x11ee6d9845708da 0x36cc23d860b0af5) (w 0xd4a23dc8e10bda 0xdb40a786cd0e16 0x182e195860f0722 0x1b6c40c82511d29)) (q (w 0x19cc305857b17ca 0x183c2f6829708f6 0x221a23dc8e120b6 0x12f423d490f883e) (w 0x944006447b8c1e 0x183c5f286db1032 0x352c4ad4251852e 0x1ef43d488bd11e6))) (q (q (w 0x29a422b83bb0bce 0x19cc01b8db308da 0x15ec503829b04a2 0x6c25e847b02ba) (w 0x416c30785ed052e 0x14dc6e8446d91c2 0x3ac7a3447b8db6 0x199c3ff808f048e)) (q (w 0x342228da51c4e 0x183c40c88a708f6 0x3a1a075c32b052e 0x3ac339447b8cd6) (w 0x183c2368f9b01d7 0x2d644b4446da0b6 0x69c4af47a9933e 0x23de59f87bd91ee))))) (q (q (q (q (w 0x32741d281fb1059 0x1cc447b890f108e 0x8f432783910cda 0x15bc14b801b1c4e) (w 0x3694333808f0a72 0x2fb4315825b08a2 0x416c3078003094a 0x238423680050952)) (q (w 0x32045e98aa28e63 0x23cc42f83a515aa 0x8f41148731133e 0x92414b801b1c4e) (w 0x199c04785390ade 0x18ac12d84511b4a 0x183c00184a517da 0x11b400284a920b6))) (q (q (w 0x7243ee473191c2 0x323439880db01aa 0x945f6862b04b6 0x114454d8e27047a) (w 0x17b430784a50676 0x11b4001905b0802 0xb642f380068393 0xc307839109e2)) (q (w 0x1396272852c85b3 0xe4427282d901a9 0x220a16cc5ed0c1e 0x167443544e58f52) (w 0x2d644a744f1921e 0x13c40fc87bd074a 0x2bc41c8866d09ca 0x9c52586170c9e)))) (q (q (q (w 0x183c0e48adb1a12 0x11b4001800520b6 0x1bb2278c2970036 0x107c18f85a116c6) (w 0x342430b864f09e2 0x72456d8af10872 0x416c30782970036 0x7262368003000a)) (q (w 0x188c4358a1910c9 0x6c20085a116b2 0x13c6453808e883f 0x107c43b8bd911cd) (w 0x3694121802f0c9e 0x112c5fe84e506ee 0x7242bb856b1fd6 0x183c82d88e108da))) (q (q (w 0x28140e4c2970036 0x35246658696883f 0x22da236c2ef0a12 0x1dec0ff8f710972) (w 0xe8441288990f8e 0x24cc41686970746 0x11b442c81f905de 0x1dbc51d44b9820e)) (q (w 0x24cc3bd87591c2e 0x13943fb854489cb 0x140427c8b1f0fc6 0x1c2c18f330972) (w 0x10042f68ac10916 0x7e4499801108ea 0x2584083846d10b2 0xe642c8446d8cda)))))))) (q (q (q (q (q (q (q (w 0xa6441686d907ea 0x18ac24d825b09e6 0xbbc0fc841f08da 0x9432790212032) (w 0x2ff46d28cdb0486 0xf7c1c8866d0896 0x6c30781c91606 0x183c7cd80eb052e)) (q (w 0x1bf212dc1c910d2 0x286c416839912ea 0x254220fc6971046 0x14c48109019034e) (w 0xa5c0e483df04b6 0xa5c1ef897312ee 0x69e0e48fd10392 0x96e2988a6112a1))) (q (q (w 0x11b62b58ee914d5 0xf7c43c825b12ed 0x2fec23682970392 0x7243078297034e) (w 0x1cac78d81a2834f 0x68e14b81c9034e 0x15ac39f87031151 0x2efa0d3c60f1f36)) (q (w 0x115c09b81c98a92 0x1c0c12888a91b66 0x237c03586cb150a 0xf7c0d389170a62) (w 0x183c1c8829702ba 0x2b8c349425b9032 0x3694593864f04d6 0x1f9c31584530492)))) (q (q (q (w 0x1b245f2849117da 0x19b4307870b0e06 0x11b640c89170c7e 0x193c6ce8cb310a1) (w 0x2514593833b191a 0x17ac5788bcf004a 0x37443f385330a9a 0x2a6c453863f17ca)) (q (w 0x20645f6862b0692 0x237c035846d0d9a 0x69c48b85030a62 0x183c1c889250bda) (w 0x1b6c5738cd688db 0x115c0e444b99632 0x11b40018db30776 0x229c12d84b917ca))) (q (q (w 0x14c446f806b1032 0x5741ef81a7122e 0x7263078391052e 0x369467e8667011d) (w 0x245c2f38cd7088a 0x249430788df145e 0x96e4538819052e 0xdac25e801d070d)) (q (w 0x180a1ddc60f070f 0xbc40d809f191a 0x3ac453860f17fa 0x1dac1cc89171f36) (w 0x1eec02a806b1122 0xeec46f825b0c46 0x3b746d488ad10a2 0x28543ed881f100e))))) (q (q (q (q (w 0x24642d087390fe6 0x5741ef89290392 0x249430782970036 0x1f6416c885081d7) (w 0xb4228864f055e 0x389c30b8439004e 0x2dfc48b89250486 0x182c3f388cb11be)) (q (w 0xe44366870b0922 0x3ac437836d0c1e 0x11ec5d4808e805b 0x4c30588a7005a) (w 0xdb45fd831f1196 0xa5c30780eb10de 0xb682d81a31236 0x3ae5d08ad51701))) (q (q (w 0x2242016cf050059 0x296461f8339074a 0x6c49c816b0ee6 0x7261d28a768347) (w 0x10340ef85e71171 0x254c31f88630f82 0x7244b181a71842 0x247443d82ef074a)) (q (w 0x1c844c288eb1302 0x3c141ca8a051032 0x69e36582970036 0x2a14254853909e1) (w 0x91c002860f15b6 0x389c14b8da5056a 0xf7c396896e8487 0x10e40d3841484b7)))) (q (q (q (w 0xe54365825b0486 0x26120d3c2970c1e 0x13ac7b442438f96 0x2bc4128867285b3) (w 0x10e40e48963089a 0x247414b801b0c1e 0x1a520e4c2431e0a 0x254c31f8863103a)) (q (w 0x369471387350c9e 0xa5c3078db30392 0x260447582ef0cda 0x2fb20e4cf05123a) (w 0x1400185390ad6 0xad412384a9011e 0x183c6d28e2715b6 0x9464538819052e))) (q (q (w 0x11fc45c90290fbd 0x3084035863f0bce 0x10e4243857b12a6 0x21ec0e4845704a2) (w 0x69c4758981123a 0x183c20a88191e0a 0x410425481368393 0x206416c80090006)) (q (w 0x15c42b3860f082a 0xb66003904084a3 0xe46527862310c9 0xe4479880eb0345) (w 0x6c426886170452 0x2e740738e4d01a6 0x2fc0768539000a 0x1c3c2ff85e50d7a)))))) (q (q (q (q (q (w 0xb6419d85fd0bf6 0x18ac6d983490bba 0x159c2b88ec904a2 0x206420a88a70392) (w 0x3c1412181a70c1e 0x39e14b801b005a 0x1f5c61c8fff08fd 0x18fc03583790f1e)) (q (w 0x70a075c97711d2 0x1f04076ccc503be 0x15c44a8863f10c6 0x21e44b783a505de) (w 0x39c48d897711d2 0x69c78282970036 0xaea073c02d0486 0x2b6c33384d51a4a))) (q (q (w 0x105438582971b4a 0x68e1b686cd0c1e 0x216a0e4c8731209 0xae43278c0b0fb2) (w 0x9c23d8617055e 0x3f9c0e484510066 0x18ac12481a30872 0x1c2c2488ff117da)) (q (w 0x188c40c84151136 0xc7c36688eb1302 0x27bc2ba8bfb16fe 0x183c12180e706da) (w 0x69c78282970036 0x4c4b740e7805a 0x68e2ba8bfb063e 0x6e436b86d90405)))) (q (q (q (w 0x171c19e8005036e 0x332444c8f6508aa 0x3f9c07583990746 0x3ae4a889610872) (w 0x29642e38d0f0671 0x30dc3c781d31132 0x336c017826f1a22 0x3ac7138c310452)) (q (w 0x2544083806b0c7e 0xbbc2b3857112c2 0x25dc474887912de 0x68c1ef825b1236) (w 0x6c30781a701ce 0x416c0168f05052e 0x158a016c60f070e 0x1edc00740e79672))) (q (q (w 0x304c00740eb98ca 0x148430641a39bba 0xdb41b3886e834f 0x80e1d387a2836f) (w 0xac2128c1df0585 0x159c64a425b8432 0x225c0098898852f 0xb9c16f84ba8563)) (q (w 0xb0e0f38d0d081a 0x248c206897f127d 0x1d6450d87bf1086 0xe940fc87b114b2) (w 0xcee1f583c485b3 0x6ca19ec1431811 0x1e400741b38e46 0x3e0c38d95029e))))) (q (q (q (q (w 0x48c2b7820f1c8e 0x3e00781808693 0x6ba0c0c3e91f6d 0x81431243798b1a) (w 0x173c73c4387810e 0xf7c4a843918b76 0x2ebc51f439592be 0x4c76781388777)) (q (w 0xc9c08e8344878b 0x1c6c887a0868b 0x11461798e52882b 0x2a2a22ac59715d9) (w 0x11b62d083a50a7a 0xc2e2e185bf0615 0x11ee60f88491835 0x8c223fc5331801))) (q (q (w 0x140c2374205840a 0x173444c423185de 0x143474b8e2a890f 0xea444c44918a32) (w 0x2c55843a99236 0x171480985b50973 0x12e600684b8897b 0x1e120d3c217034d)) (q (w 0x38aa22cc459137a 0x15ac4a844d18016 0x15ac4af44d592c2 0x162425c44e586ee) (w 0x1c5c46a86fd0a63 0x198c37945398daa 0x12e22a6c9df0a7b 0x12e22bbc5bb0b9e)))) (q (q (q (w 0x25822c1c5b70b92 0x146425c459196b2 0x5a407a805c8b3b 0x3fd44d38da88b77) (w 0x3fc3c686128b87 0x17ae2ee84b88b9f 0x17aa301c1a71dfe 0x182e110860d0a42)) (q (w 0x1242312c1d517b5 0x16c46e384a10a6a 0x307409c4697888e 0x17140d346bd8026) (w 0x7fc0a98da28d93 0x1b6e2e68ddc8daf 0x2f46ec84bd0371 0x9c1ff80db0176))) (q (q (w 0xffe04f81ff0062 0x6a381c2af1e81 0x1b0c47443bf877e 0x37d2387c02d11da) (w 0x48c76a47318ca2 0xd2e387834a8ed7 0x1c52097c12f0035 0x3682387c67d1c42)) (q (w 0x2f5a3c2c01b06c2 0xe945e6405d80ba 0x172c226855e8f1b 0x486090801a8f1f) (w 0x2c6a3d0cba50035 0x6a3d1c5010ca2 0xdb46c14327864e 0x1ede2cb8b2e8f53))))))) (q (q (q (q (q (q (w 0x22923decb910035 0x6a093c569024e 0x13fc241437186e2 0x1df40d24483897e) (w 0x6a0d2c5ab044a 0x8cc00d42258792 0xd0e1a1801a8467 0x6a11fc23f0035)) (q (w 0xd8400d43418682 0xef61de801a86c3 0x6a094c1290035 0x26b400d4347868e) (w 0x4ce19681328793 0x6a08cc1190035 0x47400d4115822a 0x496092801a823b))) (q (q (w 0x6a1b7c36f0035 0x8e400d437586ea 0x12fe4e8801a8473 0x6a1aec35d0035) (w 0xc8c00d435f86be 0xc96192801a8647 0x6a11dc23b0035 0xcb41c142418482)) (q (w 0x91e19682468707 0x6a27fcb6b0035 0x2c4400d477d973e 0xede1db801a8faf) (w 0x6a3eccb770035 0x31d400d47e796be 0x2066647801a8fe7 0x6a40dcc5f0035)))) (q (q (q (w 0x2b7c00d481d972a 0x20b6645801a9047 0x6a424cc7d0035 0x306c00d485f9822) (w 0x21a6631801a90c7 0xf5a435cc670035 0x33dc00d43d7865a 0x21de678801a90e7)) (q (w 0x6a3f5c7eb0035 0x231400d489793aa 0x22a66e7801a914b 0x3a2a462cdc50035) (w 0xcb41e948cb865a 0x1d463a8801a87a7 0x6a46ac32d1c99 0x2bdc00d48df9cae))) (q (q (w 0x239e747801a91c3 0x3b0a475cd8d0035 0x4c400d48ed865a 0x23ce79d801a8263) (w 0x3d0a2e9c5d30035 0x262400d48f7865a 0x243e7d0801a920b 0x6a3a0c7410035)) (q (w 0x402400d491d9f7a 0xfde1fb801a9247 0x6a49ccfe30035 0x236c00d4937926e) (w 0x253e523801a91b7 0x30c24b1cfb90035 0x1ed400d4975865a 0x2616775801a8f6b))))) (q (q (q (q (w 0x6a029c32d00a5 0xcfc00d49899a6a 0x26b61968e12867f 0x6a4dece9b0035) (w 0xcb472549d19c86 0xf7e19683de93ab 0x101a4f7c32d1af1 0xcb439a4407865a)) (q (w 0x278e19689e28e6b 0x6a3e7c7cf0035 0x353400d42238446 0x2866521801a940f) (w 0x6a517c32d19b5 0x1a8c00d478b8f16 0x1e463c8801a8d47 0x5224dbc32d136d))) (q (q (w 0x3e0400d4149865a 0x916122801a9477 0x6a0cbc32d032d 0xcb4584412b8256) (w 0x291e6d6801a9487 0x6a15dc32d0575 0x2dcc00d4a4b9962 0x51e0a3801a94b7)) (q (w 0x1fc234ec32d0d39 0xcb43fa47f1865a 0x24f649e801a8feb 0x6a355c6ab0035) (w 0x2afc00d442d885a 0x1f363e6801a94c3 0x6a427c84f0035 0xcb463c4345868a)))) (q (q (q (w 0xcb6196839494d3 0x6a1b9c3730035 0xd6c00d43958762 0xec6717801a86b7) (w 0x151200dc47b0035 0x1f840be4015802a 0xb44b2447b86d2 0x44c3e44a6b92d6)) (q (w 0x312c72a87e11006 0x183c5fe4a77843e 0x2a1e09d87f2950b 0x4040e9862315f6) (w 0x26ac2d5821f10f2 0x258404b83770432 0x247648e894a8203 0x280a49bc101126d))) (q (q (w 0x42c3d54a039912 0x2a9443c4a899052 0xddc3118a9b9356 0x209a54ec961012e) (w 0x8b417a826f0c7a 0x3fb421388e905ba 0x26ac080872907d6 0x1e5c04b83770c46)) (q (w 0x285400a8a890732 0x2584419810b1052 0x23a217aca9d002b 0x252c7f686791e2a) (w 0x26ac17a8a898d8e 0x25c1bb89610c46 0x188c54489aa85eb 0x2a2604b837712c2)))))) (q (q (q (q (q (w 0xebc58f82c516a9 0xb7434a869b09be 0xe7c2cd86e3084e 0x3b642a185450732) (w 0x41c50a86bf0666 0xbd408089730c7a 0x20cc3ac87971052 0x1ca4544882f103e)) (q (w 0x26ac7f688e907d6 0x25c1bb89610c46 0x171428f89ae85eb 0x178423a8d210afe) (w 0x177417a8977104e 0x188c4d581010d8a 0x57404b837712c2 0x34842ef88b685eb))) (q (q (w 0x3bfc42c851f03ba 0x137e39e87430c1a 0xeac115829d0131 0x77417a875f0ca6) (w 0x22dc5828d7f201a 0x3fb400a85e511d2 0x24cc31181071356 0x327c41987590ef6)) (q (w 0x20a404b8377137e 0x244200ac9611d26 0x2661f5890d10c6 0x26431180151535) (w 0x25c1bb89610e52 0x120200ac68b0202 0x5214ec26d189a 0x24dc474401584c2)))) (q (q (q (w 0x3fb44d54653802a 0x5447486530c46 0x5604b837712c2 0xce2329ca0914ed) (w 0x26e44b047438456 0x218e54488330eb2 0xddc43183ab05e9 0xd9432942f5812e)) (q (w 0x188c4d582f510f2 0x25c1bb89610bda 0x200a00ac01512a2 0x26217ac15902ae) (w 0x1a2c00a891d0e52 0x171469040158202 0x2bf426f85dd0bc2 0x23a403581070c82))) (q (q (w 0x24d46b488790afe 0x236c23a86231356 0x544bb88270e7a 0x258404b83770202) (w 0x220479740158d8a 0x26658281dd10b2 0x40661684172005 0x134c26c8a2f0c39)) (q (w 0x6e432c8100882f 0x22dc04c80f1082e 0x1784690851f0bca 0x542e083eb0bba) (w 0x35a4474893510f2 0x20cc3ac873d0432 0x25dc4138c690d8e 0x40630988788133))))) (q (q (q (q (w 0x226220bc1d51609 0x40604b897b0202 0x40410f856917e5 0x1b1c41987590de6) (w 0x26600a89770132 0x25c447483631325 0x40623a86350c82 0x2664bb88270132)) (q (w 0xf94114813b1b75 0x1e5c40e83430cfe 0x2c1441980f10ef6 0x19c48683231f06) (w 0x1dfc127839480cf 0x23a419f83e51312 0x88443c885900ce 0x236c44c81d3043e))) (q (q (w 0x40404c89e10646 0x25dc39e8015104e 0x16e42e584b880cf 0x406789861a8133) (w 0x3eb47e68c5b0a71 0x2f0a19fc72f0daa 0x131c30e43958802 0x2442269c6590d5e)) (q (w 0x49c30587e1079a 0x177415584b90b7a 0x1ca42f084250852 0x1a2c2b4836507d6) (w 0x100453d801500ce 0x1bc44bc406792de 0x25c2033c96f00ce 0x3f7226fca6b0026)))) (q (q (q (w 0x182e67789a1196e 0x18d60388e771291 0x182c3708fc12095 0x288c662460b9202) (w 0x1436286859c8ca7 0xd1a2cec7650195 0xbcc59e467f8452 0x26bc266904a8de3)) (q (w 0x209e6b6877e899b 0x249a431c86b0c31 0x14246b7486b82c6 0xf8c430488189e6) (w 0x220610085091102 0x1e8a101c39d0405 0x1324429439d8b4a 0x8c21947a38b12))) (q (q (w 0x14d424884971486 0x371c22386971b5e 0x189c49244918b62 0x4941ba83468c4f) (w 0x4e60098138868f 0x249c31d82a51249 0x26ac45142a5805a 0x6e1b8801a86eb)) (q (w 0x263412a801d14a9 0x5a00ec3630d86 0x3343a384550ebe 0xbc4230843b1716) (w 0x218402a8b6f03ca 0x8441b2800f030e 0x3ec7ac88a3110a 0x2b3474181070216))))))))) (q (q (q (q (q (q (q (q (w 0x3c44478765142a 0x263440888071012 0x140c36185ef142e 0x251c4ca899d0072) (w 0x17b42bc81390b42 0x7447a84750a76 0x7633c898c802f 0x260a00bc6c3002e)) (q (w 0x4e201cc017154a 0xe445181878c46 0x174c4648f988073 0x7201cc0390646) (w 0x6240da401d8d86 0xccc26680e10732 0x29644ca85630876 0x164c2a287711376))) (q (q (w 0x86409c85430b36 0x1dcc50a86bd1146 0x50c08388f51afe 0x167c3408f5081c3) (w 0x18c44c68c591d1a 0x26740708363052a 0x5c4c18995003a 0x14ec01c857f110a)) (q (w 0x223c707401788ea 0x5f200bc6c1002e 0xcac7cc401d9e3a 0x21846668ce28073) (w 0xde40dc40e18526 0xa5614983c30313 0x25e219dc71d0675 0x176477f4017802e)))) (q (q (q (w 0x39221bcc4a5095e 0x312c3f044cd888a 0x1e5c17289768b37 0x207c4188b451066) (w 0x2b22cfc641105e 0xfcc0e840ad8056 0x121c4bd45d985ea 0x25da243c3a50746)) (q (w 0x11d426a86531aba 0x23a40788961090e 0x1a5e4b084470d3a 0x3724001802520bd) (w 0x1354016869714d2 0x1a5e4b0844708ea 0x1ba46b384c30ca9 0x1a5c4a844c3874a))) (q (q (w 0x1a5e11d861c8cab 0x1a7617e821b0841 0x20da3afce750941 0x142c4bc47718452) (w 0x102658e8408906f 0x236e4bc8b7f12a1 0x3012488cee912f1 0x8a4547491d83e6)) (q (w 0x36d4189897b050e 0xe8c084891d12ee 0x145c3ee49358b46 0xac21e86d701a2) (w 0x8a454780f108f6 0x25ec14383a50b42 0x83c6da83131b32 0x3c5c04289351132))))) (q (q (q (q (w 0x246c46d891102ba 0x25e441b896f0702 0x3a440f38a24887b 0x373436b8439116e) (w 0x83c042847b047a 0x8a43c4447b8b42 0x47c0898a8f1006 0xe942d0847b01e2)) (q (w 0x3c5c04289351132 0x25e41c0891102ba 0x10f44bb85031236 0x10f641b896f11b6) (w 0x25ec4bc838114f1 0x14b4347443d887a 0x27c4e584af0952 0x14001811f0dae))) (q (q (w 0x29e44bd411f841e 0x20dc4b785a108f7 0x25e44888f170702 0x3aac587478982ba) (w 0x2c6c60c864f100e 0x24d628281fb074a 0x364c3278e9d0799 0x25c478d89770c62)) (q (w 0x216448d8979005a 0x20dc4b788db087a 0x2bba1e6c7890fc2 0x1e241e6897b074a) (w 0x2164282891b03f6 0x20dc4b788db087a 0x168411e8934879b 0x3c5c1c083cd08f6)))) (q (q (q (w 0x246c0ae89791222 0x25bc46d843d10b2 0x22ac4bd43cd906e 0x226448e89771b6a) (w 0x21640fd8505079a 0x5744888f17087a 0x246c1c0883712de 0x29021e6c8db12f2)) (q (w 0xc8c09287cd0fc2 0x24f43f08a3a887b 0x25e41c083cd087a 0x25e41c08e3c879b) (w 0xe5436643cd879a 0x29941e0443d8e5e 0x298c2d18505067e 0x1ebc44c88591e2e))) (q (q (w 0x25bc0ae82110436 0xcfe4bc81d3106e 0x199450f83991a71 0x107a1e0c7171d32) (w 0xf0433685f51a02 0x1c5c36a841f8a06 0x25e401689710c66 0x246c177883712de)) (q (w 0x11ee4bb83cd11d2 0xcfc23d8a630d95 0x25e44bd871703a6 0x168e6ae8978867f) (w 0xcfc2d1817b1b69 0x32120bdc97912f6 0x66c784433f872a 0x28544df8a91019a)))))) (q (q (q (q (q (w 0x1a440888070eca 0x18cc53185f91716 0x25dc6c082f10a12 0x21644b089e7067e) (w 0x86c3918e5f1132 0xb44b883950422 0xf34474883712de 0x33122d1c97903a6)) (q (w 0x1b422fac3a51002 0x5742fa87899e2e 0x246c41b896f03a6 0xf34474817b0b46) (w 0x174c3f047af92f2 0x22ae0948a3b1003 0x17e41d48c871021 0xf643ff85031152))) (q (q (w 0x25e45bf86ab12a2 0x246c1e688e905de 0x258441b896f0b42 0x168c0e987af1156) (w 0x5ee4bc836d02f6 0x25da2d1c7051b41 0x5ee4bc817b0e0e 0x144c61d80ef1005)) (q (w 0x54c0bd83cd005a 0x3be4bc836d0dae 0x2f140f383fd116d 0x2b721e0c7170782) (w 0x54c1fe8a0f05aa 0x11ea289c36d005a 0xf0428988b703ce 0x39745318db512ee)))) (q (q (q (w 0x20dc4b7897906da 0xf061e6840111d2 0xc3430e84cf080d 0x11ee71d8659014e) (w 0x11fc6548c130fe9 0x258478b83490246 0x25bc0ae85930b42 0xdb44bd817b106e)) (q (w 0x3bc45b417b92f2 0x17d45ab81e701e2 0xb8c42c834912c2 0xbbc237889902f6) (w 0x36844a889770a06 0x25ec1d2836d16fe 0x20dc4b789790782 0x3be1e6840111d2))) (q (q (w 0x25bc0ae85a10f11 0x5ee4bc8705106e 0x3bc4bb85a312f1 0x168e07785d28a27) (w 0x22641d481f30811 0x241c51d83d90242 0x10040bd85a30fc2 0x25bc4bc80ef0e0a)) (q (w 0x23a428982ef106e 0xf044bd40ef879a 0xe5471e40ef81de 0x25e4077891b02f7) (w 0x3bc362842c81df 0x25dc33c894a8753 0xcfc4bc43c19236 0xcfe4bb891b0782))))) (q (q (q (q (w 0x2d221e0c4871235 0xf3608b87610ada 0x1eaa204c2e10ce1 0x1384268442d875a) (w 0x111c30a849d0996 0x1d8429986b70ada 0x25ea1e6c3cd022e 0x12e2243c899085a)) (q (w 0x16c42de8e9719a2 0x19cc03a8de3088e 0x15b41e68781022e 0x144e2888cd08997) (w 0x168e03a8e1b1295 0x378c26484e10a61 0x19cc03a849d079a 0xf342b68781022e))) (q (q (w 0x19cc03a84a1088e 0x15b43c08447022e 0x1d42194531879a 0x27522fac4a1092e) (w 0x10cc21b849d0116 0x1e04223881b022e 0x3ba338c56d079a 0x1d470d8b7f1c46)) (q (w 0x168c223856d0ce2 0x25d22d1c4470ada 0x10dc24e85d70116 0x14942d184330966) (w 0x1e0429885f50992 0xf3440d876b1bc6 0x45e22381170ada 0x175c30486571289)))) (q (q (q (w 0x25ec5468878879b 0x16241e644b39132 0x125c26485250a1e 0x39a46e844c9888e) (w 0x14c6299858b152a 0x11cc63889f30bae 0x36944a5458b9de2 0x111c36084b30cae)) (q (w 0x16fc4ff45a3822e 0x17d42c584c88beb 0x26644a5458b8b46 0x1b042d884471a42) (w 0x2a522c5c58b0b7a 0x111c04180230fe2 0x17d635f897c8b47 0x182625289f308e5))) (q (q (w 0xf32338c0af0991 0x19c423386050a62 0x14c62c584c90c12 0x13242988c71015d) (w 0x162e39b873e8a63 0x3bc432b872b0d49 0x11cc24684eb0b16 0x1324298802d20be)) (q (w 0x21142eb448d888e 0x29a435b8077099a 0x290c0cb8a95149a 0x45c223848d0006) (w 0x14d44a68132832f 0x65c2ab855f0d6e 0x2a0cbc117088e 0x10d426680771c32))))))) (q (q (q (q (q (q (w 0x304c35b853311aa 0x65c2238557156a 0x10d42878e10891b 0x111c29a84d111aa) (w 0x2c28789028993 0x18b4699894889d7 0x23413d82730da6 0x1854294869f0d42)) (q (w 0x10dc24e84971566 0x132454a811b0866 0x172c2dc84eb022e 0x9ce2238197091a) (w 0x16e413985a30ebd 0x65e2238197091a 0x134427589850959 0x2a4c54a847f0d6e))) (q (q (w 0x111c0cb8a07025e 0x155c29283cc84e7 0x129c2568435092e 0x111c0cb8a070866) (w 0x146c51c427384e6 0x1adc44b447f89d6 0x11fc139448d930a 0x65e0cb848d088e)) (q (w 0x65c29985890aad 0x329c4a54197888e 0x221a139c1970916 0x16dc1e6447f946e) (w 0x14cc26843cd8b9a 0x1c9c6ac448b8a6a 0x15944ff448d8622 0x10c1ac4497832e)))) (q (q (q (w 0x134624d8045094f 0xf32275c04f1e69 0x1c6448986a509de 0x65c2b286571aaa) (w 0x132629984c8879b 0x252a277c6c1067d 0x31c44a545319946 0x1c233894a8b17)) (q (w 0x9424d86090b12 0x9cc22382470006 0x36e2233c5310b16 0x14c6393870b0706) (w 0x119e23384191295 0x119c2c5c88f1295 0x1aa429886ae88cf 0x185430e86b90552))) (q (q (w 0xa447e484190cb6 0x65c2b58117088e 0x1444a5453184e6 0x12cc409812d1006) (w 0xf3424b81170d82 0x13ac268449784e6 0xb6c025849a8967 0x19f417d824f00ee)) (q (w 0xca45598299048e 0x9cc22384b30d72 0xd6216dc5310ffe 0x9ec138849b1cd2) (w 0x9cc223824714da 0xb6c51085310ffe 0x354a138c117092e 0x9dc1c1825f0e4e))))) (q (q (q (q (w 0xa241ac80af0936 0x9c455986b10d72 0x45c22382db1442 0x125c13981970ad6) (w 0x126a138c5310ffe 0x9c40018023015e 0x13c2057c273088e 0x153c29880af0c1e)) (q (w 0x377c4a540af832e 0x3c4c76d84cd0916 0x162c2338447015e 0x9c603b8740815f) (w 0x237c098811d1291 0x25e46388e228263 0x9ce0cb856b015e 0x388a13bc7ff0e29))) (q (q (w 0x2bc13dc979111e 0x25e2144c1970ad6 0x1dec2ca42db9c46 0x17cc073881108ae) (w 0x70428783cc81cf 0xf360cb856b015e 0x7e43768d4f1081 0x19ec38a44678c9e)) (q (w 0x119c49383e50e4e 0x2acc30e86b10cb6 0x11d44f684472092 0x164c2b289830a76) (w 0x15ac05783cd1342 0x91a233c289032e 0x22fc515831519c2 0x74c0fb81e110c2)))) (q (q (q (w 0x1e8a24bc8531a5e 0x196c15486af1c7e 0x15ac05784670e4e 0x1ecc5c744d1832e) (w 0x12346ac88f5062a 0x175c0f683ad01fe 0x1c9c4d089831146 0x22fc0a180e6891b)) (q (w 0x125c42985e901cf 0x1624697848d0b96 0x11d44f6844709a2 0x25e42b289830a76) (w 0x2bc1e685930512 0x119c11481970ad6 0xe940fc8b2e88cf 0xf344d0846713d2))) (q (q (w 0x14ec23a89ed0b26 0x15ac05785651306 0x2d9a1e6c289032e 0x210c2fb8f9109f6) (w 0x29bc3d887591436 0xa34206428b8516 0x296450d87bf0bee 0x7e41d283310f62)) (q (w 0xce40818056851b 0x1dec3ac8a351ac6 0x13ec2fb88110f8e 0x22d41d2828b051a) (w 0x1334245405783f2 0xf342238edb1e26 0x2f6c63b90348517 0x30ea146c0f10236)))))) (q (q (q (q (q (w 0xc7c48c270706 0x13346ef8c770992 0x3b6c789828b0a6a 0x169402b8861051a) (w 0x45c2238b350b2e 0x25e44ca89470d16 0x260c4f681f9079a 0xa241d285650ad6)) (q (w 0x65c057853b13d2 0x286c2fb405788ea 0xa2c07883390f62 0x7e41d284f30a1e) (w 0x14ec23a89ed13d2 0x15ac05785651306 0xa22146c289032e 0x233445144679ab6))) (q (q (w 0x103416e8057091b 0xe9414684670f7e 0x27b44f481f90512 0x2bc4c1853b08ea) (w 0x15e0cb85650ad6 0x2bc02b89131341 0x8a41e681970ad6 0xa36399902e80af)) (q (w 0x108c21481ab0919 0x132476d83e506c6 0x14ec23a89ed1ab2 0x268411485651306) (w 0x15ac05783cd051a 0x111c7e48289032e 0x1c9c02b8311047a 0x28a47fa41ab80ae)))) (q (q (q (w 0xfac259852910c2 0x1ae466c894911ea 0x3c4123865b0c2a 0xf340d588d51db6) (w 0xa241148057088e 0x11d44f685651306 0x65c2b580af0a76 0x27bc12f8358851b)) (q (w 0x1ae41f5828d1486 0xa4420c865b0c2a 0x15c46a82471db6 0xa2408b8447079a) (w 0x377c71140578356 0x15c0178f130516 0x15ac0578979088e 0x25e2017c3cd032e))) (q (q (w 0xbc13940578d86 0x2be5ea8982805f 0x221449381f903be 0x17044d74197822e) (w 0x16c4286856503a6 0x6ae0cb802f1306 0x6ac45181d5015d 0x3892057c117110a)) (q (w 0x1c428941ab8236 0x13a431a849884e7 0x250424542898a22 0xa2404c85570346) (w 0xbc4ce84470356 0x22fc0fb886103a6 0x2bc0f688a303c2 0x7420d1c117110a))))) (q (q (q (q (w 0x3840c783ed02b2 0x2dc4a080710972 0x21840cb81d3005e 0x228c0f088bf03ee) (w 0x45c44280af03da 0x19cc48480ea81c3 0x31dc0ac83e28513 0xa2405b80e10a22)) (q (w 0x65c0e9802f133a 0x78445f81f710c2 0x221405781ed1146 0x28bc4f040e1822e) (w 0x6347a7861b035e 0xc3c1f6866b0766 0x144463b8309197a 0x2642aa85cb0b9a))) (q (q (w 0x74c017844701c2 0x22fc0fb8861032e 0x2bc0f688a303c2 0x204c0d18117110a) (w 0x78445f81ed1146 0x2be08b8885015e 0x25e44c1881301cd 0x6ac2c985c1092a)) (q (w 0x1f4038867319b2 0x45c442802f088e 0x347476e40e1815e 0x45c44289790286) (w 0x17044c18593015e 0x142444640e780aa 0x260c2b289ae832f 0xbc4ce80f1032e)))) (q (q (q (w 0x384073897910c2 0x2aca0d1c117110a 0x3c4c4e58089015a 0x111c0738cd90346) (w 0x22fc25784a501c2 0x129481e40ad89c6 0x406327810081cf 0xefa056c0e70159)) (q (w 0x25240dc807713c6 0x2acc30a802509b2 0x111c76d8f130916 0xbc056809919b2) (w 0x2c0c39a8ab281cf 0x1dc023802f088e 0x26466c812d1292 0x39c097802f015a))) (q (q (w 0x68c4ba8ada8347 0x252403b812f088e 0x26466c80e7025a 0x15420d1c02f015a) (w 0x1adc6e38983032e 0x10c02281a30d72 0x39c078812d1292 0x2b404c8cd912f2)) (q (w 0xbc4ce80e110c2 0xd52056c117110a 0x10c03b80450706 0x22fc09d8a1281c3) (w 0x98412883b90706 0x39e49383a5110a 0xe940738fa71775 0x1542c985cd1342)))))))) (q (q (q (q (q (q (w 0x2522073c885124e 0x3364789812d01c2 0x15944bc898301ce 0xbc4ce8117088e) (w 0x194a070c6b9015e 0x17344d080e7874a 0x23e42ab80f118a6 0x1adc07081ab152a)) (q (w 0x2bc017899d088e 0x173456d40e1924e 0x9846298cd90b96 0x185401282b5048e) (w 0xbc22380e11566 0x1a5c71984be81c3 0x21da0cbc02f088e 0x22fa0d1c6111c66))) (q (q (w 0x4ec0a187510316 0x68c30e82291646 0x65c47a82ef0c66 0x173456d860f131a) (w 0x111c66c83270b96 0x45c442802f133a 0x25e44938055015e 0x12ca144c0e1025e)) (q (w 0x25240a188bf07e6 0x8a412080251646 0x68c17786330c3a 0x183c0cb898d11ea) (w 0x172c2e68adb0d72 0x2214017899d088e 0x249c02a80af022e 0x1254070812f12f2)))) (q (q (q (w 0x18cc65941978512 0x314c3158861131a 0x1c402282290c9e 0x9145598615130a) (w 0x260c14481971e26 0x26742238565091e 0x3840978117110a 0x17347df4197805e)) (q (w 0x65c2af8a951526 0xbc22380e1025e 0x25e40a18d0281c3 0x1540578117110a) (w 0xbc4ce8509117e 0x8644c1821510c2 0x2b607080ad0402 0x2684070c0531c45))) (q (q (w 0x2bc0b58773085a 0x2b445180ff00aa 0x4c20cbc117110a 0x36a2098c8f500ee) (w 0x35240d1c0cd033a 0x1f143ba87631436 0x142417787c10f86 0x66c2c78da8848b)) (q (w 0x3320cdc509033e 0x170c3bb81a10ec6 0x91469e819b02d6 0xb420cdc2ef0a12) (w 0x3f43ca81451436 0x18cc69b826f1646 0xd14114888f131a 0x22144ca89470a76))))) (q (q (q (q (w 0x51606e892705de 0x33040b58c1505a1 0x1f043e287751436 0x3740a28399198a) (w 0x218403e80711292 0x14ec49381310336 0x1540578995128e 0x45c44280ad1146)) (q (w 0x4c60cb802f133a 0x209c17e80bb02d9 0x22fc3f5820b0efe 0x3b6c24a85931dba) (w 0x1429a8a07011a 0x4c40cb80ad088e 0x45c442803704c2 0x5160ce80cc811b))) (q (q (w 0x218428482f10345 0x1d8c046867300fa 0xb4401b8c150eee 0x2bc4ca89470a76) (w 0x65c017899d00aa 0x228c07e80f301e2 0x23608b8885015a 0x20443bd8a8702d1)) (q (w 0x221402a80af011a 0x2360988197022e 0x17e4375869104dd 0x23842d386330452) (w 0x223c48689a1131a 0x47450c839910e6 0x243452389b31292 0x1e4c40887910646)))) (q (q (q (w 0x1dcc3bb877b137e 0x154057808d02d6 0x45c44280ad1146 0x4c40cb802f133a) (w 0x252408e8862811b 0x9c4041823b06de 0x65c098808d0696 0x22fa046c979088e)) (q (w 0x1dd40b0814307fa 0xd641ec8c350f82 0x2184191835b124e 0x19cc0388043008a) (w 0x3c4011813318a6 0x1540578117110a 0x25e401780ad1146 0x2344c1802f0c16))) (q (q (w 0x1540578f788047 0xeb408b888501fe 0x228c29a8e631342 0x111c0118a07015a) (w 0x8e04689830aca 0x15942d8850d0941 0x8c01784471306 0x2b6c3078e228087)) (q (w 0x10c0578b2e811b 0x232056c5931342 0x172c0178979088e 0x268405683ad1146) (w 0x270c4d0408d84f6 0x3ce2388c2c815b 0x3cc49382d90661 0x251c0e281c70732)))))) (q (q (q (q (w 0x3ce44289a1132a 0x15245ef805b1641 0x3cc45f40fd8286 0x23d435d88b501fa) (w 0x440968c7b1db6 0x165c4518cd90ce6 0x115c23580ad0b4e 0x8a40b884d90c9e)) (q (w 0x183c6388adb0c2a 0x2bc4ca8947088e 0x2684017899d0046 0x10c046897904f6) (w 0x25e47118117110a 0x1b5438690468047 0x8c07089788087 0x23608b888504f6))) (q (q (w 0x359a056c5051df5 0x2be1d2840d0542 0x1d12070c5cb1aa1 0x38d424040f383f2) (w 0x4c63958a3c81fb 0x1a4a0b0c5031b0d 0x332c0b5416d89ee 0x65e2d9830a82e3)) (q (w 0x66e4ae8db712f1 0x3eea0cec37b0695 0x383a0cfc853005a 0x1c644fd41a187be) (w 0x23dc37e41a39226 0x38220e2c6d51c12 0x3a643ff86870d02 0xc8c4a78350838f)))) (q (q (w 0x9be4f686d0848b 0xd2a138cc590695 0x168453542899272 0xa2e30f802d1342) (w 0xa3642b801310b1 0x2dec44c877319bd 0x4c403585930b8e 0x25842b8810712a2)) (w 0x21e43f388d70d96 0xd2c39586c501de 0xa8604b891b1e36 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,65288783381669163501232241),(9,16979255381),(10,1013426477343907926),(11,9150454321264422625311),(13,9445602248438571999284),(14,5030493192002897036437608471773304),(17,1135043459835043960),(20,66800826099900788803485832),(22,2040039),(23,16174981321),(28,106113140965523),(29,106390084321065883868045337),(33,16980345023),(40,16175128711),(41,9335092916379678318617),(43,16643981415),(46,8052809881137044388154088483864581),(51,106113140523094),(68,68312426258419626032734356),(70,136353737678968),(71,124258908225708),(74,16980517095),(75,16980385985),(76,1080985420899664029),(77,15089778950056423038980),(81,71334740884036637108084869),(84,68009641239055924328562821),(86,1585320400047841297),(87,114859759342582636816474144),(97,76473708396327772757753880),(99,5030609570154908019634129245241464),(111,3136185199805092503558),(112,64382863906313925882445969),(115,37783101119880935657177108),(117,4462657532085520261415322724122737),(118,792349631389348204790984024089),(119,10268639318),(121,4464621025926817783833),(123,67797767502730360792979213779187810336),(126,11843278113668143300616),(128,8117526766915979214957),(130,12987016787981905420305),(134,15975119076206586167301),(135,20771337599837721755763337266649415684),(136,10330559509787811454981),(138,84122639949876),(139,14295834777),(140,86321663205428),(142,117107988783156),(143,39881383678052764526946196796031959173),(144,86321931657268),(146,84122639835188),(147,1013427027905290373),(148,117108257234996),(149,1080950232232017972),(151,117108525670452),(152,1139547611097432232),(153,5756068780064155664437),(154,139104932823228),(155,72544072554537786115506308),(156,8322211925),(162,5517045693220848859899575601864712),(163,138548733771828),(164,534854479835226631924347887669),(165,25994340227052891329839108),(166,9150301217023463555192),(175,65287897924442826694860933),(176,12987070839973862875209),(177,10330568530181138620436),(182,111225344864161882050256969),(184,1661845856363642888),(186,548888),(189,16711688278),(192,869295894293635207),(195,47834460495901),(196,465521675725584822268471689356),(202,127008761307271),(203,139103322218702),(205,12618689949084137873430),(206,106115288473640),(207,981897982155620454),(208,9335169477575558488117),(209,9335169526510067892344),(210,37782068079683264107937804),(211,77379554481080115515334801),(213,972894630990553235),(214,9335178533710866424028),(217,75264487577461941138096285),(219,136901613322264),(224,9335169515514951745656),(225,15100198942),(226,5192923328738741700998736051929141),(227,1153060608935583916),(228,72542818049827886584610948),(229,8302007723402242588808),(244,139104126632022),(257,15089999660526313381934),(258,7674561691126296838279),(260,8302007711854551572616),(273,6494015112451869171764),(274,103915459944500),(275,972891882210779145),(279,11364509433485181943848),(280,37783101264007120459997213),(281,95119098552372),(284,92919806599220),(285,11342749748),(287,828757449729155124),(288,11611185204),(289,138555176222816),(290,6789163018732143018036),(291,774711505958502453),(294,262470492369517729969126883367),(296,279800745413419528413704822792),(299,9150287690829337894965),(301,1080987618580562077),(307,207264452149328),(311,9187307277015128277016),(312,15973802024),(313,7969925795479465107591),(314,126455716831369),(315,140754267521196),(317,16643981364),(320,923348437818286216),(324,12616892456),(325,9298199461219823001693),(326,139102449172496),(327,3910993502291873857566),(330,477897147109524877472645136524),(331,136904298897601),(332,12483674284),(334,446499651663900788226638423720145010892808),(335,1135030266232471759),(336,1139547611097473110),(338,571994192466255506777087483968),(339,1585320401255964704),(342,9445755388969925075104),(344,139102449270812),(349,5111761502976050173704969630416949),(351,49183545467200383874201322732220628996),(353,479170744280076426255279550720858522984479),(357,77378373754336014711013551),(363,68009641311112967805321352),(365,16644882552),(369,29319845655362830996938769),(370,911223011752229737491532685329),(372,6653432569299380998138330962509873),(378,87421308928086),(383,9445818439364708130973),(384,9335174030109359595665),(399,136903425990740),(400,16644735060),(401,1466420),(402,12550823988),(403,12013690932),(406,8523296565550492745781),(411,25691887514808089223266312),(413,139101174431917),(414,29319661219451688064376857),(415,7516897344),(416,846777896961998900),(417,828760198978109492),(419,6936736970222039244852),(420,75263491412734719762243697),(421,1376296),(429,106114013380660),(430,12416524340),(431,12416393268),(432,16711622708),(440,106115288473652),(441,136905372475444),(442,16644276252),(443,16913170556),(444,633901470742758149637293736092),(449,9150449853404493840437),(451,1121506818805407889),(452,279796514173050877211459133460),(453,105015374389413),(455,11806479192864413949969),(456,9335047913376740253780),(457,124258908332187),(458,136902151184470),(461,11363577191111498047513),(462,4612194978516762591264),(468,10268360756),(471,33551602663459632861003820),(472,1153058408301273140),(474,1135039062661013700),(475,103915527053364),(476,279794096136858633875023380488),(477,517249969057418876661654349337364661649452),(478,106115557072948),(480,8154420252859139858485),(482,1531277205459083284),(484,6936804526965497307188),(485,702645111263600673),(488,124257968726189),(489,1135012671898640437),(490,126456722808896),(491,1135011021691519029),(495,1139537709519003701),(496,1126006022332702874),(497,58337201659966613343051918),(498,12953575596),(502,106115691282591),(503,9445602261634255134873),(505,12819202207),(507,783720903834050612),(511,39881403930750900836600231248417398917),(515,5111711971772292256281481385705525),(516,111225344837137533896089641),(519,139101174431904),(520,18777455026484348793042802607000789000),(521,1080995317645164711),(522,65894427121817113412665477),(523,36572699452641923228180500),(525,1153054009718202557),(526,10330415394599534272529),(527,2854839792710669219917411696984316017071431712),(533,77380587498735597725876384),(534,1878069767647240212),(535,9335178522161833042077),(536,108311694327940),(537,109411205955716),(538,116008275722372),(539,124804368744580),(541,262470492369558262365773406226),(542,139104932601942),(543,3568500365629846266118971612470086499058311193),(544,1459212463857246212),(545,39881383643390443131807643919503704200),(552,4169401053807041282065),(554,563003285842821180),(556,31435650370187261385031688),(562,12027736550504854511622),(566,15385147560759206092853),(567,4612122911576070422557),(569,126457663250566),(571,5192893615155299817389227031208132),(572,26296350424615404213313556),(573,343044673008048379057293123863559388856373),(575,9297843639466133823521),(577,940933566386292390880713711624),(578,123708749578264),(579,15385719550347542175764),(580,3136216737647471829014),(581,117112150016204),(584,557139516568452745383759773749),(585,1062968822561276041),(591,544993285044076585),(593,15053020595190753755202),(595,855781796876460167),(597,65289853441461269392728214),(598,113809252466820),(600,20106723552424035064771149813984206852),(602,1040435979876663446),(604,131956026753228),(605,58488567378209362339718681320772436000),(606,1080987620459790493),(609,114861382656086962585641004),(613,1080987619922878617),(614,132506319429833),(617,1153054009516753060),(618,1121515609998917704),(623,1139537163789992038),(626,1135044009858662472),(630,534852666298923245296348700805),(631,8121090112),(638,12987070831176427577376),(639,103366442385460),(645,16711950489),(646,1080987620258488521),(668,1139547611030208700),(670,139104127557718),(672,12544222866020157857817),(678,1139547610023690326),(685,9187347846801881563281),(699,1139542661952815261),(702,591804859687790478531419766951),(705,1139542661952872654),(706,15436775508),(707,235851418918938),(709,991284),(710,995397782834733202),(712,64077680562490220864774169),(716,1010265461698437987234662842397),(717,534850852282842395259876597846),(718,130869171668525777130995720),(719,113950113480817019111940113),(726,1153060607928680605),(727,131956831289431),(733,8052809881137044388154088483897365),(737,34155733486817281222803473),(743,4611924725152235044872),(745,10268745780),(746,1135030266232471708),(748,51989713917689654246670422),(749,4464580493531446640672),(757,131956496515276),(762,126458870571104),(769,633897843965317322344148213905),(771,13023730101353877544982),(777,1387177408263856153),(785,68725181423645),(786,18135842788718783878053908),(787,131948912115776),(803,3579082717203525926944),(804,972883633055670408),(805,2535558721303479567159450793091080),(806,31435650370187261385113608),(809,34154552751087973879250964),(810,616544917621761513958624632864),(814,1153060609002676381),(815,76472675441731484377055377),(820,1139537714418983069),(821,1135039063399170220),(825,131951194325124),(827,99136086636478846428848196),(828,16175128769),(831,846777894947946533),(834,16644571200),(836,1080995317645164718),(838,31133418915280303409061913),(839,515045321926098099812703469702),(846,58337681405931764069900433),(849,136904298922036),(851,51177813418727112107920468846462517254),(857,10201538584),(862,1531271707766267924),(868,9445746394416463192209),(871,72544072590576479410651333),(877,9335025395928023670917),(879,986394433817002141),(886,14020088505352482988085),(887,102815881281686),(888,37783101313542317509181457),(889,15101165654),(890,102265185853586),(891,34156213156237183216386080),(892,869298093987987609),(893,139104395993174),(897,107764019208325),(898,136901614051380),(899,16712081561),(903,9445858998153123594415),(904,7121222419309793493125),(920,54504919637412299927881258994663759942),(924,12544348973407935045657),(927,140754200207561),(929,11363464594522804396052),(930,544997683828957216),(931,1787965337157812228),(932,8338491321853378076692),(933,33853944816841031409844268),(934,1823994134176776196),(935,1842008532686258180),(937,37782510770015835745624072),(938,2150098845719631791801134525636612),(939,1585335794820947993),(940,3547445),(941,34155954870289455863037974),(945,3481873),(946,3547409),(947,54500457405776322641773450942004379652),(948,16644243480),(950,8117414155484079988869),(951,983009019136208714960300400665),(952,940899719710343961198251704357),(954,3449113),(956,3514649),(957,3547417),(958,136901815468084),(959,106115557081140),(961,3252517),(962,16712081460),(963,11363487112520941248532),(965,12953116724),(966,1265580219130355732),(967,972894631258988692),(968,12953575476),(969,3481897),(971,3547433),(972,14352044320389790793794),(973,139104060407996),(974,1783483730447679532),(975,14942340130748496445506),(976,136901949571124),(978,3252549),(979,139104396042433),(980,9187451424093672472711),(981,229252201357332),(982,136905372737689),(986,1116976830160502836),(987,563003285842657312),(988,1139543209627402326),(989,4612122914324513988633),(990,136901815214132),(995,3547457),(996,7969862722541807911060),(997,138555177050236),(998,689132665597247540),(999,92919001309236),(1002,103669558433004410817028104),(1003,828749752678121524),(1004,136900204724276),(1005,3481929),(1006,113260906135695),(1008,84122774044758),(1009,14610298737421724516418),(1010,954846144130785364),(1011,17181909044),(1012,12987070831176964382745),(1013,106115489759284),(1015,12580972226334580670496),(1017,12953239604),(1020,1531277205324603421),(1022,10604191774),(1023,1564844),(1024,84122773667892),(1025,80273342496854),(1030,94569342689433),(1031,689131017068421206),(1033,117108659953811),(1035,684627416702812184),(1036,10671562804),(1038,828760199582089268),(1039,3481969),(1040,1008886589873487968),(1041,139100905914420),(1045,563016480854868028),(1046,101166613708852),(1050,657604719426961424),(1053,3579060206902842753046),(1054,66498041319241612252029068),(1060,101166815035444),(1062,1139534415615606870),(1063,84122707066932),(1065,1117012568181407864),(1066,68010121106633660036661453),(1071,828760197904244788),(1076,1022420481855488052),(1077,693321382484719265042930016276),(1078,4462608014786180301107984052879496),(1080,138554573168781),(1088,337592178836261152344010345152629776851025),(1093,1153054011731607743),(1094,3579060207449779937300),(1095,1892404),(1097,3136239255646682480669),(1103,62870046267194771252543621),(1106,136901949448244),(1107,1892527),(1108,101166680875060),(1111,1139529467276009619),(1112,711649014467035166),(1121,1085494518890438832),(1122,828760198508224564),(1123,186922681524277),(1124,1116976830361927800),(1125,9335174030110164844597),(1127,11806479192865823432752),(1128,9445872495206566863053),(1129,8301958157414907936913),(1132,1153048511153373359),(1134,1080981019094589574),(1136,101166076821556),(1137,1153054011731747021),(1138,111229919670200760267186217),(1139,1121513416210751540),(1141,65288783381669163299807284),(1142,954848892909838389),(1143,1040442025512673415),(1144,99135754491495030840434713),(1145,96217536315444),(1149,1387177408666705940),(1150,15101165703),(1151,4868313155727798286914064020045970),(1152,1013427027905683604),(1154,104464947265588),(1155,104465953898548),(1157,11806425149670295044137),(1159,91269733990452),(1161,16980517084),(1162,139104932790465),(1169,5608481308422950846488),(1174,101167016542358),(1175,1080948033342980228),(1176,4464580475937247166496),(1183,15089945617330784911409),(1184,61964864567030738534408327),(1185,140754468593857),(1186,1062973771504853198),(1188,1116972980930379896),(1189,1884281),(1191,860280448097615924),(1196,15089828501747556081668),(1201,702645657999228956),(1203,89464347812963213304201221),(1215,1711436585125765173),(1224,13577884560991651110985),(1227,96718677692073663508422681),(1229,66196547657539709675143308),(1233,96725429056282854917668884),(1234,15975348768584749072392),(1235,2892057),(1236,154487894016032),(1237,10469974044),(1238,9334737104521325355032),(1239,8302025743848535761056),(1240,9445818456958035165357),(1241,104465953792135),(1242,3210048738393241862152),(1243,1711473419906539573),(1245,3383639),(1246,6235706646177697013812),(1247,3416445),(1248,37783101264009320020279328),(1250,130857387319462),(1251,1153060609606951132),(1252,8302025743848535761049),(1253,544759509646406076895413289100),(1254,279796513545776008663348224020),(1255,140754468831452),(1256,16980582452),(1257,15436030054),(1259,26297272793355832021737497),(1260,1387177408263987241),(1261,1540278906014392345),(1262,833250051756654632),(1263,139104932954332),(1264,117110941655092),(1266,972894631259168916),(1268,8006751685094735937600),(1269,977365239832674376),(1270,977347095474798616),(1271,5756068781163868618805),(1272,4612122914324849532959),(1274,139102986444988),(1275,9150310206077084893214),(1276,139103724863681),(1278,141303955292224),(1279,15033376864),(1280,62870046294216368882516103),(1281,77378373754333814076973206),(1282,16980582616),(1285,141295566651456),(1286,1153058959735447742),(1287,101166211129494),(1288,102816686637222),(1289,101167016435862),(1290,3416405),(1291,436899747094724628),(1293,3514721),(1294,2892097),(1295,34155733401262084791279648),(1296,711652314142908550),(1297,176475643224084),(1299,19647258394216945212899348),(1302,3449173),(1304,140754468831420),(1305,1040437629144105110),(1309,101165137297460),(1311,262470492037476332793191841836),(1313,702645114753835061),(1314,911158025053409143213663985705),(1315,959367887646138420),(1316,8892199939422968602777),(1317,1121520015226642484),(1319,136903425425432),(1320,563000535318700068),(1321,8782540869556344792471200375939080),(1323,105015844151461),(1324,3416373),(1325,869292596161462324),(1326,53199193175658590463164552),(1327,1535760461839237140),(1328,16711876660),(1331,1130534363857297580),(1335,1387177408666705956),(1336,2398346974700163596320),(1337,990909029164671124),(1338,3514709),(1340,16980582584),(1342,1153060607593250925),(1343,4464580475937112850464),(1344,116010826121366),(1345,139103322153148),(1346,127007083233413),(1349,563000534983155732),(1350,563003283292266521),(1351,4612100382582011887636),(1355,309519165960660268824102510624),(1356,15168315597),(1359,136904298897592),(1360,1697925783357923348),(1361,11806353092076122742801),(1362,123708011421849),(1363,209460992057380),(1365,34155733401248888772567060),(1366,11806208974137992667153),(1370,990910679572783237),(1372,8117540287059971874949),(1377,89464347903039054343880729),(1378,13423403142),(1379,4868332964281059952614886513688712),(1380,711652310518341665),(1382,3449161),(1383,31435650392705809278074888),(1384,257520848017045989606123896840),(1385,31435650338658765257310216),(1387,15167496261),(1388,262470492258846274375257702404),(1392,3449129),(1394,959382182504931349),(1396,14020543417298191360060),(1397,229256563753020),(1398,563003285909930044),(1399,4612122918174146920480),(1401,5111763974927156791759565879345288),(1402,11990861078954968186946),(1404,62870636653085369849487502),(1405,3394583733124747935764),(1406,4464580457792821952520),(1409,139103389196489),(1410,4464440851152645595156),(1411,62871706505693199774892168),(1413,139100905914525),(1414,139104396042404),(1417,19647332181193240051105812),(1418,126458870366295),(1420,16845750444),(1425,257506036793989633953746829320),(1426,9187334316209507565592),(1428,3579082717203660242976),(1429,9445818439364708139165),(1430,122105418783588687511167017),(1431,563003285909766176),(1432,12987016787981905764384),(1435,1153054011731607725),(1438,4612172442924828983328),(1440,1697925786579247149),(1442,3514697),(1446,9445602261634255151261),(1447,1585329197751197713),(1448,176477790969876),(1450,89464679944432381115809817),(1451,563000535318700052),(1452,4612122914324849532953),(1453,60755311558116503454924933),(1460,16980517052),(1462,126454441107486),(1463,99136086609449551411879953),(1464,99136086609449551411879961),(1466,14647097636781151133702),(1470,436899747094331412),(1471,16711753881),(1474,16711688361),(1475,4612194975767178092576),(1476,34156213174255431157678112),(1478,141303955292272),(1479,18135842811238431282331656),(1481,1040435979473903751),(1484,279803768023161519357078741012),(1485,53198639737304833378582664),(1489,16980582593),(1491,116011228922022),(1493,89464347903048400192700433),(1494,9150598490336890331256),(1496,1531277205324406804),(1497,2433305),(1498,1135044007711178816),(1500,4612100385331260817440),(1504,27808430090397065503047700),(1506,140754468847806),(1507,106390084321065883868069917),(1508,3579051200252001648669),(1509,136903493492920),(1511,124259109470341),(1512,13422764104),(1514,136354542321694),(1517,2213847997219260776468),(1518,5571186955377132642324),(1520,7379409246058533036055),(1521,309514328670786163637647212552),(1522,137454121820307),(1524,127005942448294),(1526,113263121064070),(1527,136904298799288),(1528,3394583752918306299924),(1530,9150233644879191466009),(1531,4612122918172804505629),(1532,29319402933491865948987414),(1533,16711852185),(1542,60755311558114304230326407),(1547,13614165527149926465544),(1551,9445602263833815285905),(1552,119861063303365),(1554,15503769766),(1555,86871620378757),(1556,1000352269977598010409617891360),(1558,106115557081245),(1559,74959046177398833338679416),(1561,562996686692261913),(1566,7969822193993922060423),(1568,9445602261633181393041),(1569,77379554463064067738771616),(1570,1040435979876483207),(1572,69520245219349387025907865),(1573,65289410679057909577621637),(1575,7969822190145161576581),(1578,75564874335441879278280861),(1579,106115221569702),(1582,127008760733831),(1586,66498779238544706290983045),(1589,1878069770264780853),(1591,8486204919017993150497),(1593,16912449657),(1599,127007888842789),(1601,9335178530960543432861),(1608,62569327548896197049720968),(1609,132506654875825),(1611,455615738149967364520397602951),(1612,954848893111279751),(1613,472943571497199703477906046984),(1618,9445872508950126370961),(1619,16175128774),(1620,9187451414198470516884),(1621,4464580475937247068192),(1622,9298059818841827450941),(1623,391853301903335431),(1626,9445872506201682968733),(1628,99136086640987943144554504),(1629,5829873724570430832665),(1630,106115355779217),(1631,123314603042287727034376258),(1633,9150490368207477612664),(1634,11806425149670160670752),(1635,1657386792460812336),(1638,9150454357554480742416),(1639,16107118704),(1641,7637744768020833730696),(1642,77380587624847383616520312),(1644,990909029500035219),(1646,186931808477204),(1650,12987016787981905797152),(1652,10330505466592283009046),(1653,869283249304879120),(1655,16711950537),(1658,1711436584052072507),(1660,15034065054),(1661,1085494518890496176),(1663,1116972980930379863),(1670,11806479192865621934111),(1673,66525352976425),(1674,136354475016279),(1676,72845418376549429549342860),(1677,8486403073003550941265),(1679,14905446628855839596585),(1680,119860593524822),(1681,31435650338658765123092488),(1683,19647332235236435579551764),(1684,139104395894941),(1685,563003285439774740),(1689,1035908187637710969),(1693,4482939943200919493154118489407621),(1694,11806425149670160539665),(1695,1585335794821406752),(1696,1585335794821242909),(1697,9150485859658302169097),(1698,16712081601),(1699,37783101264017566357487648),(1704,66498484090639526938181777),(1706,139104395894989),(1707,72845455265533977341075596),(1708,1153054009516957872),(1711,1711436583985127484),(1712,1585320400450560032),(1714,3578961113414436593686),(1715,1711436585125814325),(1717,1585329197751697481),(1720,136350113136736),(1723,8302025742199268319385),(1725,869295894830612630),(1726,851249055560073248),(1727,84627943648308485461057558),(1728,136903694753976),(1730,76171182090814244267925700),(1732,4612122914324044054557),(1733,139103724642493),(1735,140754200207513),(1736,995412629462950021),(1739,1080990367828746281),(1741,3579051200252807127069),(1744,16712081592),(1747,6936696433976968110220),(1749,52896666541324006669254792),(1752,5756068777312087449624),(1756,8486358059002610696360),(1758,9445602261633114284177),(1759,139102516682909),(1766,59243416400319521383055493),(1768,137454457340082),(1769,990910679573217413),(1771,10330568523584068886553),(1773,97867676246166),(1774,8117540287063193264261),(1776,127008761307337),(1778,4464621008333759127584),(1779,1387155418836803613),(1784,10330415394599735599109),(1785,139102986444957),(1790,15089733919008555704326),(1791,562996687027806228),(1792,1121506821087363225),(1795,1013428677710028948),(1796,9445872508401847091374),(1797,139104396001444),(1799,136354877866071),(1802,169334790389813),(1807,9187469457737461080260),(1809,16644882519),(1820,15435751491),(1821,72845344589573134576918664),(1826,11806353092076257116189),(1828,132506319429828),(1831,58337681405931764137042065),(1836,126458937524254),(1837,116009618104470),(1840,126454038454296),(1842,139104060448988),(1843,139104060448981),(1845,7969880750134456926341),(1848,1387190607235522613),(1849,139104932765849),(1853,89464680084040120937947153),(1854,1153027618821611673),(1857,436895896656142365),(1858,140754200305877),(1860,373889326887302676429458841608),(1864,1878069770600489028),(1865,206716307120201),(1872,5030592242923071677556607587352721),(1876,136905372639433),(1878,68725986828317),(1879,36573843402994766131306513),(1880,4464580457792821968916),(1881,72846082459332233862955144),(1883,116010825990183),(1884,140754200305865),(1886,11806767449630455439392),(1890,61151627840759837748313717404443615249),(1892,16711950520),(1895,1531292599292960788),(1896,12885893184),(1899,1040455772159656070),(1900,229256563695693),(1902,1585320401322631193),(1903,16711876801),(1904,136903493492929),(1911,12987016787981436035104),(1913,17181909161),(1914,126457259679816),(1916,1130524467044843668),(1918,14228070484),(1919,9445746396616225054880),(1920,126458064986196),(1921,16980492481),(1922,2040001),(1923,8523413684433733386406),(1925,2150158270771006118226982751887364),(1926,13577312602188096593959),(1927,4178612185840249384178319526789254),(1929,1022438075987951764),(1933,139104932995241),(1934,9150292209824074612856),(1935,1071983717256577174),(1936,12986944727638283100177),(1938,111225344864159682557190192),(1939,436899197338517524),(1942,711647910324084761),(1944,864777999537676313),(1947,1153060608667254963),(1952,129755526832261),(1954,1157562008867749952),(1957,12987070831176964382751),(1961,7969822190145161552008),(1962,8707818078075520057476),(1963,563003285440167996),(1965,309519165997544756919495245870),(1966,1126036812013772990),(1967,77378373754329416970010781),(1969,381133865048022566926482073413704879431705),(1973,6789122482486937550984),(1974,15089914069593136472110),(1975,3568289390562598732611920067987327424508715033),(1976,11806353092076257017881),(1978,1711436585126027349),(1979,89464347903039054343864345),(1981,132506654974148),(1982,8892371094902989766861),(1983,36573585040478146920652820),(1985,206716306792489),(1986,111225344855152482161532945),(1987,99135754568056224505733137),(1990,132506654982344),(1991,1035908187637710935),(1992,1711436585125814331),(1993,106114013405334),(1994,32040297616812779986280454),(1996,106114818711702),(1997,127008761258119),(2002,14610298723676822274079),(2004,16175128742),(2006,16980123839),(2007,41210530509533317509903960959219826808),(2008,111225344855152482161532969),(2016,76171514195251367612326036),(2018,16980238529),(2021,139101174235289),(2022,140754468593854),(2023,72845455346594921403482248),(2025,62870636594538024132509831),(2026,7464206540028564911541265600159783),(2028,4888605473991654558326919414390929),(2029,8301958157964865118341),(2030,139104865648760),(2032,1153060607593136285),(2036,53199193144132843315757192),(2039,138553901154391),(2041,128452537793668148296753200),(2042,10330613552982870097937),(2043,66496823744056356223737996),(2046,15503597743),(2048,112163072237632),(2050,702645110525304853),(2054,14647012049144898576388),(2055,9445872482560236576913),(2056,111229993457177054635630609),(2060,139102449238040),(2061,13577312604388730724400),(2066,1008893737839919200),(2074,9150296695277598482455),(2076,1116980128896811128),(2078,136353133355128),(2084,132504910110884),(2085,136354543009912),(2087,76171181955672715442585733),(2089,12819341489),(2090,57128534180344007165771912),(2091,9187559513783263952992),(2095,8486475161939978813574),(2097,9150233644881338966041),(2109,1040432680536367254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613595 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3a168c39916d1 0x232a16cc10300c2 0x41c80289610b9a 0x1b14077826110f2) (w 0xd6421c857c8617 0xa6444c83290a82 0x32941808bc51616 0x594294813b0836)) (q (w 0x29d442c895109aa 0x1ec4032806b0ef2 0x7e40168339171e 0x1b2c43c82a112de) (w 0x1b14077872b04c2 0x5961858b6905a2 0x10e42a98bf112c1 0x195c098861d0b26))) (q (q (w 0xb4418581650452 0x1f9c130872b0d96 0x8ec1a541318e56 0x4c478d834a82cb) (w 0x4c421e891a8263 0x10f432a891a8263 0xb44b88633083e 0x4c44bb834b05de)) (q (w 0x1b14077887903f2 0x1c5c36a843d1236 0x1dda11dca7906c2 0x27340b586211fe6) (w 0xbbc319806b1732 0x3f342bb42a183f2 0xe641ec8899026a 0x1d64662840b1bce)))) (q (q (q (w 0xd2c17788250f8e 0x21e40fc813112ee 0x10f448d86c501de 0x2d4466242d18e2e) (w 0x28c44ef83990b26 0x199413b43018e2e 0xc0432786950cda 0x1c5c11d810705a2)) (q (w 0x7e453c83610daa 0xbbc01689710c66 0x10f448d813112ee 0xd2c36280ef10f2) (w 0x213433281c68477 0x4c44bb854d0602 0x1cb41a5843d1236 0x21e4083823b12de))) (q (q (w 0x254213bc6c501de 0x16fc2a642d19d72 0x9dc4b0823b12de 0x129c048427793a2) (w 0x34c06b83ff04ea 0x29c2908f3709b6 0xfe42ef84b90cc6 0xb475c85ad0176)) (q (w 0x22642e385e30262 0x21640ef88b703d6 0x1b14077887903ea 0x9dc0e9843d1236) (w 0x3bcc11d896f0e5a 0x55c51041318e2e 0x8ee45287a10ce6 0x3bfc2ef81a70971))))) (q (q (q (q (w 0x27fc42c8375116e 0x7d40f581df0afe 0x4c44bc815d03f2 0x74c30141a783a6) (w 0x2ec7f042758d16 0x138c06c42778886 0xb740428277017a 0x291434d88b70696)) (q (w 0x9d44b7850303ce 0x207c31d864f03a6 0x4c44bc8e93105e 0x11d434581a72032) (w 0x141c7c241a78a76 0x69c29e857884eb 0x20bc40f827510b2 0x25e4327863b1d26))) (q (q (w 0x69e098853b08ea 0x1d640d38de71131 0x4c44bc8e931066 0x20341a541a783d2) (w 0x79c5229019116e 0x14ec38d896f03f2 0x3a4c417881f0cca 0x4c44bc81e90c76)) (q (w 0x252a0d3c64f034e 0x3f142c141e99b16 0x100419f868b13ea 0x2ec444c41e983d2) (w 0x20a450a896112de 0x18f404b81e90d8e 0x37ca13bc401067e 0x28544b0827719ba)))) (q (q (q (w 0x18f40f486c71052 0x3f2a13bc401067e 0x406408488990422 0x7a44b08277020e) (w 0x9de143834a83d3 0xc0608a83270685 0xe5a185c8eb10c1 0x5446064325864a)) (q (w 0xd1636083a882a3 0x22ea1b7c6b50681 0x38021bdc85d020a 0x2344b5437186e2) (w 0x22941b9892e872f 0xf942e987b50f42 0xd161a287eb077a 0xea21b9c6c31139))) (q (q (w 0x1cc1a543bf8d86 0x4943c5894880e7 0xea41a286c1022a 0xf321b8c371079b) (w 0x3c8442e43f99496 0xec40bb801b1a36 0x201c1fc897d1e8a 0x16ac1b886bd142a)) (q (w 0x137c4b2889d028e 0xefc1e6802d0d8a 0xd1407881210252 0x6e31184010752) (w 0x227473e82110365 0xb41bf87230036 0x6e361837f1b42 0x3ba094cb850695)))))) (q (q (q (q (q (w 0x2fa00dc6c50036 0xc2438880db09ce 0x51e03c821b0522 0x3ba0bbc0f1142d) (w 0xc7c00d86c50272 0x67e42a819e8037 0xdfc00d856f1b01 0x6ce21688068037)) (q (w 0x1ab2141c2830695 0x19d47c68c9309c2 0x25ba1a2c727194e 0x77c0fc88b70bca) (w 0x16242e48d2086e3 0x169c0f68aee86ff 0x18c431d898c8763 0xd4412783b6877f))) (q (q (w 0x3421e6c35d0646 0xb4c458809f00f2 0x31241a88155029e 0xedc3ff882d079a) (w 0xd7c40c8323044a 0x212c1af83230682 0x3464b181211032 0xfdc04f80251b55)) (q (w 0x55c3ec881d102e 0x22943d083511246 0x1da41fe832306c2 0x34456488470796) (w 0x74c0f981e703f6 0x3461b08a9e804b 0xb4e01285e510f5 0x21f459286bf1109)))) (q (q (q (w 0x22141b083548797 0xf2c1fd86b304be 0xaa464b43cb8646 0x294442877d06c2) (w 0xc8c3ff86b3044a 0x34c29088fc87ef 0xfe60248045014a 0x17842958b070015)) (q (w 0x36428a800a87ff 0x64c1ff831905ae 0xfe458c8299064a 0x1140248259076e) (w 0xc8c1e583f706b2 0x1ffa0c9c8650802 0x22141b088a51152 0x76443288790d82))) (q (q (w 0x62212cc2d310ce 0xa4c11280a51b4e 0x3a446984848313 0x9644918c27102e) (w 0x9443d81d30326 0x78c42381d910ca 0xc920c9c2d310ce 0xdbc14c881701d2)) (q (w 0xf3412781890792 0x248c4a78245120e 0x88a074c35d10ca 0xd443ff83050466) (w 0xd74074825300de 0x7640f188470326 0x74c19182d310ce 0xc14119828681d3))))) (q (q (q (q (w 0x22c20c9c08506be 0x1f3c0ec82238ba6 0x20640c9882d029e 0xdd2119c0e906be) (w 0x9164de82390fb2 0x12b418987dd1d65 0x96604286731042 0x8cc12c81250489)) (q (w 0x1ffc4168351029e 0x206401283230326 0x64e07487cf06be 0x41541a783cd06e9) (w 0x1fc1a3817d0fb2 0x74c19181250472 0x78c458412586be 0x4544274233906a))) (q (q (w 0x20640928233029e 0x76442541158f9e 0x20640c9811503de 0x1b0445f411581d2) (w 0x30f42ba8125916e 0x2064479890f04be 0x53c111419386be 0x64e45c819302aa)) (q (w 0x206401281d303b2 0x64a111c11501d2 0xc2c4a441939032 0x216447588028467) (w 0xd7c35182330d82 0x3a2119c14f02aa 0x1b043da42399002 0x8cc0b785750472)))) (q (q (q (w 0x9408a819303c6 0x36e2119c0e903a6 0x1ffc624835114ba 0x48404f818900f2) (w 0x8cc44d885b1042 0x20641918155029e 0x88c0c981e306be 0x74c01280e9022a)) (q (w 0x226c2ba83748313 0x11461e817d0242 0x624479890f04be 0x3a41af81150446) (w 0x2222012c1d3004a 0x940f581df0bca 0x1e8435f88be808b 0x179445d825f07f6))) (q (q (w 0x22fc360837081d3 0x1794074835506c2 0x3a601281df0646 0x1c452b82af1ea9) (w 0x145405c802901ae 0x17042c6800b035e 0xc00485b50b8a 0x6d208ac0a5044a)) (q (w 0x89405281150dea 0x242f287ff07ea 0x4543d08124822b 0x74c2f28f2d01d2) (w 0x3a6022802503be 0x94c11f81191161 0x284c1aa882d129e 0x114074835d120a))))))) (q (q (q (q (q (q (w 0x11601281df0646 0xff43d089ff1305 0x77c0fc80451172 0xd344624045804a) (w 0x3452074d0250646 0xc8c074835106c2 0x226c45c896f07fa 0x2164360886081d3)) (q (w 0x1142f280e8822b 0x940fc81df03d6 0x22ec36188b6808b 0x9601281df008a) (w 0x1160f581d910cd 0x1160228cbb10c9 0x2b2445c81df10f5 0x7cc0f3888881d3))) (q (q (w 0x964478024824b 0x62642381f910b5 0x64e0fa81fb10f5 0x88e45f81df1109) (w 0x89645181eb1109 0x17da119cd131255 0x8e60f38f6d197e 0xe4211fc44b09d9)) (q (w 0x1cdc74242458b9a 0xa1e0168f8e84b3 0x149428642939006 0xb5e0168f4485a7) (w 0x137a029c15d00a5 0x64c0c4430b93a6 0x57e107815e8313 0x4e20c9c1ff1281)))) (q (q (q (w 0x4b420a43258e72 0xd362528f7c868f 0x4e21a7c5651885 0x34fc09c436f9866) (w 0xdd610a8c4086e3 0x3f021c8cd2b0271 0xc8c52d43b7805e 0xd261b683488793)) (q (w 0x1d2a1b6c645075d 0x18cc20443af8c86 0x51e00181468797 0x34ea075c1ff01d5) (w 0x85c30143cd813e 0x82e105886c842f 0xba21fbc50908a1 0x159424842e98ca2))) (q (q (w 0x31e01680c687f3 0xd2a1c0c3810695 0xc141a543038606 0xc1e183834a860b) (w 0xd2a11ac2350695 0xc3c1a542f785ee 0xc46188834a861f 0xd2a1b5c36b0695)) (q (w 0xd8c1a5437d86fa 0xc4e189834a86c7 0xd2a17dc2fb0695 0x2141a542f985f2) (w 0x22e045834a810b 0xd2a03fc07f0695 0x1bc1a5407b80f6 0x1de03b834a80df))))) (q (q (q (q (w 0xd2a1b4c3690695 0x93c1a5435d86ba 0x95612a834a849f 0xd2a11bc2370695) (w 0x20c1a5423d847a 0x9e613c834a8107 0xd2a129c2530695 0x9f41a5427f84fe)) (q (w 0xa16142834a84fb 0x91a12fc26104bd 0x98418b424784c2 0xc6e130831a862f) (w 0x24218cc2610631 0x9841c1409184c2 0xd2e2cb85f284c3 0xe0e2198ca70ce5))) (q (q (w 0x59430c43fb9a66 0xe9455386e687ff 0x186415a82468813 0xe0436844158c2a) (w 0x106e12a862a8833 0xce220fc19d07dd 0x2ba2211caeb15ca 0x108e4df84230452)) (q (w 0x252433983811b41 0x1054382438187f6 0x10dc21886731b42 0xe061c083fb1292) (w 0xfee12a836306ad 0x33fa218c1430c49 0x2522149c8030526 0x29fa143c803050e)))) (q (q (q (w 0x22c141443383f2 0x1ec06d443786d2 0xa4a21ec0a1060a 0xd8c507445184a6) (w 0x6c48f446784aa 0xa62238c02d10fa 0x239217dc30705f6 0x260c4ce879b0a06)) (q (w 0x12162d086ec860f 0x123611e844b209d 0x315a247c7190cb9 0x1872248c25506c6) (w 0x2f4224ac659089a 0x1cf435744978aca 0xd344a544a78622 0x125c31d8ccf0952))) (q (q (w 0x2fb402784b4892f 0x12b620d83e506c6 0x267431f8667094a 0x15944ae84a9069a) (w 0x159c226860f0c2a 0x10244d044b3892e 0x8a40b284b3054a 0x186431f864f0cc6)) (q (w 0xd34307899d0c2a 0x257422684a9094a 0xa962b38565092e 0x1ec43bc886b17a9) (w 0x221449383a50672 0x6b44d084a701e2 0x5944a286b11e26 0x147c24a86590452)))))) (q (q (q (q (q (w 0x26341df8639133a 0x125c4bc895d054a 0x16f422684a9094a 0x6b62b385650ad2) (w 0x22fa152c56705b5 0x20f47e944098862 0x179481a89b48863 0x5b6337816c892f)) (q (w 0x12c06a86f110c1 0x129420d8bed008e 0x23a06ac99d0c1e 0x13c7fe82791502) (w 0x95420d80d517da 0x198c43886671342 0x2a641ff86190c9e 0x183c2b284a5128a))) (q (q (w 0x159c15284a9069a 0x3adc56140d5889a 0x4ec52c8ae10846 0x33141dc87bf0f82) (w 0x98402989a1074a 0x221403584010c1e 0x6b406a888f05de 0x25742b4844d12f2)) (q (w 0xa941a6899d0aca 0x35a06ac5670952 0xa92020c0db0082 0xb3c04740d7911e) (w 0x974213862f07a2 0x46c5ed82930732 0x183c078854f025a 0x136430d427987d6)))) (q (q (q (w 0x2245f282471396 0x115c13c8ef90152 0x228c10c85e5092e 0x1ac30784a90b9e) (w 0x35c44280531342 0xa942b4856512ba 0x16f422689790e52 0x2262b380d5124e)) (q (w 0x25e4044814317a9 0x2262b38569110a 0x2244a286670959 0x159425280d5124e) (w 0xa9430784a90ace 0x249c06990628113 0x12b45f680470096 0x198c43886670836))) (q (q (w 0xd3425289451532 0x3560e9860f0952 0xaec83d812d2071 0x148405384db0cce) (w 0x89411181f510c2 0x12a41a6892704c2 0x159404480d503a6 0x25e42b4888500a6)) (q (w 0xa942b385bd089a 0x204c218829281af 0x92416e89a483eb 0x1b9c1ac80db1086) (w 0x290c1d680e50122 0x40e40fa88a30266 0x396442895d00d6 0x33341c983b30369))))) (q (q (q (q (w 0x228c08d82930082 0x153c07288bf03aa 0x159c2b488850aca 0x228a060c0c103a6) (w 0x2e4c45f89cb03aa 0x15745f286bb086a 0x2f52072c1d31df2 0x394060886103ba)) (q (w 0x136c327866707ca 0x22406a84a90c1e 0x14c4d08565035a 0x11344bc8569110a) (w 0x35c15285670b7a 0x186c159824680a7 0x354307805309b2 0x15a444282a50112))) (q (q (w 0x14e22685650ace 0x30626c802b0c35 0x35609685e50151 0x228a06bc1d517a9) (w 0x74c02980d701aa 0x159c2b488850112 0x14e152888f0bfa 0x3d4c0c281550525)) (q (w 0x2244d982928113 0x35e5f0887481ab 0x612072c23504f9 0x36446ee411b810a) (w 0x6161b28b2a8267 0x1dc20d6c7130c5d 0x2b8423e8bab0872 0x2c520dac069159a)))) (q (q (q (w 0x3e408741d5805a 0x43e361896e81f3 0x1aec29a87a9050d 0x5541298f9283eb) (w 0x183c11e8bce844b 0x9e66e989ee84c3 0x1052152c36b0da1 0xe2c14242b38d6e)) (q (w 0xa62167c35706aa 0x1ffc1948357049e 0x94c143434d925a 0xa1e5098a0f0656) (w 0x7d62ac8ab503e9 0x34521acc16511c1 0x954142438b83aa 0x51e05081468727))) (q (q (w 0xa4c181807f01c9 0x1ae435d832b011e 0x674248822504aa 0x95434189c481cb) (w 0xe2072c0e50922 0xb3c1414039829e 0xd44829827e833b 0xf461d289d6859f)) (q (w 0x387a1ffc56b0549 0xf2220ac4470566 0xef61de877f049e 0x1c005800d0525) (w 0x2e0198246800f 0x12e2006cb3714cd 0xe42f080d5024e 0xfac2b48365043e)))))))) (q (q (q (q (q (q (q (w 0x17842f540338bba 0x290c2ff89e4824f 0x1794181815b0852 0xd5c19583290532) (w 0x95424888d904b6 0xfac093803306c6 0x108e10c8f5e8793 0x1a218c3bd0511)) (q (w 0x1a22bc5df0bc6 0x1774003447d8bc2 0x185a24bc34f0bc2 0xa4a253c665046e) (w 0x9da039c07300fe 0x30a203fc2af056a 0x255a157c7550e9a 0xe2c4b742b59322))) (q (q (w 0x12a649f84a28717 0x12b62f485e7000d 0x12e2247c8b7091e 0x10406c80a70172) (w 0x12d637d83768967 0x96a25cc0bd000d 0x196c7aa44bf86c6 0x134627c85f68993)) (q (w 0xf6c11c84a90819 0x13443cf8c2907ba 0x231c41987c71dde 0x286c1538829142a) (w 0x13660f382399062 0xd5c5ad811308a1 0xda41fe815302fa 0xdda228c1fd0116)))) (q (q (q (w 0x137e1cc83a516d2 0x22c1b48c4b0111 0x1a6a044c5730426 0xeee7ba901b0776) (w 0x1c5417b82d50509 0x1c7436a8fad1c12 0x23040f0888685ab 0x139e1878e4e89c3)) (q (w 0x417c0b783030699 0x8f4225848d04ee 0x563608014891b 0x89416a848d0525) (w 0xb561b1808b0072 0x1b542bb842f10cd 0x379c432888709b2 0x20cc414875908da))) (q (q (w 0x220c43f8e931106 0x13c0ce836910ea 0x18a476b868118ba 0x95430788a7184a) (w 0x1d144bb448d8716 0x7e45ac8139065a 0x3b4424689ff02ba 0x177409b448d9296)) (q (w 0x3b5c34080090006 0x9543078c250c52 0x2a12001c48d1296 0xaa45f4448d847a) (w 0x22c1b48437050a 0xc359843784aa 0x123421a44d99296 0x2c0c04780070a6e))))) (q (q (q (q (w 0x25bc5ac8377094e 0x229c7cd8de10d82 0x13644a580030c1e 0x10dc001448d9da2) (w 0x2c0c37944379296 0x151456b8d66894f 0x1ec43ac8a751086 0x129c1bb83a50666)) (q (w 0x41c4a586c10c1e 0x1b04001843710f2 0xe3628685091a 0x252c21bc2551f51) (w 0xbec1c940038006 0xd440a783f500e6 0x9544e283691e3e 0x1ae420d42fb8cea))) (q (q (w 0xcec04743938922 0x124446c8ba70d72 0x1c741f5836304aa 0xe4c0278ed687eb) (w 0xd8c12a83eb06ae 0x252c20dc4910d72 0xc0c142448d8006 0x1a0c1c1808f0106)) (q (w 0x1ae419589c508d6 0x9542488393174e 0x252c24683eb06c6 0x672001c58b0006) (w 0x309476b8047009e 0x8ba023c2550c1e 0x2bc4988fa50f06 0x1f1c31d83a503be)))) (q (q (q (w 0x20a44df88330eb2 0xc77e40af9d26 0x32ac59689308007 0x8be5ba8332833b) (w 0x79c31e82390d8d 0x6ec074843e8473 0x3c0c2098f92850b 0xe4e0f4891a8707)) (q (w 0x1be221fc51d0d1d 0xca470a8cbd0732 0x8441b28f991d42 0x2164284826688d7) (w 0x1d64362815308d6 0xc31e86c71066 0x129e2bb842e891b 0x1c2434a8b0b14f9))) (q (q (w 0x354226cc66d0d06 0x286c0b044e9841e 0x13ae31e86c71062 0x13dc02f845d0901) (w 0x268c7d2819c80bf 0x1f1c3ac87470e9a 0x20cc09e814100c2 0x7843638eb115fa)) (q (w 0x4443aa840a833b 0xbbc0ef89a31d62 0x20cc3ac877b0f8e 0x5fa088c63d0d8e) (w 0x2ec02a85d90352 0x10bc14e86ff0522 0x69c146815f0c1e 0x15e42818745015a)))))) (q (q (q (q (q (w 0x2d143cb86c512a2 0x7f417788311436 0x20cc3ac8de70562 0x22dc0a9863d0d8e) (w 0x1b044b9896f0472 0x69c3078b02834f 0x17a42bb800709b2 0x20bc40f894b0bce)) (q (w 0x8e445b82ef0daa 0xe4c6f382b112e6 0x18f436388330eb2 0x69e00186c112de) (w 0x6a62d08c6b1051 0x27c44f84f304cd 0x37847cd87e1017e 0x254442c846b114e))) (q (q (w 0x123445b84eb020a 0x286c41987590d8a 0x226410885a11062 0x6a448d860f0c46) (w 0x1b0431e86c712de 0x252c0d383770006 0xaf42f484a6820b 0x3dc445b82b1051e)) (q (w 0x8e46f3839b0f0e 0x25cc36a839305de 0x20cc4b787590f8e 0x21e4083863d0d8e) (w 0x69e00186c1020a 0x41c0d38ecf06ed 0x20a450a810510f2 0x1b0431e896f0d8e)))) (q (q (q (w 0x198c73241058006 0x65c36086f3034f 0x29c34741978bc2 0x254429380870de6) (w 0x8bc26e803700be 0x3e9408a83bb1eb6 0x2ab46af83dd07b6 0x2d1440f8213119e)) (q (w 0x26ac3e38759137e 0x20a4418882f1682 0x1b1436386231066 0xbbc4b989330c7a) (w 0x246c0cb8377074a 0xc3608105002a 0x1794082405f8376 0x17e360805f116e))) (q (q (w 0x21e408381110385 0x41400a891b00be 0xc360893312e6 0xa9c7b1405f999e) (w 0x17d2082ceef09a2 0x2443474111911e 0x34c16683188123 0x17e02f858a832f)) (q (w 0x9243e6867f04d1 0xd7c483835102aa 0x16c3a341a98646 0x6747d280f514a6) (w 0x7e46f887c71ee2 0xe8436388330ef6 0x3dc3f1422f8866 0x16c07a87470e9e))))) (q (q (q (q (w 0x1dec6f881691d62 0x286c1a584d11066 0x3de31e86c71062 0x3da11cc5a519c9) (w 0x37c4268834b1e16 0x286c11c88330ef6 0x78431e86c71062 0x37340c5838081ef)) (q (w 0xc6415582a9035e 0x9a606d80d3059a 0x1152146cc4f01a9 0x3c347ca824d073e) (w 0x936230845f0a06 0xa4639486c9024d 0xdda02fc05f1df9 0xf6402f86bf0f72))) (q (q (w 0x123c44c42a78272 0x16845dc42b186ee 0xa9c1c583a503ce 0xe942d0882a859b) (w 0xe061d28bb88633 0x11ec3748229154d 0x22dc4a88087095a 0x17c42c88791132)) (q (w 0x16841d284010dc2 0xc6432086c116b2 0x3c41c081d303f6 0xc31185a11516) (w 0xe2c16682a7074a 0x20c450d8f4a859b 0x286c3f443198d8e 0xc621c0c6c71062)))) (q (q (q (w 0x21e218cc6c1093e 0x1b041c088b71032 0x274a18cc0030632 0x223c1c0c0030c6e) (w 0x44416682a70632 0x8440c24111859a 0x1a2c27741858e4e 0x444166c05f054f)) (q (w 0xc6626083ae8223 0x1ba437385a9075d 0x1b0425a805e8737 0xe6a217c1110743) (w 0x20a44df805f0d16 0xe6e1ee83db0d8e 0x100c0d4876f10f1 0x3e941cd8399074a))) (q (q (w 0x1dec360893307b2 0xc36388330f2e 0x6a608886c10386 0x19d4506800d1185) (w 0x10ba006c5250e4a 0x6a636089730352 0xb321cdc68b067d 0x344a841a98352)) (q (w 0xc31b864113a6 0x3c4203400d80be 0x26ac3c385c5014e 0x74c0ec8025022a) (w 0xddc1d3840d155a 0x1b143e387590df6 0x54345833f0006 0xa6c2f288b70de6))))))) (q (q (q (q (q (q (w 0x444360800d0352 0x1b1c419805f07b2 0xf6408886c1001a 0x7cc0f382b0802b) (w 0x44602f89ff0816 0x4440d4c3a50049 0x1012088c40b080a 0x20cc3e3840b0352)) (q (w 0x44419f41a98d8e 0x20cc3e3805f0d16 0xe8436080150d8e 0x1a2c19f80150352) (w 0xdda088c05f0d82 0x25bc114846d161a 0x1efc52c86c10662 0x5402f84df080a))) (q (q (w 0x56166894b111e 0x222a0d4c3810221 0x19d42ee895105a6 0x1c9400186410352) (w 0x444360800d00be 0x33d418c400d802a 0x26fc2d084851d22 0x4461cf86e8802b)) (q (w 0x3b6467a83af0dc9 0x201c2f941a9937e 0x6a62d081a88537 0x252c02f809506ed) (w 0x1b1c0d488288563 0xac419f82df05ce 0x1b043458003001a 0x6a6360896f00be)))) (q (q (q (w 0x252c44785a114a1 0xc00681a904c6 0x6a61c582cd0562 0x14ac16e8cfb1295) (w 0xc17686c5022a 0xa9c02f81a9001a 0xf6c25d400380be 0xe0018efc801b)) (q (w 0x1a08ac1cf035d 0x19d439285dd11c6 0x358427e8f0a8353 0xd2c419877b19d2) (w 0x4344188a1b03c2 0x4360f0883300d6 0x1be037807b0ce5 0x268c758813d055d))) (q (q (w 0x1b1c41987590f8e 0x3ac40b5814100c6 0x18e36388330ef6 0x6be4188a1b1a81) (w 0x73e041823d04ed 0x1d9a131c02f0005 0x37c40b480f50282 0x2d14419877b160a)) (q (w 0xa9e03586c71062 0x80a157cdf10961 0x347c53f840b07ba 0x34346b084a30f3e) (w 0x20cc3e386410696 0x3e0c4188a1b09fa 0x8e42688f6e8407 0x13a211cc34b05de))))) (q (q (q (q (w 0x8dc04742b18246 0x22440ed88ac811f 0x12e406c4125824a 0x1a06cc1ff1c76) (w 0xc4c71d80d90a2e 0xdac53c40d983fe 0xefc046895c859b 0xc4e50e899685db)) (q (w 0x403218cc5bb1a4d 0x1f8c18c813d00ba 0x1f143ba8a1b1ac2 0x7e41d289970f82) (w 0x5b43d282e880bb 0xbac2548fa508b6 0x1f1c566881f081a 0xf6c40888091016))) (q (q (w 0x140c1d2805d0bee 0xdac366413d8c62 0xba61b58da082db 0xc660fc83a5143d) (w 0x1dec5fc8df10ea9 0x3451f881109ea 0x1741ed83dd03f2 0x176115864a801b)) (q (w 0x21f2115c78d02d5 0xc1a1a5c89d0246 0x17dc1cc880b103e 0x140c31f85ed143e) (w 0x7f46544307933a 0x382c005861486ef 0x1cac32b89c70d62 0x145429080068017)))) (q (q (q (w 0xe8646e85588703 0x46a13cc2790ab1 0xbe47f4411b843a 0xd9c1f382ca85f3) (w 0x1ad436c86650532 0xb2e39786fd0e02 0xefe4c785a112c9 0x1d0a082ca1b0209)) (q (w 0x104c38a43e78756 0x100e1a983570d6a 0x214a00fc01f0881 0x1ec10544058dbe) (w 0x1ee1008c65013e 0x27c1d986f50361 0x4b4002821518ca 0x7c0818334800b))) (q (q (w 0x5c434c401f8882 0x1ac178850703ba 0x1e4c3ed829c82e3 0x19b40b587770417) (w 0xbc4283817103ba 0x272a0b8c63f00d6 0x16e400340098012 0xeac3ce42158b96)) (q (w 0x3464429429d873e 0x102e0fc85f28767 0x33c05e80991079 0x1c0c33540bd87c6) (w 0x1872067c1cf0c3a 0x10920e7c07f046e 0x1c9c20f423787da 0x3c43d543e38622)))))) (q (q (q (q (q (w 0x104e197826a87db 0x2d341008303046d 0xb841258c16846f 0x524003424b8796) (w 0x25945ac898e8797 0x218407f8170883f 0x27dc10c82211146 0x2e22217c983124e)) (q (w 0x273c3278f030cda 0x36fc45181ed0b26 0x25c4c185031fba 0xd8c807443392ba) (w 0x1ac4dd89db117e 0x2cc456888051a86 0x117c0f685030866 0x263417688a31306))) (q (q (w 0xf7c7ee8dbf012e 0x26744bc89a11416 0x10ce442895d124e 0x2e4c4298c210291) (w 0x179c4098673032a 0xcf445f860f156a 0x169c2c088a30836 0x22144bc85ed0a06)) (q (w 0xfac2c9895d133a 0x3c40b88860832b 0x26bc70388bf0702 0x183c029842f0bca) (w 0x1ca42ee81270792 0x25744ce81951306 0x249c2c98433110a 0xcbc7bb4195931a)))) (q (q (q (w 0x1ac3bd879702ce 0x183c0b884be885f 0x179410b88bf10c2 0x16ac4c188a30e52) (w 0x25ac2bf828b020e 0x2574493899d032a 0x263421986e1110a 0x179420441718b26)) (q (w 0xa420cac97901fe 0x2f6c0ee886100a6 0x381a204c9790286 0x2ecc15f445b80a6) (w 0xafe0358caf02d2 0x22fc20480f108b5 0x6560ca88a30bca 0x2674204c50315d9))) (q (q (w 0x260c0ca812688bb 0x656442895d08ba 0x120c0b3824d0825 0x1ac31f8b710ac2) (w 0x26fc566881f0836 0x2024405877b0f2e 0x140c2f78811100e 0x26744bc89951306)) (q (w 0x6541d5888512ba 0xb941488860849b 0x59c3bb879300a6 0x25744ce863f00d6) (w 0x3845fa82be80a7 0x3c408180f5065e 0x10bc3ef882500a6 0x179416e88bf0286))))) (q (q (q (q (w 0x12fc10c84270c7e 0x228c1268729024e 0x251c0ca8399075a 0x22144ae899d12f2) (w 0x260a029c3eb131a 0x50c45f85e502c2 0x1dec403841b1afe 0x41c2a187f7142a)) (q (w 0x26744bc805312d6 0x10cc442895d124e 0x14e02b8171131a 0x14a070c8ef01d5) (w 0x25e44c683df0046 0x183c3a483348047 0xc943fb81070eb2 0x59a0b0c979131a))) (q (q (w 0x5820b8c563044e 0x2214011896b0516 0x25e44c683df1342 0x2ac33384da82c3) (w 0x252403e868e8157 0xc6c1f08191014e 0x30b40558b190532 0x229c2228f9b0846)) (q (w 0x1ca409385e10c1e 0x177416985e507d6 0x228c0c8c219097e 0xf7c4d085930b56) (w 0x5844c18927131a 0x25e4011896b00a6 0x228c2fd8190832b 0x22fc0a18dd702e2)))) (q (q (q (w 0x1fb43bd89bb0bca 0x41c0ca85430fee 0x1774169802312d6 0x25e44c681611306) (w 0x1b0c0298927110a 0x37f45ed402392f2 0x14e657883b0946 0xbac14786a71f21)) (q (w 0x26fc4cb840d0582 0x50c09f87c70eb2 0x17dc0298811100e 0x251c2cb8319195e) (w 0x27042818979132a 0x351c0fc83a5133a 0xe940fc899d12ba 0x8c4bc83df1342))) (q (q (w 0x2d644b5808d110a 0x25e44c683df1342 0x4fe02b88850046 0x260c2df81a72095) (w 0x4fc6b84161827e 0x646035825082e3 0x1a04063848b011d 0x11c1388c25114e)) (q (w 0x3c412a860f08b6 0x22fc111819117b6 0x22144ce897902e2 0xe9409f89830802) (w 0x263401181611342 0x5c445f408f92ba 0x22144bc808f0286 0xf42047c057011a))))))))) (q (q (q (q (q (q (q (q (w 0x4e40b888bf0446 0x25e4011808f12d6 0xbc4b54023910a 0x31e09d8b22811f) (w 0x249c011867905b5 0x5866aa903c827f 0x5c64bc81a11341 0x2b120cac1f90ea5)) (q (w 0xb6c0118ca700a2 0x1dcc52c861280a3 0x2d6404741a182d6 0x1444428171027e) (w 0x204c14942278046 0x22fc1118478849b 0xe9444289790bca 0x89c4c1813f02e2))) (q (q (w 0x4fc083808e827f 0x8e0118051110a 0x26344fc89430381 0x3f74493871d0eb6) (w 0x26744ae89791342 0x23e1b2802280a3 0x249c207813f924e 0x23402881d31342)) (q (w 0x388a028c9a11fba 0x25e44d080510f4e 0xbdc6164051924e 0x2bd20b8cb4d046e) (w 0x1a6c34c87310cde 0x53603d814c8383 0x10d424584e30965 0x33e42ae85330a6a)))) (q (q (q (w 0x8c091817d029a 0xb740628861023e 0x16942d388a30382 0x17bc21c80550b26) (w 0x207c40286770902 0x74c3fd89bb0fb6 0xbb43ad845f0336 0x8c4ca8947131a)) (q (w 0x257428185ed08aa 0x39429d8979133a 0x3d5c4b540c58046 0x257428180c5029b) (w 0x8c4ee8051124e 0x39416a40c5933a 0x8c49380c50383 0x8c1888a48818b))) (q (q (w 0x10a415b83e48447 0x218410d8c1f1f9e 0x20142f884f30a0a 0xd144c6819b1376) (w 0x86e393895d0622 0x76c10d803900e5 0x88c45f80230b4e 0x86c1f188a28437)) (q (w 0x42452f421b8046 0x228c046896b0ff2 0x22c13b822907c6 0x277406283110436) (w 0x31602889270046 0x19240be81230af1 0x81c04785ed02a6 0x1f540cd421b8046))))) (q (q (q (q (w 0x66e4bc895d08be 0x54c51983c31f5d 0x1542f4819b131a 0x25ac45181230436) (w 0x10242c985a10b4e 0x26744ae8023040e 0x249c02880c5011e 0x116456c8d228437)) (q (w 0x14430806903ca 0x251c0be88c90022 0x1154047863f132a 0x48c2d285930a06) (w 0x228c10885a112d6 0x257445f84090b4e 0x160118979133a 0x2ae414a81731465))) (q (q (w 0xfac4d986730042 0x1540cd898d0072 0x228c0918211000a 0x164c2d085a712d6) (w 0x2574047821b0812 0x31402889270046 0x95c1cb4005933a 0x285c02488808023)) (q (w 0xd5c0788f1d0043 0xfc4047815302fa 0x26741cb80110b42 0x228a024c023040e) (w 0x66e4b589eb0956 0x1d433980390045 0x12601180490102 0x252410dc25d1c45)))) (q (q (q (w 0x88e4bc8b5b06ae 0x1a3c14c851d0809 0xb6c3078de1114e 0x23240aa809f028e) (w 0x74c0f288610446 0x2cbc1f580391146 0x2344b585a11d06 0x51e45f808f0046)) (q (w 0x84425580931fed 0x27ac45180cd0246 0x16842d3876512d6 0x2d3c59788110b26) (w 0x19cc17881e50a12 0x21c040807510c2 0x22fc047814700aa 0x267400284750092))) (q (q (w 0x31402889270046 0x1261a2898c800b 0x21842d381f1165d 0x292417f83151146) (w 0x15604780230e4e 0xfbc45185a717ed 0x1c9c02b898d1926 0x15445f808f0046)) (q (w 0x164938051000a 0x10d200ec2110039 0xe0a028c06d00f2 0x268419d8fc51466) (w 0x1409d89270046 0x9c0e44055827e 0x48c0be855d1366 0x169c4b588a30422)))))) (q (q (q (q (q (w 0x1aec1f585930b42 0x11744ae40279f32 0x249c0118055004e 0x15609f80050276) (w 0x1b622f863915a5 0xfac35a8a0d1c1d 0x25e402a87271f32 0x1409d89270046)) (q (w 0x16842d3819a80ab 0x3f1451984028103 0x268450583eb0676 0x82047c13b124e) (w 0x19cc01b807501be 0x22fc103801116b6 0x8c23a8081133a 0x4609d808d12d6))) (q (q (w 0x8445ad821b0ce5 0x25ac0088e831146 0x23c01c8f93011a 0x4ec493802312f2) (w 0x4602a813f000a 0xfac35a8a0d1c45 0x4ec00887271f32 0x249c0118979000a)) (q (w 0x282c7e28cd4800b 0x26847ee80050732 0x6341f04011924e 0xbdc1818b190532) (w 0x8441cc83f10842 0x1400883ad1146 0x8601189dd124e 0x218409d81e50eb5)))) (q (q (q (w 0x1cc273801d131a 0xe41f5822501ca 0x8c4ee8021117e 0x228c4ae8399124e) (w 0x26740028011075a 0x264158401d92f2 0x48c04c855c8043 0x1aec2bc84390bd2)) (q (w 0x9c7cc828d159e 0x140c10885ed02a6 0xfac01c895d133a 0xdb4163859c80ab) (w 0x193403686f71022 0x15445f81e5169e 0x18fc281897900d2 0x374202ac99d12ba))) (q (q (w 0x5c007896b0a96 0x22fc78e825f0eda 0x35ec62a804d1192 0xc2436e8a110652) (w 0x1544308ccd0d3a 0x4fc1f586f905ba 0x25741cc899d003a 0x228c10883ab073e)) (q (w 0x249c0028011075a 0x15c024400f8046 0x542007c927001e 0xa3433989eb02ee) (w 0xe40a98b5b004e 0x3c23a850906ca 0x228c0118207133a 0xfc40028011075a))))) (q (q (q (q (w 0x3c7408a4017924e 0x29c28e819301a6 0x5c4308087207a 0x81c00883ad1146) (w 0x141cc89270046 0x3947114017801e 0x76011892712f2 0xc6a013cc4b01a9)) (q (w 0x1b9432788a71e82 0x10e40be8e231192 0x3c450a89bf0a7e 0x14245a78a17100e) (w 0x25e44ce802310c2 0x10fc2e840498b42 0x5543b6809f053e 0x32f46bd86df1192))) (q (q (w 0x330c024869d0612 0x1be4013856d13d6 0x741b2803907d6 0x1b841d688a30422) (w 0x8c00b88bf0022 0x141cc89270bda 0x228a007c00f08ea 0x3c00883ad030a)) (q (w 0x160118927000a 0x3e034850500d9 0x460568a1d1545 0x85200bc079185d) (w 0x38ec1d9401d95e6 0x48c4cd8407061a 0x173432f40278046 0x17b400e80268093)))) (q (q (q (w 0x14b200ec0050802 0x8d46698035089e 0x9e182843d0142 0xda402b80471319) (w 0xbec71140358046 0x10c2c98b28809b 0x3ab44d081a307b2 0x287c0c3899d12d6)) (q (w 0x140f983a3006a 0xa62021c97912ba 0x156013809f05f2 0x6c420382ab1735) (w 0x7f409185cb0042 0x131c5394021814e 0x29c16480d31bb6 0x2ec00b84ad0886))) (q (q (w 0x54c02488130bd2 0x7ec0f38861117e 0x1734091830703a6 0x17b44ae80231fba) (w 0x1401a80431146 0x15e50f895c8093 0x8c40980170041 0x22fc25685e9029a)) (q (w 0x15c0fd81e710c2 0xd402489a1074a 0x14200899d0a06 0x12602188a312ba) (w 0x7202bc08501b1 0x74c0118079013e 0x22fc0b081fb10c2 0x228c024800503ce))))))) (q (q (q (q (q (q (w 0x134024406d8086 0x72039c9790046 0x21842568017014e 0x8c0fe88130022) (w 0x34a44d083a512ba 0x1cc02188a30092 0xb7c1d7401d800a 0x343420689d90dce)) (q (w 0x201c3e38759137e 0x130a03ac3a51022 0x29644df881513b2 0xb0c6b087bf0f3e) (w 0x1edc59785a500ea 0x7445f8075874a 0x251c69489a100e6 0x228c4ae8005132a))) (q (q (w 0x76024868b0086 0x52026c04d0045 0x191c40382c105ce 0xe942d083711652) (w 0x25ac03980158272 0x1a2c4bc8005003a 0x1b4126401d8092 0x12b429180a7040a)) (q (w 0x10c45181e7117e 0x740fd88610092 0x97a036c023000a 0x6c46ed84cf1ef6) (w 0x5fc00b818b0656 0x355c78e806d0af2 0x15c0538523040a 0x22fc0a985e7095a)))) (q (q (q (w 0x74c0fd81e710c2 0x10c4518049003a 0x5e00285ed0046 0x7cc6c4401d811a) (w 0x1264f881388087 0x14740c9844504d1 0x218404384ad014e 0x7f45ab83f701e2)) (q (w 0x228c02488bf08a2 0x4e42d083a50086 0x8c4ce801d12d6 0x5c4bc80050802) (w 0x1264bc804d0087 0x12b4528822908f5 0x540fd8861010e 0x5c200802303fa))) (q (q (w 0x3c47ee80430d16 0x188c45185a116ae 0x744b581390092 0x5200bc979000a) (w 0x12400b88bf03ce 0x10c345801d12d6 0x125a002c979000a 0x2eb429740158e52)) (q (w 0x16fc3068eff11a2 0x76265896a802f 0x144c184cb0069 0x70401140438046) (w 0xf643f74049806a 0x10e473581c90a8e 0x218447682f3039e 0x26741a6811b0306))))) (q (q (q (q (w 0x4e41d685ab0212 0x22c10488bf03b2 0x22445183690ae6 0x8c0028983006a) (w 0x25ac024892712f2 0x72c06740498086 0x124464844b047a 0x15cc04580431fba)) (q (w 0xda40028983006a 0xd64bc804d0046 0x35da021c4d30991 0x12682585bd0a42) (w 0x1ba2026c0051ae1 0x399c4d0833301f2 0x2d4116864f098a 0x2eac13a80cd0162))) (q (q (w 0x265403485070196 0xbbc31f802302ba 0x2b843df89bf14b2 0x1f0c40f87630f82) (w 0x144c181d9198a 0x5a02bc3a3006a 0x116a00bc71b0bba 0x1efc52c904b1ce2)) (q (w 0x26841d181d9198a 0x15c430821d002e 0x2574451804d117e 0xcc493899d0ad2) (w 0xd400289830046 0x1e3c825401792d6 0x25ac2b480170246 0x5e00289830046)))) (q (q (q (w 0x2ab2019d0110415 0x18fc034850701fa 0x1f0c40f803280af 0x18fc0348507155a) (w 0x5e4622403385de 0x10405f406d9e3a 0xf4c15580a515f2 0x6b2020c1b9080e)) (q (w 0x44c036825d026e 0x3f6c05380411e3a 0x412c2f085dd0bfa 0xb6c307803310c2) (w 0x249c1d282130026 0x25740c388a3154a 0x267401180051306 0xd44bc80170272))) (q (q (w 0x1bd2036c04d117e 0x1db404f81b1071a 0x263422f805710c2 0x84c4ce803512f2) (w 0x249c01180051306 0xaac7874057917e 0xf4c4e58407095e 0xcc430876d013e)) (q (w 0x5bc0b980570c1e 0x1b4464814f02aa 0x249c1d282130026 0x25740c388a3154a) (w 0x267401180051306 0xd44bc80170272 0x49a02bc04d117e 0x61c45180570b8a)))))) (q (q (q (q (q (w 0x25e400b80051306 0x97409b862e80af 0x29c0208f1d0226 0x17842ee86010e12) (w 0x84c009815f2096 0xcc4308057042e 0x13445f82db0c1e 0x2a944938139074a)) (q (w 0x61c451899d0046 0x25e44ae8017006a 0x412a019c0051306 0x13401988c91fb6) (w 0x5c01181871146 0xce002898312f2 0x6f42c3843b0ac5 0x3314485853f037e))) (q (q (w 0x21043e389bb145a 0x1ba44218839107e 0xcc2c98b5701f6 0x249c1d2804d117e) (w 0x4e40c388a3154a 0x25e44ca899d002e 0x144c180350046 0x17844c1401792ba)) (q (w 0x144c181a9000a 0x3f7200bc2db002e 0x232447f40338996 0x3f7436d88af0246) (w 0x8c00b85731342 0x72020c0051306 0xcc4c1401d9126 0x75c00e89828067)))) (q (q (q (w 0x2674178804d117e 0x8c0028017006a 0xf5c155831a80af 0x1ca41b28429084a) (w 0x15c493821f07d6 0x260c01188610066 0x228c00b8035000a 0x34c02584988067)) (q (w 0xde426b84cf0d1e 0x12439489c92096 0x87404385270ae6 0xbbc0ec801c8093) (w 0x13445f8049124e 0x228c019821d0186 0x260c01a802302ba 0x267400b8475000a))) (q (q (w 0x14642e289c8803b 0x1efa019c5732096 0x21841d28aad07da 0x22fc01a89270082) (w 0x741098033009a 0x8c00b80051306 0x27402c80c88093 0x28fc3ae87470166)) (q (w 0x42c32887990fc6 0x2e1c67a84dd01f6 0x164c25e8653152e 0x1d8c0f182f10332) (w 0x1efc4df8d5f0f86 0x1872025c3a5155a 0x2ac12380490576 0x412c28c8fdb088a))))) (q (q (q (q (w 0x218402688bf0096 0x132c4b58995128e 0x11d40618033124e 0x84c020899d02ba) (w 0x144c18035003a 0xa2020c0170046 0x2322014cf1d0172 0x12f4014817f047e)) (q (w 0x21c29382130ae6 0x2ac0cb80da8053 0xa482580a7088a 0xcc0208527010e) (w 0x5c01a801d0426 0x7600289830046 0x178422281a908ed 0x149401185732096))) (q (q (w 0x260c00e8725002e 0x140c1d84005800a 0x3f342c14017875a 0x223445d83fd038a) (w 0xb418589ad01fe 0x1b0c00287170262 0x1409885031746 0x14098802d0b5e)) (q (w 0x8e0168372803b 0x3bd400e80050262 0x760028131005a 0x1c5c00e8d8f063d) (w 0x7600281310026 0xa6201839917b9 0x25ea00ec01d0715 0x25dc0778879002e)))) (q (q (q (w 0x169c0d98b30802f 0xb443e898f01fe 0x1b0c63740338d86 0x682019c02d0066) (w 0xd60f680ff00d6 0x14020c02d0b5d 0x5c00280330093 0x2fec18f4033803a)) (q (w 0x140c0ae84711b36 0x7400b80330d86 0xb400b85af000a 0x226200bc01d000a) (w 0x226200ec0050046 0xb400b802386e6 0xb477a4017800a 0x5c00289510067))) (q (q (w 0x1eec26a40178716 0x21e423a891b1dbe 0x14098897b01de 0x194c1ff89608097) (w 0x25ec077887916b2 0xeb402580050262 0x4c443c897b03da 0x144bb80ef200a)) (q (w 0x8b416c404b802e 0x21fc00d8920809b 0x221c00d892880af 0x1b64fe86ca80b3) (w 0x1662039c117110d 0x45c43e407992b2 0x24a45da8d808103 0x14e2044c4e5010b)))))))) (q (q (q (q (q (w 0xfac1b38fc50052 0x27f4044806d13d2 0x1409c8475005a 0x29e44b6402981fe) (w 0x1e2036c36b07fe 0x5ac1328cc71c72 0x1dd440f8a1b0672 0x1f043e187c514b2)) (q (w 0xbbc6628a270f7e 0x1e61d1804d01fe 0x4e45c6873f12d1 0x1b4016802900f2) (w 0x1ca014c0050272 0x11d44f68a4f140a 0xa609c80050052 0x494437838710a1))) (q (q (w 0x27b402c891500db 0xa40f681f303e2 0x5c23a80050272 0xa8c04d40298096) (w 0x14242808cbf0032 0x2f2479381a5151e 0x662d383ad0212 0x1ce08b8ee110dd)) (q (w 0x169c07f842d0535 0x15c00c826e80f3 0x5d423a8627036e 0x26da02bc00500f2) (w 0xf1400c8a751082 0x1b0c04040198212 0x5d40168019149e 0x2dfc44140198802)))) (q (q (q (w 0x1403c80570032 0x66014804b002e 0xbf43448b191eb9 0x219c21485e90612) (w 0x6c39183eb1b62 0x7c40ed81b700da 0x640e981ed03e6 0x8c00b8005005a)) (q (w 0x5e1c58005005a 0x246c1ca873b0d99 0x25c1ea4019800a 0x8e2f6802d0486) (w 0x2592014c36b153d 0xa5c01686c30c46 0x6401683d50046 0x21e200cc017000a))) (q (q (w 0x12e361802381de 0x1b0c238405788e2 0x262c361897680db 0x159c311896080f3) (w 0x142f681310486 0x194c15280048103 0x7ac07f83a30102 0xb401489648103)) (q (w 0xe8c1c481870d86 0x3bd4040800501fe 0x1e4002802d0102 0x6400b8005005a) (w 0x141c70a81b48033 0x1efc4df8a590f82 0xb4285887c80f3 0x1401186c30103))))) (q (q (q (q (w 0x146778019002e 0x25ea00bc01d002e 0x36fc48f40198262 0x5c361802d131e) (w 0x29e200ec0050032 0x744b6891906fa 0x7600280190272 0x22ec10083670855)) (q (w 0xf1c2e6872f067a 0x25544c784710a06 0x6400b802d12fa 0xb2a044c005003a) (w 0x280a045c3c70b9a 0xdd4100847f1d12 0x23041f589fd06ce 0x1a34281845f00d6))) (q (q (w 0x5c045824312be 0xb400e8d970032 0x22604480050036 0x5c0448dbf00b1) (w 0x6401683d5000a 0x1b6c20a4059800a 0x15ac00b85cd0113 0x1642b58085000a)) (q (w 0x22200ec005003a 0x250c12240598ad6 0x25b448c872f1be6 0x6409c8017003a) (w 0x22c4b4401d800a 0x5c00e8925133e 0x7600280190272 0x1b0c01682cd131d)))) (q (q (q (w 0xed2042c0050032 0x111c2508e1f0d6e 0xe6450f40898ad6 0x2552045c1f9026a) (w 0x1734016808b00b2 0xe640788a2680b3 0x5c36180588117 0x7404280050032)) (q (w 0x1666ee8414803b 0x64016801d1fdd 0x75400c401d800a 0x21f200ec01d000a) (w 0x1b0c002802d1ce6 0x7600e80050032 0x74042c02d1fdd 0xc2a00ec0050032))) (q (q (w 0x4e44b6802d0d86 0x7600e80050032 0x1400e80410031 0x17740d3847c803b) (w 0x743e580170b8e 0x4a448d401d800a 0x94c0c0408d800a 0xf32047c8130526)) (q (w 0x23c187807b00de 0x4a448f407b9026 0x23400286c3005a 0x9e0968026811b) (w 0x1de04180770525 0x127482f84690131 0x111c0d580770112 0x41c56b005a))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,207993875794555023565875363844),(1,1736825),(2,16643981365),(3,14631420108),(4,544759509646406076895413239943),(5,76473745654662470675374121),(6,11419163613187714893413382348960883793238262276121),(7,31133418915280303409070097),(8,3578997148810605830161),(9,16979255381),(10,1013427027637182624),(11,131951865298997),(12,16711123030),(13,16711688345),(14,131949717815349),(15,97934354961478523006918681),(16,2810220601481976688523613115267203773498458165),(17,8053768216),(18,4362502177),(19,326708294948631376454746245724073586892840),(20,136904298897448),(22,2040039),(23,16174981321),(25,136902620143688),(26,37782510860099373970464793),(28,12953264275),(29,106390084321065883868045337),(32,136905304703063),(33,633898145717066786103086055556),(34,711654513232584737),(35,127007016288296),(36,1080929888783491125),(37,8053907480),(38,2213848002167532888069),(40,950343643813781641),(41,1182071540036068061029989426118991138512904214),(42,21925022533379590292305693411184837094980707196968),(43,136897251246104),(44,616560638454150998578984034345),(46,2535558721303479603190447170854920),(47,16107864185),(49,1349348909755331459756506900521918566605463572),(51,106113140523094),(54,136895036653592),(55,1080944184649654312),(57,1121513418693017624),(58,170159794802585820973937856674294785114143),(59,110510717607976),(60,29323785369374029200004221801542323529558062866449),(61,594275601278148973160167514152),(63,1067454278367510568),(64,136904297988120),(65,76171514195251367410638888),(66,138555176222807),(69,57127242399285560157085718),(70,65974993068072),(72,283149160955990372486338690967632228679721),(74,16980517095),(75,16980385985),(76,1080985420899664029),(81,71334740884036637108084869),(84,68009641239055924328562821),(87,20771641885507840472476410611734143001),(94,594275601278117447962775961745),(96,1017926228882071685),(99,373889325706566921832274010120),(103,5111761493001711203637071094784040),(104,136904298897460),(107,7379409281793667956759),(112,4685781376443537767613557111922801),(115,37783101119880935657177108),(116,1008893188150665249),(117,544757999522153730336105742449),(118,792349631389348204790984024089),(119,10268639318),(121,4464621025926817783833),(123,20771641885507841357924629749487099929),(128,8117526766915979214957),(130,583971066908357633179257087531747725533209),(134,62642404865037224442543075635033792537),(135,15033229408),(136,1711436584052023349),(139,14295834777),(140,86321663205428),(142,117107988783156),(143,39881383678052764526946196796031959173),(144,86321931657268),(147,16107970764),(149,1080950232232017972),(151,117108525670452),(152,16980582486),(153,7969952819826344042629),(156,8322211925),(158,766332336755270813637879150343337116718851044698197581849),(162,5517045693220848859899575601864712),(164,534854479835226631924347887669),(165,25994340227052891329839108),(177,10330568530181138620436),(178,11073388584),(182,17181909032),(184,9445602261633114284072),(186,548888),(189,16711688278),(196,1008889889078911009),(200,279800745708589962037226102809),(201,7564070381167729320071),(202,37782510824070576146161672),(206,164714279970289145548658712388655036702740),(207,557138912105542943020329926758),(211,139103322210509),(215,1697925785505505309),(219,136901613322264),(225,15100198942),(227,1153060608935583916),(244,9334921762551340900393),(250,616560638454150974389460566136),(257,20771641868173959839391464044267569183),(266,121510330744989),(267,77380107905922524700188817),(277,37781330178395118065844232),(279,164714279970289145548658712392503998537753),(280,37783101264007120459997213),(281,109959283499049),(284,3925366737142528083040649903252762928315883545),(285,75264487563933548794642484),(288,11611185204),(291,774709854475821097),(293,34155991790795351010910216),(295,11745419304),(297,11208286248),(298,15503515688),(300,136905372737749),(301,1080987618580562077),(303,1035923583015108649),(304,127007888285736),(305,16174882937),(307,207264452149328),(313,7969925795479465107591),(315,828759099466383400),(316,544758907139085328025174335541),(317,16643981364),(318,6789194543930004275240),(319,828759099600830504),(320,923348437818286216),(321,828753601908244520),(322,29233155155864110894540176063082547909818365239321),(323,6789117973938098339880),(324,12616892456),(327,3910993502291873857566),(329,9798992004),(331,136904298897601),(334,14610384314609596538926),(336,279805582297348167637781389332),(338,16711876648),(339,164713947257582587333734092807526443900953),(342,9445755388969925075104),(343,3122269042073628697510251163484095463016357913),(345,950367282373500969),(346,13577884612119143186529),(359,6973698020061322969128),(360,1153058408904704072),(363,141303955112000),(369,29319845655362830996938769),(372,16712081448),(378,87421308928086),(379,106114751782952),(384,828752501658509364),(392,132504104607784),(393,106692315703894354199748633),(395,7084346957107567919145),(396,309519165554746330809102573593),(400,16644735060),(401,1466420),(402,12544222867120810532889),(403,12013690932),(406,8523296565550492745781),(411,25691887514808089223266312),(414,29319661219451688064376857),(415,7516897344),(416,846777896961998900),(417,828760198978109492),(419,8043753310768690602117),(420,9187437901749918244977),(421,8486461622547485261848),(422,101166613708840),(423,9445746392767196111008),(428,101165002293288),(429,106114013380660),(430,12415565864),(431,12416393268),(432,16711622708),(433,12953526312),(436,12416393256),(437,16711622696),(439,391859900852183065),(442,1153027619828244625),(443,9187451413648580485268),(445,871579306721355262474341589084),(446,136902151184424),(447,1139532216055480406),(448,123709689569425),(453,1835104),(455,11806479192864413949969),(456,436896998315261972),(457,9334597484135240343593),(458,136902151184470),(461,16173940800),(462,4612194978516762591264),(464,72543666717164814279614598),(468,10268360756),(475,9298280526568509481108),(476,279794096136858633875023380488),(477,34714767393885434938667962935482419152891448508460),(478,106115556081704),(479,9298194957618987671645),(480,8154420252859139858485),(484,633897844186700767579745984552),(485,4422100148075936272540572547342389),(495,1139537709519003701),(499,11363757328498583478292),(505,12819202207),(506,139103724642344),(507,508960088569380881),(508,68010194880092555298668597),(509,1040437629546577960),(515,5111711971772292256281481385705525),(517,1585320401322909721),(520,18777455026484348793042802607000789000),(523,36572699452641923228180500),(524,136903694426152),(526,10330415394599534272529),(527,623991300856338407472222347289),(529,77379554359468629979152541),(536,12952436776),(539,16175128616),(544,1459212463857246212),(555,15101165727),(562,12027736550504854511622),(563,1040437627466203176),(567,4612122911576070422557),(568,136896043286552),(569,126457663250566),(579,15385719550347542175764),(580,3136216737647471829014),(581,117112150016204),(584,127006546477096),(585,1062968822561276041),(586,132505447014564),(598,1671327),(600,20106723552424035064771149813984206852),(614,132506319429833),(624,9297870665461944557601),(627,58337681405931762861875240),(630,534852666298923245296348700805),(639,103366442385460),(645,16711950489),(685,9187347846801881563281),(706,15436775508),(709,991284),(712,64077680562490220864774169),(717,534850852282842395259876597846),(719,113950113480817019111940113),(737,34155733486817281222803473),(745,10268745780),(746,1135030266232471708),(749,4464580493531446640672),(771,13023730101353877544982),(803,3579082717203525926944),(820,1139537714418983069),(834,16644571200),(838,31133418915280303409061913),(857,10201538584),(871,72544072590576479410651333),(887,102815881281686),(893,139104395993174),(899,16712081561),(903,9445858998153123594415),(927,140754200207561),(930,544997683828957216),(931,1787965337157812228),(938,2150098845719631791801134525636612),(939,1585335794820947993),(940,3547445),(941,34155954870289455863037974),(945,3481873),(956,3514649),(957,3547417),(958,136901815468084),(959,106115557081140),(962,16712081460),(968,12953575476),(971,3547433),(973,139104060407996),(974,1783483730447679532),(976,136901949571124),(982,136905372737689),(986,1116976830160502836),(987,563003285842657312),(989,4612122914324513988633),(990,136901815214132),(995,3547457),(996,7969862722541807911060),(1003,828749752678121524),(1004,136900204724276),(1008,84122774044758),(1010,954846144130785364),(1011,17181909044),(1017,12953239604),(1022,10604191774),(1023,1564844),(1025,80273342496854),(1031,689131017068421206),(1033,117108659953811),(1039,3481969),(1041,139100905914420),(1046,101166613708852),(1060,101166815035444),(1071,828760197904244788),(1076,1022420481855488052),(1095,1892404),(1106,136901949448244),(1108,101166680875060),(1122,828760198508224564),(1124,1116976830361927800),(1134,1080981019094589574),(1139,1121513416210751540),(1144,99135754491495030840434713),(1149,1387177408666705940),(1152,1013427027905683604),(1161,16980517084),(1189,1884281),(1203,89464347812963213304201221),(1215,1711436585125765173),(1227,96718677692073663508422681),(1235,2892057),(1236,154487894016032),(1237,10469974044),(1240,9445818456958035165357),(1241,104465953792135),(1243,1711473419906539573),(1247,3416445),(1248,37783101264009320020279328),(1256,16980582452),(1257,15436030054),(1259,26297272793355832021737497),(1260,1387177408263987241),(1264,117110941655092),(1270,977347095474798616),(1279,15033376864),(1280,62870046294216368882516103),(1281,77378373754333814076973206),(1289,101167016435862),(1290,3416405),(1293,3514721),(1297,176475643224084),(1299,19647258394216945212899348),(1309,101165137297460),(1315,959367887646138420),(1319,136903425425432),(1324,3416373),(1328,16711876660),(1335,1387177408666705956),(1336,2398346974700163596320),(1345,139103322153148),(1350,563003283292266521),(1360,1697925783357923348),(1365,34155733401248888772567060),(1370,990910679572783237),(1379,4868332964281059952614886513688712),(1385,31435650338658765257310216),(1392,3449129),(1405,3394583733124747935764),(1406,4464580457792821952520),(1410,4464440851152645595156),(1417,19647332181193240051105812),(1418,126458870366295),(1425,257506036793989633953746829320),(1438,4612172442924828983328),(1442,3514697),(1450,89464679944432381115809817),(1452,4612122914324849532953),(1462,126454441107486),(1463,99136086609449551411879953),(1470,436899747094331412),(1471,16711753881),(1475,4612194975767178092576),(1478,141303955292272),(1481,1040435979473903751),(1504,27808430090397065503047700),(1507,106390084321065883868069917),(1509,136903493492920),(1512,13422764104),(1521,309514328670786163637647212552),(1522,137454121820307),(1527,136904298799288),(1532,29319402933491865948987414),(1533,16711852185),(1552,119861063303365),(1558,106115557081245),(1593,16912449657),(1599,127007888842789),(1601,9335178530960543432861),(1608,62569327548896197049720968),(1612,954848893111279751),(1613,472943571497199703477906046984),(1622,9298059818841827450941),(1626,9445872506201682968733),(1628,99136086640987943144554504),(1630,106115355779217),(1634,11806425149670160670752),(1639,16107118704),(1644,990909029500035219),(1652,10330505466592283009046),(1653,869283249304879120),(1655,16711950537),(1680,119860593524822),(1681,31435650338658765123092488),(1684,139104395894941),(1685,563003285439774740),(1694,11806425149670160539665),(1698,16712081601),(1706,139104395894989),(1708,1153054009516957872),(1714,3578961113414436593686),(1717,1585329197751697481),(1726,851249055560073248),(1730,76171182090814244267925700),(1739,1080990367828746281),(1744,16712081592),(1758,9445602261633114284177),(1776,127008761307337),(1778,4464621008333759127584),(1790,15089733919008555704326),(1791,562996687027806228),(1795,1013428677710028948),(1826,11806353092076257116189),(1828,132506319429828),(1836,126458937524254),(1837,116009618104470),(1840,126454038454296),(1843,139104060448981),(1853,89464680084040120937947153),(1865,206716307120201),(1876,136905372639433),(1879,36573843402994766131306513),(1884,140754200305865),(1886,11806767449630455439392),(1890,61151627840759837748313717404443615249),(1892,16711950520),(1902,1585320401322631193),(1920,126458064986196),(1922,2040001),(1923,8523413684433733386406),(1929,1022438075987951764),(1938,111225344864159682557190192),(1944,864777999537676313),(1963,563003285440167996),(1973,6789122482486937550984),(1983,36573585040478146920652820),(1985,206716306792489),(1987,99135754568056224505733137),(1990,132506654982344),(1994,32040297616812779986280454),(1997,127008761258119),(2008,111225344855152482161532969),(2022,140754468593854),(2026,7464206540028564911541265600159783),(2028,4888605473991654558326919414390929),(2042,10330613552982870097937),(2048,112163072237632),(2050,702645110525304853),(2054,14647012049144898576388),(2084,132504910110884),(2089,12819341489),(2091,9187559513783263952992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613595 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x152044c2f5050d 0x2240378385025a 0xbac1b58813051e 0x7fc4cb840d0582) (w 0x4f440888b70f8e 0xfdc3db85f710b2 0x25c44a885031382 0x14016893312e6)) (q (w 0x741d2853b002e 0x9a02ac08d03f2 0xd3414381ff00de 0x50c45d836b1026) (w 0x255442e80530276 0x14016893b130e 0xfdc1ce8055002e 0x2341d281f90f6e))) (q (q (w 0x20c02a86c3003a 0x743708017000a 0xb4087897c804f 0x9e013838a80a7) (w 0x9c024c04912ed 0xa744e08440804f 0x118c6fe87470fa2 0x348c569810301ea)) (q (w 0x25cc499853b1556 0x140c319806b0496 0x14016897112a2 0x1c8c6de4055803a) (w 0x7840fb88b710b2 0x1400b839500aa 0x15418c891a80ab 0x1b4202ac01d12a2)))) (q (q (q (w 0x142b58089872a 0x3c40fc80e6811b 0x246c02c85cb076e 0x1402a856b011a) (w 0x15600e86e1002e 0x140c569856117f1 0xd9c6de408d80d6 0x2340fb885d05ae)) (q (w 0x22ec6cb8017123e 0xb44aa8503067a 0xb44aa8319000a 0x154361801d000a) (w 0xb5c365408d804e 0x162049c56b011f 0x7e417786470b26 0x1b0c2b58093074a))) (q (q (w 0x5c0028055011a 0x140298027003a 0xb473040278092 0x9c002856f0046) (w 0xb420c887c80a7 0x9c01180050d86 0xab4060405580a6 0x308446e82930362)) (q (w 0x7346168099000e 0x280c21285e902b2 0x8041f881b71026 0x23643787230bce) (w 0x211c007c1e5001d 0xb443e81b706ea 0x234433409390de 0x21d443787230126))))) (q (q (q (q (w 0x9c1c58023002e 0x22b2046c00500aa 0x2142049c01b06ee 0x245c0498349001e) (w 0x11c4046801b0246 0x9c1c58023002e 0x3e002805500a6 0x2554008834910b9)) (q (w 0x12c1d2802d10fa 0x9c1c5800f003a 0x3e00b800500aa 0x46002802700e6) (w 0x237407382730311 0x2642e583b701e2 0x15ac370844700b2 0x1540078011022e))) (q (q (w 0x3e00e8017000a 0x1400780410045 0x14014800f804e 0x6e14b891a8023) (w 0x9e0168297123d 0x22b44288f310821 0xa5c39085e5042e 0x17042b3806b08be)) (q (w 0xa5c48b4027804e 0x3c00b801b004e 0x1401680111b2e 0x207c7ea8b548037) (w 0x1f043e1807915c2 0x85c42c85071a7a 0x17044b889510e42 0x365c00780170ace)))) (q (q (q (w 0xbbc1d28005005a 0x9e008801d0036 0x177c0cf8c210565 0x2ad40c888bb0bc6) (w 0x5c2b385c112aa 0xe94002802d001e 0x9c008801d0036 0x7d2008c0270d86)) (q (w 0x664016887d0696 0x159c00880230d86 0x5c00785c1000a 0x1b8404180168023) (w 0x1640088005003a 0x170400285670022 0x25da007c017001e 0x3e002800f0082))) (q (q (w 0x15ec00280891235 0x23a008c00f02ba 0x5742bd80110d86 0x1402b800f000a) (w 0x6e2c8896e8023 0x6c361841f12f9 0x3c3708005005a 0xa600e8011004f)) (q (w 0x25944aa85031ead 0xe940078005005a 0x461c5801d0022 0x4600880290095) (w 0xa648d817b0009 0x5c41ba880706f5 0xc941be82d7142a 0xb41df8965123e)))))) (q (q (q (q (q (w 0x1b8400b80050d86 0x12e014801d001e 0x156a029c02d1e01 0x247c42e8ceb06ce) (w 0x201c76e86c3005a 0x1eec50a85c30732 0x14c08383250b42 0x7400b80050096)) (q (w 0xa458a8029001e 0x1402b8005005a 0x21f2013c01d004e 0x8c361802d16fe) (w 0x1240028011004e 0x246c1ca825a8023 0x9e0028011002e 0xb448f836704b5))) (q (q (w 0x5c00880270d86 0xdac7644017800a 0x3b2013c0050022 0x3c4b081071446) (w 0x9c00e8017074a 0x64472c400f8022 0x1b0c1d2802d12aa 0x5c00e8011001e)) (q (w 0x12007c005004e 0x1b0c00780110102 0x14677800f0046 0xba4007c0490022) (w 0x7e41154011800a 0x3c4c724401780d6 0x179c2f480071842 0x16942cb800d116e)))) (q (q (q (w 0x25cc00b80f10b26 0x18e4035805d1266 0x258438f873f12a2 0xa40168971001e) (w 0x3600280190022 0x200c0518661080d 0x85401b8523014e 0x17a40ff814b000e)) (q (w 0x24cc0dd85e71026 0x76002800f0262 0x22dc20587550625 0xb8c6748859003a) (w 0x3d402e800d1352 0xd444c801701e2 0x254431c806b009a 0x3c0fc871f0e7e))) (q (q (w 0xb44b889731266 0xe94200801112c2 0x3600280190052 0x2584006825912dd) (w 0xcda006c00f000a 0x1ac2f288b703be 0x6c1d28011020e 0x64006853b0052)) (q (w 0x6c39b82d1000a 0x64006853b0052 0x3a006c00f000a 0x3200bc0051a8a) (w 0xb400b891f0d86 0x30847244017800a 0xf3c005401b800e 0x1439585cd196a))))) (q (q (q (q (w 0x3f62005c00f0cae 0x126a00ec2150a46 0xc34239824700fa 0x35640c99049088a) (w 0xb42f485e7000e 0x14a4002871f0022 0x8547894027801e 0x6545f1889d01e2)) (q (w 0x355424a898f0452 0x179c003801b1842 0xb400780170bd2 0x1d44c7401b800a) (w 0x50c6b2889d0016 0x3c345801b1176 0x7e4008806b001a 0xb44c3893b002e))) (q (q (w 0x140168965000a 0x25f2005c00d0d86 0x3c016896504b2 0x34361800b000a) (w 0x22ec0ef89d68017 0x14016897d0bca 0x3409c8b59074a 0x3436180170016)) (q (w 0x259475489548017 0x1c3c18b401b805a 0x133432c82a90d62 0x440138d592092) (w 0x1c28d80170802 0x1438f85e70bd2 0x1b0c00d4027801e 0x34002800f0016)))) (q (q (q (w 0x2c2f289528037 0x5c006813916b2 0xac26d40298036 0x11142ea82a9048e) (w 0x19640138d592092 0x1c014851b1d72 0x14ec00885e70bd2 0x1c7c00d800d0026)) (q (w 0x1222008c005001e 0x57445980d703be 0x22e2009c139074a 0xe940ae80e913ae) (w 0x4c75c813916b2 0x2c00d871f0022 0x5c002800d001e 0xb4383887c8017))) (q (q (w 0x1b0c005800f000a 0x2e4a002c00b0046 0x1d14002400b8d76 0x1407f8f7e801b) (w 0xfd4079891a801f 0x4600286c113a6 0x25ec009c6c10009 0x1aec13c40118022)) (q (w 0x5e44884670922 0x12440ac86bb0741 0xf0c783401b88ce 0x21741b1807a8047) (w 0x522013c89d123e 0x2e4c50086b90d9e 0x17a405383470526 0x6c428806f2002))))))) (q (q (q (q (q (q (w 0x164c00b88130bce 0x17c1fe80271ad6 0x286c23a86c50b02 0x445468e931062) (w 0x7dc0fc81d3000a 0x13c0114017801a 0xca419584e702b6 0xd8c1fd82550d72)) (q (w 0x222442583eb0922 0x7dc00b88ad1176 0x2a3400681f903c2 0x460028ccf0022) (w 0x5e00286c10725 0x23745c985e90795 0x179c6b585930abe 0x26ac00b84e107fa))) (q (q (w 0x17c00681f913a6 0x286c00786c50b02 0x190465c843908ea 0x3e0c4188b4500d6) (w 0x2372006c0050022 0x2e2af85570016 0x2c00bc5e90131 0x25c444c88b707fa)) (q (w 0x10e4006810d0d82 0x1b142c0805f1972 0x2d14007806b0466 0x20bc40f82b51062) (w 0x4432084751f06 0x4c4bb400b800a 0x1435f800b001b 0x14359800513fe)))) (q (q (q (w 0x3e04b891a8017 0x1e747ca89672019 0x3c4bd40118282 0x18c3349004801f) (w 0x3c2f288b703be 0x24cc4b9863b12f6 0x1ca41e4400f800a 0x8e2f2800a8037)) (q (w 0x17c057801b1235 0x6e002897112e6 0xc2465e82490ddd 0xaf4170842316aa) (w 0x21641f580110e52 0x77444c813b1236 0xf9c20b816703be 0x23ec00d806b160a))) (q (q (w 0x1d643cb877b0c76 0x24cc4b98e931066 0x23c2008c005116e 0x1f4c00f846509ee) (w 0x5a401e8dfd0fa2 0x1d643bd863b054e 0x20cc0358831168a 0x24200fc0051d26)) (q (w 0x21641c080a70012 0x12dc054801f03ba 0x8642ee81270bc2 0x1704078853b08ea) (w 0x22dc00890050036 0x17c4b8800f0046 0x2600289330016 0x2448d83a50961))))) (q (q (q (q (w 0x22dc00881030036 0x2c4b8800f0046 0x14499897300be 0x1436080050d7e) (w 0x1acc0024009801a 0x1bec4bd40098012 0x25c404a897a8017 0x14ec001400d8012)) (q (w 0x14360800c801f 0x461cd8008801b 0x3e3200dc43712e1 0x25c423a88b70bd2) (w 0x77c157401f8012 0x1dec4df89b7003e 0x8cc7c188331052 0x4420083a50036))) (q (q (w 0x34002800908ea 0x1435f80050d82 0x2600286c110f2 0xa4a006c5e11f19) (w 0x183c7cd826119b2 0x3e6c5f282928023 0xc36a860f04c2 0x144b8895112f6)) (q (w 0x6e00286c10012 0x183c0088de10131 0x38442c4011805e 0xf0445b80651132) (w 0x67457e83990746 0x25cc499863d1bca 0x7e0fc80050006 0x22dc0708e7b10b1)))) (q (q (q (w 0xe641e0832f200a 0x7e46f2801f045e 0xbbc00189731266 0x18f436388330f2e) (w 0x11475e401f800a 0x25bc3348a830bca 0x1b1c41987c7003e 0xe4c04a89770c7a)) (q (w 0x141ef800303d2 0x144e9832d0036 0x6e0028c730012 0x32440e8818f000d) (w 0x56403880b7017a 0xfa434580eb0326 0xd3c22b40078402 0x1435f801a803f))) (q (q (w 0x25c400880028037 0x2a3444c800912a2 0x1436080050036 0x7a011c0050d7e) (w 0xc4b78729041a 0x240422b401f92a2 0x246c00f88b6804f 0x3c401388b6803f)) (q (w 0xfe42238d84804f 0x25bc00d86e10c1e 0x4c00489510046 0x244a8802f1296) (w 0xc0cc8013000a 0x444a54023800a 0x8c44c8003000a 0x14004801312a2)))))) (q (q (q (q (q (w 0x164c11481008023 0x1d640888a6f12fe 0x4e41489bf1066 0x244a880270005) (w 0x98c4bb4023800a 0x24013c951000a 0x18f455086c68053 0x6c011801f000a)) (q (w 0x1401485ed0012 0x77c662401f8022 0x107442c4023874a 0x5410c82211132) (w 0x1dec011891b0006 0x7c36388330f8e 0x4400d80290c7a 0x56002800912a2))) (q (q (w 0x141d281f91bc9 0x252c63f8330803f 0x1b1c4198759000a 0x1a011c0050c7a) (w 0x22dc3458859002e 0x1dec4a88ff5000f 0x246c31e86c71066 0x1a00bc399000a)) (q (w 0xe6400b832f1cf6 0x2a3444c89510046 0x1e5c499897301ee 0x1b1c419801f1236) (w 0xc00280270c7a 0x14004801512de 0x1436080110036 0x1e00286c110f2)))) (q (q (q (w 0x11a004c00b0715 0x1c08b800706d2 0x144a580050006 0x3f341bf89128017) (w 0x22641d18e4507b2 0x4648d87191a52 0x4200ac7fd0009 0x7a436388330f8e)) (q (w 0x25ec002800b12ee 0x396a008c38b12c2 0x1134563855d0592 0x12b42f480bb101e) (w 0x79c00a81531026 0x1e6c6418399198a 0x25442818fb10c9e 0x1734091868b022e))) (q (q (w 0x216410788330f8e 0x1b54417881f1d8a 0xe4c36388311436 0xe2c002800b12f6) (w 0x144b089ab000e 0xe8c6f240158022 0x441c9801503e6 0x25ec002800b0716)) (q (w 0x71c0d38d208023 0x1c6c73385dd0572 0x17b42df80091506 0x3c4bd89610022) (w 0x3abc0054009800a 0x3e00483a5000a 0x5740ba820312a1 0x25cc002800b000e))))) (q (q (q (q (w 0x13b4099401183ce 0x21c0bf87e10892 0x5610781230ada 0x17a42f3801d0959) (w 0x216400a8011116e 0x2444c8977001e 0xcfc0028003000e 0x15b42cd87c8801f)) (q (w 0x56091821106ca 0x12b2007c00f0715 0x204c40785e90042 0x1b1c2cf88b710b2) (w 0x100408b89510022 0x2437080050016 0x1a2c003838b1132 0x164c1334011801e))) (q (q (w 0x203c0be87e1023e 0xd94091868b0072 0x140c00286c70422 0x1c1c5801512a2) (w 0xfc0098f94802f 0x9b421c8621058a 0x1a47c38b6f1e4a 0x276400b885905e2)) (q (w 0x1e5c3ac8b45103e 0x1b1c4198831105e 0x4448d801512a2 0x25cc002800b0246) (w 0x1c1c588990012 0x3e0028003001e 0x381c2ac85e10915 0x1c2b485c10246)))) (q (q (q (w 0x14001800f1132 0x140d786c6801f 0x252a008c00f0012 0xe2c08b8005001a) (w 0x364bb80070022 0x1d8c19981450dd1 0x1efc3e18a59137e 0xe3c0f7850700d2)) (q (w 0xbbc004800f075a 0x14d402840138016 0x164c3f0855902fe 0xccc374845301e2) (w 0x193c52c89bf0c36 0x29c459e87bf0452 0x70a00ac007081a 0x252c307801503b2))) (q (q (w 0x25440098859043a 0x15a400682ef022e 0x1c00280110716 0x2400783ad0016) (w 0x203c7b588b6801b 0xe40e981db01e2 0x167c2ed848710b2 0x254436385031052)) (q (w 0x169c19f868b022e 0x3448d836500ce 0x1b84002800b000e 0xc004800f0332) (w 0x2600286c1000a 0x1904003811717a1 0xc00580050012 0x1e2c58005800a)))))))) (q (q (q (q (q (q (w 0x9ea004c005111d 0x62005c005000e 0x2c4e8800b010a 0xea443c400d800a) (w 0x21a430b400f800a 0xc9c08e83428023 0x414c4d94013800a 0x94c1ae827f0506)) (q (w 0x8c44324015800a 0x2f2c00540179106 0x763038bc68037 0xa2400980150525) (w 0xd841918a4702ca 0x2a009c0050016 0xa4a00fc0050f0a 0x29840054021914a))) (q (q (w 0x8a40634023800a 0x3c43ec80279476 0x25c44bb82ef0542 0x1ac0168d97004a) (w 0xd8400f801b12a2 0x1400780130016 0x4ec0f6801c8053 0x246c4f087f31132)) (q (w 0x3c4a8802912ee 0x7c00d8013001a 0x76002800b06c2 0x33143e28a1b0ead) (w 0x21d44ad8cad112a 0x55c01040298dc2 0xd8419183fd1426 0x1a3445e4021800a)))) (q (q (q (w 0x374000402b9316 0x229402d806102b6 0x843ff8a271646 0x28ec1a0813b0732) (w 0x239c09788a90452 0x256c01482ef0332 0x291c29d89ed1256 0xb40098d970646)) (q (w 0x2fec1b0801f0036 0x34012800b0d8a 0x1d6a000c0050046 0x5c0978a3b0276) (w 0x4c016888310fa 0x2fec1b0801f003a 0x400680250016 0x4bc0134017800a))) (q (q (w 0x8e002836111ce 0x11bc01180211111 0x1041778503067a 0x94000801700d6) (w 0x365c1918a47001a 0x6c00e802d0026 0x140058361003e 0xd8400d80328003)) (q (w 0x2a00bc0050016 0x84456402380da 0x86016891f0d1a 0x286c19e803b1111) (w 0x9ac01587950a06 0x1f6412481570452 0x229411d83510526 0x844f087910fe6))))) (q (q (q (q (w 0x400b802300d6 0x7c00d8d97003a 0x291c5fd802d001a 0x4c00583610646) (w 0x3441c54001800a 0x6002800b0002 0x9dc155807f0021 0x412008c00502ca)) (q (w 0x62009c1e10ef2 0x269c14240178272 0x17b400987c50472 0x16845c382ef02ba) (w 0x141a0401383f2 0x6e00283228033 0x13fa00ec0050481 0x143be401f800a))) (q (q (w 0x8e00287a08043 0x1ef2013c0050fad 0x143bf4029800a 0xb600287e68057) (w 0x2122017c0051045 0x1442f4033800a 0xde00288a8806b 0x174a01cc0051189)) (q (w 0x143da403b800a 0xfe0028118807b 0xd82020c00506bd 0x140904045800a) (w 0x126002812a808f 0x592025c00506b5 0x1411d404d800a 0x960028024809f)))) (q (q (q (w 0xd72028c0051059 0x141804053800a 0x15e002843080ab 0xd6202cc0050511) (w 0x141de405b800a 0x17639b816c800b 0x17e000857b0549 0xb3a030c0031109)) (q (w 0x6c4d0802f049e 0xbe02c8053009a 0x1c0178b8d0059 0xec02a8292805b) (w 0x25aa017c053009a 0x14c00080071b42 0x260a02ac00112d2 0x9402d80f11a56))) (q (q (w 0x14c003802d00aa 0x2602003c0531b42 0x16c07880071a56 0xb402a802500a6) (w 0xe401f8292800f 0xe6029805b0036 0x540248dff1141 0x154003800b00ba)) (q (w 0x3c402c804d005a 0x9fa003c05300b6 0x14c188802b049e 0x1c02680590d0a) (w 0x2492016c0531b42 0x1e003802d00ae 0x13400882b90925 0xa02008c05900a6)))))) (q (q (q (q (q (w 0xc7406784a508e6 0x1612016c2770062 0xb2018c0090002 0x1ffc071804f00ee) (w 0x2402f8011069a 0x1004003868b00b6 0xbc152800d0dc2 0x134167824f002a)) (q (w 0x2c00d805900a6 0x1e029800b1d92 0x93c13e87e50095 0x448c802b05ee) (w 0x14c02d8059009a 0xdbc448400d800e 0x246c017803910de 0x1c0068005002a))) (q (q (w 0x1602680590732 0xfcc12f80371931 0xc01e40078066 0xc84030839101e2) (w 0x3c1c580250002 0x3c46be80188007 0x293c09c85a116fa 0x41c58003008a)) (q (w 0xe00780250036 0x7c15589b10085 0x23243928051003a 0x22144ce803b0082) (w 0xc00780010d82 0x17b43d69056801b 0x36844414011808a 0xc00680450022)))) (q (q (q (w 0xf642d58bc0801b 0x3c402383531146 0xf401d80411192 0xc8436080610272) (w 0x3c012801b0002 0x36002800d05de 0xc006850b1cc1 0xeea001c009001e)) (q (w 0x1b8c1d389bf103e 0x1dcc3bb83dd07b6 0x58c5898afb144e 0x36844bb400d8286) (w 0x4600586c3008a 0x240088da11315 0x82008c00b008a 0x5659183990452))) (q (q (w 0x6c0118c9b06a9 0x25c431982ef004a 0x2fbc4a8806b0012 0x5c499801312de) (w 0x114018801112e6 0x7600180050016 0x7409d80150771 0x25bc5f7895100d6)) (q (w 0x24cc4b880130c66 0xc012800912e6 0x1400882ef008a 0x560058031002e) (w 0xe6400c401d8d86 0x2554006819101e2 0x4c4be8bef1b2e 0x5400e893b130e))))) (q (q (q (w 0x1a2c1778031002e 0xc00580450022 0x9400280090036 0xd540038026801b) (w 0x2400d80010046 0xd2000c045000a 0xbd4003c0290116 0x22dc07780010276)) (q (w 0x34012801b001e 0x1b14002801105de 0xa4a007c00b008a 0x4ec0ac8157000e) (w 0x245b640018002 0x574000800f001a 0xbbc00580450006 0x1400d80250022))) (q (w 0x247c361891b0003 0x2a000c0090002 0x11e0a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h64 h81 h91 h107 h111 h114 h116 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613595 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z806,Z1606,(R u111 Z2469 111)⟩,⟨⟨Z182,Z3935,Z182,Z182⟩,(R Z1038 u116 116),(R Z1843 u44 44),(R u127 Z2849 127)⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,Z1218,Z2025,(R Z3210 u122 122)⟩,⟨⟨Z614,Z4137,Z614,Z614⟩,Z1440,(R Z2274 u107 107),Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,Z823,Z1653,Z2613⟩,⟨⟨Z285,Z3957,Z285,Z285⟩,(R u21 Z1080 21),(R Z1870 u116 116),Z2899⟩,⟨⟨Z497,Z4073,Z497,Z497⟩,Z1234,Z2052,(R u127 Z3296 127)⟩,⟨⟨Z691,Z4165,Z691,Z691⟩,Z1511,Z2341,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u114 Z927 114),(R Z1737 u50 50),Z2667⟩,⟨⟨Z353,Z3979,Z353,Z353⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z517,Z4093,Z517,Z517⟩,(R Z1337 u122 122),(R (R Z2139 u41 41) u44 44),Z3317⟩,⟨(R Z747 u47 47),Z1539,Z2368,Z3616⟩⟩,⟨⟨⟨Z155,Z3915,Z155,Z155⟩,Z989,Z1774,Z2795⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4020,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1189,(R u101 Z1985 101),Z3158⟩,⟨⟨(R Z586 u28 28),(R Z4114 u107 107),(R Z586 u28 28),(R Z586 u28 28)⟩,(R u91 Z1424 91),(R u59 Z2190 59),Z3380⟩,⟨Z784,(R u91 Z1580 91),(R u127 (R u111 Z2416 111) 127),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,(R Z1630 u64 64),Z2476⟩,⟨⟨Z186,Z3940,Z186,Z186⟩,(R u21 Z1044 21),Z1848,Z2855⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,Z1222,Z2031,(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,(R u85 Z1475 85),(R u111 (R u101 Z2304 101) 111),Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,Z883,Z1657,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z291,Z3963,Z291,Z291⟩,(R u85 Z1103 85),(R u101 Z1891 101),(R Z2908 u116 116)⟩,⟨⟨Z501,Z4077,Z501,Z501⟩,(R u121 (R u91 Z1274 91) 121),Z2056,(R u127 Z3300 127)⟩,⟨Z703,Z1516,Z2346,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,Z936,Z1753,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z374,Z3990,Z374,Z374⟩,(R u85 Z1156 85),(R u101 Z1933 101),Z3097⟩,⟨⟨(R Z533 u27 27),Z4098,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u91 Z1369 91),(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨(R u111 Z759 111),Z1543,Z2372,Z3620⟩⟩,⟨⟨⟨Z160,Z3920,Z160,Z160⟩,(R Z1011 u28 28),Z1798,Z2799⟩,⟨⟨(R u65 Z443 65),(R Z4024 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,(R u111 (R u101 Z1995 101) 111),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4120,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u91 Z1428 91),Z2262,Z3412⟩,⟨Z788,(R u91 Z1585 91),(R u127 (R u111 Z2428 111) 127),Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3764,Z35,Z35⟩,Z815,Z1635,(R u114 Z2574 114)⟩,⟨⟨Z191,Z3946,Z191,Z191⟩,(R u85 Z1060 85),Z1855,Z2875⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,Z1226,Z2044,(R u127 Z3252 127)⟩,⟨⟨Z650,Z4154,Z650,Z650⟩,(R u85 Z1488 85),(R u101 Z2320 101),Z3510⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z908 u50 50),(R u101 (R u65 Z1692 65) 101),Z2653⟩,⟨⟨Z305,Z3968,Z305,Z305⟩,(R u85 Z1107 85),(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨⟨Z505,Z4082,Z505,Z505⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2061,Z3304⟩,⟨Z719,Z1527,Z2356,Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,(R u114 Z1757 114),Z2767⟩,⟨⟨Z400,Z3999,Z400,Z400⟩,(R u85 Z1166 85),(R u101 Z1937 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z543,(R Z4104 u107 107),Z543,Z543⟩,(R (R u91 Z1389 91) u123 123),Z2152,Z3328⟩,⟨Z771,Z1547,Z2376,Z3641⟩⟩,⟨⟨⟨Z174,Z3926,Z174,Z174⟩,Z1017,(R Z1815 u107 107),Z2813⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,Z1201,(R u101 Z2000 101),Z3194⟩,⟨⟨Z598,(R Z4126 u107 107),Z598,Z598⟩,Z1432,Z2266,Z3432⟩,⟨Z792,(R u127 Z1589 127),(R (R Z2457 u44 44) u47 47),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,Z819,Z1645,(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨(R Z269 u5 5),(R Z3951 u107 107),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1866,(R Z2884 u64 64)⟩,⟨⟨Z491,Z4068,Z491,Z491⟩,Z1230,Z2048,(R u127 Z3292 127)⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,Z1500,Z2333,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,Z923,Z1712,Z2657⟩,⟨⟨Z333,Z3972,Z333,Z333⟩,(R u85 Z1111 85),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨⟨Z510,Z4086,Z510,Z510⟩,(R (R Z1314 u28 28) u58 58),(R Z2112 u107 107),Z3308⟩,⟨Z723,Z1533,Z2362,Z3612⟩⟩,⟨⟨⟨Z147,(R Z3908 u107 107),Z147,Z147⟩,(R u91 Z979 91),Z1770,(R u114 Z2791 114)⟩,⟨⟨Z404,Z4011,Z404,Z404⟩,(R u85 Z1171 85),(R u101 Z1941 101),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z555 91),Z4109,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R u91 Z1393 91) u123 123),(R Z2166 u122 122),Z3339⟩,⟨Z780,Z1553,Z2380,Z3654⟩⟩,⟨⟨⟨Z178,(R Z3930 u107 107),Z178,Z178⟩,Z1026,Z1825,Z2839⟩,⟨⟨Z465,Z4035,Z465,Z465⟩,Z1214,Z2019,(R Z3205 u122 122)⟩,⟨⟨Z607,(R Z4130 u107 107),Z607,Z607⟩,Z1436,(R Z2270 u107 107),Z3437⟩,⟨Z796,(R u91 Z1596 91),(R (R Z2461 u44 44) u64 64),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,Z807,Z1609,Z2472⟩,⟨⟨Z183,Z3936,Z183,Z183⟩,(R Z1039 u116 116),(R Z1844 u44 44),(R u127 Z2850 127)⟩,⟨⟨Z473,(R Z4040 u107 107),Z473,Z473⟩,Z1219,Z2028,(R u127 Z3239 127)⟩,⟨⟨Z615,Z4138,Z615,Z615⟩,Z1446,Z2276,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,Z825,Z1654,Z2636⟩,⟨⟨Z286,Z3958,Z286,Z286⟩,(R u21 Z1082 21),(R u37 (R Z1888 u5 5) 37),Z2900⟩,⟨⟨Z498,Z4074,Z498,Z498⟩,(R u121 (R u91 Z1265 91) 121),Z2053,(R u127 Z3297 127)⟩,⟨Z694,Z1512,Z2342,Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u114 Z928 114),Z1749,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z366,Z3981,Z366,Z366⟩,(R u21 Z1140 21),(R u37 Z1913 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z519,Z4095,Z519,Z519⟩,(R Z1338 u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3318⟩,⟨Z751,Z1540,Z2369,Z3617⟩⟩,⟨⟨⟨Z156,Z3916,Z156,Z156⟩,Z1002,Z1775,(R u114 Z2796 114)⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,(R u111 (R u101 Z1986 101) 111),Z3178⟩,⟨⟨(R Z587 u44 44),Z4115,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u91 Z1425 91),(R (R (R Z2192 u41 41) u44 44) u47 47),Z3395⟩,⟨Z785,Z1582,(R u111 Z2417 111),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,Z811,(R (R Z1631 u28 28) u64 64),Z2479⟩,⟨⟨Z187,Z3941,Z187,Z187⟩,(R u21 Z1046 21),Z1849,Z2859⟩,⟨⟨Z479,Z4045,Z479,Z479⟩,Z1223,Z2034,(R u127 Z3246 127)⟩,⟨⟨Z645,Z4150,Z645,Z645⟩,(R u85 Z1478 85),(R u101 Z2310 101),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,Z894,Z1658,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z293,Z3964,Z293,Z293⟩,(R u85 Z1104 85),(R u101 Z1892 101),Z2909⟩,⟨⟨Z502,Z4079,Z502,Z502⟩,(R u121 (R u91 Z1277 91) 121),Z2057,Z3301⟩,⟨Z709,Z1518,Z2348,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3897,(R u65 Z127 65),(R u65 Z127 65)⟩,Z943,(R u114 Z1754 114),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z378,Z3993,Z378,Z378⟩,(R u85 Z1157 85),(R u101 Z1934 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z538 u27 27),Z4099,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u91 Z1372 91),Z2144,Z3323⟩,⟨Z761,Z1544,Z2373,Z3632⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,(R Z1013 u28 28),Z1801,Z2803⟩,⟨⟨(R u65 Z447 65),Z4025,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1197,(R u101 Z1996 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4121,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u91 Z1429 91),Z2263,Z3417⟩,⟨Z789,(R u127 (R u91 Z1586 91) 127),(R u111 (R Z2430 u107 107) 111),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,Z816,Z1641,(R u114 Z2586 114)⟩,⟨⟨Z247,Z3948,Z247,Z247⟩,(R u85 Z1062 85),Z1859,(R Z2880 u64 64)⟩,⟨⟨Z486,Z4065,Z486,Z486⟩,Z1227,Z2045,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z654,Z4155,Z654,Z654⟩,(R u85 Z1490 85),Z2329,Z3512⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,Z920,(R u101 (R u65 Z1698 65) 101),Z2654⟩,⟨⟨Z308,Z3969,Z308,Z308⟩,(R u85 Z1108 85),(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨Z506,(R Z4083 u107 107),Z506,Z506⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2096 121),Z3305⟩,⟨Z720,Z1529,Z2358,Z3570⟩⟩,⟨⟨⟨Z139,Z3905,Z139,Z139⟩,(R u91 Z970 91),(R u114 Z1758 114),Z2768⟩,⟨⟨Z401,Z4003,Z401,Z401⟩,(R u85 Z1167 85),(R u101 Z1938 101),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u91 Z544 91),Z4105,(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R u91 Z1390 91) u123 123),Z2154,Z3331⟩,⟨Z777,Z1548,Z2377,Z3651⟩⟩,⟨⟨⟨Z175,Z3927,Z175,Z175⟩,Z1018,(R Z1817 u107 107),(R Z2832 u63 63)⟩,⟨⟨Z460,Z4030,Z460,Z460⟩,Z1202,Z2011,Z3198⟩,⟨⟨Z600,(R Z4127 u107 107),Z600,Z600⟩,Z1433,Z2267,Z3433⟩,⟨Z793,(R u91 Z1591 91),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,Z820,Z1647,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R Z270 u5 5),Z3952,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R Z1867 u116 116),(R Z2885 u64 64)⟩,⟨⟨Z492,(R Z4069 u107 107),Z492,Z492⟩,Z1231,Z2049,(R u127 Z3293 127)⟩,⟨⟨Z688,Z4159,Z688,Z688⟩,Z1501,Z2335,Z3519⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u114 Z924 114),Z1723,Z2664⟩,⟨⟨Z334,Z3974,Z334,Z334⟩,(R u85 Z1112 85),(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,Z1325,Z2117,Z3309⟩,⟨Z724,Z1536,Z2365,Z3613⟩⟩,⟨⟨⟨Z149,Z3909,Z149,Z149⟩,(R u91 Z980 91),Z1771,(R u114 Z2792 114)⟩,⟨⟨Z405,Z4013,Z405,Z405⟩,Z1180,Z1957,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z560 u107 107),Z4110,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u91 Z1421 91),(R Z2167 u122 122),Z3341⟩,⟨Z781,Z1556,Z2381,Z3656⟩⟩,⟨⟨⟨Z179,Z3931,Z179,Z179⟩,Z1029,(R Z1839 u44 44),(R u127 Z2840 127)⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,Z1215,Z2020,(R Z3206 u122 122)⟩,⟨⟨Z610,(R Z4131 u107 107),Z610,Z610⟩,Z1437,(R Z2271 u107 107),Z3439⟩,⟨Z797,(R u127 (R u91 Z1597 91) 127),(R u111 Z2462 111),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,(R (R Z1628 u28 28) u64 64),Z2473⟩,⟨⟨Z184,Z3937,Z184,Z184⟩,(R Z1040 u116 116),Z1845,Z2851⟩,⟨⟨Z474,Z4041,Z474,Z474⟩,Z1220,Z2029,(R u127 (R u111 Z3240 111) 127)⟩,⟨⟨Z616,Z4139,Z616,Z616⟩,Z1447,(R u37 Z2285 37),Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z836 1) 21),Z1655,Z2639⟩,⟨⟨Z287,Z3959,Z287,Z287⟩,(R u21 Z1085 21),(R u101 Z1889 101),(R Z2906 u116 116)⟩,⟨⟨Z499,Z4075,Z499,Z499⟩,(R u121 Z1268 121),Z2054,(R u127 Z3298 127)⟩,⟨Z697,Z1513,Z2343,Z3534⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u114 Z929 114),(R u114 Z1750 114),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z370,Z3983,Z370,Z370⟩,(R u21 Z1142 21),(R u37 Z1915 37),Z3052⟩,⟨⟨Z521,Z4096,Z521,Z521⟩,(R Z1339 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3319⟩,⟨(R u111 Z754 111),Z1541,Z2370,Z3618⟩⟩,⟨⟨⟨Z158,Z3918,Z158,Z158⟩,Z1005,Z1791,(R u114 Z2797 114)⟩,⟨⟨(R u65 Z440 65),Z4022,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1191,(R u101 Z1987 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4117,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u91 Z1426 91),Z2260,Z3399⟩,⟨Z786,(R u127 Z1583 127),(R u127 (R u111 Z2418 111) 127),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,Z813,(R (R Z1632 u28 28) u64 64),Z2487⟩,⟨⟨Z188,Z3943,Z188,Z188⟩,(R u21 Z1052 21),Z1851,Z2871⟩,⟨⟨Z480,Z4046,Z480,Z480⟩,Z1224,Z2042,(R u127 (R u111 Z3247 111) 127)⟩,⟨⟨Z647,Z4151,Z647,Z647⟩,(R u85 Z1481 85),(R u101 Z2311 101),Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,(R u37 (R u1 Z1666 1) 37),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z296 u69 69),Z3966,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1894 101),(R Z2910 u116 116)⟩,⟨⟨Z503,Z4080,Z503,Z503⟩,Z1288,Z2058,Z3302⟩,⟨Z715,Z1519,Z2353,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z962 u27 27),(R u114 Z1755 114),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z379,Z3995,Z379,Z379⟩,(R u85 Z1158 85),(R u101 Z1935 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z539,Z4100,Z539,Z539⟩,(R u91 Z1375 91),Z2145,Z3325⟩,⟨(R u111 Z763 111),Z1545,Z2374,Z3635⟩⟩,⟨⟨⟨Z172,Z3923,Z172,Z172⟩,(R Z1014 u28 28),Z1810,Z2806⟩,⟨⟨(R u65 Z450 65),Z4027,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1199,(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z593,Z4122,Z593,Z593⟩,(R u91 Z1430 91),Z2264,Z3424⟩,⟨Z790,Z1587,Z2435,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,Z817,Z1642,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z258,Z3949,Z258,Z258⟩,(R u85 Z1064 85),Z1862,(R Z2881 u64 64)⟩,⟨⟨Z488,Z4066,Z488,Z488⟩,Z1228,Z2046,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R Z669 u69 69),Z4156,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1493 85),Z2330,Z3514⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,Z921,(R u101 (R u65 Z1703 65) 101),Z2655⟩,⟨⟨Z309,Z3970,Z309,Z309⟩,(R u85 Z1109 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨⟨Z507,(R Z4084 u107 107),Z507,Z507⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2100 121),Z3306⟩,⟨Z721,Z1530,Z2359,Z3604⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R u91 Z971 91),Z1760,(R Z2776 u50 50)⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,(R u85 Z1168 85),(R u101 Z1939 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u91 Z546 91),Z4107,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R u91 Z1391 91) u123 123),Z2156,Z3333⟩,⟨Z778,Z1550,Z2378,Z3652⟩⟩,⟨⟨⟨Z176,Z3928,Z176,Z176⟩,Z1021,Z1818,(R u127 Z2837 127)⟩,⟨⟨Z462,Z4031,Z462,Z462⟩,Z1205,Z2016,Z3199⟩,⟨⟨Z601,(R Z4128 u107 107),Z601,Z601⟩,Z1434,Z2268,Z3434⟩,⟨Z794,(R u127 (R u91 Z1592 91) 127),(R (R Z2459 u47 47) u64 64),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,Z1650,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R Z272 u5 5),Z3954,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1077 21),(R Z1868 u116 116),Z2887⟩,⟨⟨Z495,Z4070,Z495,Z495⟩,Z1232,Z2050,(R u127 Z3294 127)⟩,⟨⟨Z689,Z4162,Z689,Z689⟩,Z1504,Z2339,Z3521⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u114 Z925 114),Z1727,Z2665⟩,⟨⟨Z335,Z3977,Z335,Z335⟩,Z1129,(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z513,Z4090,Z513,Z513⟩,Z1331,Z2135,Z3310⟩,⟨Z727,Z1537,Z2366,Z3614⟩⟩,⟨⟨⟨Z150,Z3911,Z150,Z150⟩,(R u91 Z982 91),Z1772,Z2793⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,Z1182,Z1958,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,(R u91 Z1422 91),(R Z2168 u122 122),Z3372⟩,⟨Z782,Z1561,(R u127 (R u111 Z2411 111) 127),Z3658⟩⟩,⟨⟨⟨Z180,Z3933,Z180,Z180⟩,Z1036,Z1841,(R u127 Z2841 127)⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,Z1216,Z2022,(R Z3207 u122 122)⟩,⟨⟨Z612,Z4134,Z612,Z612⟩,Z1438,(R Z2272 u107 107),Z3458⟩,⟨Z804,(R u127 (R u91 Z1598 91) 127),(R u111 Z2466 111),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,Z809,(R (R Z1629 u28 28) u64 64),Z2474⟩,⟨⟨Z185,Z3938,Z185,Z185⟩,(R Z1041 u116 116),Z1846,(R u127 Z2852 127)⟩,⟨⟨Z475,Z4043,Z475,Z475⟩,Z1221,Z2030,(R u127 Z3241 127)⟩,⟨⟨Z617,Z4148,Z617,Z617⟩,(R u21 Z1449 21),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z842 1) 21),Z1656,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z288,Z3961,Z288,Z288⟩,Z1102,(R u101 Z1890 101),(R Z2907 u116 116)⟩,⟨⟨Z500,Z4076,Z500,Z500⟩,(R u121 Z1271 121),Z2055,(R u127 Z3299 127)⟩,⟨Z702,Z1515,Z2345,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z930 u81 81),(R u114 Z1752 114),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z372,Z3987,Z372,Z372⟩,(R u21 Z1145 21),(R u101 Z1932 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z530,Z4097,Z530,Z530⟩,(R Z1340 u122 122),(R (R Z2142 u41 41) u58 58),Z3321⟩,⟨(R u111 Z757 111),Z1542,Z2371,Z3619⟩⟩,⟨⟨⟨Z159,Z3919,Z159,Z159⟩,(R Z1010 u28 28),Z1797,(R u114 Z2798 114)⟩,⟨⟨(R u65 Z441 65),Z4023,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1193,(R u101 Z1988 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4119,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u91 Z1427 91),Z2261,Z3403⟩,⟨Z787,(R u91 Z1584 91),(R u127 (R u111 Z2424 111) 127),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3763,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z814,Z1634,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z189,Z3944,Z189,Z189⟩,(R u21 (R Z1059 u5 5) 21),Z1853,Z2872⟩,⟨⟨Z481,Z4047,Z481,Z481⟩,Z1225,Z2043,(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨Z648,Z4152,Z648,Z648⟩,(R u85 Z1482 85),(R u111 (R u101 Z2317 101) 111),Z3509⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z906 u50 50),(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3967,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1895 101),(R Z2911 u116 116)⟩,⟨⟨Z504,Z4081,Z504,Z504⟩,Z1305,Z2060,Z3303⟩,⟨Z718,Z1525,Z2354,Z3568⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z967 91),Z1756,Z2753⟩,⟨⟨Z382,(R Z3997 u107 107),Z382,Z382⟩,(R u85 Z1159 85),(R u101 Z1936 101),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u91 Z541 91),Z4103,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1384 91),Z2147,Z3327⟩,⟨(R u111 Z765 111),Z1546,Z2375,Z3637⟩⟩,⟨⟨⟨Z173,Z3925,Z173,Z173⟩,(R Z1015 u28 28),(R Z1813 u107 107),Z2812⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,Z1200,(R u111 (R u101 Z1998 101) 111),Z3187⟩,⟨⟨Z595,(R Z4124 u107 107),Z595,Z595⟩,Z1431,Z2265,Z3427⟩,⟨Z791,(R u127 Z1588 127),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,Z818,Z1643,(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z262,Z3950,Z262,Z262⟩,(R u85 Z1066 85),(R Z1865 u116 116),(R Z2883 u64 64)⟩,⟨⟨Z489,Z4067,Z489,Z489⟩,Z1229,Z2047,(R u127 Z3291 127)⟩,⟨⟨(R Z670 u69 69),Z4157,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1496,Z2332,Z3515⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R u114 Z922 114),(R u101 (R u65 Z1704 65) 101),Z2656⟩,⟨⟨Z331,(R Z3971 u107 107),Z331,Z331⟩,(R u85 Z1110 85),Z1905,(R u121 Z2942 121)⟩,⟨⟨Z509,Z4085,Z509,Z509⟩,(R (R Z1313 u25 25) u58 58),(R u121 Z2109 121),Z3307⟩,⟨Z722,Z1532,Z2361,Z3610⟩⟩,⟨⟨⟨Z146,Z3907,Z146,Z146⟩,Z972,Z1765,(R u114 Z2790 114)⟩,⟨⟨Z403,Z4009,Z403,Z403⟩,(R u85 Z1170 85),(R u101 Z1940 101),(R u121 Z3137 121)⟩,⟨⟨(R u91 Z550 91),Z4108,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R u91 Z1392 91) u123 123),(R Z2164 u122 122),Z3337⟩,⟨Z779,Z1551,Z2379,Z3653⟩⟩,⟨⟨⟨Z177,Z3929,Z177,Z177⟩,Z1023,Z1819,Z2838⟩,⟨⟨Z463,Z4032,Z463,Z463⟩,Z1213,Z2017,Z3204⟩,⟨⟨Z604,(R Z4129 u107 107),Z604,Z604⟩,Z1435,Z2269,Z3436⟩,⟨Z795,(R u127 Z1595 127),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,Z822,Z1651,Z2594⟩,⟨⟨Z284,Z3956,Z284,Z284⟩,(R u21 Z1078 21),(R Z1869 u116 116),Z2888⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,Z1233,Z2051,(R u127 Z3295 127)⟩,⟨⟨Z690,Z4163,Z690,Z690⟩,Z1507,Z2340,Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,Z926,(R Z1735 u50 50),Z2666⟩,⟨⟨(R Z352 u69 69),Z3978,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1130 21),(R u37 Z1910 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z516,Z4092,Z516,Z516⟩,(R Z1336 u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3316⟩,⟨Z730,Z1538,Z2367,Z3615⟩⟩,⟨⟨⟨Z151,Z3914,Z151,Z151⟩,(R Z985 u81 81),Z1773,Z2794⟩,⟨⟨(R u1 Z408 1),Z4019,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,(R u37 Z1961 37),(R u121 Z3150 121)⟩,⟨⟨Z576,Z4112,Z576,Z576⟩,(R u91 Z1423 91),(R Z2169 u122 122),Z3375⟩,⟨Z783,(R (R Z1579 u27 27) u63 63),(R u111 Z2412 111),Z3660⟩⟩,⟨⟨⟨Z181,Z3934,Z181,Z181⟩,(R Z1037 u116 116),(R Z1842 u44 44),Z2842⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,Z1217,Z2023,(R Z3209 u122 122)⟩,⟨⟨Z613,Z4136,Z613,Z613⟩,Z1439,(R Z2273 u107 107),Z3460⟩,⟨Z805,(R u127 Z1599 127),(R u111 Z2468 111),Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
