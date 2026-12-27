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
private def s2613620 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11745435815) (lf 14027432133) (lf 141303956119745)) (node (lf 7379454317793767399556) (lf 106114751783057) (lf 123709622493337) (lf 3539273)) (node (lf 6641530511650192507012) (lf 12685107379) (lf 15101272273) (lf 92369177608216)) (node (lf 10805829783) (lf 106115691421857) (lf 16040911023) (lf 136352327729216))) (node (node (lf 11074084997) (lf 10994736881380318609442) (lf 1695943) (lf 3457297)) (node (lf 927837191354318991) (lf 1482931) (lf 14698569883) (lf 3440993)) (node (lf 10671546503) (lf 68723570810909) (lf 1892455) (lf 105563585773596)) (node (lf 53328528777241) (lf 1728707) (lf 1859763) (lf 131954818023496))) (node (node (lf 13355786375) (lf 15906218149) (lf 114912858284177) (lf 3309863)) (node (lf 10403111059) (lf 828761849185206420) (lf 139103053766869) (lf 3252619)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 1974441) (lf 131951999451166)) (node (lf 123708011454623) (lf 56630687899719) (lf 68726792364093) (lf 16912449622))) (node (node (lf 40134926016521) (lf 16040452263) (lf 186923151433796) (lf 3277119)) (node (lf 83418980840616371454885892) (lf 12953526441) (lf 1843419) (lf 83572547584016)) (node (lf 33537050976269) (lf 12953575599) (lf 16980517101) (lf 109963242962996)) (node (lf 1351717) (lf 12175328519692063703106) (lf 2056383) (lf 1351717)))) (node (node (node (lf 1204359) (lf 15503581351) (lf 14832738501) (lf 3187075)) (node (lf 95118293082253) (lf 97318390276241) (lf 136904298930377) (lf 3342667)) (node (lf 1237015) (lf 16845856923) (lf 17248821409) (lf 109961363914776)) (node (lf 1318945) (lf 141300197695665) (lf 1974385) (lf 14228676692))) (node (node (lf 13221601413) (lf 128655344124076) (lf 1712209) (lf 3277077)) (node (lf 82209907429036952849072136) (lf 1466515) (lf 68725987057755) (lf 3539297)) (node (lf 1261025489527685140) (lf 103916399665309) (lf 15503777959) (lf 123155772080156)) (node (lf 35736342700049) (lf 11953832472922519257092) (lf 991319) (lf 123159530176596))) (node (node (lf 11208417415) (lf 8707709976289488437388) (lf 123709085556881) (lf 3506473)) (node (lf 1220629) (lf 12819308695) (lf 139103322218709) (lf 3473785)) (node (lf 7969822190145161576584) (lf 9298010295745849426076) (lf 16174882985) (lf 15435874339)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 1711436585126035516) (lf 138553498501216))) (node (node (lf 110510650499207) (lf 1450033) (lf 121510599237843) (lf 3473729)) (node (lf 117108525670547) (lf 16711622825) (lf 1843359) (lf 98965710602256)) (node (lf 121506840682645) (lf 12819325087) (lf 16980484301) (lf 126455917625396)) (node (lf 10773132750418740527108) (lf 1695939) (lf 17249050865) (lf 10773132750418740527108)))) (node (node (node (lf 1089541) (lf 1333091880732508196) (lf 14832738445) (lf 3260675)) (node (lf 918828891648401540) (lf 106114751733905) (lf 1117015867454554312) (lf 3539285)) (node (lf 47830836387863) (lf 68723839311931) (lf 123709622460577) (lf 126454038577176)) (node (lf 18144022437905) (lf 9445602264933595545760) (lf 1657386792661942320) (lf 15435874371))) (node (node (lf 1105927) (lf 7315365933) (lf 53331750395977) (lf 3473689)) (node (lf 7674638247921714299016) (lf 169328817643540) (lf 68725987057749) (lf 3285391)) (node (lf 119307280507029) (lf 106115557138589) (lf 1892553) (lf 138548935098396)) (node (lf 88521357631641) (lf 14295867589) (lf 17249018041) (lf 136353669906516))) (node (node (lf 1122313) (lf 7449468967) (lf 8855446076609906966728) (lf 3260715)) (node (lf 29139004497941) (lf 104465954128022) (lf 139103322218653) (lf 3219847)) (node (lf 102815008792731) (lf 1432179320012783646) (lf 909419) (lf 109962437656616)) (node (lf 123705863905425) (lf 1646665) (lf 1153060609606910172) (lf 136354877866086))) (node (node (lf 92918464454789) (lf 35737416605737) (lf 990910679573217428) (lf 3178821)) (node (lf 117108525703317) (lf 136902151184565) (lf 1843297) (lf 116557896908816)) (node (lf 8117414157133615939732) (lf 12819226783) (lf 1957999) (lf 13087801408)) (node (lf 12148088997) (lf 1679437) (lf 17249018049) (lf 12148088997)))) (node (node (node (lf 4630683653) (lf 97318121824393) (lf 7449747535) (lf 3416479)) (node (lf 87420906365063) (lf 8855301943827497320616) (lf 190221686366234) (lf 3490139)) (node (lf 87421443301511) (lf 68723839311925) (lf 1941669) (lf 138548666662936)) (node (lf 53328528793617) (lf 565315) (lf 2056419) (lf 116561655005256))) (node (node (lf 4765048839) (lf 11879686285) (lf 53331750363153) (lf 3227941)) (node (lf 1204243) (lf 103916265447573) (lf 68725718556749) (lf 3457393)) (node (lf 119307817394325) (lf 139101174472861) (lf 16711999657) (lf 116558836432926)) (node (lf 88521357598865) (lf 7822338331541218279556) (lf 16980598971) (lf 876630))) (node (node (lf 22541666164741) (lf 11879702671) (lf 14698586323) (lf 3391797)) (node (lf 46732801155093) (lf 12953526453) (lf 139103053652125) (lf 3441021)) (node (lf 981886983952629915) (lf 12953575599) (lf 1941613) (lf 131952670539816)) (node (lf 8265006124671624773784) (lf 1477224663142154248) (lf 1153060608667254972) (lf 16644923512))) (node (node (lf 110511187435657) (lf 62125695639569) (lf 5839052823) (lf 3375433)) (node (lf 99516339626117) (lf 136902151184537) (lf 1585320401323032608) (lf 131951059927056)) (node (lf 1302559) (lf 11806208975238779502624) (lf 16175194343) (lf 123158187999296)) (node (lf 810742502202318980) (lf 6241755205) (lf 141304224751809) (lf 810742502202318980))))) (node (node (node (node (lf 1106053) (lf 11342766215) (lf 14832771277) (lf 141303419248833)) (node (lf 9887797112474236461060) (lf 132504104607919) (lf 136903762026697) (lf 3162443)) (node (lf 7822122132367603810436) (lf 12685107355) (lf 17248821465) (lf 98966247473176)) (node (lf 10671579287) (lf 106115557171377) (lf 131407143362735) (lf 138551351017536))) (node (node (lf 13221568645) (lf 1433773) (lf 13893165199) (lf 3522833)) (node (lf 927837191354310790) (lf 12550840499) (lf 16846119067) (lf 3473761)) (node (lf 711652314142883974) (lf 106115557187765) (lf 61029808136231) (lf 109961632350236)) (node (lf 35736342732817) (lf 1613893) (lf 1728691) (lf 136352864600136))) (node (node (lf 10134610055) (lf 12684992653) (lf 123709085573265) (lf 3326247)) (node (lf 14161207443) (lf 846776247694688404) (lf 121510733455517) (lf 3408249)) (node (lf 7969714099905612644488) (lf 7084401006900703232156) (lf 2040009) (lf 136350046027806)) (node (lf 88521223381137) (lf 47833655336967) (lf 208915598770268) (lf 126458870415456))) (node (node (lf 40134926082057) (lf 16040583343) (lf 1531274456545656852) (lf 3350935)) (node (lf 86321931657363) (lf 12953526425) (lf 15101288607) (lf 85771570872336)) (node (lf 51129237020685) (lf 12953575583) (lf 16175177933) (lf 116560312827956)) (node (lf 29140078370853) (lf 1695949) (lf 1958079) (lf 29140078370853)))) (node (node (node (lf 1597575) (lf 15503515783) (lf 15906480325) (lf 3195139)) (node (lf 112710479126669) (lf 106114751766673) (lf 123709622395033) (lf 3391829)) (node (lf 17044108140563) (lf 9224227824150620029082) (lf 123709890961617) (lf 116558433779736)) (node (lf 18144022470681) (lf 141300197695649) (lf 1657386792662171728) (lf 704579))) (node (node (lf 11074183301) (lf 3288703013) (lf 53331750412361) (lf 3375385)) (node (lf 82209907429036952849055752) (lf 1482805) (lf 68725718605909) (lf 3178861)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 1071983720075411622) (lf 126454307012636)) (node (lf 53328528744465) (lf 11953868503918561476612) (lf 843863) (lf 126458065109076))) (node (node (lf 13355901063) (lf 1433647) (lf 132505178579089) (lf 3522857)) (node (lf 29138736029715) (lf 12416508055) (lf 123709890928797) (lf 3506553)) (node (lf 7969822190145161560200) (lf 1564735) (lf 16711753897) (lf 16643981347)) (node (lf 123705863938193) (lf 127007083520135) (lf 1711436585126035516) (lf 15435915366))) (node (node (lf 92919001325703) (lf 35737416622121) (lf 119311307530389) (lf 3506497)) (node (lf 117110136283283) (lf 16711622809) (lf 1794207) (lf 105562780467216)) (node (lf 121506572181645) (lf 12819226783) (lf 16980484269) (lf 131953475846196)) (node (lf 99517413531813) (lf 1794255) (lf 17249050849) (lf 99517413531813)))) (node (node (node (lf 4630585349) (lf 1333088032240467976) (lf 15906480269) (lf 3293443)) (node (lf 918828892453707908) (lf 132504104607913) (lf 1008925627771322520) (lf 3359063)) (node (lf 47830433718279) (lf 68723570860085) (lf 9445746396616225063072) (lf 15771828248)) (node (lf 35736342749209) (lf 9445602264933595480224) (lf 1657386792527724592) (lf 15436636262))) (node (node (lf 2617319431) (lf 90673421238059478307602444) (lf 62127843418185) (lf 3490073)) (node (lf 7674638256168252850316) (lf 169328347742228) (lf 53332555767837) (lf 3342703)) (node (lf 119307817394327) (lf 139101174472885) (lf 1892521) (lf 105563719991326)) (node (lf 88521357631633) (lf 117111747289221) (lf 140754200232120) (lf 138552693194836))) (node (node (lf 22541666164743) (lf 7449468943) (lf 8855378520966094717072) (lf 3309867)) (node (lf 46731190542357) (lf 101167016493206) (lf 139103053717709) (lf 3375485)) (node (lf 120407194837147) (lf 12953575611) (lf 1941739) (lf 116559507521576)) (node (lf 123708011454617) (lf 1477224663142154308) (lf 1153060609606910140) (lf 138553901154406))) (node (node (lf 92919001325701) (lf 62126769446957) (lf 972894631594852500) (lf 3227973)) (node (lf 99516071190661) (lf 101716973658265) (lf 193520556802128) (lf 9664380944)) (node (lf 8117414157133615939724) (lf 1581121) (lf 62129856897103) (lf 109964048269376)) (node (lf 99517413499013) (lf 5436448837) (lf 17248952513) (lf 99517413499013)))) (node (node (node (lf 4630814725) (lf 12416589993) (lf 1712335) (lf 3547567)) (node (lf 113809185431687) (lf 8855234388183685070992) (lf 1810651) (lf 3318163)) (node (lf 10671562903) (lf 68723839311917) (lf 1613989) (lf 86871887822876)) (node (lf 53330676293663) (lf 581699) (lf 2056403) (lf 13422477384))) (node (node (lf 9597689991) (lf 15906250925) (lf 62127843385361) (lf 3309861)) (node (lf 1234000593027235859) (lf 101716973625493) (lf 68725718556701) (lf 3482023)) (node (lf 119309428007061) (lf 103915996946589) (lf 15503794345) (lf 10603905054)) (node (lf 106113677910169) (lf 1630279) (lf 2056411) (lf 1925206))) (node (node (lf 40133852209157) (lf 16040468655) (lf 14295916691) (lf 3424565)) (node (lf 46732801187861) (lf 12416622761) (lf 9298167940976811344076) (lf 3506557)) (node (lf 981886983818403986) (lf 12953575583) (lf 68727060930637) (lf 136350717116456)) (node (lf 8265006124671624773776) (lf 1477224663142137864) (lf 2105583) (lf 136355548954736))) (node (node (lf 7379454313395251101828) (lf 62126769446929) (lf 188022327394326) (lf 3424585)) (node (lf 117108525670533) (lf 136901614182553) (lf 193520556703776) (lf 136349106503696)) (node (lf 34636831121435) (lf 1441187619047604256) (lf 16175194319) (lf 126456722931776)) (node (lf 1368103) (lf 7315497029) (lf 141304224686305) (lf 1368103))))) (node (node (node (node (lf 1204357) (lf 15503532199) (lf 15906513101) (lf 9482761497348356702400)) (node (lf 9887797121271134789636) (lf 132503030849681) (lf 119311307448473) (lf 3244363)) (node (lf 7822230218758660702340) (lf 16845873339) (lf 15101272225) (lf 105563317338136)) (node (lf 10671579279) (lf 141300197728441) (lf 16040714415) (lf 13422362691))) (node (node (lf 10000375941) (lf 1532077) (lf 1958095) (lf 3391763)) (node (lf 1187857) (lf 12148170899) (lf 1810525) (lf 3490145)) (node (lf 1253401) (lf 106115557187741) (lf 16040911047) (lf 116558702215196)) (node (lf 53328528777233) (lf 46734412161093) (lf 137454121795762) (lf 138551887888456))) (node (node (lf 11208351879) (lf 15906349229) (lf 132505178595473) (lf 3424553)) (node (lf 14161240211) (lf 846777897163456660) (lf 139103053766813) (lf 3424633)) (node (lf 7969822190145161576596) (lf 9298023808194401697964) (lf 2039977) (lf 138549069316126)) (node (lf 106113677893785) (lf 56629748359175) (lf 208915598770236) (lf 131956428636256))) (node (node (lf 84122371432583) (lf 16040452239) (lf 186923151433748) (lf 3408193)) (node (lf 99516071190675) (lf 16711688377) (lf 1843407) (lf 86871082516496)) (node (lf 103914386186389) (lf 12819325087) (lf 139104396091597) (lf 12080300084)) (node (lf 29139809902597) (lf 1679555) (lf 140754267521214) (lf 29139809902597)))) (node (node (node (lf 1597587) (lf 1035923583082487942) (lf 13758931085) (lf 3227907)) (node (lf 112710479093893) (lf 132504104607917) (lf 136904298930329) (lf 3424597)) (node (lf 47830433718291) (lf 1548349) (lf 141302345474265) (lf 10201251864)) (node (lf 35736342749213) (lf 7121298999747529801888) (lf 1657386792662171696) (lf 1597526))) (node (node (lf 13221666949) (lf 4094042157) (lf 62127843434569) (lf 3408153)) (node (lf 6493974569610265067656) (lf 33538661720085) (lf 68725718605853) (lf 3309933)) (node (lf 1261025489527685128) (lf 139100906021021) (lf 1974503) (lf 131951865233436)) (node (lf 53330676293657) (lf 14295834821) (lf 2039929) (lf 15772319828))) (node (node (lf 13356032135) (lf 3288719399) (lf 123709085524113) (lf 3162411)) (node (lf 29139004465171) (lf 12819161239) (lf 139103322218701) (lf 3539321)) (node (lf 1269787) (lf 35738356244511) (lf 1117024664419893416) (lf 98967321215016)) (node (lf 123708011454621) (lf 127007486173319) (lf 139105067180221) (lf 15772467302))) (node (node (lf 110511187370119) (lf 62125695688745) (lf 121510599237781) (lf 3522881)) (node (lf 86321931657349) (lf 106115288703145) (lf 1695903) (lf 13087408144)) (node (lf 6936696433977169445004) (lf 1564847) (lf 15906480301) (lf 136351522422836)) (node (lf 95119098552453) (lf 1794243) (lf 17249050817) (lf 95119098552453)))) (node (node (node (lf 1409392645) (lf 1333091880732508168) (lf 8707854109071898083468) (lf 3326211)) (node (lf 17043571204103) (lf 132503030800529) (lf 1117012018828214424) (lf 3473751)) (node (lf 87421443301523) (lf 35738221977645) (lf 1892579) (lf 131951596797976)) (node (lf 53328528793625) (lf 9445602264933327044768) (lf 16175194289) (lf 16643981379))) (node (node (lf 2617434119) (lf 11879686309) (lf 62128917192781) (lf 3522841)) (node (lf 7674638256168252850312) (lf 1387141674136010772) (lf 68725987057741) (lf 3408241)) (node (lf 119307280507017) (lf 106115557073053) (lf 16175128777) (lf 13087522846)) (node (lf 106113677910173) (lf 13758931077) (lf 2072827) (lf 15033172054))) (node (node (lf 40133852209159) (lf 11879702695) (lf 8855446076609906933904) (lf 3326251)) (node (lf 29138736029701) (lf 104465954029718) (lf 121510330736797) (lf 3391869)) (node (lf 120409073885339) (lf 106115691405471) (lf 1958123) (lf 11274993704)) (node (lf 123708011454609) (lf 12101424440460528091144) (lf 1153060609606779068) (lf 16107044971))) (node (node (lf 110511187370117) (lf 35737416572945) (lf 990909030104334484) (lf 3342661)) (node (lf 117108257235077) (lf 136901614280857) (lf 1585320401323032608) (lf 123154966773776)) (node (lf 8117414155484147122316) (lf 1441187619047702576) (lf 62129856897071) (lf 116561118134336)) (node (lf 12148121765) (lf 6241787981) (lf 17248821441) (lf 12148121765)))) (node (node (node (lf 9463472261) (lf 6789194545579406164104) (lf 16040730831) (lf 3383707)) (node (lf 96217938927759) (lf 8855301943827497287824) (lf 14832853147) (lf 3375457)) (node (lf 10268893319) (lf 68723839311901) (lf 15906414757) (lf 92369446043676)) (node (lf 18143888220177) (lf 1614019) (lf 2056371) (lf 126457259802696))) (node (node (lf 10134560903) (lf 12684992677) (lf 62128917192721) (lf 3211559)) (node (lf 10134659219) (lf 846777897163571364) (lf 139103322218715) (lf 3506545)) (node (lf 119309428072601) (lf 139100905971885) (lf 2040049) (lf 123155906297886)) (node (lf 123705863954585) (lf 47834058006599) (lf 2056379) (lf 16107044950))) (node (node (lf 22541666230281) (lf 12819226791) (lf 981901281160872082) (lf 3506485)) (node (lf 46732801122309) (lf 12416622745) (lf 8265136760400524181660) (lf 3539325)) (node (lf 981886983952621714) (lf 1581247) (lf 68727060930605) (lf 138549740404776)) (node (lf 303139) (lf 114912455614661) (lf 2105535) (lf 138554572243056))) (node (node (lf 7379454317793297612932) (lf 106114751783081) (lf 123709622493385) (lf 3457353)) (node (lf 117110136348821) (lf 9150449853405299277976) (lf 1585320401323032608) (lf 85772107743256)) (node (lf 34636831121431) (lf 1441187618913386528) (lf 16175194287) (lf 15772155968)) (node (lf 56628003282983) (lf 7315628109) (lf 141304224555201) (lf 56628003282983))))) (node (node (node (node (lf 1597573) (lf 11745419399) (lf 14027432077) (lf 3162371)) (node (lf 86321394720901) (lf 106114751766697) (lf 136903762026649) (lf 3293515)) (node (lf 7822230220957683957892) (lf 12550824091) (lf 17248821457) (lf 13087473688)) (node (lf 7010483411371519295630) (lf 141300197728433) (lf 8855513644349823500462) (lf 14227767363))) (node (node (lf 11074117765) (lf 1532079) (lf 16040714383) (lf 3178773)) (node (lf 26940249612297) (lf 1532083) (lf 53332555817045) (lf 3514795)) (node (lf 10330320810210796666888) (lf 139101174472891) (lf 16040911015) (lf 10469687324)) (node (lf 53330676293661) (lf 46734143692805) (lf 991335) (lf 14227783764))) (node (node (lf 13355835527) (lf 15906218125) (lf 132506252353741) (lf 3457321)) (node (lf 7748434236364146507923) (lf 12819308723) (lf 123709890928845) (lf 3449251)) (node (lf 7969822186296669536392) (lf 9298023808194401632412) (lf 1646761) (lf 704547)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 208915598639164) (lf 136354475212896))) (node (node (lf 92918464454791) (lf 8781505959783715618958) (lf 186922681532436) (lf 3440961)) (node (lf 99516339626131) (lf 12416524441) (lf 15101190303) (lf 92368640737296)) (node (lf 103914654638229) (lf 1564859) (lf 139104396091565) (lf 123157382692916)) (node (lf 10773096719422698307588) (lf 1794253) (lf 17249050873) (lf 10773096719422698307588)))) (node (node (node (lf 106662426886276) (lf 1384489) (lf 15906611405) (lf 3252619)) (node (lf 112711552966797) (lf 132503030833297) (lf 136903761928345) (lf 3490133)) (node (lf 17044108140551) (lf 35738222026805) (lf 123709890961569) (lf 123155503644696)) (node (lf 53328528793629) (lf 9445602264933595545776) (lf 13577312605488510795824) (lf 15033983072))) (node (node (lf 7231862348606289805445) (lf 7315267629) (lf 62128917192783) (lf 3424537)) (node (lf 7674566190327676371080) (lf 169328817643556) (lf 53332555767885) (lf 3162479)) (node (lf 1261025489527668744) (lf 106115557138605) (lf 2040039) (lf 136349911810076)) (node (lf 53330676293649) (lf 117111478853765) (lf 3080313) (lf 131955623329876))) (node (node (lf 7305658333200028598407) (lf 4228259887) (lf 132506252353681) (lf 3244331)) (node (lf 46732801122323) (lf 104465954128038) (lf 123709890863261) (lf 3187075)) (node (lf 87421711769747) (lf 35738356146207) (lf 893035) (lf 105564391079976)) (node (lf 106113677861009) (lf 927851487757353094) (lf 141304224653501) (lf 131956831289446))) (node (node (lf 84122371432581) (lf 62126769446959) (lf 990910679573217476) (lf 3547567)) (node (lf 99516339658901) (lf 106115288703129) (lf 123159933730974) (lf 109960827043856)) (node (lf 8117288054694580748428) (lf 1564831) (lf 9298240007368015970476) (lf 138550545711156)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 17249018081) (lf 99517145063557)))) (node (node (node (lf 2483200005) (lf 1333091880732491784) (lf 1695823) (lf 3350935)) (node (lf 43432789811215) (lf 132504104607889) (lf 1117015867454455960) (lf 3539287)) (node (lf 10268893331) (lf 35738221977629) (lf 1941701) (lf 136349643374616)) (node (lf 35736342749201) (lf 9445602263833815416992) (lf 9445818464107209818288) (lf 16644595832))) (node (node (lf 4764917767) (lf 12685025453) (lf 62128917192777) (lf 3178789)) (node (lf 7674638256168252833928) (lf 103916265447589) (lf 68725987057693) (lf 3441009)) (node (lf 101715631349909) (lf 139101174472877) (lf 16175128745) (lf 109961766567966)) (node (lf 123705863954589) (lf 14295801989) (lf 16980599003) (lf 15435874390))) (node (node (lf 40134925950983) (lf 12819243183) (lf 8855446076609772716176) (lf 3522861)) (node (lf 46730922074117) (lf 104465551376534) (lf 139103053717661) (lf 3416479)) (node (lf 981871590655615122) (lf 12953575611) (lf 2056427) (lf 126455112319016)) (node (lf 8264866511433774596240) (lf 1477220814650114056) (lf 1139548160517701820) (lf 16643981419))) (node (node (lf 92919001391241) (lf 62126769446953) (lf 990910679573102740) (lf 3342663)) (node (lf 117110136316053) (lf 106115288604825) (lf 193520556802080) (lf 126453501706256)) (node (lf 8117414157133615890572) (lf 1441187619047702560) (lf 13503516619794991923246) (lf 12885606464)) (node (lf 12148056197) (lf 7315529805) (lf 141304224751841) (lf 12148056197)))) (node (node (node (lf 10000343173) (lf 385069) (lf 14027448463) (lf 3244301)) (node (lf 113810124972175) (lf 8855301943827363070096) (lf 1794203) (lf 3408225)) (node (lf 10671546515) (lf 68723570810925) (lf 129757540286628) (lf 98966515908636)) (node (lf 35736342732825) (lf 1630403) (lf 1859795) (lf 13422649416))) (node (node (lf 11208302727) (lf 11611185293) (lf 123709085573321) (lf 3227943)) (node (lf 12013707411) (lf 846777897163571348) (lf 123709890977949) (lf 3539313)) (node (lf 119309428007049) (lf 139100905971869) (lf 1974473) (lf 126454441230366)) (node (lf 106113677910161) (lf 43435608825863) (lf 2072701) (lf 16643981398))) (node (node (lf 40133852274697) (lf 11745419407) (lf 1744981) (lf 3522869)) (node (lf 83418980732527781374738436) (lf 16711622837) (lf 9298167940976811278492) (lf 3383707)) (node (lf 1286173) (lf 106115691307167) (lf 13429734148749316948012) (lf 105565196386356)) (node (lf 319523) (lf 7969930299079227113608) (lf 16846282943) (lf 138555109113976))) (node (node (lf 7379454317793767399558) (lf 97318524493969) (lf 136904298930389) (lf 3490121)) (node (lf 117110136283269) (lf 12819341499) (lf 17248821469) (lf 86871619387416)) (node (lf 88521357615255) (lf 106115691421873) (lf 16040911055) (lf 131954281152576)) (node (lf 10847144907794593103878) (lf 7315496973) (lf 141303956250849) (lf 10847144907794593103878))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8631786c70d41 0x3e40f9833b0589 0x1f8e15082d083e7 0x1f9607c81ef0589) (w 0xd5e1ab83610451 0x11ea3f3c5f50a25 0x4b4315861d0d26 0x24620680908c3b)) (q (w 0x1a4a3f4c0d90561 0x19e633c87eb8dbe 0x1b5c36a47ed88f6 0x5d23f8c69f0fdf) (w 0x17420bac40d0812 0xc0c0ae47f38ac2 0x11c23fac16f02ee 0x17423fbc5d10b36))) (q (q (w 0x34415847f98b6a 0x1ff6088847a8ff7 0x1ffe3c082fb0e9d 0x8a2400c5e70ff1) (w 0x1e621aac35506be 0x1ec21afc487091e 0xd7e1af87a3090a 0x1c5c38484830e15)) (q (w 0x17b42ea435f86be 0x7043c044838b6a 0x1992401c7c70e86 0xbe43ff48058dae) (w 0x17c42f38782900f 0x201c17b875a9013 0x16d42ea47ff8ffe 0x202e1998482900f)))) (q (q (q (w 0x175236fc6df0d39 0x20362f585b5067a 0x1e6a32dc6c70cb5 0x1e02407c7b50916) (w 0x204640487df0bda 0xb52409c5790bc9 0xdbc0c3481586de 0x20661b782d0902f)) (q (w 0x1a7c40dc6d70d15 0x1a4e36f8692903b 0x19ac36fc6a70d49 0xde4410c4fb103f) (w 0x209640286589047 0x174a346c6c70d19 0x17ac40348278b6a 0x1c7c07b87249053))) (q (q (w 0x20b614382289057 0xf84329869b0d0d 0xa9415f482f8442 0x7ac162483181d6) (w 0x6ec1b183949067 0x88430b8654906b 0x196436b86c28cab 0x20e619f85d4906f)) (q (w 0xdea41dc5b90451 0x3c43b1483d8696 0x11c2415c82b01de 0x8d4114483f89ae) (w 0x210e36b86589083 0x19723cbc797001d 0x2116347865d8d4e 0x211e3cd848f0f7d))))) (q (q (q (q (w 0xb52424c81d09f9 0xd9c114484b8402 0x213e412837c909b 0x1dda428c5a308e9) (w 0x1cf2429c7b503a6 0x176242ac1c70362 0x1b1c36248578ab2 0x50a42cc6670d8b)) (q (w 0x168c169485b838e 0x194e329822090bb 0x20e242fc4c91051 0x1cd4007483989a2) (w 0x196e32d86d88e6b 0xc84430c5c70562 0x171a431c0d1096e 0x12dc2e3465b8cb6))) (q (q (w 0x219e41282b090cb 0x21a617582df0e05 0x52a435c8050da9 0x1b1c333486d81da) (w 0x10841e7486f8c8a 0x66c37f4871873e 0x21d60ae817090e7 0x1a8433dc6c70cf5)) (q (w 0x13ec43cc3d910ef 0x21f603086e090f7 0x1a0c30486710755 0xcf4114487f87c2) (w 0x191636386449103 0x129423a48838d6e 0x22061958880910b 0x171a443c5590b89)))) (q (q (q (w 0x171a36ac6190daa 0x222e27e88898fe2 0xb02446c6c10d09 0x22c057488f8542) (w 0xcb41a082289123 0x185630b86149127 0x1182152c2a5018d 0x8a230bc6190d16)) (q (w 0xb0415f8365047a 0x169244ac2a10fc6 0x19c41d44897854e 0xf8434183a98c12) (w 0x226615382288d07 0x226e38188690fc5 0x227625980db08c9 0xdda44fc3530721))) (q (q (w 0x13da450c4f7103e 0x20941bb48a3903a 0x13f2453c2b1114b 0x222427b48a9886e) (w 0x22b62de82289157 0xc641be886b0b89 0x22c62ae85c4915f 0x19fa459c1110c39)) (q (w 0x186c31a467f8d4e 0xd5245ac12f0c6b 0x6d41cb8395066a 0x22e621e84fa916f) (w 0x1fa245dc0d30e3d 0x232dc3190cb6 0x2182306c60f0c1a 0x9541c7460f8632)))))) (q (q (q (q (q (w 0xfec2e148bd84ba 0x82444c82d0917f 0x230e15082bc9183 0x854325c61b0c95) (w 0x231e21b83d8918b 0x5440b948c980c6 0x186e30d865e9197 0x223a32fc1f51185)) (q (w 0x1a2c23248cd85be 0x234634f88cf8c32 0xf82327c64f0441 0xc8c11446858d0a) (w 0xcec194822891a7 0x1ae635d86b891ab 0x13f42c988d78d46 0x196436b862c91b3))) (q (q (w 0x237601582be91b7 0x19f246fc23d057d 0x2386318867d8d76 0x4ba45dc0d91175) (w 0x61405648e391c2 0x23960438176830b 0x1b9a473c2df1185 0x231a474c06300be)) (q (w 0x1f8a471c06311c6 0x206c31648eb85be 0x1824303800091db 0x191e35d86468c13) (w 0xea430348ef8c62 0x68427b43a98002 0x155e2ab88ac8c0f 0x4a2456c6d50cc9)))) (q (q (q (w 0x22ca478c46511da 0x1b1c31748b3832a 0x4a4363c6670c5f 0xc2a47ac37b11e7) (w 0x233c33248f7854e 0x179247dc37b11f3 0x201434548fd8b6a 0xb943bb468b86fa)) (q (w 0x23fe363812c900b 0xd1e1228305068d 0x2ca480c0d5025d 0x196415849038112) (w 0x197415846198c32 0x4a432ec6330cb3 0x13ea483c109120b 0x4b2349c47b0d26))) (q (q (w 0x218c39348e191c2 0x242e1db84769213 0x1692486c3ad08dd 0x31a487c45b0552) (w 0x244e0748911829e 0x1aa248ac45b0552 0xe7c1e748b5916a 0x2d40458450879f)) (q (w 0x13f248bc1c3015a 0x4944344919903e 0x246e21b869290d3 0x2ba33cc679118d) (w 0x101c228491d80de 0x227248fc0b5015a 0x248625988499092 0x218619080db10c1))))) (q (q (q (q (w 0x22aa452c8a5055d 0xc1c2d24923831e 0x196434743078612 0x196612f80ac8613) (w 0xd12347c0871239 0x19ac1be491d8606 0x13f4352c6a50d4e 0x249e13a837c924b)) (q (w 0x234a494c3210e41 0x7dc16048d3865e 0x24b61d184769257 0xdf2441c8830429) (w 0x67c1be48f391e6 0x12ec430492f863a 0x854477812e90c3 0x18c10a493180c6))) (q (q (w 0xe4414088d29267 0x12ec2324935872a 0xe5c1458356926f 0x10ec1ec49398722) (w 0x24f623f85b29277 0x24fe00280030245 0xa6a4a0c5810451 0xe541c8825b046e)) (q (w 0xa8446e88e69287 0x18c02e86ee91bb 0xc9419a82288ddf 0x251e1d1851e928b) (w 0x136025804d05a5 0x8324a4c23f02ed 0x168c42e82d104ba 0x253601f81489297)))) (q (q (q (w 0xe541cb83591289 0x8a44a2889e929f 0x227e4a7828d0506 0xe441cb828d06a9) (w 0x95408e820c92a3 0x21b24a9c2cf05a2 0x146c239486d80ea 0x255e1dd852a92ab)) (q (w 0xd742f28527059d 0x52400f814492b3 0x2576252847692b7 0xd524afc2550729) (w 0xd561c883970516 0xd4c1ac828d0451 0xb3a4b0c391072e 0x54418549638412))) (q (q (w 0x259e1ae82ce92cb 0x174a4b4c5590a3d 0xf043d0496b8ac2 0x95c420496d8f7a) (w 0x25be1d183da9083 0x17924b8c43b07b5 0x25ce1ab839504b6 0x147a30ac6150001)) (q (w 0x1841ed49758476 0x25e614188d292ef 0x25ee1ac895f059d 0x1f024bec20b05a5) (w 0xd64469497f8b52 0x21324c0c397072a 0x984167484d86da 0x16d41b685e51307))))))) (q (q (q (q (q (q (w 0x1f8c12e82d2930b 0x16e411489878542 0x237e46f82c09313 0x262e13b82750df1) (w 0xde4336c66f0cd9 0x263e12a82d4931b 0x1f8a4c8c84d0fc5 0x2614440499386ba)) (q (w 0x155c2f249958542 0x266630085b2932f 0x266e01f80450159 0x40a4cec52f0e21) (w 0xb3a4cfc0090006 0xc9c11449a18092 0x36c49b49a3866e 0x268c12d88fc934b))) (q (q (w 0x26a62ce85e4934f 0x263e1ac898f0729 0x5124d5c2790efd 0xc7439149ad8236) (w 0x223433949af8f4a 0x46c40c467387c2 0x25e44b0488d8542 0x166428f49619302)) (q (w 0xa404849798ba2 0x161e2aa85868123 0xee222ec3a108b9 0x154c2b743b9873a) (w 0xd1e2e683468aa7 0x22322b7c2d91325 0x153c2af45cd85ba 0x77e0ef81fe8abf)))) (q (q (q (w 0xf220ffc3990755 0xe6c1e343ab8736 0xf262a88576878f 0x7a20f3c1dd03cd) (w 0xb7c46e41dd83ba 0x15de0e1868e83d3 0xd52178c2f11331 0xe1c4d34355837e)) (q (w 0x1a3e4c38894870f 0x2309c6130001 0x1844000460b8c16 0x2ee31280ba8003) (w 0x882308c64d0441 0x195c11942218ca2 0x189634383e08467 0x12621f0c68907c1))) (q (q (w 0x1b5c05d44998d32 0x188635d86208177 0x1262319c6a70c65 0x19bc31144998d4e) (w 0x8ce33782328c47 0x1842326c6cf0d5d 0x1b4430546118d9e 0x18e636086388c17)) (q (w 0x231fc6c10c7d 0x1ac411040018d62 0x184e34d86128443 0x190a312c69b0c49) (w 0xfa400746438cc6 0xe861d0800e87d3 0x3a1cec39d001d 0xf94007439f873e))))) (q (q (q (q (w 0xfb61f6800e87cb 0x3a328c789001d 0x1e3400746578ee2 0x19be3c9800e8cc7) (w 0x3a343c707001d 0x1bb400746898f1e 0x3600683ee801f 0xfba003c00707dd)) (q (w 0x230416a400b8016 0xdfe1bf838687df 0x167c1c3c9690b95 0x1a6623b8473094a) (w 0x1a6e18b83190e61 0x1c005800d0f2d 0x45c1ce46a78fb2 0x45c3cb46af823a))) (q (q (w 0x139400546b1823a 0x213416846bb89c2 0x1b3e42c83768d83 0x1b4618c831d0e3d) (w 0xdfc1b0c3610729 0x213c157437f9346 0x268c14083608daf 0xdfc1c846ed9272)) (q (w 0x1c1e4cd82d286ff 0xf6a398c02b0579 0x23b42314771886e 0x118e25980d3025e) (w 0x17642ea823b1075 0xa2c14082288f13 0x10bc21a83e08f1b 0x1e4e15189648f1f)))) (q (q (q (w 0x1afa41dc27706f9 0x1e3437d484f8c6a 0x20c119488d8fb2 0x8ce25384f68107) (w 0x13da253c2d91185 0x784161489591a2 0x600086289183 0x1a9a314c40f0ba9)) (q (w 0x209c2ea840f0982 0x3432b48d18b6a 0x119232bc0070016 0x10d427e48dd894a) (w 0x23b6031812c886b 0xe32442c0c91109 0x17b4413496986ba 0x264e15082c29303))) (q (q (w 0x266e15082d9057d 0x3824d3c3110b8d 0x35c09740018002 0xccc4cd40d780b2) (w 0x26c631a86cc81c3 0x26ce16c83331185 0x16ba4dac59d0ba9 0x15642e849b19362)) (q (w 0x26e603183d8936f 0x4ba4ddc42b07b1 0xd341bb49bd80c6 0x23bc10b49bf8622) (w 0x19fc36549c1825e 0x216642c85ae9387 0x1df432b49c586fa 0xcf42b388268caf)))))) (q (q (q (q (q (w 0x27c22280b2867b 0xfde1fb85c28efb 0x194a4e3c7e10259 0xcf24e4c26b04e2) (w 0x2c331433d8bd2 0x272e3dd800d000e 0x13ec43bc87707b5 0xd463308350939b)) (q (w 0x19861bd886f0429 0x13f2437c31d0e5d 0x1b1c097487990f2 0xa0c1ab8996939f) (w 0x266a146c5f3051a 0x85a198c33101fa 0x6cc05749978c8e 0xfac04f844509be))) (q (q (w 0x274625b88aa89bf 0x209a4e9c81f09ed 0x23bc09649d58bce 0x19860fd866093af) (w 0x13da4ecc4b109ed 0x1f8427d49db896e 0x13ca4efc12f13bb 0x235c27c487790ee)) (q (w 0x26ae13a89aa89f3 0x2752398c731057d 0x22c0bb46298c52 0x159426987f893c3) (w 0xa1404e80b293c7 0x258e1b58962850b 0x2b24f2c0d30e4d 0x10ac27d49e78132)))) (q (q (q (w 0x27ae18c85c493d3 0x11724f6c04b10e1 0x10dc27940c38186 0x27c636f86ca93df) (w 0x27ce0d5843909f5 0x16ca4fac5f70b65 0x5ac04949f78bde 0x2d411c80250822)) (q (w 0x9044134025815e 0x8e624689f482d7 0xa32120c35d06fd 0x12344fb437f8af2) (w 0x27ee2f885b293f3 0x27f6169803f028d 0x17624ffc9f109f5 0x206c4d24a018ad6))) (q (q (w 0x9062f68240934b 0x52a501c5ed11f9 0x17e42d94a0580de 0xcd44b98944940f) (w 0x13e627c859092e7 0x28260a2803d0295 0x248241ac5f31069 0x66c27d4921834e)) (q (w 0x3b403781409417 0x27412a80ac941b 0x260e1318982941f 0x11da508c0ff1255) (w 0x26844754a13875a 0xf0423d49a18542 0x16044d48966942b 0x12410649a98412))))) (q (q (q (q (w 0x28660fd82d4942f 0x286e192878d116d 0x287619c84d70905 0xd5250fc23b071d) (w 0x3e449543559436 0x243623e890c9437 0x1762509c47d1425 0x7543764a218992)) (q (w 0x288e19d865e8ddb 0x156c45487f10b95 0x14542d247f1896a 0x11bc0168470944b) (w 0x118e0d08462944f 0x22e2514c1a109f9 0x16a43c548b98332 0x3ec1d784769457))) (q (q (w 0x23604687f4945b 0xac24e1c9c307ad 0xce42ec4a2f81b6 0x28c62bf852a8bb3) (w 0x17b4519c3390ba9 0x28de26b85d6946b 0x15ac2da83370ba5 0x28ee336837c9473)) (q (w 0x11ce238840908e5 0x4b251ec4c708ed 0x3241584a3f80be 0x290e04587f49483) (w 0x154a522c45b08e1 0xc242334a47848e 0x29262cd85d08613 0x292e200840508de)))) (q (q (q (w 0x22c217ac2f50b65 0x10ec2c848b18636 0x9142a94a4d84f6 0x293e33d86668aa7) (w 0x2da528c2770b21 0xdda529c44b0116 0x1b40a44a55834e 0x4744fe406d823a)) (q (w 0x28ee13b8a3a93fb 0x14bc3c885ab0f15 0x295c515879494af 0x20f641e82d69457) (w 0x16d42b085e90ba1 0x29662f385b294af 0x26da52dc4870b65 0xd7416a49b7894a))) (q (q (w 0x297e264846e94bb 0x1324530c5eb0ff1 0x299610282d294c7 0x2902533c0f70581) (w 0x287c4134a698632 0x29ae2438a58943f 0x7e231fc63f03bd 0xdbc16b4a6d847e)) (q (w 0x29c616d82be94df 0x29ce16d81f1111d 0xdda53ac5a314dd 0x343284a778632) (w 0x1eb63d6800b000e 0x5ba1b4c3690f25 0x20b23c9c4cf0116 0x63c451482d84fa)))))))) (q (q (q (q (q (q (q (w 0xb02451c4b3113a 0x29e615082df01fa 0x185a439c1ad10e5 0x343434a7b8962) (w 0x29f638980070016 0xa9622d80eb0549 0x8a253fc84d11f9 0x17542e8824505fe)) (q (w 0x2a0e2b6851e9503 0x2a1613284270b0d 0x25cc543c59d12f5 0xd742fa8391128a) (w 0x89c1a2497385c6 0xffc0424a898446 0x12dc18e88aa810b 0x14bc2d587489517))) (q (q (w 0xf0445947498e8e 0x7c44d948b380c6 0x80c060812283e3 0x2a3e4d88128951b) (w 0x1d243a585a90e8d 0x113c0e880b48e8f 0x1d2e2d182c08e93 0x175a548c57911f9)) (q (w 0x27142528559061a 0x10f40d784fd0b26 0x12dc27e4a9384f6 0x2a5e2588464952b) (w 0x1fca54cc2a7059d 0x12bc21a45fb8bf6 0x12be1758238886b 0x11d23f9c4d10ba9)))) (q (q (q (w 0x106c2894a9b8b36 0x2a7e1538964953b 0x1192550c35d1405 0xbe45034845908a) (w 0x20de41b85ae9547 0x2682523c413148d 0x17b451c49a185be 0x2a462f48a909473)) (q (w 0x1e4a525c4031495 0x16d431447938396 0x258616c89608c53 0x25ca376c5fd0dd9) (w 0xf8c26f4973838a 0x1fc001808089bf 0xa74111829e80ff 0x115c1f184548103))) (q (q (w 0xa7e2f38628853b 0xfda22ac36d1351 0x10340b943f78972 0x21f438444578812) (w 0x1d1c1d446298dde 0x21f62d587d08753 0x16d42d249a98b52 0x12e445f8460954b)) (q (w 0xf22553c7ef1036 0x3cc5024aa984a2 0x1c9c4e887c0940b 0x1b940d2871a93a3) (w 0x63c0cc86e29557 0x15544a046e39556 0x11924a0c52b0aab 0x9442c84aab8b82))))) (q (q (q (q (w 0x8144b34aad849a 0xa845384aaf85c2 0xf1e33b83c694e3 0x11d2558c56b0ba1) (w 0x64c096459f8b3e 0x13da55ac1111567 0x18221fac4fb07ea 0x1d1c30546098e8e)) (q (w 0x18563a386148c17 0x184a306c7470c19 0x1d1c32946138e8e 0x19563a386548ca7) (w 0x1842327c7470c9d 0x1d1c11046118e8e 0x20be3a3882e8443 0x24e4c7471391))) (q (q (w 0x126c27740018e8e 0x2ade215882e8e8f 0x2ae63df84870e19 0x2aee07180ed0f2d) (w 0x2af62d68ab90f4d 0x18ee0f386130c75 0xf8255fc4370b21 0x69c4ed4ac18c2a)) (q (w 0x126c2128a7c93b7 0x2604405840f1406 0x7241c9480b8666 0x1b1636285ae9303) (w 0xd5a561c4e514f9 0x1c4e389880b1472 0x5da405c59d0ba1 0x261a562c247048a)))) (q (q (q (w 0x5c31d4ac785ba 0xd0a31dc2af0562 0x22621a1c223044e 0x226616a82d10402) (w 0x2b2607982dd1255 0xf7a517c317145d 0x7e1d78477003e 0x14aa4abc1fb12ad)) (q (w 0x1041e74acb83f6 0x2b3e2d587ba959b 0x2b460a480bd0295 0x1182569c0d90255) (w 0x15744174ad58962 0x2b662f885e495af 0x285e1678a1705a1 0x144a56dc3c107a5))) (q (q (w 0x18c4b74add83aa 0xf1e30a83c692df 0x1f624a6c0491299 0x46c0a047d98b52) (w 0xc3c18a865495bf 0x2096412837495c3 0xdea32dc4b10cb5 0x12ac2e14ae3835a)) (q (w 0x2b9e031821695cb 0x86601f82190419 0xdf2359c6550d65 0x274c1be4ae9855a) (w 0x14bc56787cc93a7 0x273e4e7837c8f9b 0xac2567c02b03f1 0x18443554aeb861a)))))) (q (q (q (q (q (w 0xaa408f89128c23 0x18c1ed46ab88b6 0x2bb613b83749227 0x17923e6c7cd0fb1) (w 0x79410947d98c0a 0x2bc618985c495df 0x29da579c2db0fc5 0x12dc3034a77835a)) (q (w 0x2bd601184768c0f 0x17662fe84d10bb1 0xdd257bc0fb1215 0x1b3c2d7485990b2) (w 0x1eee3e687ba8d9f 0x13f23e6c2a91221 0x3743064911894a 0x85c12681de95f3))) (q (q (w 0xac081424d8426 0x85a015c0e11366 0xa845374afb80ba 0x87c0ef4afd8e8a) (w 0x2bfe2c587d4843f 0x164a580c2770429 0xb744c84b0384f6 0x138453e4b058f76)) (q (w 0x2c1e16e82d294fb 0x2b02584c3110b89 0x29721d3c3a7077a 0x18fc3274a5d85c6) (w 0x1c0c38987189583 0xb8c1ae82d08e27 0x28d62da8a349617 0xb424c4c7bb1311)))) (q (q (q (w 0x2c1a586c7bb06ae 0x18f41264b0f8542 0x78c18a82b4849b 0x2c4604c804e8c7b) (w 0x2132589c2e30289 0x12ac342484d8f76 0x213416b4b158972 0x2c6618982ae962f)) (q (w 0x2c6e1a6834f0c9d 0xf041f0864303bd 0xf0c1d341df877a 0x6f438d43a5874a) (w 0xe9e0138a6c837b 0x9dc2c946438a3e 0xd5e3dd835694db 0xfba114c7bb0451))) (q (q (w 0x1eec34743ef8f76 0x22de3dd88b68d1f 0x2352449c7bb1125 0x1eec46948d58f76) (w 0x25163dd894491a7 0x25424a7c7bb129d 0x1eec4b049518f76 0x21063dd884092c3)) (q (w 0x22024d1c7bb1345 0x1eec4ca48818f76 0x26463dd8990932b 0x1b0249ac7bb1269) (w 0x1eec00346c18f76 0x24e63dd8938800f 0x1e323c4c7bb0f11 0x1eec005478d8f76))))) (q (q (q (q (w 0x363dd800c8017 0xa3235dc7bb0d75 0x1eec1bf428d8f76 0x9063dd824086ff) (w 0xd5244fc7bb113d 0x1eec37643558f76 0x25ce3dd89728ddb 0x29fa540c7bb1501)) (q (w 0x1eec4164a7f8f76 0x1eee3dd8898905b 0x258244cc1a509f9 0x286410949618c06) (w 0x2c7609082d49433 0x2aba58fc5cd0e35 0xcbc1ab4aaf8542 0x2c8e1ca83971643))) (q (q (w 0x234c592c3570721 0x2c8e591827d050e 0xe441cb828706ad 0xe1e1d18386964f) (w 0x2ca608d836f0f75 0x2cae1ab882d0729 0xc9c4d1882d06c1 0x5fc546482d964e)) (q (w 0x8a4153830b059e 0xc642e5417f8f76 0xc3c18a86528b97 0x2a362be88808ca7) (w 0x22ec37e80db0e05 0x21540de87288e07 0x21564498806837b 0x20ca591c5f51645)))) (q (q (q (w 0x20ce1b6884d11aa 0x2caa583c203160d 0x2c9e5938325066a 0x2740564b2b8bea) (w 0x2cbe2f58854965b 0x8a2598c2e11655 0x5dc0b8808902a2 0x7345984b339126)) (q (w 0x2cd6270800c9663 0xd961b583650451 0x5fa389c7130e09 0xd741c7827d050e) (w 0x23f421284ee82ff 0x1eee42687ba966f 0x195e27584ed0cad 0x1a1a2cbc57d0b2d))) (q (q (w 0x2ce637e80e701f2 0x293259dc2a1160d 0x15d42c84b3d8ae2 0x29961508a648aeb) (w 0x1a22036c48b00d9 0x1a0a245c11f0242 0x180c44f46838732 0x2cfe4d18390913f)) (q (w 0x1e5a5a0c1c5164d 0x1da25a1c121023e 0x34c38b4b458b56 0x23545384b478e5e) (w 0xa8441982cf0402 0x2d261b68a8094e3 0x21325a5c8d70b21 0x2d36167821d046e))))))) (q (q (q (q (q (q (w 0x26425a7c4371415 0x14bc3b44b518d62 0x2d563b68b538b56 0x80c1678a231099) (w 0x29c407380f90f2e 0x1e5a538c5a90542 0x3cc07286b1160e 0x2c1e15085a914e6)) (q (w 0xdbc16782051351 0x117c05e8103127e 0x29944d44b578542 0x29c45838a7316ae) (w 0x29c62d5866e94cb 0x2992539c5ab0fa5 0x16ac3bd4a658a8a 0x201e2f38806960f))) (q (q (w 0x1db42d585390ed1 0x1fca29cc5a914ca 0xb6c3b647698bee 0xba62d4853905d2) (w 0x45608a81190f2d 0x14e622184490d4d 0xda6114855706d1 0x1fce27084cf0d4d)) (q (w 0x1cbc5a3819f11e1 0x17ac47e4a658e2e 0x2d660e4838c96af 0x2d6e07788d50589) (w 0x1e725aec66d0d7d 0x17c43bd4b5f8b56 0x2b5e2ad8ad696c3 0x2d8e25f84cf0019)))) (q (q (q (w 0x2d962c984190b19 0x2d9e27584ed0d4d 0xbc25b4c67d07b1 0x73459342f1891a) (w 0x138427286a696d7 0x137624d84dc96db 0x27ea5b7c9f90f89 0x21f25b8c7790926)) (q (w 0x2dd62d48b738a66 0x2dde08881931209 0xf7a5bcc04d073d 0x18442af43df8846) (w 0x18463068b1a8847 0x6a402f827b139d 0x2df6274874296f7 0x2076232881d09e5))) (q (q (w 0x1bea5bfc4470a25 0xb845b54b818322 0x2e0e27086a696d7 0x24125c2c1930251) (w 0x45c1694b878222 0x2dd62a28b749713 0x2caa5c5c15302dd 0x25141cb4b2b839a)) (q (w 0x15a43534b8d838a 0x13445974b8f8bae 0x36c4228a2e965f 0x211625284d10e5e) (w 0x15ac262884d166d 0x1f1a59bc8270baa 0x16d40bf4b9189d2 0x2e120bfc2e1105a))))) (q (q (q (q (w 0x13a439f4b858222 0x2e5644985d49727 0x162e2c588d709f5 0x1f0a12bc2570f11) (w 0x14bc39548d78a5e 0x25c60308970972f 0xd5a5ccc43912ed 0x16ac4ce4b9b9472)) (q (w 0xa362ca828c933b 0x17922cac1c51649 0x1cac4d183570b02 0x2e762da83370672) (w 0x209c2b58595172d 0x13725cbc2f9173a 0xa7c2418a390b2a 0x231a2cac2f90472))) (q (q (w 0x14bc3ce48c780c2 0x120a5cecaa3091e 0x2e7226ec29f09ba 0x117c26e4b9d8b56) (w 0xe540c484f489bb 0xd5c21b85e504b6 0x1a7c29787cf1346 0x235c44e84b31036)) (q (w 0x137419b85b50a7a 0xbe411c8b9702be 0x8e64ce8b9d0b56 0x13762da84250bc9) (w 0x8e446bc52f160d 0x165622f85948473 0xd5c2f285811689 0x165419b83331346)))) (q (q (q (w 0x8e42df85b50e26 0x1ae455f423991ae 0x16fc40482388b2b 0x1c4e2a184928473) (w 0x1bba404c2e50b66 0xc9c3c646ef8dda 0xd6c0df8939072a 0x2d162d58756864f)) (q (w 0x2e5e16788bd142d 0x17e4092845f1011 0x902404c23909e2 0x16cc2a18b710a0a) (w 0x8e4092845f05ca 0x8e646b88090bf2 0x161a32fc8810cbd 0x159c1ab480984c2))) (q (q (w 0x2dc64b2822891af 0x7e246dc8db0255 0x235c4134b9d847a 0x126c35348d79522) (w 0x209c241840f173f 0x280c26e85811346 0x1f4451cca3906ae 0x16a440882390b52)) (q (w 0x204451c4ba18b7e 0x16045014a398b7e 0x161a5d1cb9b1346 0x16ac5d04ba584b6) (w 0x2e9e08887429743 0x2dc616b820916e1 0x8e45d085a90f01 0x2dc61b28b708473)))))) (q (q (q (q (q (w 0x5dc0a9808f0d4d 0x2a7c114415382e2 0x29fc2bd8b9e953f 0x209c2ea85670aca) (w 0x20a22b2c5e90b6a 0x14b44d4456789a2 0xbac2d9457b8a7a 0x2e862c08a7e973f)) (q (w 0xa625d4c58711f9 0x2eae05b80af04b2 0x26b25d6c36507dd 0x16ac38849ad85d6) (w 0x13b440488fc975f 0x46c1b788150a5e 0x2bac2ea4bb185d6 0x15ac1b28a9e9767))) (q (q (w 0x16d459b4a9f8bae 0x2ed62978b5e966f 0x13642e84bb78a86 0x16ac3e74bb98ad2) (w 0x277a5dec52f1777 0x2eca5dfc1ad00c6 0x206c23284a50b6a 0x1ad635f86b50c36)) (q (w 0xdc4411819b0e7d 0x23f418688930696 0x15c42d5872b13aa 0x1ad42c985910ab2) (w 0x10dc13b89210a5e 0x1a921b8c239177a 0x2cdc0cd8a0b061a 0x1cac2788bb10e7e)))) (q (q (q (w 0x9dc297899d0b56 0x36406d8bbd086e 0x27521b8c23906e2 0x6b447146b58ad6) (w 0xdc42978b449047 0x238e0e580b486e3 0x1cfa490c5ab0f85 0x2ebc5bb8b378b56)) (q (w 0x1da4186823909d2 0x2d1649084af0b6a 0x1cac18b8b771725 0x2ea25bbc2390e22) (w 0x16ac5bb4ba989ba 0x2d165a28921095e 0x2ee442684dd14f9 0x3642da87690682))) (q (q (w 0x2d1449084af1242 0x1c0c25787288ed3 0x14bc5a280db0ed2 0x88c5d0437186e2) (w 0x156453644af965e 0x18c0cf89ce8e07 0x273e11e851e8ed3 0xdc253ec26f0ca5)) (q (w 0x15ec5db8b530bce 0x2d16268885486e3 0x227418b81a70d15 0x227626c8b668d17) (w 0xdc45a9c5310f45 0xd3c31f8b1a96ef 0x2ec62918a508c7f 0x2dde1b88b771351))))) (q (q (q (q (w 0xdf2019c0330c7d 0x78c157463f9042 0x2ece29889a89043 0xad2472c0ed11c9) (w 0x66c3a14825904a 0x2f06252889d112a 0x1b7c5058b670e85 0x15642b48a6d0d7a)) (q (w 0x2f045e1c5b50bae 0x1f6c21b8bc18472 0xc345bb875b0af6 0x1db411c83170e5e) (w 0x159c3e34bc586e2 0xc3418b872f178a 0x2f161b882390eda 0xc18481f9128d))) (q (q (w 0x14ac2e78421079e 0x21342c0820911fa 0xf445e083411126 0x1cbc5bb84370a2a) (w 0x15ec3ed82770d16 0xdc411c876d0eb6 0x17ac2574309978a 0x2a0426e8b82895f)) (q (w 0x20a42e883430ad2 0x12bc42285eb0b6a 0x1db41b983090f8e 0xdc44d483710472) (w 0x12be24f815c8613 0xc2c06284a108b9 0x2f0a062c2a7112e 0x13a444e87c7086e)))) (q (q (q (w 0x84401982168943 0x1aa4336864b06f6 0x9dc21b819b1416 0x12843a185670f8e) (w 0x36c39787db0fae 0x8e418a82ad061a 0x1db45bb875b0a42 0x26a42bd83710612)) (q (w 0x1943cb403386e2 0x66c3528a0a8b9f 0x159c3a187c7086e 0x202250c2770942) (w 0x11c0a182670386 0x27b41e78acd0922 0x23f44a084210bd6 0x224c42685810412))) (q (q (w 0x14542508341065a 0x1f6c3ad837308be 0x1c5c06483d10472 0xcc06d872f01b2) (w 0x15ec3b68b770612 0xce1b8887d06e2 0x2b2210cc2550431 0xe641d4432d8542)) (q (w 0xe661cd83c68683 0xda21d4c2e71651 0xbb4591436991aa 0xf1e0e6889e85db) (w 0x2d02250c2e1164d 0xb84416457b85ee 0xe961cd83a48d17 0x2b5a352c2db1065))))))))) (q (q (q (q (q (q (q (q (w 0x17b40bf482d8a9e 0x77e1e181de82ff 0x902419c5f71279 0xe6c0ef484585c6) (w 0xe6e4498a9e83bf 0x2132244c48913e9 0x261450b89950d6a 0xdc415082df0bce)) (q (w 0x1ad62a283718a5e 0x22760d4805f025d 0xb5a244c2e50911 0x2dd4184489f8b3a) (w 0x24f64de875a8613 0x25ac15e81f51311 0x2b1c44049478542 0x20f60fd883c92d7))) (q (q (w 0x17a42b28a8d14fd 0x1ad418487db067a 0x1e8c35a8bb2867b 0x2e8444045658d6a) (w 0x12944d48829101a 0x20e411c86b514ca 0x203618485eb0b6a 0x1ac415e81f51321)) (q (w 0x203416e832d132a 0x17ac18482a10d6a 0x197c4c842bd8f8e 0x1c5a32fc2dd158e) (w 0x1ad421b865f177e 0x159419e83090472 0x5ac461480d8212 0x1c5c16e8991132a)))) (q (q (q (w 0x13a42f587430222 0xc2435a880d0f8e 0x1acc1e4416b8212 0x1ace21b8bbe8793) (w 0x1c5c32f832d0d61 0xcf418482390d66 0x5ac15e86b50aca 0x5ae5ba86b50eb6)) (q (w 0x1bf211cc5a112f5 0x14aa15ec1a7035a 0x160429882d713da 0x145406282290412) (w 0x117c15089a9109a 0x264c0fa833f0b6a 0x5ac0648b47067e 0x237c5a840c58066))) (q (q (w 0xc2616e82a1065a 0x31219ec06f0285 0x1ac44b540c586e2 0xb74150832d057e) (w 0xdc4062816b0192 0x9bc32a40338066 0x2dd401940c584e6 0xf7420083b88067)) (q (w 0xce2d4803282d7 0x2b0a137c2e70f75 0x159c39742e789c2 0x1d0a1b8c30d062e) (w 0x18c3cc43dd8326 0x14b435987da8acb 0xdf22b3c5310f46 0x24f4319866b06e2))))) (q (q (q (q (w 0x64c5be437184ee 0x1e8c29687db06e2 0x14bc2b387c70a62 0xdc4297875a86e3) (w 0xdc4297876c86e3 0xdc4297871686e3 0x159e5a584fa86e3 0x197e074845b107d)) (q (w 0x1ace24982e5140d 0x20ca35ac35d09b9 0x1d7c3b387bb85ca 0x1f8409447638ec6) (w 0x253a094c11109f6 0x2e8c24147e18392 0x18c21b89de901b 0xdc451c87809053))) (q (q (w 0x15644bc43718a5e 0x27042c983a303c2 0x18c13c843b12e2 0x20e603188b49067) (w 0x18c45ac9b1025d 0x25ae2da8ab0927b 0xdea4bcc2090451 0x5da4c2c37714fa)) (q (w 0x147a4c4c08701f6 0xe5a4d8c5690762 0x198212bc39104ae 0x16a41b843978696) (w 0x886110835086e3 0x1a9a1a8c53306e1 0x24021b8c4c109a6 0x2da431846618c6a)))) (q (q (q (w 0x227644e805f0876 0x26f626484d10e49 0x17ac597896b1741 0xa9c16b49c18992) (w 0x28cc08049df909a 0x243423b859b08b6 0xeb42fe847d0992 0xad4115837c875b)) (q (w 0x13741b84315862a 0x281e21b8a6c921b 0x85a51cc4d71729 0x341ce4a6584ea) (w 0x29f61db83b10016 0xe72546c20b05a9 0x187254fc497075e 0xe6a02ac0550786))) (q (q (w 0x95a4b1c5a312c6 0x182c1264257839a 0x2a742988494849b 0x5dc24f84130f5a) (w 0x26f40e685d902e2 0x194224fc7250672 0x5c40bb8087029e 0x1dc424b892c82e3)) (q (w 0x27fa305c3d100c6 0x152328c5af086e 0x132450940558226 0xce42fe82568227) (w 0x19ac574821684af 0x4b431886330c8e 0x27fe2d487c6925b 0x29f2509c5a90e5d)))))) (q (q (q (q (q (w 0x137441f847708b2 0x270424b896b109a 0x27fa558c4d707a2 0x3245098ab10bd6) (w 0xbf2558c35101a2 0x2b0e1688a6f040a 0x144c27084490f59 0x17c37881cb153a)) (q (w 0x1ce431a8775156a 0x26f427486cd093e 0x1ea424a85af0bd6 0xf4455887b10e4a) (w 0xd4406880c90066 0x1ca40898722893f 0x25ac5d08a388227 0x27fa4b5c5b509ae))) (q (q (w 0x34424f81131382 0x1ec2089c3510192 0xcc089849f8b52 0x26f626b8a568227) (w 0x2d0a509c0d11425 0x28e61b78ac315ee 0x19ec30585330eb5 0x28e43a18a0b0d42)) (q (w 0x16a43ed8781086e 0x125c41f85a3143a 0x135c06484f107a2 0x182e1a881131426) (w 0x20fa51cc57f14f9 0x168c1058475153e 0x135c48a82d105aa 0x258c23a483f86de)))) (q (q (q (w 0x13c441f8b43075e 0x184a41fc4d70b6a 0x4b41a7865300a6 0x19b431a8ae306fa) (w 0x14c4964653835a 0x1ff4505842f0732 0x44432986970d52 0x1d6c13b883f0e86)) (q (w 0x324290853b05fa 0x1e543eb80cb01aa 0x6b430587a30fb6 0x284c50e85a90f02) (w 0xcc24f811306a2 0x1cbc2f4896a8227 0x44c1a880d10b52 0x4b2089c033093e))) (q (q (w 0xf9c277435193ba 0x14bc089439987c6 0x182e2d4876c8227 0x2ba329c52f0226) (w 0x37a34bc0290046 0x37e51586090c4e 0x1c5a313c1b31665 0x194e329883f8b52)) (q (w 0x18fe21b82770c7d 0x1b9a329c52f0ca5 0x522373c27704f6 0x9e410a491585c6) (w 0x258e04c80ae925b 0x25c24b5c35707dd 0x2e8c46b49718746 0x27762d182ce91af))))) (q (q (q (q (w 0x282e37b84390f39 0x1e8a0abc1570615 0x1692509c6fb00be 0x40423a4a9f88b2) (w 0x34003800b0742 0x28ca558c56914fa 0x23841ec4a3389ae 0x2b0e2cd846e91c3)) (q (w 0x2b2628f8acf08e9 0x1e8c566c0631569 0x28fe0ce8a3e959f 0x2e7a56bc0bd0201) (w 0xb942d94ae9890e 0x2ac45248a5e8b67 0xe82524c4c914fa 0x2bdc2cd8bb90016))) (q (q (w 0x29f45248a5f0cbe 0x684388465f8992 0x1845324a498e56 0x299611b829894bf) (w 0x1752591c20b059d 0x9dc4e24ac39586 0x2ca60328140964f 0x1532480c0591201)) (q (w 0x15640f0851f0a2a 0x25dc2c982170746 0x25de1e8827900c2 0x51a597c6090ce1) (w 0x2bfa599c4770d5e 0x7fa57fc54f0aa2 0x2d061ec83d30026 0x79a4f8c9f10b5d)))) (q (q (q (w 0x79e15882af002e 0x2d2e06a80cb0c29 0xe825a8c6530e21 0x273c5644b69800e) (w 0x2dde09082d6939f 0x23da57dc27915f5 0x82c5bb435386a6 0x7dc1db851e91ef)) (q (w 0x19ac41e893296ef 0x9dc31886330c8e 0x9fc32c821c907b 0x70c04381ef16b6) (w 0x136a13fc2f300ee 0x5b4201850b093a 0x2bfa26dc0b702ee 0x27ea3eac7d5086e))) (q (q (w 0x14644ea4aff85ca 0x2a0228cc99511ce 0x9d44e249958bd6 0xb944cc4a81835e) (w 0x2c5425680de9333 0x37e515860d0d0a 0x13ea256c4b11159 0x9744af4685835e)) (q (w 0x257e5ae858e84bb 0x1e9a58ac5a90eed 0x16ac3d54b5d8b52 0x42c08786149707) (w 0x28c056461587c2 0x2e862d387b6972b 0x2ee60d481930dc9 0x2ee439981910dd5))))))) (q (q (q (q (q (q (w 0x67432e812e977f 0x182e3b1860a8cbb 0x2c923b1c6531705 0x26cc16c833303ea) (w 0x174435a8ab0964b 0x2c943b184c91466 0x1d8e2da85fd09c2 0xccc510851d1585)) (q (w 0x147626485fd1366 0xeb421f8421003d 0xf0430e401f8992 0x1f4400f87a300be) (w 0x17f428e86530cbe 0x16a43dd871709c2 0x1c5c37d81110a0a 0x13c42d487bb1006))) (q (q (w 0x1d8c0ea818906e6 0x7c2a2849e803f 0x19f435c8832875b 0x18c43cc850f0f5e) (w 0x122417289f50a7a 0x16a406887b1024e 0x17f41b984f10c16 0x4440e687250312)) (q (w 0x1d4c02e81c10e72 0x1d8c0ea86f1075a 0x2bea210c01f0e16 0x49c3d786310c8e) (w 0x32405e81e1128e 0xac4d982d90666 0x1d4c02e842101c2 0x1ce43788111075a)))) (q (q (q (w 0x7540e6801f0e16 0x17f43b181890382 0x169c40687b6803f 0x17600f87a68057) (w 0x13243dd802b0f7d 0x268a00fc01f00ba 0x241c17083811096 0x7c43b2817f061a)) (q (w 0x1a2c393818901a6 0xcc2fe870d16d6 0x22ec32e402b803e 0xce419987270eca) (w 0x26d202ec033061a 0x22f41c882cf0a1e 0x1e22093c5fd06b2 0x17f41c78b3f0a1e))) (q (q (w 0x17f45004127824e 0x4bc316881b11ba 0x1bcc02e812706ae 0x1d5424486ef0dda) (w 0x17f42d9802b0e1a 0x17600f803305ca 0x32406c80e10ec9 0x129440640e18066)) (q (w 0x49e2d384650f6e 0x5fe316881b0066 0x272a0e0c5311741 0x1e6a0f8c5690d6a) (w 0x5fc09780630382 0x1c34070805d0f7e 0x7c019802b0eaa 0x176274873a8057))))) (q (q (q (q (w 0x176439380e18316 0xac00f80330e1a 0x5fe2b087bc8057 0xcc27085fd03e1) (w 0x14aa00fc02b003e 0x1d42015c51512f2 0x21120e0c8e90c52 0x1eb200fc01f03a6)) (q (w 0x1ec20f8c9cb0066 0x18c4e3438196ba 0x108619087fa875b 0xb5a21fc55d0c75) (w 0x175a244c2a11686 0xb8c1e3451d8b6a 0x16ce18f88208ac3 0x25da239c5a308e5))) (q (q (w 0xbac4fc45d98876 0x182e46f884c8bfb 0x8a42ab830112b1 0x11541ca8391046e) (w 0x16ac3d3430186ba 0x1976297863b8f56 0x17fe24685ff173d 0x202232fc31906e9)) (q (w 0x2e7a345cad9084a 0x1e32376c48d0c02 0xf0448d46ef854e 0x1e264a283908ec7) (w 0x249a3ddc0bd0245 0x16a43b247fb8352 0x20ce2f38ba89043 0x1b3a425c19b0d9d)))) (q (q (q (w 0x15a428f48bb863a 0x23760678af8917b 0xdea483c4371529 0x6b413b88c9149e) (w 0x170e2ad85c29237 0x147a4a3c5a90f2d 0xe1c30b4887910e 0x103420080b6870f)) (q (w 0x1b1436c46178772 0x6a41be46c58b8e 0x12ac2e3427b84f6 0x12e625c85c292b3) (w 0x13ca2e1c06315a5 0x123c4fd49778962 0x25e623f89f6891f 0xaa4d9c2df13ed))) (q (q (w 0x16ac4e549b59306 0x19bc1f683e507d2 0x8f44a4466f8a5e 0x25d211ecac50a3e) (w 0x14bc5384949846a 0x272c337894692eb 0xfa61f683e907ca 0x2ddc4c9852d0aa5)) (q (w 0x147a1f6c51503ee 0x19be15b8347868e 0x11d42cd8459171d 0x1ec415d82b706e2) (w 0xc1a15dc0330ca6 0xaea4a3c2a508b6 0x8a4015858314fa 0xaea2c1c5b90b6e)))))) (q (q (q (q (q (w 0x82c295851b0afe 0x14542c1890f0f2e 0x122215dc1f503ee 0x9dc4cb448986ca) (w 0x2b3c3ed80630c62 0x1d0c298852d0f46 0x1e5c10584890b07 0x2a7a2dbc1e103ee)) (q (w 0x18c30e45b98b76 0x14cc298875b0f46 0x1efc08887810326 0x80c10e49938776) (w 0x18c5a9499785b6 0x199c3178717025a 0x271e3ed827706fa 0x18dc320821f03b9))) (q (q (w 0x5c08686090c26 0x85c097812d006a 0xd613b80631266 0x1c5c3b680d90f61) (w 0x180c2278adc83bb 0x15bc0248966843f 0x2cea304c2a105b2 0x4743314637823a)) (q (w 0x1943314641822e 0x3645c349f580de 0x1724435883a93ef 0x249a2e4c31d033e) (w 0x65c1be486b835e 0x145c3fb492784ea 0x275c10b451788ee 0x10c425a84fc8fef)))) (q (q (q (w 0xd4603183508863 0x107c05649d7832a 0x22a220fc1c9016e 0xa044a249f99112) (w 0x229618c88a49403 0x246621c891910d5 0x1a4a510c2770cbd 0xa9c11446938856)) (q (w 0x107c0034a33961a 0x1a20fc4d50986 0x2dfa538c4d50986 0x3040b64a95898e) (w 0x12740ae4a9f817a 0x5bc48e8176893b 0x10cc06f85c6923b 0xfcc0ff4ac3885a))) (q (q (w 0xc740d1837c87e7 0x2b76261847095a7 0x2be617584870289 0x8ae116822b0569) (w 0xd12116c1fb10b9 0x5dc20a83030ada 0x133c04587930892 0x28f61d88a3c868b)) (q (w 0x2361f384cf0119 0x28a374c1a30dd1 0x250c2f2426584ca 0x11041ef85769287) (w 0xc080407580ea 0x110621b8a5087bf 0x22522bbc4bb0b91 0x2e941c745c98962))))) (q (q (q (q (w 0x22242794afb8bca 0x1d92586c4b11113 0x25141c94b2596aa 0x7141b08b8c9677) (w 0x20e641c88a886c3 0x6d44a882831289 0x280449c4283916e 0xc3445548b7929e)) (q (w 0x25460d0893c929f 0x13f2132c42704c9 0x17b435a442793e2 0x260614b898093e3) (w 0x2bd2500c06512c5 0xa5c05b4af581ea 0x3c442d4b3f839e 0x2a563018a9490b7))) (q (q (w 0x2e2a1efc00907bd 0xfcc1eb4b538986 0x2640594b5587b2 0x1e344a288ca8133) (w 0xa7420a48cb8502 0x29f42b1841496d7 0x17a44f14b7f8116 0x2ae655c847093c7)) (q (w 0x71c00280ed0119 0x3940fa888e9707 0xee2582c2dd160a 0x22c2014c029081a) (w 0x2b2a458c6c30fde 0x9dc52882150ae2 0xc840ce89049597 0x1cbc592871701a2)))) (q (q (q (w 0x10520cec6fb0fbe 0x70409546438c86 0x1c340688726970f 0x1c523b2c7651717) (w 0x1c325c6c7010bb2 0x120423f883f907e 0x2a2e0d38a8a971f 0x1846085810f0c21)) (q (w 0x18d41be812d04e2 0x16bc36786cd0cda 0x43c3064b9f8326 0x98c16b4ba58216) (w 0x1d6c2bb87da9783 0x1ec439787810e2e 0xb5c2ef85a48aef 0x1ed431484628bbf))) (q (q (w 0x1d5438687a70e4e 0x18a60fb83e888c7 0x270e03189c30b5d 0x7dc00383b51179) (w 0x22f622488e2876b 0x1b822bbc5770fbd 0x1692471c709171a 0x154c28f45e18bc2)) (q (w 0x2d1c13b87688aa7 0x1d6c3d187810e5e 0x20ec3b947698e2e 0x23fc41d47518ea2) (w 0x4b4474875091ff 0xb4c1ad81228ea3 0xa8416c82cf009a 0x2e362978380968f)))))))) (q (q (q (q (q (q (q (w 0xcb416e8b8916f1 0xa843054b898542 0x1cc401683468c17 0x2d1c1cf81f701f2) (w 0x30c2d2860b017a 0x13416983cf07d6 0x14c41508515059e 0x22d2061c5291712)) (q (w 0x1e6c3938063033e 0x16a43aa870d0eee 0x1efc0198576868f 0x147c2ac8577868e) (w 0x7dc06480f9005a 0xd1c4f2870c8c17 0x154a1a3c7690b52 0x2b9a15bc2b7067e))) (q (q (w 0x1c343cd86cd0c96 0x154e2d485af0eaa 0x1c5c3ad85830f01 0x160e299852f0f7e) (w 0x1d543bb82770aa5 0x14cc29885830b52 0x2f0e29889ec93cb 0xade07382b70585)) (q (w 0xc3416180c90aed 0x147c2ac82b7068e 0x241e783e30772 0x182c08142b7800a) (w 0x40e1a3830d0586 0x1f1c37d81b70159 0x246c44e823b048e 0x1e8c3c087430912)))) (q (q (q (w 0x14c438b875b1326 0x2e241dd85330a5e 0x2c21dcc2d90a52 0xd94214823b048e) (w 0x64c33f873b1372 0x227445a86cb0de6 0x1ddc3cd80630b5e 0xee42d487550e1a)) (q (w 0x2f0c16b834b0776 0xe7c02380410192 0xb6415b810301f2 0x14a45c48b8d0186) (w 0xa84298852f0a66 0x1e6a11dc52d0a2a 0x1d5438687bf1386 0x264c5378742848f))) (q (q (w 0xe8c12385a90e2e 0x2f0c1dd823b0a3e 0x14a45c480c305b2 0xa84298852f0a66) (w 0x264c3a1423b8a2a 0xcec42643b98e2e 0xadc081823b0586 0x14cc29785310a2a)) (q (w 0x30c16c852d1712 0x14a45e182d7171a 0xd944f2423b8542 0xb5c11d81e103ea) (w 0xa8406182d91786 0x1f6a061c5291712 0xade3de823b8b52 0x30e297852d0186))))) (q (q (q (q (w 0xb5c025811f073d 0xa840fb81f506ca 0x14b4297823a8913 0x20c459082ce8477) (w 0x15de15082d9168e 0x8ee296823b0f79 0xee2305c2231099 0x30c2bb852f0b52)) (q (w 0xb5a44ec5291712 0x14c4150860b13da 0x47c44e460b8a52 0xf3c1f183ed073e) (w 0xb3c16b82b90096 0x14a406185310542 0xf5a1cfc60b1102 0x1e8c0318375149e))) (q (q (w 0xf3e42c87170eb6 0x1c0438e819f1175 0xf3c13b875b0eba 0x7d4122851f0746) (w 0xe7c1a582ff0452 0xc3430588d51102 0x14cc29785310a2a 0x8ec2948b890776)) (q (w 0xe7e2d4875a85ff 0x160a1e7c0931755 0x30c2bb81e10912 0x4ba244c5291712) (w 0x1cbc0cf860b907a 0x32407f80fd1686 0x18c24482c30772 0x16a438b875b0f46)))) (q (q (q (w 0x14bc29882a105fe 0x2e2406185770a66 0x163217fc23b0a52 0x19c42ac864d1552) (w 0x6c21683f30a3e 0x24cc57389b903c2 0x1b24325867f0d72 0xe8c2d786cd0d96)) (q (w 0x1efc3cd824704ee 0x148417f87550e1a 0x14cc29785310a2a 0x2e24061845f0776) (w 0x1e0211dc23b0a52 0x14bc2bb823b162a 0x30e06185291712 0x8a401582091781))) (q (q (w 0x1be211dc0c30542 0x91e3ac877f0ff6 0x147c0ac84ed14f9 0x7d416182450676) (w 0xa944a384a30476 0x145448780eb0542 0x18d43a8824682b3 0x1b1c56742478cda)) (q (w 0x1f6c3c087431076 0x1b342d787bf0eb6 0x1c32123cbbf048e 0x91c41f42a58b52) (w 0xc8c4da88d2848f 0xa8416c899b11be 0x26d411442ff8186 0x20c446f83b9860a)))))) (q (q (q (q (q (w 0x243c07580c30542 0xb2c4a043f38a2a 0x243c18281590186 0x762244c3f30a2a) (w 0x2b41d8841d166a 0x8dc121866f0162 0x1f448784890676 0xb2c2958265000a)) (q (w 0x24061851507e6 0x47c07582ff048e 0x14cc0ac8109022e 0x766298852d0a5e) (w 0x131c265850b079d 0x255423a84970a1e 0x764161851b03ea 0x14bc29682a1048e))) (q (q (w 0x1f408f810908b6 0x242998159022e 0x3ac17f80050a62 0x2efc0e0812c83b3) (w 0x19fc35c8bab11c6 0x1b2404986350c96 0x132c28586cd0d96 0x125c2d7850f098e)) (q (w 0x7d44aa858308ea 0xc3416181e10a36 0x14bc29682a103b2 0x1f408f810908b6) (w 0x242998159022e 0x3ac17f80050a62 0x5662de894081d7 0x82c29585bb1471)))) (q (q (q (w 0x9143378b77073a 0x14540fa82c30676 0x70607580c30542 0xa842d280c302b1) (w 0x18a416141d98a2a 0x149c105802b060a 0x3ac06181c103b2 0x70628a82a10b4a)) (q (w 0xae06185550055 0x70446f83b9057d 0x30c15085150b4a 0x76626985d68383) (w 0x1e82123c5a90e75 0x9963de8759159a 0x9dc182c5a90ea9 0x19b40c9837d04ca))) (q (q (w 0xe762d786cd0c6a 0x1c5437e818d1075 0x1b34336839d0e02 0xb0c18683290b5e) (w 0x16a43cd439d83c2 0xc1413b8ae70773 0x1b3431a864b04ca 0xa841ce82a50b5e)) (q (w 0xac29685330a62 0x271a132c247162a 0x64c0f082c3061a 0x1e042c187430222) (w 0x9943df87170eb6 0x14cc297852d0542 0x1914317803484cb 0x1cbc0cf892f0cce))))) (q (q (q (q (w 0x14842db82c30652 0x1e8c3ca82a10556 0x14cc3ad82770a62 0xe76296852f0fb6) (w 0xe743ef82bb1361 0x14543df87170f02 0xac07580c30a5e 0x1d5458087bc8577)) (q (w 0x17143c1439d8b52 0xed416b81fb073a 0xc342ac845907c6 0x104c01780510586) (w 0x1b34325853303ee 0x2ddc2d786c30fde 0x3ac15088f70742 0xec428a852d0382))) (q (q (w 0xed617f8b14873b 0x9921e7c1f51505 0x213416b88f7023a 0xec41e782a10416) (w 0x16321f1c2ff0a2a 0xfce380871504ee 0x16a4096819f0e4d 0x15c431a86b907e6)) (q (w 0x14ac1da86cd0d92 0x14408482cb0b5e 0xd94194802f073a 0xb0c2ac84130576) (w 0x7dc5bb892b04ca 0xac1f183a1065a 0x14cc15082ff0382 0xf3c07580c30a5a)))) (q (q (q (w 0x55a017c5150762 0x213416788f70572 0x250410582a10b7a 0x3fc07e83e50416) (w 0xf9c07580c3005e 0xbe28a83b1079e 0xd5c46981f5094d 0x15fc2dc800a82af)) (q (w 0xbc061820b0a56 0x25f20e0c5150542 0xcac0154265823a 0x2ddc1f682c30ad6) (w 0x7041f480ff03ee 0x3ac1508515005e 0x2c8c4c181568057 0x82c29582a105b2))) (q (q (w 0x26d2017c0c30a2a 0x1cc419188d3065e 0xbc2b780bd07d2 0x30c15082d905fe) (w 0x2f61058a6e805f 0x14b4075c5a90f79 0xb5c13188d481ff 0x7ec39382c30a56)) (q (w 0x154c499892f03c2 0x16a415087c10e1a 0x1b34325866d04ee 0x18c55941c18b5e) (w 0x47c131c70d0e76 0x18d42d481c10212 0x2c120e0c5af0d9a 0x14c428a81c1022e))))))) (q (q (q (q (q (q (w 0x70607f80c30a66 0xcb416e826507d1 0x7842a942658542 0x98a15cc2a10582) (w 0x2eaa131c10911ee 0x62437981030676 0xc3401480231076 0xfa40fb82c30a3e)) (q (w 0x1634214855904c6 0xb24295857114a2 0xa8428a82b90596 0xbc01580c30a62) (w 0x18d433682770b52 0x14bc366864b0bb2 0x1b2435c86cb0cfe 0x14cc07f852d0b5e))) (q (q (w 0xe1a081c1c104ca 0x235438c86fd0976 0xb5c0fd82091266 0xb0c18683750696) (w 0x1fbc13b82a10a2a 0x8440fd8b1684c7 0x84615081e103ea 0x8ee194833b0475)) (q (w 0x994081821104c5 0x1b0c336864b0382 0x3fc13b85af0d9a 0x40e2d485310f36) (w 0x70615088df0d81 0x14cc2d481030ea9 0x40c0158b5c8207 0x8460fd8a6e8207)))) (q (q (q (w 0x192c131c7391266 0x16bc49e86cd0326 0xae613b87990e16 0x16341ba8aab15f9) (w 0x14ac16b85710696 0x24cc49e81fb0326 0x192c33682770542 0x1ae4361881b0d9a)) (q (w 0xdd215dc5af0d92 0x15c41a5858d1556 0x82c164c52b05ae 0xaec38c89371672) (w 0x19b413b80c90542 0x1ae4361881b0d9a 0x1cda15dc5af0d92 0xd2c1bd819314de))) (q (q (w 0x3e41f4820b05ae 0x1c24497872301ce 0x1b3433682bb0f4a 0x32415082b90b5e) (w 0x39413242b984ee 0x145415c83048577 0x3fc01580c30a62 0x3fe08182bb0a66)) (q (w 0x42409580630f35 0xae62d786cd0c6a 0xc1406485a90e1a 0x14c408182bb01fe) (w 0xbc58a40ff8a66 0x3e41f440ff81fe 0x2c1413240f981ce 0x14bc19686b10207))))) (q (q (q (q (w 0x7d42cd8b708577 0x8ec0a782c3018e 0x21bc1a340c78542 0x53e3c087db0f62) (w 0x31c16181e10b05 0x14c4150814f0476 0x14cc15d87df0056 0x14b4017852f01fe)) (q (w 0xfa41058b16818f 0x53e15081f703ea 0xb0c186823b0ed1 0x14c415080c7029e) (w 0x14b43ed802b0f62 0x14bc07f85330576 0x160446a40c7805e 0xb2c186852b0ed2))) (q (q (w 0xa8428a888f0586 0x1ec429687db0186 0x14cc15d802f0056 0x31c298852f01fe) (w 0x1fdc5a183dc829f 0x4240a781e103ee 0x14b43ed8277018e 0x1c5c031802f0f02)) (q (w 0x1e8c299875b0576 0x31e298852f01fe 0x2bc2ac80290a3d 0x72c01e80430b1a) (w 0x14ac3e380f90ae2 0x10a421b81e10e5e 0x2b9c49786fb03f6 0x19ac2ec89331596)))) (q (q (q (w 0x18cc323867d0d72 0x1454084812b0c62 0x1d6c03187db04ee 0xb220a7c0c90f46) (w 0x1ae4335893303f6 0x18c4319881b0c8e 0x1f6c13b82a10c5a 0x2f407c41f78192)) (q (w 0x64c0cf87430e5e 0x3240a781f7025e 0xaec38b8063018e 0x1d6c3d187810fbe) (w 0xa8428a80ff0f62 0x14cc297852d0a62 0x2f6017802b0186 0x1efa061c0630c15))) (q (q (w 0x14bc063c7b10066 0x159207cc0bd0056 0x42415c812b0066 0x3fe2d786cd0c6a) (w 0x53e38580330e19 0x9dc573833f1181 0x34c3de879b0e4e 0x5c20fbc0c90066)) (q (w 0x1ea4090833f09a2 0x6b437887390e4a 0x176455a8189033e 0x1ebc3d3803500c6) (w 0x3240fb87870f32 0x18d415082ab01fe 0x1b2c33f86cd0c96 0x53c2d786c90d72)))))) (q (q (q (q (q (w 0x1d4c0198754806b 0xd658a803501ff 0x14b4298852104ca 0xbc01585330a5e) (w 0xd20b8c0f9017a 0x14c42908171022e 0xac299852f0a5a 0xd607c80bd005e)) (q (w 0x18c13b8ab504c5 0x5c63cc87af0f4e 0x64c49982110e75 0x1ef43cd80c304ee) (w 0x53c0b8803303ee 0x1b3432586350542 0x30e07f8b150b5e 0xd406180350205))) (q (q (w 0x14cc015802f01f2 0xae05e85310a5a 0xbe2e9850d0bad 0x11744d88b9d03b1) (w 0xac28a8aa50a66 0x124201ac5690b6a 0x2652017c02f03b2 0x26c428f84910812)) (q (w 0x14cc297802f173a 0x16d4015851506da 0x2d5c24840bd8ad2 0x14544d8852f0a4a) (w 0x16d414f802e8187 0xbc2998b9c805f 0xac1e580bd0186 0x176c2e9402f8ad2)))) (q (q (q (w 0x176c2e840bd8b6a 0x2f45ce851f0812 0x145401785330a56 0x15a42da820b0056) (w 0x140420a402f8016 0x29f4263851f074e 0xac08e8495092e 0x14c429785330016)) (q (w 0x13a405040bd8a2a 0x1054224807f009e 0x14c42978497098e 0xe9c105852b0b02) (w 0x14cc01585150a3e 0x1e0445287de809f 0x24a43c1407f8eda 0x20ea050c2af0d36))) (q (q (w 0x1d7c3b5874d0da2 0x19b430d80a10ede 0x1fc061c5af0d9a 0x4f416a834b06ba) (w 0x25a203fc20b0312 0x65c39e40f985c6 0x19437187790dea 0x40e1b782c70282)) (q (w 0x2843af86e90e3d 0x2c442d786cd0c36 0x40c16a84ef027e 0x28603f820b0186) (w 0x9dc21b81a709f1 0x1f6c3c0872f0f8e 0x177c050875b0f46 0x11a426a807f01f2))))) (q (q (q (q (w 0x15c400584a508da 0x286240820b0a56 0xa740328b110731 0x13c24080a1082a) (w 0x2e741d381f91292 0xac53e851f03c2 0x14c429785330016 0xbc05e820b0a2a)) (q (w 0x33c561404f87d2 0xabc528801701b2 0x210c3f786b90562 0x5e18c86650cd2) (w 0x22c09d87f30fe9 0x66c37d87170f8e 0x6243a189270326 0x19ec4b8823c8143))) (q (q (w 0x29343e386b70fe6 0x250458886fb10d6 0x28417e813f0276 0x62416b82d5054e) (w 0x5c32f837d0696 0x9dc18c88610e5e 0x15c400580310f02 0x14cc3ad87d70a56)) (q (w 0x1f6c28a85310f46 0x82c297876d0fbe 0xb8c24a40178056 0x1ec2050c35d05aa) (w 0x14bc29880a1002e 0x178c16a40178416 0x2c4452140c38416 0x293439386f3099e)))) (q (q (q (w 0x1ef43e08777134a 0x16a42788821101e 0x16bc36486b90d86 0x5c618c86c48207) (w 0x1bd45888a430e51 0x29340b884a50962 0x1b0c4d286c90d72 0x33c1a041718b5e)) (q (w 0x12c453d84650032 0x6640d85a9101e 0x5c43e284b10da9 0xfc401883190032) (w 0x1f2200cc5af0d86 0x1f743ae87a50882 0x1d34220876682e3 0x5c400c876b0ec2))) (q (q (w 0x662d786c90d72 0x136c30b8b9d0a3d 0x9a44d586eb0116 0x1de44d28abf0e42) (w 0x1d3c3bf87730f06 0x1ae408180190ebe 0x4ec2d786c30d92 0x15c4061813d027e)) (q (w 0x14c405084950a56 0x82c299852f0a2a 0x5c5ae802b07d2 0xbc00580bd009e) (w 0x16a43b2401787d2 0x16bc3668635170e 0x1fd40578b8f033a 0x125c22e846b0a0a)))))))))) (q (q (q (q (q (w 0x42408e803d0086 0xa9c47b889705ae 0x1014114884d02b2 0x5c523856d081e) (w 0x14bc29585310b02 0x82c01585150a66 0x5e1f4802f0016 0x227c00cc5250bc9)) (q (w 0x13e1ae85f50087 0x23c0b985110829 0x5742b683df139e 0x2054153884d08ea) (w 0xbf402682d510ba 0x125453e84c70a66 0x12c027802b0a2a 0x14bc105800b0796))) (q (q (w 0x125a027c3e9002e 0x5c1e5804f0a5e 0x205c1cc404f87d2 0x1204243815b00fe) (w 0x135448b8b6a80ff 0x8d4112856d00fe 0xac0f083a703f2 0x1041e5802f0016)) (q (w 0xfa400b80470096 0x1fe027848114fa 0xfbc44f82e30fb1 0x147c2b68525109a) (w 0x29f4243848100fe 0xbc005820b0a2a 0x13c1f480170096 0x1f7c430872e80ff)))) (q (q (q (w 0x1dda050c7b10eda 0x1ef43aa87c11442 0x2f6366866d0b52 0x1bea061c8210ed9) (w 0xf641d18061068a 0x3240678ac307a6 0x19ec15782b103ca 0x199433388430fde)) (q (w 0x1f7c3c083190fae 0x227c28185e48207 0x1bec0cb88a6827b 0x16ba09fc7810e86) (w 0x71c08140bd817a 0x9dc430865f0e5e 0x1e8c3ed87df0f02 0x49405e87b10eb6))) (q (q (w 0xd7401584910186 0x1244292813d0696 0x2c105803100fe 0x12c1e583bb005e) (w 0xfa400b804f0a5e 0x2b2408340178a66 0x2bc0458413081a 0x142428384ff0286)) (q (w 0xa40b580ae805f 0x15a44d881b90a3e 0x204017860509de 0x168c153822904ce) (w 0x213444f82d70bca 0x2c015851503f2 0x11c02083cb002e 0x12c52e85330a5e))))) (q (w 0xa629283e90416 0x31c58a898b1389 0x41c05881430312 0x14741cd830d046e) (w 0x1004204840d01fe 0xbe2b682230762 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,657604719426961424),(11,72544072554543833899221124),(12,1153058959064096958),(15,16980385985),(18,66800826099900788803485832),(20,4868350299068608871300896176357508),(21,1892533),(23,852711169838712759259501688767422431072646510556791450942121136160900),(25,16979255381),(26,76473081468284779768201348),(33,9445773406667372019862),(38,109413756452999),(42,391853301903335431),(46,15100198942),(54,8301940157860208124039),(58,534852666298923245296348700805),(64,1080969475564830864),(65,589413590835612635616317265528719797256196),(66,9887945740058838016004),(70,557134981030346132099586736261),(72,108313439240333),(76,62870636594538024132509831),(80,9298276022417515315320),(93,1878015339741216787),(94,76171181937660514143813685),(97,16644472884),(98,15089945617330784911409),(99,139104865648760),(107,10330559509787811454981),(111,20771337599837721755763337266649415684),(112,1013357197373186073),(117,16107118704),(124,869298093987987609),(127,139102449369128),(129,1081871539261679900152375560032308322626223626404622770549801774940166),(137,76473081297118850762317849),(138,9150301217023463555192),(147,102768029589006031191187476),(148,29319661219429147404869652),(159,5030512998438582928701604506279956),(167,139102449238040),(169,41210530509533317509903960959219826808),(171,106115691356334),(186,7564052382712138514580),(191,139104126632022),(194,53198639737304833378582664),(222,725163659088871452),(224,101167217688724),(236,9335178530960543686844),(238,9150539922647188176917),(239,262470492369517729969126883367),(243,11364509433485181943848),(244,136901815607429),(248,1139530566720929996),(249,828761848849604741),(255,1459212463857246212),(268,126455716831369),(271,8892344074404938391697),(272,3910993502291873857566),(276,12483674284),(277,1387137825576951828),(278,116010825990183),(281,1585320401255964704),(284,9445755388969925075104),(286,68312426258419626032734356),(288,139101174431904),(291,10604191774),(294,6003845802397697481859374094794756),(299,9335065932172424052893),(302,9445602261634188107936),(311,94569342640278),(317,11806425149670160539665),(319,6678482549341814923397),(321,9445818439364708130973),(322,72845455265533977341075596),(326,16174817457),(334,1080987069898621072),(335,139104932700348),(338,10201538584),(347,16644964464),(350,702645111263600673),(371,123708749578264),(372,92914571714612),(374,1013416031178530976),(376,1121520015226871961),(378,1153058408301502617),(384,1153048511153373344),(387,124258908332187),(388,1116992223659065464),(394,96725429056282854917668884),(403,9445872482560236576913),(406,12147957893),(408,117110941851805),(414,65287897906426778783719557),(417,864795044384989340),(424,29319402933491865948987414),(425,1126006022332702874),(426,9445602261633114284177),(427,12953575596),(431,977347095474798616),(432,9445602261634255134873),(434,12819202207),(436,815247201609703581),(440,9335169515514951745656),(447,132506654875825),(448,16644735060),(459,57732369391879528892334088),(460,15034065054),(461,9335178522161833042077),(463,136350716846120),(464,116008275722372),(466,262470492369558262365773406226),(467,98967322140813),(468,94569342689433),(469,12027736550504854511622),(470,13023730101353877544982),(476,13422764104),(483,1085491218207932573),(484,33551602663459632861003820),(495,810733705035423879),(496,15053020595190753755202),(500,9798992004),(506,193520556679200),(507,1711436583582441549),(527,4482939943200919493154118489407621),(528,1387177408263856153),(529,33853944816841031409844268),(531,544988887400448032),(536,12987070831176427577376),(538,12987016787981436035104),(543,51177813418727112107920468846462517254),(554,1153048511153373359),(555,7564052382712339865754),(558,119860996235410),(561,4543784698247120965586081079279684),(569,972894631259168916),(577,139102986444988),(581,1008893737839919200),(583,1121506821087363225),(588,235851418918938),(590,995397782834733202),(591,136353669636180),(592,1153027618821636253),(598,1445724206372921404),(599,102265185853586),(604,1711436585461522509),(622,140754468593854),(623,5111763974927156791759565879345288),(636,34156213124709237045723168),(651,9445872497405791477908),(652,1153060609539375285),(654,139104060407996),(668,9150598490336890331256),(683,16845750444),(687,1639371844329504812),(688,1085491218207711385),(691,4169459609949052469280),(695,12953493654),(698,13577312601638340788271),(701,1153027618821611673),(707,1080995317645164718),(709,4169459615997507534880),(714,15680241429890661425200),(715,9445818463005818880175),(719,1022438075987951764),(729,1387177408263987241),(737,84627943648308485461057558),(740,563003285439774740),(741,14020088505352482988085),(742,12148007065),(743,74959046177398833338679416),(748,61151141169391593414429231465720258577),(752,124258908364978),(765,1139548160853287132),(766,16711950489),(767,136905372737689),(771,1585335794820947993),(772,12953493639),(774,1787965337157812228),(775,563000535318700052),(776,2150098845719631791801134525636612),(777,1823994134176776196),(778,2150158270771006118226982751887364),(780,229252201357332),(781,3547445),(782,3210048738393241862152),(784,3481873),(785,3547409),(786,14942340130748496445506),(787,76472675441731484377055377),(794,3547417),(795,99517144965255),(796,3252517),(797,15436775508),(798,11363487112520941248532),(799,34155733401262084791279648),(800,84122774044758),(801,584376010969011970168549965992),(802,3449129),(803,3481897),(805,3547433),(807,1783483730447679532),(808,544997683828957216),(809,1139537711398584407),(810,1842030525603495980),(811,112163072237632),(812,53199193175658590463164552),(813,4612122914324849532953),(814,16711843924),(815,11806479192865823432752),(816,15975119076206586167301),(817,80273342496854),(822,3547457),(825,11990861078954968186946),(828,12654975394653858742280),(829,3449161),(830,3481929),(831,3514697),(833,32039854985043498058162180),(834,1585320400517603345),(835,684627416702812184),(836,1008886589873487968),(837,75567051285453398135521447),(838,3449173),(839,828761847910023316),(841,29319661214948090383171606),(843,7674732831760427630725),(844,940899719710343969995888762940),(850,860287045972762772),(851,1117012568181407864),(853,117108659953811),(855,108312164229252),(856,1116976830361927800),(857,76473745578096880843759768),(858,140754468593857),(860,3481969),(861,15101165703),(871,544971293200973856),(874,229256563753020),(875,2398346974700163596320),(879,3514721),(883,756683909819277361),(886,136904298733721),(887,106114886017169),(897,13577871053489693007913),(899,455615738149967364520397602951),(905,1121519467081924760),(922,711649014467035166),(931,123160135057566),(932,72846082459332233862955144),(933,950360688592978068),(945,34155954870289455863037974),(952,12101573072442572177416),(958,72845418376549429549342860),(964,77378373754333815016521885),(966,106115355779217),(967,123314603042287727034376258),(969,8301958157414907936913),(971,1116972980930379896),(982,981901280825409620),(989,711652314142908550),(998,7748348669620493910163),(1002,1657456611449118793),(1008,9445602261634255134865),(1009,104465954152598),(1010,6936804533563372576901),(1011,8302025743848535761056),(1012,1387155418501259289),(1013,3383639),(1014,180875501813782),(1015,3416445),(1016,37783101264009320020279328),(1018,544759509646406076895413289100),(1019,14508622630536774728990728),(1020,140754468831452),(1022,1540278906014392345),(1023,833250051756654632),(1024,139104932954332),(1025,9150310206077084893214),(1026,136901613502528),(1027,139104932823228),(1028,1080995317645164711),(1029,1153060608667254963),(1030,139103724863681),(1031,977365238222078024),(1032,141295566651456),(1033,1153058959735447742),(1034,101166211129494),(1036,101167016435862),(1037,3416405),(1038,436899747094724628),(1039,2892097),(1040,12080586804),(1041,279803768023161519357078741012),(1042,19647332235247981995261972),(1043,140754468831420),(1044,34155733401248888772567060),(1045,689132662241525788),(1046,309519165997544756919495245870),(1047,262470492037476332793191841836),(1049,9335174029561080299694),(1050,8892199939422968602777),(1051,2531449),(1052,279803768724151291762180300820),(1053,11806425149670160670752),(1055,16644243480),(1056,105015844151461),(1057,3416373),(1058,139101174235289),(1059,977365239832690760),(1060,29319845709414272392757277),(1061,4464548950739855573023),(1062,1564844),(1063,3023129),(1064,990909029164671124),(1065,725163659089330240),(1066,1153060607593136285),(1067,1153060607593250925),(1069,68010047306115776165101704),(1071,139103322153148),(1072,68725181423645),(1073,563003283292266521),(1074,1711436584387575837),(1075,176475643224084),(1076,136901614051380),(1077,11806353092076122742801),(1078,65289410679057909577621637),(1080,13423403142),(1081,711652310518341665),(1082,4462669911486872350414054800654482),(1083,3579082725450735714312),(1084,29319845686892427106058248),(1085,3579028678406714949640),(1086,136354877866071),(1087,262470492258846274375257702404),(1089,1661854653530554376),(1090,959382182504931349),(1091,14020543417298191360060),(1092,563003285909930044),(1093,4612122918174146920480),(1094,9150454357554480742416),(1096,62871706505693199774892168),(1097,139100905914525),(1098,436899747094331412),(1099,137454121795771),(1100,12986944727638283100177),(1101,9187334316209507565592),(1103,138001461330070),(1104,3579082717203660242976),(1105,436895896656142365),(1108,12987016787981905764384),(1109,563003285909766176),(1110,176480005619772),(1111,4612172442924828983328),(1112,1697925786579247149),(1113,31133418915280303409061913),(1114,544953148775759880),(1115,9445602261633181393041),(1116,1585329197751197713),(1118,68009641311112967805321352),(1119,1711436584052170821),(1121,103366442524836),(1122,1950085029682266120),(1123,99136086609449551411879953),(1124,99136086609449551411879961),(1125,544751954487231792268566470796),(1126,136901345706132),(1127,229254349103124),(1128,77380587624847383616520312),(1130,103915996954781),(1131,1153060609002889409),(1132,34156139337732942207516704),(1133,1391626030229389320),(1134,14647097636781151133702),(1135,828761849185280148),(1136,24181209932196912868540424),(1137,61151141169391593414573376895668322328),(1138,66497856775238581711151237),(1139,136901815607460),(1140,756683907134595081),(1141,136901949825174),(1142,10330505466592283009046),(1143,2433305),(1144,3394583733124747935764),(1145,19647258394216945212899348),(1146,19647332181193240051105812),(1147,1040435979473903751),(1148,176477790969876),(1149,27808430090397065503047700),(1150,140754468847806),(1151,279794096136858633875023380488),(1152,10330415394599735599109),(1153,62870636653085369849487502),(1154,2213847997219260776468),(1155,106390084321065883868069917),(1156,5755947154282887159833),(1157,990910679572709509),(1158,77380587624851782132809848),(1159,137454121820307),(1160,1585388571379499040),(1161,12101424440460393652249),(1162,7969862722541807911048),(1163,39881383643390443131807643919503704200),(1164,240188175608732311526922518545),(1166,5111711971772587458231506138464396),(1167,4868332964281059952614886513688712),(1168,126458870366295),(1169,4612122918172804505629),(1170,29319845686888028388589600),(1171,11806208974137992667153),(1173,828761849185075333),(1174,10920981420936486068232),(1176,22064667280066536146149396),(1177,10920801280799883444249),(1178,77378373754333815486283921),(1179,1531292598487195668),(1180,9445602263833815285905),(1181,12101573059248230899720),(1182,4464440851152645595156),(1183,86871620378757),(1184,8523413684433733386406),(1185,5192915901097140794543243806376080),(1186,106115557081245),(1188,124257968726189),(1189,8486452634594114191494),(1190,7969822193993922060423),(1191,851249055560073248),(1192,36573585040478146920652820),(1193,69520245219349387025907865),(1194,972894631594598548),(1195,1071983720074371111),(1196,1711436583985127484),(1197,7969822190145161576581),(1198,972894630654935133),(1199,11843318662559812943920),(1200,1085491218207908000),(1201,62870046294216368882516103),(1202,75564874335441879278280861),(1203,106115221569702),(1205,1040437629144105110),(1206,1080973869248733255),(1207,12101951365465422241817),(1209,123708011421849),(1210,1121476580557750359),(1211,1585335794821406800),(1212,136904298897592),(1213,9445602261634389500064),(1215,16912449657),(1216,77380144655278989489971345),(1217,131403989008559),(1218,1000352269977598010409617891360),(1219,101167217893526),(1220,66498779238544706290983045),(1221,1080943079768596521),(1222,15975173135897138167840),(1223,9445602261634188050582),(1224,101167217868950),(1227,6678514081137014407303),(1228,136904298922177),(1229,106115490029716),(1230,136899398918168),(1231,954848893111279751),(1232,136901949825159),(1233,139101174472878),(1235,1711436584052072507),(1236,16644882519),(1238,9187451414198470516884),(1239,9298059818841827450941),(1241,136904298922165),(1243,1153060609605869661),(1245,12101501004952929615880),(1246,139104395894941),(1247,11806479192865621934111),(1248,1139537714418983069),(1250,544971293066657824),(1252,14905446628855839596585),(1253,119860593524822),(1254,3579028678406580731912),(1256,9297861628023569612832),(1257,3579082717203525926944),(1258,139104932954300),(1259,29319402933491865881878550),(1260,1585335794821406752),(1261,1585335794821242909),(1262,116011228922022),(1263,102815881281686),(1264,66498484090639526938181777),(1265,139104395894989),(1266,8523260540053888049188),(1267,53198639737299335484866695),(1268,1585320400450560032),(1269,1711436585125814325),(1270,13423403159),(1271,1585329197751697481),(1272,16980238529),(1273,1585320400047513617),(1274,689131017068421206),(1275,26297272793355832021737497),(1276,37783101264017566357487648),(1277,136903694753976),(1278,7969822200040766210183),(1279,136354475016279),(1280,62870046294220767264604295),(1281,139104194404542),(1282,65288783476248604302254213),(1283,111225344855148633401073705),(1284,7969822190145161560199),(1285,8486403073003550941265),(1286,55616491367525793297211525),(1287,52896666541324006669254792),(1288,959367887847833733),(1289,9150485859658302169097),(1290,1540287703248609302),(1291,8486358059002610696360),(1292,89467521242975366117883912),(1293,828761849185149061),(1294,139102516682909),(1295,77380587377136758519431341),(1297,101167217877149),(1298,137454457340082),(1299,990910679573217413),(1300,12986944727638283100185),(1301,67),(1302,8117540287063193264261),(1303,1387155418836803613),(1304,1040455772629680294),(1305,869295894830612630),(1306,139102986444957),(1307,9335178530960543547549),(1309,15975389310328519335968),(1310,1013428677710028948),(1311,10330505459994743455761),(1312,169334790389813),(1314,990910679572709523),(1315,138554573168781),(1316,8486204919017993150497),(1317,9445872495206566863053),(1319,2695489),(1321,72845344589573134576918664),(1322,11806353092076257116189),(1323,16980517084),(1324,139104932790456),(1325,1153058408100200601),(1326,106114013405334),(1327,10920801290145732263953),(1328,139104060448988),(1329,139104060448981),(1330,8855301950424768430248),(1331,7859141737249454194841),(1332,1387190607235522613),(1333,1139547609218089113),(1334,13577312604387119996969),(1335,97867676246166),(1336,995412629462950021),(1337,138553901154391),(1338,116009618104470),(1339,96718677692073663508422681),(1340,1121513417351659677),(1341,1878069770600489028),(1342,119861063303365),(1343,140754468847788),(1344,4464548950739721199633),(1346,131957436235919),(1347,9445863475360981967008),(1348,1135012671898681519),(1349,68725986828317),(1350,1040435979876483207),(1351,544953148775776276),(1352,139104396042430),(1353,7464798320405253631385951361572881),(1354,72846082639509208333557920),(1355,1531292599292960788),(1356,104466155503782),(1357,1130524467044843668),(1358,9445746396616225054880),(1359,6936696433976968110220),(1360,16980492481),(1361,1139547609419489433),(1363,229256563695693),(1365,12544348980005004877844),(1366,1657386790648406055),(1367,127006546501801),(1368,5132036479801457706109681142038680),(1371,17614238560735380151456110419145769004),(1372,66498779337617298539855896),(1373,9150292209824074612856),(1374,1121515609998917656),(1375,13577312605487772540976),(1376,32040297616812779986280454),(1378,8744747577974843482260),(1379,99517547618454),(1384,7969822190145161552008),(1385,11806479192864883712017),(1386,1531292599292960836),(1387,6641530511650326749316),(1388,1126036812013772990),(1389,12101528030949210136644),(1390,8080646798916378140820),(1391,6789122482486937550984),(1392,15089914069593136472110),(1393,11806353092076257017881),(1394,1711436585126027349),(1395,10920801280799883427865),(1396,140754200207513),(1397,169337474686996),(1398,11806425149670295044137),(1399,10920711204958843764741),(1400,1711436585125765173),(1401,104465752727702),(1402,8117540287059971874949),(1403,990910679572783237),(1404,9187437903399185727636),(1405,5192915901098505925667241630073016),(1407,16711876801),(1409,13577312604387119996945),(1411,126456722808896),(1412,1711436585125814331),(1413,106114818711702),(1414,563003285440167996),(1415,99516943638678),(1417,7969862722541807911060),(1418,12885893184),(1420,1387177408666705956),(1421,14610298723676822274079),(1422,855785095411523719),(1423,815237304728928284),(1424,106115691421877),(1426,12080578612),(1427,4464621008333759127584),(1428,55616491349509745386070151),(1429,1013416031379857565),(1430,53199193144132843315757192),(1431,1463706163987136516),(1432,123708011520157),(1433,544758907138968232785326702724),(1435,126454441107486),(1436,6678405983748827086872),(1437,77378373754329416970010781),(1438,13577880060688477986833),(1439,72845455346594921403482248),(1440,99143871076905710380458054),(1441,1116980128896811128),(1442,1153060607928680605),(1444,1153060609606779071),(1445,15089733919008555704326),(1446,57128534180344007165771912),(1447,12987016787980630630431),(1448,9334863232799689334808),(1449,66196547657539709675143308),(1450,99143871076901861686575108),(1452,58337681405931764137042065),(1453,6789217066326187810969),(1454,14228070484),(1455,126457259679816),(1456,1157562008867749952),(1457,1013431426018943123),(1458,1657386792527716400),(1459,136353133355128),(1460,8043730788922128744582),(1462,136354543009912),(1463,9187559513783263952992),(1465,136350784225367),(1466,1384535),(1468,896317492863058052),(1469,34154847921514998585786385),(1470,136354542321694),(1471,4888605473991654558326919414390929),(1472,9150233644879191466009),(1473,8301958157964865118341),(1474,10330568530181138620436),(1477,702645110525304853),(1480,136350113136736),(1481,126458937524254),(1482,4178612185840249384178319526789254),(1483,633894820470041541673427026088),(1484,12101501001654058950673),(1485,16980123839),(1486,851279296895164548),(1487,20106723535092572098767907680126304260),(1488,15436030038),(1489,139103724642493),(1490,14647012049144898576388),(1491,9150296695277598482455),(1492,9445872508401847091374),(1494,1040432680536367254),(1495,126454038454296),(1496,911158024868833601791323349031),(1497,16644644951),(1498,136902620143688),(1499,16710819912),(1500,711647910324084761),(1501,131956831289431),(1502,136905304703063),(1503,864777999537676313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613620,get4 s2613620 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613620 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf427b83170379 0x1b2c0c4866d0dbe 0x262c2d781430d9a 0x100c58a81070162) (w 0x3fc06384a509b2 0xe9c0ec85d70186 0xbc28f8949173a 0x14542f584ef02f2)) (q (w 0x11c02080170056 0x15b452e852f0a66 0x227c2f2800b0052 0x14941f4804b0416) (w 0x13e41b82b0805f 0x1d0c37d8103124d 0x1d6c3d187db0f02 0x115c186804f0f62))) (q (q (w 0x10340618107015e 0x50c06486430762 0x142428384ff02ba 0x1794017860509d2) (w 0xc40158515113e 0x11c02083bb002e 0xf2c2978533024a 0x1494105804b14ba)) (q (w 0x2c014856d044a 0x204124402f87d2 0x51c08381c302ce 0xfa402580410292) (w 0x13c16385e0809f 0x146c1d8840d08ba 0x2974299802b0a2a 0x15b41f4820b0096)))) (q (q (q (w 0xf6403086fa809f 0x133c20a84290892 0x1fc5a787c680ff 0x19ac047867b0dbe) (w 0x218432f872f0cce 0x1f7c3c0874304ee 0x1ec43ad87a30fb6 0x1b5203fc0c3017a)) (q (w 0x209433280c912ba 0x9dc07fc3190cbe 0x1d6c3ed87df0f02 0x3fc4bf41038eda) (w 0x216c396413d84ee 0x212c36787c5031a 0x4f43ee87410632 0x100c09b8476827b))) (q (q (w 0x3fa09bc0b1015a 0x4f43ac875d0dce 0x40c09b8821162a 0x147c4a481e1074e) (w 0x145401a8b7900fe 0x11c02083bb0056 0x29741e5852f0a66 0x15b41f4820b0096)) (q (w 0x100c05881da806b 0x3fe23780f1098e 0x71c0b4829d0c85 0xe9c07f81070386) (w 0x147c4a48149028e 0x13c01a85a3058e 0x15b4017834b06de 0x14542998a5d0052))))) (q (q (q (q (w 0x5c005820b0056 0x11c02580410796 0x27943de402987d2 0x1fc28f865303c2) (w 0x14bc1a5884d0ada 0xac28a82d5102a 0x12c1e583bb0416 0xd629782fc805f)) (q (w 0xd2017c02b005e 0x77409f404f8056 0x30c2f5807f817a 0x3fc405807e81ff) (w 0x204124830d09de 0x2f4050407f8186 0x2c453285d702ea 0x574061851b00fe))) (q (q (w 0xa9c1a5836d109a 0xb5440a852f0b3a 0x1024206804f009a 0x82c01784010816) (w 0x11c02580410016 0xa4015810507d2 0x6fc0ea84ee805f 0x2b420380b4809b)) (q (w 0x190a026c78d009a 0x1044209840d080e 0x17941c48266809f 0xd74021407f8b02) (w 0x10e1f4804b0416 0x5dc05085a908c5 0x10c1c585f5070a 0x41440686430746)))) (q (q (q (w 0xac02783cb05ca 0x1fc114856d0a2a 0xa9c023889f05aa 0x12c105835d05ae) (w 0x3645ae404387d2 0x19fc35c82b311c6 0x1b2c364864b0c36 0x13e06185af0d9a)) (q (w 0x1f1c37d81ab1051 0x1e8c3ed81dd0e2e 0x179427f804f0eb6 0x102428f852503c2) (w 0x17d400c404f8a2a 0x15b40278043053a 0xb94026807f0452 0x227c16b82d5054e))) (q (q (w 0x82c015802f06ba 0x12c02083cb0016 0x6601483e9008e 0x11cc23784d507bd) (w 0xd7401a402f8b46 0x29f401782d716f2 0x2c105802b0032 0xa41f4804b002e)) (q (w 0xf3451840178a66 0xe7c3aa40198416 0xd613a8ad28053 0x2ada020c1191651) (w 0xfd427b84fb0952 0x11e08d89148087 0x55a026c1c311c9 0x6ec023404f86b2)))))) (q (q (q (q (q (w 0x1fe2f688d6808f 0x1462040c4d104ad 0x1404640a18bce 0x2f61de8692811b) (w 0x4a207fc1c91195 0x6bc48c4103832a 0x41e0318b9e820b 0x28a08cc20f0bb1)) (q (w 0x4a605b80af04b2 0x4de5238ac51239 0x2a62048c0911239 0x1c1f4413d909a) (w 0x51e2d487de827f 0x28da0abc0e91489 0x14bc3e941599126 0x25ec106896682b7))) (q (q (w 0x56a0aec11d0602 0x29cc3e0415b8b56 0x2cbc5aa41698a5e 0x51e0b4814682d7) (w 0x8dc4a18a870535 0x5c61ae83950722 0x1f020bac3bb1461 0x1674345419d828e)) (q (w 0x6f61ae8b0b14ba 0xe540b886ef02b9 0x14bc57f81bd0266 0x4ce2f8835d0a8a) (w 0x1eda0aec337143d 0x1b7c27941bd8056 0x44447f41d98d96 0x7762d68b2483b7)))) (q (q (q (w 0x11da0fbc3bd1375 0x90c43a42118766 0x11dc3fa8091044a 0x8ee4c18a168123) (w 0x926088843b11c1 0x69c18e84b71249 0x10ac1de887a84af 0x30e0ee80c284b3)) (q (w 0x77621b84b71451 0x98e1148557112d 0x5c2132c0ed0679 0x17d45958267916e) (w 0xcb432087e28537 0x1efc2d381bc853b 0xabe27289ca837b 0x16d42fd84bd099a))) (q (q (w 0x12f426689ca8573 0xb0e19980c28577 0xaba163c3f9117d 0xb740e042af89c2) (w 0x251407f8b2c8593 0x58400a808485ff 0xac06140158462 0x21626382108057)) (q (w 0x8c615082dd14cd 0x88c11387e10691 0x2e5c50b82551406 0x8ee1ae82cf0476) (w 0x24c01e84510161 0xb5449f81230732 0x1f841118261037e 0x10945428587072a))))) (q (q (q (q (w 0xaa41538ad90f1a 0x17c41ae823b0b3a 0xf5c3b8896c8127 0x59c33e84750746) (w 0x124c3a381d70c62 0xb540848181025a 0x10942c38afb04c2 0x16742d18ad913f6)) (q (w 0xf442f8835d024a 0x2c60c4852109e2 0x1d543de892d0de5 0x4b431885ab0c8e) (w 0xb3c16881fb0212 0x23a40b881890162 0xd7409285210126 0x24e27883d10be2))) (q (q (w 0x2c62a1853d0f41 0x59e07d80e907d1 0xfa20c0c3130561 0x2c415b41d78552) (w 0x75e0eb82d08163 0x30a11dc7e30185 0x45c1f442b785b2 0xc162d48ba085b3)) (q (w 0xb52191c5a90e4d 0x1eda194c03f007a 0x169c29a832b8b52 0x30a058c3b90162) (w 0x12dc39243318662 0x16a43da43338962 0xcf64af837c866f 0x1752187c30f0fd1)))) (q (q (q (w 0x1b7c19e830d1222 0x17219ec58f0d7a 0x75a19fc83b0326 0x112428941d78d5e) (w 0xbac17287048683 0xd1e18d8654868b 0xa6a0edc19303b5 0x11fc4cc429b839a)) (q (w 0x1c9401987268693 0x9c4135804286b3 0x10e0cd89bf06fa 0x275a0aec35d02b9) (w 0x17c413343758222 0x45c03783e884cf 0x2be41c2c14b1412 0xe1e07884870386))) (q (q (w 0x2c720a2c3850289 0x12740b6435b86b6 0x131426c87ac870b 0xe2e1fb882e8713) (w 0x1e0038a710421 0x7c2108c4a91111 0x24d20f8c4cd0992 0x2b721cec9391642)) (q (w 0x6e4500439f88b2 0x9dc21b82568373 0x1ddc18e8726874f 0x4fe005813e863b) (w 0xece2678b63097e 0xd02006c00d027d 0x1fb40fb413f8396 0x2c5b441f7877a))))))) (q (q (q (q (q (q (w 0x175424d800c8683 0xa7e2da85e7053e 0x20041dac569055d 0x131426c800c8773) (w 0x1304269800c877b 0xf3632d87a68797 0xf3e06888db0841 0x2a741e9c4e10019)) (q (w 0x11241e943d7827e 0x24121eec1d50a26 0x132c0ab43e38316 0xcc49b814687cb) (w 0xfbe267813e87db 0xfce0d9811b1419 0x27c53283b302ed 0x8c34b80b7013a))) (q (q (w 0xb604381b3005a 0x14bc3ab85ab0ea9 0xfd62ad8b408767 0x30a014c3b30051) (w 0xec423b40fd81fa 0x3bc06143b389aa 0xfde47580c281df 0x11c423b851b0e95)) (q (w 0x100e17589fc87f3 0x30a202c4a91155 0x3d404241e983d2 0xbbc06140858902) (w 0xb1c21983da85df 0xcee19d80c2858f 0x30a0f5c1eb0185 0x7cc06142c18582)))) (q (q (q (w 0xafe15f80c283e7 0x30a16fc2df0185 0x3dc061432f865e 0xb1616280c281ef) (w 0x4021edc7e50185 0x39c06141018556 0x39607280c281cf 0x30a079c0f30185)) (q (w 0x7bc06142f385e6 0xb6e16d80c283df 0x30a16ec2dd0185 0xa8c06142a18542) (w 0x7d60fa80c28547 0x7e217ec2ab05f9 0x230c06141f98556 0x102e47380c28813))) (q (q (w 0x30a206c68f0185 0x2334061440f91aa 0x10762b780c28823 0x30a212c5cd0185) (w 0x2644061442b91be 0x11064c380c28867 0x30a22bc92b0185 0x266c061445d926a)) (q (w 0x11b64d080c288c7 0x30a244ca230185 0x299c06144a39436 0x13061558a88894f) (w 0x30a262ca790185 0x2b1c06144cd940a 0xcb619680c289b3 0x30a1a1c2ab0685))))) (q (q (q (q (w 0x2c3c06144db95e6 0x13fe55780c289df 0x30a281cb390185 0xbb4061436986d2) (w 0x14264b080c285db 0x30a285c6a50185 0x2d6c061450d963e 0xc2618480c28a1f)) (q (w 0x2ac2089c2ab0225 0xaac5a845118556 0x9fe13f80c28a33 0x194a050c0a10185) (w 0xaac56b451b8556 0x149e155891c8a4b 0x30a294c6370185 0x18240614553932e))) (q (q (w 0x156e4d980c28aab 0xba027c04f0185 0x704061402f8556 0xf7e15583de8383) (w 0x4da2b2ca110185 0xbc406141378556 0x246155809085e3 0x30a14ec29d0185)) (q (w 0x6f406142318462 0xb2616480c2837b 0x30a049c2ab0125 0xe7406142ab85ea) (w 0x30e1fc80c285eb 0x1eaa009c01308cd 0x2c4a1cec7b10a5e 0x1b4320866301c6)))) (q (q (q (w 0x1072036c1d310da 0x62443088f10212 0x12ec0e9870d01a6 0x7c0ce81cd0646) (w 0x13fc18240d38f4e 0xbb606982ec87f3 0x186227fc98f0f11 0x1c322b7c6c301ba)) (q (w 0x85a2bbc32312e6 0xe4c3aa826903ca 0x34c2fa835d1662 0x7c0ce88610646) (w 0x4c2b7830d0c96 0x1b3406e86c31036 0x85e2d780138f4e 0xf2434182511265))) (q (q (w 0x9a42c685930832 0xc4c25585c10726 0x2a9c2328467061a 0x36440d85a70562) (w 0x1b0c10b80d30f72 0x1ae4366861b0c96 0xd742fa85af0d92 0x21841918b310eaa)) (q (w 0x85e00f819d0f4e 0x125426784470fcd 0x2c427283d11396 0x16b427082170f7a) (w 0x1e9c430832301a6 0x85e092801f033a 0x6444e584e30e75 0x144c54e86f3088e)))))) (q (q (q (q (q (w 0x20a10fc603043e 0x157418f81e30456 0x2e940c882170c3e 0x1d5439d893d0b86) (w 0xc8c598801309d2 0x18d43c5886101b2 0x1fbc25c86cd0c36 0x16bc361801f033a)) (q (w 0x11740b840138f4e 0x15da041c35d056e 0x17d404188610026 0x34c00f819d0f4e) (w 0x255c1ec40138b12 0x83c009422b842a 0x4c17687548027 0x2184598832285db))) (q (q (w 0x1e9c009875505da 0x1b2009c01f033a 0x78c15a406d901e 0x186c3f487a683c7) (w 0x85a176c5af0d9a 0x7c0ce82ed063e 0x1c34171806c842f 0x13c44308323042e)) (q (w 0x1e6c00f819d0f4e 0x47c33140138026 0x17d4041406d8242 0x34c2c4801307f2) (w 0x139426789ca8027 0x36445a821f09c2 0x1c3424a875500c6 0x218419185610942)))) (q (q (q (w 0x2c4301850907a2 0x67406980130f7a 0x4e2d687a7003e 0x6443798aeb1301) (w 0xe0c2cb4083927a 0xa341c940d3928a 0x34a10bc41301a6 0x32410b81770ac6)) (q (w 0x111c274873b0106 0xd7427084e51396 0x158438680130996 0x180c0e684a10eaa) (w 0xf1c2d786cd0c36 0x1c32041c7bd0162 0x62c49e40d38842 0x1f040698726842f))) (q (q (w 0x120454a40d3803e 0x186c15780d303a6 0x1ef404185af0d9a 0x42450c40838026) (w 0xb0451f835703c2 0x32431a864b0856 0xa842d7893d0d9a 0x1d5202fc05f056e)) (q (w 0x1c34379805f0a82 0x1c9c0c481d303aa 0x2c404183310a12 0x3202fc7bd0026) (w 0x147a041c4c309aa 0x20e43cd40b18b3e 0x2e6c26e829e81a7 0xdcc402421f8bf2))))) (q (q (q (q (w 0x19041378170851b 0x34263808507ba 0xe441ca84e1046e 0xb8c1ae85f509ca) (w 0x4c02f85890902 0x5c63da837310a6 0x1ed40b886ed0f7d 0xe7401987b682e3)) (q (w 0xa7e433883a84df 0x2db215bc6230151 0xd1a160c7e7080e 0x3d448542ed8622) (w 0x3cc17982c481eb 0x51e0198146858b 0xbd2179c3230e5d 0x187c00a42f585de))) (q (q (w 0x2364055860d0422 0x66413c83c3074a 0x52c37d8051118e 0x1c5c0e282e3028a) (w 0x3740678ad50e5e 0x206c33d88a301b2 0x1a84064802b0c46 0x20743e886a90d3e)) (q (w 0x1f6c21b85ab09e6 0x51c25887950fae 0xf4422f84f10922 0x1f4200acb730eb6) (w 0x16ac00a80dd8a5a 0x544b987c6802b 0xc4643081468297 0x2c2a0a5c14b0e5e)))) (q (q (q (w 0x52c150832d0d62 0xc340a681728297 0xe9415882c10176 0x1fac42187d708f6) (w 0x12ac25284670c56 0x1cbc0e6814708ca 0x170c316881b07da 0x2dd408880d90eb6)) (q (w 0x125438b80150f8e 0x561e8845f0296 0x16a400a802b10f9 0x2ee55d8140802b) (w 0x5da0a5c2a91615 0x89419a814d870a 0x5762f6815c8583 0x190200ac0150f7d))) (q (q (w 0x4643de434790da 0x19fc366864b0b5a 0xe0e36486b90d96 0x1b60368365030d) (w 0x171c4f583fd0abd 0x150c3cd41878632 0xa040e7838c870b 0xf1e0f086988503)) (q (w 0xde21eec5fd0f7d 0x15143df4379915a 0xf9c228812887f3 0xfcc04387f507d6) (w 0x70c002800301da 0x3b629e87be8007 0x10e410f88490585 0x1bcc55e88470966)))))))) (q (q (q (q (q (q (q (w 0x7140e78aa30e4e 0x6241ee87b5024a 0xc344ea421f8f7e 0x179c53f856b0c7e) (w 0x13e44db833c87fb 0x16d421b83fd0ae2 0x1ed43df833d8bce 0x1d543bb827707ba)) (q (w 0xe14203c7bd07f2 0x1efc3e08189043e 0x584555421f81da 0x206c3f788650156) (w 0x184354869f0c46 0x10f442384fd11b2 0x14f43de89fb04f2 0x1c9c37987a70666))) (q (q (w 0x7140e785f114b6 0x1d541ee87b5051a 0x5863df818907f2 0xcce18c84ad1075) (w 0x2ccc2d1840300f5 0x3c42528ab901ea 0x219439385c70386 0xccc3d38abd0a86)) (q (w 0xc6441d86650fde 0xf743da8189024a 0x1d5410f81610eee 0x190203dc7bf07f2) (w 0x3dc0e080f5865a 0xc744c686a8870b 0x213421b848909fa 0x150c14e879b0696)))) (q (q (q (w 0xfe43aa82770f7e 0xf743da84b10eee 0x62403d83850f4e 0x1efc175821f02c2) (w 0x58629e87bc80f7 0x198a03dc7bf00f6 0x14bc020894b0f9a 0xfcc08d807b07f2)) (q (w 0x1cea020c7bf05d6 0xff447e819b06de 0x984419421f8bce 0x14bc08d836f102a) (w 0x66c203426185d6 0x1ef410f82610e76 0xbac52c88470a7a 0x1d541ee87b50f7e))) (q (q (w 0x24210fc3f906e6 0x3c41cf89ad02ae 0x12c43d38abd070e 0xf743da8125094a) (w 0x1efc17587c100f6 0x324020873a80f7 0x1e9c199860f0336 0x1ec08286f3070e)) (q (w 0x10dc13b82570e4e 0x150c29e879b0f7a 0x87c3e0831905d6 0x1d541ee87b50f7e) (w 0x30a020c3f906e6 0x12c441587a7157a 0x1ed409284a5096e 0x1ee3df886907ba))))) (q (q (q (q (w 0xcb2048c0ed0f79 0x69c1bc40c38082 0xd2c0778727063a 0x30c320823b0382) (w 0x104434837300f6 0x9dc1ee87b50f7e 0x1061fc87550122 0x106020821f0f81)) (q (w 0x1ddc14685890265 0x10604887bf0082 0x1ee02085ad0379 0x7141c7830d13a1) (w 0xc041bf8a910312 0xb8c1ae81710be6 0x1ddc02087bd060a 0x251448487c08123))) (q (q (w 0x15e418240c39346 0x1bcc36f89f2820b 0x16bc3cd89810d96 0x30c43185350e4e) (w 0x280c3e08ba10056 0x1c341ae85f3020a 0x27b444f40c38f6a 0x1edc10485350a56)) (q (w 0x15f42f285990b4e 0x2443de85f30186 0x3b43bb835d00be 0x150c5d9405f8f7a) (w 0x14c418240918082 0x15d2048c0910187 0xc8430c40ed84da 0x4ce39387c1020b)))) (q (q (q (w 0xd020abc52d0609 0xb5a0dec45b08b2 0xac182403d807a 0x87e5d987be8413) (w 0x9863df802b1351 0x1efa14ec9a90f7d 0x156405843018b56 0x58e0b180aa8163)) (q (w 0x2d2218ec5470051 0x282199c5b50bba 0x10e434240a185be 0xdf411789ea8683) (w 0x13544f0422f8632 0xe160d6865086f3 0x25da1c7ca4f07b1 0x213c097439f886e))) (q (q (w 0x7c625e81f087bb 0xfce3d18a150f7d 0x243217bc2f70051 0x17521fcca570bd2) (w 0xd0e2da8ba90686 0x21342c2857f1751 0x142c16743fd94fe 0x12c41ce44078542)) (q (w 0xe76290852f0fbe 0x106637880330de5 0xb0c02785f9172d 0x108616f82a10a5e) (w 0x150c2d680410d65 0x120c146808109ae 0x24c3cd40818672 0x1c3429787b70a86)))))) (q (q (q (q (q (w 0xb0c14685ad0082 0x24e29e87b50906 0x10842a18b8b01a5 0x684014853d0f7a) (w 0x1c3404087270f6a 0x24c25285ad0082 0xcf43cd4081803e 0x1ef401482770a86)) (q (w 0x10438681ad0a7a 0x24e04087770b5a 0x4bc29185950c61 0x9dc03188231262) (w 0x23e441d40d3835a 0x209c400830d094a 0x15ac1fe42c38bce 0x1ef41dc82c30576))) (q (q (w 0xa404087770a7a 0x36404987b50bee 0xaee2d680410e1a 0x24c3da84c90771) (w 0xaee05082bb0f4e 0xb410c803d00f9 0x202c20a80af0166 0x342b4808b0892)) (q (w 0x2d1404e836b09c6 0x139c29e852f0a86 0x1cec0cf872709a2 0x1c340d486f30326) (w 0x2043bb85ad0082 0x1ed42fb82bb0312 0x1eea016c5450126 0x11b41fb83e9023e)))) (q (q (q (w 0x138c09f800c807b 0x1bcc179873b153a 0x67c0c98495066e 0x1efc09281ad0352) (w 0xf5a040c189005a 0x27442a40938312 0x106c05a413f922e 0x9a403b813f013e)) (q (w 0x281c2c9873b0052 0x24c3da84370336 0x1b2435c85590312 0x53c01687bf0b5e) (w 0x117c1e885890102 0x24e21d8b028103 0x1bcc04083b50921 0x16bc36486b90126))) (q (q (w 0x117c1e887bf0ab2 0x28bc3934081805a 0x16bc366861b0102 0x2060bf802d0f7e) (w 0x53c39d83a90051 0x1ed40d6819b140e 0x1ae42b5845f0bd6 0x1efc0bf85af0d92)) (q (w 0x2062ac8081005a 0xf2a09fcba30609 0x4fe09f848313e2 0x1b0c40d81270f4d) (w 0x2112093c13f0b5e 0x53c06d8727038a 0x4fc3d3812701b2 0x49e26686fa81b7))))) (q (q (q (q (w 0x1ea09fc2a30615 0x167415f417f8b52 0xa8e2a280288433 0xb6215dc2ef091d) (w 0xcb418483f708da 0x5fc231832f06ae 0xb0e2d5872a82ff 0x1a4216cc5ab00f5)) (q (w 0xbbe1f68061118a 0x1e5a035c06b0051 0x16a407280f30aaa 0xaec185c07b02fe) (w 0xbc6178830a8577 0xbd450588990ded 0x1f0c5b082ab0272 0xfb440d869f05e2))) (q (q (w 0x1cac0ce84bb0576 0x14bc2d6826f0f56 0x3bc07b82d90616 0xdcc03d817f0192) (w 0x99a0bfc8610273 0x5fc395857b038a 0x14f429782f90be2 0x5fe2d680410b56)) (q (w 0x5fc2d681470081 0x121c4fd417f8cba 0x1a7a0bfc2f902fe 0x13a43da4105820a) (w 0x99e0c981ad0e76 0xaae24d84d31395 0xaee25b81a11115 0xa841678201081d)))) (q (q (q (w 0x1bc05642d985b6 0x45c12f8735010e 0xb644a982cf023a 0xcec207884d0866) (w 0xafc16e84250542 0x109437282dd0542 0x283a056c50d01de 0x1a1c1b480870042)) (q (w 0x140c08f84110856 0xb7c23683f7059e 0xaf441f836f0542 0x6bc05688730dc2) (w 0x860c481a70336 0x1c3a056c2df12f1 0x1c5a12fc02109d2 0xaf6388889b0b4e))) (q (q (w 0x83438b82df05a5 0xa8415e836d054a 0xb7c11a8706857b 0xcec04487170816) (w 0x8d6150884d054a 0x22405784490d75 0x2a178c045007e 0xbd6272844f1122)) (q (w 0x22f405a84430015 0x4fc0aa82f50532 0x103c17885570452 0xb5c01f8045040e) (w 0xdcc15082bd046a 0x122442641558dfa 0x16a438b82df08da 0x1bfc0c686fd0e1a))))))) (q (q (q (q (q (q (w 0x2a7c0a6420784be 0x536112833b0112 0x1a1c060879305cd 0x5541038503127e) (w 0x1bf4010870f0312 0x1bfc0cb86e1031a 0x30409f415584be 0xf6c10c82290d0e)) (q (w 0x8ec16c8201029a 0x1bf4281850b080e 0x7ac2a940c185b6 0x19c167884d0512) (w 0x55416d80c10406 0x1bfc0c681970dc2 0x3060c482a104be 0x4fe39282e90e4d))) (q (q (w 0x63439c82e90e75 0x7ac253850f027e 0x4fe16e82a10446 0x6340aac32d0e69) (w 0x4fc21981170a52 0x7ae06082dd084a 0x9fc0f7841105e5 0x45c0f583e901e6)) (q (w 0xb74212813f0866 0xbca09fc0c10a52 0x10445a682cd05b2 0x7bc03982c50282) (w 0xb740c482a101e6 0x3c0cb873481e7 0x45c07282c8801f 0x14a421280f3001e)))) (q (q (q (w 0x68c0c686e4801f 0x304212813f001e 0x1cec2d48742801f 0x8344a6848d01e7) (w 0xb7421284d909de 0x47408b8154827f 0x63409fc73d027e 0x30421280210312)) (q (w 0x109409f4155801e 0x49e0938796827f 0x16a437984cd0cc5 0x47416e855b024e) (w 0x3d40604127822e 0x3d42d4830881eb 0x65c0938131091a 0x624010800f027e))) (q (q (w 0x196450b40f58182 0x1bc4268953059e 0x1a240778087029a 0x45c07a87290dea) (w 0xb7421282a1023a 0x3c0aa813f032e 0x3d60c480210182 0x3bc394848d05e5)) (q (w 0x83401f894d0282 0x55407a84d909de 0x8406082dd001e 0x13a438d400f8312) (w 0x86007819f0326 0xdb41fb85a70e85 0x306274873f041a 0xb7c3a185a904cd))))) (q (q (q (q (w 0xa8427480c105a6 0x1532060c00f0326 0x1a4420828f0816 0x110c04d80250166) (w 0x133c24e800b02da 0x22419d8009097e 0x2c25781728017 0x21341b3833b0112)) (q (w 0x3ca005c00909d2 0x2ee4060800b07ee 0x3c0c9818909d2 0x39c39a400b8042) (w 0x10cc285820303e6 0xb6c26d881905a6 0x64c15080210016 0xcdc3e3400b801e))) (q (q (w 0x2c39e836f07ee 0x2e0078193035a 0x122c15082cb0945 0xb3c16f89fe8043) (w 0x1ed41b782a10042 0x1bea010c7290e7a 0x82012c6f30b52 0x64c0cf800b09d2)) (q (w 0x1cea005c00f035a 0x64c005873f0b56 0x1c5a005c02b001e 0x1c5a007c7430326) (w 0x13ea010c72f033e 0x1a60cd8ae10f1e 0xa2060c4d70711 0x14bc5b040e78a92)))) (q (q (q (w 0x3d6092811281e7 0x992089c32b04dd 0x3ec00341278386 0x4fe4ec8146800f) (w 0x51a0a6c1c9116d 0xbac1c341558b92 0x65e2a883c882db 0x107a0f5c54f0845)) (q (w 0x72c1eb41ef810e 0x6fe0df82fe8397 0xa20f9c2fb0051 0x7b40144201850e) (w 0x81e13e802883db 0xa210cc2910051 0x152c01442258526 0x8ee2998028846b))) (q (q (w 0xa212fc5370051 0xb8401442658a76 0x9be14a802884cf 0xa210dc21b0051) (w 0x1cc014407780ee 0x1c6038802880e7 0xa2033c0670051 0x80c0144205840a)) (q (w 0xa610e80288407 0x7e2106c20f0419 0x83c03e41f9841e 0x83e10782fc80fb) (w 0x13da08cc5890231 0xbdc1b0421d8952 0x1b5444282b484fb 0x9fc0f0888684ff)))))) (q (q (q (q (q (w 0x99c16a427f8fde 0x4441f14287840a 0x198c4ba87968513 0x81413388148523) (w 0x1c440bf877a8527 0x10dc38142958a5e 0xa663e387db0a3a 0x259a15ac4b10b95)) (q (w 0x24ea15ec20504ce 0xa72162c6fb1426 0xb143d142c988fe 0xa261448742858b) (w 0x187204cc0ff0131 0xb2207fc4e9174e 0x8b449942cb8476 0x424421864504fe))) (q (q (w 0x20ec47f86650cce 0x83c07a87df0632 0x1c5c03183730a2a 0x1efc165802b04ee) (w 0x11f43d184810762 0x11fc164852d0fb6 0x2dc01d80b2845b 0x2ce01582c88077)) (q (w 0x14ac4a4825b04c5 0xfa4186820b0726 0x11ac07d80e9120a 0x96e1ae85150192) (w 0x7e43fa84130a3d 0x2a6c046823d121e 0x13a407f83bb04b6 0xf9c1e7872f039a)))) (q (q (q (w 0x3d43ef80630a2a 0x11f43d180b30e2e 0x1efc2fa82c90902 0x8b43c084c70762) (w 0x4445be40b388fe 0x120438b87bf0166 0x2ce164823b08fe 0x4dc5d680fb1685)) (q (w 0x112404584150ada 0x8400781a90df6 0x6242968781041e 0x1c5c07a80b30476) (w 0x131c1d887bf0902 0xfa2010c2c908fe 0x231204cc6ab0132 0x2dc36e81fb04d2))) (q (q (w 0x2fc03e85c505ae 0x1cbc08083df0642 0x1e8c0318b430132 0xc940b940998e2e) (w 0xfa401d888d060e 0x1d0c0c5872f01d2 0x1c5c23e846b0132 0x2940c4847f0902)) (q (w 0x1fd40c5872e8133 0x168c1d088f70e86 0x62454d8475121e 0x1bec0c88b7c814b) (w 0x15b41ab80a50132 0xf9c28a84150ab2 0x3d43ef80b30476 0xec43df84810e2e))))) (q (q (q (q (w 0x84164847f098e 0x147c11f81f88043 0x8ec28a80210826 0x147a010c3b10592) (w 0x232013c413004e 0x2df204cc0fb09d2 0x26439740a58316 0x2cc0c48021014a)) (q (w 0x140423f84810e2e 0xfa2010c2c90056 0x2665688149023a 0x26604c832907d1) (w 0x28b2014c1ed0051 0x178c29540a594e2 0x297c1d183c68167 0x18433d864507aa))) (q (q (w 0x2fe2978920816f 0x1ed2066c0cd01bd 0x100c14840df8b56 0x2972074c5a308b6) (w 0x149207ac11d0406 0x3a44aa40ff944e 0x3de19680f70462 0x3a62388af701d1)) (q (w 0xa2080c0bf13fd 0x98c1f4820100e6 0x8142d085a30552 0xa617b82bd01ea) (w 0x16844a0826510e1 0x3d41028223044e 0x52a014c029057a 0x19c4f34137822e)))) (q (q (q (w 0x52e18c89f68293 0x139404c80850019 0x120417181d3026e 0xf4a042c4e106ba) (w 0x1414239417389ca 0x804091839507be 0xaa4153822909d2 0xaf422a829b05aa)) (q (w 0x5cc0428267040a 0x73459d418b86ba 0x74e272800c8353 0x1ae035807307d1) (w 0x1ce08b80e50381 0x39630886131309 0x1ed20f6c7d50f3d 0x3141f041018202))) (q (q (w 0x13b4275800c818b 0x22c04d800c83f3 0x67204dc03b016a 0x27c006420f8572) (w 0x89e133829a813f 0xdf2116c42f09f5 0xd3c1a68069018a 0x10d41168625130a)) (q (w 0x8cc51586cd0cda 0x164a034c6cb0dbe 0x3165728b650716 0x8b63a281950e31) (w 0x4a118c21916b1 0x8ec18240138b52 0x16840ae82628467 0x81415e845513ba))))))))) (q (q (q (q (q (q (q (q (w 0x8f62f6835d04ce 0x1b3c58d863903cd 0x19b418c8193045e 0x1b0c3f786cd0c36) (w 0x237415841e78b5e 0x66c03485ae845f 0x2a844048a5c80d3 0x96e06d8776847f)) (q (w 0x215a131c3bd0735 0x16042ed858d1126 0x70c4f042658ae2 0x1b2c36f839e84ff) (w 0xefc1ec42918b5e 0xdea02bc42d00ae 0xc5454780d70c22 0x18d433682770326))) (q (q (w 0x35e2d786cd0c36 0x14403681650285 0x8ac2eb8223013a 0x106409385150736) (w 0x10dc32883410102 0x192c2d6879b0922 0x9dc36586df0cfe 0x186c51783590362)) (q (w 0x1cec08d85af0d9a 0x16a43dc87b500d2 0x13b41de82650a62 0x16d436486b9060a) (w 0x1ee4034873b04ee 0x186c12d8a2f06b2 0x16a43da85af0d9a 0x14c43cd406d8466)))) (q (q (q (w 0x6742d487b50522 0x98a036c30500da 0xd64110824b09da 0xc3c31e8ae30e76) (w 0x96c13b8069145e 0x186c33687b90b6a 0x3642d786cd0f6a 0x8cc2d4806d0e1a)) (q (w 0x1a454b819c80d3 0x206c036870d01b2 0x16a43da85af0d86 0x1b62b48a6080d3) (w 0x13940f885a9055e 0xabc04581288103 0x15c3cd844d00f2 0x20b411784170062))) (q (q (w 0xd3458d8025018a 0x197c4938959069e 0x1fbc33f86b9038e 0x22c4191866d0c36) (w 0x1b3436186cb0d92 0x1e2c2d685af10c2 0x67418c82770f72 0x1a400987770102)) (q (w 0xc60bc82330b52 0xc439d84e900d1 0x35c02e40318b52 0x1ddc018870d01b2) (w 0x1e2c3dc80690026 0x4e07582330b52 0x822018c07d0251 0x256c04c40138026))))) (q (q (q (q (w 0x77c189821080af 0xf0421b8aad1582 0xfbc0b940698786 0x4c5ae407d8bea) (w 0x2061fd81ea8027 0x266182852d0025 0xad453d89a70101 0x171a040c7ef0962)) (q (w 0x10c430a40d78626 0x1b3431a88ed13d2 0x1b2c36f8195043a 0x65436680630cc2) (w 0x19c03883e88253 0x2a3c08580e480cf 0x1b3430d866d062a 0x4bc087805b0b5e))) (q (q (w 0x16bc3668635151e 0x1b2c36f89da80b7 0x32c087816a81cb 0x18d449e8901025a) (w 0x16bc365867f0d9a 0xd3c176410b80c6 0x18944e489c506f6 0x8744df89e907c2)) (q (w 0x1b7c21886cd0cda 0x9fa0b2c5af0d96 0x27c05a416b81e2 0x3204fc1b314a6) (w 0x9bc529809f088a 0x15642c5409f8366 0x6b418c863e816b 0x1cac078871082f3)))) (q (q (q (w 0x1a8c35c82988367 0x13c431f84fb061a 0x26b20efc7db086e 0x112400641f18362) (w 0x59c238421d8886 0x3fe07f84708447 0x7fa0f1c31f03c5 0x1c40df401b8036)) (q (w 0x1c60da8989010e 0x21c19284af02dd 0x3ec00281c91312 0x6c06a82b2800b) (w 0xf742c8401b83fe 0x18c13c843b0322 0x191c33e822a81f7 0x15c40978631037f))) (q (q (w 0x9e421d80fb0322 0x243fa40fb80c6 0xc4c18f864e8013 0x8ae3be86a68393) (w 0x8be11285f304f9 0x220a131c2ad0425 0x3b6076826d03fa 0x1f4a0fec02f0019)) (q (w 0x3ea132c7ab0cb6 0x75439786fb01a2 0x1f1c3c08803039a 0x9be2b8858a83ab) (w 0x12943fc85591542 0x31c50e872f0342 0x1e8c00f87c7086e 0x1d0c133832684fb)))))) (q (q (q (q (q (w 0x284c03187eb0ffa 0x9f445488790d3a 0x1f1c1e081a1086e 0x287400f87d10e5e) (w 0x1f7c408851b018e 0x1e8c3c087db0f7e 0x29f4017427d8e2e 0xfa400c88f70d4e)) (q (w 0x145457b84eb0d56 0x1cbc11d83750e86 0x13c421b84b7092e 0x1e8c3ed87170f7e) (w 0x1bea00cc35d094a 0x1d0c10e80c901f6 0x75427487e7147a 0x5cc0c585150042))) (q (q (w 0x643e385f509c2 0x9f438b87a30fb6 0x273200cc781094a 0x1bec50983a30356) (w 0x99c2d1823108de 0xbe1ae87a3057a 0x2b9a00cc0190fa1 0x18d4325812b055a)) (q (w 0x3ec11341d580c6 0x72c3a186fb0a2a 0x1f1c39785f509d2 0x12541ce80d90976) (w 0x1e043ed80190f62 0x9f42df87170f46 0xa2200cc4a50fa2 0x3ee3df80d109d2)))) (q (q (q (w 0x64437d802100f9 0x9fe3df8111120a 0x932144c0211479 0x18c02a812d11de) (w 0x9fc0648288849b 0x3ec39784e90e86 0x9fe21b888881f7 0x3ec0b942918fb6)) (q (w 0x1c5c3d182910f8e 0x20c0ba82c481f7 0x99c01785a10462 0x10dc1ae8205057a) (w 0x98a017c7db0f46 0x11e4163812b00d2 0x1ae401780631192 0x18d432587ef0cf6))) (q (q (w 0x1aa434f86a10d46 0x1f1c24b843709e6 0x1e8c3ed87bf0fae 0x1cbc18f830d0e2e) (w 0x1bea017c0fb0642 0x191c010811900fa 0x1f6c031812b0c62 0x2e0412640218f46)) (q (w 0x35406582ad06f2 0x1a0435f80210192 0x9a43a1811103aa 0x89c0e6839309d2) (w 0x1cbc01785f502e6 0x1e5407d830d0642 0x1f4438b87a30f7e 0xe7c3e3402186ba))))) (q (q (q (q (w 0x170c088874309d2 0x206c31a869f0476 0x1ec406c84650d22 0x1e043ed87bf0042) (w 0x1f4413e87170f46 0x6610f83010032 0x86047856d0829 0x2f41f08b4b1209)) (q (w 0x10fc584402f80aa 0xdf412782730442 0x19b430d87ef14ee 0x1aa434f8111021a) (w 0x5e402a84fb005e 0x1efc3eb87950952 0xc643ed87f1086e 0x1f6c3d189f9035a))) (q (q (w 0x146c3ef8319035a 0x87c38b80190f7e 0x2db2017c3010fa2 0xbc3e384c900da) (w 0xbe0178b9080ab 0x8ec034c06303b5 0x1f6c3df802f0e86 0x1543ef83190e2e)) (q (w 0x87c3d187d10032 0x3c0a540558602 0x1ec40a3802f0e86 0x1c5c3df801900aa) (w 0x1fda007c29d0a5a 0x278c5b340198212 0x15635583e8805f 0x1f4440686b506e1)))) (q (q (q (w 0x31c3c085ed0ec6 0x1f6c3d187bf0fbe 0x23e171800e80fb 0x1e0412080bd8f02) (w 0x87c03e81890fbe 0x1f403f89a880fb 0x1f63c087bf0fbe 0x16441fa85730ce5)) (q (w 0x1c408a407f8b26 0x6f420d809a81f7 0x11d422c845b0742 0x3c40a080fb0732) (w 0x29c37d8003001e 0x12dc397807f04d2 0xe8c02884a5096a 0x1a7456d83d909e6))) (q (q (w 0x1a543f5867d0d72 0x1d8c1e083f30312 0x3c3eb87950fa2 0x1e8c21b84f10422) (w 0xa422f87bf0fb6 0x2c343d8407f801e 0x1e8c21b807f0137 0x3c3ff807d0f02)) (q (w 0x20d203fc31d0fb6 0xd5a053c00f044a 0x24e459f83950486 0x10a421c86fb039e) (w 0xfcc3f5869d09ea 0x1e8c112852d0fa2 0x4dc03540fb8be6 0x3c25b818f01f6))))))) (q (q (q (q (q (q (w 0x1cba053c0a70e86 0x39c00780a7045e 0x1e0400787ff00fe 0x3c4248407f80fa) (w 0x13c408d80470282 0x11e00781bb011e 0x1e8c1e0867907e5 0xcd40a940a78f7e)) (q (w 0x29c3e8811b12d6 0x3c4023805109da 0x12c425b87b10e5e 0x3c0dd827f094a) (w 0x1f404787db0f46 0x21fc4e640478f02 0x1bec030819903ee 0x5043588011000a))) (q (q (w 0x84404787d70f2a 0x3c425a84a5086e 0x1cbc0e284b10f62 0x1e8c3a1827f096e) (w 0x1600787bf0fb6 0x2bd4160813512d5 0xd7419483e9003a 0x14405387d1026e)) (q (w 0x1cbc07881c5000a 0x129425884b70f62 0x1e8c047804704fe 0x1fc03e8781001e) (w 0x22aa002c21f0fb6 0x1cbc37d84b7034a 0x17cc41a8283052e 0x248a008c08f001e)))) (q (q (q (w 0xdfc1b0872f096e 0x3c2f983010fa2 0x140088743011e 0x2ea002c78100fa) (w 0x1bc1d04011838a 0x25ac11f401d80ca 0x3c3ef815d13e2 0x2f400281090f02)) (q (w 0xca401181d6808f 0x714078814108ea 0x12c425b87b10e5e 0x2c2c2d1835d094a) (w 0x8c14887a28047 0x4243c0800f008e 0x21ea023c0bd000a 0x204c43e40518782))) (q (q (w 0x17cc585835d0b3a 0x1e0400787bf008e 0x1610f80050212 0xc3440889f111a1) (w 0x1e043ef80c7000a 0x8a40a88352808f 0xe3410382010aae 0x1cbc0e2830d06c6)) (q (w 0x1e0400280470642 0x1d8a032c00f0ffe 0x1f4437d81090332 0xa403582310022) (w 0x1d0c09b835d01ea 0x1e0400787ff00ca 0xc8439787a3061a 0x1efc3ed8005008e))))) (q (q (q (q (w 0xa6041816a8023 0x13b4078808308e9 0x21dc2d184910746 0x46c0118b0b00ae) (w 0x1f6c21b81c509e2 0x8e1ae81370f46 0x1aa40cb8253056d 0x22e412c80510ace)) (q (w 0x18401187430332 0x1f6c3d184370f7e 0x1ec42348a248047 0x8340268015028a) (w 0x12435887431576 0x4f41538a3312ca 0x2234140828b0b7a 0x3e413480230df6))) (q (q (w 0xc3400880bd06ba 0x71418f83130f46 0x1402383210e5e 0x372002c00f0f02) (w 0x1610f80050602 0x46030843900a1 0x561a0881f10d5 0x20a011c06f0b9d)) (q (w 0x294c115404789be 0x3c45a98527051e 0x135c3134049801e 0x13c4023804880a3) (w 0x1f42023c00506e6 0x26a2024c3010476 0x1294450405784be 0x1f7c1fc834b0666)))) (q (q (q (w 0xc443ed87b11516 0x69c18b80490c7e 0x1963df87a3000a 0x5bc29382370309) (w 0x6c407884d50052 0x100442840298116 0x22c12a80af14de 0x27401181f9122e)) (q (w 0x46c02886ab09da 0x6bc0cd86fb0e86 0x135c07881df0312 0x13c43d1800f018e) (w 0x1402480650e5e 0x1ae31f87a280a3 0x3c35580230051 0x1d0c0fc84ed0136))) (q (q (w 0x1ac0d7819b0df6 0x12402887df0632 0x141b987db086e 0x146032872f0f46) (w 0x11a035c077013d 0x624007806f010e 0x1d0c01781af0df6 0x1cbc02880050336)) (q (w 0x15c028402f80ca 0x22c02340578f7e 0x5437d81f90046 0x1e8c00781b10d56) (w 0x1444de87df0632 0x1402b80650e5e 0x171413581ea808f 0x1fbc4df837d0b66)))))) (q (q (q (q (q (w 0x1aa434f866d0c36 0x16cc0c3406f8632 0x189442187ef0d5a 0x1bc02189e90cca) (w 0xc6420288ab096a 0x1f7c02b80470e86 0x143eb8795137a 0x1624032872f0f46)) (q (w 0x9c4040404380a2 0x22844e9869f049e 0x51c18c84b1027e 0x1402187b100ae) (w 0x10e02885890f7e 0x22c0dc802f00a9 0x66c3a181f90896 0x1bec02880650e5e))) (q (q (w 0x3c0028043035e 0x29bc296820c805f 0x12440a180230552 0x6e41428abb005e) (w 0x7e4035808b0896 0x1bec3a1811b09d6 0x10c0c481af0336 0x3c032872f00a2)) (q (w 0x1610f800509e2 0x2a74525853908a5 0x2e42011c4c90a26 0x3342e3402f800a) (w 0xffc53187df0562 0x25404b81e50ab2 0x2a452f80930156 0x4943eb80610876)))) (q (q (q (w 0x1fbc4218277001e 0x188433386450cca 0x63441d86690d72 0xc5c02480050f8e) (w 0x17ac27080228087 0x2db453482888047 0x63441d86651086 0x74401187df062e)) (q (w 0xbc3a180430df6 0x1f6c24087a30e5e 0x1f1c00780850f02 0x8e3d88049000a) (w 0x8c07883b316d9 0x1f1c00787b10902 0x2cf40df4023800a 0x10ec1c789268087))) (q (q (w 0x1ae4021404780c2 0x18421d89270cd2 0x4ec546404384ee 0xec05140519576) (w 0x130411b80891206 0x2ca01dc1770a4e 0x38c028820b002e 0x2e0c045803b1576)) (q (w 0x2db427284e10a02 0xa7428a80430df6 0x1e0418c81c70066 0x1e8c188872f12e6) (w 0x1f6c00780050f8e 0x1243df8023028e 0x12ba028c02f0e86 0x134043816f0606))))) (q (q (q (q (w 0x1f441e080470df6 0x71c3ed80490f7e 0x1e0400780050f8e 0x8dc5ca40478e86) (w 0x13043fa852707d6 0x10c37d804d010e 0x4c409a80470a2a 0x1443588117023a)) (q (w 0x1e0418c81c70066 0x1e8c188872f12e6 0x1f6c00780050f8e 0x1243df8023028e) (w 0x5ca023c02f0e86 0xc443978047099e 0x1efc01180050f8e 0x82c00b852a808f))) (q (q (w 0x22c01d8abb01c6 0x139427085070bb6 0x71c019812716da 0x10c37d80470396) (w 0xbc3a1829d0a2a 0x25cc3c081470632 0xc4439787db001e 0x1efc3d180230092)) (q (w 0x2db200bc0050f8e 0xbc00b86b11706 0x8c00783110e5e 0x5e00287c70f7e) (w 0x5ec24c83a508f5 0x20ec576846102fa 0x1b6c33687eb0d1a 0x171c36e86d30db2)))) (q (q (q (w 0x5c252860f019e 0x1e0418c802f0e86 0x51c188872f12e6 0x1efc3eb87db0046) (w 0x143e38049001e 0x24414e852d0f46 0x10dc15d4005801e 0x2d4400400f8642)) (q (w 0x2a8424983cb0ae2 0xf2a00bcaff13e2 0x1cfc1b7834309ba 0x44c28c80d10206) (w 0x142f3802d0a5e 0xb421b80170b56 0xb42978bbb000a 0x14444004017800a))) (q (q (w 0x1bfc27584ed0796 0x5c0d0818f029e 0x14bc1614017800a 0x5c002802d0047) (w 0x14016852f16be 0x5c574865c802f 0x1401680330bce 0x3c3e040178202)) (q (w 0x3e3de80410e1a 0x34425b81051151 0x16ac29787110fa6 0xbc2d58a48805f) (w 0x2ef4002402f8a5e 0x3c002802f0067 0x28ec151402f802e 0x12dc0d384fd0d52)))))))) (q (q (q (q (q (q (w 0x14bc3e982950642 0xbc2d58437024a 0x2eec0028017001e 0x5c002852f001e) (w 0x140118726801f 0x3c1618726802f 0x1e6a007c0050a5e 0x4040078005176a)) (q (w 0x3c2a18004801f 0x18b4070812e801f 0x12ec1518063119e 0x1f043bb83490f4e) (w 0x344002802d0f36 0x5a400f8b068047 0x21843d5402f8a5e 0xbc1a4852f0b56))) (q (q (w 0x14011852f160e 0x1043864023801e 0xa5401dc5ab005f 0x8e01180050083) (w 0x1ef2021c5ab0529 0x12023c7cf0b56 0xc5c14f80498546 0x14bc023819f01a2)) (q (w 0x2da011c023000a 0x210c333843b1482 0x1c42023c6650fde 0x16ac026c52f0bfa) (w 0x8c0078005005e 0x3e00b80050a86 0x1dea00bc02d0f81 0x16ac29787d3143a)))) (q (q (q (w 0x8e0028017001e 0x17e451a86b50181 0x3c01187b30eea 0x8e0028017028e) (w 0xddc1a5826f11f9 0x156427d86a90cda 0x179c4038801061a 0x1e72016c1ad086e)) (q (w 0xb6297802d046a 0xb438881f314d5 0x14bc3e187d309ae 0x1400b800f0b56) (w 0xc3431f402d8046 0x1e72028c1ad100e 0x135c29780510a86 0xc3406488f280a3))) (q (q (w 0x3c2d5805080ab 0x8c0168005002e 0x1400b852f14e6 0x1405f80168047) (w 0x179c28b40238046 0x14bc38881b3090e 0x3c26b815f000a 0x8c00280170b56)) (q (w 0x8e002801702b6 0x1ecc29785ab0225 0x8c0028017028e 0x8c5de80168047) (w 0x1b40e94023800a 0x5a400784d109c2 0xd6a011c0050046 0xb635583e90406))))) (q (q (q (q (w 0x864038806703dd 0x1f0a016c6ab005a 0x1ef2028c52f01be 0x1fc40ff40338066) (w 0x2d2c30686750392 0x21ec06a80cb078a 0x1e2c22f8829139a 0x10dc03180ed0f72)) (q (w 0x1429787b70f36 0x17c41aa40578046 0x6540d5873b0de6 0x14007828d00ae) (w 0x15c0bc877680af 0x142a180230f36 0x21ec23c835080af 0xd52032c063086e))) (q (q (w 0x6ac37b80f305ca 0x1cfc007877b00ca 0x14bc3ce843706ea 0x14bc3ce8179000a) (w 0x15c2d58023000a 0x14400285430092 0xba028c033000a 0x1440028487133a)) (q (w 0x5bc11c802680af 0x3453e816707d2 0x4840c189450106 0x1aac27f839109da) (w 0x13ac0da8363068a 0x42013c7050be2 0x53437080118332 0x1c142978711068a)))) (q (q (q (w 0x19401386fe80cb 0x3c38487050be2 0x1240288101005e 0x7c43994027800a) (w 0x44375406582fe 0x3c43b9806502da 0x3c14a802702fe 0x15c0288101005e)) (q (w 0x1bda008c0050092 0x1c443ce801502da 0x8c01d83190a5e 0x12402881010022) (w 0x142a1800f000a 0x561a487768023 0x9e29783490ef5 0x1ccc3758bbf0491))) (q (q (w 0xd242f784e90396 0x132c23f80630782 0xd243b94027804e 0x440078015004e) (w 0x24ca00ac0050092 0x11c32286b91762 0x10ec13d86670cd2 0x1e6c2f781cb0de6)) (q (w 0x3c23f84cb0f6e 0xc64002852f0022 0x124011801504ee 0x19ec4b78476804f) (w 0x9ec5bd86670192 0x16c419440478876 0x22c010896306ca 0x8740068a7d0a26)))))) (q (q (q (q (w 0x11c37b84e709c6 0x1a41f4873f036e 0xf94265879d15ee 0x14bc008800f08fe) (w 0x8c00a8319000a 0x9c2d580270092 0x1c440d980e8801b 0xbc2d5815f0a5e)) (q (w 0x132c002847f001a 0x142a1800f0022 0x345de87bc801b 0xa344fd400d800a) (w 0x49424980050eee 0x2bfc3bd4011801a 0x124c00885ab0a5e 0x1040068005024a))) (q (q (w 0xf343da4011800a 0x16ac13287c2802b 0x16fc002852f002a 0x560118011001a) (w 0x1eac3ce84371619 0xc6400680050a5e 0x4608080230022 0x150c00880150075)) (q (w 0xa6a008c033000a 0x440078777051a 0xb9414d4015800a 0x542d5852f0ef6) (w 0x3e002800f0022 0x1e9c06c8867067d 0x8c0078319001a 0x2e4a006c0110092)))) (q (q (q (w 0xc64297879d00d2 0x8c008800d0b56 0x360028049001e 0x34008804d0009) (w 0x150c006802f0b56 0x1429e8033000a 0x20c2258b7e800b 0x3e2d188f6801b)) (q (w 0x2542008c6510009 0x1dda00ac00501a2 0x16a4195823d070a 0x16a40024021800a) (w 0x8601087c10047 0xa4c15e85a301fd 0x168c11140278e42 0xbe14982bd0242))) (q (q (w 0xb2019c3351281 0x1cac3bd86f704ce 0x52410d8814805b 0x22c00383e90242) (w 0xbc375865709da 0x129401386ab09d6 0x4c016820513de 0x1b7c1e885ad092e)) (w 0x8443185af0d96 0x6ac0d68189000a 0x78022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(1,39881383678052764526946196796031959173),(2,983093),(3,326708293853262397477757259536978141315097),(4,544759509646406076895413239943),(5,4362502177),(6,72845824371577529226731665),(7,1040447525151301767),(8,508960089106194464),(9,16107864185),(10,3578997142212260896793),(11,16711123030),(12,45638720762550705541292040),(13,97934354961478523006918681),(14,950343643813781641),(15,16980385985),(16,307043285660751101785503236121),(17,712757),(18,16644177936),(20,343040020730377736358854894666948619075637),(21,1892404),(24,283149160955990372486338690967632228679721),(25,571996609764433865385163669661),(26,11806479192864413949969),(30,9187334316209441112116),(33,136895036653592),(39,12953575476),(42,57127242399285560157085718),(45,164715443085290855435465145809584324288532),(46,15100198942),(47,7516897344),(52,279800745708589962037226102809),(54,139103322210509),(57,101165338615860),(58,534852666298923245296348700805),(61,10268360756),(65,121510330744989),(70,68009641239055924328562821),(72,1646745),(76,1736825),(80,16980582452),(82,7969952819826344042629),(86,136904298897460),(88,8117526766915979214957),(97,1646713),(98,4237642504136405632161615868210908651648827436),(105,279805582297348167637781389332),(107,1711436584052023349),(109,1139516816717692981),(114,1697925785505505309),(117,16107118704),(119,86321931657268),(123,9187451443335125729332),(126,117108525670452),(128,1835104),(131,20106723552424035064771149813984206852),(133,20106277339413963690703400553725288473),(148,62642404865037224442543075635033792537),(153,15385719550347542175764),(155,12953264275),(156,12953264180),(163,8322211925),(170,436896998315261972),(171,1974393),(172,9335178530960543432861),(176,16711024726),(177,5517045693220848859899575601864712),(178,20771641868173959839391464044267569183),(179,117108525670534),(184,106113140523094),(185,1843404),(192,1387177408666705940),(197,633897844186700767579745984552),(206,2064508),(212,77379554359468629979152541),(222,117112150016204),(224,101165137297460),(236,207264452149328),(238,106390084321065883868045337),(241,11363757328498583478292),(243,309521583738390917999262687257),(244,136901815214132),(246,1657456617690325089),(250,11611185204),(252,1671327),(254,4422100148075936272540572547342389),(258,15503515688),(260,991284),(262,1035923583015108649),(263,132506251657302),(267,36572699452641923228180500),(270,123709689569425),(278,9297870665461944557601),(280,58337681405931762861875240),(281,991272),(291,10604191774),(299,4612122911576070422557),(301,1139477231950102581),(302,9445602261634188107936),(304,16643981364),(307,12953526312),(323,1040437629546577960),(336,1466420),(337,2039848),(338,10201538584),(341,1139532216055480406),(350,127006546477096),(351,846777896961998900),(366,12416393268),(367,16711622708),(375,1764780107389041121596679657783313),(386,1884281),(388,1116976830160502836),(401,10469974044),(405,15436030054),(406,10268745780),(408,117110941655092),(411,15033376864),(419,534850852282842395259876597846),(431,977347095474798616),(434,12819202207),(442,29319661219451688064376857),(448,16644735060),(449,113950113480817019111940113),(459,57732369391879528892334088),(467,37783101264007120459997213),(469,12027736550504854511622),(470,13023730101353877544982),(500,9798992004),(507,136901949571124),(510,1153060608935583916),(516,103366442385460),(517,136901815468084),(518,828749752678121524),(520,136900204724276),(526,12953239604),(531,544988887400448032),(537,101166613708852),(544,101166815035444),(555,828760197904244788),(566,136901949448244),(580,101166680875060),(591,136353669636180),(610,1121513416210751540),(622,140754468593854),(631,91269733990452),(654,139104060407996),(690,959367887646138420),(729,1387177408263987241),(766,16711950489),(767,136905372737689),(771,1585335794820947993),(781,3547445),(784,3481873),(794,3547417),(797,15436775508),(800,84122774044758),(805,3547433),(807,1783483730447679532),(814,16711843924),(822,3547457),(831,3514697),(853,117108659953811),(856,1116976830361927800),(860,3481969),(875,2398346974700163596320),(879,3514721),(905,1121519467081924760),(932,72846082459332233862955144),(945,34155954870289455863037974),(952,12101573072442572177416),(966,106115355779217),(1015,3416445),(1019,14508622630536774728990728),(1036,101167016435862),(1053,11806425149670160670752),(1057,3416373),(1062,1564844),(1071,139103322153148),(1073,563003283292266521),(1098,436899747094331412),(1111,4612172442924828983328),(1113,31133418915280303409061913),(1123,99136086609449551411879953),(1144,3394583733124747935764),(1145,19647258394216945212899348),(1146,19647332181193240051105812),(1147,1040435979473903751),(1149,27808430090397065503047700),(1151,279794096136858633875023380488),(1155,106390084321065883868069917),(1161,12101424440460393652249),(1167,4868332964281059952614886513688712),(1177,10920801280799883444249),(1182,4464440851152645595156),(1191,851249055560073248),(1194,972894631594598548),(1228,136904298922177),(1231,954848893111279751),(1239,9298059818841827450941),(1246,139104395894941),(1248,1139537714418983069),(1253,119860593524822),(1263,102815881281686),(1271,1585329197751697481),(1274,689131017068421206),(1301,67),(1310,1013428677710028948),(1322,11806353092076257116189),(1323,16980517084),(1329,139104060448981),(1334,13577312604387119996969),(1338,116009618104470),(1344,4464548950739721199633),(1353,7464798320405253631385951361572881),(1375,13577312605487772540976),(1376,32040297616812779986280454),(1391,6789122482486937550984),(1399,10920711204958843764741),(1400,1711436585125765173),(1407,16711876801),(1417,7969862722541807911060),(1420,1387177408666705956),(1427,4464621008333759127584),(1435,126454441107486),(1445,15089733919008555704326),(1463,9187559513783263952992),(1474,10330568530181138620436),(1477,702645110525304853),(1484,12101501001654058950673),(1490,14647012049144898576388),(1495,126454038454296),(1499,16710819912),(1502,136905304703063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613620 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8c4091804b0065 0x8142d082a70552 0xd7415e8267050e 0x1ccc39f871b0dca) (w 0x6b40ca81ab000e 0x3ac01088630022 0x16a412d4007800a 0x13b40fe4021800a)) (q (w 0x129423b816711ee 0x8b41b784eb13de 0x6b419583230042 0x16b424b80130022) (w 0xe8c1e886df002a 0x1b2c33f80630ee2 0x4600280070b5e 0x11dc237800f02cd))) (q (q (w 0x3c2768082801f 0x1edc393873b06de 0xe8c00881290b52 0x16b424b80130ee2) (w 0x19fc00a80631456 0x1b2435c81ed0d96 0x1400383d10b5e 0x3e01187bc800f)) (q (w 0xcdc00285a7000e 0x1e00282a5000a 0x2e92008c01f0eed 0x43c3278ac115de) (w 0x4600887c0802b 0x64c02d89c11715 0x1f0400884e90e76 0x46002878b0f72)))) (q (q (q (w 0x1a00fc5f50315 0x7c3bb402189d2 0x1edc3dc801303ce 0x7ec4ef401f800a) (w 0x6a4499828b0f1a 0x542fa824b04da 0x4243bb86f306ba 0x4ac0c981910e4e)) (q (w 0x18c49e81e3042e 0x192c31a8181003e 0x1ee42d786cd0c36 0x56002873b0f16) (w 0x6c1d5842d1225 0xdc5a586750cee 0x186c31a810b025a 0x1b3403186cb0cfe))) (q (q (w 0xc200dc0050b5e 0x1bcc10e808b0012 0xfc4046801b0322 0x734270817309ca) (w 0x132c064845f07a2 0x1cec00a8b8b003e 0x4c3db80110042 0x26002878b000e)) (q (w 0x243bb8319020d 0x1cec00a80d5003e 0x1c3db80110042 0x143c587b90026) (w 0x142d480050b4e 0xa940024007801e 0x117c04c4007800e 0x1edc29680068013))))) (q (q (q (q (w 0x1e00285a70046 0x2c2007c2330009 0x2c6457884a503c2 0x1fbc366861b01ae) (w 0x30c00240118d86 0x142d480070f36 0x4e1078100800f 0xd2c26e82ab14ad)) (q (w 0x26f4393831714aa 0x1200ac7770bd2 0x19b400a401b848e 0x1ef406d85af0d9a) (w 0x4043d387c1000a 0x11d412a8a74802b 0x2744fa83b1123e 0x46c35581f909da))) (q (q (w 0xc3441d819b0036 0x29b42ac851d02b2 0x1624048879b086e 0x1b3433684d701e2) (w 0x1ae454986f30386 0x1b2c36f85b50d92 0x3c3e0825b0b5e 0xc8c0038101000a)) (q (w 0x6e00a80050f4e 0x6c0d38317164d 0x3c080801504b6 0x272a00ac7c1000a) (w 0x138412283fd00da 0x4c42f85eb14c6 0x1e9c00a84f10992 0x2600280090f82)))) (q (q (q (w 0xc640028a81001d 0x5943cd40138012 0x1ee4002800f1456 0x1d405240158336) (w 0x1e40a18641075e 0x6e0e180f1090a 0x13b4275800d03f1 0x1bcc00d80150e76)) (q (w 0x2439387bd0026 0x17c0028099000e 0x12141a38b12801b 0x4e07881c505c6) (w 0x7e2006c00d0201 0x1aac4fa84ed0052 0x16bc1c1873b0de6 0xdcc048879b002a))) (q (q (w 0x242df8005001e 0x162400381010e4e 0x12940ec4015801a 0x27d40a086410006) (w 0xb8c0788589026e 0x10dc00285af038a 0x1c08080130f36 0xe40088ac08007)) (q (w 0x8541d1852304a2 0x1845cc88c7157e 0x16cc00186f304f2 0x192c30d867f0d72) (w 0x16bc36686cb0d92 0x543bb80130f36 0x1ee4002800f01e2 0x1c08087270012)))))) (q (q (q (q (q (w 0xe0028099001a 0x28f423884e50379 0x1c24084cb01e2 0x1404c80030e4e) (w 0x1407285ae8007 0x12006c0030012 0x171a008c7bd02ae 0x1fbc31082b102c6)) (q (w 0x18433286691086 0xc8401a81a30876 0x3c13b80090006 0x50c22d801c8027) (w 0x324252864108e2 0x147c15885c7076e 0x7842ac88430fde 0xdf436b88af0cca))) (q (q (w 0x63402e4015800e 0x7441828515002a 0x2443cd80130de6 0x404240801104ee) (w 0x3c0038005001a 0x3600480030642 0x3244fa8adf0e75 0x1bcc09b8189031e)) (q (w 0x1b0c1c184270266 0x2443cd85af086e 0x5c425b805f0b12 0x1c006877705c6) (w 0x57c2df8005001e 0x1404c80090006 0x3da001c0050b52 0x822002c003090e)))) (q (q (q (w 0xc01540078006 0xc00382608013 0x1c050819c800f 0x1ec386400d8006) (w 0xe9c37e400f8006 0x150c00340118e2a 0x561d689068027 0x1a00dc53d000d)) (q (w 0x11b41f4401d8546 0x2554426845b003f 0x159426280fd0912 0xc00382df0542) (w 0x7040f080188043 0x34c06484110033 0x2c3db87bd04ee 0x4c3cd80630a5e))) (q (q (w 0x7400382df0036 0x52011c003001e 0x107439381090342 0x8c3de87770662) (w 0x74006800f0f36 0x56001801b0026 0x20ec33586df0c0d 0x1c243d089af0e46)) (q (w 0x47c00f40238b7e 0xb7c150836f1032 0x22cc3a0401f8006 0x95c38d40278f9e) (w 0x9c13b843706ea 0x840118011003e 0x7415085650a5e 0xb7c00d8013002a))))) (q (q (q (q (w 0x2c00385ad000a 0x2010c003001a 0x14c02c81230172 0x213447987f708da) (w 0xafc084830d003e 0x3f424481e10382 0x8c13b815f098a 0x117c1af87850f42)) (q (w 0x4c00e82a10aca 0x16b400282df0036 0x84006800b000e 0x4243b140018006) (w 0x1c4400880fd0382 0x5400e852f0e2a 0x16b400282df0036 0x4006800b000e))) (q (q (w 0x3f400c40118006 0x4e00182df098a 0x95c009801f0e35 0x2ef413b843706ea) (w 0x2c000801100c6 0x741508565001a 0x1c16f801b002a 0x2edc00340018006)) (q (w 0x4e02180068023 0x1dec459801f0e65 0x77438d40198a5e 0x192421b86df06ea) (w 0x47c0f08213004e 0xb3c1f4841103f6 0x13c20e846d007a 0x4c03180190662)))) (q (q (q (w 0x6c00a80010022 0x16b4002852f001a 0x1c16f82a10aca 0x402000c003003a) (w 0xc0038001015a 0x160a380168003 0xa82006c003057d 0xc0fa40118006)) (q (w 0x5600184088027 0xfda00bc0030815 0xc20640198006 0x7e00181e88037) (w 0x115a010c0030881 0xc23640238006 0xa60018488804f 0x13ba015c0030659))) (q (q (w 0xc184402d8006 0xc6001804e805f 0xb7a019c00305b9 0xc07740358006) (w 0xe60018138806f 0x10ca005c0030015 0xc039403b8006 0xf604c87168007)) (q (w 0x10600480010c75 0xd941068029133d 0x26401740218042 0xe0401e81550192) (w 0x3c080800b0002 0x3244a7800c8053 0x19740a384b1112a 0x40808029006a))))))) (q (q (q (q (w 0xa6007800b0022 0x10e0078001093d 0x943d1827505dd 0xfc11b87490a7e) (w 0xfa43978015008a 0x32401b81fb0026 0xbc016803b0006 0x1f6c01580330d62)) (q (w 0x3c02185a90e2e 0x2dba001c01d0052 0x4e01a84f10bfe 0xc009853d0e29) (w 0x12ec47d40038052 0xdc168872f0696 0xac01986b10192 0x16a401e8147005e))) (q (q (w 0x2c00880010702 0x740018277001e 0xc2fe8bae8007 0xe004800f0052) (w 0xc6c3f786b90189 0x18c41a7834d0b82 0x23d447888f30c5a 0x582007c111170a)) (q (w 0x1f3a009c0070b56 0x1c00480130a7a 0xc340f080168027 0xe5c16940158fee) (w 0x9dc00580110032 0x4c2a1879b00c6 0xc00e8007006a 0x42400a88fe802f)))) (q (q (q (w 0x150c3cd8063002e 0x4c13b80030016 0x16ac00ac007003a 0x324186800c802f) (w 0x150c3ce800f00d2 0x5400b87910f96 0x4c13b8041000a 0x440018007006a)) (q (w 0x16005801d0012 0x6416980210035 0x7400480110002 0x154011400d806a) (w 0x48408f83e9003e 0x2cda006c00d0212 0x3400a80050012 0x1c01a8003024a))) (q (q (w 0x44005801304ee 0x16ac3bb8003803a 0xe00480030ef6 0x1c000871315fd) (w 0x972000c0030072 0x8344cc86010a0a 0x240088035059e 0xc0188027003a)) (w 0x1000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2647 116)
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
  have good : Claims4 f s2613620 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z967 91),(R u101 Z1932 101),Z3309⟩,⟨Z193,Z1216,Z2262,Z3660⟩,⟨Z506,(R u85 Z1478 85),(R u111 Z2466 111),Z3922⟩,⟨(R u111 Z757 111),Z1635,(R u127 Z2850 127),Z4076⟩⟩,⟨⟨(R u65 Z64 65),(R u21 (R Z1059 u5 5) 21),(R u111 (R u101 Z1995 101) 111),Z3395⟩,⟨(R Z350 u69 69),(R u121 (R u91 Z1265 91) 121),(R u101 Z2320 101),Z3760⟩,⟨(R u91 Z555 91),Z1519,Z2594,Z3946⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R u121 Z2943 121),Z4110⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1109 85),Z2044,Z3505⟩,⟨(R u65 Z443 65),(R Z1338 u122 122),Z2361,Z3854⟩,⟨Z612,Z1546,(R u116 (R u114 Z2686 114) 116),Z3977⟩,⟨Z813,Z1773,Z3178,(R Z4131 u107 107)⟩⟩,⟨⟨Z160,(R u85 Z1168 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3610⟩,⟨Z484,(R u91 Z1425 91),(R u127 (R u111 Z2411 111) 127),Z3895⟩,⟨Z688,(R u127 Z1588 127),(R u114 Z2790 114),Z4038⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u127 (R u111 Z3253 111) 127),Z883⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z980 91),(R u101 Z1936 101),Z3318⟩,⟨Z287,Z1220,Z2266,Z3670⟩,⟨Z512,(R u85 Z1493 85),(R u111 Z2471 111),Z3928⟩,⟨Z777,Z1650,Z2859,Z4082⟩⟩,⟨⟨(R u65 Z68 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2011,Z3417⟩,⟨Z378,(R u121 (R u91 Z1277 91) 121),Z2332,Z3764⟩,⟨(R (R Z588 u28 28) u44 44),Z1532,(R u116 Z2630 116),Z3952⟩,⟨Z794,(R Z1735 u50 50),(R u59 (R u57 Z3002 57) 59),Z4115⟩⟩,⟨⟨(R u65 Z128 65),Z1128,Z2052,Z3514⟩,⟨Z459,(R u91 Z1373 91),Z2367,Z3862⟩,⟨Z616,Z1551,(R u116 Z2692 116),Z4003⟩,⟨Z817,Z1791,(R (R Z3182 u61 61) u64 64),Z4139⟩⟩,⟨⟨Z174,Z1182,Z2144,Z3617⟩,⟨Z492,(R u91 Z1429 91),(R u127 (R u111 Z2418 111) 127),Z3901⟩,⟨Z710,(R u127 Z1595 127),(R u114 Z2796 114),Z4043⟩,⟨(R Z908 u50 50),(R u101 Z1894 101),(R u127 Z3292 127),(R Z908 u50 50)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1011 u28 28) u52 52),(R u101 Z1940 101),Z3323⟩,⟨(R Z296 u69 69),Z1225,(R Z2270 u107 107),Z3715⟩,⟨Z519,Z1504,Z2479,Z3933⟩,⟨Z782,Z1655,(R (R Z2884 u52 52) u64 64),Z4089⟩⟩,⟨⟨Z88,(R u21 Z1085 21),Z2022,Z3436⟩,⟨Z402,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2341,Z3823⟩,⟨Z595,Z1538,(R u116 (R u114 Z2676 114) 116),Z3959⟩,⟨Z804,(R u114 Z1755 114),(R u116 Z3096 116),Z4121⟩⟩,⟨⟨Z141,(R u21 Z1142 21),Z2058,Z3522⟩,⟨Z471,(R (R u91 Z1390 91) u123 123),Z2371,Z3868⟩,⟨Z647,(R (R Z1579 u27 27) u63 63),(R u37 (R u21 Z2716 21) 37),Z4022⟩,⟨Z821,Z1818,(R Z3205 u122 122),Z4151⟩⟩,⟨⟨Z179,Z1193,(R Z2166 u122 122),Z3632⟩,⟨Z498,Z1433,Z2435,Z3907⟩,⟨Z720,(R u127 Z1599 127),Z2806,Z4066⟩,⟨(R u114 Z924 114),Z1905,(R u127 Z3297 127),(R u114 Z924 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1021,(R u37 Z1961 37),Z3331⟩,⟨Z331,Z1230,(R (R (R Z2299 u41 41) u47 47) u61 61),Z3739⟩,⟨Z543,Z1513,(R u116 (R u114 Z2580 114) 116),Z3938⟩,⟨Z786,(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),Z4103⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1105 85),Z2029,Z3491⟩,⟨Z406,Z1326,Z2346,Z3829⟩,⟨Z604,Z1542,(R u116 Z2682 116),Z3970⟩,⟨Z808,Z1760,(R u121 Z3138 121),(R Z4127 u107 107)⟩⟩,⟨⟨Z155,(R u85 Z1158 85),(R u121 Z2096 121),Z3564⟩,⟨Z475,(R u91 Z1421 91),Z2375,Z3876⟩,⟨(R Z668 u69 69),(R u91 Z1584 91),Z2753,Z4030⟩,⟨Z826,(R (R Z1843 u44 44) u52 52),(R Z3210 u122 122),Z4157⟩⟩,⟨⟨Z185,Z1201,(R u59 Z2190 59),Z3652⟩,⟨Z502,Z1439,(R (R Z2459 u47 47) u64 64),Z3914⟩,⟨Z724,(R Z1630 u64 64),(R u127 Z2837 127),Z4070⟩,⟨(R Z930 u81 81),(R u37 Z1910 37),Z3303,(R Z930 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z970 91),(R u101 Z1933 101),Z3310⟩,⟨(R Z269 u5 5),Z1217,Z2263,Z3661⟩,⟨Z507,(R u85 Z1481 85),(R u111 Z2467 111),Z3923⟩,⟨(R u111 Z763 111),Z1643,Z2851,Z4077⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1060 85),(R u101 Z1997 101),Z3399⟩,⟨(R Z352 u69 69),(R u121 Z1268 121),(R u101 Z2322 101),Z3761⟩,⟨(R Z560 u107 107),Z1527,Z2613,Z3949⟩,⟨Z791,Z1712,(R u121 Z2944 121),Z4111⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1110 85),Z2046,Z3506⟩,⟨(R u65 Z447 65),(R Z1339 u122 122),Z2362,Z3859⟩,⟨Z613,Z1547,(R u116 (R u114 Z2687 114) 116),Z3978⟩,⟨Z814,Z1774,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4134⟩⟩,⟨⟨Z161,(R u85 Z1170 85),(R (R Z2139 u41 41) u44 44),Z3613⟩,⟨Z486,(R u91 Z1426 91),(R u111 Z2412 111),Z3896⟩,⟨Z689,(R u127 Z1589 127),(R u114 Z2791 114),Z4039⟩,⟨Z894,(R u101 Z1889 101),(R u127 (R u111 Z3257 111) 127),Z894⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z982 91),(R u101 Z1937 101),Z3319⟩,⟨Z288,Z1222,Z2267,Z3708⟩,⟨Z513,Z1496,Z2472,Z3929⟩,⟨Z778,Z1651,(R (R Z2880 u52 52) u64 64),(R Z4083 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1077 21),Z2016,Z3432⟩,⟨Z379,Z1288,Z2335,Z3810⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,(R Z2646 u123 123),Z3954⟩,⟨Z795,(R Z1737 u50 50),(R u59 (R u57 Z3013 57) 59),Z4117⟩⟩,⟨⟨(R u65 Z129 65),Z1129,Z2053,Z3515⟩,⟨Z462,(R u91 Z1375 91),Z2368,Z3863⟩,⟨Z617,Z1553,(R u116 Z2693 116),Z4011⟩,⟨Z818,Z1801,(R (R Z3184 u58 58) u64 64),Z4148⟩⟩,⟨⟨Z175,Z1187,Z2147,Z3618⟩,⟨Z495,(R u91 Z1430 91),(R u127 (R u111 Z2424 111) 127),Z3903⟩,⟨Z715,(R u91 Z1596 91),(R u114 Z2797 114),Z4046⟩,⟨Z920,(R u101 Z1895 101),(R u127 Z3293 127),Z920⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1013 u28 28) u52 52),(R u101 Z1941 101),Z3325⟩,⟨(R Z298 u69 69),Z1226,(R Z2271 u107 107),Z3716⟩,⟨Z521,Z1507,Z2487,Z3935⟩,⟨Z783,Z1656,(R (R Z2885 u52 52) u64 64),Z4090⟩⟩,⟨⟨(R u1 Z91 1),Z1102,Z2023,Z3437⟩,⟨Z403,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2342,Z3825⟩,⟨Z598,Z1539,(R u116 (R u114 Z2677 114) 116),Z3966⟩,⟨Z805,Z1756,(R (R Z3101 u122 122) u123 123),Z4122⟩⟩,⟨⟨Z149,(R u21 Z1145 21),Z2060,Z3524⟩,⟨Z472,(R (R u91 Z1391 91) u123 123),Z2372,Z3873⟩,⟨Z648,(R u91 Z1580 91),(R u101 (R u85 Z2736 85) 101),Z4023⟩,⟨Z822,(R (R Z1839 u44 44) u52 52),(R Z3206 u122 122),Z4152⟩⟩,⟨⟨Z181,Z1197,(R Z2167 u122 122),Z3635⟩,⟨Z499,Z1434,(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z3908 u107 107)⟩,⟨Z721,Z1606,Z2812,Z4067⟩,⟨Z926,(R u37 Z1906 37),(R u127 Z3299 127),Z926⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u116 Z1033 116),(R u111 (R u101 Z1986 101) 111),Z3339⟩,⟨Z333,Z1231,(R u111 (R u101 Z2304 101) 111),Z3756⟩,⟨(R u91 Z544 91),Z1515,(R u116 (R u114 Z2583 114) 116),Z3940⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),(R Z4104 u107 107)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1106 85),Z2030,Z3495⟩,⟨(R (R Z429 u25 25) u41 41),Z1328,Z2348,Z3830⟩,⟨Z607,Z1543,(R u116 Z2683 116),(R Z3971 u107 107)⟩,⟨Z809,Z1765,(R u127 (R u121 Z3143 121) 127),(R Z4128 u107 107)⟩⟩,⟨⟨Z156,(R u85 Z1159 85),(R u121 Z2100 121),Z3566⟩,⟨Z478,(R u91 Z1422 91),Z2376,Z3878⟩,⟨(R Z669 u69 69),(R u91 Z1585 91),Z2767,Z4031⟩,⟨Z827,(R (R Z1844 u44 44) u52 52),(R u127 (R u111 Z3245 111) 127),Z4162⟩⟩,⟨⟨Z190,Z1202,(R (R (R Z2192 u41 41) u44 44) u47 47),Z3654⟩,⟨Z503,Z1440,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3915⟩,⟨Z727,(R (R Z1631 u28 28) u64 64),(R u127 Z2840 127),Z4072⟩,⟨Z936,(R u37 Z1911 37),Z3304,Z936⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z971 91),(R u101 Z1934 101),Z3316⟩,⟨(R Z272 u5 5),Z1218,Z2264,Z3665⟩,⟨Z509,(R u85 Z1482 85),(R u111 Z2468 111),Z3925⟩,⟨(R u111 Z765 111),Z1645,(R u127 Z2852 127),Z4079⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1062 85),(R u111 (R u101 Z1998 101) 111),Z3403⟩,⟨Z353,(R u121 Z1271 121),Z2329,Z3762⟩,⟨Z565,Z1529,(R u116 Z2626 116),Z3950⟩,⟨Z792,Z1723,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4112⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),Z2047,Z3510⟩,⟨(R u65 Z450 65),(R Z1340 u122 122),Z2365,Z3860⟩,⟨Z614,Z1548,(R u116 (R u114 Z2688 114) 116),Z3979⟩,⟨Z815,Z1775,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4137⟩⟩,⟨⟨Z172,(R u85 Z1171 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3615⟩,⟨Z488,(R u91 Z1427 91),(R u127 (R u111 Z2416 111) 127),Z3897⟩,⟨Z703,(R u91 Z1591 91),Z2793,(R Z4040 u107 107)⟩,⟨Z897,(R u101 Z1890 101),(R u127 (R Z3259 u123 123) 127),Z897⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z985 u81 81),(R u101 Z1938 101),Z3321⟩,⟨Z291,Z1223,Z2268,Z3710⟩,⟨Z516,Z1500,Z2473,(R Z3930 u107 107)⟩,⟨Z780,Z1653,(R (R Z2881 u52 52) u64 64),(R Z4084 u107 107)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1078 21),Z2017,Z3433⟩,⟨Z400,Z1305,Z2339,Z3816⟩,⟨(R (R Z590 u28 28) u44 44),Z1536,(R u116 (R u114 Z2674 114) 116),Z3957⟩,⟨Z796,(R u114 Z1752 114),Z3052,Z4119⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1130 21),Z2055,Z3517⟩,⟨Z465,(R u91 Z1384 91),Z2369,Z3864⟩,⟨Z618,Z1556,(R u116 Z2698 116),Z4017⟩,⟨Z819,Z1810,Z3193,Z4149⟩⟩,⟨⟨Z176,Z1189,Z2156,Z3619⟩,⟨Z496,Z1431,(R u127 (R u111 Z2428 111) 127),Z3905⟩,⟨Z718,(R u127 (R u91 Z1597 91) 127),(R u114 Z2798 114),Z4047⟩,⟨Z921,(R u101 Z1898 101),(R u127 Z3294 127),Z921⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1014 u28 28) u52 52),Z1957,Z3327⟩,⟨Z305,Z1227,(R Z2273 u107 107),Z3721⟩,⟨Z539,Z1511,(R u121 (R u114 Z2516 114) 121),Z3936⟩,⟨Z784,Z1657,(R u116 Z2892 116),Z4097⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1103 85),Z2025,Z3439⟩,⟨Z404,(R (R Z1314 u28 28) u58 58),Z2343,Z3827⟩,⟨Z600,Z1540,(R u116 Z2679 116),Z3968⟩,⟨Z806,(R u114 Z1757 114),(R u127 (R u121 Z3132 121) 127),(R Z4124 u107 107)⟩⟩,⟨⟨Z150,(R u85 Z1156 85),Z2062,Z3525⟩,⟨Z473,(R (R u91 Z1392 91) u123 123),Z2373,Z3874⟩,⟨Z654,Z1582,(R u101 (R u85 Z2742 85) 101),(R Z4024 u107 107)⟩,⟨Z823,(R Z1841 u52 52),(R Z3207 u122 122),Z4154⟩⟩,⟨⟨Z182,Z1199,(R Z2168 u122 122),Z3641⟩,⟨Z500,Z1436,(R (R Z2457 u44 44) u47 47),Z3909⟩,⟨Z722,(R (R Z1628 u28 28) u64 64),Z2813,Z4068⟩,⟨(R u114 Z927 114),(R u37 Z1907 37),(R u127 Z3300 127),(R u114 Z927 114)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1036,(R u101 Z1987 101),Z3341⟩,⟨Z334,Z1233,(R u101 Z2311 101),Z3758⟩,⟨(R u91 Z546 91),Z1516,(R u114 Z2586 114),Z3943⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121),Z4107⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1107 85),Z2031,Z3500⟩,⟨(R u65 Z434 65),(R Z1336 u122 122),Z2358,Z3831⟩,⟨Z610,Z1544,(R u116 (R u114 Z2684 114) 116),Z3972⟩,⟨Z810,Z1770,(R u127 (R u121 Z3144 121) 127),(R Z4129 u107 107)⟩⟩,⟨⟨Z158,(R u85 Z1166 85),(R Z2112 u107 107),Z3569⟩,⟨Z479,(R u91 Z1423 91),Z2377,Z3879⟩,⟨(R Z670 u69 69),(R u127 (R u91 Z1586 91) 127),Z2768,Z4032⟩,⟨(R u21 (R u1 Z836 1) 21),Z1845,(R u127 (R u111 Z3247 111) 127),Z4163⟩⟩,⟨⟨Z191,Z1213,Z2260,Z3656⟩,⟨Z504,Z1446,(R (R Z2461 u44 44) u64 64),Z3918⟩,⟨Z730,(R (R Z1632 u28 28) u64 64),(R u127 Z2841 127),Z4074⟩,⟨Z943,(R u37 Z1913 37),Z3306,Z943⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u91 Z979 91),(R u101 Z1935 101),Z3317⟩,⟨Z284,Z1219,Z2265,Z3668⟩,⟨Z510,(R u85 Z1490 85),(R u111 Z2469 111),Z3927⟩,⟨Z771,Z1647,Z2855,Z4081⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1066 85),(R u101 Z2000 101),Z3412⟩,⟨Z370,(R u121 (R u91 Z1274 91) 121),Z2330,Z3763⟩,⟨(R Z586 u28 28),Z1530,(R u116 Z2627 116),(R Z3951 u107 107)⟩,⟨Z793,Z1727,(R u59 (R u57 Z3001 57) 59),(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),Z2051,Z3512⟩,⟨Z455,(R u91 Z1368 91),Z2366,Z3861⟩,⟨Z615,Z1550,(R u116 (R u114 Z2689 114) 116),(R Z3997 u107 107)⟩,⟨Z816,Z1788,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4138⟩⟩,⟨⟨Z173,Z1180,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3616⟩,⟨Z491,(R u91 Z1428 91),(R u111 Z2417 111),Z3900⟩,⟨Z709,(R u127 (R u91 Z1592 91) 127),Z2794,Z4041⟩,⟨(R Z906 u50 50),(R u101 Z1891 101),(R u127 Z3291 127),(R Z906 u50 50)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z989,(R u101 Z1939 101),Z3322⟩,⟨Z293,Z1224,Z2269,Z3713⟩,⟨Z517,Z1501,Z2474,Z3931⟩,⟨Z781,Z1654,(R Z2883 u64 64),Z4086⟩⟩,⟨⟨Z87,(R u21 Z1080 21),Z2019,Z3434⟩,⟨Z401,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2340,Z3818⟩,⟨(R (R Z591 u28 28) u44 44),Z1537,(R u116 (R u114 Z2675 114) 116),Z3958⟩,⟨Z797,Z1753,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4120⟩⟩,⟨⟨Z139,(R u21 Z1131 21),Z2057,Z3521⟩,⟨Z469,(R (R u91 Z1389 91) u123 123),Z2370,Z3866⟩,⟨Z645,Z1561,(R u37 (R u21 Z2710 21) 37),Z4019⟩,⟨Z820,(R Z1813 u107 107),Z3199,Z4150⟩⟩,⟨⟨Z178,Z1191,(R Z2164 u122 122),Z3620⟩,⟨Z497,Z1432,(R u111 (R Z2430 u107 107) 111),Z3906⟩,⟨Z719,(R u127 (R u91 Z1598 91) 127),Z2803,Z4048⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R u127 Z3296 127),Z923⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1015 u28 28) u52 52),Z1958,Z3328⟩,⟨Z309,Z1228,(R Z2274 u107 107),Z3724⟩,⟨(R u91 Z541 91),Z1512,(R u116 (R u114 Z2579 114) 116),Z3937⟩,⟨Z785,Z1658,Z2909,Z4098⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1104 85),Z2028,Z3488⟩,⟨Z405,Z1325,Z2345,Z3828⟩,⟨Z603,Z1541,(R u116 Z2680 116),Z3969⟩,⟨Z807,(R u114 Z1758 114),(R u121 Z3137 121),(R Z4126 u107 107)⟩⟩,⟨⟨Z151,(R u85 Z1157 85),Z2063,Z3534⟩,⟨Z474,(R (R u91 Z1393 91) u123 123),Z2374,Z3875⟩,⟨(R Z666 u69 69),(R u127 Z1583 127),(R u101 (R u85 Z2746 85) 101),Z4027⟩,⟨Z825,(R (R Z1842 u44 44) u52 52),(R Z3209 u122 122),Z4156⟩⟩,⟨⟨Z184,Z1200,(R Z2169 u122 122),Z3651⟩,⟨Z501,Z1437,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3911⟩,⟨Z723,(R (R Z1629 u28 28) u64 64),(R Z2832 u63 63),(R Z4069 u107 107)⟩,⟨(R u114 Z929 114),(R u37 Z1908 37),Z3302,(R u114 Z929 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1044 21),(R u101 Z1988 101),Z3375⟩,⟨Z335,Z1234,(R u111 (R u101 Z2317 101) 111),Z3759⟩,⟨(R u91 Z550 91),Z1518,(R (R u114 Z2592 114) u122 122),Z3944⟩,⟨Z789,(R u101 (R u65 Z1698 65) 101),(R u121 Z2942 121),Z4108⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1108 85),Z2042,Z3501⟩,⟨(R u65 Z440 65),(R Z1337 u122 122),Z2359,Z3832⟩,⟨Z611,Z1545,(R u116 (R u114 Z2685 114) 116),Z3974⟩,⟨Z811,Z1772,Z3158,(R Z4130 u107 107)⟩⟩,⟨⟨Z159,(R u85 Z1167 85),Z2117,Z3570⟩,⟨Z481,(R u91 Z1424 91),Z2379,Z3881⟩,⟨Z671,Z1587,(R Z2776 u50 50),Z4035⟩,⟨(R u21 (R u1 Z842 1) 21),Z1866,(R u127 Z3252 127),Z4165⟩⟩,⟨⟨Z192,Z1214,Z2261,Z3658⟩,⟨Z505,(R u85 Z1475 85),(R u111 Z2464 111),Z3919⟩,⟨Z751,Z1634,(R u127 Z2849 127),Z4075⟩,⟨(R Z962 u27 27),(R u37 Z1915 37),Z3307,(R Z962 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
