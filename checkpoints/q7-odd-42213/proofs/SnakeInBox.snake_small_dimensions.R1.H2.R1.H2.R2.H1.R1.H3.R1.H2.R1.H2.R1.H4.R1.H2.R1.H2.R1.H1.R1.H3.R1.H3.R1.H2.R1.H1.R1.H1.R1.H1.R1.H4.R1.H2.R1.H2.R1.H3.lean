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
private def s2613582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951865233436) (lf 57349) (lf 57349)) (lf 1368103) (lf 1597507) (lf 13577312605488510992432)) (node (node (lf 110512261111943) (lf 131954281152576) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 7315628109) (lf 17249050817)) (node (lf 83418980840616371454885892) (lf 169328817643540) (lf 14564368537) (lf 3326251)) (node (lf 12483518610) (lf 68723839311901) (lf 57731273269289) (lf 3252619))) (node (node (node (lf 4630585349) (lf 16643981342) (lf 4630585349) (lf 4630585349)) (lf 57727649128457) (lf 117111478853765) (lf 2056419)) (node (node (lf 42333143932933) (lf 16107724912) (lf 42333143932933) (lf 42333143932933)) (lf 16040452263) (lf 1712209) (lf 3326211)) (node (lf 117110136283269) (lf 12013854871) (lf 68725987057749) (lf 3440961)) (node (lf 18144022454295) (lf 139101174472877) (lf 16175145161) (lf 3383707))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 1035937878814244998) (lf 140754200232120)) (node (node (lf 26939175837705) (lf 15772319828) (lf 26939175837705) (lf 26939175837705)) (lf 35737416572945) (lf 132505178546321) (lf 3326229)) (node (lf 18143619768341) (lf 16711622809) (lf 193520556802080) (lf 3244363)) (node (lf 35736342732817) (lf 1432179320012783646) (lf 2056427) (lf 136349106503696))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128655344124076) (lf 7969930299079227113608) (lf 1153060609606910140)) (node (node (lf 7748434236364146507923) (lf 16108052592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 990910679573217476) (lf 3359007)) (node (lf 119309428072601) (lf 12685107355) (lf 131407277777095) (lf 3490145)) (node (lf 1351717) (lf 11806208975238779502624) (lf 9298240007368015970476) (lf 131951596797976)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274616862) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745435815) (lf 1630403) (lf 132507192107217)) (node (node (lf 92919001325701) (lf 13423370312) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 15906513101) (lf 141304224751857)) (node (lf 99516339626131) (lf 103916265447589) (lf 136903762026697) (lf 3391797)) (node (lf 85837127663781805736230924) (lf 68723570745373) (lf 66527500509225) (lf 3449251))) (node (node (node (lf 4630814725) (lf 12885426211) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929608) (lf 13758931077) (lf 1859763)) (node (node (lf 95117487743109) (lf 16913031292) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 53331750412305) (lf 3482023)) (node (lf 17044108140563) (lf 101167016493206) (lf 68725987057693) (lf 3547567)) (node (lf 1318945) (lf 139100905971869) (lf 15638012073) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 116559507521576) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034107016) (lf 57729796874309) (lf 16980598971)) (node (node (lf 97317584773257) (lf 15435874400) (lf 97317584773257) (lf 97317584773257)) (lf 91882494582086001678942224) (lf 1745107) (lf 3375385)) (node (lf 1261025489527685140) (lf 136901614280873) (lf 1892579) (lf 3178833)) (node (lf 53328528744465) (lf 1581247) (lf 13429734148749316948012) (lf 10200834072))) (node (node (node (lf 40134925950983) (lf 15772057652) (lf 40134925950983) (lf 40134925950983)) (lf 3288702989) (lf 8560262142083443753096) (lf 17249034479)) (node (node (lf 46730922074131) (lf 16913358972) (lf 46730922074131) (lf 46730922074131)) (lf 7084346957107568115856) (lf 990910679573102740) (lf 3227941)) (node (lf 7969822190145161576596) (lf 16845856923) (lf 131407143297191) (lf 3178861)) (node (lf 10773096719422698307588) (lf 106115691421857) (lf 16175194343) (lf 10469269532)))) (node (node (node (node (lf 1204359) (lf 1597470) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 46734412161093) (lf 141303419347121)) (node (node (lf 110511187435657) (lf 1597536) (lf 110511187435657) (lf 110511187435657)) (lf 3288719375) (lf 13758931085) (lf 1157563659344281792)) (node (lf 99516339658901) (lf 828761849185206420) (lf 1117012018828214424) (lf 3522869)) (node (lf 103914386186381) (lf 139101174472891) (lf 15638257833) (lf 3187075))) (node (node (node (lf 13221568645) (lf 14227767331) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 56630151028807) (lf 25099698278)) (node (node (lf 112711552868493) (lf 13422649416) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688745) (lf 53331750363153) (lf 3211529)) (node (lf 10268893331) (lf 12416622761) (lf 121510330736797) (lf 3227975)) (node (lf 18144022437905) (lf 9298023808194401632412) (lf 136904835670185) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 15771959336) (lf 11208302727) (lf 11208302727)) (lf 483375) (lf 12101532526851584983048) (lf 208915598770268)) (node (node (lf 7674638256168252850316) (lf 16643981408) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 51132995510293) (lf 3490073)) (node (lf 88520954929301) (lf 136902151184537) (lf 129757943185604) (lf 3490133)) (node (lf 106113677893785) (lf 1581121) (lf 16175177901) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 1925325) (lf 2105535)) (node (lf 46731190542357) (lf 12550840499) (lf 14564253847) (lf 3424553)) (node (lf 17044376608787) (lf 35738222026781) (lf 1071984270166769830) (lf 3342701)) (node (lf 11611218085) (lf 141300197695649) (lf 1080995317913796782) (lf 10469531676)))) (node (node (node (node (lf 1089541) (lf 15435874334) (lf 1089541) (lf 1089541)) (lf 1035923583082487942) (lf 117111747322053) (lf 8892402629997261095088)) (node (node (lf 7379382255801213173892) (lf 1925187) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702671) (lf 8707854109071898083468) (lf 3227907)) (node (lf 117110136316053) (lf 12416606359) (lf 68725987057755) (lf 3211583)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 136904835915977) (lf 3441021))) (node (node (node (lf 11074183301) (lf 16107044899) (lf 11074183301) (lf 11074183301)) (lf 101716705222821) (lf 15503794375) (lf 141303956185273)) (node (node (lf 43432789811215) (lf 138551887888456) (lf 43432789811215) (lf 43432789811215)) (lf 26941055115281) (lf 101553901283135817486237712) (lf 3490065)) (node (lf 1253527) (lf 12953526425) (lf 138553297895580) (lf 3457353)) (node (lf 53328528793617) (lf 35738356146207) (lf 909419) (lf 9664462864))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 128106595147973) (lf 1711436585126035516)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 186922681532436) (lf 3391773)) (node (lf 119307280507017) (lf 4228358203) (lf 129757942939812) (lf 3375457)) (node (lf 105563922071704) (lf 35738221944865) (lf 16980484301) (lf 10201333784))) (node (node (node (lf 84122371432583) (lf 12885688384) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 5436448781) (lf 1958079)) (node (lf 46732801187861) (lf 12550824083) (lf 1630359) (lf 3162411)) (node (lf 32437673615379) (lf 35738221977629) (lf 62129454243913) (lf 3457393)) (node (lf 12148121765) (lf 9445602264933595545760) (lf 62129722695761) (lf 10469769244))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 565315) (lf 13577312605488510795824)) (node (node (lf 84122371432581) (lf 136352327729216) (lf 84122371432581) (lf 84122371432581)) (lf 12684992653) (lf 7315496973) (lf 17249018097)) (node (lf 86321931657363) (lf 169328347742228) (lf 16711885001) (lf 3178801)) (node (lf 1286173) (lf 33538661785629) (lf 66528037642313) (lf 3309943))) (node (node (node (lf 4630618117) (lf 16912449566) (lf 4630618117) (lf 4630618117)) (lf 10920688686960707141640) (lf 13490495621) (lf 2056403)) (node (node (lf 9887797121270329483268) (lf 16643981379) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 53331750412361) (lf 3350935)) (node (lf 6641530511650192507012) (lf 12819161239) (lf 53332555767837) (lf 3473729)) (node (lf 34636696870935) (lf 139101174472861) (lf 16175145129) (lf 83572547584016))) (node (node (node (lf 1543577607) (lf 11274838056) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 1646665) (lf 136904768684216)) (node (node (lf 82209907429036952849072136) (lf 131955623329876) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446953) (lf 131955422757064) (lf 3211543)) (node (lf 18143619751945) (lf 106115288703145) (lf 1585320401323032608) (lf 3293515)) (node (lf 53328528777233) (lf 12953575611) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 12080382004) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 8560226109437932765320) (lf 1153060609606779068)) (node (node (lf 1220629) (lf 16643981419) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 990910679573217428) (lf 3522847)) (node (lf 119309428007049) (lf 16845873339) (lf 131407277777063) (lf 3514795)) (node (lf 29140078370853) (lf 1441187619047604256) (lf 1957999) (lf 136349643374616)))) (node (node (node (node (lf 1106053) (lf 12080021534) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 1728707) (lf 132507192107185)) (node (node (lf 110511187370117) (lf 14227767363) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 14027432077) (lf 141304224751809)) (node (lf 117108525670547) (lf 101716973625493) (lf 119311307448473) (lf 3424565)) (node (lf 88521223397525) (lf 95509714816837451367415836) (lf 16175145191) (lf 3473785))) (node (node (node (lf 9463472261) (lf 548899) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331913224) (lf 14295801989) (lf 1728691)) (node (node (lf 112709673787525) (lf 116561655005256) (lf 112709673787525) (lf 112709673787525)) (lf 1450033) (lf 53331750395977) (lf 3514795)) (node (lf 17044108140551) (lf 104465954029718) (lf 68725718556749) (lf 3178821)) (node (lf 18144022470681) (lf 139100905906333) (lf 136905372803273) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 11275075624) (lf 4765048839) (lf 4765048839)) (lf 368675) (lf 57729796874249) (lf 2056379)) (node (node (lf 6493974569610265067656) (lf 876640) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783081) (lf 14295916691) (lf 3408153)) (node (lf 1261021641035644936) (lf 136901614280857) (lf 15235326117) (lf 3244369)) (node (lf 53330676293657) (lf 12953575599) (lf 13429788191944845393964) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 131953475846196) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 876621) (lf 2105595)) (node (node (lf 46732801122323) (lf 136355548954736) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320616) (lf 1777875) (lf 3309861)) (node (lf 7969822186296669536392) (lf 9224227824150620029082) (lf 1071984270166999238) (lf 3195245)) (node (lf 10773132750418740527108) (lf 106115691323553) (lf 132507192058031) (lf 92369446043676)))) (node (node (node (node (lf 1597575) (lf 13422362654) (lf 1597575) (lf 1597575)) (lf 11745419399) (lf 46734143692805) (lf 141303419314353)) (node (node (lf 110512261177481) (lf 15435874371) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 15906611405) (lf 3162371)) (node (lf 117108525703317) (lf 846776247694688404) (lf 190221686366234) (lf 3391803)) (node (lf 103914654638229) (lf 103916399665309) (lf 136905372803303) (lf 3219847))) (node (node (node (lf 10000375941) (lf 786467) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 43435608825863) (lf 2039929)) (node (node (lf 112711552966797) (lf 15772221512) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 62127843385361) (lf 3178765)) (node (lf 10268893331) (lf 12416622745) (lf 139103053717661) (lf 3342663)) (node (lf 35736342749209) (lf 9298010295745849426076) (lf 9150666052579047833768) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 131952670539816) (lf 13355786375) (lf 13355786375)) (lf 876591) (lf 12101532530700077023240) (lf 208915598770236)) (node (node (lf 7674638256168252850312) (lf 16912449632) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607919) (lf 186923151433796) (lf 3522841)) (node (lf 88520954929289) (lf 136901614182553) (lf 129757943185572) (lf 3539285)) (node (lf 106113677893777) (lf 35738356260913) (lf 139104396091597) (lf 13087473688))) (node (node (node (lf 40134926016521) (lf 13087801408) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 15705145538) (lf 2056431)) (node (lf 29138736029701) (lf 12148170899) (lf 1728711) (lf 3457321)) (node (lf 32437673631771) (lf 68723839311931) (lf 1071983720075411622) (lf 3285391)) (node (lf 99517145063557) (lf 141300197630113) (lf 1974385) (lf 13087506460)))) (node (node (node (node (lf 872488965) (lf 876574) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 13758963909) (lf 9445818464107209818288)) (node (node (lf 7379454317793297612932) (lf 1597547) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040468655) (lf 7449747535) (lf 3252619)) (node (lf 99516339626117) (lf 12819308711) (lf 53332555816989) (lf 3277119)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 136904835915945) (lf 3473789))) (node (node (node (lf 13221666949) (lf 16643981347) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 13490512007) (lf 141303956054201)) (node (node (lf 96216999387271) (lf 14227865684) (lf 96216999387271) (lf 96216999387271)) (lf 62125695672361) (lf 132505178579145) (lf 3522833)) (node (lf 1237139) (lf 16711688377) (lf 138553297830044) (lf 3490121)) (node (lf 53330676293663) (lf 1432179870104240174) (lf 1941739) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 110514274869385) (lf 139105067180253)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 1531274456545656852) (lf 3440925)) (node (lf 88520954912905) (lf 4228341787) (lf 1892455) (lf 3408225)) (node (lf 105563922071696) (lf 11806208975238779502624) (lf 16980484269) (lf 126454038577176))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 6241755205) (lf 140754267521214)) (node (lf 46732801122309) (lf 1482805) (lf 118761350283414) (lf 3244331)) (node (lf 10404369013426366930962) (lf 68723839311925) (lf 62129454243881) (lf 3482023)) (node (lf 11611185285) (lf 9445602264933595480224) (lf 62129722695729) (lf 126454307012636))))) (node (node (node (node (node (lf 286725) (lf 138548935098396) (lf 286725) (lf 286725)) (lf 56627600613383) (lf 581699) (lf 13577312605488242360368)) (node (node (lf 92918464454789) (lf 138551351017536) (lf 92918464454789) (lf 92918464454789)) (lf 15906349229) (lf 14027432133) (lf 17249018049)) (node (lf 99516071190675) (lf 1387141674136010772) (lf 14564270233) (lf 3211569)) (node (lf 51131384569877) (lf 68723570810925) (lf 66528037642281) (lf 3408249))) (node (node (node (lf 2483200005) (lf 11274616867) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331929636) (lf 14295867589) (lf 2056371)) (node (node (lf 9887797121271134789636) (lf 16644595832) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 62127843434569) (lf 3416479)) (node (lf 7822230220957683957892) (lf 104465954128038) (lf 68725987057741) (lf 3506497)) (node (lf 10551681742394114621454) (lf 103915996946589) (lf 16712016073) (lf 85771570872336))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 8560118005452542083208) (lf 44535120453701) (lf 1153058409375531192)) (node (node (lf 82209907429036952849055752) (lf 136353669906516) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695639569) (lf 114912656949392) (lf 3227927)) (node (lf 10330320810210796666888) (lf 136902151184565) (lf 193520556703776) (lf 3342667)) (node (lf 53330676293661) (lf 12953575611) (lf 68727060930637) (lf 85772107743256))) (node (node (node (lf 22541666164743) (lf 126455917625396) (lf 22541666164743) (lf 22541666164743)) (lf 3288703013) (lf 8560262138234951729288) (lf 1139548160517701820)) (node (node (lf 15944596496403) (lf 16644923512) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607913) (lf 972894631594852500) (lf 3178789)) (node (lf 6789122479188201341064) (lf 16845889723) (lf 128108608413863) (lf 3539297)) (node (lf 29139809902597) (lf 1441187618913386528) (lf 62129856897103) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 12885426206) (lf 1204357) (lf 1204357)) (lf 11342766215) (lf 1859779) (lf 132507192074417)) (node (node (lf 110512261111941) (lf 14228676692) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 14832738501) (lf 141304224686273)) (node (lf 117110136283283) (lf 846777897163571364) (lf 136903762026649) (lf 3473717)) (node (lf 103914654638235) (lf 106115557187765) (lf 16712016103) (lf 3506553))) (node (node (node (lf 10000343173) (lf 1597475) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 7822338331541218279556) (lf 137454121795762)) (node (node (lf 95118293082253) (lf 13422559304) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 62128917192781) (lf 3547567)) (node (lf 1252013892092182534) (lf 104465551376534) (lf 68725718556701) (lf 3227973)) (node (lf 35736342749213) (lf 7084401006900703232156) (lf 136905372803241) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 126455112319016) (lf 9597689991) (lf 9597689991)) (lf 483373) (lf 12101532530700077023300) (lf 2072701)) (node (node (lf 7674566190327676371080) (lf 1925216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 1728659) (lf 3424537)) (node (lf 1261025489527685128) (lf 106115288604825) (lf 15906709669) (lf 3391829)) (node (lf 53330676293649) (lf 1564859) (lf 16980517101) (lf 98966247473176))) (node (node (node (lf 40133852209157) (lf 136351522422836) (lf 40133852209157) (lf 40133852209157)) (lf 4094009381) (lf 12175328519692063703106) (lf 2105583)) (node (node (lf 15944596496389) (lf 138554572243056) (lf 15944596496389) (lf 15944596496389)) (lf 8855234388183685070992) (lf 1777863) (lf 3227943)) (node (lf 7969822190145161576584) (lf 1548349) (lf 1071984270166999206) (lf 3244397)) (node (lf 99517413531813) (lf 106115557105825) (lf 16175194287) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 14227767326) (lf 1597587) (lf 1597587)) (lf 15503581351) (lf 11953832472922519257092) (lf 9445818464107210014928)) (node (node (lf 110512261243017) (lf 15436636262) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 14832738445) (lf 3187075)) (node (lf 99516071190661) (lf 846777897163456660) (lf 1810525) (lf 3178813)) (node (lf 103914386137229) (lf 139100906021045) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 11074117765) (lf 15435874339) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 56629748359175) (lf 25233924200)) (node (node (lf 918828892453707908) (lf 131954818023496) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446959) (lf 62128917192721) (lf 3244301)) (node (lf 10268893319) (lf 16711622837) (lf 139103053652125) (lf 3408201)) (node (lf 53328528793625) (lf 1564735) (lf 1925227) (lf 109960827043856))) (node (node (node (lf 10134610055) (lf 136350717116456) (lf 10134610055) (lf 10134610055)) (lf 10994736881380318609442) (lf 12101532530700077006856) (lf 208915598639164)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 1531274456545656852) (lf 3277083)) (node (lf 119307817394327) (lf 9150449853405299277976) (lf 127558517031076) (lf 3391835)) (node (lf 106113677861009) (lf 35738356260897) (lf 139104396091565) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 109964048269376) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 1679437) (lf 16846282943)) (node (lf 46730922074117) (lf 1532083) (lf 1728663) (lf 3506473)) (node (lf 50029859676187) (lf 68723570860085) (lf 1908841) (lf 3408241)) (node (lf 12148088997) (lf 7121298999747529801888) (lf 62129856946257) (lf 109961632350236)))) (node (node (node (node (lf 1409359877) (lf 1925150) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 112713432342661) (lf 9445818464106941382832)) (node (node (lf 7379454317793767399558) (lf 1925315) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12819226791) (lf 5436465167) (lf 3260675)) (node (lf 117108525670533) (lf 12819308695) (lf 68725718605909) (lf 3350935)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 128108608430249) (lf 3506557))) (node (node (node (lf 13221798021) (lf 16912449571) (lf 13221798021) (lf 13221798021)) (lf 101716168319113) (lf 127007083520135) (lf 140754200363224)) (node (node (lf 11678122127) (lf 126458065109076) (lf 11678122127) (lf 11678122127)) (lf 35737416605713) (lf 114912724066449) (lf 3227925)) (node (lf 1237127) (lf 12416524441) (lf 193520556802128) (lf 3539273)) (node (lf 35736342732825) (lf 1432179870104240158) (lf 1958123) (lf 15771762704))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 128106595147913) (lf 139105067180221)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 1531274456545656852) (lf 3490077)) (node (lf 101715631349909) (lf 1414164371881811994) (lf 61029808136231) (lf 3440993)) (node (lf 303139) (lf 1441187619047702576) (lf 15906480301) (lf 10201423896))) (node (node (node (lf 92919001325703) (lf 12885778496) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 7315497029) (lf 17249050873)) (node (lf 83417800140907063963435012) (lf 33538661720085) (lf 14564368585) (lf 3260715)) (node (lf 10404369013426501148690) (lf 35738221912093) (lf 66527500755017) (lf 3506545)) (node (lf 12148056197) (lf 9445602264933327044768) (lf 62129722499121) (lf 10469859356))))) (node (node (node (node (node (lf 286739) (lf 286750) (lf 286739) (lf 286739)) (lf 10847144907794593103878) (lf 1614019) (lf 13577312604388730732592)) (node (node (lf 110510650499205) (lf 13422362691) (lf 110510650499205) (lf 110510650499205)) (lf 15906218125) (lf 14832771277) (lf 17248952513)) (node (lf 117108257235091) (lf 1387141674136010772) (lf 16711884953) (lf 3326257)) (node (lf 85837127663781805736280084) (lf 68723570810909) (lf 62129453998121) (lf 3424633))) (node (node (node (lf 4630683653) (lf 12080021539) (lf 4630683653) (lf 4630683653)) (lf 10920940888539839889416) (lf 117111747289221) (lf 1859795)) (node (node (lf 86321394720901) (lf 16912449603) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 62128917192783) (lf 3449251)) (node (lf 1237015) (lf 104465954128022) (lf 53332555702301) (lf 3522881)) (node (lf 10551816850933027094542) (lf 139100905971885) (lf 16712016041) (lf 9663922192))) (node (node (node (lf 2617368583) (lf 109962437656616) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 44535120453641) (lf 2072827)) (node (node (lf 88520417992841) (lf 138552693194836) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446929) (lf 131955422757008) (lf 3277079)) (node (lf 10330320810210796666888) (lf 101716973658265) (lf 1585320401323032608) (lf 3359055)) (node (lf 35736342700049) (lf 12953575599) (lf 68727060930605) (lf 10200793112))) (node (node (node (lf 40133852209159) (lf 12080472116) (lf 40133852209159) (lf 40133852209159)) (lf 4094042157) (lf 8560262142083443769480) (lf 1153060608667254972)) (node (node (lf 29138736029715) (lf 16912449643) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607889) (lf 990909030104334484) (lf 3195173)) (node (lf 7969714099905612644488) (lf 12550824091) (lf 127008828350631) (lf 3359079)) (node (lf 29140078338053) (lf 106115691421873) (lf 62129856897071) (lf 10469228572)))) (node (node (node (node (lf 1597573) (lf 548894) (lf 1597573) (lf 1597573)) (lf 15503532199) (lf 1613893) (lf 141303419347153)) (node (node (lf 92919001391241) (lf 786499) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 15906480325) (lf 141303956250817)) (node (lf 86321931657349) (lf 846777897163571348) (lf 136903761928345) (lf 3506485)) (node (lf 86322065875085) (lf 106115557187741) (lf 15638257865) (lf 3539321))) (node (node (node (lf 11074084997) (lf 13422362659) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 1630279) (lf 991335)) (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 62128917192777) (lf 3178761)) (node (lf 1252017190627065862) (lf 12953526453) (lf 139103053717709) (lf 3293509)) (node (lf 53328528793629) (lf 9298023808194401697964) (lf 132506789159081) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 11275165736) (lf 10134560903) (lf 10134560903)) (lf 876589) (lf 12101424440460528091144) (lf 68726792364093)) (node (node (lf 7674638247921714299016) (lf 16107044960) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 1744981) (lf 3473689)) (node (lf 1261025489527668744) (lf 136902151184553) (lf 15906414757) (lf 3424597)) (node (lf 88521223381137) (lf 1564847) (lf 16175177933) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 3020201997) (lf 1679555) (lf 17248936127)) (node (node (lf 29139004497941) (lf 138555109113976) (lf 29139004497941) (lf 29139004497941)) (lf 1482931) (lf 1777815) (lf 3408169)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 1044962122311188646) (lf 3309933)) (node (lf 95119098552453) (lf 141300197728433) (lf 16040911023) (lf 105563585773596)))) (node (node (node (node (lf 106662426886276) (lf 786462) (lf 106662426886276) (lf 106662426886276)) (lf 15503515783) (lf 11953868503918561476612) (lf 9445818464107210014896)) (node (node (lf 6198790635083801870468) (lf 876611) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 15906480269) (lf 3195139)) (node (lf 117108257235077) (lf 12416606375) (lf 53332555817045) (lf 3277117)) (node (lf 121506572181645) (lf 139100906021021) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1925155) (lf 13221601413) (lf 13221601413)) (lf 101716168335497) (lf 12027736546106338197510) (lf 141303956185305)) (node (node (lf 25840603766799) (lf 136352864600136) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605737) (lf 101553310987325458780586000) (lf 3293453)) (node (lf 10268893319) (lf 12953526441) (lf 121510263619740) (lf 3424585)) (node (lf 35736342749201) (lf 35738356244511) (lf 893035) (lf 116557896908816))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 119310502125765) (lf 1711436585126035516)) (node (node (lf 1543675923) (lf 15772467302) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 186923151433748) (lf 3293467)) (node (lf 101715094462601) (lf 1531963) (lf 129757540286628) (lf 3318163)) (node (lf 88521156264080) (lf 35738356162593) (lf 132507057627309) (lf 116558433779736))) (node (node (node (lf 79791760605864921497911300) (lf 116561118134336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 6241787981) (lf 2056383)) (node (lf 46732801155093) (lf 1466515) (lf 14161600663) (lf 3522857)) (node (lf 50031738724379) (lf 35738221977645) (lf 66528037642343) (lf 3441009)) (node (lf 11342749829) (lf 9445602264933595545776) (lf 62129856716849) (lf 116558702215196)))) (node (node (node (node (lf 2483101701) (lf 16107044894) (lf 2483101701) (lf 2483101701)) (lf 57727649128485) (lf 14295834821) (lf 9445818463007429755056)) (node (node (lf 7379454317793767399556) (lf 16107044931) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11745419407) (lf 12322920481182758518798) (lf 3293443)) (node (lf 117110136348821) (lf 12416508055) (lf 53332555767885) (lf 3408193)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 16712081641) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 15503777927) (lf 140754200363192)) (node (node (lf 11678113926) (lf 14227955796) (lf 11678113926) (lf 11678113926)) (lf 62126769446957) (lf 132505178579089) (lf 3277077)) (node (lf 1253401) (lf 16711622825) (lf 1585320401323032608) (lf 3162443)) (node (lf 53328528777241) (lf 1432179870104141854) (lf 1925347) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 8560262142083443769540) (lf 1153060609606910172)) (node (node (lf 10403111059) (lf 16107044971) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 121510330671253) (lf 3522845)) (node (lf 119307817394313) (lf 12819341499) (lf 13208364209916567142438) (lf 3473761)) (node (lf 319523) (lf 1441187619047702560) (lf 139104127393965) (lf 15771828248))) (node (node (node (lf 110511187370119) (lf 15772155968) (lf 110511187370119) (lf 110511187370119)) (lf 11611185293) (lf 5167947789) (lf 17249050865)) (node (lf 83418980732527781374738436) (lf 169328817643556) (lf 16711885013) (lf 3309867)) (node (lf 12483526811) (lf 68723839311917) (lf 66527500754985) (lf 3539313)) (node (lf 810742502202318980) (lf 9445602263833815416992) (lf 13577312605488510992464) (lf 15771861020))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13d631584f50659 0x1b34478c7890eb9 0xc9a47ac54111e7 0xf2c13048f785de) (w 0x3dc18043c5878a 0x23ee3cb879491f3 0x150432888fd8eb6 0x8dc11983f491ff)) (q (w 0x8de314856c8467 0x602480c5cd0cbd 0x240e0cd819f06c2 0x138c01d810b002d) (w 0x191c32f490589c2 0x48421084e4920f 0x194447d87749213 0x3bc180490b8bfe))) (q (q (w 0x243e33e8906921b 0x21ba488c86d10de 0x22aa489c86b0b9a 0x231248ac50d0a1e) (w 0x245648a88b70a16 0x1f8c3ea85090fad 0x1e5c36c4915922a 0x191c34086628db3)) (q (w 0x1c2c3c486da922f 0x24663cb871e8db7 0x246e342867d1109 0x245a48ec6470cc5) (w 0x19f431e491f873a 0x1c2e3c4870a9243 0x22b2491c5770c09 0x10ec03049258a0a)))) (q (q (q (w 0x23bc3408882924f 0x1e5c3a649299236 0x2102496c75b1257 0x1f3a497c339067a) (w 0x24be49787cb066e 0x10e4498c20f0add 0x24d621c856e9267 0x1f6c3ea89330f95)) (q (w 0x24e63b18760926f 0x24f62a2893b8e4a 0x2464384493f87c2 0x250e49c85429283) (w 0x24da4a2c7090605 0x1f6c3ea87cb0b3a 0x251e21c84fa926f 0x13824a4c7890e9d))) (q (q (w 0x1c941f1494b8832 0x253e3238660929b 0x1fda322c5ab0c89 0x9824a8c7ed0232) (w 0x1064274495385ae 0x14542e1866492ab 0x212408c883e92af 0x256e2d8864292b3)) (q (w 0x19824aec5cd0ccd 0x1aac36e495f8c4a 0x1bfc3ab87428d57 0xca236ec25508da) (w 0x10ec00b4961841a 0x954351870092c7 0x259626484e28e03 0xfe24b3c2f7064d))))) (q (q (q (q (w 0xed41f149698792 0x1b163c086c492d7 0x2544088811310c1 0x25b629984e292a3) (w 0xc3a4b7c53108e5 0x24ec1f1497185de 0xcf441f49738a8a 0x121423349758666)) (q (w 0x9d4130497788ca 0x25ee3cb870892f3 0x199a452c8a5002d 0x1c3a4bec5350ba6) (w 0x26063a8897f8ec6 0x13a24c1c92d0a8d 0x261620c85310216 0xc3a4c3c2f7002d))) (q (q (w 0x82419549898752 0x26361e682609317 0x263e352874d09b1 0x13724c8c94107c9) (w 0x1d8c3a844dd9306 0x264e33e863e8ea3 0x21e24b1c40912c5 0x170c333499583a2)) (q (w 0x26663c48786932f 0x24ac3c2499b8e42 0x1d9e3d08766933b 0x9524cfc62b0651) (w 0x261c19446ff8dfe 0x11ca4c3c20f087a 0x4440b749a1891a 0x204640880169347)))) (q (q (q (w 0x26224d2c5290311 0x1c2c3cc498985de 0x269e32a83010e17 0x3bc4d4c529070e) (w 0x24164b789049357 0x19524b7c7890f31 0x26be18389ad8e16 0x11cc249848d0aa1)) (q (w 0x109423949b19166 0x22ac26489b109c2 0x159c2b284091166 0x26ce29486549363) (w 0x13924dac53112a9 0x250418049b7883e 0x26ee04881669373 0x138a4dec09102d9))) (q (q (w 0x15424d0c4e51342 0xcd43e649bf8912 0x173c30c49c18682 0x19ac31649c38942) (w 0x271e2648317138b 0xfd24e4c42509c1 0x21da4e5c29d052a 0x24643ca49cd8d0a)) (q (w 0x1bba4e7c3df1233 0xbfa4e8c7090f2e 0x1e2439049d38e16 0x123c2f049d58de2) (w 0x276620f855493af 0xbfa4edc4e90072 0xe1c29489dd935a 0x278601789d893bf)))))) (q (q (q (q (q (w 0x27224f1c3170c59 0x271c32149e58a5e 0x271e2b285670c7a 0x24124f3c1bb0f8d) (w 0x27a602f84090992 0x154a4f5c40f0899 0x1e2439b49ed83c2 0x114c4f8c75d13df)) (q (w 0x1e8a4fac54513e7 0x1e0434c49f780e6 0x15424fcc0090df6 0x11344fdc5c3081e) (w 0x1cac20b49fd8ca2 0x27fe236873f0d2a 0x15442aa82810bc1 0x9ec14082489403))) (q (q (w 0xe9c1304a038bc2 0x281e3c486f0940b 0x2812504c51509cd 0x170c3294395872a) (w 0x1a943ca8654940b 0x283647e86549417 0x10ac5004a0f8a8e 0x284e1bd82fe9423)) (q (w 0x285635287950ca5 0x271a50bc2ef0621 0x1e5c39a49c789fe 0x24b42694a198e9a) (w 0x11344fd86069437 0x83c3e585870586 0x28762ec855093f7 0xc3250fc5d90aa5)))) (q (q (q (w 0xeac1304a2183f2 0x7d42a94397872e 0x1a8635186a09447 0x1cfa351c2f301c1) (w 0x289623686b30f22 0x155413d861113ad 0xd240fa85530492 0x1a943a684d28693)) (q (w 0x275e08480168c23 0x1052513c2f50c59 0x982395c6950e56 0x46c4c44a2985ea) (w 0x1f2c2c389fc9457 0x159421787e5041e 0x1d6c35287950ace 0x14f43ae86a70e6e))) (q (q (w 0x27f634187e1095e 0x27f434589fb0f9d 0x1a9c35487370ef2 0x12bc29e875d0ebe) (w 0x1f842b38565085e 0x7842aa46a98d06 0x1aa421c87d48e6f 0x148433e87e48d53)) (q (w 0x1aa64e387d70d52 0x271e29180f909ad 0x151a4fdc40f0aa9 0xf0c1fc48fd91fa) (w 0x28b6276863c93fb 0x1aa63548a2f8aca 0x28c62a0893b07bd 0x1942496c92d0a81))))) (q (q (q (q (w 0x135c3a786a70f32 0x273e4e786549467 0x2506180894107bd 0x151a51ac0f709ad) (w 0x175c2394a37895e 0x150251cc4090c2e 0x28f61bd8a3b941a 0x28fe30e827b0c29)) (q (w 0x982520c4ff0c79 0x24643294a438c96 0x291e1bd83e5148b 0x1cea524c5c70ca5) (w 0x292e37a873b8ec6 0x161c257822908a6 0x1ab43694a4d8586 0x1512527c14f0da7))) (q (q (w 0x2fc0694a51896a 0x295607887ec94a7 0x23e252bc9490f31 0x2252cc37b135a) (w 0x269a34cc69b0d32 0x7842ac469b86f6 0x297647a814e94b7 0x18fa52fc1c90a8d)) (q (w 0xdb432a4a61866a 0x1a9c3a784d294c7 0x1d3e23e86508d4f 0x1cfc34a87690b91) (w 0x28a41934a6588da 0xbbc1864a67842a 0x1bc647886f094d3 0x1ab437b48f18a8e)))) (q (q (q (w 0x151c4f8844e8def 0x29ae1058260889f 0x29b6257858708a5 0x3dc1814a6f80ea) (w 0x1ab6356871094e3 0x29a2388c9f904a9 0x123c21649f983f2 0xd242a985550062)) (q (w 0xcd450b434983ea 0x29d64f8854694e7 0x1d425781c9089d 0x21d442088810f5e) (w 0x23c6478822294ef 0x29343df82c10962 0x23c253cc1cb00ea 0x1ed4161806f096a))) (q (q (w 0x23c60e58a79116a 0x1eac2578071089d 0x72c478884710a6 0xa7c14a80cf14ee) (w 0x192c342868304c2 0x11c424284910c5a 0x10b404d84cd05e6 0x7840fa81f9002e)) (q (w 0x15442a9840f007a 0x17c100842f0812 0x211c2578852889f 0x12460e588f10a8e) (w 0x22043d784af14bd 0xa54067849110ea 0x98424b8489053e 0x1a14341864b0bc2))))))) (q (q (q (q (q (q (w 0x1a943ad85bb0402 0xbcc31686510f2a 0x7f400b809b099a 0x10bc20481e103f2) (w 0x12462e1864d00be 0x123c216803b14e5 0x16ec1a484910aaa 0xd263268409089e)) (q (w 0x21aa227c0f71289 0x124603a8859149a 0x13543cac1e113f5 0x113e07b874d089e) (w 0x53c53681cb1101 0x113c35286cb0e6a 0x148403a849101ee 0x210452c883e889f))) (q (q (w 0x217c52c88748923 0x1a143418491089e 0xbe4316444f8a42 0x1d3426b42f98c96) (w 0x1d363ad87358d4a 0x83c22748f18a8e 0x1594100842f0692 0x10e426786a90ace)) (q (w 0x11321a4ca2f0a42 0x1bec12a444f895e 0x1d063a0846c8df7 0x9824a2c38d04c1) (w 0x196252fc3a50726 0x1dec3bc4a779232 0x181c53cc75f0ef3 0x1a0c4764a7b8a8e)))) (q (q (q (w 0x1d45264a7d8cfa 0x29341078856949b 0x22e4516891b14fa 0x10e42b28201085e) (w 0x1e5c3654a7f8cfa 0x29fc5164a818e12 0xe41874a7f8aca 0x2a1613e830e9507)) (q (w 0x1b3c39cc77b0e71 0x295607b8a54950f 0x53a544c0ad0511 0x286426c4a8b950e) (w 0x12bc25a87b4951b 0x2a4619a8a68951f 0x2a4e03a80710f55 0x2a2e03a8a8b14d9))) (q (q (w 0x53c54ac8f30a8d 0x2a6619a88f6952f 0x136254dc5db0aa5 0x6fc3f74a9d881e) (w 0x24ac3654a9f8396 0x134a551c4d91543 0x1a4c0044aa58a3e 0xd2453f46958d2a)) (q (w 0x148c26b43498d52 0xc3c01c89d694ff 0xbbc19a8a5f1522 0x1bce3bd86f293af) (w 0x1cac349477b8d9e 0x148c2a046938012 0x2a9e0df85408e57 0x1c7a521c5c11485))))) (q (q (q (q (w 0x2aae1f28aa99416 0x29c2556caa109ad 0x8544eb4aaf83ba 0x103c39b8a7093af) (w 0x1e243664ab189b2 0x5243c4c7210d9b 0x19ea55ac3e31567 0x15a418d8ab78c8e)) (q (w 0x2ae633e85650c7e 0x190a55dc42b0aa9 0x159419a8abd89fe 0xe042948aaa957f) (w 0xd8c1d84ac18396 0x1a0c4614363850a 0x28bc56082c31587 0xd2455f88c70d52))) (q (q (w 0x83c4244ac19572 0x2b061a48abf1582 0x230456089d70fed 0x2afc1a4840900be) (w 0xd2455f8a2f139a 0x22ac20d847293af 0x10bc20489cd149a 0x28bc46086a90402)) (q (w 0x21242e185510692 0xd242b28567041e 0x28bc1e889cc949b 0xb0c5234abf8692) (w 0x2afc43b81cb1583 0x2ae4463820f1092 0x1aa41a489d710c2 0x3cc0a74a4d949a)))) (q (q (q (w 0x28bc5268ac2957f 0x24143f74a4d8692 0x1c24180490590fe 0x2b163ad8ac38d4a) (w 0x27a2563c3b51281 0x25fc18049e989fe 0x2b260a4897f8da2 0x522543ca870299)) (q (w 0x14a453a4acb81ce 0x2b3e17080d0959b 0xe1c0a78a0b0d95 0x1d454f80ef0a52) (w 0x132443a89e9120a 0x21fc420843909fe 0x1aa402f84090d0a 0x241648d820f149a))) (q (q (w 0x1cda568c42b09d1 0x1a943848307084a 0x3bc0a786cb08e6 0x27a403a880506f2) (w 0x23a442b84391172 0x2ae42b385650812 0x24140e5820f149a 0x14544e446a58d52)) (q (w 0x18b42e084731476 0x13fc2648643062e 0x29342b385650812 0x1a941bd86a90396) (w 0xbdc3164317920a 0x293c3b247098996 0x26842a080e30e6f 0x132419f883f00ea)))))) (q (q (q (q (q (w 0x14a4434840909fe 0x21a44f487ed037e 0x190c4d8831710de 0x275c55c86a909fe) (w 0x15945268a410692 0x18642e18656862f 0xb0c3d6886b0982 0x1e741f282ab0582)) (q (w 0x15043b087630e4a 0x72c3f685290702 0x21a441f885913d2 0xcfc4eb86a90ad2) (w 0xc5c28486430676 0xc021a4ca4d0aca 0x26ac35445698e1e 0xb0c40049a18692))) (q (q (w 0x276a4d8c6831556 0x5c21089b10a2a 0x268433587eb0e12 0xcfc2b3840913d2) (w 0x24141bd86a90396 0x1424321805f1482 0xd245268565062e 0x2aac16188e09343)) (q (w 0x4743ff49b18d06 0x26c428a852909d2 0x214438480170842 0x72c1bd89a10b82) (w 0x159c2048349120a 0xcfc02f8a410d52 0x159418b85090c86 0x1a944374317949a)))) (q (q (q (w 0x275c5268a41062e 0x151a18bc5651572 0x4fc4e043499276 0x1aa628686428d4b) (w 0x130a482c50f0c85 0x122e06980cb0916 0x269a261c983138d 0x28ea4c1c38701f2)) (q (w 0x135a4d0c37b0376 0x6bc51d49b181c6 0xd4c35449d7870e 0x27a61a086a893b7) (w 0xd9e1b483670c59 0x141c1b4c3410c85 0x293e14f80ca949b 0xf921b0c361075d))) (q (q (w 0x151c3b087630e4a 0x1d8616083e4875f 0x293255cc3870fdd 0x190a18bc3170aca) (w 0x1a943214ad38696 0xe644a24ad58a0e 0x2b5e13e83b0928b 0x18f256cc1fd0621)) (q (w 0x278c3214adb8a1a 0x159433584ed09e6 0xf92279ca2f0ace 0x132427245679566) (w 0xe040de83e48cd7 0x28be296898293c7 0x14b426b8a570ca9 0x1874244861694af))))) (q (q (q (q (w 0x2b7e14f80be95bb 0x161c114877b029d 0x1d41144ae180ea 0x135a572c58715c7) (w 0x2ba60788ae78a5a 0xfe41ff82dd0789 0x5cc0ba86dc95d7 0x2bbe2a4856e95db)) (q (w 0x286422a4af18b1a 0x29a41af83b09433 0x2a42579c0390236 0x13ea541c2ef1506) (w 0x2bde09d8af5899a 0x1ed257cc13b1149 0x18fa57dc07500de 0xe7c1304afd8b1a))) (q (q (w 0x103c2ab438f871e 0x51e556814695ff 0xca252bc0f114ad 0x15b2580c05d00be) (w 0x16643214b038a92 0x2c0414e82188b33 0x4e427d8329064e 0x2c1e1c38304960b)) (q (w 0xff41ff83c7071d 0x9841c789fc9613 0x27f658482df05a6 0x862011c0230145) (w 0xc941938295026a 0x5b401681689617 0x2c3e2c68642961b 0xc44187835f15ad)))) (q (q (q (w 0xed4093832695af 0xf1c16f82609623 0x2c4e1fc83ff0786 0x18723c3c96f0f0d) (w 0xf24192461d8b42 0x16242bf88ae92df 0x2c5e2e18556962b 0x25e258cc5cd0cc1)) (q (w 0x14c2b74979852e 0x2c7608c84e49637 0x155258fc5490ae5 0x103c22a4b218062) (w 0x2c962648b1c9647 0x15ba350c6a10011 0x1152593c5490b16 0xb4c4a24b2980e6))) (q (q (w 0x2cb610b83289657 0xffc1fe83c71289 0x17b42f4821887ff 0x2632597c67b064a) (w 0x9741d8498d879e 0x2cce15083249663 0x2cd632383cf0cf6 0xbbc47b829d0651)) (q (w 0x2ce621e8466966f 0x2b62542ca850621 0x1ca43934b3b822a 0x2cf614a832a8e4f) (w 0x23da59fc98d11ed 0x2cd41ca4b418792 0x290c33d4b3585de 0x1f0c16288ec9687)))))))) (q (q (q (q (q (q (q (w 0x14402b80ca968b 0x2d262cf863e968f 0x9825a5c05b0649 0x2b9a5a6c3a10722) (w 0x9741d94b4f81f2 0xa6c55b43b384ae 0x189433d4b51969a 0x2d562a4856a96a7)) (q (w 0x2cf61e38b3d07f9 0x1b8a5abc1a3030d 0x266c1f146e38e52 0x23741c087fa96b3) (w 0x16242c288b496b7 0xffc5958b1296bb 0x2cae310855687ff 0x17c256fc05715bd))) (q (q (w 0x102422045f18b7a 0x10b6203842c8883 0xd8a2f0c5bb0bc1 0xcbc5a043638cba) (w 0x2c962808b248cbb 0x17222e5c5b70b95 0x77c10345c98b6e 0x105e2018416840f)) (q (w 0x10da20ac4030829 0x7740f44437880a 0x7ae0ee81ea83d3 0x28e2541c3351505) (w 0x16ec5014a3984b6 0x261e20489869407 0x2d424ebc52913ad 0x1a7c00443ef87de)))) (q (q (q (w 0x1a5e34b80088d3f 0x952004c69d0011 0x1bf412a469d8df2 0xd76389835c84ab) (w 0x11b237cc73f08d9 0x1d1423646fd8e86 0x127e3a3849e88db 0x18c2289c7550a25)) (q (w 0x1e8437046318f06 0x127e3d0849e8dc3 0x144a1aec79706b9 0x1d8c35c45138f2e) (w 0x1b463b186d08d73 0x1aea36fc7290dbd 0x1e4434e46bb8e52 0x1be63c886f88d3b))) (q (q (w 0x1daa373c7930dcd 0x1e4c34b47138f26 0x1af63c086bc8d2f 0x1bb2374c7810dd1) (w 0x1e0439646ed8f02 0x1cb63c087308e53 0x952004c7730011 0x1d5c35b42558ee6)) (q (w 0x1b5e3ab86d68d6f 0x1a7a397c7570e5d 0x1d5c37e469f8eae 0x1b0638e86c08dfb) (w 0x5a383c71d0e0d 0x102c00b471d913a 0x101e20380168817 0x5a398c82d002d))))) (q (q (q (q (w 0x100400b473f9136 0x102620480168803 0x5a206c40d002d 0x211400b446f88de) (w 0x1d1644480168e87 0x5a3a3c88d002d 0x22a400b475590e6 0x1d8e45080168eaf)) (q (w 0x5a3b5c895002d 0x224400b47738fa6 0x1e0e42e80168f03 0x5a3c8c7b3002d) (w 0x5423940178fe6 0x3e0078472802b 0xcaa009c01308e5 0xf9c1f7447394ce))) (q (q (w 0xfbe58b865887cf 0x1e4e1bc837b1009 0x3c00980151149 0x4c4203479791ca) (w 0x4c445247a1826a 0xbcc18847b3826a 0x263419347d383ea 0x20b64cd83de8fe7)) (q (w 0x211608381170e85 0x21762cb85e90c2d 0x21ce17781f30621 0x22261bd83810fd9) (w 0x22362f48597046d 0x15b42e8820b1485 0x15242f4885d0cf6 0x83c2b6420b8b46)))) (q (q (q (w 0x152444ac5e91123 0xf2c1fe489b8b46 0xf9e5a683e7113b 0xfe2450c99105fd) (w 0x72c51b43e787ce 0x299e01c830c9153 0x137258bc4af08a9 0x2a8426a4b4181e2)) (q (w 0x13fc3204aa1829e 0x80c102871096a3 0x78410082248407 0xb7416882608e23) (w 0x129c256846c85bb 0x2d86084874696bf 0x181a5b1c0ed029d 0xf924abc54712ae))) (q (q (w 0x16e43004b658586 0x7741124b678b6e 0xb743e04b6983be 0x243634b6b91ca) (w 0x1dbc2e546c7825e 0x1bcc3c54b6d8dfa 0x145c2694b6f8c6a 0xef412883be96e3)) (q (w 0xef628b854084a3 0xefe07481290291 0x15025b9c32f14d1 0x95438b4b758e9a) (w 0x2435f47178716 0x2dde08f84e28d7f 0x252a5bcc4930cc5 0x484271494b8a5e)))))) (q (q (q (q (q (w 0x396072869e96f7 0x3c00980150ea9 0x199428a84d696fb 0x2e06197832696ff) (w 0x5325c1c4ad0a8d 0x17fa5c2c0650256 0x5325c3c5b70b72 0x38c5044b8980ea)) (q (w 0x1fd421c87fa9413 0x2e360e987a69717 0x239a5c7c5210a8d 0xfd25c8c5b70ca6) (w 0x13f42714b938792 0x2be25cbc11f172b 0x100c2694af9827a 0x2e6e340894e9733))) (q (q (w 0xc4a5cec0e3029d 0x1a743814b9f85de 0x12e437c87489743 0xbbc197830e8973) (w 0x4f409d87568e93 0x1c1e383846c9747 0x89a5d2c5b70ca1 0x19625d3c1df03ba)) (q (w 0xdcc32a4ba984ce 0x40635f81009757 0x1afe03580f5029d 0x89a5d6c6d30f1d) (w 0xe744a74baf80ea 0xcbc1ce8a689763 0x2ed623c80a29767 0x2e525dbc3c907ed)))) (q (q (q (w 0x1a044404b958992 0x1a1c4424bb98cfe 0x69a5dccbb911da 0x18d2148c28f0522) (w 0x10e42b54bad975a 0x2ef62f485951777 0x114a5dfc4c909cd 0x13245cb4bc180ea)) (q (w 0x2e061778b80972f 0x101a080c0d70201 0x13245bb4bc3807a 0x2f1603a814e96ef) (w 0x2f1e1b983b707bd 0xc4a5e4c4b108a9 0x3a426b4bcb81c6 0x2ea61358ba8979b))) (q (q (w 0x2f3e26484fd128d 0x8aa5e8c1210ead 0x1e325e9c14f0ef6 0x17a42b84bd58e76) (w 0x132408f84e697af 0x266e4cd863497b3 0x21fc5be4bdb87ca 0x2f761dc83e296fb)) (q (w 0x2f7e272848d0a75 0x10225f0c67f1239 0x17541444be3802a 0x23cc0a64be5815a) (w 0xab415b86fe97cf 0x17ac10a856c97d3 0xcbc1e383f697d7 0x15144f8845497db))))) (q (q (q (q (w 0x2eac48c8bc697df 0xf0638d83c097e3 0x2fce21d813d09f5 0x12ec5fac41908c1) (w 0x132427d804f0f2e 0x27cc2a34bf78876 0x1b4c5ce8bbe93e7 0x15145f78765081e)) (q (w 0x1b3439083de973b 0x1e263c4814e97f3 0x19925fdc5350f2d 0x1ce422a4bfd8c92) (w 0xf145a14bff8d9e 0x2d0e34382df05a6 0x2d0c2ca85e915b9 0x2fa600c6870bd2))) (q (q (w 0x12ec3cb4c038022 0x301e3248660980b 0x2e141df86bf0d31 0x30262078450970b) (w 0x273a605c0131785 0xf7a606c5290702 0x13fc2714a45948a 0x24ec2a04c0f8992)) (q (w 0x304e33e894e9823 0x150260ac77b0299 0x14842a04c178a2a 0x306e29485409833) (w 0x307616f82d304c1 0x53c60fc8f30a89 0x308e21f84fa9843 0x309608f8121002d)))) (q (q (q (w 0x1d8a5f1c43b17c5 0x309e47080150026 0x15c2614cb5f0a8d 0x1022615c4390cda) (w 0x29e42a14c2d821a 0x30c62648908985f 0xdfc2e38a7707c9 0x30960868c2494ef)) (q (w 0x30ce2338977098d 0x30d6233803108bd 0x271657b840d1389 0xc3a61bc10d09c9) (w 0x2de46094a6794ce 0x30e649c854096f3 0x19ea61dc0af033d 0x14bc4834c3d8bda))) (q (q (w 0x1a0c31e4c3f8ba6 0x310e26f83129883 0x2f22383c7070591 0x128c2a24bc980e2) (w 0x311e1598bdc988b 0x1dba5e5c36d1795 0xb223b7c4150e5e 0x11344434ba19742)) (q (w 0x2252624c4050806 0x13cc2b648958b2e 0xdec3294c4b8ad6 0x313e2838640989b) (w 0x1e32628c4af0a79 0x31562a08c539272 0x1512322c5090c89 0x1caa62bc1c90962))))))) (q (q (q (q (q (q (w 0x15405f4c59838a 0x12540cb80b480ab 0x33406982790066 0x2d61e483e68067) (w 0xe445a68c1d1139 0x14410c40d39626 0x9e63a884da832f 0xf121c8c13902d1)) (q (w 0x17a45a143e78ba2 0x2276029844089b7 0x187a589c0511635 0x1a143204b1b8b9e) (w 0x14a41c38a3a9687 0x3176629854498b7 0x2d341fb860b1735 0x2d3a305cab70bda))) (q (q (w 0x15043ad8b4f9256 0x1a0405a4c5f8a42 0x31863408ab6816b 0x1902069c68d01a5) (w 0x267c27d4c638d16 0x12d43034c658272 0x289651280a298cf 0x29ea634c07f0815)) (q (w 0x13ea635c2c7096a 0x31be2668c6d8882 0x2132617cc2f0c09 0x5ba638c8470afa) (w 0x118a639c169009e 0x23f432c4c758942 0x31de1d187ea91fb 0x214a63cc2f70e85)))) (q (q (q (w 0x43c3a14c7b8b06 0xc5c2b64c7d8206 0x6ec2a24c7f8ad6 0x320e2a485529903) (w 0x592642c6831691 0x1542643c10f0106 0x2cca644c58d0a92 0x48456c4b33854a)) (q (w 0x323626484fa9917 0x1d0a647c1090e85 0x2bc2648c121021a 0x2d2c54c4c93842e) (w 0x1a245a44b4b85de 0x19f459a8662992b 0x128430d4c978c8e 0x326e5a9896e9933))) (q (q (w 0x86264ec2150bde 0x14cc48b4c9f80b6 0x152463f4ca18746 0x9ec1fb4ca38b1a) (w 0x329e26484e0994b 0x1694654c5030c85 0x32b608d8ad89957 0x28822ccc5030b31)) (q (w 0xa5410c4a218732 0x32c61d289f8995f 0x323a659c13d1919 0x2ea41f24c8f8236) (w 0x18b265ac37f1753 0xec2714cb78a92 0x14845cc4cb989c2 0x32f62d2863c9977))))) (q (q (q (q (w 0x294213cc2790ad1 0x10842744cbf8372 0x160c2274cc1823a 0x221a661c403080a) (w 0x14b44e74cc5883e 0xd1c0fa8314939f 0x33265ea8450998f 0x1002665c22d0ad9)) (q (w 0xc02666c015001e 0x16242284ccf81f2 0x7fa668c403080a 0xe8c3314cd38502) (w 0x2f5431a4cd58d02 0x33462c48cd117ab 0x14cc3324cd780ea 0x191c1d0866099b3))) (q (q (w 0xd4c4ad4cdb8bb6 0x337639383e492b7 0x61a66fc5ab1881 0x313a36dc3010db6) (w 0x3e413c4ce186a2 0x138c24684e484f3 0x2f7e5ef84e299c7 0xf8a672c1bb0a81)) (q (w 0x163431e4ce78582 0x33ae356830299d3 0x113e2018405089d 0x154a676c37b11f1) (w 0x16c27d4cef8b9a 0x100c07b84d899e3 0x33d6038814c99e7 0x256a67bc41f0aa1)))) (q (q (q (w 0x38c180495b8a1e 0x330c2c18bd499f3 0x33f61bc830099f7 0x252e26484fd1295) (w 0x25b2528c1c914a1 0x1324280896d8226 0x59c1f8816a99ff 0x14540d4854087e3)) (q (w 0x100c55181489a03 0x340e26584e29547 0x301a666c0131999 0x22646664c078b9a) (w 0x341614b861a999b 0x26da143c2870bc1 0x22c2304d078996 0x342e2d3863c9a13))) (q (q (w 0x1812524c37f1491 0x1782686c2c70966 0x41c20045e1850a 0x344628186409a1f) (w 0x251a689c2c30c09 0x55c2008d15899a 0x343a0abc08b00fe 0x16ac31e4d0f822e)) (q (w 0x44c60745ab8d12 0x346605780d49a2f 0xd1431f4d1b897e 0x191c1d48b18868b) (w 0x225c4158ba09a3b 0x225e0e283de9057 0x10025d0c4c9136d 0x259268fc07d0112)))))) (q (q (q (q (q (w 0x348608c89658a02 0x224a653c41f194d 0x119421c8d238c5e 0x349e1b488a31a4b) (w 0x100426689471a45 0x228c09c8d2700fe 0x22c6924d2786d2 0x34961b488a31a4e)) (q (w 0xca419582f512f1 0x83c19e8245048e 0x15f42c488931086 0x173c2a84d279132) (w 0x15244478cfb113e 0x228c666862f1126 0x3496692888706d2 0x334619e8cd11085))) (q (q (w 0x100c2028bd508a1 0x347c17b83289a53 0x16244498843041e 0x334c2a84d1f8afa) (w 0x912669c6270aaa 0x224c0fb8d2b841e 0x34b62c4857d1086 0x5b2683c1071a0d)) (q (w 0xb0c66e4d2f80fe 0x29d653a8c4899bb 0x17c698c6710655 0x34ce09c84fb0882) (w 0x18ac69ac671064d 0x169409c8d339a66 0x34de6928b0f0c82 0x348a69cccfb111d)))) (q (q (q (w 0x34e444f8d3b8b16 0x34f669b88a31a4a 0x34f4443858f1a45 0x34de69b88a31a4a) (w 0x227c69ecd39110d 0x34fe449858b0b1e 0x170c3034d418c5e 0x1ec41b684b50cca)) (q (w 0x350e0d481cf17b6 0x34941a08d411145 0xed41ee4d259a6e 0x35062838d249a6f) (w 0x351644c898d08e5 0x229c31a899d1975 0x351e67d889e933b 0x227c2f484ed0ad5))) (q (q (w 0x18bc449854919f6 0x34944478505110e 0x351a6a4cd411146 0x223c4438d490b16) (w 0x228c31788930a0a 0x349a692cd251a82 0x19fc32f4d1f9a3e 0x227c693c6470b9a)) (q (w 0x113e65d844f114e 0xcaa6a0c67d0c81 0x352e1078d498792 0x31926a6c20f0651) (w 0x1e826a7c05100a6 0x27a44514d518856 0xcaa6a9c5750b06 0x44c02888891a6e))))) (q (q (q (q (w 0x5a40b681191a1e 0x34dc0d485449a6f 0x1cf439c87270ebe 0x210c25782c31892) (w 0x143435485a7111e 0x349420f88871aa6 0x349420f8d3c9893 0x228a624cc491146)) (q (w 0x221c62483411a72 0x343a624cd25083e 0x343e0b4816d1a9e 0x1fc42578acd1985) (w 0x343c0d481d1111e 0xce4692841f110e 0x2d0a566cc4910e2 0x2b344514cc38672))) (q (q (w 0x140462488711986 0x216c4a88970959b 0xdb4267837b0702 0x31262cf86a892e3) (w 0x227c6248d3b1145 0xc0442d4d37959a 0x1ab40b580e30232 0x18d4694878f00c6)) (q (w 0x1404692841f110e 0x349420f88871a3e 0x227c4b88c491146 0x29d24b8cd37159a) (w 0x1fc43d885290962 0x6a40e881d5111e 0x349420f88871a1e 0x347a4b8c97110e2)))) (q (q (q (w 0x14044b84a758aea 0x227c62488a314ea 0x349420f8887159a 0x216c1bd8cf892e3) (w 0x18d43c786ad0666 0x221c19e88430b12 0xce44388d25083e 0x2b364b883411146)) (q (w 0x73c4478c5b0fe1 0x2b340b34c498352 0x1cc3d88c4900c6 0x221c19e884319a2) (w 0xd044518d25083e 0x14044b8833310b6 0x197c2478ccc8f63 0x33124b8c6471a4a))) (q (q (w 0x25c433f889f19f6 0x223c3d888a71a4a 0x1fc40e2854092e3 0x24e44b885150a66) (w 0x229c31a888f0f1a 0x32944a749718f62 0xa845a68261159b 0x1a04193832b05ea)) (q (w 0x21c419c83c918c2 0x1ec4453889912e2 0xd042868d4092e3 0x1ec445389711146) (w 0x228c53a8cc48f63 0x1ec42ba8d250d52 0x210c2c48cc492e3 0x25c41a0833d1146))))))))) (q (q (q (q (q (q (q (q (w 0x34946a88d250f62 0x2c3c69986408f63 0xda24b8c1390a0e 0x25c41b4c50f0b4a) (w 0x221c2f48d4692e3 0x1992624c9711146 0x106c6664ca58a2a 0x227a624cd251892)) (q (w 0x10b467d84850c32 0x351413a8439110e 0x228c3d88c490ad6 0x153c3d0854912e2) (w 0x34522a7c88f1a4a 0x15bc10b84010a0a 0x34943d085490872 0x29d450f899c9893))) (q (q (w 0x222c6248887085a 0x34943d085490f62 0x25c4451888f0a9e 0x32ec54d88a68a9f) (w 0x18d43c2892b1a8a 0x15243d8888b111e 0x228c21188871a5a 0x153c018803d12e2)) (q (w 0x228a2a7c1391a4a 0xc424cec9710c5e 0x5b253ac1f5020a 0x153c6914c49812a) (w 0x34fa2a7c9711146 0x25c4451854f133a 0x25c637682068a9f 0x224c282815702cd)))) (q (q (q (w 0x227c1618d430c5e 0x221c21187a11a4e 0x21c46928647089e 0x1cec19e88430672) (w 0x38c3c587790f1a 0x100c269851509b2 0xccc42d89c70fe2 0x1e144958cbb114e)) (q (w 0x153c1a088a30c6a 0x55e3d8888b111e 0x2c9c57b82170801 0x224c2c2889f0872) (w 0x162444384230afe 0x228c19e884302ae 0x1414692854f0682 0x210c0ab8589110e))) (q (q (w 0x153c1a0833d1146 0xcc40fa8a1682af 0x55c66b87d0889f 0x1e862a48bbc8a9f) (w 0x1d1a3d8c37b07bd 0x2304009800f002a 0x40c08787468fe3 0x32ee2cf8a4c933b)) (q (w 0x24b24a9c2cb12a5 0x24b629189c7035e 0x7fa662c52111fd 0x15244984ccd807a) (w 0x7340dd87a699a3 0x279e0e589e699af 0x2ff6130839717f9 0x18d267cc5210c21))))) (q (q (q (q (w 0x543b94cfb8b06 0x343e3ef800f0026 0x1a8e265810d0d45 0x347e2be858311b1) (w 0x982691c98d156d 0x198c32f828506be 0x200429988c29a4b 0x309a694c0ef01ee)) (q (w 0x14c4613c8e1001e 0xe4016823e9a5b 0x34de1c389b29a67 0x34e625881b90a89) (w 0x90a69dc1151509 0x34f604281ef05b2 0x15fc46c843915dd 0x155a69fc57516ba))) (q (q (w 0x35162148d438bba 0x1962668c59119a1 0xa9c2f8427184e2 0xe1413882fe9a8f) (w 0x284a138c8fb12f6 0x88c4124a1383ba 0x354e52584549aa3 0xb0c3d4808f1049)) (q (w 0x31bc3984d55858e 0x2542cd807d0112 0x169c5038d509aaf 0x77c1c083e50e42) (w 0x120c0524d5183ba 0x1ae43bf80c50c0e 0x92c00286f50dee 0xdec4c88a12814b)))) (q (q (q (w 0x92e56980c5904e 0xf9435e837b01f9 0x1bcc05287230d6a 0x1ea441284b50446) (w 0x35443f481cf1aae 0x5a40d4824b0aea 0x774003800503be 0x18c41e813f01c6)) (q (w 0x274450940059aaa 0xd4c41388250446 0x1e0ee81df0696 0x355400385070009) (w 0x20e4342882900c6 0x1633e883d0d06 0x331c412858716d1 0xf94509836d104e))) (q (q (w 0x1d9439386f70d5a 0x6a425785210a8e 0x14340b2882f1062 0x1a14414863b0a1e) (w 0x6a41a580c4800f 0x20a4003816702d6 0x7d441340078d0a 0x92441887e901f2)) (q (w 0x59431b850d039e 0x1ea4412835302d6 0x1c15582c70586 0x19f441c883d000a) (w 0x38c34288290d06 0x1bc464040059066 0x1ea441284b50446 0x4c439880830112)))))) (q (q (q (q (q (w 0x13c03181dd03be 0x20cc3418839100e 0x35543418838800f 0x1e3428829000e) (w 0x14a432c85fd0a85 0xb1c3d481cf0fd2 0xf9434188331072 0x1ab449c871f0f3e)) (q (w 0x284c1bd870f12f6 0x5bc0d4867d107a 0x1a144148341000e 0x148461c870e800f) (w 0x19f441e40a59426 0x20cc41881bb014a 0x1a1441480070a1a 0x7f43984007900e))) (q (q (w 0x209c09a813114e6 0x160718005000e 0x4f409d8ad90e61 0x28ea003c33505de) (w 0x1cc2052c5290702 0x2a0c062c30f01b6 0x2d2c1928209072a 0xcd417788371532)) (q (w 0x92e699887281fb 0x143602785a7048d 0x143439880db0fa5 0x1cc2125c3350496) (w 0xbbc09a81311676 0x15ec58188348a1b 0x1c845038b690aea 0x14343e481b307c6)))) (q (q (q (w 0xcd464a88390586 0x20a4403824b104a 0x2cdc599829d052e 0xed419a82ef078e) (w 0xc340fc898c8497 0xbbc41b824b072a 0xb0c2b3424b866a 0xe743f48829037a)) (q (w 0x1cc45418a2b06da 0x49c5a580e301b6 0x325441c80fd104a 0x92c54c850d0f92) (w 0x92c54c8007066a 0x92e0d9880681fb 0x1cc45a58cb11319 0x36c19a88370236))) (q (q (w 0x143e5fc8148852f 0xe0412580e3024e 0x3f441e82970fd2 0x18ee19a8b4b076a) (w 0x524365892b15cd 0x1ae62d2882e8d6b 0x1cc409086b51061 0x92c14b87e90c76)) (q (w 0x3f441e80e301b6 0x2e9a003c007024e 0x13bc320424b8ef6 0xcd431dc685052f) (w 0x20c2003c0071052 0xdb441e810d14ae 0x2a6452f8ad70fd2 0x3f459b8837128a))))) (q (q (q (q (w 0x1ad619a82ef000e 0x1cc401685a70491 0x2b5c194820d0d6a 0x3f44a282ef14be) (w 0xd7c130827d04ee 0xcd40038b371532 0x103c2ac46b5906e 0xed44e7883c8d7b)) (q (w 0x297c3f481bd06da 0x251441480fd1532 0xcd40038b37106e 0x1d4125814e8de3) (w 0x2af42ba85a5105e 0x1ad441286f11062 0x1fa456b81bd01c6 0x20dc4a28a5f1052))) (q (q (w 0xcd41778b3701fa 0x2cfa07ec0071532 0x3f4186883703f2 0x1e003833505de) (w 0x1f2407ec335189d 0x19c454c424b800e 0x92c00387c90272 0x92e09c84fa800f)) (q (w 0x1ad60ee81df175d 0x20d2378c13d12c1 0x1f4e10b877b8c5e 0x21ce16185a11071) (w 0x30c24b0cb6f0d69 0x21cc5b4499189fa 0x18d4417878f0dee 0x209441487c912c2)))) (q (q (q (w 0x15d4198832f0666 0x1dea439c0071076 0x2dbc5b449cf8b2a 0x83439849d18586) (w 0x113c53a8329022a 0x28ae43982ef0a1a 0x6cc0a48b1107bd 0xc34071836d100e)) (q (w 0x1c9c36981f5089e 0x28ac3e486350f1e 0x20ec439857505de 0x162c3bd4807800e) (w 0x2da416188391457 0x209431a878f0dee 0x1c41d8575100e 0x1c4b0883a900f))) (q (q (w 0x8c44a2830c94eb 0x20a44b788370412 0x8c61778873100e 0x29d4417858f0ef5) (w 0x14343e48231104a 0x21cc003883b0aea 0x8c640388290cba 0x20ea062ca670189)) (q (w 0x178c691430d8c6a 0x41408a8730900f 0x29d6107877a90e7 0x20ec19882ef0652) (w 0xb41224ad7800e 0x7b44c64b1183e6 0x2c44398804f048a 0xcc411888370646))))))) (q (q (q (q (q (q (w 0x29d41924b1181b6 0x20ec1778ad71622 0x113e2278331000e 0x2c0a56bc1ad07bd) (w 0xbbc5998b03842a 0x1c41d877b0462 0x2cee5d681489623 0xb0c41c85eb1605)) (q (w 0x18d43c786f716d2 0x20bc21c8b268bd7 0x17ac2c285891a7e 0x8c4003883b042a) (w 0xcbc414844f104a 0x274441442319622 0x1c317883a8bd7 0x20c2118c231106a))) (q (q (w 0x1e8441a49d19742 0x20e42c4882f0afe 0x20ec22788250b0a 0x1f4c4394b11800e) (w 0xbbc19480071076 0xdb418747d38666 0x6a40ea882907be 0xb0432e882890e7)) (q (w 0x1f4c0b288730f52 0x1c9c17788f7076a 0x1bdc113806316d2 0x1c41d86350f1e) (w 0x209458881dd03be 0xccc2868333089e 0x2e0409e80c48a1b 0x1dea062c2610786)))) (q (q (q (w 0x20a416188390f42 0x7e406247d39076 0x1f4c197894516e6 0x209400382ef106e) (w 0x25844178231089e 0x1bdc5b4850d0f92 0x1c41d86350f1e 0x1e588844f104a)) (q (w 0x5b2062c06f029d 0xb0c5b442319a9e 0xc42286c585089f 0x5439847d38c56) (w 0x2092439c00f0026 0x169c31f4b118b12 0x2dbe2c88824964f 0x13245d0c4fd136d))) (q (q (w 0x2fe62f48ab6975f 0x170c618c36d0cc9 0x151c3038bdb0a2a 0x30e616384b5039a) (w 0x2eea227c44f1049 0x169c3214c958a92 0x34ce341863e998f 0x18c63a4d3f8b5a)) (q (w 0x3546294854698eb 0x151a6aac52109ad 0xe1c3f44d578962 0x7740718113060a) (w 0x26da6acc007104e 0x1f40b24d5b8a16 0xbdc3984d5d826a 0x35740b283290112))))) (q (q (q (q (w 0x16241134d5d841e 0x5946ae8063104a 0x17fa6aec1dd03be 0x284c4134d5f8bc6) (w 0x14c44394d61800e 0xf9c42e4d63906e 0x6d42a0420b8416 0x2176342863c87cf)) (q (w 0x1a1c10545098a12 0x209441c882909b6 0x16242c18d61106a 0x3582105c8370afa) (w 0x7bc1244d6592f6 0x35a6342863e9acf 0x35a26b5c5e91895 0xbd41924d6d8b4e))) (q (q (w 0x3e429689ae9adf 0x1c41381dd070e 0x35ce19f86429ae3 0x2c626bac51f1705) (w 0xcfc5934d778cfe 0xc0c00287c89af3 0x1c41381dd155e 0x35ee31184e6800b)) (q (w 0x2d326bec5330cc5 0x12842a24d7f8bda 0x360e17a89529b03 0x18fa6c2c3c918c1) (w 0x135a6c3c6830b26 0x3dc5578d899302 0x164e2c98d6a9b17 0x19543cf86ad1ac1)))) (q (q (q (w 0x1a2441e837b0a42 0x35ae4198007104e 0x35ac6c6c33f0c7d 0x72c5e24d6b8b5a) (w 0x1f2441780f71b1f 0x209c28385031066 0x167c31e4d91800e 0x1c3c3688d911b27)) (q (w 0x364a6b5cd6b104a 0x2abc3e48d938a0e 0x35ae00388271ad6 0x14846cac79f0ca9) (w 0x20f441986ad06f6 0x209c6b58689000a 0x160435a4d6b800e 0x2fcc21f882f106a))) (q (q (w 0x42c3e487311966 0x14546078cb90226 0x277c3cf87e90caa 0x284c6b286ad0dde) (w 0x1a2441e883306f6 0x20c427f84c903ba 0x284e00388271ad6 0x284c6cbc59f1481)) (q (w 0x35ca509cd6b1062 0x13fc50988250b5a 0x18fa509cd6b1062 0x35ae50988290d1e) (w 0x35ac509833b1051 0x1c55788269427 0x284e2cf8a129ad7 0x1ad26ccc0e309c9)))))) (q (q (q (q (q (w 0x1ae425780751aa6 0x38c272840f1066 0x13fc2648a131072 0x29046a9c3030aea) (w 0x19f4003882703ba 0xcec4148d61107a 0x366c6a98abc9b37 0x354e003882703ba)) (q (w 0x20bc41485a50a11 0x20e45b486b50586 0x354c38686f31426 0x10e418f8af08a13) (w 0x2af44178835179e 0x14242ba85870af6 0x312a284ca131072 0x13fc6b94d538cda))) (q (q (w 0x20942d38509104a 0xd4463145098a12 0x1bcc38682fe9b37 0x20a4161837916d2) (w 0x1fa42d388251b36 0x1c41381dd12da 0x13fc2648a131072 0x25b62ba85090f92)) (q (w 0x359437785a7089d 0x20f42ba8a131072 0x330c414444f92da 0x14243e484ff089e) (w 0x113e28487c913d2 0x2bdc23284230e61 0x20bc41a84391926 0x15d42c3857b00c6)))) (q (q (q (w 0xb0c6c88b690446 0x284c41c81dd03be 0x1c34379844f1062 0x269a111c70f0da2) (w 0x35cc41245098a42 0x19f46c6496d8446 0x22a4290883d13d3 0x140c41987c9105e)) (q (w 0x284c41c896d0a0e 0x1c3c49c844f1062 0x88e11188250b4e 0x190c2838a350f91) (w 0x1a2c41e88330a42 0x20c41a785a70c7e 0x1d440038827089e 0x25b611188290e1e))) (q (q (w 0x1f2441785870d69 0x284c41c85070a06 0x25b4412870d0de6 0x88c42e88289427) (w 0x1ad435c485d9426 0x1c343798ce10f92 0x25b441282231052 0x20a4342885d0aea)) (q (w 0x1441842238446 0x1f22002c223089e 0x1c4138aaf0682 0x1ad6111844f1062) (w 0x88c2278d6b1061 0x1435a8c4e8447 0x21ca002c2230f92 0x15244994223906e))))) (q (q (q (q (w 0x108c0458464889f 0x1ae60998d148d6b 0x1cc458989770025 0x152421c86b50d72) (w 0x20ec3bd86b5906e 0x89c412485d800a 0x7740ef8063012a 0x77c4bb822283bf)) (q (w 0x20ea0efc4390dee 0xc32439c00519f6 0x160c3c7830d800a 0x14f2499c0051076) (w 0x24e432386630a2a 0x20cc25788730f1a 0x24cc35682ff06da 0x20bc003882703ba))) (q (q (w 0x217641c885d12db 0x284e002877b1075 0xf3c69284870445 0x17a45fc8d23147e) (w 0x20dc31788350c8e 0x2174111c0051076 0x176c40385fe90bb 0xbfc1b6894f0b86)) (q (w 0x1e3c3c586ad0ef2 0x20e42c184af10e6 0x20ec0ee88370446 0x20cc0038827000a) (w 0x2174282882f0447 0x217601e842c900f 0x20c251fc44f105d 0xbfc557836d1afa)))) (q (q (q (w 0x2da6003882703ba 0xe5c581c5ef1605 0x20dc2998c938cc6 0x20ec323862f106a) (w 0x20dc6494d15800a 0x135c28a862f106a 0x20c4003882701ee 0x2da438787511a2a)) (q (w 0x1f24002883b0c8e 0x2f3c4184b69900e 0x20bc31789c7106a 0x6fc0a481270446) (w 0x1c3c36887511066 0x2da43f480ef0606 0x20ec0ee88070f92 0x88e0038827000a))) (q (q (w 0x88c499858f105d 0x209c0ee83030d5a 0x16441114807800e 0x2da628289469267) (w 0x20e2649c99f12da 0x22c398496d92da 0x25b428286b902d6 0x201c0718c93042e)) (q (w 0xce42f5496d9072 0x20ec499882512da 0x88c41c8575000a 0x25845b745eb8272) (w 0x132427184fd105e 0x3dc3f488310a66 0x38c2f587c901de 0x209c002883b100e)))))))) (q (q (q (q (q (q (q (w 0x20e41118575000e 0x1d444e345eb9426 0x3e418188078e1e 0x24ce003882703ba) (w 0xc364bd87850619 0x88c0028a2b1075 0x20ba111c83d0bd6 0x226c3d088250b12)) (q (w 0x20ec31a862f106a 0x35844bd8785000a 0x20ba4b6c2230bd7 0xbd460e4a139742) (w 0xf2409c83fd064e 0x25b441488370672 0x1cc408b8bde9457 0xc9c27d82f700be))) (q (q (w 0xce41e481390656 0x35c441885010992 0x193451581d10fd2 0x1cc64b688290446) (w 0x20ec33d85e90ef5 0x16244b04a2b800a 0x2254417882512c3 0x20ec3178835177a)) (q (w 0xf245158621000a 0x25b441487310f92 0x25ec6ac89b68e63 0x225641884c9105e) (w 0x209c6b0837b1359 0x1ad24b6c223000e 0x15d441788350a0a 0x20e431a88730c5e)))) (q (q (q (w 0x1ad6002883b0e62 0xbfc1b6833912d1 0x74435a878f0d5a 0x209c51787e903ba) (w 0x14844b68829000e 0x362c3e449698446 0x1c413852112d2 0x113c41249698446)) (q (w 0x21cc2ba8585105e 0x20e44bd87850c6a 0x20ec31788350e62 0x2584509496d800a) (w 0x20ec4b488310992 0x360c19249ad800a 0x209419b820f07ee 0xdb407183c9135a))) (q (q (w 0x358417f83031052 0x20dc317883512da 0x88c003882703ba 0x27aa41bc0051076) (w 0x20bc5df84af0b06 0x334421784391ac6 0x11524b6c0051076 0x744207816700c6)) (q (w 0x20a41c387e909ca 0xbfc6ac84af0b06 0x1ab444a873b1ac2 0x1ad43c787850f1a) (w 0x1c41381dd0272 0x20ec11187311072 0x1f2428084c9000a 0x20cc4b48831106e))))) (q (q (q (q (w 0x20d444d88388447 0x20ec31a862f0b06 0x19fc41e46b5800a 0x160c41c82230416) (w 0x20f2105c0051076 0x1a1c33f88291ac2 0x209435a878f0d5a 0x88c002883b12c2)) (q (w 0x18bc4b688348e63 0x2abc418878d0e76 0xc0c07787e901c6 0x209435a878f0d5a) (w 0x774002883b12c2 0x20e44198007104e 0x1a0411147318e62 0x23c19e8164906f))) (q (q (w 0x209461c87a9039e 0x20dc414850d0c8e 0x24e43bc830301c6 0x1e2c3f486f70d5a) (w 0x21cc499878f0f1a 0x20ec0ee88390b06 0x4e40038827000a 0x88c33f88330f92)) (q (w 0x1cc43e485011062 0xa541198196906f 0x2e4c6ae81650656 0xdb437b83390792) (w 0x209c18180e305fe 0x358441481dd000e 0x20f4002883b0d5a 0x1441d86350f1e)))) (q (q (q (w 0x65e0d487c90272 0x20944bd87850d69 0x20ec0cb85890416 0x17ac4144197800a) (w 0x151c25788390d0e 0x20f44198521032e 0x1ad458841978446 0x65c3ae89990c6a)) (q (w 0x1f242808831106e 0x65e002883b0e62 0x20e4414850d1049 0x20f433f8681089e) (w 0x135c31a85210aea 0x1bcc3a88785106a 0x1c34387897b0c5e 0x20cc41880f7155e))) (q (q (w 0x20bc28284fd0f92 0x209c002883b032e 0x138a0cbc223000e 0x82e26481971ac6) (w 0x18d435a8575147d 0x18bc4bd88350f0a 0x209c002883b155e 0x30ac4174233800e)) (q (w 0x20ec31a86b50aea 0x1fa22f5c223000a 0xc0c07180ef0416 0x83c2f5878f0d5a) (w 0x20c4003882703ba 0x1441d877b0466 0x19c453a832a8417 0x82c3e48139067a)))))) (q (q (q (q (q (w 0x82e11180051076 0x161441787a11071 0x20d410588250b12 0x8ce002883b0c5e) (w 0x143441c430d861a 0xfc40ef8829139e 0x18bc41a81970272 0x774186830301c6)) (q (w 0x1e3c37b8ba700c6 0x20ec11982230c6a 0x20940038827000a 0x2abc4e841df8416) (w 0x38c0cb81df0f92 0x209c0ee830d0606 0xde43f441df800e 0xfc40b38829039e))) (q (q (w 0x1cc3e487a90272 0x18c0ef882f12c2 0x18d43c786f7174e 0xc3417f830301c6) (w 0x65c11181dd0466 0x1441d820b104a 0x1f42002c007104e 0x125c143400782ae)) (q (w 0x65e19a8b4a82af 0x336a0eeccf3000d 0x19fc5fc41df8d02 0x88e27e8ca68417) (w 0x1ae2119c50b1a0d 0x19fc68e42878a0a 0xfc62c8844e861b 0x2de2227c01118dd)))) (q (q (q (w 0x6dc62344978c8e 0x17ae19783fe8a1b 0x303235ac5b716d9 0x13f45fb46b9838a) (w 0x1cc619a8c968e1b 0x1a1ffc68707fd 0xafc53b477b9546 0x182e340860a8f53)) (q (w 0x27604e800b013d 0x300204fc67d092d 0xf3c64e449788e2 0x215404987c08f93) (w 0x1fa606d8af48fa3 0x39600280ed01c9 0x31c2412c0151815 0x27dc3ea4827962a))) (q (q (w 0x2864269482995f6 0x1a4e0028692905f 0x1902418c48f0ccd 0x123442e4833866a) (w 0x20de2d68d8c906b 0x91241cc6470c59 0x49241dc07d041a 0x30b241ec0110016)) (q (w 0x1d3c26948738242 0x14ae47d892b0a56 0x1f9a3a7c26503d5 0x1e920e1c7a70386) (w 0x70e0e181af0372 0x225625a84b11169 0x4c00780150f21 0x193c26b49338f7a))))) (q (q (q (q (w 0x25a61bf865492c3 0x5324b6c62709cd 0x11dc2a049ad8366 0x1a2431e44778a8a) (w 0x27460028aec939f 0x1a52101c0050405 0x140044695800a 0x1a5e00286968013)) (q (w 0x1a62350c0050d41 0x1434f4699800a 0x1bfe00286fe8d3f 0x1bea380c0050e01) (w 0x1434e46fb800a 0x95600282548d3b 0x1b72363c0050d8d 0x145f446dd800a))) (q (q (w 0x1c5e002871693d7 0x4024fbc0051709 0x128430f4005800a 0x128c36e41018556) (w 0x2866317884c9427 0x1f8a515c5a71ae5 0x1f5a51fc4ff0a02 0x12bc49f4a758a0e)) (q (w 0x20de344883694ef 0x2a8e081810f1149 0x1b72557c58f1929 0x29d215ec4b9057a) (w 0xca253ac633147e 0x16442b64aed846e 0x1f0a57ac549041e 0x23aa57dc8b90962)))) (q (q (q (w 0x1a543574b11895e 0x140c6b946af80ee 0x12bc3024b4b8b62 0x3c009878096db) (w 0x18525b7c8cd002a 0x11b25bcc5d30976 0x71460d4b858d42 0x2e9e0e983fa9743)) (q (w 0x1f125f4c9990c69 0x173430f4bf79942 0x20c6246883097f3 0x1182600cd7f18c1) (w 0x32e40168c0b890e 0x197a606c41919c6 0x3bc3fb4c1b8c4a 0xccc59b4c2b81ee))) (q (q (w 0x4e419c8326985b 0x2a40654c478c56 0x1562054c08305ba 0x9741d64c6f83f6) (w 0xcc45344c7184ae 0x84421f856e9927 0x26ee28289ba992b 0xcac19382091451)) (q (w 0x4541998ad89453 0x32761bc8cce992f 0x33925c2c4111709 0x142c2744ca78a42) (w 0x1e3a667c421022e 0xb944284cdb99d6 0x17043304ceb91c2 0x21742a94cf38b76))))))) (q (q (q (q (q (q (w 0x16fc2dd84710aa2 0x345610085729a0f 0x33aa68ec2010ad9 0x23a2675c5890b06) (w 0x16ec28a85210cce 0x16ec2c78cf69ab3 0x115c2ac4d5d8b7e 0x16f42b6856b045a)) (q (w 0x2eea116c5bf0b76 0x224222bc5bf0b7a 0x15b2448c5bf0b7a 0x8ec6654d618b16) (w 0x15aa11dc5bf0b7a 0x16fc2de856d00be 0x358e09c83289997 0x5ba6b2c62f11c9))) (q (q (w 0x235a6b5c16d01b6 0x4d438e4d718c5e 0x16ec67b4d738262 0x78457f4cf78b7e) (w 0x35f607b814a95ff 0x35fe3c786d30295 0x16ca6c1cabd1a0d 0x16ec2a98557083e)) (q (w 0x171c36e4d8b8b7e 0x366e342867a9b23 0x327e1928c9f064d 0x16f42e08d9b1ac9) (w 0x169c6c14d9d8792 0x13243164d838886 0x367e17785bf0b82 0x36866ce858d11ad)))) (q (q (q (w 0x36846d1cc7f1199 0x367446b85bf0b7a 0x1c417187bc9b43 0x33ac5e0845310a2) (w 0x1af26d2cda111ca 0x163c45946bd83c2 0x36742c588d69b4f 0x22cc2598da49b53)) (q (w 0x16f42e0867a9b57 0x36ac4994dad8792 0x235c23882e30b3a 0x2bfc2284dab9b3a) (w 0x16ec45980750456 0x163c42885750b7e 0xaac2b9842f1b56 0x184c47085bf0b7a))) (q (q (w 0x1e3439d878f0dee 0x23942ba8dad0c6a 0x235c2388d0f1b42 0x2b946d34aff9b3a) (w 0x2bfc100823510a2 0x1bdc30988e10556 0x367446b86350f1e 0x368447285751b5a)) (q (w 0x1ffa11ac4711a1e 0x15aa309c8e919b2 0x12cc6d28aff885e 0xb8c172893311c2) (w 0x1cec11a85bf0b7a 0x235c67586350f1a 0x343c6d088e51b3a 0x34741144da588e2))))) (q (q (q (q (w 0x369442880751a3b 0x33ac31a878f0dee 0x23942df85bd0556 0x235c2388d0f1b42) (w 0x22ca6d2c2351b3a 0x8d46d28bbb9776 0x367446b85bf0b7a 0x369663f8b6e846b)) (q (w 0x8ee2dd823b0ab1 0xfcc1f68d5916dd 0x136426980e302de 0x254116823b081e) (w 0x8d46ae88c1069a 0x8b62388d9d11ae 0xfce2dd85c10cbd 0x18d46758aaf1165))) (q (q (w 0x23946ce88d70b7a 0x1cc68e4d599b42 0xb9c49982ab19d6 0x369447282e510a2) (w 0x11c42df8d9d11ae 0x33342a84d1d8b7a 0x16ec12d8ccd8aa6 0x34745dd4d5d8b7e)) (q (w 0x235c6ac878f0dee 0x34762de85bf1b3a 0x1614459822d10a1 0x35643c2892b19d6) (w 0x367446b8da511ca 0x33ae2de84710b7e 0x35643c2892b0459 0x12cc57f844c845b)))) (q (q (q (w 0x8ec207822d1166 0x367446b85bf0b7a 0x24cc6ac878d0e76 0x2384675847105c6) (w 0x27b4112422d9a3a 0x16fc42885bb0402 0x2384675822d0ada 0x16fc2de82ab1a3a)) (q (w 0x1e3c37b8d9d11ae 0xce411a422d9ab2 0x24ce09c832a8477 0x8ee11a83c90476) (w 0x259a4f6c10f02c9 0x59238ec71d1ae6 0x7542ab803b0272 0x8a417681e100c6))) (q (q (w 0x97c12d8da9044a 0x21442ba85bf0b76 0x35643c786f70402 0xce410b871d0556) (w 0x8b46ce88d70476 0x8b42c883c9046a 0xe42116cd9d11ae 0x41c0b542358672)) (q (w 0x16f46d1423b8266 0x4e40b642ed8b7e 0x1c760dd881c8723 0x16f42b54aff87c6) (w 0x40c2044ceb8b7e 0x34760e78167021e 0xed4105838111d1 0x1ffc0e283e307ca)))))) (q (q (q (q (q (w 0x1d43ef81391a3a 0x1c9c37b822900c6 0x22cc2c486350f1e 0x15b466582010872) (w 0x23944668ceb09da 0xaac2df85bd05da 0xbac174885110fe 0xbb612f822d04b6)) (q (w 0xbb25accb590c69 0x97c12d82eb0b16 0x16ec51142ed845a 0x16f457a4a238b7e) (w 0x332e6b882ed85da 0xdb41bc837b0c25 0xc92309c5bb0b82 0x288c4344ceb85de))) (q (q (w 0x360a6acc37b1447 0x33dc2a988b30472 0x288a11cc5bf0b76 0x1484116887f14b2) (w 0x27a447482391182 0x22ca511cccb11ca 0xf924adc4af12b6 0x151c3b287271ab2)) (q (w 0x1484116887f0556 0x288c3ef895b0e3a 0x1a0c47082391182 0x23a4116887f1b1a) (w 0x233466588e513d2 0xdbc1bb87008473 0xfce1f988e892b7 0x2962511c09108cd)))) (q (q (q (w 0xdfc36e4cf78a42 0x288e2828a229ab3 0x21fc15583b515fd 0x14841f94aff845a) (w 0x1c9c57f43f38a2a 0x170433d853d0eca 0x2b6c46083f30b7a 0x16ec34186150942)) (q (w 0x72c4b943f38b7a 0xed425083f30fbe 0x2394341867b0c2a 0x8e417588cd1996) (w 0x97c2de85c104b6 0x8b443f82ab0b76 0x86c175859f0473 0x8b612f822d04b6))) (q (q (w 0x35921f9c1cb07c5 0x8b617688d7045a 0x214466585a711c9 0x1992116c239045a) (w 0x1474328423989be 0x137e03a822a85db 0x227627d889d02cd 0x110256dc05f19e1)) (q (w 0x179c36e4aff80be 0x33c617e83e49997 0x29846b9c33f1ab9 0x36763428d838c7e) (w 0x3572482c9051a0d 0x360a683c3530696 0x1aa44824d5d8cfa 0x1d6c60c46a99a0e))))) (q (q (q (q (w 0x1484269892b120b 0x15442078abd1182 0x16fc6ae88e90b76 0x367443f88cd0396) (w 0xcd4354c6a90fbe 0x2382354c6a91ae6 0x2142683c6a90b3e 0x5a26aec6a90b4e)) (q (w 0x30441f24d738226 0x36762d286a89b07 0x1bdc6d1c1e10455 0x151420787650aae) (w 0x2fbe2df85bb17de 0x12bc16186a90aea 0x72c6ae80751a0e 0x36744598da110fe))) (q (q (w 0xed41b6893e9b4b 0x16f433e8ab7129e 0x21fc6ae82c30b76 0x367445984af1b42) (w 0x73c4d1493f9a0e 0x1ef443487ff0c6e 0x1cc1bd83810cf6 0x2fbc1f283b500c6)) (q (w 0x15d42de85c112e6 0x1f7c6ae82c30d52 0x1c9c49f88e91b4a 0x22cc25785450eca) (w 0x341c6d0887f1b3a 0x368438e887e8c6f 0xf9231bc8cd0c6e 0x369446646a98f12)))) (q (q (q (w 0x24fc1a087de927f 0x275411546378c6e 0x1cdc51b493f87ca 0x268e02c844092e7) (w 0x235c4eac6371ac9 0x341e1b6830097df 0x2f026aec5971121 0x18642b584a1085e)) (q (w 0x8b42df85bb0b7a 0x162c31b88e50b12 0x162431a878d0e76 0x275446b8d5d10a2) (w 0x1f7c31b88e511c2 0x357634e87688c33 0xf926b2c69f13d5 0x2ef446b4d9d93d6))) (q (q (w 0x238445985bf13aa 0x36862ae822893ab 0x151a30cc61913a9 0x2756255845508f6) (w 0x1b403386970e09 0x19fc47046978592 0x369603a84548e0b 0xf726d3c70116bd)) (q (w 0x14546184da98586 0x72c2a083e51863 0x1e3c39385bb0b82 0x1f7c31a878d1272) (w 0x239446688510b0a 0x21fa6d5c6190c6e 0xed42de8dab18c2 0x30640da881c9b57)))))))))) (q (q (w 0x12bc11188b29b5f 0x6d42a085450a2a 0x36c66d788c1103a 0x1e3449c8dab11d2) (w 0x21442c287df0c6a 0x186431b88e5119a 0x23a43408dac9b57 0x1e3449c8db09b5b)) (w 0x1c9c1f9887f1b5a 0x18642c286350f1e 0x18dc4728851119a 0x6d5cdab0fbe)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555024665588318212),(3,548888),(4,1805979735667294212),(7,15705145477),(9,15705145479),(10,15705145491),(11,702641815212294172),(17,9887797135016103903245),(25,66800826099900788803485832),(42,11678179471),(78,900812294652559497),(79,139104932700348),(82,563003284097597469),(84,4746561748331088942179590742327429),(90,1139539361538703520),(98,10330361346455935025169),(105,9335137997463043375264),(114,14942159953224739758086),(126,140754199945369),(128,9445818463007428714545),(163,27808429941757935089778696),(171,138554573168781),(203,136901949825159),(225,85771571437601),(238,186922681524277),(239,16980123821),(244,1315075283132653572),(245,1315079681447600132),(257,2150190453584585897409895756611588),(259,1324114368627269638),(261,139104396042430),(273,14765695177),(278,1925297),(280,7969822190145161576583),(281,117111478493331),(282,972883633122779284),(283,1071984270166614182),(284,76473782525628773345755285),(285,7969952807728494829704),(293,118761350283417),(296,174826644299806),(298,1806001728584532012),(312,1878069770264682541),(316,3394583752918306299933),(323,127007083143315),(328,10551758312384275669014),(331,140754199969943),(350,1248986025796747394734326425294449235749904430),(366,1053948428160475281),(374,1711436585126027349),(380,124258908332179),(390,139104395632797),(395,1121523314164293729),(418,1153058409375342773),(420,1445708812874547232),(430,1878035133500973082),(432,9298023808193998979227),(433,1130533811484336284),(435,124258908332187),(436,16711753881),(455,1053948428361777309),(456,972878685320454280),(458,1139539361270243502),(459,1139539361270186141),(471,29319845686888028388589600),(473,1135011022027219100),(478,1585320401255964704),(479,10330559504839942021139),(480,1801474489457164318),(482,128655814025388),(499,1585320401322631193),(503,114856291674506783621873724),(504,15503794345),(505,11806353092076257017881),(511,8892384591956030169248),(512,80273342496835),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(522,1459208065542299652),(523,1459212463857246212),(534,954875284611965060),(539,1468229558850871302),(544,126457260597382),(551,1035946674974015635),(555,129208187412681),(566,15053020595190753755202),(567,112709740839044),(569,8634116662475946819734),(571,193520556679200),(581,72542928667228739382395016),(584,475423382946137693177195593753),(587,1085494517548261569),(591,15237506044828867674126),(604,2271892346101135253292025345753104),(609,29319845709414272392757277),(621,1085496168560468145),(622,29319845709414273399390228),(623,89464347903039054343864345),(633,136904701436071),(634,14161526950),(644,4612122914324513988628),(646,1441187618040832017),(647,19647332235236435579551764),(649,229254349152282),(661,229256563695693),(679,66525352976425),(691,19647258394216945212899348),(692,235299515310100),(713,136905372786914),(716,136904701452472),(725,1139547611097399497),(740,1639371844329504812),(741,1639378441399271468),(752,1135039063399170237),(757,9445818461905300660384),(760,131957436235950),(773,9335137997463043424440),(776,229254349103172),(777,1058463014783000629),(780,15771828336),(782,9445818464105330712752),(792,27112964198),(795,2040043),(797,136902151176343),(802,9445854494551952662712),(814,12953493654),(821,118761551593620),(841,22972247214609227875139588),(842,1751936540138848260),(843,152458630924802334858062705820768063848457),(844,1787965337157812228),(845,563000535318700052),(846,1751958533056086060),(847,1823994134176776196),(848,1842008532686258180),(849,959366236768223379),(850,136901614051380),(851,231453372358724),(852,19647258394216945212882952),(853,3514653),(854,3547445),(855,178283314408939000453610389508),(858,37480722203628425615786028),(859,3318029),(860,563003284097843229),(861,3547409),(862,129757941899301),(863,10330559509787811454981),(864,3350805),(866,3252503),(867,2435105338364073656324),(870,3449113),(872,3514649),(873,3547417),(875,3318043),(876,3416349),(877,27807507699133690547486740),(878,262470492037476332793191841836),(879,3547421),(880,3383583),(881,3547423),(883,3219749),(884,3252517),(886,3252519),(888,101167016517767),(889,3481897),(891,3547433),(892,14352044320389790793794),(893,1783483730447679532),(894,14942340130748496445506),(895,1819512527466643500),(896,1842030525603495980),(898,141304224637040),(899,152464114477134587713712420648475194359824),(900,137454121820307),(901,3121461),(902,9150670545181612236920),(904,10921224683490514436137),(905,3219821),(907,307041168527758110209454997532),(910,129199126356001),(915,3547457),(916,3252549),(917,1585320400852877341),(918,3252551),(919,3318085),(920,1139547610627670197),(922,229254349103124),(923,1589788262325714952),(924,3481929),(925,3514697),(927,80273342496875),(928,14610298737421724516418),(929,756685010740740136),(930,900800198816596040),(931,954843394345042004),(932,106115490029716),(934,194069977014292),(935,1315079681783144452),(936,3514709),(938,864771401797632064),(939,1134987379439861884),(944,11806208974137992675345),(945,1080944183911415920),(947,3383655),(949,1035908187637710950),(951,1643855650264489988),(953,684627416702812184),(956,3481969),(957,382842804113686548),(960,80273342496864),(961,810728206269186100),(963,3121529),(964,1445673074249859080),(968,657604719426961424),(969,1134992872366907445),(970,127558515990565),(971,16644669560),(976,16175128777),(980,4612194975767178092576),(984,11806479192865823432736),(985,1116976830361927800),(996,1153048511153373359),(1000,9150490359409638965264),(1001,950360688592978068),(1012,118760544575635),(1016,14228750420),(1017,1053943479821238422),(1027,1391665616876118045),(1032,80273342496798),(1042,128656552272037),(1043,1035937876733272169),(1044,900803498021822473),(1045,277318820447446740839849852944),(1046,1697892797807820832),(1047,31435465893739874790965256),(1048,1153060606586691772),(1049,140754200232117),(1050,995412079304810661),(1051,139104932995241),(1052,139103389237426),(1053,8560118005452407775367),(1054,954862087519248519),(1058,7859069664260307075112),(1070,954875284611965093),(1081,959376134184804486),(1092,810733703222796349),(1094,1085494515803168934),(1096,129208187412649),(1098,1080973868241920017),(1099,11806353092076257116189),(1101,16175128745),(1102,569517707814067435283716161684),(1104,2398346974700163596320),(1106,1116972980930379896),(1108,106389641527147772022104089),(1144,3579082728199984250900),(1145,2892057),(1146,154487894016032),(1147,104465954152598),(1148,1387155418501259289),(1149,3416445),(1150,37782916796576829731733536),(1151,563009333559525408),(1152,1153060609606951132),(1153,8117288054694178078860),(1154,1873566170973118496),(1155,140754468831452),(1156,7969952822025367494789),(1157,37783101322573159686963280),(1158,1387141674135953433),(1159,139104932954332),(1160,8707854093673298853940),(1161,1067452076055724084),(1162,977347095474798616),(1163,139102986444988),(1164,3121473),(1165,141303955292224),(1166,140754468700348),(1167,139102986444981),(1168,139104932921560),(1169,111225640025578959729721392),(1170,119307280056392),(1171,7416338797642285908103),(1172,141295566651456),(1173,3416405),(1174,436895896656142365),(1175,101709120864280),(1176,1044962122311188649),(1177,104465954029721),(1178,1044962122311213222),(1179,8338612924540002828312),(1180,3514721),(1181,2892097),(1182,176478126473248),(1183,257511175429753319072771342344),(1184,2398355985748044546068),(1185,1932097572630560800),(1186,1053948428361834670),(1187,1040450275272892566),(1188,3449173),(1189,139102516781257),(1190,1927576378803617824),(1191,140754468831420),(1192,689132662241525788),(1193,1053948428160475305),(1194,8117540287063462060180),(1195,500954135271504611083693451522241779335200),(1196,6198795141428650868776),(1197,15089914069593136472110),(1198,1153060609002799292),(1199,1153060608666992819),(1200,12544348980005004877844),(1201,110514274451588),(1202,120960574496916),(1203,104465953898643),(1204,1711436584052072493),(1205,1441256888481480736),(1206,1022438075987951764),(1207,106115221569702),(1208,1787985130246430726),(1209,279803768724151286813908172808),(1210,101715093651496),(1211,8560262140434176327816),(1212,1053947328648847525),(1213,3416373),(1214,9445872508949925167261),(1215,154485410668564),(1216,2793781),(1217,563000536660877341),(1218,7969952819276588228755),(1219,69822882570179958338142340),(1220,1139511872942481556),(1221,855785096015585430),(1222,15705039020),(1223,229253879201812),(1224,117111478722693),(1225,139104932921528),(1226,725165861937872960),(1227,1153060607593250925),(1228,3449209),(1229,21542936680),(1230,7822126636516986896468),(1231,116010826121366),(1232,4612122918173140230175),(1233,126457260597391),(1234,703187724824897537175839735820),(1235,563000534983155732),(1236,563003283292266516),(1237,563003283292266521),(1238,10330469432297236119560),(1239,4612100382582011887636),(1240,186926976696405),(1241,1711436584387575837),(1242,7969952819276588228756),(1243,972894631594893460),(1244,176475643224084),(1245,7416311777694326096017),(1246,65289410679057909309161617),(1247,1044959372391325892),(1248,136901613223960),(1249,8892402627796425637969),(1250,77681453849544552346599556),(1251,1531277205324603421),(1252,990910679573217485),(1253,7121289990348647751840),(1254,1157562007659642944),(1255,1139547611097530584),(1256,2150128559605231334346751075393563),(1257,209460992057380),(1258,871608923411475771952847912968),(1259,563003283292282909),(1260,1044959372659728548),(1261,1121523864859648153),(1262,563000534983155748),(1263,563003283292323869),(1264,8560307180828496044165),(1265,11806479192864883712025),(1266,1139529467276443853),(1267,83569393803297),(1268,139104932921513),(1269,14905446628855839596585),(1270,55616491367525793297137797),(1271,3449161),(1272,2892105),(1273,257520848017045989606123896840),(1274,31435650338658765257310216),(1275,983009019136208714960300400665),(1276,103366442524845),(1277,127558516768837),(1278,77380144839928223211192477),(1279,262470492258846274375257702404),(1280,76171182126846889913057476),(1281,623994324093810174514053849224),(1282,208923115102268),(1283,3449129),(1284,959382182504931349),(1285,229256563753020),(1286,194072191664188),(1287,4612122918174146920480),(1288,623994323983129722168370888837),(1289,17614238560735380151456110419145769004),(1290,229256563884092),(1291,101167217803412),(1292,126455112474664),(1293,194069977014340),(1294,1139538264241840324),(1295,1139538264241840292),(1296,869295895300423853),(1297,8560226109437932413073),(1298,2150158270771006118234128973406212),(1299,137454121795771),(1300,8633932011591884415126),(1301,16711876777),(1302,140754200363207),(1303,68725181423645),(1304,3579082717203660242976),(1305,563009333223923732),(1306,1531274456545533977),(1307,12987016787981905764384),(1308,77380144857964063204180141),(1309,563003285909766176),(1310,4612122918173140230176),(1311,119311306784792),(1312,140754200363221),(1313,16845750444),(1314,4612172442925433061408),(1315,4612172442924828983328),(1316,1711436585461358637),(1317,2695465),(1318,16712007833),(1319,53199193175658590463164552),(1320,1585329197751148561),(1321,62870636657588968671477894),(1322,810733700538114069),(1323,562996686692261913),(1324,4612100396326712680473),(1325,129757942939685),(1326,3579082699059235029000),(1327,1053946228801650845),(1328,140754200363189),(1329,208919893876828),(1330,277331515939624790701357154348),(1331,846777897163571333),(1332,103366442524836),(1333,8634116660276118233255),(1334,99136086609449551411879944),(1335,99136086609449551411879961),(1336,1387155418031357977),(1337,136901345706132),(1338,136903760969752),(1339,279803768023138999710949703712),(1340,3023201),(1341,279807093712985204193264795680),(1342,141303955292272),(1343,1531277205324406804),(1344,2531609),(1345,136901815607429),(1346,828761849185280148),(1347,1481701871268839432),(1348,71333560125763489279221905),(1349,279803768023161506162335227924),(1350,180875367579668),(1351,900799097895395409),(1352,136901815607460),(1353,756683907134595081),(1354,1265564827779727392),(1355,29319845686869884097691656),(1356,136901949825174),(1357,1139538264241578148),(1358,186930197864468),(1359,864776896871931929),(1360,27808430103891370167140360),(1361,9150292209824074612856),(1362,1531277205324800068),(1363,1585320401322614809),(1364,176480005619772),(1365,4612100385331260817440),(1366,154487558414356),(1367,15973802185),(1368,841892322562476023827675684884),(1369,1445673074249875476),(1370,19647332181193240051105812),(1371,140754468847806),(1372,7084252354570109820981),(1373,1044959372659425413),(1374,136904768659640),(1375,10330415389651463372805),(1376,37783101313542317509255200),(1377,229252201357332),(1378,194067829268500),(1379,7046949003121733664788),(1380,2213847997219260776468),(1381,10330415389651463487507),(1382,77380587377136758519431341),(1383,72845455256526777146785932),(1384,990910679572709509),(1385,1121523865061073049),(1386,136904768167988),(1387,11806208975238779363357),(1388,828761849185075333),(1389,118761350029447),(1390,9445818464106941358256),(1391,1368207),(1392,279796513545776008663348224020),(1393,89464347903039054343880729),(1394,89464679944432381115809817),(1395,1531292598487195668),(1396,1531292598487195673),(1397,77379886400860857776210065),(1398,8781695141205238923414),(1399,127558852591782),(1400,136904701427878),(1401,623979815286658158755375652997),(1402,15973802153),(1403,14497136787),(1404,136349576364152),(1405,9298059812248247607377),(1406,140754200355000),(1407,126457260597415),(1408,109413756452999),(1409,15571148975),(1410,69521204567138108836216985),(1411,11363757328497979400212),(1412,77379886400858658216083613),(1413,69520245219349387025907865),(1414,7969822190145161576581),(1415,136904701575352),(1416,9150665990447714410569),(1417,1044962122310688903),(1418,1035937873579024425),(1419,99136086640987943144554504),(1420,1153060609606951100),(1421,9445818460806795862192),(1422,7969952822025031950489),(1423,130857387475110),(1424,1044959369370869893),(1425,12101951378660031799304),(1426,117111143178393),(1427,140754199969961),(1428,99135754491495030840434705),(1429,138004548583588),(1430,1040432680938946695),(1431,633900866870027043695991521414),(1432,9298023808193663434908),(1433,131403989008559),(1434,9445872505100560695477),(1435,101167217893526),(1436,70126220906302428157116551),(1437,4464580457792821968916),(1438,9445602261634188050582),(1439,1053943480022565014),(1440,240188176051521727687804821529),(1441,136903694753976),(1442,9298239956233342033961),(1443,6494006103054195196039),(1444,140754200436920),(1445,16711753897),(1446,1139539361538744494),(1447,1878069769794920477),(1448,140754200207544),(1449,140753461821619),(1450,130857454854342),(1451,5760432127447098322723087904333844),(1452,4464580475937247068192),(1453,9298194926832661831741),(1454,1080973869852729385),(1455,123314603042287727034376258),(1456,64079746868077093224218708),(1457,10330320812410021150725),(1458,11806425149670160670752),(1459,1657386792460812336),(1460,1040446976133636246),(1461,9150454357554480742416),(1462,111225344864159682557190192),(1463,1671264),(1464,1531277205727518788),(1465,106115490029732),(1466,436899747094331412),(1467,990910679572979869),(1468,77380587593335931865243849),(1469,8117540287063797440645),(1470,13691781184),(1471,102768029845774438715006996),(1472,106115624247446),(1473,12987016787981905797152),(1474,17614096571487847391846150224063021060),(1475,1657386792460812368),(1476,10330505466592283009046),(1477,896302094599389212),(1478,869283249304879120),(1479,12987070831176964505632),(1480,208924121587772),(1481,869298094524989600),(1482,120960574890132),(1483,990909029500231837),(1484,186923151433795),(1485,139104060186812),(1486,4462657506695753403924265016958984),(1487,103366241058964),(1488,1585335794821242909),(1489,138548599619708),(1490,208915598762076),(1491,77378373754336014173970577),(1492,940931148534558564588571697184),(1493,1711436584052072507),(1494,18858582120),(1495,14295834772),(1496,1153060608667033781),(1497,139101174407332),(1498,9887819639268466335748),(1499,1153027620096901296),(1500,141295566585920),(1501,8781708652557031456840),(1502,132506655146185),(1503,120960574849172),(1504,99135754491495030974652441),(1505,108312969494662),(1506,10330505466592283009044),(1507,11806479192865621934111),(1508,99135754568056224505602065),(1509,815249400095285269),(1510,1531274456545304595),(1511,127007888842902),(1512,76170185763930494244798588),(1513,257506036793989633953746812936),(1514,22079807592),(1515,1085495069048881318),(1516,990909029164687517),(1517,4464580475937112850464),(1518,11806208967541325561887),(1519,9298131907781208539284),(1520,139104395952316),(1521,1053954476481241220),(1522,626470504595802700874704461969),(1523,1589788262325731336),(1524,28253823080),(1525,1085495069049110703),(1526,9445602263833614090415),(1527,1925350),(1528,4612100385331193577503),(1529,118761350307975),(1530,65289853509026811628535944),(1531,9335011874130735890456),(1532,9445872508951737270448),(1533,1139547059998924920),(1534,76473266007791356970631325),(1535,10367538587771379154952),(1536,9335137997463043424445),(1537,11678146703),(1538,1117025212766429304),(1539,1153060609002537147),(1540,12101951378659562012680),(1541,66801121450496542247518344),(1542,65289853518034010883276933),(1543,136903963353236),(1544,176478126571552),(1545,139104932954300),(1546,1337586683192983560),(1547,193528878342176),(1548,1585335794821406752),(1549,1153060608667254963),(1550,1085496166010273969),(1551,154487893917728),(1552,3579028655863706583048),(1553,1040450275272474759),(1554,959366236432547868),(1555,16107798640),(1556,8276094662233603991440655548694560),(1557,954848886466486293),(1558,99517547618454),(1559,279807698175895011507852148768),(1560,1139548160516661309),(1561,72544109439015985433673864),(1562,8560262142083443769477),(1563,7969952822025031950483),(1564,61151627840759837748313717404443615249),(1565,66498484090639526938181777),(1566,1153058959735111855),(1567,1153060609002741965),(1568,136905372795096),(1569,66801010733996155004666020),(1570,1585320400450560032),(1571,116011430297753),(1572,65289410679062857581273238),(1573,1121527164670107874),(1574,1711436585125814325),(1575,140754199969945),(1576,1585329197751697481),(1577,3088737),(1578,207264452149280),(1579,1585320400047513617),(1580,1585320400853147677),(1581,563003283292291101),(1582,207264452050976),(1583,4612122914324044054557),(1584,139104194404542),(1585,1139547609419489464),(1586,972886383512567961),(1587,111225344855152483302244369),(1588,7785431306752970793092),(1589,279807093712985204192258031633),(1590,8486475166888049688710),(1591,1062977068563013765),(1592,864795044384989340),(1593,7969822190145161560199),(1594,8560194582591138570249),(1595,9334921799940239065116),(1596,806236701269721128),(1597,8855193826645483528232),(1598,6198813158030546354216),(1599,9187550532977523703905),(1600,1585320400517603359),(1601,129757943226532),(1602,16712081592),(1603,55616491367525793297211525),(1604,136905037242564),(1605,959367887847833733),(1606,118761551610006),(1607,6678478045741919027240),(1608,7859128219301800099880),(1609,103366241099940),(1610,1044962122310951047),(1611,99517748945029),(1612,9445818464107209556049),(1613,9445804928566228877478),(1614,1387155418836803613),(1615,8486358059002610696360),(1616,139102516682909),(1617,136905171460193),(1618,1139548160517439581),(1619,12987070831176964382751),(1620,136904768561336),(1621,16711753912),(1622,828761849185149061),(1623,1035925232349929606),(1624,101167217877149),(1625,118761551609991),(1626,114859759342597481028755488),(1627,137454457340082),(1628,990910679573217413),(1629,16712081561),(1630,140754200232137),(1631,1585329197751197713),(1632,8117540287063193264261),(1633,136903694753945),(1634,563009333559468064),(1635,136903694680233),(1636,13909313446075121041416),(1637,18777597050402363529304283675741339692),(1638,8707908162161353261224),(1639,990909029500002437),(1640,15503769769),(1641,8560239617486827618436),(1642,1139548159443738781),(1643,79171347292193),(1644,9335178530960543547549),(1645,207261498900500),(1646,15975389310328519335968),(1647,136905372664009),(1648,140754200043673),(1649,972894631594926228),(1650,1585320401322909727),(1651,11806208975237504303121),(1652,140754200355032),(1653,104465954152614),(1654,11363757346092111798297),(1655,1139543212446990500),(1656,96716463884617087231197205),(1657,140754468823228),(1658,10330505461644010897425),(1659,4612122914324849532953),(1660,1878069770600489028),(1661,206716307120201),(1662,1387144422915022868),(1663,139102516387993),(1664,193528878866529),(1665,990910679572709523),(1666,77380144857966262831538351),(1667,169337474686996),(1668,65289669010057028514816133),(1669,140754200232105),(1670,111225344864159680946511889),(1671,13691453464),(1672,140754200109240),(1673,111225344864159681416273961),(1674,1071983720075411495),(1675,1121517267789783193),(1676,62871706577752443885592712),(1677,72845344589573134576918664),(1678,534850246823776878918754173062),(1679,1080990362527146057),(1680,120960574726297),(1681,1153060608801587372),(1682,77380587633866128682901678),(1683,16980517084),(1684,76473413523137769741950997),(1685,8560329682881567031432),(1686,1080985420899262576),(1687,65289410679057909309161607),(1688,141299593560214),(1689,136905372795064),(1690,141299593658518),(1691,1711436584387518493),(1692,1585320400047562769),(1693,6789217068525815013509),(1694,8560068465856640852101),(1695,136905372401833),(1696,139104932790456),(1697,1017926228882333860),(1698,1017926227338756229),(1699,131957436235919),(1700,106115221471382),(1701,1040437629144080534),(1702,1040432680939102358),(1703,972878684850561159),(1704,12987070831176628568093),(1705,1157562009003024610),(1706,1531292599292960788),(1707,12986944727637813362705),(1708,20771337592410081520240230993746149422),(1709,959382182840967316),(1710,1643872141999194156),(1711,13577880060690827116624),(1712,1085498367583994022),(1713,101167016493209),(1714,2150098845719447346883892655210500),(1715,70124486732196270763475077),(1716,136904768495800),(1717,7969822190145161552008),(1718,136902151176361),(1719,104466155503782),(1720,15772467321),(1721,65289853400915678606860438),(1722,12987016787981436035104),(1723,139105000104124),(1724,17181909161),(1725,1130524467044843668),(1726,10330559516384411435016),(1727,1697870804890583048),(1728,193528073035808),(1729,3579082717203525926944),(1730,16980492481),(1731,136905372786872),(1732,169880721203220),(1733,74962256311734759981383844),(1734,140754200363177),(1735,84628386370172851560062996),(1736,20771479616327491572077834781940203566),(1737,140754200436889),(1738,237502900961340),(1739,140754200436949),(1740,972894631594852373),(1741,1126036812013772990),(1742,1000352269719158943043914375200),(1743,15772328117),(1744,732894054785826105828969881608),(1745,10921215642752396894216),(1746,99135754491495030840434713),(1747,2292174757820739162940200808988716),(1748,11806425149670295044137),(1749,129203891798064),(1750,15772164220),(1751,12987566242529943396377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613582,get4 s2613582 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613582 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b746d8c3750ca5 0x11dc28c84a70bfa 0x21a40da85410a8a 0x36bc4608d9f103a) (w 0x1e1447d88990b6a 0x1f7c31a878d1272 0xaec15888cd0b0a 0x36ac161887f1b5a)) (q (w 0x18dc472861910a2 0x15dc44888d68b6b 0x186431b88e50aea 0x167422b48998b6a) (w 0x36ae15f83dc88af 0x12bc459845717dd 0x318443f81cb0a8a 0x16f431a878d1272))) (q (q (w 0x239446686190b6a 0x22641da87df0c6e 0x30c41ef445791d2 0x16ec2e081cb0a82) (w 0x115c47487df119a 0x1e3449c878f0e4e 0x115c6d6887e88af 0x226431b88e50c6a)) (q (w 0x74c5f98a5288af 0x22cc3de84fd0126 0x128425784b50ffe 0x294e0da854518b6) (w 0x13246cf881d10d2 0x36bc33d88c10d22 0x97c2de85c1076a 0x19342da85f3045a)))) (q (q (q (w 0x18d43c6893908ae 0x18dc47288cd0fbe 0x72c3d84bef8c32 0x21fc529881c8f63) (w 0x13246cf88690f62 0x97c5f78daf1182 0x1c9c22b85b5045a 0x18d43c689390f1e)) (q (w 0x18dc47288cd0fbe 0x14a4553425f8c32 0x97e44c825e88af 0x2b422dac51f0a8d) (w 0x116c2ac4619823a 0x12c43de445b88ba 0x29c481445d8a8a 0x226638e88cc8fbf))) (q (q (w 0x23a2416c82d0c69 0x226441649899312 0xb0c38e83e494a7 0x233431a878f0e4e) (w 0x35c238ec63711ca 0x214419e832b041e 0x239412f81390e3a 0x5aa38ec3b50c6e)) (q (w 0x1c744704aa7822e 0x259608989648e3b 0x148428a87ff1182 0x20744748ce51742) (w 0x16f42e0867b0cfe 0x24e438e83b504be 0x239446686350f1a 0x239238ec87f0c6e))))) (q (q (q (q (w 0x21fc38e863714a6 0x141422c84fa8e3b 0x1404018842c88b3 0x97c238816902ca) (w 0x6a40ea845c88e3 0x154c22c88b308e2 0xbfc07181e10aae 0x1e3435689390602)) (q (w 0x16fc2dd86350f1e 0x233412f863711ca 0xce45c088690e3a 0x1c7412f8139188e) (w 0x74439587fe88b3 0x1176466825f0352 0x116638e83c908b1 0x23943178d4b11ad))) (q (q (w 0x11c612f834d0c6e 0x1ffc29081111311 0x230444c872b0a82 0x233412f8d9f0666) (w 0x7344dd87bc8e3b 0x1ef6466825f0352 0x21a43c689390e39 0x1c7631b88e50c6a)) (q (w 0x38c2dd85c116fd 0x32942a048999182 0xdb42dd85c10f7a 0x1e3449c837b11d2) (w 0x1c7446684590c6a 0x1c123dec63711ca 0x199428a853d095e 0xdb42dd85c119e6)))) (q (q (q (w 0x24e41bd88e9119a 0x1c7422c86350f1a 0x1ef2382c63711ca 0xdec474836d1132) (w 0x184c31a87851256 0x18dc472871d08b2 0x97c09c87051166 0x12a436e461390fe)) (q (w 0x104c26a47058a1a 0x18d40d78c548e3b 0x23043ff8523103a 0x18dc47281190222) (w 0x1d223dec8cd04be 0x184c3de845906da 0x24e422e8b928f7b 0x8b419c86350f1a))) (q (q (w 0x184c22c836d04be 0x181a22ec63711ca 0x16846c5481d84e6 0x96c08b81ff13b2) (w 0x26dc12f86370b7e 0x230428084c916d2 0x21fe3de825f08ba 0xe1c47482390aad)) (q (w 0x45c08981ff0ffe 0x16fc2dd85c104b6 0x8e6434836d04be 0x12bc47086870c35) (w 0x138c28a853d0942 0x24e443f88b30472 0x16ec2de86350f1a 0x184c22c88cd045a)))))) (q (q (q (q (q (w 0x132431b88e50f7a 0x97c22e88c10a02 0x184c238825f0272 0x8e62828c48845b) (w 0x8b212dc1d11ae5 0x339a116c25f0272 0x1ab464e425f839a 0x117649589c688b3)) (q (w 0x15fc2c48bbb11ad 0x15d42df85bd10a2 0x11c631b88e5045a 0x8b42ba88911ae1) (w 0x8b6238863711ca 0x81a238c0fb0d31 0xa36113822b051a 0x237a037c06f0455))) (q (q (w 0x1d3c11445bb8bfe 0xb1c30345bd844e 0x8b41998b3e8b7f 0x184e2ca845e8b83) (w 0x2f5a31bc3330651 0xce46a4474f8b1e 0x1ffe1618b668f7b 0xc9a428c9710df5)) (q (w 0x3352434c3390792 0x85c2b7487f8c8e 0x8b41e283269123 0x74012822a9133) (w 0x230619987e49167 0x1bea31bc2ef0c6d 0xddc18342af855e 0x17a45aa48cd83c6)))) (q (q (q (w 0x8b44c648d78b16 0xaec15886fa91c3 0x23a6470832c91cb 0xbfa157c2b9055d) (w 0xee437d42b986ea 0x1a0443c4971876e 0x263603182289313 0xe0e0f18383060d)) (q (w 0x294e2a485e91ac1 0x1baa568c33912dd 0x1d5a375c4150e5e 0x162c2a8472f826a) (w 0x2194529886a96ab 0x2eee2ed81fe96ff 0x294a5f7c2c30c0d 0x15245aa4c318402))) (q (q (w 0xf1611683c496ab 0x2842130c22d04c1 0x8b42394a11845a 0xe5e116839688e7) (w 0x280252fc22d14bd 0x8b44a24a01845a 0xe3e116838e928b 0x17aa584c22d1611)) (q (w 0x8b44bc45eb845a 0x2d361168b4c92f3 0x2cd21cac22d0729 0x8b459f4b35845a) (w 0x1fce11687f2967f 0x2baa007c22d001d 0x8b416e4aeb845a 0x4e116801285bb))))) (q (q (q (q (w 0x182a00ac22d0029 0x8b460e460b845a 0x1cc61168730983b 0x136a1ffc22d07fd) (w 0x8b406944db845a 0x2d611680b481a7 0x2f8a4fec22d13f9 0x8b46924be3845a)) (q (w 0x32961168d229893 0x2ff24a9c22d12a5 0x8b44124bfd845a 0x2a611680a8904b) (w 0x3002535c22d14d5 0x8b45144c01845a 0x28a65d288e6845b 0x1e0a66ac1d10ff1))) (q (q (w 0x17a42b54ce5801e 0x1d5a679c58f19cf 0x24c2304d23802a 0x352e34388ce9a4b) (w 0x339600a801319c9 0x35860f885d10aa5 0x1d0a1f7c40f07dd 0x202a6b8c00f002a)) (q (w 0x19626b9c7c701ee 0x4c691465986f6 0xddc37f4d23801e 0xe043f54d8b86de) (w 0x1f6407b88629b3f 0x1f8407b886a9b5b 0x1f1407c87cc9b5f 0xddc36e4db394aa)))) (q (q (q (w 0x324e0fa8c929b6b 0xdb44164db78752 0x36ee1db86dc9b73 0x36f6081810f0f01) (w 0x8b26dfc3b90db9 0x12d43d7422d91c2 0x37060d481cf0a8a 0x198430f829b0729)) (q (w 0x2de62e984bb16f2 0x3c00a8013002d 0x42408d87729b87 0xeac3324dc58f8a) (w 0xbdc6a64dc78bb6 0x35c60098d709b93 0x24c26e5c5e70c09 0x37362ce8d4d0c52))) (q (q (w 0x373e3b5859d1261 0x1a825c2c4131709 0x1d126e8c0e901ea 0x9126e7c40d1b9e) (w 0x3732108c2110b22 0x3c43f14987930e 0xf3c6244dcd9006 0x29e653c86049893)) (q (w 0x2cfa6e9c27711c1 0x19f46bc4dd58f66 0x37663428d789baf 0x2a6a48ec67d1239) (w 0x7346ab4ddb83e2 0xfd60e983f49bbb 0xc52108cb130421 0x1dfa6efc11114be))))))) (q (q (q (q (q (q (w 0x10434f4de18e4e 0x3796342887a9bc7 0x18026c8c5c51b21 0xc4a24dc6070936) (w 0x2ffc0a64de7874a 0x173c20d855897ff 0x37ae24985369bd3 0x8da6f6c5490b25)) (q (w 0x83c6a6832b0cde 0x31ae0e68c6a8cdf 0x19ba6f7cb010811 0x260464e466f8b36) (w 0x37c62c88d2a9303 0x17226a4c3371a91 0x12d42a34d5d9aba 0x1a644b84df38392))) (q (q (w 0x268629089a09beb 0x2c9a3c4c78907bd 0x12d43024b27869e 0x73416383e29bef) (w 0xc0c1bb81e89bf3 0x19344944dfb8602 0x37fe15f83e49bfb 0x3272633c2c718cd)) (q (w 0x169c4c94d899b12 0x20be207882e9c03 0xf12701c4b11651 0x1de45b641df83be) (w 0x381e0e480c49c0b 0xa3411586ed11c9 0x2e162018b84851b 0x17c2558c5491561)))) (q (q (q (w 0x2eec2aa4e098542 0x7f42aa4bbb8aa2 0x106c4124e0b8846 0x3072412c5530aa2) (w 0x2d744234e0d980e 0x38464a982469c1f 0x173458c86211049 0x2d342f78c60904b)) (q (w 0x17bc2b64e1383be 0x21ac2c2883e9c2b 0x37ae6f5894e9c2f 0x3866426858511b1) (w 0x381a70dc29b0be1 0xc9270ec7530da6 0x17644a74e1f878a 0x20962d088249c43))) (q (q (w 0x5400780130e89 0x2a0654083069c47 0x29ae1308a6b1c29 0x187a50ec41b1439) (w 0x17541304e158ba6 0x389e0e58b749c4b 0xe5c1d585ed1949 0x38a60de87f8994b)) (q (w 0x9d666682750aa5 0x15442a9883110b9 0x17343448b190c42 0x162c641485d8b3e) (w 0x38ae1a08640999b 0xbaa716c5f1156d 0xbae06a80cd0532 0x197a717c71f07b9))))) (q (q (q (q (w 0x532718c5d90a6a 0x1d46104e3380ca 0x72c5454e358396 0xd7e1af83ac9517) (w 0x2eea71bc5c317dd 0x6f43544e39885a 0x1a453646a980ea 0x38ee0fd8a9a94db)) (q (w 0x2c5a71ec2b51b15 0x7600e88b31496 0x1262525c5e51995 0x106c29a84bd015e) (w 0x24f41f24ccb8bb2 0xbfa71fc1cd127b 0x1a41144e4183c6 0x2676089899c9c87))) (q (q (w 0x37a264bc2ef192d 0xcf441d4de98b42 0x8ee280823a9077 0x1a4a3ffc5850ffd) (w 0xcfc33744038806 0x1a4e33f8ca48cdf 0x292a652c5b71b21 0x37044ca4a4b8b72)) (q (w 0x364619c80b4932b 0x2652054c1d50151 0x1d45e9499583a2 0x161c2c088d897a7) (w 0x199c3248e249b83 0x53a324c3970cc6 0x522712c1c700e2 0x72c3e24e45837a)))) (q (q (q (w 0xd246fc4e47838a 0x16845bc85369c93 0x19fc323830d1202 0x325c5428dd4861b) (w 0x59a5bcc33305de 0x3c43f54dd58106 0x3e43fd4e4b8f96 0x1f6c07887fa9c9b)) (q (w 0xafc15a87009c9f 0x15dc2bf88529ca3 0x2d7463d8e0e9ca7 0x213c2c288de98f7) (w 0x395631483269c1f 0x103272bc0151021 0x39660098015001e 0x396e31482f514d5))) (q (q (w 0x397610788e1064a 0x397e45a8577115d 0x3022730c1b31041 0x14bc6b84c09885e) (w 0x29e653c85449cc7 0x522631c33b18c5 0x74c5844e6591e6 0x39a670989169ccf)) (q (w 0x39ae03a84af1841 0x10ac55d803909d1 0x1cde03a87369cdb 0x16245d6cbad029d) (w 0xdbc4f54e6f80ea 0x39ce10a82609ce3 0x38f61ef8e3d07c5 0x39d62a4858f13b1)))))) (q (q (q (q (q (w 0x39de2ec84250aad 0xf0273cc1e11ce9 0x14bc3cb43c184aa 0x39f63698abe9cf7) (w 0x39fe299852f1b85 0x3a062a481f71575 0x24c620684091261 0x32a741c1ef1a55)) (q (w 0xbd419641918322 0x42c3c14e8591c2 0x3a2608588a49d0f 0xddc183826507c9) (w 0x4c00a84069d17 0x20b2746c42b084a 0x19c34f4e8f8396 0x12bc62e4e91829a))) (q (q (w 0x6d44054c5d99f6 0x166c3378d8c9d27 0x33c6678822a8cdf 0x25c267ac1c719e9) (w 0x1a4c4be4d8d857e 0x1c9c37b8cf092fb 0x33c43b2854499e3 0x307e60f814c9d2b)) (q (w 0x3a5e67d8c531151 0xde01b80310199 0x762c380270039 0x9e25782c31279) (w 0x24f616182c70f55 0x372619e81311b91 0x3a6608381170f01 0x11ca242c4850025)))) (q (q (q (w 0xbdc1964473878a 0x3a762d289209d37 0x2162620c59f1881 0xc921a8c3510696) (w 0xd0c1fb4e9f8c56 0x310c2ab4ea185ca 0x1f0403888b69887 0xe841e28c009d47)) (q (w 0x175413b861a9803 0x3a9e593883e9d4b 0x53a754c0ef1591 0x2a1c2294a819502) (w 0x3aae2978b6e950f 0x48a68fcd1f1cbd 0xaac4c64e5f81b6 0x22d42bd88ae931b))) (q (q (w 0x15e44264dc19b82 0x3ab66e08853108e 0x11b25dbc337176d 0x27aa757c4ab0946) (w 0x128c37e4eb18dfa 0xb5616a82609d67 0xff275ac09108c1 0x138275bc1d50672)) (q (w 0xc9275cc41f0a16 0x16145ed4ebb842e 0x95438d4ebd8586 0x1c6e0358b6284ab) (w 0x237a5b1c06b157d 0xadc1f247ff8ffe 0x1a0443e437d86fa 0x15642a485b29d7f))))) (q (q (q (q (w 0x103c2e181e10aae 0x1cc59486070456 0x35c2594c443058a 0x7846664ec1897a) (w 0x3b1610588d49d87 0x16ee2db85b90b75 0x114c2268021082d 0x3b2662986349d8f)) (q (w 0xc0417f802503d1 0x3b2e65087e683d3 0x3b36040808d0ec5 0xf92767cd8b17b5) (w 0x14541b685470202 0x191c2e68d271632 0x24e43c787270cfe 0x15dc3f041018f1a))) (q (q (w 0x15dc4004ed18fb6 0x15f443a4ed38ff6 0x3c2054ed590f6 0x3b660778cfc9daf) (w 0x3b6e432857d10bd 0x3b763ed857d0fa9 0x3b7e440857710f5 0xf0e70883c31add)) (q (w 0x117a708c11309c5 0x2b5a770c46900a6 0x4843b94ad786f2 0x3b9625d800e9dc7) (w 0x33aa037c2c500dd 0x3972675c20f0662 0x10ac2ab4ee7867a 0x1a344414ee983fa)))) (q (q (q (w 0x4e45b44eeb8d12 0x15ac51c826096d3 0x19ec310864b17d6 0xf2434385e909b6) (w 0x3bb61f888b09473 0x383e46f8e0f0b06 0x22fa777c5751472 0x28a428a85210446)) (q (w 0x340448b4ef191ce 0x3bc475f8e1307f6 0x23ec1e483d11196 0xaac3c689390f0a) (w 0x18d43c5877916ce 0x232a5b3c8df1dde 0x2d9c4584d01895e 0x1e2c3bc85bb1a02))) (q (q (w 0x235477788df0c6a 0x34062c58a3896cf 0x89a5b3c8d516ce 0x1f740f080751862) (w 0x47c4278b9f1162 0x22fc6758b971a42 0x145429088670ffa 0x28a4626836d0702)) (q (w 0x16dc76288e71722 0x219a514c87d11aa 0xc6c4738c4d13f2 0x16dc2c58a530202) (w 0x6ec1ef836d11c2 0xed43c787271036 0x1e3c37b88d51452 0x3bb2080c87d0c6a)))))))) (q (q (q (q (q (q (q (w 0x1ffc2dd884f095e 0x1e2c3bc810111be 0x40643e88d50c6a 0x2abc42785891161) (w 0x27e670785e91136 0x232c31a87870201 0x18c4080c9f916ce 0x16742b7463191aa)) (q (w 0x12bc2dd47878872 0x40446a49f991be 0x15bc3368a2c8203 0xcb2514c629046e) (w 0x23545148b678cf2 0x15c25c8c10111c6 0x238c46a8b91145a 0xdec5224a2d8202))) (q (q (w 0x6cc516867d11ce 0xd0440d887d0fba 0xcb419483b50792 0x238c46a85b71452) (w 0x404471858d0202 0x24ac5584a2991aa 0x13fc45f80f712f6 0xcec34283fc945b)) (q (w 0x72c155887d0792 0x1bbc0a782290352 0x1d407b8a2d0d96 0x13fc45888bf1196) (w 0x2916337884f0a06 0x13ec31e86271aa5 0x163452687dd148a 0x2354514820109e6)))) (q (q (q (w 0x28ca514c10111c6 0x2ac607b8a458a42 0x2af447388bf1196 0x237a5c8c5b71326) (w 0x19f434188e71582 0x13bc31e4ac18b6e 0xcfc560884e972f 0xcec43e81b3172e)) (q (w 0x4e43ee881b1722 0x28cc29088ca972f 0x16345cb4b9f8b6e 0x40447188d51452) (w 0x4ec56c873e9453 0x2a144708b3f032e 0x622675c33505de 0x1d4c03886df0146))) (q (q (w 0x22fc29184d7028e 0x46c090836d0ffa 0x1cfc0da80191506 0x4e409d813d0fba) (w 0x38c235824f024e 0x6ec1618a78828f 0x19bc32e884f10fa 0x232c2578ceb028e)) (q (w 0x166440d88df1162 0x28a443383351b0e 0x18c435b88d50b72 0x22fa0a3c10111c6) (w 0x2af407188e7173e 0x93e19a8ceb1326 0x22c446586cb1b1d 0x11ae4278503145a))))) (q (q (q (q (w 0x18f446581cb1581 0x11ac07b88be8b33 0xcec43e859909fe 0x213c52687dd1722) (w 0x93c4338b970cde 0x40447181470aea 0xd04587410191aa 0x93e19d8b42828f)) (q (w 0xcaa235c3351955 0x22c553459995fe 0x28a631781008c63 0x3184195860b1c11) (w 0x22c2305c87d0792 0x1de45a585bb095e 0x3134161879b109e 0x239c46f81cb148e))) (q (q (w 0x93c6a0868310fa 0x1e6e2db84ff16a2 0x239c67b8b4310f9 0x376443e4a2d9a82) (w 0x38044734a4799ee 0x72c3054a47948e 0x182e0a5814f024e 0x182c36787790b75)) (q (w 0x239c290890a8b77 0x321446f84af0b76 0x22c4523884f00ea 0x22fc07b8a2d0a06) (w 0x156c2dc85b70f36 0x33dc6b4887c8b77 0x2af44c988bf11ce 0x321446f460b8aea)))) (q (q (q (w 0x16ee30585ba8f37 0x14a445f8b770ff9 0x24e451b85150a42 0x22c42578b870efa) (w 0x15d434188df1956 0x3504321864111ce 0x242a305c81b036a 0x237c2908579095e)) (q (w 0x16dc33e868311ce 0x1cc447345b98b72 0x1e6a398c5150a42 0x2e943ce8939146e) (w 0x153460947318e62 0x15365308b351522 0x16e42a6873111cd 0x140c27f88b1117e))) (q (q (w 0x219c40d81b50c16 0x28a447188cb0b76 0x5439f45b98202 0x1ff47188013001e) (w 0x53c365897b193a 0x3dc0e58ac100ea 0x16ee67b88e70c8e 0x16ec45885031d39)) (q (w 0x53a2ddccf711ce 0x2e1c3bf86d319e2 0x237c03a84af0586 0x72c2d2859f1162) (w 0x16ec45f8a410aea 0x219c43e81cb1582 0xcfc19a833b109e 0x182e31788e28b77)))))) (q (q (q (q (q (w 0x1f7408085b90b76 0xd0430545b99196 0x1cc6627860a8b77 0x16ec398867d0c15) (w 0x22fc68b87fc8e63 0x1dfe28a85210a52 0x16dc40d81bb11fd 0x238c5a1887d0efe)) (q (w 0x1dfe46588e70c5e 0x1cc43bf85070c15 0x40608085b90b76 0x16e64338c4d10f9) (w 0xc5e18b836915fd 0x52a2ddc59f139d 0x3a34270460b824e 0x1dfe61a84068e63))) (q (q (w 0x2aaa3cdc0f70291 0x161c5b647fd8586 0x23fe09c832c9037 0xca2485c47d0b91) (w 0x7342a2499385de 0x180e6f08602939f 0x11b4094812b0d41 0x28b619b898a9453)) (q (w 0x291e0e381b30f4d 0x291c40681b10f5d 0x17e02f832c948f 0x22aa4bfc97f029d) (w 0x2d32541c7b700e2 0xfa619b83e91316 0x3dc548caad029d 0x39cc2b94b4b80ea)))) (q (q (q (w 0x20a44234b778a92 0x1d45f34b879526 0x53c01084d49723 0x24ac3b286d301ea) (w 0x4ec2034b978eb6 0xe1c4864b9f827a 0xadc1bf893e921b 0x2eac37d493f8396)) (q (w 0x18bc43d4ba5996a 0x33ae323866497cf 0x39021a8c35110d9 0x18ac6714d53870a) (w 0xacc15a84b89ad3 0xbdc09d80e08567 0x2f6400b40e1899a 0x145429085290e8e))) (q (q (w 0x363e20d8c7a8973 0x172a594c4b31651 0x313a6f0c7010ee2 0xd0409c8a990ce2) (w 0x383e2c685549c03 0x4d40ac8e830e8d 0x166c3378dc91dce 0x20520acc1470682)) (q (w 0x344c3be89391902 0x18fc4e68ca30bc6 0x5644248587095e 0x22ec09f8633122a) (w 0xd046c388c3028e 0x5e407f41478b1a 0x1b04180835d1166 0x1464652846d076e))))) (q (q (q (q (w 0x179c2e289b30caa 0x1de468986070bca 0x1c8c4bd88fb140e 0x6ec1f2871f0e42) (w 0xda445588bb095e 0x21dc46382c306f6 0x22fc4458b431a82 0x38044308341027e)) (q (w 0x230c51588490af6 0x3fe0a388bd1976 0x20520a3c37b07b9 0x4fc53a40ff81fe) (w 0x292c2ff40ff81fe 0x5e61c783f882b3 0xd7619f859b1a55 0xc022cdc0311405))) (q (q (w 0x22449846c186f6 0xcf410782451076 0x2b6c3bf477d9b92 0x10e4143850508be) (w 0x20ee33e8e2c8eff 0x3b1a48ac5cd1999 0x6ec41645fd8bfa 0x33361c0882c9263)) (q (w 0x31b2695c1bb18b9 0x31b628084c90272 0x155a6c3c4310899 0x191c6bb4dc98bb2) (w 0x11c607584709aef 0x3542385c70b1a6d 0x1a3c5a44d37895e 0x380631788a49aa3)))) (q (q (q (w 0x38c0a18b23177d 0x2c8e2e286508287 0x155a720c5150445 0xfbc3084e73940a) (w 0x3a0e317876a87df 0x3a7629087350f09 0x2fa632a8be90f31 0xf9275fc32f12dd)) (q (w 0x312762c2c7038e 0x6ec40840c5838e 0x19520e3c46f16de 0x375c3cb4ec78a3a) (w 0x11bc5b781c718ba 0x71c1f182c30e86 0x140c2d889209baf 0x36066c084609dcf))) (q (q (w 0x1b741b78db70f05 0x1cac25385171b86 0x24e46ba85450a82 0x3b9c45286350f1a) (w 0x100439f8dd71c46 0x1d0c15a82bf07be 0x2dbc0e383e30586 0x31743a24db788de)) (q (w 0x1384773c4fd1baf 0x3492776c40b080e 0x151c71184a109fa 0x101c77685151152) (w 0x1e3449c81c70812 0x34962378b6f0c6a 0x2c9400b83790f05 0x13fc685401799fe))))))) (q (q (q (q (q (q (w 0x1dcc69287970cfa 0x101c6db8747002e 0x1d0c6fc879107be 0x2dbc0e383e30586) (w 0x15dc6e7401788de 0x1e5a592c4090b06 0x5c2ba8b2513d2 0x71c1f182c30e86)) (q (w 0x12bc2a2401788de 0x2dbc0e385030e8a 0x27a6392893908de 0x27a427d83191a81) (w 0x102c204840d0c5a 0x1d0a4f4c0170c8e 0x18d42c285771b9e 0x2294685ccfb164b))) (q (q (w 0x1c844cc840913d2 0x3b9c27d4017802e 0x11924f4c40b0812 0x13f44ec8787045e) (w 0x15dc71187430ed6 0x18d467d85750b0a 0x11bc2048407081a 0x13ec2828dd68f0f)) (q (w 0x349620584090272 0x266431a85751401 0x26643c34db78eba 0x33dc3d887470e42) (w 0x11bc5b780170eae 0x151c2fc86509b9f 0x23ec4cc89390c6a 0x17e638f87210e4a)))) (q (q (q (w 0xdb41618c930e85 0x12e42fc83df07c6 0x34943b98dcf0f06 0x11bc5b781c7080e) (w 0x27122fcc0170eae 0x1d0a419c83305de 0xf8c1618a010b4e 0x1d1451b87650e4e)) (q (w 0x11bc0e3840d0a06 0x1d5c20384b90be6 0x2dbc20584091066 0x11bc2fc8797002e) (w 0x1dcc67b8746938b 0x1d1a6e7c50709fe 0x1dcc290850f1b32 0x13ec09381390a82))) (q (q (w 0xf7c39289391b9e 0x101c4e2878306f6 0x2dbc0e3840b0812 0x17e43cb80170eae) (w 0x1454776401788de 0x17e627e87451d2e 0x1d143ab84b91d2d 0x101c20684fd1072)) (q (w 0x34943b982ef0816 0x27160e3846f16de 0x1052614c3bd1851 0x286c5cb88fb1646) (w 0x1c043948c290eb6 0x20441db83b912e2 0x100439f84b90f52 0x31743b98017080e))))) (q (q (q (q (w 0x71c2378b6f1a4a 0x271645289c50e8e 0x3a4250dc2ef1071 0xee436986ff077e) (w 0x1d945cb87a9076e 0x49c3b98a371022 0x2a6428387450e8e 0x1cfc4e2850309fe)) (q (w 0x5c1da81c70802 0x102c50d87570972 0x11bc5b78407081a 0x22946db8540938b) (w 0x1d5c25c89c51066 0x1024203840d1436 0x11bc5b781c70816 0x145427044b98be6))) (q (q (w 0x1d1c2058407147a 0x13ec09c877319ee 0x2dbc0e3840b0812 0x20ce25c878308de) (w 0x1dcc67b85f90e8d 0x20cc6e788a51a4a 0x1e0c2378b6f038e 0x3dc59d45f98972)) (q (w 0x15dc2b7876a9067 0x2716204840d0aea 0x38c07b84e50e8d 0x350445289c51676) (w 0x13bc31683210632 0x102c203840d024e 0x17e43ab8647038e 0x369a18cc4b90f06)))) (q (q (q (w 0x24e47458545077a 0x1e3c3c687270d5a 0x27a43a380f7164a 0x71c200873f18ba) (w 0x12e43c1846f16de 0xc6440883b9076e 0x20ea190c0170812 0x1d0c19f866f1316)) (q (w 0x1d1c25780f71c6a 0x1e5c28184ff0e8a 0x102418c84fb0642 0x17cc2378b6f0816) (w 0x12e43c18017076a 0x38aa00bc5f90eae 0x229218cc67d0a0e 0x2dbc0e383191a4a))) (q (q (w 0x71e2fc875708de 0x5e0e380170ee5 0x71e20584090495 0x2802125c4ff09c9) (w 0xc6659385a70d16 0x14f2190c0751af9 0x1a145a844018a42 0x3dc17787828973)) (q (w 0x1d0c40881b51cd6 0x17cc68887450632 0x5c5be8685080e 0x1034205862d08de) (w 0x2df419d84b90e8e 0x2df218cc46f002e 0x17e623780170676 0x19041e484ef064d)))))) (q (q (q (q (q (w 0x1a1418c86250bf2 0xc66237801716fa 0x2dbc18c8ce11a1d 0x11bc00b8b7d0d0a) (w 0x1e442828eb48633 0x128425784b51c46 0x17e62378409080e 0x1d5c345c87f1b85)) (q (w 0x14f428a85210a46 0x5c5be878d1272 0x342c2378b6f0bf2 0x1cfe18c88a50812) (w 0x6bc274899d1b85 0x24e429e85450a2a 0x204420387870f1a 0x2dbc2fc8319114a))) (q (q (w 0x1cfc3a3850108de 0x5340318d808bf3 0x1e3409386d31272 0x1e1c4f484fd0f1e) (w 0x31747118409080e 0x17e43b98811036a 0x11bc5b78319114a 0x22942048d0a8e7f)) (q (w 0x145434543198632 0x30642a0872b0eae 0x1d1c18c878d1272 0x17e43b981b50e7e) (w 0x5c5be8b6f1022 0x169c500431988de 0x1a2e5998b768bf3 0xc2618483630aad)))) (q (q (q (w 0xd8e35184cb06cd 0x118a395c58711d5 0x26fc500473f897a 0xbc231478788be) (w 0x1544140848903fe 0x15d461744639402 0x45c27247918c7e 0x197402d896e9317)) (q (w 0x2d924cec2ef065e 0xe040de86571232 0x1d860e687609233 0x26fe16081b707c9) (w 0x151a4e2cc150455 0x286e25589e98a4a 0x29f2591c075183d 0x16342274b2596ca))) (q (q (w 0x305619d8d50964f 0xe3a506ca0d146d 0xd243b042d185a2 0xb0c0a34c1f8962) (w 0x276e2d389da828f 0x92a670c4c90495 0x92e264803d0072 0x342e44c82f504c1)) (q (w 0x83c13083650659 0x4ec5f582f70e12 0x2fae298800e86cb 0x1e3449c84450a89) (w 0x36c06f81989a1f 0x2c1e0778b0681bf 0x195a61bc4cb186d 0x137a1c4c3890b8e))))) (q (q (q (q (w 0x3944f54d118b12 0x66c1b0819e81cb 0xd860d785408337 0x7061c081c107c9) (w 0x383a118c3390461 0x141c5694d258a92 0x262e210898a95a7 0x100a22cc4590ec9)) (q (w 0x2f34032807508fe 0x1c6c0a7818909aa 0x3c436886ab0ea2 0x16ae28185aa979b) (w 0xfca625c5491895 0x27dc37d8971055a 0x1b4c47d8bc7196a 0x202c3b2875b0e4e))) (q (q (w 0x72c433885b1832 0x27ac5ee4d518a42 0x12ac25186fd0dba 0x2eac65a8547077a) (w 0x1b4c47d87250eca 0x35f629086cb0da2 0x12bc32889690b91 0x23ec3b685210956)) (q (w 0x25a64b883e28edb 0x151c3b28727196a 0x23ec5d589eb0eda 0xef4757476d8a42) (w 0x1a843b6875b0a8e 0x1afc5c4812b0d3e 0x72c6be89f7077e 0x1e84432476d8a42)))) (q (q (q (w 0x360609984fa9afb 0x33925f1c00f17c5 0x25442714d99890e 0x369e26785150a52) (w 0x1e0a153c2a7017d 0x13826dbc1370266 0x21bc7468ce50a5e 0x33926e1c4c909fe)) (q (w 0x13bc1954dcf8bb2 0x31c4631833b1baf 0x29545e94c638542 0xaac0f085811382) (w 0x16ac30f855910be 0x318c716859f1692 0x32243f68865035e 0x202c672848d0a6a))) (q (q (w 0x20fc4318ab71b32 0x373c609867d1af2 0x217c1618a768b57 0x15642cf85a510d6) (w 0x6ec29b8859091a 0x77c41f88591016 0x19f42d58d79076a 0x60c609836d10c2)) (q (w 0x21bc6e186331222 0x1fb47188ce49383 0x21bc33e86471382 0x29de6e7886e9383) (w 0x21845a6835f0b55 0x270413e8ce50a6a 0x24444378dc31826 0x16aa4e0ca770c66))))))))) (q (q (q (q (q (q (q (q (w 0x14d44e08c7103be 0x29dc4888c1319ca 0x21bc6e188610c66 0x12fc70a45ab90c6) (w 0x12c454a8e249223 0x29de00581229383 0x2a5609e813b0f05 0x166a48cc52d1231)) (q (w 0x7dc2a98555091e 0x2f4e655885e8b37 0xfda631c52116e9 0x337a6bcc67b1c36) (w 0x30544364dc38a06 0xf441a88c4e9b9f 0x327a1a8c86d0d0a 0x192c31f89530b1a))) (q (q (w 0x1e442f1867b0c4a 0x6a40e987ad096a 0x21ac342838f07f2 0x16ac29082ab1b9e) (w 0x21b443184b910c2 0xa6c14a8c9a87f3 0xcec436868507f2 0xef214ac3c910da)) (q (w 0x298c3a0879d1272 0xfe60da852113ee 0x1b4c1fc85e50f21 0x23f43b288650b8a) (w 0x12d42908b8f0f92 0x21841b6838f058a 0x399c25c83f70f5a 0x216c0da833b0792)))) (q (q (q (w 0x373c435868510ce 0x1f3443685ab10c6 0x3a9c405829506a2 0x21b214ac86d0d0a) (w 0x321443643519ada 0x1cde39b8a3687f3 0x313c3e68db3037e 0x14a434283f910d6)) (q (w 0x16ac14a87ed10c6 0x20fc43684b910c2 0xa564368bd306a2 0xa521a8c7011851) (w 0x181a14ac86d0676 0x2baa1fcc5870576 0x2c6a168cb0905a2 0x2b723c8c5a10976))) (q (q (w 0xdb451d4b098b16 0x313e4fb874097a7 0xa5464dc62f10c9 0x136c5848ce49adb) (w 0x3832584cd6d0bd2 0x33926b6c2d3169a 0x45c0ff85590b9e 0x373e264850109ca)) (q (w 0x37e674685cf16a9 0x3b6c2c1886b19ca 0x366422f4e0d90be 0x39942a34e0f8872) (w 0x88c7078c9a9c2b 0x383e2ba8e0d083e 0x3a043c18d6106c9 0x13f47064365992a))))) (q (q (q (q (w 0xbe45354d619c1e 0x10fc6db84fa85f3 0x39ba6dbc7830246 0x36dc08387cd037e) (w 0x163c01c883f10be 0x1fb42a885570b22 0x138407185310926 0x13246728e8d19c6)) (q (w 0x343a01cc8630a92 0x1cec5378b171d26 0x20fc03a8cfb0f1a 0x217c28087cd1ac2) (w 0x21ac01c886309fa 0x7c474685548073 0x13242c8854905f2 0x152464a8e810f06))) (q (q (w 0xd9201cc0390b22 0xbe62a480390b16 0x1cec113879508a1 0x18d43c7878d0dee) (w 0x80442f842f00ea 0x156c5bf8bbd11ae 0x20fc2c585f30a92 0xd966b0803905f2)) (q (w 0x162c5aa85d11b9d 0xbe41b287cd1d1a 0x19c34c40398072 0x160c43542f980da) (w 0x3b242a3436590be 0x8a41008b1e8f2b 0x373e01c88609a1f 0x35b2706c3810ca9)))) (q (q (q (w 0x39a44324d6d8d1a 0x19342d5886d0c5e 0x163c50e8ce49c1f 0x16ac4368c9b0a92) (w 0x1fc2304e1b8c9a 0x31a60458c689c47 0x2a925d3c2e7174d 0x11421b4aa58822)) (q (w 0x3252022c44d08aa 0xca222ac5490b22 0x2fca64ac2f70276 0x3996264885f09fa) (w 0x14e264805309f5 0x13844a8851506c1 0x1e3449c8e8d09ca 0x140443184cf1016))) (q (q (w 0x358431a43618992 0x3104436436186c2 0x20fa733c50106c2 0x5cc5258d1313b6) (w 0x1de40c3838902ea 0x1d6c3af86df11f6 0x15e425785430eca 0x21947328e6710d6)) (q (w 0x41c6db84090702 0x38c08b89510226 0x33940dd847519c6 0x13ec267885b1016) (w 0x13242808da70272 0x216443685ab10c6 0x3a1a1b0c361052a 0xe44364951823a)))))) (q (q (q (q (q (w 0x29de0088a7693b7 0xa526d3c42b177d 0x36de14a8c9b0072 0x13f420c895109d1) (w 0x1b72733c85f1cca 0x14a4437449d893a 0x217c7338e1b0fda 0x399e4318ce50a2a)) (q (w 0x145467284ff1391 0xee46ac49c98992 0x72c5e383f307ca 0x3a342e784989ab3) (w 0x315c25087ad015e 0x1e3443589390a8a 0x21b46b0863518ba 0x72c29487ed1392))) (q (q (w 0x33944318db710b2 0x399c1b087cd0a2a 0x272633f8c3e8fdb 0x16ac4368c5d10d6) (w 0x72c73387ed10de 0xd843e68ce510c6 0x1d023f6cdb710b2 0x11743ad4c3f85f2)) (q (w 0x399e51f84e288bb 0x10862108b9f179d 0x170408281f9142d 0x16446ed45c18666) (w 0x23ec5244b9f8a92 0x162431a4a498f0a 0x17dc2178d0e9d03 0x1d42c38da508a2)))) (q (q (q (w 0x8a42f18d148bef 0x52a687c2c31a26 0x2ca43f04b87970e 0x34563f187cb0b12) (w 0x37d2052c1c50149 0xadc6fac1290256 0x1c9c36983e5029a 0x6cc740882d0f1e)) (q (w 0x4ac34c4e878b12 0xedc34e4e918252 0x11ec2014e978772 0xcb2201c4d909ae) (w 0x290c31642a5854a 0x9742a482ef099a 0x2464475425d84b2 0x200c44187e310aa))) (q (q (w 0x123c00a447b918a 0x9840fc85550aa6 0x246612e8549042a 0x37419686750c59) (w 0x24642b682ef01b6 0xa1418940dd8a92 0x98233ac1f90aa6 0x97406e86751606)) (q (w 0x1d8a06ec2ef0a92 0x1024673425d8632 0x16246648e808ceb 0x10fc448491980ea) (w 0x3326214800e9123 0x17a43b14ce7880e 0x339c2aa81fd0632 0x152444880dd0ad6))))) (q (q (q (q (w 0x7f466485548ec7 0x152444880dd0812 0x177447040dd8ec6 0x332626688388ec7) (w 0xf3c52181f90aad 0x246420780150ec6 0xccc196862d0fc2 0x102464a813b099a)) (q (w 0x159421782ef0a92 0x23ac2c88853087e 0x163c2c588b50b1a 0x26b440f4ce781ba) (w 0x3a4d6c32d024e 0x155c4d688e10bba 0x24643c7840f0da6 0x10bc17785491d02))) (q (q (w 0x22d403a81fd0aca 0x23ac64b87e10b1e 0x16442c588530b1a 0x3afc4404ea781ba) (w 0x15942c582ef1d4e 0x10a46e44ea781ba 0x3a9c6734dc9801e 0x37260fe8dc899cf)) (q (w 0x3a9e3e58b290f45 0x15246e48cc90631 0x3326673843f05de 0x3160628bcb1d89) (w 0x21d45e5c39b16e5 0x1bdc03781e1018a 0x18d43c787270da6 0x3abe17787d5108e)))) (q (q (q (w 0x20a45eacbd508a5 0x2a4c5ea4eb58966 0x3abc2598eb50f96 0x2f2c06288829527) (w 0x1b4c37b822b03c2 0x12cc229873d0e4e 0x215445b8ea3058a 0x3161778a930fc6)) (q (w 0xbbc64a8cad1bdd 0xfe08d803e858b 0xc6409d87630659 0x7842ab8157007e) (w 0x1e3c20786f70456 0x20a416186351232 0x1f043d587af0f46 0x152404e80c50f6a))) (q (q (w 0x16342c7857505de 0xcbc21f842f0b22 0x3742c58565058a 0x23840fc8de6813b) (w 0xbbc09d8109065a 0x31c06482a8818b 0x297c24988e11206 0xfc1898557074a)) (q (w 0x10240fe84290236 0x152404e80af018a 0x3742b2856105de 0x11ec477403f887e) (w 0x1e1450a87e4813b 0x170c0d486351676 0x1f3c1c08dc4818b 0x6a406281490fca))))))) (q (q (q (q (q (q (w 0x3a9c3ea40c581c6 0x1de406282eb170e 0x1e2c36986f70e76 0x27431a878f0f1a) (w 0x122418980e3005a 0xc242e181570bba 0x18b40fe84290aae 0x49c09d84f70812)) (q (w 0x1524192832d065e 0x16342c7857505de 0x3742b2858b0b22 0x339c664803f087e) (w 0x1f5468a87a2807f 0x3163b1803e813b 0x31e0fe84290aad 0xc6426686770c59))) (q (q (w 0xbbc2a480c5018e 0xfe01f8ce7087e 0x200c6e682c30d51 0x1f8c42a88b71106) (w 0x540078408818b 0xc6201fc43f007e 0xfc64b8333192a 0x3742b2843f19ce)) (q (w 0x3ba4249800e807f 0x14c40bf40c79b4e 0x54064c42509ce 0x102409d86a306c6) (w 0x10fc2648873018e 0x32201fc549007e 0x1a8c1b180150992 0x1782063c5490276)))) (q (q (q (w 0x3ba4189865b0926 0x15ca064cda703fa 0x3220abc2170ce6 0x43406340c98242) (w 0x18b40ab80c904ba 0x162c17785490992 0xa92063c03f01ba 0xbbc1308b77042a)) (q (w 0x1a2c4a240c9807e 0xcbc3a48a85071a 0x350a0abc03f05de 0x7e45b9417f83f2) (w 0x2cb2115c3c5128a 0x2ccc11542a5826a 0x15cc177832f1d76 0xb1601f8549042e))) (q (q (w 0xe344a283990d15 0x197406d825d14ce 0xbbc1978157058a 0x36e01f80dd0b16) (w 0x207c03a81b3029d 0x155a0abc1390fc2 0x7f401d8a67050a 0x2cb447b825d15e6)) (q (w 0xbbc2a480e302ae 0x163c45a859110a6 0x36c06e858b1102 0x97409e8b2c82af) (w 0x162c177815715b2 0x36e4189415781ba 0x238440f81f90366 0x2204177832d076a))))) (q (q (q (q (w 0x3742c5857501b6 0x1a742968baa850b 0x16f452f86e51002 0x99415680190626) (w 0x89c571825d03c2 0xbec1008215042e 0x99603a88df05de 0x9944d6831d0509)) (q (w 0x1bdc369857505de 0x3a043c288fb0f1e 0x31c46180db1102 0x214c19987e100ea) (w 0x163c2c588b50b22 0x6cc40f426581ba 0x1d413280e3029e 0x23b40ab83330fc2))) (q (q (w 0x2204740878f0da6 0x22d42c8885301b6 0x55e06e858b0b1e 0x4ec57b85c10a21) (w 0x16342c7815704cb 0x55e063803f01ba 0x3742c6858f04c9 0x972142c0c7007e)) (q (w 0xbbc64b8333054a 0x972152c0dd0b16 0xb161778ad9027a 0xa9c01b8a470139) (w 0x155c1b68b650352 0x4f412e81fd0626 0x344c30084a10b86 0xb1418f85730bc6)))) (q (q (q (w 0xfc2c782ef0a92 0x1bdc39382c301b6 0x1cec2ba858d0f1e 0x33ec3c587790f1a) (w 0x3742c881570b16 0xfba01bc285054a 0x297c3f287c50a5a 0xcb4100821515ca)) (q (w 0xc4c1b683dd076a 0x23ec16182ef0a92 0x89410088e8813b 0x15d417781e103f2) (w 0xe9406442c581ba 0xb1404e43098726 0x1bdc14282a5006e 0x33ec3c787850e4e))) (q (q (w 0xc4a01bc1570586 0xbbc162809d8612 0xc4c1b68b64858b 0x97440981fd0366) (w 0x278c3fa82c5027a 0x18d43c787270dee 0x162c17782a50faa 0x3742ba858f0586)) (q (w 0x163c01b88b904ca 0x55c063803f0b1a 0x2a143f9403781ba 0x1a4433d426585de) (w 0x2384325832d0ac6 0x162c2c682ef0192 0x2b9a162c0db01ba 0x164418487eb1c96)))))) (q (q (q (q (q (w 0x7e4162431d81ba 0x215c177831d0626 0x3742c88285054a 0xf946c683de863b) (w 0x5341df836d05f2 0x20240fe81b30626 0xc74093813d04ba 0x24ac14282a50f96)) (q (w 0x1e3c3c287270da6 0xdc421884719f6 0x162c2c782ef0202 0xde06e859102ae) (w 0x53418ec1b31029 0x1d467d878f0da6 0x163c45582a50fae 0x3742c880c71092))) (q (q (w 0x2721b1c13b024e 0x278c26f87f703c2 0x33ec3c787270dee 0xd8c13283330fae) (w 0x212445588c70586 0x163c2ba82ef006e 0x3742c88157018e 0x1f5c18e8e6e806f)) (q (w 0x2584411409d9156 0x178c1da860107ba 0x8040d98573065a 0xb0c1778ae51cde) (w 0x24ac3c786f70e4e 0x18d43c587790f0a 0x18044b083dc863b 0x15cc19685e3076a)))) (q (q (q (w 0x2b9c6e2821706c7 0x38c177831d0fca 0x24ac3c787270586 0x18d43c587790f0a) (w 0xf8c0d98812863b 0x97410b832d076a 0x278c3fa81090236 0x1c9c18e88b90faa)) (q (w 0xbbc04e86350f1e 0xa9204ec2c301c6 0x2a740bf431d820a 0x1e1449582c51ae2) (w 0x274424884719f6 0x162c2c785750a92 0x16440ab80c7007e 0xdc18e80e301ba))) (q (q (w 0x2cec0d98808813b 0x204a0bfc1270f96 0x2cec0a581b300ea 0x18d43c786d3024e) (w 0x4f45738dc4858b 0x1e1449582c50fca 0x33ea162c0e30c6a 0x22ac3eb80751afe)) (q (w 0x274093817f058a 0x15d401b80e3063a 0x31c06e85910b1e 0x6d443c403782ae) (w 0x1d43c786d3029a 0x203409c87cf19f6 0x21d42c88841024e 0x27606d80dd0b1e))))) (q (q (q (q (w 0x32402083570519 0x7840fe81f904ba 0x3742c585750ab6 0xc2457487ee8193) (w 0x5fe06d80c710ee 0xbbc14280c90625 0x1e3c37b807510fa 0x33ec3c2892b02fe)) (q (w 0x1644420858f10ea 0x22140ab809d01ba 0x15ca064c03701b6 0xa36177817f96ce) (w 0xb16084811b04b9 0x85c1628ae70fdd 0x24ac06480e3051a 0x162c2a48cfb0f0a))) (q (q (w 0x163c43a8885007e 0x36c06e80c710ee 0x3260ab8037013a 0x1f3c146c5c10549) (w 0x55c01b809d0192 0x1ecc146403781b6 0x27606e858d192e 0x7e412e821711d1)) (q (w 0x3742c582ef03fa 0xdb418480c48193 0xbbc14280c90626 0x23ac06388c50b1e) (w 0xdc2c8809d0b16 0x32606d80dd0b1a 0x15cc06285ef14bd 0x285c189831f06da)))) (q (q (q (w 0x23ac01f82ef0a92 0x36c06388c50b16 0x163401b8591013a 0x31606480dd0b1e) (w 0x3140f08e611389 0xb0c2ba80c9024e 0x36c441858b11d6 0x215404e87e300ea)) (q (w 0x163401b88b70b22 0x2342062c0dd0b1e 0x1bcc3bc8d0f095e 0x1524093814b0d9e) (w 0x22dc42a807511d6 0x8041b140c981c6 0x1bcc3bc872515c6 0x1b2c36786d11256))) (q (q (w 0x38c47582c305de 0x52c730814e8297 0x1d406280e30192 0x220c477809d0fc6) (w 0xdc4628855116e 0x162c2c785750a92 0xfc06e85910b1a 0x97201bc0db018e)) (q (w 0x162c2a4813d1b92 0x27609d803701ba 0x372412e821702fd 0x3742c5803f013a) (w 0xa142a482ef006e 0xfe19c8b92806f 0x2763dc81b7102d 0x1542062c5211415)))))))) (q (q (q (q (q (q (q (w 0x3262ee80c79d1a 0x212442b8a2f0fd5 0x215439588b681b7 0x147428940dd98f6) (w 0xcac17783548297 0xbd44bc4285865a 0x35341958247051b 0x16743be833d012a)) (q (w 0xc260868ee2854b 0x18c20e0c2c10381 0x12ec234431d8a16 0xa921b1c419063f) (w 0x20d448a42a5841e 0x312a1f7c5cd16aa 0xbcc18c447b8b1a 0xc5618a81fd061e))) (q (q (w 0x15042a285191425 0x1524687451388ee 0x344c217855d10ca 0xb0c571807508a6) (w 0x17dc2ae88648a3b 0x29bc43145618bc6 0x160c31a878d0e76 0x181c22285608acb)) (q (w 0x17d428e45618c02 0x1ccc6e884d88a3b 0x16f431784368b7b 0x147430284a5088a) (w 0x2b8c2b2804b0ac2 0x1bdc495873b0ef2 0x1e3c3c2878d0f16 0x160c42d82c30c6a)))) (q (q (q (w 0xad46e5404b8f9a 0xa8c05e4437974a 0xa8e7298e18817b 0x28b228ec11f12a1) (w 0x4641844561878e 0x2a612c80a88613 0x8aa2b2c4cd1b01 0x1a34412422b878e)) (q (w 0x153633e854c878f 0x8c22dec5b71bc1 0x94c1594231826a 0xace0e489c084a7) (w 0xaf22e0c1cd183d 0x17ec2fe425384a6 0x178603a8e86857b 0x25522fac21b1651))) (q (q (w 0xa6405f45f78216 0x2372066c0d5019a 0x237214cc8b90afa 0x15dc40f45fb8aee) (w 0x3dc43745fd9032 0x134450546318fca 0x17ec476464b86f6 0x16e62db85b88bf7)) (q (w 0x1fea32dc8e11add 0x23b233bc7f50afa 0x972345c8b90b06 0xdc41f468d801e) (w 0x1aa612b8b308d47 0x16d21a2c68f0689 0x175c24c45b58956 0xcbc70f45d78166))))) (q (q (q (q (w 0x1cae09c87f28dcb 0x1cce09981370f01 0x2b4c6558507164d 0x163c49a47498696) (w 0x169c56947638a92 0x20960858d028f6b 0x3362414c13d0659 0x2e444544835872e)) (q (w 0x124c64448738396 0x18ac31c8d3491d3 0x24560468d668c73 0x100e26c80210805) (w 0x24d608a81050ead 0x328a39fc41b0e7d 0x4c439749518cda 0x20c03c87568e5f))) (q (q (w 0x39d420f846292ab 0x6d459d44638a92 0x4fc460826492f3 0x325c39749ad8232) (w 0x18bc46e49ad935a 0x4143ab8b2d1383 0x4e439582651a76 0x4fc460872b85de)) (q (w 0xd1e1a3872a9183 0xd1e1a387b511dd 0x1cae09b85051a5d 0x5a40b68d4f1269) (w 0x230447785070696 0x2d146d147b58272 0x167c37b84fb0fa6 0x15144fa8765085e)))) (q (q (q (w 0x6a41a3885715f6 0x22e4569857511a6 0x1ed40a9815b00c6 0x25523e9c34b0a0e) (w 0x1ed40a987d30e92 0x10442de415391de 0x2c941be84d506e2 0x1d943ad87271256)) (q (w 0x29ec61785470bce 0x237447682c3095e 0x7544428b0f0b3e 0x22e42ba85070352) (w 0x29e21b8c8d30a46 0x23744768b451b42 0x1d9437b8b0f0b3e 0x2bec039854713e6))) (q (q (w 0x201429183710f86 0x215c0b580e30222 0xd2c3da81a9068e 0x2b4c2ba88d30a0e) (w 0x22e44d688c701fa 0x32ac47781530272 0x54e46088ef0696 0xf0a1a3c3a11599)) (q (w 0x35f442f434b841e 0x86c70b85890afe 0xf0e0e58c1886e3 0x89c4898ec30881) (w 0x12c27d8adb1b5e 0x217c2888e6f00ea 0x18ac1e1886f1c36 0x24e43c786f7064e)))))) (q (q (q (q (q (w 0xd541b886350f1a 0x72c1e8821b027e 0xd56267820110da 0xd5c5f28261053a) (w 0x2954113871703c2 0x217c737807501e2 0x1bdc433886f1c36 0xaac12f87ad0402)) (q (w 0x20b41b682ad056e 0x1c9c1f182c310d6 0x21b41b886350f1e 0x1e3449c83c30396) (w 0x3c643683710c6a 0x3c607883b506a9 0x3c443087ed0a81 0xdc431a878d1272))) (q (q (w 0x18d2078c86d0396 0x1fb46b0829d98aa 0xd560e5886d10c2 0x360a1b8c07514b9) (w 0x147443588890586 0xdc442f8e651b86 0x13fc6728ce301c6 0x218426487ed06aa)) (q (w 0x24e460c43558396 0x14765af89e88787 0x33923a4ce930a81 0x384c64d47b58926) (w 0x1a0470787b5129e 0x6e42a347b5852a 0x385c31a47d3896a 0x23060ea89bc9113)))) (q (q (q (w 0x2e3a489cca71015 0x27dc4b449358396 0x14843f68860929f 0x25a621384e88fdb) (w 0x7845788c091a49 0x281c11484df0402 0xb524d6c07513de 0x12242ac42d585c2)) (q (w 0x218c3f685aa937b 0x13ec31c86408fdb 0x18e609c8341149a 0xa5442c8d510b55) (w 0x1f341aa88630c66 0x218c515883f06ab 0x16ac319829510b2 0x27a669a8e2a938b))) (q (q (w 0xcaa31cc6391389 0xd047158671062e 0xd5431c84f910c6 0xa5442c85ab10c6) (w 0xc5e515883f0c66 0xd5621d80911a39 0x18e631389e119a5 0x27162a38cdd0ec9)) (q (w 0x7141c08529075d 0x27862838316875f 0x178c68989ad0eed 0x161c16184af1946) (w 0x2164431883f0eef 0x26b63e68633052a 0x13c633784f119a1 0xc5c2c9886b135a))))) (q (q (q (q (w 0x164e4f0854910be 0x3744550844709b9 0x4ec00b4447886a 0x1bc40f881f7045a) (w 0x17e450186290ab2 0x5e19f8d3f0b4e 0x156226ec4ef0459 0x5c26e81f10bba)) (q (w 0x18c4f7844d081e 0x15e451b89f30eba 0xcfc69f886b095e 0xc5c2d5864d0b4e) (w 0x27843e681cb10be 0x18cc14a885910c6 0x5e3f6859310ca 0x18cc14a8d5110b1))) (q (q (w 0xc5c27f886110c6 0x1f3400b883f0b56 0x32d42e4401793c2 0x11b4393879d05da) (w 0x111c3a987510ee2 0x72c255844509a6 0x172417644458862 0x2a94176c77108da)) (q (w 0x23ec26b8cb51ba2 0x1d943ad87271256 0x10d40e58445126a 0x1fb427f88610862) (w 0xa5442c8863062e 0x219c42d85ab0c66 0x3a434c8436888b 0x23ec3bc84d701ea)))) (q (q (q (w 0x1d6c3af87271256 0x12bc2bc8a370eca 0x218400b8435088a 0x164c43284ff0fda) (w 0x219c4f087cd0396 0x21642d5886310b6 0x217c18b8633052a 0x2b3a00bc3170a06)) (q (w 0x85c3c140e9815a 0x16440f8877c852b 0x7c41088782862f 0x22342c88b9f0b36) (w 0xca4116862905ee 0xc46374211841e 0xb6413d845b0132 0x7c418b82411be2))) (q (q (w 0x33442c8805d1cba 0x1e0a04cc211041e 0x25c2108ca951d36 0x5341df83e305f2) (w 0x49c2e3880b0366 0x396c155832d0c02 0x7dc69e80850486 0x164442d88670422)) (q (w 0x1c9c01c886108aa 0x34343d6878f0da6 0x1f3467d878b0ef2 0x5c436821b12ea) (w 0x178c04c833710b2 0x156c1078b7f15ea 0x2bd433c83f110be 0x26627b832c8073))))))) (q (q (q (q (w 0x238472d8a6b144e 0xe44378ddb0c8e 0x83c2a48cd10b22 0x21b452983648073) (w 0xfc41078039002e 0x9845218a268073 0x8b600b89da8423 0x21645b48d510f99)) (q (w 0x2ef451c862710c6 0x218401c883f0b2a 0x339218bce1b10de 0x37cc3d680870e7e) (w 0x10e42c788630f9a 0x14143c3408790be 0xd962c785490872 0xd944448c53010d))) (q (q (w 0x21ac21188630a42 0x217c70d886f062e 0x218401c801710da 0x218c2908748810f) (w 0x3a041b2c78d1272 0x12c42c87b510de 0x5c43680870f9a 0x20fc435822d10c2)) (q (w 0x3514672404b8072 0x152419c847303f6 0x202a025c04b0272 0x1e3449c85450376) (w 0x8b404384af1d02 0x20fc025885910d6 0x218c00b886d0072 0x7ee6298e808097)))) (q (q (w 0x329a1f8c6871611 0x202c1f8885903f6 0x12c105886f10c6 0x21b41168861010e) (w 0x12e01c883f002e 0x24e4043c91310c5 0x217c42c8e810f1a 0x82c18b83f110de)) (q (w 0x21b42678039107e 0x21c43741fb802e 0x1e3442f89391c36 0x202c0dd863518ba) (w 0x385c435885910c6 0xe400b886d03f6 0x10f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,207993875794555024665588318212),(3,548888),(4,1805979735667294212),(7,1671301),(9,1671303),(10,1671315),(11,16711581748),(14,34155733401252737667211269),(17,9887797135016103903245),(19,34155733401262084791279648),(25,66800826099900788803485832),(27,1892533),(28,127005673988148),(31,869298093987987609),(34,812187197062890231090842771524),(37,1040435979607908404),(41,972894627567837319),(42,11678179471),(47,896320791397974151),(55,89464680084040120937947153),(67,8523260557647952912436),(76,950368935534280870),(78,79171280183329),(79,139104932700348),(82,68725986828317),(84,7121222419309793493125),(90,139101174431904),(94,12818972815),(98,1878069770600489020),(99,129757943185621),(100,1044959372659761325),(102,7674566190327542120582),(105,1139543209829400736),(109,9298113868640062709800),(110,1117024662406365289),(111,6936696433976968110220),(112,10335977619),(114,17613609744133712665672854680073576454),(116,72845455256526777952116878),(120,5030483290597944431055664385957913),(126,140754199945369),(127,136903425990740),(128,107),(161,6653175107994170643950093755162645),(163,96718677764131257546350633),(165,1878069770197835802),(169,138550613057660),(171,1135034111838068848),(172,500914421643819640010504582637496452988972),(188,77378373754333815016521885),(191,8523413684433196466326),(200,467994533489602041545992814728),(203,136901949825159),(205,5111711971772587458231506138464396),(224,11806479192864413949969),(225,85771571437601),(227,972861641950544004),(238,186922681524277),(239,16980123839),(244,11364509433485181943848),(245,1315079681447600132),(253,8892371079507611394100),(257,2150190453584585897409895756611588),(259,1324114368627269638),(261,139104396042430),(264,124258908225708),(273,14765695177),(277,12953575605),(280,972883633122779271),(281,117111478493331),(282,972883633122779284),(283,1071984270166614182),(284,7416419872882147139734),(285,959367885968531592),(293,136903493197957),(295,16711876801),(296,174826644299806),(297,152464114477142015958780081212701322723377),(298,1436706559140151340),(301,65289853441461269392728214),(302,131951194325124),(303,11806353092076256960529),(304,12483674284),(306,101167217688724),(312,1878069770264682541),(314,8707908162161353302184),(316,3394583752918306299933),(322,74960485221607612618047638),(323,127007083143315),(326,105015374389413),(328,10551758312384275669014),(330,8523206501805759430708),(331,140754199969943),(332,9298194951023394496617),(334,544992736026787872),(337,1080990365681393769),(338,1040442026183827606),(339,16040190086),(343,14610298719827592028177),(345,29319845655362828647956497),(348,1387177408666705956),(350,6653432569299380998138330962509873),(354,1080963426908545158),(360,9445602261633181393041),(362,132503634845841),(366,106115355779217),(373,4868293345967529398097962876371080),(374,67798335410198960808242130852264820780),(380,14647043593583743614985),(388,959366236432547864),(390,1139543211104608437),(394,6936804533561963102321),(395,8892371091603649364020),(396,80273342496881),(398,7859218300090709098629),(399,72846340893921841952358536),(400,84627943648308485461057558),(418,1121528813937238197),(419,9445872482560639434925),(420,1445708812874547232),(421,8560329687830376030344),(424,479136350120297424656264737148861141057568),(426,65289410746610254452277393),(430,1121523312151003272),(431,7084410015749225414812),(432,117110069207092),(433,72846340893926240267346056),(434,13909655748235110023193),(435,124258908332187),(436,16711753881),(440,29319845655349634978226196),(446,11806208965891655467037),(449,11363433064927097757716),(452,14020088508101261893661),(455,106115557081245),(456,972878685320454280),(458,139100905971886),(459,139100905914525),(471,4612122911576070422557),(473,1135011022027219100),(478,1585320401255964704),(479,10330559504839942021139),(480,3910993502291873857566),(481,1932112966128934944),(482,12953575596),(483,1139543210366345404),(499,1585320401322631193),(500,9334921799940307165334),(503,9335137995815655211208),(505,11806353092076257017881),(506,58337681405931764137042065),(508,111225344855139287552073769),(511,1085473625417883808),(512,1585335794821406800),(513,102761830938006179968786438),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(522,1459208065542299652),(523,1459212463857246212),(528,127007888842949),(534,954875284611965060),(539,36176403166476383806971913194912287759027340320800),(544,126457260597382),(551,1035946674974015635),(555,1585335794820947993),(556,1589817402068475933),(558,1589824000480419869),(561,5111761501465298822154439687045288),(565,16711753909),(566,15053020595190753755202),(567,112709740839044),(568,14647097636781151133702),(569,1040437629144105110),(571,193520556679200),(573,16712057063),(578,14027366535),(581,72542928667228739382395016),(584,475423382946137693177195593753),(587,1085494517548261569),(589,13577312604388730724400),(590,2150158271677700482952799449350159),(591,15237506044828867674126),(604,136903493427384),(609,29319845709414272392757277),(621,132506654875825),(623,89464347903039054343864345),(632,136904701583529),(633,136904701436071),(634,14161526950),(644,4612122914324513988628),(646,1441187618040832017),(647,19647332235236435579551764),(649,58488567378209362339718681320772436000),(654,67797767502730360792979213779187810336),(661,229256563695693),(678,139104932528309),(679,66525352976425),(688,106114617516182),(690,118760544608403),(691,19647258394216945212899348),(692,235299515310100),(716,8486403103246026997910),(730,12986944723789791436832),(732,1711473423597674603),(733,139104932995288),(734,4575283464424686731308),(735,111225344855152482161532945),(736,29319845655362830996938769),(740,1639371844329504812),(741,1639378441399271468),(747,72845898136035275568423069),(752,20106723552424035064771149813984206852),(757,1153054008711487648),(760,131957436235950),(762,61151141169391593414181528538412556305),(763,66498890031623881197068435),(765,9298240003512342618217),(766,1080990362527146014),(769,11843318662559812943920),(773,1261090910469521416),(776,229254349103172),(777,72846304000435343800713412),(780,990910679572783237),(782,9445818464105330712752),(792,9297969744653746610197),(795,99516943638678),(796,574468561313742256951499489417),(797,136902151176343),(802,9445854494551952662712),(804,9445872508950931685533),(805,126035128763687424691183637),(812,14020088505352482988085),(813,102816686637222),(814,12953493654),(821,118761551593620),(826,72846340961487377543512196),(827,8486403079601895841820),(837,9298239987019668201577),(838,131955086737542),(841,139104395698333),(842,1751936540138848260),(843,152458630924802334858062705820768063848457),(844,1787965337157812228),(845,563000535318700052),(846,1751958533056086060),(847,1823994134176776196),(848,1842008532686258180),(849,127004867723304),(850,136901614051380),(851,231453372358724),(852,1135012671898640540),(853,3514653),(854,3547445),(855,178283314408939000453610389508),(858,37480722203628425615786028),(859,3318029),(860,563003284097843229),(861,3547409),(862,129757941899301),(863,10330559509787811454981),(864,1387177409069359124),(866,3252503),(867,2435105338364073656324),(870,3449113),(872,3514649),(873,3547417),(875,3318043),(876,3416349),(877,27807507699133690547486740),(878,262470492037476332793191841836),(879,3547421),(880,3383583),(881,3547423),(882,869294245831606438),(883,3219749),(884,3252517),(885,1319596477093814276),(886,3252519),(889,3481897),(891,3547433),(892,14352044320389790793794),(893,1783483730447679532),(894,14942340130748496445506),(895,1819512527466643500),(896,1842030525603495980),(898,3568263527607189246879915393821370851401130001),(899,152464114477134587713712420648475194359824),(900,137454121820307),(901,1391681010844213277),(902,9150670545181612236920),(904,10921224683490514436137),(905,3219821),(907,307041168527758110209454997532),(909,10330361346456203501573),(910,12544200348022356475909),(915,3547457),(916,3252549),(917,905324690909896839),(918,3252551),(919,1134991228871409788),(920,120960776315090),(921,84122774044768),(922,229254349103124),(923,279803768724151291762180300820),(924,3481929),(925,3514697),(927,8560212598639050236040),(928,14610298737421724516418),(929,756685010740740136),(930,900800198816596040),(931,954843394345042004),(934,194069977014292),(935,1085494517279801510),(936,3514709),(938,864771401797632064),(939,1134987379439861884),(944,11806353092076122742801),(945,15503794342),(947,3383655),(949,1035908187637710950),(950,20771337609743357579739415999789916185),(951,1643855650264489988),(953,684627416702812184),(955,616563959199603171693353574425),(956,3481969),(957,382842804113686548),(959,70126220879280830393147545),(960,80273342496864),(963,623994323909315718777404965060),(964,19647332235236435579535368),(968,1153054009516957872),(969,1134992872366907445),(970,4464580493531446640672),(971,16644669560),(973,10330559516384881221654),(976,16175128777),(980,4612194975767178092576),(984,96718677692073663508422681),(985,1116976830361927800),(986,139101174399028),(990,106114013405334),(996,1153048511153373359),(1000,9150490359409638965264),(1001,12987016787981905420305),(1007,66496823744054706822062213),(1012,118760544575635),(1016,14228750420),(1017,101167016542358),(1022,37783101241484723941089312),(1023,13577884568688433569833),(1027,1391665616876118045),(1032,80273342496798),(1037,111225344864155832655675433),(1038,111225344837124888237309997),(1042,990910679572783251),(1043,1035937876733272169),(1044,104465551376519),(1045,277318820447446740839849852944),(1046,4464580475937247166496),(1047,59543433953165718772588552),(1048,1153060606586691772),(1049,36573843348944971653914646),(1050,9335178530960543432861),(1051,139104932995241),(1052,139103389237426),(1053,9335174029561080299694),(1054,954862087519248519),(1058,7859069664260307075112),(1064,32040297616812779986280454),(1070,9335174030109628235964),(1076,106114818711702),(1081,279803768724151304956923813910),(1087,139102986444957),(1096,127558852821127),(1098,1080973868241920017),(1099,11806353092076257116189),(1100,869295895099048086),(1101,16175128745),(1102,569517707814067435283716161684),(1104,2398346974700163596320),(1106,1116972980930379896),(1108,106389641527147772022104089),(1113,10920940892388331790341),(1120,65289410719603500095029393),(1126,11363487112520941248532),(1131,16175128774),(1136,1564844),(1138,14610330271413866733609),(1140,1121523315641000132),(1144,3579082728199984250900),(1145,2892057),(1146,154487894016032),(1147,104465954152598),(1148,1387155418501259289),(1149,3416445),(1150,37782916796576829731733536),(1151,104465551376537),(1152,1153060609606951132),(1153,8117288054694178078860),(1154,1873566170973118496),(1155,140754468831452),(1156,7969952822025367494789),(1157,1639371844329447468),(1158,1387177408263856153),(1159,139104932954332),(1160,77380587593332631518183569),(1162,70125113957525223443341445),(1163,139102986444988),(1164,4464440867097980248089),(1165,141303955292224),(1166,139104932823228),(1167,139102986444981),(1168,139104932921560),(1169,111225640025578959729721392),(1170,119307280056392),(1171,7416338797642285908103),(1172,141295566651456),(1173,3416405),(1174,436895896656142365),(1175,101709120864280),(1176,36573843402994766265679903),(1177,104465954029721),(1179,8338612924540002828312),(1180,3514721),(1181,2892097),(1182,756683909819277361),(1183,2535558721303479567159450793091080),(1184,2398355985748044546068),(1185,1932097572630560800),(1186,106115557138606),(1187,1040450275272892566),(1188,3449173),(1189,139102516781257),(1190,1927576378803617824),(1191,3568500365629846266118971612470086499058311193),(1192,141303956168801),(1193,106115355779241),(1194,9297848144166682435708),(1195,500954135271504611083693451522241779335200),(1196,6198795141428650868776),(1197,15089914069593136472110),(1198,1153060609002799292),(1199,1153060608666992819),(1200,12544348980005004877844),(1201,110514274451588),(1202,120960574529689),(1203,104465953898643),(1204,8117540287063461625989),(1205,1441256888481480736),(1206,1022438075987951764),(1207,106115221569702),(1208,14610298723676822274079),(1209,279803768724151286813908172808),(1210,101715093651496),(1211,8560262140434176327816),(1212,36573843402976072084668436),(1213,3416373),(1214,1153060609002676381),(1215,2213847997219260760072),(1216,1535774206540029981),(1217,563000536660877341),(1218,7969952819276588228755),(1219,8523301086745326698628),(1220,141304223498304),(1221,7969952822025367265413),(1222,10921269704093625294886),(1223,229253879201812),(1224,117111478722693),(1225,101167217819798),(1226,12987232993753462349888),(1227,1153060607593250925),(1228,3449209),(1229,21542936680),(1230,12953493639),(1231,116010826121366),(1232,4612122914324849532959),(1233,126457260597391),(1234,703187724824897537175839735820),(1235,563000534983155732),(1236,563003283292266516),(1237,563003283292266521),(1239,4612100382582011887636),(1240,186926976696405),(1241,1711436584387575837),(1242,7969952819276588228756),(1243,972894631594893460),(1244,176475643224084),(1245,7416311777694326096017),(1246,1044950026273980580),(1247,11806208974137992667153),(1248,138553901154425),(1249,8892402627796425637969),(1250,279803768724182830155590606880),(1251,1531277205324603421),(1252,139104395894989),(1253,7121289990348647751840),(1254,1157562007659642944),(1255,1585320400517603345),(1256,2150128559605231334346751075393563),(1257,209460992057380),(1258,871608923411475771952847912968),(1259,563003283292282909),(1260,1044959372659728548),(1262,563000534983155748),(1263,563003283292323869),(1265,11806479192864883712025),(1266,1139529467276443853),(1267,83569393803297),(1268,9187451427393885118614),(1269,14905446628855839596585),(1270,55616491367525793297137797),(1271,3449161),(1272,2892105),(1273,257520848017045989606123896840),(1275,983009019136208714960300400665),(1276,13577884560991651110985),(1277,127558516768837),(1278,9445818439364708139165),(1279,262470492258846274375257702404),(1280,9298240004618700030148),(1282,208923115102268),(1284,959382182504931349),(1285,229256563753020),(1286,37783101264017566357487648),(1287,4612122918174146920480),(1288,76171182117836391251017861),(1291,101167217803412),(1292,126455112474664),(1293,12987070831176427577376),(1294,1139538264241840329),(1295,1139538264241840292),(1296,869295895300423853),(1297,8560226109437932413073),(1298,2150158270771006118234128973406212),(1300,2150158270771006118226982751887364),(1301,16711876777),(1303,68725181423645),(1304,3579082717203660242976),(1305,563009333223923732),(1306,1531274456545533977),(1307,12987016787981905764384),(1308,132506722296001),(1309,563003285909766176),(1310,4612122918173140230176),(1311,119311306784792),(1312,140754200363221),(1313,16845750444),(1314,563009333559468052),(1316,1697925786579247149),(1317,279808000370424893023302664236),(1318,16712007833),(1319,53199193175658590463164552),(1320,1585329197751148561),(1321,16175128742),(1323,562996686692261913),(1324,4612100396326712680473),(1325,129757942939685),(1327,103915996954781),(1328,140754200363189),(1329,208919893876828),(1330,277331515939624790701357154348),(1331,846777897163571333),(1332,103366442524836),(1334,99136086609449551411879943),(1335,99136086609449551411879961),(1336,1387155418031357977),(1337,136901345706132),(1338,136903760969752),(1339,810733705035423879),(1340,34156213156237183216386080),(1341,279807093712985204193264795680),(1342,141303955292272),(1343,1531277205324406804),(1344,18135842811238431282331656),(1345,7822320286348798533641),(1347,257515709381291294091886379016),(1348,71333560125763489279221905),(1349,279803768023161519357078741012),(1350,180875367579668),(1351,900799097895395409),(1352,3394583733124747919368),(1354,98966181019700),(1355,29319845686869884097691656),(1356,136901949825174),(1357,1139538264241578148),(1359,864776896871931929),(1361,9150292209824074612856),(1363,65289853400911829846261893),(1364,176480005619772),(1365,4612100385331260817440),(1366,154487558414356),(1367,15973802185),(1368,4612172460519162552345),(1369,1445673074249875476),(1370,19647332181193240051105812),(1371,140754468847806),(1372,7084252354570109820981),(1373,1044959372659425413),(1374,136904768659640),(1375,10330415389651463372805),(1376,77682670870709529645228064),(1377,229252201357332),(1378,194067829268500),(1379,7046949003121733664788),(1380,2213847997219260776468),(1381,10330415389651463487507),(1384,106114818818201),(1386,136904768167988),(1387,11806208975238309601309),(1388,828761849185075333),(1389,118761350029447),(1390,9445818464106941358256),(1391,1368207),(1392,279796513545776008663348224020),(1393,89464347903039054343880729),(1394,89464679944432381115809817),(1397,9445602263833815285905),(1398,8781695141205238923414),(1399,127558852591782),(1402,15973802153),(1403,14497136787),(1404,136349576364152),(1406,140754200355000),(1407,126457260597415),(1408,109413756452999),(1409,15571148975),(1410,69521204567138108836216985),(1411,11363757328497979400217),(1413,69520245219349387025907865),(1414,7969822190145161576581),(1416,9150665990447714410569),(1417,1044962122310688903),(1418,1035937873579024425),(1419,99136086640987943144554504),(1420,1153060609606951100),(1421,9445818460806795862192),(1422,7969952822025031950489),(1423,130857387475110),(1424,1044959369370869893),(1425,29319402933491865948987414),(1426,792359307813590646659219791904),(1429,138004548583588),(1430,1040432680938946695),(1431,633900866870027043695991521414),(1434,1153060605512843445),(1435,101167217893526),(1436,70126220906302428157116551),(1437,4464580457792821968916),(1438,9445602261634188050582),(1439,101167217868950),(1440,240188176051521727687804821529),(1441,136903694753976),(1443,6494006103054195196039),(1444,140754200436920),(1445,27808430126420914249924633),(1446,139101174472878),(1447,1878069769794920477),(1448,140754200207544),(1449,140753461821619),(1450,132506990731460),(1451,5760432127447098322723087904333844),(1452,4464580475937247068192),(1453,9298194926832661831741),(1454,1080973869852729385),(1455,123314603042287727034376258),(1456,64079746868077093224218708),(1457,10330415394599735599109),(1458,11806425149670160670752),(1460,127007687516313),(1461,9150454357554480742416),(1462,111225344864159682557190192),(1463,1671264),(1464,1531277205727518788),(1466,436899747094331412),(1468,1116992223659065464),(1469,8117540287063797440645),(1470,13691781184),(1472,106115624247446),(1473,12987016787981905797152),(1474,262470492295739760873408970758),(1476,10330505466592283009046),(1477,896302094599389212),(1478,869283249304879120),(1481,869298094524989600),(1482,120960574890132),(1483,13023815693936053395461),(1484,186923151433795),(1485,139104060186812),(1486,4462657506695753403924265016958984),(1488,1585335794821242909),(1489,138548599619708),(1491,77380144655278989489971345),(1492,940931148534558564588571697184),(1493,1711436584052072507),(1494,4464580457792821952520),(1495,14295834772),(1496,1153060608667033781),(1497,139101174407332),(1498,9887819639268466335748),(1499,1153027620096835753),(1500,141295566585920),(1501,76473118397796776538341508),(1502,132506655146185),(1503,120960574849172),(1504,99135754491495030974652441),(1505,108312969494662),(1506,10330505466592283009044),(1507,11806479192865621934111),(1508,99135754568056224505602065),(1510,1062180362136924143384868921369),(1511,127007888842902),(1512,76170185763930494244798588),(1513,851249055560073248),(1515,1085495069048881318),(1516,990909029164687517),(1517,4464580475937112850464),(1518,11806208967541325561887),(1519,9298131907781208539284),(1520,139104395952316),(1521,13691855047),(1523,126456723087424),(1524,563016480854868028),(1525,121510330343557),(1526,9445602263833614090415),(1527,111225344855152482161532969),(1528,4612100385331193577503),(1529,118761350307975),(1530,65289853509026811628535944),(1531,9335011874130735890456),(1532,9445872508951737270448),(1533,1139547059998924920),(1534,9335115471767049961629),(1535,257515709381282286892631638024),(1536,139104395731133),(1537,11678146703),(1538,1117025212766429304),(1539,1153060609002537147),(1541,66801121450496542247518344),(1542,65289853518034010883276933),(1543,136903963353236),(1544,176478126571552),(1545,139104932954300),(1546,16712081601),(1547,193528878342176),(1548,1585335794821406752),(1549,1153060608667254963),(1550,132504104681649),(1552,3579028655863706583048),(1553,1040450275272474759),(1554,959366236432547868),(1555,16107798640),(1556,8276094662233603991440655213150240),(1557,954848886466486293),(1558,99517547618454),(1559,279807698175895011507852148768),(1560,16175128615),(1561,72544109439015985433673864),(1562,8560262142083443769477),(1563,972894630655205523),(1564,61151627840759837748313717404443615249),(1565,66498484090639526938181777),(1566,1153058959735111855),(1567,2150158270771006149771421596925961),(1568,16712081624),(1569,584376011005927966967250436260),(1570,1585320400450560032),(1571,116011430297753),(1572,1153060609606779071),(1574,1711436585125814325),(1575,381133865048022566926482073413704879431705),(1576,1585329197751697481),(1578,207264452149280),(1579,1585320400047513617),(1580,1585320400853147677),(1581,563003283292291101),(1582,544997683828957216),(1583,4612122914324044054557),(1584,139104194404542),(1585,563003285439774740),(1586,972886383512567961),(1587,111225344855152483302383633),(1588,950370032562618505),(1589,34156139369260889183625233),(1590,1035945025706598534),(1592,864795044384989340),(1593,7969822190145161560199),(1594,8560194582591138570249),(1595,9334921799940239065116),(1596,806236701269721128),(1597,1080973873006977129),(1598,6198813158030546354216),(1599,9187550532977523703905),(1600,1585320400517603359),(1601,129757943226532),(1602,16712081592),(1603,55616491367525793297211525),(1604,136905037242564),(1605,959367887847833733),(1606,118761551610006),(1607,6678478045741919027240),(1608,7859128219301800099880),(1609,12617949353),(1610,12349390995),(1611,12147957893),(1612,9445818464107209556049),(1613,126455917781044),(1614,1387155418836803613),(1615,8486358059002610696360),(1616,139102516682909),(1618,309519165997544756919495245870),(1619,12987070831176964382751),(1620,136904768561336),(1621,16711753912),(1622,828761849185149061),(1623,1035925232349929606),(1624,101167217877149),(1625,118761551609991),(1626,114859759342597481028755488),(1627,137454457340082),(1628,990910679573217413),(1629,16712081561),(1630,140754200232137),(1631,1585329197751197713),(1632,8117540287063193264261),(1633,136903694753945),(1634,563009333559468064),(1635,136903694680233),(1637,1139523419156750481),(1638,37783396443433098956505117),(1639,990909029500002437),(1642,869283249036984348),(1643,79171347292193),(1644,9335178530960543547549),(1645,207261498900500),(1647,136905372664009),(1648,136903493451924),(1649,972894631594926228),(1652,140754200355032),(1653,139104060407996),(1654,11363757346092111798297),(1655,1139543212446990500),(1656,8782540869556344792471200375939080),(1657,1085494518957547718),(1658,10330505479785952755729),(1659,4612122914324849532953),(1660,1878069770600489028),(1661,206716307120201),(1662,1387144422915022868),(1663,139102516387993),(1664,16175128769),(1666,77380144857966262831538351),(1667,169337474686996),(1668,65289669010057028514816133),(1669,869295894830612630),(1670,111225344864159680946511889),(1672,89464975092337560468619289),(1673,111225344864159681416273961),(1675,1121517267789783193),(1676,62871706577752443885592712),(1677,72845344589573134576918664),(1678,534850246823776878918754173062),(1679,1080990367828877417),(1680,120960574726297),(1681,16913105020),(1682,136904701411492),(1683,16980517084),(1684,76473413523137769741950997),(1685,4464621025926817783839),(1686,1080985420899262576),(1688,141299593560214),(1689,136905372795064),(1691,106390084321065883868069917),(1692,1585320400047562769),(1696,139104932790456),(1699,131957436235919),(1700,106114214838422),(1701,141300197097568),(1703,972878684850561159),(1705,1387177408263987241),(1706,1531292599292960788),(1707,12986944727637813362705),(1708,3568289390562598732611920067987327424508715033),(1709,959382182840967316),(1710,33853944816841031409844268),(1711,13577880060690827116624),(1713,101167016493209),(1714,2150098845719447346883892655210500),(1716,972894631259168916),(1717,7969822190145161552008),(1718,139104395731121),(1720,13691584552),(1721,810731501514899477),(1722,12987016787981436035104),(1723,16980517052),(1724,633900866833313704482275033272),(1725,1130524467044843668),(1729,3579082717203525926944),(1730,16980492481),(1731,99135754595081671299113028),(1732,3394583751268568899604),(1733,14905446628856040955950),(1735,8855360501617366343785),(1736,139101174235289),(1737,140754200436889),(1738,237502900961340),(1739,140754200436949),(1740,121510062096436),(1741,1126036812013772990),(1742,1000352269719158943043914375200),(1743,6198808639032118452264),(1746,99135754491495030840434713),(1747,120960574455941),(1748,11806425149670295044137),(1749,11806425149670295044141),(1750,810731502253547541),(1751,8855247886883912065045),(1752,1711436585125765173),(1753,810733705034899477),(1754,17614096554156082120668584884350394414),(1755,117110941843508),(1757,17614096554156082120668585983056642079),(1758,707149264137011296),(1759,17614096554156082120668585983861948447),(1760,1080990367828746281),(1761,16712081609),(1763,1139548159443574941),(1766,9150287705672744869909),(1767,1040430478089945140),(1768,15089819494548301324294),(1769,12819341489),(1770,65287897906426778783719557),(1771,119309763805350),(1772,16711688361),(1774,12986944727637813633041),(1775,6789217066326187810969),(1777,1824032070549258244),(1778,1157562008867749952),(1780,132504910110884),(1781,9445872497955278651548),(1782,16712081639),(1783,896317492863058052),(1785,12987016787981905371153),(1786,2150098845719631791801134525636612),(1787,111225344864159682556985361),(1788,132506655039693),(1789,93098061301628608352256004),(1790,141304223694912),(1791,11806425149670160703520),(1792,1116972980930379879),(1793,99135754568056224505733137),(1794,128452537793668148296753200),(1795,10330613552982870097937),(1796,131957436235943),(1797,1044959371854258309),(1798,1711436584052072477),(1800,8117540287063797244057),(1801,139103724642493),(1802,29319845686869884097708052),(1803,8855247895680609230900),(1806,12581116329975435395089),(1808,140754468577468),(1809,65289669010057028514816135),(1810,10330505479785952739345),(1811,3579082728198977560596),(1812,702614322790277145),(1813,140754200232089),(1814,9445872508401847091374),(1815,1873533183275270192),(1816,1153060609606656157),(1817,10330361346455935041543),(1818,29319402933505060692500500),(1819,111229919670200760267186217),(1820,5132024102214232180264296217116804),(1821,1139538264241578117),(1822,1000352269977598010409617891360),(1823,3579028674007997480977),(1824,14295834717),(1825,89464347903039054343880711),(1826,10330469431197724491796),(1827,702645111263600673),(1828,279803768724182830155724750865),(1829,6198808653876867432469),(1830,8486204891529061244949),(1831,8486204919017993052181),(1832,15089945617330784911409),(1834,124807321944214),(1835,112159179702302),(1836,1859788),(1839,6641530511650326749316),(1841,1139532216055169064),(1843,8117526774611486638104),(1844,139103724863681),(1845,34155733401248888772567060),(1846,8560307184677793996933),(1847,4464440851152645595156),(1848,122105418783588687511167017),(1849,14020543417298191360060),(1851,1139534964834541732),(1852,127007888842789),(1853,1139547059999383672),(1854,15975119076206586167301),(1855,139103053717532),(1856,206716306792489),(1857,1035908187637710969),(1858,102815881281686),(1860,74961259836229473207877752),(1861,96725429056282854917668884),(1862,1745093),(1863,36573843402994766265679897),(1864,14647012049144898576388),(1866,17281931537025513845581263512430354440),(1867,14352044306644888551455),(1868,959350843269759072),(1870,1697925785505669140),(1871,116011228922022),(1872,77380144655278989490167977),(1873,9150485859658302169097),(1874,77380587593335930254500013),(1876,2213847997219529236502),(1877,139103053717600),(1878,1080990367829262441),(1880,2150158270771006118245676664365097),(1881,1002763471934451529142858489922),(1883,9445602264932789985425),(1884,990909030104375449),(1886,4464621008333759127584),(1888,941362834314502184),(1891,1711436583985127484),(1893,1139527816665350172),(1894,8855342471824217809008),(1895,8194393093405153348619335882883104),(1896,8855473066865884733464),(1897,8855473069064907989020),(1898,8486403099393105141824),(1899,116012168134790),(1900,1387144422915022873),(1902,8486403077402872586264),(1903,8855473088856117289024),(1904,8560262142083443753095),(1906,132505178546309),(1909,1157564208629350464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613582 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a43de82f70529 0x18d2116c04b152a 0x21bc11687cd06ca 0x7ec70b80870f6a) (w 0x21e01c801710da 0x36dc42c80f10509 0x21841b087cd10c6 0x5c0258a95010e)) (q (w 0x21b2025c039107e 0x186a043c0171b9e 0x19fc2ea86671b32 0x21ac2f48ca710de) (w 0xf7c15582c306da 0x1e34393893907c6 0x385a078c1bb0f1e 0x3a0431a885f062e))) (q (q (w 0x21c267883f01e2 0x23841e488591016 0x21b401c804b076a 0x374201cc863002e) (w 0xbe40a7814d0256 0x31141df846d0e82 0x3752025c3bd0b6a 0xe464d4087821e)) (q (w 0x12a00bc01710da 0x2bc0684039836a 0x7dc2d9404b897a 0xfe2078c5510aae) (w 0x163c23141fb8b8e 0xa163428aea845b 0x5a14ac13911ed 0xe7400b4317928a)))) (q (q (q (w 0xd960868bd086c3 0x1e521f8c41f1171 0x148c46343f9895e 0x111e6fc8b7c888b) (w 0x13f4210c42108c9 0x1156046859d0872 0x97222dc037002d 0x4dc61144639846)) (q (w 0x17c41508dd689bb 0xf243128d9b1686 0x18ec19344f78ab6 0x130a27bc3c909ee) (w 0x42c12e45938a42 0x3dc284459b823a 0x16ae70e8d548a13 0x2ab22e3c90b09a9))) (q (q (w 0x1c2c58345f981ee 0x22d419d8caa8c77 0x124c613466f982a 0x34a45ca88c28de3) (w 0xc02385c0e301ee 0x388c12e474986ea 0x1dc628282870872 0x1bc648b86f11735)) (q (w 0x9841e48a4306d5 0x23623c1c18b0efb 0x5c01b87958c5e 0x62c1b5479d91d6) (w 0xdae337879c8317 0x38c07b8baf1185 0x20040e987bf1c0e 0x1e3c36986ad121a))))) (q (q (q (q (w 0x214c45a88ed0c6a 0x1bc23d6c66f11d6 0x18d43c786ad1a0e 0xdac45a87ad0e16) (w 0x233c33788eb0fc2 0x1bc65a686f08e17 0x35523d6c763042a 0x16ac3df47b59256)) (q (w 0x3dc517880103a6 0x10e411647cd90a6 0x1eb447687cd1186 0x22d43f0870b0546) (w 0x19bc47582fb119e 0xbdc12e422d86d6 0x2f3c18e8b0517e6 0xa8e28281390992))) (q (q (w 0x2004151892d1185 0x22d411681d10672 0x1e52116c36b119e 0xa8e4758139054a) (w 0x1e3449c8e410a81 0x23ac5e78794854b 0x1e52385c8b50cde 0x1c2c09d825d08aa)) (q (w 0x13245f9866f11d6 0x1e5222ac8b509fa 0xcdc006813b130e 0x2f4195470b91d6) (w 0x974106843b00c2 0x1eb62d4891480c3 0xfae19b83c507d6 0xbd44a987ad04c1)))) (q (q (q (w 0x158403083eb064e 0x74c3858ecd066e 0x18bc1a588d880c3 0x49c19b8b3b0aea) (w 0x3b3407b88eb00c2 0x3aa2030c1a90e16 0xdb40d483e9024e 0xfa651788ec8697)) (q (w 0xd2c1e88bb9176d 0x75c17183e90c9a 0x115446180611002 0xdac11682a30fc2) (w 0x3552030c66f116a 0x8b63c2892b01ee 0x32cc12e8d2d1981 0x318a151c4fd15ee))) (q (q (w 0x10e415188c301ee 0x18bc4d588d91002 0x19bc47588b511da 0x1e52151c8cf036a) (w 0xf2463086f10bde 0xa8e151866f11d6 0xbdc14384cd1609 0x1cac11c8b0d04ba)) (q (w 0xce411cc1390a0a 0x18445a82a30fc2 0x18640f866f0f3a 0x972151c32f002d) (w 0x336a1a5c13d0276 0x170c35e436b81ee 0xfae2f5801687d3 0x22ba22ac62f115d)))))) (q (q (q (q (q (w 0xaa22b0c62f1a02 0x182154c2130176 0x54c3f245618ac2 0x148429487f68bd7) (w 0x3a8426d8cae8cdf 0x130430e46bd87ee 0x187409c81d68c3b 0xe6c4a283ed0bda)) (q (w 0x19744ce896f0d7a 0xcbc1e48d4b07fe 0x19bc51d43ed85de 0x54c0a8815517be) (w 0x18740eb41518352 0x1974597862302a2 0xbbc197868707fe 0xe641e2839b06da))) (q (q (w 0x84c104838d183a 0x25bc1f689450542 0x25ba0a8c2ef065e 0xf24343899d0d7a) (w 0xcbc2b0806102a2 0xf1a0a8c01705de 0x18400b8151073a 0x1d3451b41518ac2)) (q (w 0xe3630183e482ab 0x1f5a1cec36f11f1 0xdec4ee40ff81fe 0x12bc161838c87db) (w 0x108c42488c31156 0x10ac474438d8856 0x16342a48e6d1422 0xffe2a4870904ba)))) (q (q (q (w 0x158621c84230f0d 0x1582301c95119d1 0x192c30845618a92 0x206c4d387750c23) (w 0x1484161837b0faa 0x29343f2461d8fae 0x1334339862c8de3 0x31fc448825d05ee)) (q (w 0x18b66f6858d0a92 0x152458184eb0421 0x33dc46144eb8b1a 0x1ddc45c470991da) (w 0x13ac301470b90ae 0x18b42148c890bba 0x1c2638487e08853 0x1876378861d0f95))) (q (q (w 0x1c2c1bd8cf70719 0x178c384861d0396 0x154c2e18a1118fe 0x28045e1803106ba) (w 0x37b42c685490852 0x5c316800b001a 0x140c2c68a4d006e 0x13c4515435d8c06)) (q (w 0x176c13e8c12871b 0x152449084eb1536 0xd761ae84298b1a 0x2f0c17b84cd196d) (w 0x13362c685491122 0x32652180c916f9 0x1544278c521105d 0x13ac21485dd110a))))) (q (q (q (q (w 0x22042c384af0a92 0x21d41c6884100ea 0x163452687cf0a06 0x22142788a008853) (w 0x220443a84af10ee 0x13c471d8e3889e3 0x220443a88410b0e 0x21dc2a4842909d6)) (q (w 0xe344208075006e 0x29343e7850310ea 0x19a426644298b1a 0x19b467444cd8aa6) (w 0x152463f842909e3 0x10a61ae858d1bda 0x17bc064892107fd 0x31fc448842909fe))) (q (q (w 0x37b41ae858d0a92 0xcec3428afc8193 0x262064c0c906bb 0x238427980998c56) (w 0x16342a48b030422 0xffe6448d250502 0x16342b584eb09e1 0x349414083ff0a92)) (q (w 0x3dc54643ff9912 0x2b944c786ee8853 0x1144217856f0402 0x3dc03a85870852) (w 0x1f6445d88ad0586 0x13fc42588cf10f2 0x10a62c685490a06 0x33a42c685490999)))) (q (q (q (w 0x13342478b6e899b 0xffc207847b0852 0xdc00b858d149a 0xe346f680c906ba) (w 0xd7655983f28193 0x7347018cf10e79 0xcec3e7438d80e6 0x2cb418c43ff8682)) (q (w 0xbbc08a81050272 0x11ee1bf87008853 0xd1a231c34b08c5 0x20c18c43478792) (w 0x5a40b78c730262 0xc660c0819882df 0x2d82266c5350fe1 0x102a275c7f70236))) (q (q (w 0x21e0b3808700f2 0x13c626484ff09c1 0x25a2279c9eb07e5 0x2ea22b5c00f17d6) (w 0x1b2c36888fb0e4a 0xb1c71f456f86fe 0x119424284668b1b 0xdec30889a68bbb)) (q (w 0x12c42c946038a42 0x9d613d82748c23 0x240a30ecb131671 0x2c4c232462d8a6a) (w 0x367c42b443d887a 0x177602785dc8cd3 0x1a32334c6691081 0x1efa346c0150026))))))) (q (q (q (q (q (q (w 0x4c76b470b912a 0x1dde28188b88e7b 0x22aa3c3c503108d 0x1a323cec4ff0a06) (w 0xdbc4a047ad8a6a 0x1f36297868c8f7f 0x39c17c47ed9cd2 0xbe40a647f1829a)) (q (w 0x206e73186629017 0x199a417c39b002d 0x20fe28a852318ee 0x3244268c1509ed) (w 0x1a1465e44f78676 0x216e74684f090b3 0x10ec711485f8f9a 0x2f7c2708845090e))) (q (q (w 0x19aa430c4190992 0x10c424f442b8856 0x19ae2988964893f 0x3462431c1131369) (w 0x17da432c1d305ce 0x369a2fbc53109fa 0xa9c0654867823a 0x44c29884e2854f)) (q (w 0x21b60898d5a90d7 0x209a437ce911595 0x3762ba80dd1472 0x2124089850102dd) (w 0x215c343852110a6 0x24bc3f58d9105a2 0x6a40da81af0f96 0x281430d488987a2)))) (q (q (q (w 0x2e9c1b6838f0bda 0xb9c34385290fd6 0x191c600881a8c37 0xe4424861b10ae) (w 0x1a1c1738eb70f96 0x31742a288530942 0x210c69c87ab1112 0x1e3c36983c9109e)) (q (w 0x1e3449c878511f6 0x215442380dd0c6a 0x35c230dc80909ee 0x1a0460086670ba6) (w 0x21242ec883e9037 0x20fe3408d711296 0x2bdc444c5f717c5 0x13f45f98cc10e86))) (q (q (w 0x1fac424888d8992 0x20fc42b85290a42 0x286230dc5150c36 0xf24315832d042e) (w 0x2dd241fc4f710aa 0x202444ac0f7036a 0x2fcc28287cb11d3 0x20fe32e8017107e)) (q (w 0x1ab46c78a5b14e1 0x355442687531472 0x215431a862f0aea 0x8b46b880f709ee) (w 0x1f2c07b8a330b86 0x20fc3a182f710d2 0x2234424865d002e 0x4f409d8742907f))))) (q (q (q (q (w 0xcbc18a483f907e 0x5c0a8839b191e 0x5a218ac4f710aa 0x74409c8505021e) (w 0xe6e1e887cb125e 0x20fc005831511d2 0x110c30d888d1092 0x5c4ce8314907f)) (q (w 0x21a43958c78862b 0x24bc1cd81d10272 0xc521cdc3d10f96 0x14c46b84315912a) (w 0xe6c18a88490e57 0x186c221883f1012 0x1e3449c83e6862b 0xe6e27b88550c6a))) (q (q (w 0x1eac429868705a1 0x74429e8d39095e 0xf441cd87cb125e 0x18d43c689390c36) (w 0x215418a884701ba 0x35c206ec80909ee 0x215c34086471c62 0x24b400b40dd81ba)) (q (w 0x14bc24988491762 0x211a168c8090d02 0x24b4424894b18ba 0x247c40d801710a6) (w 0x20246b881af05a2 0x35a2168c4f710aa 0x1ef44348adb108a 0xc5626481390a02)))) (q (q (q (w 0x4ec2778b7b0e85 0x26ac00b8b81133a 0xf2426483150f96 0x5c01b8a188737) (w 0xe6c4248a2f006f 0x13dc42a82d110ae 0x322c3a1439b8fd6 0x2e044ce82ef0276)) (q (w 0x1f2c4d58017065e 0xf241cd8539062a 0x35c43f582d110ae 0x299c00b40dd81ba) (w 0x37606e884a85a3 0xc563f58e4b14fd 0x35c2197cc5d10a5 0x1fa43a1439b9392))) (q (q (w 0xf9e2648ce3181a 0xf9c270804f1815 0x13f46b88c8d0832 0x47c00b43e78992) (w 0x1934334837b0c37 0x341433d47e99082 0x3a941af481b8bda 0x1f2a41fc6470cf6)) (q (w 0x13dc4208cf71b26 0xcd464248459092 0x365c3418845002e 0x202a422c8570d06) (w 0x10dc4048e91077e 0x1c9c36988fb0ef2 0x1d943ad875f172e 0x12bc45481cb086f)))))) (q (q (q (q (q (w 0x140c3c387cb1d5a 0x213442788430a0e 0x214c27b88410192 0x22a2405c8490a42) (w 0x210c2578579086e 0x72c064884d109e 0x10de27b85211082 0x13dc290846b0921)) (q (w 0x214c4248437108e 0x5ba21bc857108a 0x360c49e81cf0682 0x31f427b88410376) (w 0x18ac56d837b01b6 0x23dc193832b002e 0x21041a081390ce2 0x215c424852109ee))) (q (q (w 0x214c71588090f96 0x1f2c42b88451016 0x12bc4a140db886e 0x14a40e288470ad2) (w 0x256408987eb10c2 0x133c42288531082 0x132467187e901c6 0x215c06d84f709fe)) (q (w 0x12bc562854482df 0x13dc42081cb108e 0x14c44d587ea886f 0x38c21b841909e2) (w 0x13fc2648ce30fd2 0xed40cb443789ee 0x65e27b884107be 0x28dc423843b07cd)))) (q (q (q (w 0x14a40cb87251272 0x5c08f8c910fd6 0x5bc3e581cb086e 0x13fc2648ce30fd2) (w 0x215c422885301b6 0x2afa06dc4f71082 0x1094274411f85f2 0x65e089816f8a62)) (q (w 0x35c2088c111002d 0x2a6400b40db81b6 0x113c043889c87cf 0xbce1798016886f) (w 0x2102235c5191475 0x18bc45e449181ba 0x1fa654f8b3a89ef 0xad41ad81a30781))) (q (q (w 0x1ea44f183df1c8a 0x1b7c0c386d30e4e 0x5a1e0c381037a 0x7b400b43a5874a) (w 0xc46188801683db 0x5a187c30f002d 0xe6400b4335866a 0x46608c80168733)) (q (w 0x48a189c313002d 0x46c00b412385f6 0x49617d81248237 0x5a084c109002d) (w 0x43400b4105820a 0x45608a8016821b 0x5a090c121002d 0xd0c00b430b8616))))) (q (q (q (q (w 0x7ce0f980168687 0x5a198c331002d 0xbbc00b43338666 0xeb617d83ac85df) (w 0x5a178c2f1002d 0x7d400b43938726 0x7e60fc801683eb 0x7fa0fec1fd002d)) (q (w 0xea400b41ff85f6 0xe9e1d380168753 0x5a405ca69002d 0x29cc00b484594be) (w 0x2256530801690c3 0x5a32ec65d002d 0xe5400b489d963a 0x23a659a8016872b))) (q (q (w 0x5a47bcb3f002d 0x2b6400b4913966e 0xece17d83b2922b 0x5a490cb81002d) (w 0x2f6400b49359766 0x25165f68016927b 0x5a484c909002d 0x309400b491f923e)) (q (w 0x254e658801692a3 0x5a4acccad002d 0x264400b40fd81fa 0x261e50b801692d3) (w 0x20f24c7cd21002d 0x30b400b483d85f6 0x26b664b80169323 0x5a4edc2fb18e1)))) (q (q (q (w 0xbec6d646378c6e 0x278617d8d7293bb 0x36ba4f1c2fb1b65 0x324c00b49f585f6) (w 0x280e6ef80169403 0x5a502c2fb1775 0x382c00b4a0796f2 0xc3618680169423)) (q (w 0xd7a509cc43002d 0x153400b435f85f6 0x285617d8e5e8a9b 0x5a0cdc2fb0335) (w 0x267400b4a17986e 0x55e0ab8016933b 0x16e2115c22b002d 0xbec31845b985f6))) (q (q (w 0x99613280168c63 0x5a184c309002d 0xbec53b42c5858a 0x28ae6458016944f) (w 0x5a372c6e5002d 0x54c00b49939326 0x18e617d863882a7 0x5a14ac295002d)) (q (w 0x17ac00b44298852 0xd161a280168bd7 0x5a1b2c365002d 0x1af400b44eb89d6) (w 0x9d617d82748d7b 0x20fa00bca21002d 0x8426c42fb85f6 0x231406488bc8043)))))))) (q (q (q (q (q (q (q (w 0x5e659e8178907f 0x28863c280fb1585 0x2b92516c5310d19 0x3c72b4a338556) (w 0x26e45b24a438026 0xbc41c983129373 0xe4e5e288b685e3 0x1dc21b9c37308f5)) (q (w 0x199a23dc4391a12 0xf4447789291c26 0x291e1b088828ee3 0x1184526c04f1919) (w 0x296e243879694ab 0x11ba52eccc11d11 0x220252fccc10216 0x11dc3a04a6180c2))) (q (q (w 0x50607981410d32 0x220c2c184471101 0xbdc43444478192 0x29a609c88a514cf) (w 0x1f0425881a911e1 0x200c29180f903aa 0x3522535c8d103a2 0x1443de4a73841a)) (q (w 0x133c0c1812502ca 0x9d2092c0110672 0x342c1c78b930b66 0x395410b82130d0e) (w 0x110c1e487bd02f2 0x29ac09288030672 0x29a4539813914d2 0xe7c18c41258272)))) (q (q (q (w 0x1a1c078421384b2 0x23bc29088fd0b86 0xcac4e5836d0746 0x11cc68581791caa) (w 0x12c40dc8213078a 0x5943e080310056 0xce42218aa3190e 0xeca015c00b001a)) (q (w 0xcac59e89cb1bfa 0x3c61e883c51a16 0xff43438b110b25 0xe8413b88ef0792) (w 0x18445b54179835e 0x5e46c8803f11de 0x200c0d780f104b2 0x4e419c88d10056))) (q (q (w 0x1a041a3402b824a 0xfc2c988ee807f 0x74440181a90672 0x23440ea87c10962) (w 0x19ec2c9892881e3 0x226419582a10c4a 0x12c407883c51a16 0x74446887c11006)) (q (w 0x4e401581a903aa 0x1542015c3d10672 0x3c620d85cf0b42 0x496087810308dd) (w 0x31340bcc4810b91 0xfda109c37b0caa 0x11a213ac68705a6 0x283a169c5a11dca))))) (q (q (q (q (w 0x374c30b434786f6 0x5e46d843a1956e 0x5e63c288fb049a 0x15a2126c4870a75) (w 0xe1c56145b39286 0x11843e6824c8b93 0x97403f850b0876 0x3ae4285898b0466)) (q (w 0x184620f84c910da 0x11a422f807f0811 0x1fc21d84648c2f 0x107c28586110b42) (w 0x14ec04a8a0491fb 0x23f4204840d08ca 0x18442d08617090e 0x22744368eb91316))) (q (q (w 0x107c119850b0992 0x39642e680c68467 0x117c243850b8a76 0x1fea308c5a1083e) (w 0x18bc3ed46178c5e 0x227611989ab10db 0x23f62d0894b0a15 0x10e430b889d1382)) (q (w 0x18e44db489d8c22 0x18e620f808d005a 0x10e44a1c62f1191 0x1846308889d1317) (w 0x14ec6f481e10c75 0x23bc40188d111fa 0x8cc47e8cdf0fc6 0x39b4091453b8c22)))) (q (q (q (w 0x138427486270996 0x1684119841f0a76 0x102c07880128247 0x138430c88250c4e) (w 0x1cf2078c123083e 0x3a0c45244cb8996 0x8bc32285710a77 0x18243078097047a)) (q (w 0x117c4ec85510982 0x42c204840d08ca 0x4c11984cb136e 0x168409180f10a62) (w 0x18e41694097883e 0x25e2d0841f012e 0x186c4da873d136d 0x3c620f8097142e))) (q (q (w 0x11bc205850b09c1 0x107c04b8a170b42 0x12ec77040f181e2 0x189c48441238026) (w 0x48c078422f9422 0x168404b822f083e 0x17602e805e812f 0x17e2e881f90ab1)) (q (w 0x25a078c6871879 0x238433d409789fa 0x8be69388ee8247 0x2344169c1b51041) (w 0x88a205c2330fc6 0x1ad430344cb945a 0x15c61a589208a17 0x2ebc4b4810d04b9)))))) (q (q (q (q (q (w 0x13f45f98609812e 0x102c51d460f8992 0x102e28a88ef11a2 0x102c1c38a2d1005) (w 0x88c30788ef012e 0x102c73d82228817 0x191c3388c488c23 0x153619a854c8c33)) (q (w 0x18e64138df91ae1 0x273a31dc1f90625 0x26cc42546458962 0x1cf606e884106f6) (w 0x211a413cce31ae1 0x146436e888d188a 0x195413585150a4a 0xf941ef828f189a))) (q (q (w 0x210c42781bb178e 0x374420837b1096 0x1d6c38f873d0fd6 0x18e631c8c7a913b) (w 0x320a44ec89d1011 0x313442681e10b86 0x18d4317857505fe 0x25ec06e884106f6)) (q (w 0x44c413489d913a 0x3132413c4c90a02 0x9ae1bd83e504d6 0xa3c421884f0a25) (w 0x9ac3d8837b07ca 0x374420884b0396 0x21045e3880891fb 0x94c25482c89213)))) (q (q (q (w 0x11ac2a2847716be 0x1a7438088fd0e06 0xf94147826b1212 0x209c3e581cb0f62) (w 0x1e3c3c687271272 0xdec39e87eb113a 0x210c42780dd1082 0x14c461d42539096)) (q (w 0x94c746893c8953 0x19a44d942538e56 0x212c06e82530fd6 0x29442042538c9a) (w 0x1d0a052c84b01ba 0x2fcc21c8beb15ee 0x18e426484fd111a 0x1fac317884d0c6a))) (q (q (w 0x94c3cc8999014a 0x214c0e58c5c814b 0x211c650839b1082 0x215c67f87cb1096) (w 0xe6c1974253814a 0x71442380a510ae 0x124412987eb1096 0x294731885684a7)) (q (w 0x16ea052c2530446 0xe6c42f425389fe 0x212a197c0a510aa 0x29442a832f01b6) (w 0x243c2ec8d70814b 0xcbe317885501b6 0x212a1cdc52d1c19 0x1ab4676432f865e))))) (q (q (q (q (w 0x1a8a31cccfb0f1e 0x294424852114b2 0x1d6c65388088cd3 0x215c42581570c06) (w 0x17cc06e8d271082 0xcbc42680c910aa 0x10020abc0a51092 0x6ec4044401895e)) (q (w 0x214c420884b18ba 0x32442a8157108e 0x55e06e832f109a 0x3b9401789bd098d) (w 0x108c61a84651d82 0x10f4242861c898f 0x152457b84c70e86 0x35c221ec4390b1e))) (q (q (w 0x1f2c3348857143a 0x21042a4843d0a0a 0x55c2c780dd1096 0x17fa0abc32f109a) (w 0x12ac226432f894a 0xc5442444118822 0xf046ca4315814a 0x11360fe83128783)) (q (w 0x27ea242c92b1469 0x18d426981e10aea 0x1ab44cc894905fe 0x21343cf87990a92) (w 0x21241bd862f0caa 0x193406d8855014a 0x21040ab85151096 0x36c42a803701ba)))) (q (q (q (w 0x35c2263c84b0c9a 0x215c0ab84d38a6a 0x76417545ff898e 0x27c0a783a700c6) (w 0x14dc3698495090e 0x7142f988a90eca 0x392c15987ab0fd6 0x1f2c28a80a51092)) (q (w 0x2104425867d01fa 0x17b41d0409f81ba 0x167c58c85cd072a 0x55c33e809f10a6) (w 0x131c42b8647108e 0xdc42a409f8bfe 0x11642a0409f813e 0x21040528849038a))) (q (q (w 0x134c3f540dd81ba 0x55c28a809f01ba 0x27e26388571096 0x286206ec47109ad) (w 0x3f604f8505087a 0x21243f589810629 0x29607e8037014a 0x6ec42b8a3d006d)) (q (w 0x14546b888090a6a 0x32f201bc0a502ae 0x215406d867d0f0e 0x124404f8443006e) (w 0x162472140379096 0x2961a68036813f 0x36e61589e30fad 0x198a07ec5d90d19))))))) (q (q (q (q (q (q (w 0x55e3238e2d13b6 0x1f843f2837b16c9 0x19e457a42b38f9e 0x116c1da8147006e) (w 0xbae4cd83c90f9e 0x21b218aca01006d 0x152449b42eb85d6 0x16142bb8ed10b06)) (q (w 0x1f52175c5f305d6 0x226c01b8bbd0b12 0xbac3f0886d0a92 0xd3622d886c85d7) (w 0xd341bd89310fb1 0x1f3c1da87c705d6 0x111440242eb8792 0x1c24440434d8cde))) (q (q (w 0x7d60fa8036887b 0x1b3a222c837006d 0x2b840a7855d1c0a 0xb0c2bd80751516) (w 0x12cc2df44918396 0x92612480368967 0xd8448f84931735 0x123c24484608927)) (q (w 0x4141798310898f 0x134e09c865c85e7 0x283a2aeca8f0e15 0x4e44c845bf8962) (w 0x187666380368bff 0x2312331c8fb1365 0x1f401b466981fe 0x1a8e6ec803680fb)))) (q (q (q (w 0x113a385c5071985 0x113e28380c90266 0xda395c2331171 0x2b6c3de45a78b4e) (w 0x4de11d81c7026e 0x4a0e3c245006d 0x2b745b742458a5e 0x136c34385e90b16)) (q (w 0x1d0e19c89328e7b 0x23da3c3c97716dd 0xfea3cfc1390666 0x236a3d5c687078a) (w 0x21123e5c5790b06 0xcc417783250412 0x29c04180ca8fd7 0x4d4098829f1022))) (q (q (w 0x23dc3f58b0b064a 0xbbc1d2884511c2 0xccc177830f0666 0x279c3f381110f4e) (w 0x6a40e281bb039a 0x2b406f8318861f 0x1f6206fc259074a 0x6b440b47eb861e)) (q (w 0x7b450187f91013 0xc3c3cf833304ae 0xc3c40448118fd6 0xc945278c9e9013) (w 0x37c04188e11616 0x1ee43c08111014e 0xbbc09a81310ff2 0x202440b81b70666))))) (q (q (q (q (w 0x6a418787eb1022 0x59408887f88107 0x264431b821900a2 0xccc40888090106) (w 0x20e0d4830f0fd6 0x20c0d981cb102d 0x29e08d844c8107 0x279c40b81b30fb1)) (q (w 0x1f9a0dbc13901bf 0x1f62226c1c50376 0x20a3f5ce471c52 0x335c04e480988b6) (w 0x20463178818813b 0x3b673780ed0bc1 0x15122a7c54f110d 0x209e0dd895b16be))) (q (q (w 0x2eb2266c5330999 0x39fc273483780c6 0xda420c0e301de 0x14545f045af8b5e) (w 0x211e0648de49087 0x20ea275c95109d5 0x73c643483b8192 0x15ae08e856a9093)) (q (w 0x9d2425c4bf10c9 0xf2c07842758796 0xc3604b830c81e3 0xa521e5c2ef0dc9) (w 0xccc21442958666 0x11ee282847a8853 0x2992372c5b71ab9 0x14141aa45b78b6e)))) (q (q (q (w 0x21361bd8ac286ab 0x1582427cb251235 0x73c04345618b1e 0x163625a858c810f) (w 0xaf21d0c67f0741 0x72c1ae42bd8b8a 0xbee33f82fa86bb 0x9e2010c0f50041)) (q (w 0xb041c640f5870e 0xd4e1a9803684f3 0xda1c6c5ad006d 0xb6401b42d785ae) (w 0xb6e16d803685b3 0xda0f7c1ef006d 0xb2c01b41ed83da 0xb8e17180368597))) (q (q (w 0xda172c2e5006d 0x168c01b45ad8b62 0x16462c880368b47 0xda2d4c5a9006d) (w 0x167401b45978b2e 0xcfe19f80368b3b 0xda1a7c34f006d 0xd0c01b4337866e)) (q (w 0xb3e16780368687 0xda166c2cd006d 0x24c01b408f811e 0x25604a80368127) (w 0xda044c089006d 0x1ec01b4085810a 0x206040803680f7 0xda0f9c1f3006d)))))) (q (q (q (q (q (w 0xcc401b433d867a 0x82610480368663 0xda107c20f006d 0x7dc01b41f183e2) (w 0x236046803683ef 0xda11ec23d006d 0x90401b420d841a 0x8fe11f80368483)) (q (w 0xda123c247006d 0x86c10c40378486 0x7fe10d81fe8433 0x26a121c21b05d1) (w 0x17cc2fa409b8436 0x1dac2cf8e008437 0x10342e68b550aa2 0xba63ab825d080e))) (q (q (w 0x14ea2d8c5190a81 0x14ee12e859f0b16 0x3a0c20488d704b9 0x17d60fa85548813) (w 0x1d5e3b98cf70ea9 0x1d541bd89d30ca5 0x194e174825d0d1e 0x141c1a787570e8d)) (q (w 0x194c31e863f1482 0x11bc5b782e90bea 0x15540f085510b86 0x101c2068409114a) (w 0x72c66245f58a76 0xc2c55e42e985d2 0x1d54174874719c2 0x7fc56a83450ee6)))) (q (q (q (w 0x2dbc2e182810bea 0x102445285510aaa 0x11bc12e8407081a 0xa040ff42e98a76) (w 0xbe2185c5510aaa 0x57412443458252 0x2d4c568415b82b6 0xc920aec6870792)) (q (w 0x2824183446f96a6 0x784739453b9416 0x321229dc8fb0a76 0x1024452825d06a6) (w 0x167c18586a486a7 0x1034203825d190a 0xd4e1a98409114a 0x101e206867504b9))) (q (q (w 0x101a206c209071d 0xff2203c25d0b2e 0x1af44b743fd866e 0x194e0e58bda8beb) (w 0xba233aca530531 0xbc11e868f992a 0xcf4044868e805f 0x19d633a868a847b)) (q (w 0x19d633a87631381 0x37ea347c33d1ac5 0x7c411f46a58dce 0xba2373c20d00f6) (w 0x83c33a4747841a 0x53c1f286350442 0x25ec368871f0f0a 0x18bc67e88dd0e1e))))) (q (q (q (q (w 0x6f60778379037a 0x1ab41b688f90751 0x11e423f8b408443 0xea61b6851f0312) (w 0x220c37f826907c9 0x23e41ca83610516 0x1ab439388e302ee 0x3640c4801b0d3e)) (q (w 0x148c1b686df030e 0x5240a780431006 0x1b4c09f82211b9a 0xd841ef888282ef) (w 0x1c9c0be88f906b6 0x6c00486d50d5a 0x1b7c0c380d90312 0x10c401852306da))) (q (q (w 0x8846e68149029e 0x260bb86d3027e 0x3045a683db1105 0xdb437f80a30516) (w 0x291a051c01b11c6 0x9a413783db060e 0x68c0b983a90146 0x1a5434f86b30012)) (q (w 0x6240c3801b01b2 0x53c0a480430a46 0x1b7c11088031b9a 0x4fc39386d30d5a) (w 0x201c47c400986da 0xb6c16782608037 0x33ac2578e368147 0x5de46888eb0183)))) (q (q (q (w 0x19620beceeb12b9 0x332c3cb42218a42 0xa2e1068c6484df 0x4e40b58aa30876) (w 0xb3e19e80950a0a 0x12721d4c4a70a85 0xef455a85450522 0x19fc4be41a7834e)) (q (w 0x1f0466588b68523 0x23ac2a28a51095e 0x33aa1edc1bb0522 0x1d9400484798bb2) (w 0x6ec5fd88a307b6 0x129c6df400991a2 0x1b243708545034e 0x5243698765077a))) (q (q (w 0x47427341a7836a 0x25ba08ec4c9084e 0x15621edc20f066e 0xcba23fc5cf084a) (w 0x134068432f8bca 0xd40ff404d81aa 0xd62ab849904fe 0xba224ec02d0135)) (q (w 0x4d66b5816d026a 0x8c432cc10305d1 0xce40e88235161a 0x42c17442318272) (w 0x19d603e8136846b 0x1a56106813d0655 0x36aa2ccc5991919 0x353c32c46c986ee))))))))) (q (q (q (q (q (q (q (q (w 0x196609c816d02d2 0x176450f81f117f9 0x2fcc11a84e88dab 0xc0a11ac4c909fa) (w 0xf241fe430381ce 0x25a450b878087fb 0x1d565f58cc08dc3 0x1d5e30d89b516dd)) (q (w 0x8623b5c33913f9 0xf3e64a8327079e 0x1fc174828705ee 0x4e40b5808b012a) (w 0x18ac313817e8117 0x5fe09c8b690872 0xe5c67547739286 0x19ec23d8691090e))) (q (q (w 0x2dbc2b1841d098e 0x188c63480871866 0x2da421c82150f02 0x1dcc18d8943050e) (w 0x22c09c82310c66 0x107610b89428637 0x107441480bd124d 0x2fcc03f862b010e)) (q (w 0x1fe09c831b0022 0x25446484390f0d 0x21e2ba85850aee 0x44c2648ce316dd) (w 0x190205ec8bb0fb2 0x13ec57f832b0ce2 0xc6e06481390682 0xd0609c834113d1)))) (q (q (q (w 0x38c07b8baf1175 0x12e61a784b8883b 0x13245b785310e61 0x21e475589168ac7) (w 0xdb41c3837911a6 0x1cf43f68bde8c47 0x132426e8e9910f2 0x1dce11988ac8d23)) (q (w 0x199a2ccc1390b31 0xaac01b4667890e 0x5a404781da806f 0x224553478182d6) (w 0x1fb625f80ce8f0f 0x46434a8623158d 0x4e43c080e31d32 0x188e1e887f9067a))) (q (q (w 0x2aea3c0c4411919 0x201e2c8854903ee 0x250c2ce84390841 0x108645684b911a2) (w 0x118225cc3c90ae1 0x10642708571849a 0x214e2648b6f1296 0x1826429843b0c11)) (q (w 0x233a210c42110f1 0x21564568853812e 0x250a42bc41916dd 0x26da432c4c9128e) (w 0x1324432834b005a 0x216446888530be6 0x10ec526485390f2 0x262c46846e18dc2))))) (q (q (q (q (w 0x88a432c87910b2 0x21945b78bf5090e 0x215c370485390a6 0x353c09b46098c12) (w 0x4de26483390016 0x2c26480a50ce9 0x91c17a80a28ceb 0xa2a370c33d0d1e)) (q (w 0x168418f428b92c6 0x32cc174431f8836 0x92c43048579bde 0x13c029424b8242) (w 0x2186107823c80a7 0xf3e17b813b079d 0x5a40b6807d1d31 0xca4146824682d3))) (q (q (w 0x824130428d8656 0x1fcc47082f50656 0x21962d3863e8653 0x592446c1f5130d) (w 0x165c123489b811e 0x4c4533489d841e 0x23f614681c691f3 0x34ca484c20d0102)) (q (w 0x374c120438d871a 0x1cf44644917864a 0x215248fc8cf10f2 0x215646485770afa) (w 0x174c30a83a10ccd 0x92230ac5e916de 0x1cf44a146678b46 0xbbc4ce85f48e7b)))) (q (q (q (w 0x8622fac3c90546 0xb7c32d8d0b00b6 0xfdc13a82e5183a 0x8241e5405b8792) (w 0x206a16fc399062e 0x388432f8395090e 0x18521ccc6470ba6 0x234c31788c90b16)) (q (w 0x12345aa8be68797 0x300469385cd16fa 0xcdc02d46159aee 0x197e1e48ba68cb7) (w 0x24861e483370d29 0x249e7468531177d 0x270224bc4971a45 0x17a410c49339a02))) (q (q (w 0x21a431280f10cf6 0x24de1e487430272 0x11ba4a3c45b1381 0xa62237c5ed0412) (w 0xecc13a4949812e 0xba457f8af684eb 0x1f4044815f047a 0x8f61b0866082bf)) (q (w 0xece3e680fd120d 0x3c009801505d1 0x4e01e81fe801f 0x168c2e882db0c3d) (w 0x168c0fa8558802b 0x187e198888c807b 0xf674685cf0079 0x1fba3e6c2df0629)))))) (q (q (q (q (q (w 0x14542918665072e 0x176c0f8855292a3 0x1f404482e88aa7 0x9ec14082488113) (w 0x9fc56f80ca84f7 0x23c16c8249048e 0x22bc69588188197 0x18bc464887b11b2)) (q (w 0xa340f7874684ff 0x7b60f6880a8503 0x4e44c888f7072a 0x414132428d92ea) (w 0x4543a341058262 0x25d408282650c6e 0x176e0f98310822b 0x1d1e6fa869f1c79))) (q (q (w 0x22f43ed80391031 0x20ca47bc893115e 0x21dc3e7880d036a 0x25764fc88b09067) (w 0xcc4106813d1325 0xcc41d381ec92eb 0xe9e474831483db 0xe9a08ac1390229)) (q (w 0xe441143a78662 0x23a645388b90bd6 0x35644bbce5108d9 0x127e2f2849e92fb) (w 0x16f2133c2671039 0x305c60d44818902 0x198240ec67f064e 0x20741da882d06da)))) (q (q (q (w 0xcf409c83290baa 0x191c31a878d1272 0x7bc33346618cfe 0x1a5417b808905d2) (w 0x4e419482db064e 0x168c0654667867a 0x1b7428687c3039e 0x208c1b783bd188a)) (q (w 0x201433383b5105a 0x3274393813f000e 0x24e42da878f0d5a 0xca413186350f1a) (w 0x28ea065c33d0272 0x22e2333c37b0a42 0x40433086670196 0xa3460c81528197))) (q (q (w 0x18d43c689390196 0xa4452140cb84fe 0x208a330c1bb089a 0xc3c31a87850c06) (w 0x9fc06581bb0cc2 0x19dc22c8c588197 0xa34187cd770d26 0x1e6422486a6851b)) (q (w 0x18bc32a8a0f115e 0xa3414c852106f6 0x4e444d428d822a 0x1a6c31780e30f76) (w 0x73433082990a42 0xcf408a828d0352 0x239a065c27f0196 0xe43e2428d8b72))))) (q (q (q (q (w 0x1e3c36982910fce 0x1fd2224c78d1272 0x77400784490522 0x40431a87851256) (w 0x1e3c356827f193a 0x3a224c0cb0c6a 0x11241ccc67f0732 0x199c4e0444984fe)) (q (w 0x198622480cb01be 0x202431a852118a9 0x1b4c08088e90d27 0x18d43c689390f1e) (w 0x1e662078cf88d4f 0x112622486610d4d 0xa62330ccf710d9 0x1b92187c661061e))) (q (q (w 0x9a4241828f06b6 0x26941ef83e5030e 0x291433b87270dbe 0x82407188451b2a) (w 0xc5448b888d06da 0x15d4198880905de 0xe6414c852103ea 0x32c224830f0be6)) (q (w 0x14f2065c4f704fe 0xfa426a42698946 0x24ac07b836b148a 0x2f9a13fc5210f0a) (w 0x19fc1e540cb8196 0x32c4a1430f91a6 0xd6e19e83908197 0x6f63f281bd1009)))) (q (q (q (w 0x37d212ac2550775 0xb121b5c2bf00da 0x3a162c61f12ea 0xa843a143918ba6) (w 0x23746c283c90be2 0x27b21ddc0cb0c5e 0x23e409c82e90112 0xfa60e880a51242)) (q (w 0x1fea224c5210fa5 0x134c517862f07d2 0x35e21ddc0cb0776 0xf2434086470746) (w 0x1e3c369803887d3 0x1fea241c78d1272 0x1a041f483a7125a 0x18bc19b881911ba))) (q (q (w 0xfe21d3c0cb1286 0x1f6c40c8521036a 0x18bc46488d9115e 0xe9e1d383bb1a3e) (w 0x22419482810491 0x29447c81390b46 0xeee06583a705ca 0x18bc46e8c010cb5)) (q (w 0x11bc1c743f98d0e 0x1f1426ac3c90cb6 0x187e34383d1125e 0x1f6c32d836d0a11) (w 0x17d232dc6870c5e 0xfe4343865b05be 0x1cf406583a70776 0x25e2065c0cb074e))))))) (q (q (q (q (q (q (w 0x193c0ac43a781c6 0x13da0acc5190a4a 0xa2c20440cb8196 0xcf40458103021e) (w 0x32c64e86170a0a 0x2f9c31a878f0d5a 0x2f8c2b284088517 0x7c42ac841b0846)) (q (w 0x2424194827b0a0a 0xa2c2ba833d0272 0x33aa13dc0cb012a 0x1854442428b898e) (w 0xfe625385448777 0xedc413897707c9 0xfe437e8e3d0772 0x7743c787271aea))) (q (q (w 0x24e41de87851256 0x143437f44098f1a 0x4ac010869f0d5e 0x1e6c1df8bad1d16) (w 0x10243f089f5073a 0x1e3c35686d30e4e 0x18d43c2892b03ba 0x108e08080df1022)) (q (w 0x108a163c2c71bed 0x8474844238886 0xfe46ba8bad0e82 0x20cc40681b5077a) (w 0x24ac0ee878d1272 0x1f3c07b86350f0a 0x32c21188810acb 0x108e4a1827b0202)))) (q (q (q (w 0x1f94148c291001d 0x1abc28686fa8beb 0x196e1df812b1d22 0x8432d82911045) (w 0xe743cd8bad1d16 0x1c9c08085f501ee 0x199c3c786ad0da6 0x18d43c2892b03ba)) (q (w 0x1a9e010865a8cef 0x1f9c5d68e8b073a 0x19dc4f187c50fd2 0x1b4c393810101be) (w 0x1e3c3568c9d03ba 0x19de31a87851256 0x19da357c6eb1bf5 0x9fc1dd46778886))) (q (q (w 0x16bc31a86770f9e 0x9ec06584231286 0x147c01486ae84ff 0x196a014c4d709b2) (w 0x1b4c3cd814f003e 0x9b401487530e4e 0x15dc4498a710602 0x1e541ce80f70396)) (q (w 0xefc0958402803f 0x1b443a8879b029e 0x3dc0e5801f0e1e 0x1a9a00fced10bfa) (w 0x3dc745839d03ba 0x237414887fa8053 0x18bc1dfcc9d0777 0x18bc4e383ba8807))))) (q (q (q (q (w 0x33dc201870f0ea2 0x2f9c080801f10da 0x32c221827f1286 0x102200fc4f704f6) (w 0x8241ca427b8376 0x23841a5832505a2 0xbbc19881ed0fe6 0x9fe34988dc83db)) (q (w 0x17cc31788c903da 0xc3413f4403803e 0x100c31788c911b2 0x9fe5f3801f0196) (w 0xc5448b82091089 0xcc417785a903ea 0x108e00f81148807 0xf02162c5f30589))) (q (q (w 0x148c0f685fb16b6 0x3b441628ed31c9e 0x3b7c46488d50846 0x9fc00f85f30aee) (w 0x7c08a886c84ff 0x32c00f8402858b 0x225c5ab8e448783 0x365439386d30dbe)) (q (w 0x2d6c72788190a42 0x270431788c90ff6 0xc3409f83c10fd6 0x7c13f82c50f2a) (w 0x38c63143c18196 0xcc4201888d153e 0xc341e08879110a 0x32c13f82c50f2a)))) (q (q (q (w 0x4cc1a9401f803e 0xc8c6e9823e8267 0x7e00f84f684ff 0x19ec16582a1048d) (w 0x1a0432381df1c5a 0x208c0da87e483bf 0x1f1c22487a2858b 0x38c400742cb8fca)) (q (w 0x3a191c6810c8e 0x28a21a9c6811c42 0x6d43cd83f9077a 0x1e3449c878f0da6) (w 0xa0416b815a8783 0x4e411c808b0652 0xcdc04a88f90a0a 0x56e17183f48117))) (q (q (w 0x14246f9836d0f76 0x24e431788dd0a42 0x18443686350f1a 0xa0619183370792) (w 0x24c0ad840d048d 0x250a123c33705c6 0x16a404584430502 0x77c04981d68503)) (q (w 0x16a40458337016a 0x1e141a6873483bf 0x28bc46943f58c6a 0x278c0ef83f50ff2) (w 0x7c2d4808b0502 0x1d346f942818196 0x91c2fd87bb0a42 0x1842bb83c90646)))))) (q (q (q (q (q (w 0x22c76880f70886 0x28bc2fd408b8b52 0x232404581df1da6 0x7c03082810aee) (w 0x135a045c0cb0886 0xd841a941df85fa 0x7c04587cc848f 0x32fc3db408b89ee)) (q (w 0x4e44608281902a 0x1e4400743538a0a 0x32c1fac68705ca 0x23f200fc01f0116) (w 0x83c09c833d10c2 0x22e2c885491122 0x33ec3f0827b0f8d 0x40404587d50fc2))) (q (q (w 0x22c3ec40cb803e 0x1f3a065c01f0196 0x32e00f80cb0116 0xc0c5b681e1006d) (w 0x9ec163812f00ee 0x1de402180630202 0x1e1449580210f16 0x1b5201bc78f0d5a)) (q (w 0xdc38488010f5a 0x1a3435286b10d86 0x1ab44958ed90042 0x2eb459d878f0f0a) (w 0x2c0c07b813f0c6a 0x83c2c8856d0bc6 0xde0e5801f0a92 0x154c47080990421)))) (q (q (q (w 0x16445778b030a92 0x1a2c01b4077841e 0xde00f807719ee 0x22b4467863911a5) (w 0xde00f8077006e 0x21e467d84831019 0xdc43888751102 0x1d8a01bc1010196)) (q (w 0xde00f8037041e 0x294a04cc3ef1a4d 0xdc00f80cb841e 0x224051889c806f) (w 0x2bb41928131079a 0x165c1078237067a 0x7bc120412f8bd2 0x8dc2f7821105ae))) (q (q (w 0x3a7c31484070b22 0x83c1ed8921192a 0xdc00f83c9066e 0x38843d68536806f) (w 0x4c63408e131cd2 0x3a7c314803f0421 0xcdc10783db0f92 0x7a0f7c6810792)) (q (w 0x3a01bc03708b6 0x1a1c2f4859715ba 0x1d8c455423785ca 0x83c40a8d2b058f) (w 0x22ec01b88c3003e 0x1d0a16bc03710ee 0x112181c3c9041e 0x1d04394872d082e))))) (q (q (q (q (w 0xc0c16b4045895e 0x146402243ef803e 0xfe41638a371436 0x18d43c6873b1272) (w 0x83c44588bf0ab6 0x160c1634045836a 0xd2c00c8815008a 0xcac463820f1186)) (q (w 0xf2419b820f03de 0xfbc01b87d7003e 0x32c16b80371176 0x1ba40f4401f803e) (w 0x6cc135882d12e2 0x1ab4393858306f6 0x33ec3c288fb0f1e 0x2d64738882c806f))) (q (q (w 0xee44f58ece808b 0x311437e8045076e 0x6ec45a83bd0b6a 0x1e3449c854f04f6) (w 0x81404f40cb8c6a 0x816238830083d3 0x102431a427b92e2 0x1e54163c1bb0b0a)) (q (w 0xb5e4088101003e 0x250a1f7c0df129d 0x38c4dd42d785ae 0x1f1c0d481b719ae) (w 0x148467b86670d36 0x10d453644039046 0x6d435f83c08813 0x24ac0ee878f0da6)))) (q (q (q (w 0x74c02543c18f0a 0x1d0c3fd87bb11ee 0xa6c4968cbf001e 0x17c46a388190542) (w 0x18bc43d83c91b0a 0x24e43c786d305ae 0x7c2c286350f1a 0x24b4400404b8202)) (q (w 0x12c440881f0646 0x38c6aa404b85ae 0x73c20088751376 0x203409c87d30f5e) (w 0x148451787ef0aca 0x24ac02582d7110a 0x18d43c689390f0a 0xb5e00f81010b0a))) (q (q (w 0xb143f28d750781 0x204a191c78d1272 0x22ba1e0c8230802 0xce40e882390802) (w 0x103411687da881b 0x18bc46e8a2f0ff6 0x1e3449c804b05ae 0x12e00f85850c6a)) (q (w 0x1e5216bc0eb09ad 0x265a025c9430096 0x17bc3368601072e 0x38c316440d8bc6) (w 0x67a20bc2f70602 0x85410b83971b7a 0x2bc3d68417065a 0x6b404e83b50ff2)))))))) (q (q (q (q (q (q (q (w 0x67e5b28da90352 0x36f421f8217163d 0x11260e78c3a8847 0x1ee4259850d0b79) (w 0x108e23a84230892 0x1fc0bf82171b79 0x103421188ad124a 0xdbc1bc87f90f5a)) (q (w 0xb1c0cf836d06ee 0x1e3c35687270096 0x161431a878b0ef2 0xb0c00781390202) (w 0x494224407f803e 0xcb410a8217072e 0x335c1da80af082e 0x67e5b28da90352))) (q (q (w 0x205c3c587790181 0xa2a060c5850c6a 0x14141438b6918d2 0xdb406088130872) (w 0x32743f387ad033e 0x1c9c025807f102e 0x161431a878f0d5a 0x1fe0078139003e)) (q (w 0x18644a8821509e9 0x15242ec853d1072 0x3063238875095e 0x26ec0bf82170249) (w 0x1ebc05784170182 0x4e44ca87ad1b22 0x7546c840c1801e 0xa2e3f787a5033f)))) (q (q (q (w 0x85c0c082591d09 0x2bc0818125033a 0x36441b687af0892 0xa2c4ca87ad0182) (w 0x1ab40258cbf125a 0x18d43c689390f1e 0x3c09c801f0b0a 0x21e47098e208183)) (q (w 0x1a0471041039312 0x40c060880d1c26 0x1fe025800f00fe 0x1ef4424821705d1) (w 0x1f0c402833911f2 0xb1c65f892d110a 0x12c03f88d31046 0x161431a878d1272))) (q (q (w 0x1fe09c8101003e 0x18d43c689390801 0x100c1e040c18b0a 0x18d43c68939058e) (w 0x114a081c1010b0a 0x22b425280690866 0x8140208dbd1376 0xee41db89710dba)) (q (w 0x27408188170ff2 0x51c5b28ec70352 0x1ab4393837b1492 0x1e3439d88fb0f1e) (w 0x18d43c2892b03ba 0x28bc32681010b0a 0x5fc10b80cc8207 0x21d43d780af0122))))) (q (q (q (q (w 0x2a43a241478fde 0x8e410b8adf0aba 0xce447c87bd08e6 0x128425a81a9028e) (w 0x1484200853d0a82 0x36f418c40a98272 0x85c17a839f0166 0x23e43de886908e6)) (q (w 0x21e43fc8cd50672 0x3c23a81030152 0x12c09c807f145e 0x161431a878d1272) (w 0x4c4406407f803e 0xc8c09885648153 0x161431a804b058e 0x40e080807f003e))) (q (q (w 0x2aba102c0df18b9 0x3c3f38535081a 0x1de402582051026 0x1ab464e82c30f16) (w 0x1fc2c286350f1e 0x9660818823003e 0x40c12c80a91045 0x263439f40a98096)) (q (w 0xe3c336800f07f6 0x1d8c2c785ef0402 0xbac0e98439155e 0xb2c2b287c50faa) (w 0x12c163822d0182 0x1e3449c878f0dee 0x193408085850c6a 0x3552060c01f145e)))) (q (q (q (w 0x18d43c2892b13c2 0x7c05480c10b0a 0x23341f740a980fe 0x4c402540c18586) (w 0x21e406088168207 0x1ab436987270206 0x1e1449581dd0f1e 0x40400f85850c6a)) (q (w 0x1fc05489dd0fb2 0x24642528b848207 0x239212cc5851782 0x8042098ae51d22) (w 0x10bc27d84f509b2 0x4ac0d0814b04b2 0xc8473781270252 0x1b4c3198511115a))) (q (q (w 0x7743c6873b0dee 0x1d243ec87851256 0x18d43c786ad13ba 0x31d4302414b8b0a) (w 0x6a44fb41a18452 0x68415588e507f6 0x17bc3368201071e 0x1d8c2c7841b0bc6)) (q (w 0x3c0a58439155e 0x12c06088790792 0x1de437b86d30e4e 0x1e1449581dd0f16) (w 0x1e3c35687490202 0x28bc3fc85850c6a 0x27743ec810311a6 0x205c054801f00fe)))))) (q (q (q (q (q (w 0x2d74065407f8152 0xe5c3d686648153 0x85449684c71002 0x2da40bf8c69001e) (w 0x191c21c8505050e 0x2a409888808197 0x237c025801f0196 0x207c03f88ed119e)) (q (w 0x25c402240a980fe 0x1ab434c869f1d16 0x4a4095806b0e4e 0x18d459d8bad0f1e) (w 0x287400740cb836a 0x298406585750a92 0x227c0da8e6f116a 0x27d43f0881f11be))) (q (q (w 0x12c00f88ed0152 0x233a054c07f119e 0x40e03f80a91342 0x60405981250331) (w 0xbd41cf8217001e 0x21a40e884730f7a 0x40c440833911f2 0x28bc400804b0272)) (q (w 0x1fc40f807f0152 0x298474e8e808097 0x193402589f50e12 0x7c03f88cf0152) (w 0x15242c78a1c8097 0x4e44b5832680ff 0x2a617783331012 0x18d43c787270586)))) (q (q (q (w 0x2f9c025801f0b0a 0x992059c04b09a6 0x2cc19981390852 0x145423c40b38096) (w 0xdb43c689390a82 0x18d43c7872716ca 0x126c25b41038b0a 0x9cc3a5806f1a22)) (q (w 0xfbc4fb826704da 0xb0c44787d9102e 0x1e2c3bc86f70da6 0x1e3c39380df16ca) (w 0x11d408185850c6a 0x1ffc059868d01be 0x161431a878b0ef2 0x1dbc5b8406f803e))) (q (q (w 0x129c13986b50b96 0x40e4918b6d0c02 0x208c092c3bd189d 0x1afc6ba81030bca) (w 0x237445381cb0ca6 0x1ffc03788d30fca 0x1b4c49589390ef2 0x1e3c3c2878d0f16)) (q (w 0x7c2c282c30c6a 0xfe4092406f8166 0x91c5f340b39aea 0x1be4e0806f0096) (w 0x1bc081c04b08b5 0x14842c2829c80df 0x7c0378809024b 0x134c5f341318096))))) (q (q (q (q (w 0x1f120a5c1310096 0x12e43e381af12b2 0x12e20bfc2a305de 0x1f9c17782a312b2) (w 0x5fc02581b5037e 0x4c40a58be7024a 0x1be00f804b00de 0x49640681b50f9d)) (q (w 0x250c025845b00dd 0x116c4a1406f8206 0x1c7c47d839a8207 0x52e1d2863a8263) (w 0x12c22d806f0f29 0x1be459871c8097 0x3af40bfc1bb1029 0x7c02588c31176))) (q (q (w 0x686665868c8333 0x2fbc3db84af1156 0x12c461858518ce 0xee42404215803e) (w 0xf541b78377053a 0x231c10a88150b0a 0x161431a878b0ef2 0xde43fb801f1186)) (q (w 0x5fc5ac42158096 0x230c1618585042a 0x22ec0cc804b003e 0x19434c41998096) (w 0x25c40738cf1042b 0x2d8c39383f30196 0x18d43c786d30396 0x2cea123c65306ee)))) (q (q (q (w 0xf8c6fa829d030a 0x205431a878f0e4e 0x6843fb871b06fa 0x1edc4ab84af1156) (w 0x3af43eb8c3906da 0x1de40cc88090152 0x1e2c39386d31272 0x22fc31a878f0f1a)) (q (w 0xb0c45d85851116 0x231c323801f1186 0x116c27b40a98096 0x12c4618ebd06f6) (w 0x2a440a81bb003e 0x241a054c04b1176 0x150428a85d90d02 0x1edc0cf87d7036a))) (q (q (w 0x18d43c68939197e 0x7c02588c30b0a 0x61602588150d1a 0x212416e8b4705d1) (w 0x6a43378281015e 0x12bc3468c5d0a7a 0x1e3449c83531156 0xce4434863505ea)) (q (w 0x161447c87430272 0x231c1e4801f1186 0x1d020ccc04b030a 0x39c34c86a10a3a) (w 0x2d8c0a68b3b00ca 0x16c41fc878f0da6 0x161431a878d1272 0x6862928b82833f))))))) (q (q (q (q (w 0xfe42d88a29033d 0x6843c786d316c6 0x161431a878d1272 0x22fc40a819f836a) (w 0x1f5c0c288c71116 0x12c46188bb0332 0xe9c48a4185803e 0xa8c25c8815024e)) (q (w 0x1f5c0c282ef0cba 0x7c46185850332 0x2a443b804b1176 0xf2475b404b8096) (w 0x16d462286fc8153 0xa4445c4185877a 0x105426c41998fea 0x4b4238800304b3))) (q (q (w 0x1b14003804908ee 0x24e43c2892b0e52 0x147c20a40498f1a 0xc07582d709b2) (w 0x692001c7851256 0x1b8c024869f008e 0x1e3449c81850f1e 0x81a023c101000e)) (q (w 0x40437f80470002 0x82c46440018dda 0x11dc12c404791a6 0x411281e505fa) (w 0x1e14495878f0dee 0x1c0c2800302f6 0x24e41de89710e52 0x2f6c1bc86350f1a)))) (w 0x1bfc36b801f0376 0x608083b70772 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19366246031293389032559746430849248445745569456152),(2,207993875794555024665588318212),(3,548888),(4,5132063709946599239242583434846233),(7,204),(9,887303695665373225),(10,1153054009718054952),(11,869295895099056180),(13,3579051189256885346329),(14,34155733401252737667211269),(15,14228070440),(16,1531270604227944453),(17,9887797135016103903245),(19,34155733401262084791279648),(20,2084433416142897909742993993735723683268844546134770901001),(21,614076595801589187452196003871),(23,747688257047805992),(25,66800826099900788803485832),(26,584376010969011970168548925481),(27,20771641885507840472476410611734143001),(28,7140101458947501073167453675315225),(30,1085484621942390824),(31,139101174431917),(34,8194393093405153348624284020711456),(35,1085471972123263072),(37,16107864185),(38,7674638256168252833927),(41,118761551110279),(42,11678179471),(45,9445818459706277462200),(46,109414159106183),(47,1085495066699866164),(48,131954348261448),(55,6896752157180290783000830541111301),(59,16980434984),(61,79723788034088),(62,84121834545192),(63,139103724740809),(64,110510113611816),(65,126448199696417),(66,79723788017704),(67,65289410539424877699211360),(68,84122438541352),(69,15503401000),(70,110510113595432),(71,84122371432488),(73,110510650499112),(74,110511187370024),(75,16174981321),(76,1139543212379766984),(77,7379382251952721133609),(78,9664208929),(79,89464975092337560468635655),(81,132503634845736),(82,106115288473640),(83,846774597017706548),(84,1153027619291340945),(89,479164097896708586432537708442763116404761),(90,139101174431904),(94,972863837617946648),(96,239480565289124992250537900675732023005589644343713812),(98,1878069770600489020),(99,129757943185621),(100,2040039),(101,164714279970289145548658712388655036702740),(102,7674566190327542120582),(105,1139543209829400736),(109,954848893110493205),(110,119998431797099967476572166),(111,10201079841),(112,10335977619),(114,17613609744133712665672854680073576454),(116,72845455256526777952116878),(118,164714279341457695250605259276708781203481),(120,137455128289455),(122,4612100396326914007069),(126,16980508909),(127,136903425425432),(128,107),(129,8120959028),(130,101165338615860),(132,86321663205428),(134,117107988783156),(136,86321931657268),(138,10268082216),(140,117108257234996),(141,86321663090740),(142,990909029768470661),(143,8052809881137044388154088483864581),(144,117107988668468),(145,140754267521196),(146,864774697848930337),(151,132506654548008),(152,1445724205567451165),(153,84122774061188),(154,7969822190145161461892),(155,972894630453649543),(160,3925075450783679209713823856126917268625047558),(161,6653175107994170643950093755162645),(163,38385677627100455827540218719647268880),(165,801735851965055028),(168,869261256052768820),(169,138548733771828),(170,34155733486841473699938324),(171,5192923328738741700998736051929141),(172,4103507276490550193379988303330092996650025004),(173,58337681405931762861875240),(174,1085498365033365657),(175,8486403082352822657064),(180,534854479060301236948175683624),(183,972894631258988692),(187,500937685973619975604895847774168260550697),(188,113954688291375992583708725),(190,9335137989766125912128),(191,954816452954169377),(194,1002837821204430749560088313888),(197,619027450555939875047811031189),(200,467994533489602041545992814728),(203,972894631258988697),(204,1085477469681156124),(205,5111711971772292256281481385705525),(207,20771641885507841357924629749487099929),(208,12987070839973862809632),(211,10323037385188706937245921688963361465001276784660),(219,10133970977),(222,76168082704487956588535861),(224,11806479192864413949969),(225,85771571437601),(227,8560118003803140194344),(238,186922681524277),(239,12544200348021551439909),(244,89464975227459293654884359),(245,1315079681447600132),(246,139104327467048),(247,139103724642344),(248,11611185192),(249,90718635196456),(250,11073388584),(251,11074052136),(252,11611185204),(253,111225787599515054718165033),(254,11074052148),(255,774709854475821097),(257,2150190453584585897409895756611588),(258,5608355196091532648513),(260,11745419304),(261,139104396042430),(262,11208286248),(263,15503515688),(264,124258908225708),(265,114861382656086962585641004),(266,119988322751631005075972100),(268,1035923583015108649),(269,7464738912279246670979978561396753),(272,114852565035850290759737397),(273,14765695177),(277,12953575476),(278,13909408034862441865241),(279,1117025213503996024),(280,118760209096857),(281,14295834777),(282,8117526769666905841796),(283,132506654875688),(284,1080974423836852377),(285,959367885968531592),(286,9445872513899807907892),(287,6789194543930004275240),(288,8560118009300832780328),(289,7084346957107567919145),(290,139103053717639),(291,164714279970289145548658712392503998537753),(292,8560118009300698333224),(293,136903492935732),(294,138553297871004),(295,16711876801),(296,174826644299806),(297,139104932995285),(298,3910998008641085620268),(301,65289853441461269392728214),(302,131951194325124),(303,11806353092076256960529),(304,12483674284),(306,101165137297460),(308,1585320401323024457),(309,114859759342582636816474144),(311,9335169504516076871800),(312,1878069770264682541),(314,76171218835661060907958325),(316,2109610781212800345787967090106385),(317,419245490041708581165140276767419340677126),(319,57733181584610906826932264),(322,9187347846801881563281),(326,1711506409751666741),(328,16980517021),(330,12751937588),(331,140754199969943),(332,9298194951023394496617),(337,12953526324),(338,1697974170996711456),(339,72239811696543703319511174),(340,8781505959783715446919),(343,14610298719827592028177),(345,6490995067490967778500007690502168),(348,1387177408666705956),(350,6653432572926306143529196893814833),(354,1134990677303369761),(358,97318524297256),(359,9150490370406970490920),(360,846777896961876020),(361,1116958684795379737),(362,132503634845841),(363,1531274456545533971),(364,97318390079528),(365,132503030833192),(367,106115556081704),(369,106114751537192),(370,132504104607784),(372,9798992004),(373,860271100101074968),(374,67798335410198960808242130852264820780),(375,1466420),(376,842263300809064500),(377,828752501658509364),(380,14647043593583743614985),(381,626470506440621233880773656629),(385,127006546272296),(388,959348643239198744),(389,8560307171478016008233),(390,139104395796532),(391,132499473637472),(392,828760198978109492),(393,846774597487591476),(394,12616892456),(395,106115557081140),(397,1121515068565553305),(398,7859218300090709098629),(399,1085486271211053192),(404,101166613708840),(407,111225344855152483705151561),(408,12415565864),(409,12416393268),(410,16711622708),(411,12953526312),(414,12416393256),(415,16711622696),(416,136903694631065),(417,106115287646248),(418,119988581118641326698717193),(419,37782510945682611908288544),(420,1445708812874547232),(421,16107364484),(422,1135023664799686749),(423,136902151184424),(424,479136350120297424656264737148861141057568),(426,7416487420279018143889),(429,972865490711019560),(430,29318849481633906582274068),(431,7084410015748688412725),(432,139101174472756),(433,72846340893926240267346056),(434,9298118361792853803060),(435,124258908332187),(436,16711753881),(437,153825243599987664419887988331581316194313),(440,29319845655349634978226196),(441,15089999660526313381934),(446,11806208965891655467037),(449,11363433064927097757716),(452,14020088508101261893661),(454,136905372401704),(455,106115557081245),(456,16980517101),(457,693321382779867144933582512148),(458,139100905914420),(460,16980516916),(462,11363577191111498047513),(464,9335137999664952705213),(468,12987016787981905813536),(470,7084401006900166230069),(471,4612122911576070422557),(473,140754468864213),(477,1085493962355818524),(478,1585320401255964704),(479,762643910466486807086622056501),(481,1932112966128934944),(482,12953575596),(483,1139543210366345404),(485,1153054004080484448),(487,1035929079231070249),(493,127006546477096),(499,136901949571124),(500,9335133491664392749213),(501,1153054008711315508),(502,563000535318700068),(503,3568500373273333219525938918252548645913354265),(504,1135024217307185224),(505,11806353092076257017881),(506,132504641609768),(508,1585329197751590944),(510,1153027619291398184),(511,136901613322264),(515,1040411787265081384),(516,99136086636484343516962823),(517,1135043459835043960),(520,99135754568062822179741766),(526,905276305216577557),(528,65289853184707706416005160),(533,118761551200389),(534,954875284611965060),(539,4665489059389050127770934213509265),(542,623994323171292798251346698293),(544,126457260597382),(546,139104932995112),(547,8523355134334606057536),(550,85768417058849),(551,136902620684435),(554,126457259958344),(555,1585335794820947993),(556,1589817402068475933),(557,1892404),(558,1589824000480419869),(561,8855477605655857217668),(565,563003285842657312),(566,15053020595190753755202),(567,9445818437715440820264),(571,193520556679200),(573,8855477601257207136409),(575,1085495067840979108),(578,1878051627853062169),(581,72542928667228739382395016),(584,279805582297348167637781389332),(585,139101979811892),(587,9298244507666893774972),(590,7379382258549992243241),(591,124825760303285868033548302),(596,64382863906313925882445969),(604,131954348425268),(609,29319845709414272392757277),(613,131955691167901),(614,139103053258836),(617,12953264180),(618,77380144821913824701685800),(621,132506654875825),(622,1040450275272499335),(623,89464347903039054343864345),(629,671110017394835484),(632,136903963353284),(633,8194885793540530675556662273974297),(635,126458065264724),(644,4612122914324513988633),(645,500916249433725888358710319855722331242540),(646,1441187618040832017),(647,19647332235236435579551764),(649,58488567378209362339718681320772436000),(661,229256563695693),(669,8458527444099114428100972563103797),(678,16980582452),(679,109959283499049),(686,1080973871396167761),(688,9298240004068273102981),(689,118761551274080),(691,19647258394216945212899348),(692,235299515310100),(693,118761551274117),(695,10367633169960086642720),(696,623988580921264139043494658184),(710,508960088569380881),(712,15638257704),(713,37782510914157413711216669),(715,132506789404712),(716,69521204580657704616788121),(717,1080981019094589574),(718,128108608430120),(721,16175145000),(723,16712015912),(724,15638011944),(725,37782510914135971355328529),(726,136904835670056),(727,132506789158952),(728,1585335794821455904),(729,29319845686885279139627028),(731,33853944744784538091667500),(732,1711473419906539573),(733,139104932995288),(734,4575283464424686731308),(735,37782510945678763281874961),(736,29319845655362830996938769),(739,901323111426985699059974897684),(740,1878069767647240212),(747,72845898136035275568423069),(749,6789203541231573303336),(750,8560262138234951360647),(752,20106723552424035064771149813984206852),(757,138546787024920),(760,131957436235950),(762,1085453832060633112),(763,959379434061930643),(764,1265562078530674713),(765,9298240003512342618217),(767,11745304628),(769,15385147560759206092853),(772,7969952817074544574516),(773,1261090910469521416),(775,14295834676),(776,136353737678968),(777,72846304000435343800713412),(778,139104395141184),(779,126454307168284),(780,16980345023),(781,117108525670452),(782,136903694680104),(783,72846267003333607820591128),(785,534854478027252012281263095840),(792,9297843628468399939605),(795,91269733990452),(802,1585320400047841297),(804,9445872508950931685533),(805,126035128763687424691183637),(809,36573843402994766131363865),(812,7969822190145430036612),(814,12953239604),(815,9445818439364976550033),(816,569498361864651289676554444853),(817,1878069770600284189),(820,116556286296088),(821,117111746961561),(826,7969952812676297056296),(838,1966284),(839,97867676196904),(840,69823436035537170170904640),(841,37783396443450692686323764),(842,104465953775656),(843,152458630924802334858062705820768063848457),(844,1787965337157812228),(845,563000535318700052),(846,1751958533056086060),(847,1823994134176776196),(848,1842008532686258180),(849,16711688232),(852,1135012671898640540),(853,3514653),(854,3547445),(858,37480722203628425615786028),(859,3318029),(860,563003284097843229),(861,3547409),(862,5192893603971444587754761239969844),(864,1387177409069359124),(867,2435105338364073656324),(868,11806425149670294986797),(870,3449113),(872,3514649),(873,3547417),(876,3416349),(877,27807507699133690547486740),(878,262470492037476332793191841836),(879,3547421),(880,8892375569911287709736),(882,4132561606655657492524),(883,6789194547777019895848),(884,3252517),(888,1135044010865295384),(889,3481897),(891,3547433),(892,14352044320389790793794),(893,1783483730447679532),(894,14942340130748496445506),(895,1819512527466643500),(896,1842030525603495980),(898,3568263527607189246879915393821370851401130001),(899,152464114477134587713712420648475194359824),(901,16711688345),(902,9150670545181612236920),(904,10921224683490514436137),(905,3219821),(907,307041168527758110209454997532),(909,10330361346456203501573),(915,3547457),(916,3252549),(917,1135024214354395208),(919,1134991228871409788),(920,120960776315090),(921,84122774044768),(922,229254349103124),(923,279803768724151291762180300820),(924,3481929),(925,3514697),(926,132504104149088),(928,14610298737421724516418),(931,239462751297638124488394233181945281392997454374289412),(932,1387177408666705940),(935,1085494517279801510),(938,972894630990553221),(939,7969952817074611683380),(944,11806353092076122742801),(947,3383655),(949,9445818439363097501849),(950,20771337609743357579739415999789916185),(952,74962108719762272894812280),(953,117108256800840),(955,1135044009858662472),(956,3481969),(957,382842804113686548),(958,7121289987050045800602),(959,70126220879280830393147545),(960,8486475168537317130374),(961,477901681245503284826841784469),(963,65289853400911829846237224),(964,19647332235236435579535368),(968,1153054009516957872),(969,1134992872366907445),(970,131956831363184),(971,16644669560),(972,1878109354898235477),(973,10330559516384881221654),(974,136903760969800),(975,11543978036),(976,16175128777),(980,4612194975767178092576),(981,8892199941621991964832),(984,96718677692073663508422681),(985,1116976830361927800),(986,1878069770600488980),(991,2398355985198288732180),(997,1117019159009239113),(998,12952436776),(1000,9150490359409638965264),(1001,12987016787981905420305),(1007,66496823744054706822062213),(1013,85772108046369),(1014,72845344589564887233036424),(1016,8052809881137044388154088483897365),(1022,37783101241484723941089312),(1027,127007888285736),(1028,4362502177),(1029,103366442385460),(1037,9445858998153123594415),(1042,990910679572783251),(1044,104465551376519),(1045,277318820447446740839849852944),(1046,4464580475937247166496),(1047,106115556941876),(1048,1153060606586691772),(1050,9335178530960543432861),(1051,5054952868928081305620),(1052,139103389237426),(1053,1139547611030077614),(1054,954848892909838389),(1055,116556286443604),(1056,76472417349464373013454869),(1057,139104395690077),(1059,141303955112000),(1061,8892253987565024190600),(1062,1878069768452743188),(1063,96723548317088701649068064),(1064,32040297616812779986280454),(1065,972894630990053440),(1066,1035945020404605024),(1067,7969952807730172543108),(1068,136903694819521),(1069,16711909589),(1070,9335174030109628235964),(1071,139104932987093),(1073,7969952819276588228761),(1074,140754199969832),(1075,120960574529669),(1077,7969952822025635733657),(1079,8052809879020944493906429049200644),(1081,279803768724151304956923813910),(1087,139102986444957),(1092,959377234904457363),(1094,101165002293288),(1096,127558852821127),(1098,140754200363060),(1099,11806353092076257116189),(1100,869295895099048086),(1102,8892371076208808493096),(1104,2398346974700163596320),(1106,1116972980930379896),(1108,106389641527147772022104089),(1113,10920940892388331790341),(1126,11363487112520941248532),(1131,16175128774),(1136,1564844),(1138,14610330271413866733609),(1144,3579082728199984250900),(1145,2892057),(1146,154487894016032),(1149,3416445),(1151,104465551376537),(1152,1153060609606951132),(1153,8117288054694178078860),(1154,1873566170973118496),(1157,1639371844329447468),(1158,1387177408263856153),(1159,139104932954332),(1160,77380587593332631518183569),(1161,101166815035444),(1162,828760197904244788),(1163,70124671235668553455927336),(1165,141303955292224),(1166,139104932823228),(1167,61579497046080),(1168,12953116712),(1171,117111746961556),(1172,141295566651456),(1173,3416405),(1174,436895896656142365),(1175,101709120864280),(1176,36573843402994766265679903),(1177,1135039610201538681),(1178,139101174267956),(1179,9445818439362627551273),(1180,3514721),(1181,2892097),(1182,990909029164490804),(1183,2535558721303479567159450793091080),(1184,2398355985748044546068),(1185,15436030048),(1186,9445602263833278537780),(1187,138546787590196),(1188,76171219002310186616430697),(1189,139102516781257),(1190,1927576378803617824),(1193,101166680875060),(1194,9297848144166682435708),(1196,828760198508224564),(1197,15089914069593136472110),(1198,13577884612119143186529),(1199,1153060608666992819),(1200,12544348980005004877844),(1201,110514274451588),(1202,120960574529689),(1203,104465953898643),(1204,117111478329396),(1205,1441256888481480736),(1206,1022438075987951764),(1207,106115221569702),(1208,14610298723676822274079),(1209,279803768724151286813908172808),(1210,9060122664),(1211,2292174755704676234238833057022001),(1213,3416373),(1214,29231426697018210614844962595620083348572123422745),(1215,2213847997219260760072),(1217,563000536660877341),(1218,7969952819276588228755),(1223,120960574496820),(1225,101166211055668),(1230,12953116724),(1231,116010826121366),(1233,126457260597391),(1234,703187724824897537175839735820),(1235,563000534983155732),(1236,563003283292266516),(1237,563003283292266521),(1238,10268745780),(1239,4612100382582011887636),(1240,186926976696405),(1242,7969952819276588228756),(1244,34154552751087973879250964),(1245,7416311777694326096017),(1247,11806208974137992667153),(1248,138553901154425),(1249,8892402627796425637969),(1250,279803768724182830155590606880),(1252,139104395894989),(1254,1157562007659642944),(1256,2150128559605231334346751075393563),(1258,871608923411475771952847912968),(1259,563003283292282909),(1261,864795044049289269),(1262,684599925623136277),(1263,563003283292323869),(1266,1139529467276443853),(1267,83569393803297),(1269,14905446628855839596585),(1271,3449161),(1272,2892105),(1273,257520848017045989606123896840),(1275,983009019136208714960300400665),(1279,262470492258846274375257702404),(1283,1116976830160502836),(1285,229256563753020),(1286,37783101264017566357487648),(1287,4612122918174146920480),(1289,584376011005927966967048994868),(1290,5756068781163868618805),(1291,972894630654926900),(1293,12987070831176427577376),(1296,1697903792789823493),(1297,8560226109437932413073),(1298,2150158270771006118234128973406212),(1299,702645114753835061),(1300,2150158270771006118226982751887364),(1301,959367887646138420),(1302,131956228137117),(1303,68725181423645),(1304,3579082717203660242976),(1305,89467041307831544928583705),(1307,12987016787981905764384),(1308,132506722296001),(1309,563003285909766176),(1311,119311306784792),(1317,279808000370424893023302664236),(1321,16175128742),(1322,65289853509024612403937415),(1323,562996686692261913),(1324,4612100396326712680473),(1325,136354274615416),(1326,5030582340612753309935096401281144),(1327,544758907139062834766384636038),(1328,131948912115776),(1329,208919893876828),(1335,99136086609449551411879961),(1338,136903760969752),(1340,34156213156237183216386080),(1341,279807093712985204193264795680),(1342,141303955292272),(1344,18135842811238431282331656),(1345,7822320286348798533641),(1347,257515709381291294091886379016),(1348,71333560125763489279221905),(1349,279803768023161519357078741012),(1352,3394583733124747919368),(1355,29319845686869884097691656),(1364,176480005619772),(1365,4612100385331260817440),(1366,154487558414356),(1368,4612172460519162552345),(1371,140754468847806),(1372,7084252354570109820981),(1376,77682670870709529645228064),(1377,229252201357332),(1380,2213847997219260776468),(1387,11806208975238309601309),(1390,9445818464106941358256),(1391,1368207),(1392,279796513545776008663348224020),(1393,89464347903039054343880729),(1397,9445602263833815285905),(1399,127558852591782),(1404,136349576364152),(1407,126457260597415),(1408,109413756452999),(1409,15571148975),(1414,7969822190145161576581),(1418,1035937873579024425),(1419,99136086640987943144554504),(1421,9445818460806795862192),(1424,1044959369370869893),(1425,29319402933491865948987414),(1429,138004548583588),(1437,4464580457792821968916),(1443,6494006103054195196039),(1444,140754200436920),(1445,27808430126420914249924633),(1447,1878069769794920477),(1448,140754200207544),(1454,1080973869852729385),(1455,123314603042287727034376258),(1457,10330415394599735599109),(1458,11806425149670160670752),(1460,127007687516313),(1461,9150454357554480742416),(1462,111225344864159682557190192),(1466,436899747094331412),(1476,10330505466592283009046),(1477,896302094599389212),(1478,869283249304879120),(1484,186923151433795),(1486,4462657506695753403924265016958984),(1488,1585335794821242909),(1489,138548599619708),(1491,77380144655278989489971345),(1493,1711436584052072507),(1494,4464580457792821952520),(1495,14295834772),(1498,9887819639268466335748),(1503,120960574849172),(1507,11806479192865621934111),(1508,99135754568056224505602065),(1510,1062180362136924143384868921369),(1511,127007888842902),(1513,851249055560073248),(1515,1085495069048881318),(1517,4464580475937112850464),(1518,11806208967541325561887),(1519,9298131907781208539284),(1520,139104395952316),(1521,13691855047),(1523,126456723087424),(1524,563016480854868028),(1528,4612100385331193577503),(1529,118761350307975),(1531,9335011874130735890456),(1532,9445872508951737270448),(1533,1139547059998924920),(1535,257515709381282286892631638024),(1536,139104395731133),(1537,11678146703),(1538,1117025212766429304),(1539,1153060609002537147),(1543,136903963353236),(1544,176478126571552),(1546,16712081601),(1547,193528878342176),(1548,1585335794821406752),(1549,1153060608667254963),(1552,3579028655863706583048),(1556,8276094662233603991440655213150240),(1557,954848886466486293),(1559,279807698175895011507852148768),(1560,16175128615),(1567,2150158270771006149771421596925961),(1568,16712081624),(1570,1585320400450560032),(1571,116011430297753),(1574,1711436585125814325),(1576,1585329197751697481),(1579,1585320400047513617),(1580,1585320400853147677),(1581,563003283292291101),(1582,544997683828957216),(1583,4612122914324044054557),(1585,563003285439774740),(1589,34156139369260889183625233),(1590,1035945025706598534),(1600,1585320400517603359),(1602,16712081592),(1606,118761551610006),(1610,12349390995),(1612,9445818464107209556049),(1614,1387155418836803613),(1616,139102516682909),(1618,309519165997544756919495245870),(1619,12987070831176964382751),(1620,136904768561336),(1621,16711753912),(1625,118761551609991),(1626,114859759342597481028755488),(1628,990910679573217413),(1629,16712081561),(1630,140754200232137),(1632,8117540287063193264261),(1638,37783396443433098956505117),(1639,990909029500002437),(1644,9335178530960543547549),(1649,972894631594926228),(1653,139104060407996),(1655,1139543212446990500),(1656,8782540869556344792471200375939080),(1657,1085494518957547718),(1658,10330505479785952755729),(1659,4612122914324849532953),(1660,1878069770600489028),(1661,206716307120201),(1662,1387144422915022868),(1663,139102516387993),(1664,16175128769),(1670,111225344864159680946511889),(1672,89464975092337560468619289),(1673,111225344864159681416273961),(1675,1121517267789783193),(1677,72845344589573134576918664),(1678,534850246823776878918754173062),(1679,1080990367828877417),(1683,16980517084),(1685,4464621025926817783839),(1688,141299593560214),(1691,106390084321065883868069917),(1692,1585320400047562769),(1696,139104932790456),(1699,131957436235919),(1705,1387177408263987241),(1706,1531292599292960788),(1707,12986944727637813362705),(1708,3568289390562598732611920067987327424508715033),(1711,13577880060690827116624),(1714,2150098845719447346883892655210500),(1716,972894631259168916),(1718,139104395731121),(1722,12987016787981436035104),(1723,16980517052),(1725,1130524467044843668),(1729,3579082717203525926944),(1730,16980492481),(1731,99135754595081671299113028),(1732,3394583751268568899604),(1733,14905446628856040955950),(1738,237502900961340),(1739,140754200436949),(1742,1000352269719158943043914375200),(1746,99135754491495030840434713),(1747,120960574455941),(1754,17614096554156082120668584884350394414),(1757,17614096554156082120668585983056642079),(1758,707149264137011296),(1760,1080990367828746281),(1761,16712081609),(1763,1139548159443574941),(1769,12819341489),(1774,12986944727637813633041),(1777,1824032070549258244),(1780,132504910110884),(1781,9445872497955278651548),(1783,896317492863058052),(1786,2150098845719631791801134525636612),(1788,132506655039693),(1791,11806425149670160703520),(1795,10330613552982870097937),(1796,131957436235943),(1800,8117540287063797244057),(1801,139103724642493),(1802,29319845686869884097708052),(1810,10330505479785952739345),(1811,3579082728198977560596),(1814,9445872508401847091374),(1815,1873533183275270192),(1816,1153060609606656157),(1817,10330361346455935041543),(1818,29319402933505060692500500),(1822,1000352269977598010409617891360),(1826,10330469431197724491796),(1828,279803768724182830155724750865),(1830,8486204891529061244949),(1834,124807321944214),(1843,8117526774611486638104),(1845,34155733401248888772567060),(1847,4464440851152645595156),(1851,1139534964834541732),(1852,127007888842789),(1854,15975119076206586167301),(1856,206716306792489),(1861,96725429056282854917668884),(1862,1745093),(1863,36573843402994766265679897),(1864,14647012049144898576388),(1866,17281931537025513845581263512430354440),(1867,14352044306644888551455),(1868,959350843269759072),(1873,9150485859658302169097),(1880,2150158270771006118245676664365097),(1881,1002763471934451529142858489922),(1893,1139527816665350172),(1897,8855473069064907989020),(1898,8486403099393105141824),(1902,8486403077402872586264),(1909,1157564208629350464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613582 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c58a820b1171 0x2372001c01f0b12 0x18bc0258e4d0522 0x24b43d083ba8093) (w 0x11c0008003025b 0x61da804b0c5e 0x24e45ed8c590715 0x18d41e5878d0376)) (q (w 0xc34001417b8096 0x17ac33f817b034b 0x3a5c38a80010096 0x61db8101076a) (w 0x5ee18781bb17b5 0x15fc02381bb1141 0x12c1bb81e302f6 0xdb4421417b803e))) (q (q (w 0x6ec49c8bdb0a82 0x19fc31a83cb0f1a 0x5ec2f581a50096 0x61da804b0002) (w 0x91c3c2892b03b9 0x7c025830f0c6a 0xc096804682f7 0x404025817b0afe)) (q (w 0x148c5cc4047803e 0x4fc1f78717111e 0xf943c2892b0da6 0x4b60d9878f0e4e) (w 0xbbc19680a71745 0x8941008d77100a 0xdb4096837d04da 0x1e3c39386f707ca)))) (q (q (q (w 0x7c080804b0c6a 0x2372053c0470366 0x15fc001830d0f42 0x402380a7025b) (w 0x12c00f83b70772 0xa443f34001876a 0x7145ed40479046 0x2062053c379061e)) (q (w 0x7c2bf80030f42 0x29c023417b8096 0x41da804b02f6 0xdb46f58be0834b) (w 0x7140c1867f1b06 0x205c02385eb0a46 0x35dc4a341838096 0x4b4025865306da))) (q (q (w 0x40d28183102e 0x61da804b003e 0xc3d0861511b9 0x4b6025801f0afe) (w 0x22120c1c6150095 0x12c0c181a59266 0x22b2000c0010307 0x1040f48dbd1376)) (q (w 0x22b4618809e83d3 0x7a46de88c91376 0x4e46a9827b0082 0x6ec06f809d0ff2) (w 0x24ac1f281dd0352 0x1e1439386f70d5a 0x28bc02586350f1e 0x404000837b003e))))) (q (q (q (q (w 0x6ec2908aaa83d3 0x1e84456420786f6 0x15fc2c488c904b3 0x7c103804b03d2) (w 0x14845f441e98002 0xdec555420786f6 0x2744dd881284cf 0x16240db87c70352)) (q (w 0x38c67b81e9040e 0x1484133837b134e 0x7a440b8001003e 0x1e3449c8ca6813b) (w 0xa543ed41b78c6a 0x7a600f845b0afe 0x27dc3698765194d 0x224c555837f12e2))) (q (q (w 0x6dc2bf81e908b6 0x148400f83b50376 0x27434941b78202 0x116c40c42078002) (w 0x7c0db82070afe 0x2740818001013a 0x136c53183fa813b 0x1a1c0e8876a8207)) (q (w 0x6de43d87db0ff6 0x3552062c0c50f09 0x954149822505fa 0x1bdc062838506ea) (w 0x18d43c2892b0f1e 0x28e43d0887483a3 0x3dc0da8c62840f 0x15fc2c48207036e)))) (q (q (q (w 0x7c51781d10aea 0x2f4a0e8c1010096 0x6d460c42558352 0x1af412a83ea84cf) (w 0x1a1c151899d12de 0x1f3a12ac2ef0096 0x24e41338255052a 0x99e29086350f1a)) (q (w 0x16240a8820710f5 0x74413385750afe 0xed402585f3003e 0x6dc680880c83a3) (w 0x3dc1c285c684e7 0x18bc13985091562 0x17cc31a87851256 0x1c6438985210096))) (q (q (w 0x28bc04e81d104a2 0x81c40c42518002 0x9442ba857f0b12 0x2740e8804b003e) (w 0x116c5f341d18002 0x744139c25504a3 0x4290809d076a 0x74639e88788003)) (q (w 0x6025809d0002 0x195a04ec47d0dc9 0x148447d8cf91216 0xa1e0dd80468503) (w 0x12c18783e3038a 0xa761bd88088517 0x1c9c1f183dd0516 0xa2e00086350f1e)))))) (q (q (q (q (q (w 0xb1e317822d036d 0x294c3508201013d 0x51c037826905da 0x6e4250862f10f6) (w 0xb5c2a0853d0352 0x24ac47d89390f9e 0x1e143c6822d0dee 0x99c51786350f1e)) (q (w 0x21e4438880d0a42 0x40402585f3003e 0x3c23a828b0306 0x28bc163804a80df) (w 0x6a4081809f8c6a 0x1e3447d89390a82 0x12c34386350f0a 0x1cf429082550a42))) (q (q (w 0x12c145818300de 0xdb46bb804a80df 0x18d43c7872707ba 0xf8c0dd88230002) (w 0x431a878f0e4e 0x2212081c04b061e 0x12c30a81478792 0xf72081c06f0206)) (q (w 0x1e3c39383e3053a 0x77c112422d8c6a 0x2f9c52980c50402 0x1e3c37b85210096) (w 0x7c31a87851256 0xf2412840c58792 0x8b40e880c503bf 0x1bc000804b0206)))) (q (q (q (w 0x60c290827080df 0x12a062c6350f0a 0x1484139410383a2 0xa2c0818183018a) (w 0x40c06281df00de 0x38ba037c28b00de 0x2502062c60306f6 0x1240dd8d7706da)) (q (w 0x12c062817b11ba 0x1bc2bf88c90002 0xf0c3924049803e 0xe6404183f311ba) (w 0x12c000804903d2 0x7c037857f1192 0x12c3d080028093 0x40e062845a8007))) (q (q (w 0x4024800304b2 0x12c00f806f0b12 0x12606283be8007 0xc3402f879911b9) (w 0xf8c38f897b0092 0x2c5446488190376 0x15fc2ba80010096 0x22e2024c01f00de)) (q (w 0x12c02fc7a10132 0x40c062c01f0b12 0xc470804904b2 0x1bc2c480010096) (w 0x16ac3dd4001803e 0x3dc284836d174e 0x4b451787fb036e 0x21ec34383c902a2))))) (q (q (q (q (w 0x12c2f9891f040e 0x7c2c4857f0aea 0x603780010007 0x1bfa024cc171a4d) (w 0x119a037c3b7030a 0x130409c85051a3a 0x6642fa85a10122 0x9ec03789f70082)) (q (w 0x20143e1804712e2 0x4041eb83d30092 0x1b4c15b82ad0582 0x32740ee878d1272) (w 0x1e3c35687851256 0xa442268048808f 0x4040c280448093 0x24ac0ee878d1272))) (q (q (w 0x11600f86350f0a 0x40e09c83551445 0x24e418780491381 0x12602586350f1a) (w 0x88467c8bab0139 0x17cc4a188fb0a42 0x18d43c282b7055a 0x7c000804b0092)) (q (w 0x1241cc89c08093 0xf642a0409d8096 0x2eac34e87690502 0x1bea096c8fb0a42) (w 0x1f6440b8bc713ee 0x1e3c3698727052a 0x1e3449c812d111e 0xab415b86350f0a)))) (q (q (q (w 0x400f804b0be6 0xdb454441518106 0x20b42e881f90ff2 0x5441da88e1199a) (w 0x27409687b90106 0x1e143c689390092 0xb0415682b70c6a 0xaac02585f3003e)) (q (w 0x1952024c1010002 0x9545f3409d86ea 0x1240c18521013e 0x1240c1809f03be) (w 0x126025804903a2 0x1fea04fc67f17f1 0x40e51786610206 0x14ac5d586e50ca1))) (q (q (w 0x1d6c2a0412d91f6 0x20e041890482a3 0x20a096c5210259 0x27c46e812d0206) (w 0xab415b87bb0982 0x2c5400188c90582 0x7c02485750afe 0x4155804b0be6)) (q (w 0x11c14380448093 0x12c02f845b193a 0x1e3c35680490002 0x60c187801f0c6a) (w 0x270c00740458096 0x162c3c689390a7a 0xaac02485e90a42 0x11431a804b0002))))))) (q (q (q (q (q (q (w 0x1a415c8d64808f 0x3ac3258451043a 0x10bc1bd8a21109a 0x223c46b845b04b2) (w 0x156c2f9891f1196 0x1cec3c786ad0f0a 0x18d402280010f1a 0x7c02380490096)) (q (w 0x1140628048808b 0x116c29083ec808f 0x4022821f0092 0x1140018047003e) (w 0x124022858904b2 0x13dc000c04b003e 0x320416a8c988007 0x97c2ea88150f6e))) (q (q (w 0xed41e6867911c2 0x144a022c20b0cfe 0x1e844554047876e 0x9ac41683b90a26) (w 0x22fc40a81bb178e 0x23ec02580031116 0xdec3c689390f0a 0x18d43c787271176)) (q (w 0x24e402288c70002 0xc3c787270f1a 0x7c45d86350096 0x116001845b0002) (w 0x162445587a10095 0x7c022857f117a 0x286c51440458002 0x1e3c3698b89188a)))) (q (q (q (w 0x1e3449c81b50b62 0x57410b89368093 0x11443b8687003e 0x12c00185e90002) (w 0x1d473e804880bf 0x22ac024c1b50f1e 0x165446388150c6a 0x28e46c2845b0aea)) (q (w 0x222c45f805f0fae 0x22ec00f804510ee 0x12c00185e90002 0x24dc6238bf28003) (w 0x1a5a001c6870792 0x21412e401f80e2 0x252c346404580f6 0x2f1c2d8897c80bf))) (q (q (w 0x974040846080e3 0x285c516824d12c6 0x13f4264896909c2 0x1662040c68d0832) (w 0x1f52041c501067a 0x39da04fc7e1040a 0x20b4314879303e2 0xed46f781130352)) (q (w 0x14c194816b02da 0x454008800b1966 0x140419e81390106 0x31668f800118da) (w 0x1a3204fc68d013e 0x27c3ec40c5818a 0x317422a409f818a 0x22e2062c7950396))))) (q (q (q (q (w 0x129c443881300e2 0x72c2a2847718ba 0x27e062809e80e3 0x250a081c1290e8d) (w 0x258a04fcbe7013e 0x25418e84fb0476 0x13f4264833d0272 0x4b66608234822b)) (q (w 0x28ec3e2815d8a2a 0x1f9406f837b18b6 0x5b627e87cf0fb2 0x26ac27d862f1715) (w 0x297c0a481bd024e 0x150428a84e901c6 0x1e3c3c686d31272 0x13f45f984430c6a))) (q (q (w 0x5ee08a84190992 0x26ac1118a2d1da5 0x37c0bd41838bf6 0x5743f7417b822a) (w 0x221409289ab0a82 0x18d43c6893902f6 0x4540b684fd0306 0x17c040868d0832)) (q (w 0x2064a18001013e 0x27e3c689391741 0xd2c17783310bb5 0xb7c16884b882bb) (w 0x31a0b6c34305de 0x35ea0bdc68d0bb2 0x34ac3e34199884e 0x6de3ec87cf0fc2)))) (q (q (q (w 0x264c174812102b9 0x83c1988975192a 0x258c4c28be282bb 0xff20e8c4fd0eaa) (w 0x7cc5d141dd8d0e 0xbbc1b282650622 0x33a0efc9750662 0x6dc3ea41e9810a)) (q (w 0x166c5168bbe83e7 0x3a447198698840b 0x25c407980e70da6 0x3a3c065878f056e) (w 0x32e0e586350ca6 0x27e3e7809f0f89 0x2f6c1f183b906e5 0x311423686fd13d6))) (q (q (w 0x1c9c2c485b1178e 0x1e3449c8a1b0f1e 0xfe46ac42079d02 0x6862d882c30342) (w 0xeca105c1af17ed 0x87e4e4821d8d02 0x4e4041820f0655 0x1dc0404083867a)) (q (w 0x3c00089c9043a 0x1e4c0898d688443 0xa6457f89310d1e 0x20c09784fb076a) (w 0x426485010272 0x6ec62e88ed001e 0x110c11088d31046 0x8d67468bbe845b)))))) (q (q (q (q (q (w 0x2094203425181c6 0x2f5c276843f0ad6 0x14c44e08597041e 0x3174476822d037a) (w 0x208c00780010376 0x27020dec22111a6 0xb1462e88ed046e 0x6f444281470106)) (q (w 0x110c000822111a6 0x44e481ec828f 0x40a381df001e 0x96c2b58132828f) (w 0x325423141338a02 0xcf409c820f0f0e 0x13240f980810a02 0x82464a41bd8002))) (q (q (w 0x2bc0ad8903071e 0x28b42cd823483bf 0x40de892103db 0x275c3e241f38886) (w 0xf2404187c703e6 0x51c2218001037a 0x4dc1818c6c83e7 0x1f640de82218a02)) (q (w 0x7ce221800103e6 0x23ec49c826b0a25 0x1e341dc83b70e4e 0x18d4498878f0f0a) (w 0x7c4108422d86f6 0x2c0c2a48e8d0aaa 0x2202108c0010aea 0x6d462e889f045a)))) (q (q (q (w 0x2034038881e84ab 0x1e34393893904aa 0x20410886350f1e 0x51c32684430992) (w 0x1c600081f30202 0x462e81ed1001 0x166c0ef41ed9242 0x6d43f387a7145a)) (q (w 0xf240f681a90392 0x26ac03883371242 0x7cc0a3800f0002 0xd2c4b382e880e3) (w 0x81448687f883bf 0xf2435681df084e 0x21e43c783371242 0x205c467803719f6))) (q (q (w 0x3c00081f300e2 0x384201bc101028e 0x132434a82eb0a02 0x1c6000800f0a62) (w 0x7b62ba88911db9 0x7b40f9c0df0459 0x24bc17588290c52 0x110c1068071067a)) (q (w 0x7b60038101028e 0x3b7212ac12f18d9 0x1f3c0f982599bf2 0x40f681f384aa) (w 0x4040a38443001e 0x1fba0f6c007006e 0x1b8212dc22d18b6 0x42ba825900fa))))) (q (q (q (q (w 0xd6a12cc20d001e 0x27c0d4850100fa 0x412c863504b6 0xdc08081470886) (w 0x40f981ed000e 0x4040a38443001e 0x20b204fc007006e 0xed40388259089a)) (q (w 0xdec19e808304aa 0x404f880d0f8e 0x1c601b81470886 0x2f1c13583b91055) (w 0xdec116893117b6 0x1e1447d878f0e4e 0x173c06340838c6a 0x27e2ba800f0002))) (q (q (w 0x19c41e680a315b9 0x27c31488290cf2 0x27e106800f0aea 0x11ac14784a30e0d) (w 0x3a3c5ed826b0a8a 0x203c406837b01be 0x4040a3800f08ea 0x1c9c09f80370be6)) (q (w 0x315c3c288fb0f1e 0x1c431a878d1272 0x39c09581408147 0x5060da814f029a) (w 0x504036886f05f1 0x16c404188710e82 0x1b4c49c8c57188a 0x6d431a878f0f1a)))) (q (q (q (w 0x1c9413582128107 0x1da436586d111f6 0x311422586f90282 0x6d41bd846b0a8a) (w 0x31341dc86e483db 0x23ec3d88bc704d6 0x6d43b2875b0e4e 0x84e6fc889283e7)) (q (w 0x3b520f6c1f303d9 0x15f410981ed088e 0x110c00784750106 0x37e440c40838be6) (w 0x1c404180a30afa 0x4040a3800f0002 0x6a43114071806e 0xcf409c80bd02d2))) (q (q (w 0x426787d90a02 0x33d40798e908107 0x3a5c38182c91c4a 0x23ec1f2826b12e2) (w 0x1e141dc87270da6 0xdec31a882d0f1e 0x37e442a40a38366 0x205c43c80830146)) (q (w 0x3c0008071111e 0xdc2f98101028e 0x20e62d861e80e3 0xe3c04189ab0c2d) (w 0xfdc39e846f0352 0x8dc343825503ba 0xcdc49083c905ca 0x110c000803700e2)))))))) (q (q (q (q (q (q (q (w 0x4646714037828e 0x202038c4c90a02 0x401b808382ba 0x401b800f007a) (w 0x20e04180008147 0xf4051803702d9 0xde01b8001001e 0x138c40080e319f9)) (q (w 0x23b4440851519fe 0x1ab42648c5d0a82 0x18d43c689390f1e 0x428080370b12) (w 0x221467f87ee8147 0x11320a3c1bb035e 0x51c406882319fe 0x2202051c0010146))) (q (q (w 0x153c62e881f040e 0x18d43c5877912ba 0x1fba0a3c5890886 0x5760dd81af032e) (w 0x57440681970899 0x428080a3028e 0x3362051c037001e 0x191c420836d091e)) (q (w 0x207c44085e11002 0x31745b180ef11da 0x1b4c2a780011cde 0x1e2c3bc895d0f1e) (w 0x5762c484430c6a 0x5720b4c1cb0249 0x28c0db8169028e 0xdc00780010992)))) (q (q (q (w 0x23b429782348147 0x39bc62e814701c6 0x28c03881b702d2 0x28e01b800f0002) (w 0x462e821f11d9 0x25920a3c0a3001e 0x6bc402815d945a 0x6de007821f1046)) (q (w 0x6dc3f2820b0f8d 0x51e0518001028e 0x1f8428a89651001 0x462e854118b6) (w 0x162431a878d1272 0x20dbc147006e 0x1454398415d82ba 0x7b640084af0a7a))) (q (q (w 0x6bc2948c51103d 0x14040ae81ec83e7 0x6dc0f980010992 0x18d43c68939028e) (w 0xc020aec0370b12 0x1d2425781fb02b2 0x15cc3278d5e82b3 0x1f6c2a482170a76)) (q (w 0x38c2cd84ed02b2 0x1324746823509c2 0x1e3c35687850a9e 0x28b4221878b0ef2) (w 0x51c0db81f30f8a 0x1f84257853d0002 0x18d43c6893902ba 0x20020a3c0370b12))))) (q (q (q (q (w 0x317407788ed1942 0xb120aec0011cde 0x5740df81b51d96 0x6020aec13f0002) (w 0x14ec1b6819d06ce 0x42c0ac88190a92 0x12bc26482350286 0x28b45c6853d081e)) (q (w 0x12bc62e8b17015e 0x26ac40f87a70fce 0x1d462b815d0092 0x24e43bc895d028e) (w 0x1e343c586ad0e76 0x18d42a7878f0f0a 0x1624221800f0002 0x338a024c0a3006e))) (q (q (w 0x19744ce84ef0612 0x12a20a1c00f0992 0x1f140a3c61b105e 0x50c05141598f46) (w 0x31720aec0010092 0x8d20dbc8ed058a 0x39bc2a080e30a2a 0x1e3449c800103db)) (q (w 0xdc2c4815d0c6a 0x1f9c516893c83e7 0x6dc22b81f3036a 0x18d4746878d1272) (w 0x124038849302ba 0x162400780010146 0xab46dd4049806e 0x1c9c0538ad706fa)))) (q (q (q (w 0x692051c6350f1e 0x29e000800f1392 0x2594402851b0145 0x6ec2a08c450a2a) (w 0x1f9441188e7014e 0x3c02489c908ea 0x1e3449c80070002 0x28e01b85890c6a)) (q (w 0x150428a896504b5 0x23ec146878d1272 0xdc2c486350f0a 0x400780491392) (w 0xdec4f58bda82bb 0x20340ae87ce834b 0x1bf43b48179034a 0x17cc23a828d0df2))) (q (q (w 0x400780491392 0x128c3c288fb000e 0x24e42a085190a8a 0xdc2c486350f1a) (w 0xb9c054415d8146 0x140470887a50153 0x12c462d80010992 0x24e42a085150a8a)) (q (w 0xdc2c486350f1a 0x3c20bcc0490d0e 0x2fc04d849d0332 0x2bc068c0d1009a) (w 0x666173884b03a6 0x5740bc87c50f46 0x316c25084b10a2a 0x3c00085450a82)))))) (q (q (q (q (q (w 0x1e3449c80490886 0x28c01b85890c6a 0x95c60180e88147 0x14c4089819b1206) (w 0x1ebc3f784bf015e 0x3c69c81af0376 0x19ac22640e98352 0x3a600780e9101a)) (q (w 0x3a607480df0f9d 0x140443580a90385 0x1a1c00780010992 0x14c406840a98092) (w 0x12fc173884b015e 0x6bc3d187c501a3 0x3a405487c71a72 0x1e3449c80a30352))) (q (q (w 0xdc2c484430c6a 0x400780491392 0x1c10387ce8147 0x1f1c01b81430fba) (w 0x272405185eb00e2 0x2a6000800f0092 0x6e40d781590f9d 0x1f1c05481a901be)) (q (w 0x3c00080a300e2 0x1e9c06887e68147 0x6a40df81b502d2 0x315c0f6813f001e) (w 0x28c31a878d1272 0x162422180010092 0x33fc3fc4049806e 0x28e1bd837911a6)))) (q (q (q (w 0xc3c42680e319c5 0x21e40518b65119e 0x1c9c3c285010992 0x3c03886350f1e) (w 0x12401b85890002 0xcc4d184fa8147 0x754399869100f2 0x45c0898e99049a)) (q (w 0x86c67184e10f72 0x87c39e88cf1d1a 0x110c264863307a2 0x1cec3c786f70a02) (w 0x18d43c587790f1a 0xdc2c48001001e 0x2f43fc40338092 0xcc43c80a3035a))) (q (q (w 0x426787d90a02 0x1fe2019c049102e 0x39bc07180ef124e 0xdc019800f0002) (w 0x28cc5a340798092 0xdb40ce40a38402 0x20a417a83010302 0x166c08583c90146)) (q (w 0x3c057853101c6 0x14c439e8235119e 0x6c443c87f90f72 0x1e40d481b30356) (w 0x1bdc40b800f0002 0xcc31a878f0d5a 0x1e602480370b12 0x9b4149820310a1))))) (q (q (q (q (w 0x34441f188b306b2 0x16241618b6515c6 0x249c00740a39cde 0xe0407640a981c6) (w 0x233c18780a90ff2 0x4ac32e88790146 0x39bc0a6812701ae 0x205c44788cb0002)) (q (w 0x1bdc369872700ea 0x162401986350f1e 0xde03c8049006e 0x21e43fc81470f71) (w 0x6a40d981ab0362 0x205c0198079006e 0xce00780010092 0xde3f2894b0fa9))) (q (q (w 0x338c65c8107080d 0x132401b850109ba 0x1c0c5af82c88093 0x20b41dc8e970e02) (w 0x2f1c135870517b6 0x23ec3c7872706f6 0x1e3449c85b10f0a 0x13f443140798c6a)) (q (w 0x1e43f788750f9e 0x14540248c5b0b72 0x23ec49c85410a8a 0x20431a87850f1a) (w 0xcc00784750002 0x19ac0074049800e 0x2fcc52f40a38002 0x14c405187d5136a)))) (q (q (q (w 0xcc00780010992 0x10e41078aee8147 0x1242ba8081037a 0x204c11987c68093) (w 0x12601980010092 0x2a62d7809506c5 0x2a4097803308a9 0x2f6000800f0a02)) (q (w 0x2f4068c0970fa9 0x12601980010092 0xc7466784f90ae1 0xdc10f872a817b) (w 0x35e019800f0002 0xba2074c2210001 0x106404a823b017a 0x19d4052813301d2))) (q (q (w 0x193400780010a02 0x16a41268468814b 0x77c04684fd0446 0x13f4298812c817b) (w 0x2943ea80e98832 0x3c019804901ae 0xf2405e40ed8002 0xf44076892f1242)) (q (w 0x2943ea84190c9a 0x3c019804901ae 0x2a412a40a58002 0x3c00085010cea) (w 0x402480a501a2 0x279445c40498066 0xcc00784c90466 0x1fd2052c0010a02))))))) (q (q (q (q (q (q (w 0xcc007819718b6 0x2c52054c0010a02 0x2a405240bd9bf2 0x35e1bd8ab8814b) (w 0x292076c4390c25 0x1c7a052c0010466 0x28c15987c50cc6 0xdec3ea894b09fa)) (q (w 0x12405280370f9e 0x126000800f0066 0x124000803301a1 0xcc3954049814a) (w 0x40078049043e 0x12411980a88093 0x125c4a440498002 0x28e01980011172))) (q (q (w 0xd2c4ef87550f89 0x18bc3ed8bcf1cf2 0x1f5427e800f006e 0x25c00080330092) (w 0x401980490faa 0x12f40e88460806f 0x21ac3fa40498126 0xcc2648813035e)) (q (w 0x24e000800f0a02 0x59c055810705d1 0x118421d84f9019a 0x218c0e18091097a) (w 0x428080930832 0xba2049c1a9001e 0x13e6468461009e 0x12f40e885f70ad6)))) (q (q (q (w 0x10643d187c5014b 0x1f540dc81af09fa 0x401b80930f8e 0x295201bc033001e) (w 0x186c1848963049a 0x10646718a1709c2 0x1f5427e89691296 0x4264803700e2)) (q (w 0x31201bc033001e 0x1e445c89c900ee 0x18d43c689390a8a 0xdc000800f08ea) (w 0xcc45888871026 0x13241088d1e80e3 0x83c5eb40778002 0x1c42ba807708aa))) (q (q (w 0xba203cc03309da 0x1fd4298856b104a 0x272445c89ab013e 0x21d403c807100ee) (w 0xdc0008033001e 0x11a42d7808080e3 0x2eb40938063179e 0x128427480e31676)) (q (w 0x24e42a085450a2a 0x13f401b86350f1a 0x1e6000800f0832 0x121c2718a5f1429) (w 0x119422f85dd011a 0x13f42648439179e 0x25c0c1408d8832 0x1e4049c575011a))))) (q (q (q (q (w 0x3c00080711296 0x22d2038c037027e 0xdec16188b91392 0x221c00080cb048e) (w 0x2f45ae40799162 0x204c43a8079013f 0x401b8033001e 0x2a6152863480f3)) (q (w 0x2f6000807100f2 0x60c2a485610615 0x10644a584fd006e 0x25c2ba8001001e) (w 0x1c403c80bd018b 0x13406640718002 0x5040e980af00c6 0x22e44d585b10fea))) (q (q (w 0x15741fc82e3043e 0x204c038800f00c2 0x1b4c01988b1110e 0x24e42a284a10f1e) (w 0x18e00080370f1a 0xb9403cc5a31635 0x151425080630d0e 0x3c31a878d1272)) (q (w 0x1de03b806380e2 0x1eac314878312d9 0xe3c06381f1090e 0x173c23f80790fea) (w 0x2b744d585ed1d1a 0x272434382e50146 0x4031857500ee 0x1c401b8033001e)))) (q (q (q (w 0x24c00080a900c7 0x3c00080631296 0x22e2031c037027e 0x3c030819f043e) (w 0x221c409806300e2 0x401b80331162 0x63c078877c80c3 0x12643108629032a)) (q (w 0x173c11a85d7006a 0x1fd400780011d1a 0x128403080a71356 0x24e42a085450a2a) (w 0xdc01986350f1a 0x27c031807107a2 0xd6031800f0002 0xd406280010152))) (q (q (w 0x29201ac00100c6 0x1f9c3d384fd0832 0x6fc0e481b51026 0xd40414061801e) (w 0xcc000803700c2 0xdc030803502da 0x3c01e80330002 0x401b8061006a)) (q (w 0x129c45a403d8066 0x3a4445c87411392 0x2cec22b871b0a36 0x8d449e80e30fea) (w 0x24e42a085450a2a 0x18d43c7878d0da6 0x221c409800f08ea 0xd401e8e8d1162)))))) (q (q (q (q (q (w 0x4019803700c2 0x3c000803d013e 0x9344b1804e807b 0x338c2708a170c36) (w 0x13f44b4894b0832 0xdc0308035007a 0xcc00780010992 0x40198772806b)) (q (w 0x16740464037806a 0xcc07488ac807b 0x13e01a800f0002 0x1fe421080ef106d) (w 0xf404083d1009e 0x13f400780370fb2 0x40198035115a 0x12ec0768942807b))) (q (q (w 0xd4456841909fa 0x13e000800f0066 0x15d442a80870119 0x3c02788cf007a) (w 0xcc01a88ad09fa 0xdec429403d8002 0x13f45d780e31586 0x18d43c2894b11a6)) (q (w 0x3c0008033115a 0x37e4467404f806a 0x4027858510aa 0x1ee2027c035001e) (w 0x6ac0d887f90092 0x1f62024c41909fa 0x13c01e8049006e 0x22b440b800f0002)))) (q (q (q (w 0x182201bc033006a 0x22b427e80370eae 0xce0008033006a 0x1f8c01ac4ef1a81) (w 0x177c3cb40378272 0xca412b883b19d6 0x1266e38328807b 0xc6a01bc647006e)) (q (w 0x43c174820d133e 0x113c09c808902d6 0xcf43f1404f8a0e 0xde01b8061867e) (w 0x1bec6108345034d 0x72c257851f056a 0x191c28a804880c7 0xd7415f80628093))) (q (q (w 0x1efc4518049024e 0xca2024c0f70396 0x24746a083ab09de 0x12628a804900e3) (w 0x1c9436689390071 0x1b2403140398e42 0x228c031c03907c6 0x72c3df8049067e)) (q (w 0x1c4410404981ee 0x1c419f882080e3 0xca41d5803c80e3 0xe4745806e807b) (w 0x25ec1dc81cb01ee 0xe636987650d96 0x72c07b879b0ef6 0x1ab47458df480df))))) (q (q (q (q (w 0x1d9403688a30e4e 0xf42a28c21067e 0x1241da806f024e 0xdc07b81cb00e2) (w 0xf201bc515095e 0x1904024c61909de 0xdc4758a7d067e 0x18a01bc5210a2a)) (q (w 0x18e07b81cb0f7e 0x19f43238e310d19 0xde080803680ef 0x6419482631be9) (w 0x1bc34a81df024e 0x1f92031c063076a 0xcfc4118063009e 0xdc47788a711da))) (q (q (w 0x110c01bc1010a42 0x16b419f8ca8809f 0x3502037c82100c7 0x12645b833f0092) (w 0x1ab449580290f35 0x1d943ad87270da6 0x72c07b85451842 0x1b34010814e80f3)) (q (w 0x1c7c3908e911256 0x1d044bb8e3d06ba 0x3dc0e587bf0dfa 0x8425380788043) (w 0x18c451810100e2 0x1bc02440718092 0x25ec0f3830480df 0xf942b3871f1d22)))) (q (q (q (w 0x1d044bb86dd12b6 0x72c07b84a716be 0xedc1dc80790103 0x147c28b807100de) (w 0x12403188a30202 0xb3c3f18515009e 0x13c28a804900c6 0x22d403188ea8093)) (q (w 0x3a2a024c04f0092 0x122027c7270d5a 0x27243cb40498522 0x3a8c2588b9c80df) (w 0x1e5a038c8b70f82 0x1bc46240799bf2 0x11d43cb40838092 0x2ec03d848a810f))) (q (q (w 0x20d42cd8193059a 0x191c2ec823519d6 0x1c43cb88c500be 0x33fc3f181cb00be) (w 0x15240bd4071918a 0x22dc03885750f96 0x124462851500be 0x1114024c08311d6)) (q (w 0x20e07e890e80e3 0x12403880898a2a 0x2b5c6fa81488093 0x1b439386d3009e) (w 0x151461088210eca 0x3bc0e288a311c6 0x22dc2578803147e 0x1c603788eb00be))))))))) (q (q (q (q (q (q (q (q (w 0x1c4046c4c90e61 0x184445b4071918a 0xba204fc7cb0127 0x28e264810709ba) (w 0x1454401852300e1 0xe4448740718092 0x55c2ef835e814b 0x243c48e867d0d1a)) (q (w 0x145422280a78192 0x126038804907a2 0x1e02038c0a5014d 0x29e50a8a270446) (w 0x1846368b011965 0x2a64628a3f0fc6 0x1f8c057c1131ccd 0x231426488030177))) (q (q (w 0x25046fa8ac8817b 0x53c6228c3e818b 0x1c3c09486d11272 0x8d407183011592) (w 0x23bc1bd88a311c6 0x32e41088b70396 0x3a42066c7f10a1d 0x1d040668129023e)) (q (w 0x1c943668939188a 0x72c1bd87b10e42 0x146429280ca819b 0x148429480bd118a) (w 0x2f628a804911de 0x1c3452e89b50f2d 0x145405e80cb89fa 0x14a44018521118a)))) (q (q (q (w 0x308205ec04911de 0x132405d40d184a2 0xcbc39482bc81d3 0xafc4bb89710862) (w 0x1c9c4f7877907ca 0xedc3b2875d0ebe 0x238c46d809f01db 0x378a07ec8c51146)) (q (w 0x474174802501ce 0x9617b82ff0602 0xcb457c84ef0ad5 0x83c4518797004a) (w 0xf9415f86ff01fa 0x15143b287270d5a 0x3341da83b9076e 0x12bc1bd88a311c6))) (q (q (w 0x22dc07481cb11d6 0x2f42058821118a 0x149428c88c51006 0x145447785210a52) (w 0x34c45a840258092 0x1e0205ec33f0696 0x3241a580bd041a 0x13fc2648cb909fe)) (q (w 0x2f420c868c817b 0x151205ec51509e2 0x12bc1bd80cd01da 0x149440a86690af2) (w 0x222c45f883f0a32 0x230c0bf88ab0a42 0x3a601280bd0a42 0x92076c33f10c9))))) (q (q (q (q (w 0x22e2074c0e900c6 0x3a4463834d006e 0x18c0248025017a 0xcfc1c64037804a) (w 0x9601280370093 0x1b4c5918b631be9 0x11c36e87650946 0x3341db83b90396)) (q (w 0xadc0f188a0806f 0x228c471837b006e 0x78c49f40478396 0x22dc0238820817b) (w 0x200c20584c90176 0xda023c64d118a 0x20542c08075017a 0x20fc45f888b1156))) (q (q (w 0x149428c804710b6 0x145401285210a52 0x50410a8740806f 0x1b0407980e707f2) (w 0x1c7c4bd888b117e 0x1c9449c87210d9a 0x140c62088c316ca 0x149428c82230a42)) (q (w 0x20540e5837b0a2a 0x146402380370446 0x9429085290a4a 0x310434640378a2a) (w 0x19a427880bb884a 0x1464023803714ea 0x145429085290a4a 0x33c43b24037804a)))) (q (q (q (w 0x1d474a8e6a808f 0x22dc2c382c3095e 0x72c037805f11d6 0x17e012803711de) (w 0x3a05ec06f11d5 0x243cb40cd80fe 0x23bc29188031042 0x2602f88c5006e)) (q (w 0x181c68985e50d69 0x1c8c4bd87790706 0xb0c2578b650e3e 0x17e2c081c506f2) (w 0x184445b88a3017a 0x236c4778cff1006 0x38c05185270a36 0x28fc7338cb91006))) (q (q (w 0x145446284c919fe 0x1f8c01b88ef004a 0x1de40bb40098012 0x9c2a2836d0ebe) (w 0x28e47584af0b0e 0x25ec3bc88cd0a15 0x2f6161871f0e46 0x23bc28a81bb0145)) (q (w 0xdc01288b71042 0x28c06688da8147 0x8ba066c03711de 0x334074c0370a2a) (w 0x3f60e789ba819b 0xddc1b78a4b14f1 0x9bc3e084b50b1a 0xb0c0dd857b1146)))))) (q (q (q (q (q (w 0x1794689410791de 0x15ec39180bd0ef2 0x145c01b8106817b 0x2429188030a3e) (w 0x28c01288eb019a 0x1c2004c0e91042 0x38c71a87db19fe 0x12bc06483d1181e)) (q (w 0x148c03b87fa8147 0x22bc05180cd907e 0xdc46e80250a2a 0x28e00480c911b2) (w 0x145405182230199 0x24064803711ba 0x33bc00985508147 0x167c2e689010c42))) (q (q (w 0x1fec009c64904ae 0x1a24129883f0a46 0x9428a88dd0146 0x28e00480c9006e) (w 0x231c03b8c2b0cd1 0xdc28a80e3181e 0x88c45c40cd8012 0x303c08987e50922)) (q (w 0x145403b88ed118e 0x146c02f83f081d3 0x231c40284f10a4e 0x3a428a88a711da) (w 0x145406680e900e2 0x2401b802507a2 0x1f7c397405f8146 0x1f0c0e7895502ce)))) (q (q (q (w 0x38c45c844f04f2 0x15ec28a83690a0e 0x1dc268863111da 0x3a6038834c819b) (w 0x133c1e88515019a 0xee41db8080819b 0x36d2010c4a70042 0x2d942f385e5076e)) (q (w 0x8405e8a7907e6 0x239c453857b0586 0x2063f288230396 0xda41a0862b0635) (w 0x145c04080bd8a0e 0x20603b80cd0a3e 0x3a4040807711d9 0xf4428a805f099e))) (q (q (w 0x28c0048037004a 0x365c05288c680bf 0x2402f85f314fa 0x29a040c515006e) (w 0x132427f8c0f1972 0x1a2400940a38192 0xe427940138a2a 0x1b4439281cb030a)) (q (w 0x25ec1ce86d30eca 0x53c01cc8230d96 0x29f431e877700ea 0x18c43f2859f0396) (w 0x17cc00988a711ce 0x20426780e91976 0x9401b800900be 0x3102004c3d10a2a))))) (q (q (q (q (w 0x13fc2b1401389fe 0x1da012c0091176 0xca201bc515014a 0xf3a01ac33f006a) (w 0x25fa008c0c90022 0x140c456807501be 0x2774469837b1882 0x17e46780490fb2)) (q (w 0x27741bd80df1371 0x64062407791a6 0xca434a81df04c6 0x18fc32184ef0ce2) (w 0x205c06f833f0b4e 0x277402f85f300ee 0xdc469837b0fb2 0x2444788cb004a))) (q (q (w 0xcfc30e4025817a 0x17e05188ba806f 0x1fe4296807111a5 0x17c03bc3d10a2a) (w 0x17e01280090a2a 0x22ec27885070175 0x1454012805f00ee 0x2600488d10012)) (q (w 0xf940a4836b029d 0x9638f86cb07be 0x2c3409f80610cb1 0x17e09f80610272) (w 0x221203bcc9d1189 0x21dc040c8790a42 0x29e49c80b28147 0x2ee28a80a50111)))) (q (q (q (w 0x31628a885b0145 0xcac3128e090cf5 0xf2414b80cd864e 0x3a634280c90676) (w 0x2ec0628107982a 0x1bc1d940bb8012 0x193405d80091252 0x148c43f8802818b)) (q (w 0x1454062c0c5118a 0x2ec004888311a2 0x14a443388028217 0x42c4778521118a) (w 0x43e28a80bb11a2 0xcdc49083c903bd 0x47620588b6822f 0x24441810f022d))) (q (q (w 0x2b4262410f8176 0x7c400a828908fe 0x168c172839f0ba2 0x9840c587aa815b) (w 0x17b43398629071e 0x173c56e8235018e 0x168c05683c50f2e 0x200c17286870196)) (q (w 0x23bc29088c50a52 0x43c28a88d10216 0x2b605d80091106 0x20840da82511cd5) (w 0x231408e88eb118a 0x31e47785210a2a 0x32c45b807501a1 0x6d428a8521118a))))))) (q (q (q (q (q (q (w 0x34629488031042 0x128425881990f81 0x24441879701a2 0x2b406380cb116e) (w 0x231429488030fc6 0x234408588ef0a42 0x2082056c0bb0a2a 0x31447740bb8056)) (q (w 0x234428a80091106 0x200c26480ae818b 0x3142908529118a 0x2b409f851511a2) (w 0x22143858070815f 0x21e428a87ef0a52 0x2b4057870b0012 0x28c2dd808880e3))) (q (q (w 0x141c28a80711a2e 0x2405680af0e16 0x1f445b5823e8013 0x12bc25a81e1116e) (w 0x201c4628593135e 0xe1c4b7811705ea 0xcdc10781ef11de 0x23440df88eb0012)) (q (w 0x1c63f1880301de 0x306c0228489019d 0xa6c19281d70156 0x38b40068d470542) (w 0x36141e480b50f2e 0x193419b8929022e 0x22da038c07107a2 0x23141118089941a)))) (q (q (q (w 0x23ac1c381bf0012 0x6fc03888ef18be 0x1c63f1880311a2 0x75c24a8045019d) (w 0x346a385f10536 0x361405a8a5b0a6e 0x1c410e8337022e 0x28dc049400d83de)) (q (w 0x3bc0df8ac30eb6 0x3429c88ef070e 0x1f8c004880300e2 0xfa2006c8eb11a2) (w 0x116006833703de 0x1f045e4840f0409 0xdb43ae815b13de 0xcdc45b8089146e))) (q (q (w 0x6d41e48921013e 0x1c600488eb1042 0x45c03884fd0ad5 0x231407b8b7480e3) (w 0x20840da800900e2 0x7dc59081c680e3 0x45c1ed86290b22 0x23bc038820f066e)) (q (w 0x23443f1800d008a 0x1161b683c6801b 0xf447758c0100b5 0x2fc0f44071866e) (w 0xa0c3cb82e9097e 0x226193832905ee 0x15425f80ab019d 0x22457c80850f2e))))) (q (q (q (q (w 0x24841e4827503ae 0xb9434381dd00b6 0x1560068071066e 0x9040eb807b005d) (w 0xcdc107889d01a6 0x3402a859705ca 0xbc4d488ee805f 0x23443f1880301de)) (q (w 0x156298800e805f 0x16e1ba83850df5 0x1352038c0550195 0xbc19b8687046e) (w 0x40c410400d801a 0x13c0a7804300da 0x1c9c36981cb1c2a 0x23ac25788a90eca))) (q (q (w 0x228c4688883116e 0x2082017c00911c6 0x19e033814d0256 0xee44b88d8b1bfd) (w 0x1a7c34c8e3d1042 0xbc07980e700ce 0x1d9439386d30396 0x220c45b88eb1152)) (q (w 0x2447188a311a2 0x151c1de8020805f 0x53a010c1cb1aea 0x1ab4495879b0052) (w 0x1d943ad87270da6 0x3dc41080298042 0xbc2218611118a 0x228c471800911d6)))) (q (q (q (w 0x1f8c00688830396 0x36436d402f91a2 0x2447a40678d8e 0x228c004806680f7) (w 0x13c6fa889680cf 0x19c2a087650e4e 0x39140a7804300da 0x228c471800900f6)) (q (w 0x220c07783790396 0x23443f1800d1006 0x2fec6934043916e 0x2b0c0a8404f91de) (w 0x24033c1cb06f6 0x2160e5854080db 0xee400f8df50299 0x23ec3d883e5196a))) (q (q (w 0x2143b2875b0e4e 0x1b407980e71042 0xa44477837b11ea 0x72c45188e30012) (w 0x22dc2f988d11106 0x1b667b804e803f 0x7c0214089918a 0x7e3f1800d005e)) (q (w 0x2404b8d891189 0x13ea021c0ef1106 0x2fcc57c82e91112 0x200c26484fd0eaa) (w 0x200c44180890086 0x1f8c017801f0086 0x22da006c00d11a2 0x3bc308801f8e6e)))))) (q (q (q (q (q (w 0x1f8c0048803037e 0xbe475800d11a2 0x7c07189270f2d 0x23443f182d30012) (w 0x184401788eb001a 0x1b2c3ad80b2803f 0x2084017c1b5090a 0x238c004801f118a)) (q (w 0x3446887e31146 0x1ab4060401f91d6 0x843b287270da6 0x1d403d814e8043) (w 0x23440df800d116e 0x200c30887e301de 0x20840da837080f7 0x23443f18009116e))) (q (q (w 0x5f2044c611001a 0x282a049c5330746 0xabc06180b700b6 0x23ec5c4809d1d22) (w 0x1d943ad86d30d76 0x1d407984b10a8e 0x2f4c5d3405b836a 0x1a1c1e4805b0f82)) (q (w 0x20840da809311de 0x228c4718009116e 0x16e46886111106 0x1a7c049cbc71b39) (w 0x2e243b2812b0e4e 0x23bc47a837b010a 0x2445b882100de 0x1c40e588a311c6)))) (q (q (q (w 0x22407980e700b6 0x3446887e300f6 0x2ab41c9405b803e 0x1ee0df807181ee) (w 0x2403d80450035 0x234451788ef1106 0x16c462800d0fc6 0xf44021401b803e)) (q (w 0x34004807b0036 0x16c46288d1003e 0xb4c038401b8fc6 0x2314468800d0012) (w 0xf1a021c7e300b6 0x197c3e040458746 0x17e434380f71c0e 0x114477850906da))) (q (q (w 0x3400488830086 0x16c46288d1003e 0x1b400d88030fc6 0x16c462801b1006) (w 0x3646887e3003e 0x6240f281751449 0xe0c36c8a81030e 0x3bc0a786cb12f6)) (q (w 0x7e51788c48037 0xecc021c4c31189 0x19344948821035e 0x22dc25788030012) (w 0x23ba022c8d111d6 0x38c5ef405b945e 0x2f7c07185b280db 0x132447783870012))))) (q (q (q (q (w 0x20840d7813f147e 0x12bc40188d1001a 0x23bc00f88b711a2 0x1164758803008a) (w 0x1c609c83c90199 0x24a403883390019 0x1c6441864d001a 0x11ec24484870ee1)) (q (w 0x24a470987971062 0x114441864d00e2 0x260c4624071801a 0x3440180090466) (w 0xf246238b6880f7 0x1c403d88ee8113 0x28fc0214045808a 0x714006813f0012))) (q (q (w 0x9140464043895e 0x130c00688c518da 0x10c25781c50012 0x1c647588d1116e) (w 0x4d40ed82d90dcd 0x4e4636878700fa 0x164c462407b867a 0x4e419e832900f6)) (q (w 0x34021807111de 0x11440181c507a2 0x234447588b7095e 0xde40e28009138a) (w 0x22dc25780451006 0x32021c8d111d6 0x271402180718116 0x23ac00488b7095e)))) (q (q (q (w 0x1144018379038a 0x12f4067404391a2 0xb643cb80bf0162 0x20f4194825703b6) (w 0xcf411c811502d6 0x4e428283d1012a 0x1ee00680450086 0x1c7c4bd861100ed)) (q (w 0x23ac03d82c307ca 0x1144018379038a 0x31b2021c04311a2 0x11609f8a3f026e) (w 0x11446280bb0019 0x10a022c00d116e 0x116022807780f2 0x3402280bb1189))) (q (q (w 0x10a022c883116e 0x2c43f6407b80de 0xd6c19481db05b6 0x274203ec139067a) (w 0x61c2a1837d0946 0x1aac49c871f0772 0xde42b485c90d72 0x11d403e806d038a)) (q (w 0x1ec47787971042 0x31b4646805300b2 0x238c00484c9147e 0x10c401813f1146) (w 0x4e402283d1116e 0x1312029c8d1001a 0x7c41248487011e 0xb6c2d18d27002a)))))))) (q (q (q (q (w 0x128c6c340158cfe 0xcf400a832880b3 0x317c47740158272 0x14c46281c5002a) (w 0x200c021804511a2 0x18342ac4015801a 0x2c02881ff019e 0x12c456f82190f82)) (q (w 0x123424a853f11fe 0x9843cb8a5b05ea 0x3400488e10246 0x349c2e6867f0c8e) (w 0x58c52d80d480db 0x174220407b82c2 0x18a431384fb0cf2 0x1234243855705f6))) (q (q (w 0x349c2e68139001e 0x19e472a405d9aee 0x1234243855705f6 0x1f0402e807b0f2e) (w 0x9dc141827d1aae 0x349c6bb89db00da 0x4e40e283d10b9a 0x5422e800d0086)) (q (w 0x11446888b70012 0x16c4018053118a 0x564018053118a 0x54021806f0131) (w 0x7c03b8014808b 0x56401804511de 0x220c00a83f50085 0x5404b8042803f)))) (q (q (q (w 0x220c001801e808b 0x3400a85050086 0x2b7c03e87968007 0x10c2d780950dc2) (w 0xf4400680150a0a 0x9f4121401f8006 0x37a46bb87910122 0x174c40d867f063e)) (q (w 0x14e1e886470cfe 0x1bfc0c486b70045 0xee435589bf06fa 0x1ae42b4871f076e) (w 0x14c47780f5169e 0x11d402288c501f2 0x7c4108c050f2e 0x240018379038a))) (w 0x1414021880311c6 0xe468800d002a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,136349911810101),(2,207993875794555024665588318212),(3,548888),(4,8053825589),(6,136349643374645),(7,204),(8,136901546893353),(9,16712081621),(11,869295895099056180),(13,79327021365469935418116363277563995498527570048188424),(14,34155733401252737667211269),(16,13885525691043137033261456584623418264997981265940),(18,566248636051998242322247214104268205400084),(19,34155733401262084791279648),(20,84566322259475416631695568946613129486640898419925012),(21,614076595801589187452196003871),(23,18777495616068099833289882182384607257),(25,121),(26,139104932429864),(27,16711876648),(28,3133597725624592967627182594537826132007657497),(30,5132043907440660270091873559707688),(31,139101174431917),(35,7159948101264211158555420273057800),(36,16712081448),(37,16107864185),(38,7674638256168252833927),(39,1117025209276137592),(42,14832803997),(44,99135754595091017147949124),(47,7969714102104836997160),(48,101712878960664),(49,16711753768),(51,37782510945674364765544468),(56,1117019709234389032),(60,1117025214242922616),(63,139103724740809),(64,1135012665455452224),(65,139104932987100),(66,1585320401322909721),(67,16643981389),(68,127007083471001),(71,84122371432488),(73,8194885799283260360118376973205535),(76,1139543212379766984),(77,7379382251952721133609),(82,139104932995292),(83,583971066908357633179257087531747725533209),(84,614087780099675793721338953752),(94,2039961),(100,2040039),(107,864776898751209525),(109,954848893110493205),(110,119998431797099967476572166),(111,10201079841),(112,10335977619),(114,17613609744133712665672854680073576454),(116,16712073409),(118,17181909032),(120,137455128289455),(126,7416298266895443984529),(127,136903425425432),(128,107),(130,101165338615860),(131,2040001),(132,86321663205428),(134,117107988783156),(136,86321931657268),(140,117108257234996),(141,86321663090740),(144,117107988668468),(146,864774697848930337),(152,1445724205567451165),(165,801735851965055028),(169,138548733771828),(170,34155733486841473699938324),(175,8486403082352822657064),(180,864774697848676377),(183,972894631258988692),(190,9335137989766125912128),(194,1002837821204430749560088313888),(200,467994533489602041545992814728),(208,3925366737142528083040649903252762928315883545),(224,11806479192864413949969),(245,1315079681447600132),(250,11073388584),(252,11611185204),(254,11074052148),(260,11745419304),(268,1035923583015108649),(277,12953575476),(280,118760209096857),(286,9445872513899807907892),(288,8560118009300832780328),(293,136903492935732),(295,16711876801),(303,11806353092076256960529),(304,12483674284),(306,101165137297460),(311,9335169504516076871800),(319,57733181584610906826932264),(322,9187347846801881563281),(328,16980517021),(330,12751937588),(337,12953526324),(339,72239811696543703319511174),(340,8781505959783715446919),(345,6490995067490967778500007690502168),(359,9150490370406970490920),(360,846777896961876020),(362,132503634845841),(365,132503030833192),(367,106115556081704),(370,132504104607784),(372,9798992004),(375,1466420),(376,842263300809064500),(377,828752501658509364),(393,846774597487591476),(394,12616892456),(395,106115557081140),(399,1085486271211053192),(404,101166613708840),(408,12415565864),(409,12416393268),(410,16711622708),(414,12416393256),(415,16711622696),(419,37782510945682611908288544),(420,1445708812874547232),(421,16107364484),(422,1135023664799686749),(423,136902151184424),(424,479136350120297424656264737148861141057568),(432,139101174472756),(436,16711753881),(440,29319845655349634978226196),(446,11806208965891655467037),(452,14020088508101261893661),(458,139100905914420),(460,16980516916),(464,9335137999664952705213),(468,12987016787981905813536),(470,7084401006900166230069),(471,4612122911576070422557),(499,136901949571124),(503,3568500373273333219525938918252548645913354265),(505,11806353092076257017881),(511,136901613322264),(516,99136086636484343516962823),(520,99135754568062822179741766),(526,905276305216577557),(533,118761551200389),(534,954875284611965060),(539,4665489059389050127770934213509265),(542,623994323171292798251346698293),(556,1589817402068475933),(557,1892404),(565,563003285842657312),(584,279805582297348167637781389332),(591,124825760303285868033548302),(604,131954348425268),(613,131955691167901),(614,139103053258836),(617,12953264180),(623,89464347903039054343864345),(629,671110017394835484),(646,1441187618040832017),(649,58488567378209362339718681320772436000),(678,16980582452),(689,118761551274080),(692,235299515310100),(695,10367633169960086642720),(721,16175145000),(723,16712015912),(728,1585335794821455904),(731,33853944744784538091667500),(733,139104932995288),(734,4575283464424686731308),(735,37782510945678763281874961),(736,29319845655362830996938769),(740,1878069767647240212),(757,138546787024920),(767,11745304628),(769,15385147560759206092853),(773,1261090910469521416),(775,14295834676),(781,117108525670452),(795,91269733990452),(802,1585320400047841297),(814,12953239604),(844,1787965337157812228),(845,563000535318700052),(847,1823994134176776196),(848,1842008532686258180),(849,16711688232),(852,1135012671898640540),(853,3514653),(860,563003284097843229),(872,3514649),(873,3547417),(876,3416349),(878,262470492037476332793191841836),(879,3547421),(884,3252517),(888,1135044010865295384),(889,3481897),(893,1783483730447679532),(904,10921224683490514436137),(915,3547457),(922,229254349103124),(924,3481929),(925,3514697),(935,1085494517279801510),(944,11806353092076122742801),(947,3383655),(950,20771337609743357579739415999789916185),(956,3481969),(959,70126220879280830393147545),(964,19647332235236435579535368),(969,1134992872366907445),(971,16644669560),(974,136903760969800),(975,11543978036),(980,4612194975767178092576),(985,1116976830361927800),(986,1878069770600488980),(998,12952436776),(1001,12987016787981905420305),(1013,85772108046369),(1022,37783101241484723941089312),(1028,4362502177),(1029,103366442385460),(1052,139103389237426),(1059,141303955112000),(1063,96723548317088701649068064),(1067,7969952807730172543108),(1068,136903694819521),(1070,9335174030109628235964),(1071,139104932987093),(1074,140754199969832),(1081,279803768724151304956923813910),(1094,101165002293288),(1098,140754200363060),(1100,869295895099048086),(1106,1116972980930379896),(1108,106389641527147772022104089),(1136,1564844),(1138,14610330271413866733609),(1144,3579082728199984250900),(1145,2892057),(1146,154487894016032),(1149,3416445),(1160,77380587593332631518183569),(1161,101166815035444),(1162,828760197904244788),(1163,70124671235668553455927336),(1165,141303955292224),(1173,3416405),(1178,139101174267956),(1180,3514721),(1181,2892097),(1183,2535558721303479567159450793091080),(1186,9445602263833278537780),(1190,1927576378803617824),(1193,101166680875060),(1196,828760198508224564),(1199,1153060608666992819),(1200,12544348980005004877844),(1205,1441256888481480736),(1208,14610298723676822274079),(1209,279803768724151286813908172808),(1210,9060122664),(1211,2292174755704676234238833057022001),(1213,3416373),(1223,120960574496820),(1234,703187724824897537175839735820),(1238,10268745780),(1239,4612100382582011887636),(1240,186926976696405),(1244,34154552751087973879250964),(1247,11806208974137992667153),(1254,1157562007659642944),(1258,871608923411475771952847912968),(1262,684599925623136277),(1267,83569393803297),(1269,14905446628855839596585),(1271,3449161),(1272,2892105),(1273,257520848017045989606123896840),(1275,983009019136208714960300400665),(1279,262470492258846274375257702404),(1283,1116976830160502836),(1285,229256563753020),(1287,4612122918174146920480),(1289,584376011005927966967048994868),(1301,959367887646138420),(1304,3579082717203660242976),(1307,12987016787981905764384),(1311,119311306784792),(1317,279808000370424893023302664236),(1323,562996686692261913),(1324,4612100396326712680473),(1328,131948912115776),(1335,99136086609449551411879961),(1338,136903760969752),(1341,279807093712985204193264795680),(1342,141303955292272),(1344,18135842811238431282331656),(1345,7822320286348798533641),(1347,257515709381291294091886379016),(1349,279803768023161519357078741012),(1352,3394583733124747919368),(1355,29319845686869884097691656),(1364,176480005619772),(1371,140754468847806),(1376,77682670870709529645228064),(1377,229252201357332),(1392,279796513545776008663348224020),(1397,9445602263833815285905),(1404,136349576364152),(1429,138004548583588),(1444,140754200436920),(1445,27808430126420914249924633),(1458,11806425149670160670752),(1462,111225344864159682557190192),(1476,10330505466592283009046),(1493,1711436584052072507),(1495,14295834772),(1498,9887819639268466335748),(1507,11806479192865621934111),(1510,1062180362136924143384868921369),(1518,11806208967541325561887),(1528,4612100385331193577503),(1533,1139547059998924920),(1535,257515709381282286892631638024),(1538,1117025212766429304),(1539,1153060609002537147),(1544,176478126571552),(1556,8276094662233603991440655213150240),(1557,954848886466486293),(1559,279807698175895011507852148768),(1568,16712081624),(1570,1585320400450560032),(1585,563003285439774740),(1589,34156139369260889183625233),(1602,16712081592),(1606,118761551610006),(1614,1387155418836803613),(1618,309519165997544756919495245870),(1621,16711753912),(1629,16712081561),(1630,140754200232137),(1656,8782540869556344792471200375939080),(1657,1085494518957547718),(1659,4612122914324849532953),(1670,111225344864159680946511889),(1677,72845344589573134576918664),(1691,106390084321065883868069917),(1696,139104932790456),(1707,12986944727637813362705),(1708,3568289390562598732611920067987327424508715033),(1716,972894631259168916),(1718,139104395731121),(1729,3579082717203525926944),(1738,237502900961340),(1746,99135754491495030840434713),(1747,120960574455941),(1760,1080990367828746281),(1761,16712081609),(1769,12819341489),(1774,12986944727637813633041),(1811,3579082728198977560596),(1828,279803768724182830155724750865),(1862,1745093),(1864,14647012049144898576388),(1867,14352044306644888551455),(1880,2150158270771006118245676664365097),(1881,1002763471934451529142858489922),(1909,1157564208629350464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613582 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d3c3138c050efd 0x562ca843919e6 0x7e25780b9093d 0x243ad892b1361) (w 0x23c0b28501118a 0xac4624023801a 0x8c4441800d0a02 0xc00688831042)) (q (w 0x12bc724402b916e 0xf65fd803c8087 0x3400181cf0045 0x10c1da803c8047) (w 0x23ac001800911de 0x3409c833d11a2 0x2eac2358ca4807b 0x7c2f3803d06f6))) (q (q (w 0x8c3e08d0d18d6 0x23ec3bc8139067a 0x151c3ad87590ebe 0x15e400688a30012) (w 0x22dc47584af11b6 0xac46888210376 0x2a46b48796803f 0x3409f88c50226)) (q (w 0x26c40b540238006 0xcf402f892b02be 0x8c2a3875b0272 0x2441081bb003e) (w 0x23ac2578003001a 0x7e468802b116e 0x10241bb80dd12e1 0x24ac4f78b6507c6)))) (q (q (q (w 0x1d943ad875d0e4e 0x8e41081bb0a8e 0x228c0048501118a 0x12bc46d800d11c6) (w 0xf647582c3116e 0x2314089816f0f2d 0x8c021c003001a 0xac00f82c3007a)) (q (w 0x228c00488eb095e 0x22dc46888db11c6 0x1d6c6788734803f 0xb040e68ddd0eca) (w 0x16fa011c58100e6 0x1e5a01ec37b0376 0x1f0404781cf1a36 0xcf419482db007a))) (q (q (w 0x24410804f0272 0x3401588b70006 0x282c38f8092807b 0x3aca022c37b0376) (w 0x27bc20889f308d6 0x1a7c3ae843500d2 0x3ac07d8045030a 0x6ec027837b0d36)) (q (w 0x231401e85811042 0x238c45180090a02 0x22dc46d8003001a 0x10e02180538056) (w 0x1f0409c81cf086d 0x13c34d802301c6 0xac029803d0086 0x3400488b7003e))))) (q (q (q (q (w 0x7e46888db0006 0x141400182311105 0xb3c0064023801a 0x8c00f403d8006) (w 0xedc1bb85bc8047 0x1c9c12f8b650a1a 0xb0c2a18a7b0eca 0x1f02021c4b50376)) (q (w 0x24477804304de 0x2084475857b0006 0x8c3cb8475007a 0x10e00f88db11a2) (w 0x3f449c87d30f81 0x26e41f280e30e4a 0x20840dd804306f6 0xf401182c30272))) (q (q (w 0x2344001800911d6 0x26fa021c00d003e 0xc7c04887c11552 0xdec00685050012) (w 0xa4447788210f2e 0x7c0218023007a 0x7e03880038006 0xdec1bb80870b79)) (q (w 0xf8c5b283b70772 0x151c53d87650e4e 0x12bc00488210376 0x23ac16188d10b0e) (w 0x8e00f88b70056 0xf601180790005 0x114301875b0309 0x228c04c88ef0087)))) (q (q (q (w 0x23140dd88b711c6 0x23440018009007a 0xac4108023003e 0x8c044800c8047) (w 0x1fc3cb402b8006 0x1ff201ec0230006 0xf4477804586f6 0xac44188210376)) (q (w 0x7c475800911a2 0x340018023002a 0x360da88148007 0xd200ac67d01d9) (w 0x74c575401f807e 0xdb41bd8877139a 0x2a0c2e48ac30fee 0x12bc51b8a970eb6))) (q (q (w 0x54463833f001a 0xe8c14240239186 0x4941a787a70fce 0x6d40df81c90396) (w 0x54001402b8352 0x72c3518124806b 0xc27f802302aa 0x1a8c21e40238012)) (q (w 0xc27f80350046 0xd626680828047 0x3dc351834710ed 0xd4463800d095e) (w 0x8c61580f71186 0x8e00184ff0012 0xc33e806110c9 0x1a8c30187ce806b)))))) (q (q (q (q (q (w 0xd43f285470eb6 0x1f8425780030012 0x1a8c4f387ce806b 0xc0118a75006a) (w 0xc1a7801e8047 0x21d40148812803f 0x221c004802b003e 0x22ac07b88b51162)) (q (w 0x8c3ea800309fe 0x33dc3518874803f 0x1f54455801f1172 0x7e00184ff0046) (w 0x1a8c011ca5910f1 0x1f6445d801511a6 0xc27f8009003e 0x12441618046802b))) (q (q (w 0x3600688771152 0x7e03a88bd1186 0x21ec46c81cb12e5 0x7c0b48b4a8053) (w 0x2ada00fc0c91b82 0x1d942f1872712d6 0xb0c4f38547185e 0x1f843e784af0057)) (q (w 0x13fc33e80e9003e 0x22f201ac0c91b82 0x2a5a006c075001a 0x3dc0148491024a) (w 0x10f42578075001a 0x279c1a482b2801b 0x12bc00680298f9e 0x13fc01a80e9087a)))) (q (q (q (w 0x21d2006c0c91b82 0x22ac07b80e91c4e 0x13fc00687d5006b 0x21e406f8b4a801b) (w 0x22b401ec8bb01d2 0x13fc00a800d0fb2 0xa006c0030012 0x14f200ac00d006e)) (q (w 0xfe25786d30eca 0x14f200fc0e9003d 0x32342178a6f13e2 0x1d401f860b095e) (w 0x38c74684e4807f 0x7c264803f008f 0xdc40da881e803f 0x11e2648047007f))) (q (q (w 0x11c46180f7007d 0xac1ff401f803e 0x3246e0867d1a82 0xae00f87e1095e) (w 0x12bc015824f0051 0x2400a801f0fc2 0xd200fc00d0006 0x1f54001800910be)) (q (w 0x72c0224029803e 0x22d43ea80e910ea 0x7c00a80291172 0x205a00fc0030012) (w 0x1fac0778ac3004a 0x21e42b1837b0ff2 0xf2012c8d3111e 0x92014c7d910be))))) (q (q (q (q (w 0x1f6446788cb01d2 0x2400680150052 0x8a006c003003e 0x234c00688bb01d2) (w 0xc00487d90052 0x7c4568015003e 0x18c006c003017a 0x1940a240158006)) (q (w 0x1b7405086991d22 0x7e15882bb11ca 0x181c30084ad1495 0x7840f185590b86) (w 0x7c4d780238af6 0x61c0b9817502e2 0x1dd435583a9134a 0x17242b486cb0eb6))) (q (q (w 0x38c3f780d7101a 0x5a45d7841f0996 0x1a1443e88710b4a 0x140c65e88471236) (w 0x203200fc44314c2 0x21f400f89cd005e 0x140c65e868510e2 0x1f3a00fc44314c2)) (q (w 0x21e2012c50310b2 0x9400f850310b2 0x5cc0ba8022803f 0x25ec3bc8187060e) (w 0xb0c38f87230db2 0x229c4028823109e 0x1e4c06488dd11da 0x1acc0358bb48047)))) (q (q (q (w 0x68c74b81450a86 0x26940c3837d0382 0x1aac49c871f0d72 0x2b0c400881f0da2) (w 0x1e4c01189b90ad2 0x2ebc20f84cb01c6 0x32f4560867d0b4a 0x208a011c1cb0a06)) (q (w 0x229c46380f70042 0x10f402283d1087a 0x32f433e8ac10046 0x7c0e583d10a06) (w 0x19f434d88d28043 0x7c2818cbd083a 0x2aa415940218042 0x19f4378837b13ce))) (q (q (w 0x842818cbd0b4a 0x843ec801f07a2 0xc0068009002a 0x36001800d06d2) (w 0x5600680490005 0x2a4200fc1070005 0x21dc40680f7036a 0x1d462084ff10f2)) (q (w 0x5400f88750f9e 0x5600680030012 0x7e4558cf71171 0x8645e8cf711b9) (w 0x369402c84ab0035 0x1d942ac8d57081e 0x1b3c36981e10e72 0x1d42c0814f1502))))))) (q (q (q (q (q (q (w 0x22f444588150fee 0x327200dc1cb1156 0x1d43fa8bcd0e1e 0x6c39a86cb029e) (w 0x1734148836d01b6 0x4c0e580c910ba 0x6e02481010b3e 0x1c9c6788bc713d5)) (q (w 0x21409587650d3e 0x23d407980e71712 0x222c463881500ce 0xe2011c0750396) (w 0x3dc67b814f114e 0x8403a85810046 0x324080801b003e 0x5402480130396))) (q (q (w 0x6e0048003001a 0x12403a80df1521 0x4c45d88ad13ba 0x3400a80090036) (w 0x1c442ac401b8006 0x2444246832d0556 0xeb4277853705ea 0x7e14885cd11c2)) (q (w 0x10b40058031054d 0x9f414189110ab2 0x355c3d1801f04ee 0x76439a84590dde) (w 0xa441d080db0f8a 0x1a0c052885d0b9a 0x1f542c080130fae 0x167c62080c90fb6)))) (q (q (q (w 0x2e1e8804913ce 0x279c00580430fc9 0x1f543ee80070f8e 0x1f6402480130fae) (w 0xc00480150036 0x340018dc3001a 0xe001800d1976 0x1e322893b0ec1)) (q (w 0x3a004c36d004d 0xcc001400b897e 0x4ec17b88988007 0x3e297800e801b) (w 0x263a009c1b317b9 0x3e0018153001e 0xba200ac119140d 0x25d44468a2b021a))) (q (q (w 0x6e00182ef0662 0xcd4125801110ad 0x13fc01b801185de 0xc01988ef003f) (w 0x8e090842a8043 0x1f8c51f85bb10bd 0x3e0108033001e 0x9600183990041)) (q (w 0x1bd428a89391151 0x7842a584df09ce 0xc4a013c5870586 0xbbc41c80270012) (w 0x132446d849101c6 0xc30788b70396 0x8401288eb08b6 0x3c00d80331106))))) (q (q (q (q (w 0x2601988d10006 0x6c00484ff0021 0x251413040098006 0x257c3108a1303f2) (w 0x35b40be8c07047a 0xd841e885cd1dd6 0x7f425c400f8006 0x240078003126a)) (q (w 0x116a004c0330042 0xc011400f8006 0xc01980148023 0x369a00ac0330fc6) (w 0x86001861b00aa 0x38414f818d0321 0x2be4452809b065a 0x1f0416a82a90042))) (q (q (w 0x9841b685ed000e 0x4fc45b82f10626 0x183c00a88d10036 0x186c177814b11c2) (w 0x3562003c0030066 0x16c46228bc71d62 0x1cec49c872313aa 0x80411386f50de6)) (q (w 0x7840fe8af9065a 0x1d445188e3000e 0x236c45b801b0b02 0x2024307801508b6) (w 0x52c470800911a2 0xc019861b05de 0x360a003c0331042 0xec41ab837101ca)))) (q (q (q (w 0xc020880907a2 0x13425f87968043 0x238c01082e10506 0x17043e088031146) (w 0x8e3b285128043 0xbbc19683b51461 0x42012c0031012 0x8640128af909de)) (q (w 0x116c32686a90042 0x2440183810a52 0x183c468801b116e 0x4fc019800703b2) (w 0x4600183d1002a 0x15bc1dc83b70045 0xe040a787890da6 0x4418940218a52))) (q (q (w 0x200c01080e305de 0x1d44688809000e 0x183c45b80150036 0x2401988e31146) (w 0x31142db40118006 0x24e432b89d50b62 0x1bbc37a88fb0e76 0x2be41968201044e)) (q (w 0x7e40fe893f11c2 0xbbc451801103c2 0x22dc00d858100ea 0x183c00a845b11b6) (w 0x200c29483811012 0x234400488eb000e 0xcc41080030066 0xc0958004800f)))))) (q (q (q (q (q (w 0x146421889fe800b 0x21cc5438bff0a4a 0x741d78821000a 0x1c1618491095e) (w 0x238c00484cf1012 0x6c2c080751146 0x234422d88db116e 0xc019860f002a)) (q (w 0x22645158af8800b 0x1444182a3002e 0x7c001803305de 0x1b4405340058006) (w 0x23cc1f74007836a 0x4fc00387250342 0x72c29087a90586 0x145404180808013))) (q (q (w 0x5600088c48023 0xc4a00dc0030545 0xc177401d8006 0x8600181ea803f) (w 0x7f2011c00303f1 0xc40540258006 0xa600183e6804f 0x2252015c003062d)) (q (w 0xc1ca402f8006 0xd600189128063 0x24d201cc0031229 0xc168403d8006) (w 0x1060018952807f 0x26b2021c00312b1 0xc31b40458006 0x1260018a06808f)))) (q (q (q (w 0x8aa026c0030a99 0xc132404f8006 0x15600185ea80a7 0x42202cc00309d5) (w 0xc00b405b8006 0x1760018332802f 0x44202fc0030669 0xc08d40618006)) (q (w 0x19e00181f480c7 0x1972034c00309a5 0xc404406d8006 0x1c6001879e80df) (w 0x17fa039c0030661 0xc17940778006 0x1ee00187cc80f3 0x223203ec0030629))) (q (q (w 0xc082407f8006 0x20e00189748103 0xe62042c00305bd 0xc14a40878006) (w 0x22601988d08007 0x220a000c0010fc5 0x12c468408b8066 0xc410489168097)) (q (w 0x7c47588ef0b46 0x23603e807300ce 0x2342d38a7d005d 0x1e4174408d8066) (w 0x1e60398067008a 0x140198c851189 0x23e00288c300e6 0x38c048cc6311a1))))) (q (q (q (q (w 0x234047806f00fe 0x1cc64280730066 0x24c63188ce8127 0x1bc039807f01c6) (w 0xba2046c08d011e 0x1fc00f804300b6 0x824120405b80e6 0x22c03982e50056)) (q (w 0x234033807d0b46 0x2202015c073190a 0xae046802b00f6 0x2db42af843112ed) (w 0x5d40b985c51496 0x1de40c383890cae 0x205436f88fb0ece 0x1d943ad87590ebe))) (q (q (w 0xc4463834d1a6e 0x245c2bc82010412 0x231401b85a70f3a 0x22f402c88bb0066) (w 0x3c00f80051116 0x38c03e836d00ce 0x1bc015807300fe 0x166041805b0202)) (q (w 0x2be4016c02d04fd 0xc41048035064a 0x19c00f803311de 0x1ee039807f00fa) (w 0x38c03d80330121 0x164037807300fe 0xbc338802880b3 0x16401b84ef0b4e)))) (q (q (q (w 0xbe00280148053 0xd4192802d0695 0xb6039801f0412 0xb40188a571109) (w 0x16c3e788770fde 0x14041808500f2 0xdb4039807f00ce 0xa401585f300fa)) (q (w 0xae02f8c848053 0xd2c029402d805e 0x22ea01ac01f0072 0x230c01a80e30922) (w 0x3fc65588ab005a 0x1445e802f00be 0x9a016c029001e 0x23ba017c0310046))) (q (q (w 0xc601988eb010e 0x17403b802f00e1 0xdf43b28350805f 0x52440186d30a46) (w 0x9400e80e300c6 0x17cc00f81270696 0xb0c1f183590026 0x1c3928b6506da)) (q (w 0x1bc01681011146 0x23bc01787e30062 0x25c2009c0290066 0x1ac13680210dd2) (w 0xcb41008229044a 0xf8c5b283b50026 0x7c00387250dea 0xb0c016810100de)))))))) (q (q (q (q (q (w 0x3c46d857b1146 0xbc3f180310052 0x12c410803311de 0xcc01885f3000a) (w 0x2e00580ce800f 0xb041f087b50e3d 0x374c141800b0f82 0x14440180270702)) (q (w 0x38c030802300ae 0x124038804705d2 0x1743d980030102 0xb40378029008a) (w 0x2e003803311a2 0x148437d88f513ed 0x14845f882b7055a 0x40403780291042))) (q (q (w 0xcc4518007005a 0x4c60883f28027 0x23ac037800b0fc6 0x1c01988d10a42) (w 0x4c468400b805a 0x2c1da80030fc6 0x23d41f740138066 0x304429083e506fe)) (q (w 0x1f8c00988210a42 0x234400583b50006 0x1c080806f0052 0x2e01988a3005a) (w 0x200c1c0813107c1 0xc0388041076a 0x208400487e300ba 0x40403780050096)))) (q (q (q (w 0xb0c2f988a3005a 0xa4019800b000e 0x1f82003c02b0007 0x2e0018007017a) (w 0xc02f8a7d1691 0x4c02688ec8027 0x1db445a40138006 0x4c003889f119e)) (q (w 0x32ac01681010052 0x1e005800300be 0x17c0038c85103d 0x13400140078006) (w 0x283c49589608017 0x12bc53d85470eb6 0x2f43ec87d50a42 0xb4037800b00aa))) (q (q (w 0x3c0148dc10586 0x17cc01a80e31956 0x2e001805f000e 0x234c46e84911171) (w 0x38c6558029001e 0x17c00385f3006a 0x2a2c44340138006 0x2532004c009080a)) (q (w 0x53c19286d1076a 0x22b457080750402 0x2c02680130012 0xb4080806f003e) (w 0x38c01482c31956 0x17c00385f3006a 0x124440940098006 0x2400588171032))))) (q (q (q (w 0x38c6558029001e 0x17c00385f3006a 0x38c47840038006 0x22c0348000800f) (w 0x2caa000c003000a 0x86407887970b9e 0x13c1928029001e 0xba401c803b004a)) (q (w 0x5c006806d027a 0x1a82004c01b003e 0x61c614806502e2 0x1b4c36f875b029a) (w 0xd340da8d950f6a 0x40400080290112 0xf40218019024e 0x38c01f836d004a))) (q (q (w 0x1b409e82e90072 0x6c00f8017001a 0x1400a80030116 0x200c477800911d6) (w 0xf401988a31042 0x4f417480250086 0x6c00b800d00da 0x6001801f0116)) (q (w 0x203425781b5000d 0x21e43e78881006a 0x21d405e8c850022 0x21dc000805f1956) (w 0x40838003000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  intro h28 h44 h59 h64 h81 h91 h107 h111 h114 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3957,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,Z1659,(R Z2881 u64 64)⟩,⟨⟨Z177,Z4075,Z177,Z177⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u127 Z3294 127)⟩,⟨Z484,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u107 Z2253 107),Z3525⟩,⟨(R (R (R Z670 u69 69) u79 79) u109 109),Z1516,Z2657,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1008,Z1753,(R u121 Z2939 121)⟩,⟨⟨Z265,Z4096,Z265,Z265⟩,(R u85 Z1168 85),Z2011,Z3327⟩,⟨Z505,(R u91 Z1381 91),Z2341,Z3616⟩,⟨Z725,Z1541,(R u114 Z2685 114),Z3881⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,Z1037,(R Z1814 u103 103),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z365,Z4119,Z365,Z365⟩,Z1199,Z2056,Z3420⟩,⟨Z566,(R u91 Z1430 91),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3665⟩,⟨Z791,(R (R Z1579 u27 27) u63 63),(R u101 (R u85 Z2746 85) 101),Z3915⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1866,(R Z3206 u122 122)⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,Z1224,(R Z2164 u122 122),Z3460⟩,⟨Z610,(R u85 Z1481 85),Z2626,Z3762⟩,⟨Z883,(R Z1630 u64 64),Z2803,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3963 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z967 91),(R u101 (R u65 Z1698 65) 101),Z2888⟩,⟨⟨Z181,Z4080,Z181,Z181⟩,Z1128,(R u101 Z1934 101),Z3301⟩,⟨Z491,Z1325,Z2263,Z3564⟩,⟨Z697,Z1520,Z2667,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3987,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1014 u28 28),(R u114 Z1757 114),(R u121 Z2943 121)⟩,⟨⟨Z285,Z4100,Z285,Z285⟩,Z1180,Z2020,Z3335⟩,⟨Z513,(R (R u91 Z1391 91) u123 123),Z2345,Z3620⟩,⟨Z777,Z1545,(R u114 Z2689 114),Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4023,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1041,Z1830,(R u121 Z3138 121)⟩,⟨⟨Z396,(R Z4134 u112 112),Z396,Z396⟩,Z1205,(R u121 (R u107 Z2093 107) 121),Z3432⟩,⟨(R (R Z588 u28 28) u44 44),Z1435,(R u121 (R u114 Z2516 114) 121),Z3689⟩,⟨Z795,(R u127 (R u91 Z1586 91) 127),(R Z2776 u50 50),Z3920⟩⟩,⟨⟨⟨Z151,Z4045,Z151,Z151⟩,(R u21 Z1079 21),Z1870,(R u127 Z3239 127)⟩,⟨⟨Z463,Z4159,Z463,Z463⟩,Z1229,(R Z2169 u122 122),Z3491⟩,⟨Z614,(R u85 Z1493 85),Z2639,Z3810⟩,⟨(R Z906 u50 50),Z1635,(R u127 Z2837 127),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3968 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,Z1723,Z2900⟩,⟨⟨Z185,(R Z4086 u112 112),Z185,Z185⟩,(R u21 Z1132 21),(R u101 Z1938 101),(R Z3316 u112 112)⟩,⟨Z497,(R Z1338 u122 122),(R Z2275 u112 112),Z3570⟩,⟨Z705,Z1530,(R u114 Z2677 114),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3995,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,Z1771,(R (R u59 (R (R Z3024 u27 27) u43 43) 59) u63 63)⟩,⟨⟨Z289,Z4108,Z289,Z289⟩,Z1189,Z2029,Z3352⟩,⟨(R u91 Z541 91),(R u91 Z1422 91),Z2373,Z3645⟩,⟨Z782,Z1550,Z2693,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4029,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1050 21),(R Z1842 u44 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z403,(R Z4138 u112 112),Z403,Z403⟩,Z1216,Z2135,Z3437⟩,⟨Z592,Z1439,(R (R u114 Z2588 114) u122 122),Z3713⟩,⟨Z815,Z1606,(R u114 Z2792 114),Z3926⟩⟩,⟨⟨⟨Z159,Z4065,Z159,Z159⟩,(R u21 Z1083 21),(R u101 Z1892 101),(R u127 (R u111 Z3247 111) 127)⟩,⟨Z472,(R u121 Z1268 121),(R u107 Z2205 107),Z3510⟩,⟨Z619,Z1503,(R Z2645 u123 123),Z3817⟩,⟨(R u114 Z922 114),Z1651,(R Z2855 u103 103),Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3974 u79 79),Z35,Z35⟩,(R Z985 u81 81),Z1749,Z2908⟩,⟨⟨Z189,Z4092,Z189,Z189⟩,(R u85 Z1158 85),Z1957,Z3321⟩,⟨Z501,(R u91 Z1370 91),Z2332,Z3608⟩,⟨Z718,Z1537,Z2681,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4009,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1026,(R u107 Z1799 107),Z3096⟩,⟨⟨Z309,Z4112,Z309,Z309⟩,Z1194,Z2034,Z3397⟩,⟨(R u107 (R u91 Z548 91) 107),(R u91 Z1426 91),(R (R Z2378 u109 109) u112 112),Z3656⟩,⟨Z786,Z1561,(R u37 (R u21 Z2716 21) 37),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),Z1847,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1220,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3452⟩,⟨Z600,(R u21 Z1449 21),(R (R u114 Z2593 114) u122 122),Z3758⟩,⟨(R (R Z826 u79 79) u112 112),Z1620,(R u114 Z2796 114),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z172,(R Z4070 u112 112),Z172,Z172⟩,(R u85 Z1105 85),(R u37 Z1909 37),(R u127 (R u111 Z3257 111) 127)⟩,⟨Z478,(R u121 Z1280 121),(R u111 (R u107 Z2214 107) 111),Z3517⟩,⟨Z630,Z1512,Z2653,Z3829⟩,⟨(R u114 Z927 114),Z1655,Z2871,(R Z3952 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3958,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R u37 (R u1 Z1666 1) 37),(R Z2883 u64 64)⟩,⟨⟨Z178,Z4076,Z178,Z178⟩,(R u85 Z1110 85),(R u37 Z1915 37),(R u127 Z3295 127)⟩,⟨Z486,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u107 Z2257 107),Z3545⟩,⟨Z671,Z1517,Z2664,Z3856⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3979 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1010 u28 28),(R u114 Z1754 114),(R u121 Z2940 121)⟩,⟨⟨(R Z270 u5 5),Z4097,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),Z2016,Z3328⟩,⟨Z506,(R u91 Z1384 91),Z2342,Z3617⟩,⟨Z736,Z1542,(R u114 Z2686 114),Z3895⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4020,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,Z1818,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z378,Z4120,Z378,Z378⟩,Z1200,(R (R Z2058 u103 103) u112 112),Z3424⟩,⟨Z576,Z1431,(R (R Z2459 u47 47) u64 64),Z3668⟩,⟨Z792,(R u91 Z1580 91),Z2753,Z3916⟩⟩,⟨⟨⟨Z141,(R Z4041 u112 112),Z141,Z141⟩,Z1076,Z1867,(R Z3207 u122 122)⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,Z1225,(R Z2166 u122 122),Z3467⟩,⟨Z611,(R u85 Z1482 85),Z2627,Z3763⟩,⟨Z894,(R (R Z1631 u28 28) u64 64),Z2806,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3964 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u101 (R u65 Z1703 65) 101),Z2889⟩,⟨⟨Z182,Z4081,Z182,Z182⟩,Z1129,(R u101 Z1935 101),Z3303⟩,⟨Z492,Z1328,Z2264,Z3566⟩,⟨Z698,Z1525,(R u114 Z2674 114),Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3989,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1015 u28 28),(R u114 Z1758 114),(R u121 Z2944 121)⟩,⟨⟨Z286,Z4103,Z286,Z286⟩,Z1182,Z2022,Z3337⟩,⟨Z517,(R (R u91 Z1392 91) u123 123),Z2346,Z3632⟩,⟨Z778,Z1546,Z2690,Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4025 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1045 21),Z1837,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z400,(R Z4135 u112 112),Z400,Z400⟩,Z1213,(R u121 Z2100 121),Z3433⟩,⟨(R (R Z589 u28 28) u44 44),Z1436,(R u114 Z2577 114),Z3691⟩,⟨Z796,(R u127 Z1588 127),(R Z2778 u50 50),Z3922⟩⟩,⟨⟨⟨Z155,Z4046,Z155,Z155⟩,(R u21 Z1080 21),(R u37 Z1876 37),(R u127 (R u111 Z3240 111) 127)⟩,⟨⟨Z469,Z4162,Z469,Z469⟩,Z1230,(R u111 (R u107 Z2197 107) 111),Z3495⟩,⟨Z615,Z1496,(R Z2641 u123 123),Z3811⟩,⟨(R Z908 u50 50),Z1640,Z2839,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3969 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z979 91),Z1727,Z2903⟩,⟨⟨Z186,Z4089,Z186,Z186⟩,(R u21 Z1140 21),(R u101 Z1939 101),Z3317⟩,⟨Z498,(R Z1339 u122 122),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3591⟩,⟨Z709,Z1532,Z2678,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3999 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,Z1772,Z3052⟩,⟨⟨Z293,Z4109,Z293,Z293⟩,Z1190,Z2030,Z3372⟩,⟨(R u107 Z542 107),(R u91 Z1423 91),Z2374,Z3651⟩,⟨Z783,Z1551,Z2698,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4030,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1052 21),(R Z1843 u44 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z404,(R Z4139 u112 112),Z404,Z404⟩,Z1217,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3439⟩,⟨Z596,Z1440,(R (R u114 Z2589 114) u122 122),Z3715⟩,⟨Z817,Z1608,Z2793,Z3927⟩⟩,⟨⟨⟨Z160,Z4066,Z160,Z160⟩,(R u21 Z1085 21),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),(R u127 (R u111 Z3251 111) 127)⟩,⟨Z473,(R u121 Z1271 121),(R u111 (R u107 Z2207 107) 111),Z3512⟩,⟨Z621,Z1504,(R Z2646 u123 123),Z3823⟩,⟨Z923,Z1652,Z2859,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3975 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,Z989,(R u114 Z1750 114),Z2909⟩,⟨⟨Z191,Z4093,Z191,Z191⟩,(R u85 Z1159 85),(R u37 Z1961 37),Z3322⟩,⟨Z502,(R u91 Z1372 91),Z2333,Z3610⟩,⟨Z719,Z1538,Z2682,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4011,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,(R u107 Z1800 107),Z3097⟩,⟨⟨Z332,(R Z4115 u112 112),Z332,Z332⟩,Z1195,Z2049,Z3399⟩,⟨(R u107 (R u91 Z554 91) 107),(R u91 Z1427 91),(R (R Z2379 u109 109) u112 112),Z3658⟩,⟨Z787,(R (R Z1575 u27 27) u63 63),(R u101 (R u85 Z2736 85) 101),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),Z1848,Z3192⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,(R (R Z2142 u41 41) u58 58),Z3454⟩,⟨Z602,(R u21 Z1461 21),Z2594,Z3759⟩,⟨(R (R Z827 u79 79) u112 112),(R Z1627 u28 28),(R u114 Z2797 114),Z3933⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z479,Z1288,(R (R u107 Z2220 107) u123 123),Z3521⟩,⟨(R Z643 u5 5),Z1513,Z2654,Z3830⟩,⟨(R u114 Z928 114),Z1656,Z2872,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R u1 Z6 1),(R u1 Z6 1)⟩,Z946,(R u37 (R u1 Z1672 1) 37),(R Z2884 u64 64)⟩,⟨⟨Z179,Z4077,Z179,Z179⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u127 Z3297 127)⟩,⟨Z488,(R (R Z1313 u25 25) u58 58),(R u107 Z2258 107),Z3546⟩,⟨Z690,Z1518,Z2665,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1011 u28 28),(R u114 Z1755 114),(R u121 Z2941 121)⟩,⟨⟨(R Z272 u5 5),Z4098,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1170 85),Z2017,Z3331⟩,⟨Z510,(R (R u91 Z1389 91) u123 123),Z2343,Z3618⟩,⟨(R Z746 u47 47),Z1543,(R u114 Z2687 114),Z3896⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1039,Z1819,(R Z3103 u123 123)⟩,⟨⟨Z379,Z4121,Z379,Z379⟩,Z1201,(R (R Z2059 u103 103) u112 112),Z3425⟩,⟨(R Z586 u28 28),Z1433,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3670⟩,⟨Z793,(R u127 Z1583 127),Z2767,Z3918⟩⟩,⟨⟨⟨Z149,Z4043,Z149,Z149⟩,(R u21 Z1077 21),Z1868,(R Z3209 u122 122)⟩,⟨⟨Z460,Z4157,Z460,Z460⟩,Z1226,(R Z2167 u122 122),Z3488⟩,⟨Z612,(R u85 Z1488 85),Z2630,Z3764⟩,⟨Z897,(R (R Z1632 u28 28) u64 64),Z2812,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3966 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z970 91),(R u101 (R u65 Z1704 65) 101),Z2892⟩,⟨⟨Z183,Z4082,Z183,Z183⟩,(R u21 Z1130 21),(R u101 Z1936 101),Z3305⟩,⟨Z495,(R Z1336 u122 122),Z2265,Z3568⟩,⟨Z700,Z1527,(R u114 Z2675 114),Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1016,Z1760,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z287,(R Z4105 u112 112),Z287,Z287⟩,Z1187,Z2025,Z3339⟩,⟨(R (R Z536 u27 27) u43 43),(R (R u91 Z1393 91) u123 123),Z2348,Z3635⟩,⟨Z780,Z1547,Z2691,Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4027,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1046 21),(R Z1839 u44 44),Z3158⟩,⟨⟨Z401,(R Z4136 u112 112),Z401,Z401⟩,Z1214,(R u121 (R u107 Z2106 107) 121),Z3434⟩,⟨(R (R Z590 u28 28) u44 44),Z1437,(R u114 Z2580 114),Z3708⟩,⟨Z797,(R u127 (R u91 Z1592 91) 127),(R u114 Z2790 114),Z3923⟩⟩,⟨⟨⟨Z156,Z4047,Z156,Z156⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨Z470,Z4163,Z470,Z470⟩,Z1231,(R u111 (R u107 Z2201 107) 111),Z3501⟩,⟨Z616,Z1500,(R Z2642 u123 123),Z3813⟩,⟨Z920,Z1646,(R u127 Z2841 127),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3970 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z980 91),(R Z1735 u50 50),Z2906⟩,⟨⟨Z187,Z4090,Z187,Z187⟩,(R u85 Z1156 85),(R u101 Z1940 101),Z3318⟩,⟨Z499,(R Z1340 u122 122),Z2329,Z3598⟩,⟨Z714,Z1533,Z2679,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4003,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,Z1775,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4110,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1191,Z2031,Z3375⟩,⟨(R u91 Z546 91),(R u91 Z1424 91),Z2375,Z3653⟩,⟨Z784,Z1553,Z2700,Z3906⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4031,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1844 u44 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,Z1218,(R (R Z2139 u41 41) u44 44),Z3446⟩,⟨Z598,Z1446,(R (R u114 Z2591 114) u122 122),Z3735⟩,⟨Z820,Z1609,Z2794,Z3928⟩⟩,⟨⟨⟨Z161,Z4067,Z161,Z161⟩,(R u85 Z1103 85),Z1905,(R u127 Z3252 127)⟩,⟨Z474,(R u121 (R u91 Z1274 91) 121),(R u111 (R u107 Z2209 107) 111),Z3514⟩,⟨Z622,Z1507,Z2647,Z3827⟩,⟨(R u114 Z924 114),Z1653,Z2862,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3976 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1001,Z1751,Z2910⟩,⟨⟨Z192,Z4094,Z192,Z192⟩,(R u85 Z1166 85),(R u37 Z1962 37),Z3323⟩,⟨Z503,(R u91 Z1373 91),Z2335,Z3613⟩,⟨Z721,Z1539,Z2683,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4013,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1029,Z1801,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u103 103),Z4117,(R (R (R Z350 u69 69) u79 79) u103 103),(R (R (R Z350 u69 69) u79 79) u103 103)⟩,Z1196,Z2050,Z3415⟩,⟨(R u107 (R u91 Z558 91) 107),(R u91 Z1428 91),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3660⟩,⟨Z789,(R (R Z1576 u27 27) u63 63),(R u101 (R u85 Z2742 85) 101),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),Z1854,Z3193⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,(R (R Z2143 u44 44) u58 58),Z3456⟩,⟨Z603,(R (R Z1470 u25 25) u61 61),Z2613,Z3760⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1628 u28 28) u64 64),(R u114 Z2798 114),Z3934⟩⟩,⟨⟨⟨Z175,Z4073,Z175,Z175⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u127 Z3291 127)⟩,⟨Z480,Z1305,(R u107 Z2251 107),Z3522⟩,⟨(R Z644 u5 5),Z1514,Z2655,Z3831⟩,⟨(R u114 Z929 114),Z1657,Z2875,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3961 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z962 u27 27),(R u101 (R u65 Z1692 65) 101),(R Z2885 u64 64)⟩,⟨⟨Z180,Z4079,Z180,Z180⟩,(R u85 Z1112 85),(R u101 Z1933 101),(R u127 Z3299 127)⟩,⟨Z489,(R (R Z1314 u28 28) u58 58),(R u107 Z2259 107),Z3551⟩,⟨Z694,Z1519,Z2666,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1013 u28 28),Z1756,(R u121 Z2942 121)⟩,⟨⟨Z284,Z4099,Z284,Z284⟩,(R u85 Z1171 85),Z2019,Z3333⟩,⟨Z512,(R (R u91 Z1390 91) u123 123),Z2344,Z3619⟩,⟨(R Z749 u47 47),Z1544,(R u114 Z2688 114),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4022,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1040,Z1825,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z384,Z4122,Z384,Z384⟩,Z1202,(R (R Z2061 u103 103) u112 112),Z3427⟩,⟨(R Z587 u44 44),Z1434,(R (R Z2461 u44 44) u64 64),Z3680⟩,⟨Z794,(R u91 Z1584 91),Z2768,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z150,Z4044,Z150,Z150⟩,(R u21 Z1078 21),Z1869,(R Z3210 u122 122)⟩,⟨⟨Z462,Z4158,Z462,Z462⟩,Z1228,(R Z2168 u122 122),Z3489⟩,⟨Z613,(R u85 Z1490 85),Z2636,Z3784⟩,⟨Z900,Z1634,Z2813,(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3967 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z971 91),Z1712,Z2899⟩,⟨⟨Z184,(R Z4085 u112 112),Z184,Z184⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z3308⟩,⟨Z496,(R Z1337 u122 122),Z2269,Z3569⟩,⟨Z702,Z1529,(R u114 Z2676 114),Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3993,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z1765,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z288,Z4107,Z288,Z288⟩,Z1188,Z2028,Z3351⟩,⟨(R (R Z538 u27 27) u43 43),(R u91 Z1421 91),Z2372,Z3639⟩,⟨Z781,Z1548,Z2692,Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1048 21),(R Z1840 u44 44),Z3178⟩,⟨⟨Z402,(R Z4137 u112 112),Z402,Z402⟩,Z1215,Z2117,Z3436⟩,⟨(R (R Z591 u28 28) u44 44),Z1438,(R u114 Z2586 114),Z3710⟩,⟨Z814,(R u127 (R u91 Z1597 91) 127),(R u114 Z2791 114),Z3925⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,(R u21 Z1082 21),(R u101 Z1890 101),(R u127 Z3246 127)⟩,⟨⟨Z471,Z4165,Z471,Z471⟩,(R u121 (R u91 Z1265 91) 121),(R u111 (R u107 Z2203 107) 111),Z3509⟩,⟨Z617,Z1501,(R Z2644 u123 123),Z3816⟩,⟨Z921,Z1647,(R u127 Z2850 127),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z3972 u79 79) u112 112),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u91 Z982 91),(R Z1737 u50 50),Z2907⟩,⟨⟨Z188,Z4091,Z188,Z188⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z3319⟩,⟨Z500,(R u91 Z1369 91),Z2330,Z3602⟩,⟨Z715,Z1536,Z2680,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R Z1791 u43 43),Z3095⟩,⟨⟨Z308,Z4111,Z308,Z308⟩,Z1193,Z2033,Z3378⟩,⟨(R u107 Z547 107),(R u91 Z1425 91),(R (R Z2377 u109 109) u112 112),Z3654⟩,⟨Z785,Z1556,(R u37 (R u21 Z2710 21) 37),Z3907⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),Z1846,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4149,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1219,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3447⟩,⟨Z599,Z1447,(R (R u114 Z2592 114) u122 122),Z3756⟩,⟨(R (R Z825 u79 79) u112 112),Z1614,Z2795,Z3929⟩⟩,⟨⟨⟨Z164,Z4068,Z164,Z164⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R u127 (R u111 Z3253 111) 127)⟩,⟨Z475,(R u121 (R u91 Z1277 91) 121),(R u107 Z2211 107),Z3515⟩,⟨Z628,Z1511,Z2652,Z3828⟩,⟨(R u114 Z925 114),Z1654,Z2869,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3977 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1002,(R u114 Z1752 114),Z2911⟩,⟨⟨Z193,Z4095,Z193,Z193⟩,(R u85 Z1167 85),(R Z1983 u47 47),Z3325⟩,⟨Z504,(R u91 Z1375 91),Z2340,Z3615⟩,⟨Z723,Z1540,(R u114 Z2684 114),Z3879⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,Z1036,(R u107 Z1811 107),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u103 103),Z4118,(R (R (R Z352 u69 69) u79 79) u103 103),(R (R (R Z352 u69 69) u79 79) u103 103)⟩,Z1197,Z2053,Z3417⟩,⟨Z565,(R u91 Z1429 91),(R (R Z2457 u44 44) u47 47),Z3661⟩,⟨Z790,(R (R Z1578 u27 27) u63 63),(R u101 (R u85 Z2745 85) 101),Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),Z1865,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,Z2161,Z3458⟩,⟨Z609,(R u85 Z1475 85),(R Z2617 u49 49),Z3761⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1629 u28 28) u64 64),Z2799,Z3935⟩⟩,⟨⟨⟨Z176,Z4074,Z176,Z176⟩,(R u85 Z1108 85),(R u37 Z1912 37),(R u127 Z3292 127)⟩,⟨Z481,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u107 Z2252 107),Z3524⟩,⟨(R (R (R Z668 u69 69) u79 79) u109 109),Z1515,Z2656,Z3832⟩,⟨(R Z930 u81 81),Z1658,(R Z2880 u64 64),Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
