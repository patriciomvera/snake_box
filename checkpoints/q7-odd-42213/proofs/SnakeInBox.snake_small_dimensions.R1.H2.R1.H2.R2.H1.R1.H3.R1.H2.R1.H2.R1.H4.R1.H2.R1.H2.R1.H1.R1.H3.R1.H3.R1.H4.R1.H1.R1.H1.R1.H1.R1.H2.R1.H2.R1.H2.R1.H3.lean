import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1881794 : Store4 := (node (node (node (node (node (lf 57349) (lf 14430134471) (lf 3359067) (lf 57349)) (node (lf 123708011454623) (lf 57731273498665) (lf 86871887822876) (lf 123708011454623)) (node (lf 104465954168982) (lf 8892402629997261095088) (lf 123158187999296) (lf 104465954168982)) (node (lf 6912860231) (lf 3326211) (lf 6912860231) (lf 6912860231))) (node (node (lf 1677860873) (lf 12839492372788972978204) (lf 3309933) (lf 1677860873)) (node (lf 10920940892388331929636) (lf 136904835916005) (lf 98966650126366) (lf 10920940892388331929636)) (node (lf 136902151184553) (lf 140754200363192) (lf 126459138850916) (lf 136902151184553)) (node (lf 1794253) (lf 3211559) (lf 1794253) (lf 1794253))) (node (node (lf 30238247673875) (lf 69825364418591) (lf 3473785) (lf 30238247673875)) (node (lf 7449485359) (lf 139104396091621) (lf 1966192) (lf 7449485359)) (node (lf 139101174472861) (lf 210015244501054) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449747535) (lf 3506487) (lf 7449747535) (lf 7449747535))) (node (node (lf 117658348617879) (lf 15839568068) (lf 125353990062096) (lf 117658348617879)) (node (lf 1482805) (lf 140203907735759) (lf 105565196386356) (lf 1482805)) (node (lf 105565935550622) (lf 141304224751809) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510223377) (lf 3457353) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 2483200005) (lf 1761433) (lf 3318163) (lf 2483200005)) (node (lf 55528357437477) (lf 66527500754985) (lf 100066027552796) (lf 55528357437477)) (node (lf 101717107974297) (lf 2048210) (lf 136352327729216) (lf 101717107974297)) (node (lf 12027736550504854511622) (lf 3514795) (lf 12027736550504854511622) (lf 12027736550504854511622))) (node (node (lf 1543675923) (lf 16980353181) (lf 3309935) (lf 1543675923)) (node (lf 101166882300040) (lf 136904835915945) (lf 126454441230366) (lf 101166882300040)) (node (lf 9150449853405299277976) (lf 2072701) (lf 131956831289446) (lf 9150449853405299277976)) (node (lf 6241787981) (lf 3424553) (lf 6241787981) (lf 6241787981))) (node (node (lf 30238247673863) (lf 140202699514015) (lf 3219847) (lf 30238247673863)) (node (lf 1450033) (lf 138554573168844) (lf 98967321215016) (lf 1450033)) (node (lf 35738356244535) (lf 1153061709118423230) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449862223) (lf 3375425) (lf 7449862223) (lf 7449862223))) (node (node (lf 1261021641035644936) (lf 1612349146718330950) (lf 92369177608216) (lf 1261021641035644936)) (node (lf 103366442524820) (lf 139654084813006) (lf 131953475846196) (lf 103366442524820)) (node (lf 175926223028272) (lf 141303956250817) (lf 175926223028272) (lf 175926223028272)) (node (lf 1761491) (lf 3195211) (lf 1761491) (lf 1761491)))) (node (node (node (lf 4765048839) (lf 136354475983000) (lf 3490145) (lf 4765048839)) (node (lf 10773348927599370608644) (lf 8121032805) (lf 125354795368476) (lf 10773348927599370608644)) (node (lf 101717107875993) (lf 1024101) (lf 131955757547606) (lf 101717107875993)) (node (lf 1477237857751449668) (lf 3277079) (lf 1477237857751449668) (lf 1477237857751449668))) (node (node (lf 15944596496389) (lf 53332690001999) (lf 3457393) (lf 15944596496389)) (node (lf 385069) (lf 136905372803241) (lf 1376296) (lf 385069)) (node (lf 35738222026781) (lf 1153060609606910140) (lf 138554572243056) (lf 35738222026781)) (node (lf 14027432133) (lf 3195179) (lf 14027432133) (lf 14027432133))) (node (node (lf 47832446984211) (lf 193520556818512) (lf 3441023) (lf 47832446984211)) (node (lf 35737416605737) (lf 62129856897103) (lf 123156577386536) (lf 35737416605737)) (node (lf 69823350956087) (lf 141304359002353) (lf 69823350956087) (lf 69823350956087)) (node (lf 1712209) (lf 3522881) (lf 1712209) (lf 1712209))) (node (node (lf 50029725442067) (lf 15973810407) (lf 117657945423896) (lf 50029725442067)) (node (lf 1499191) (lf 13577312605488510992432) (lf 105565330604086) (lf 1499191)) (node (lf 1613893) (lf 9482761497348356702400) (lf 1613893) (lf 1613893)) (node (lf 1613973) (lf 3342667) (lf 1613973) (lf 1613973)))) (node (node (node (lf 2751537159) (lf 53332555816989) (lf 3424615) (lf 2751537159)) (node (lf 10847144907794660253702) (lf 66528037642281) (lf 138548935098396) (lf 10847144907794660253702)) (node (lf 106115288703129) (lf 25233924200) (lf 131956428636256) (lf 106115288703129)) (node (lf 1477237857751433224) (lf 3473689) (lf 1477237857751433224) (lf 1477237857751433224))) (node (node (lf 10537345173) (lf 69825498701855) (lf 3252619) (lf 10537345173)) (node (lf 4094009381) (lf 68727060930661) (lf 1753174) (lf 4094009381)) (node (lf 68723839311925) (lf 2089087) (lf 139654889193596) (lf 68723839311925)) (node (lf 15906480269) (lf 3326251) (lf 15906480269) (lf 15906480269))) (node (node (lf 84023517546408279781031942) (lf 59930162274341) (lf 83572547584016) (lf 84023517546408279781031942)) (node (lf 62125695639569) (lf 13503584177088541343790) (lf 136350717116456) (lf 62125695639569)) (node (lf 106115691372703) (lf 141304358969537) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510223437) (lf 3342661) (lf 6510223437) (lf 6510223437))) (node (node (lf 88521357631633) (lf 1908841) (lf 131951596797976) (lf 88521357631633)) (node (lf 170427993604118) (lf 141303419363565) (lf 131953610063926) (lf 170427993604118)) (node (lf 15369609413) (lf 3227907) (lf 15369609413) (lf 15369609413)) (node (lf 188022797295686) (lf 3424599) (lf 188022797295686) (lf 188022797295686))))) (node (node (node (node (lf 155655) (lf 999917328870719638) (lf 3277149) (lf 155655)) (node (lf 88521223381137) (lf 66528037642343) (lf 1277980) (lf 88521223381137)) (node (lf 12752183446) (lf 9445818464107209818288) (lf 125357211287616) (lf 12752183446)) (node (lf 6912925767) (lf 3350935) (lf 6912925767) (lf 6912925767))) (node (node (lf 2751602697) (lf 16980353243) (lf 3211631) (lf 2751602697)) (node (lf 10920940888539839889416) (lf 128108608659625) (lf 100066161770526) (lf 10920940888539839889416)) (node (lf 136901614182553) (lf 17114833147) (lf 131956697071716) (lf 136901614182553)) (node (lf 1794255) (lf 3227943) (lf 1794255) (lf 1794255))) (node (node (lf 47830433718291) (lf 105785658223678075989245982) (lf 3506553) (lf 47830433718291)) (node (lf 4228243495) (lf 139104396091597) (lf 2031736) (lf 4228243495)) (node (lf 139100905971869) (lf 1720444884026638398) (lf 139100905971869) (lf 139100905971869)) (node (lf 6375989319) (lf 3522871) (lf 6375989319) (lf 6375989319))) (node (node (lf 1253401) (lf 129757943210180) (lf 85772107743256) (lf 1253401)) (node (lf 33538661720085) (lf 140203773452495) (lf 123157382692916) (lf 33538661720085)) (node (lf 139650863194294) (lf 141304224686305) (lf 139650863194294) (lf 139650863194294)) (node (lf 62128917192721) (lf 3490121) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 4630683653) (lf 2040033) (lf 3375457) (lf 4630683653)) (node (lf 29139809902597) (lf 7047274537) (lf 105563585773596) (lf 29139809902597)) (node (lf 136901614297269) (lf 1024121) (lf 138551351017536) (lf 136901614297269)) (node (lf 127008023109831) (lf 3547567) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1220629) (lf 1826911) (lf 3342703) (lf 1220629)) (node (lf 127555698294953) (lf 136905372803301) (lf 131951999451166) (lf 127555698294953)) (node (lf 4228358203) (lf 68726792364093) (lf 136354877866086) (lf 4228358203)) (node (lf 7315529805) (lf 3457321) (lf 7315529805) (lf 7315529805))) (node (node (lf 47830433718279) (lf 1843297) (lf 3416479) (lf 47830433718279)) (node (lf 35737416622121) (lf 138554371768524) (lf 100066832859176) (lf 35737416622121)) (node (lf 69823350956091) (lf 1153061708313116862) (lf 69823350956091) (lf 69823350956091)) (node (lf 100949364644900102929432590) (lf 3440961) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 153933305790472) (lf 1612345848116068390) (lf 98966247473176) (lf 153933305790472)) (node (lf 12349513876) (lf 139654017630414) (lf 136351522422836) (lf 12349513876)) (node (lf 175926223011888) (lf 141303956119745) (lf 175926223011888) (lf 175926223011888)) (node (lf 1794259) (lf 3244363) (lf 1794259) (lf 1794259)))) (node (node (node (lf 1122313) (lf 6376104027) (lf 3514795) (lf 1122313)) (node (lf 56628003282983) (lf 66527500738601) (lf 126454307012636) (lf 56628003282983)) (node (lf 136901614297257) (lf 1024053) (lf 138552827412566) (lf 136901614297257)) (node (lf 1477224662940811272) (lf 3375385) (lf 1477224662940811272) (lf 1477224662940811272))) (node (node (lf 29139004497941) (lf 69825498701911) (lf 3482023) (lf 29139004497941)) (node (lf 163831125229612) (lf 1080992019110461608) (lf 1474612) (lf 163831125229612)) (node (lf 68723839311931) (lf 1153060609606779068) (lf 139654083887216) (lf 68723839311931)) (node (lf 15906513101) (lf 3244331) (lf 15906513101) (lf 15906513101))) (node (node (lf 47830836371463) (lf 193520556802128) (lf 3473791) (lf 47830836371463)) (node (lf 62126769446957) (lf 69826572574799) (lf 125355600674856) (lf 62126769446957)) (node (lf 69823350956079) (lf 141304359002337) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510223439) (lf 3547567) (lf 6510223439) (lf 6510223439))) (node (node (lf 51131384569877) (lf 15571148998) (lf 123155503644696) (lf 51131384569877)) (node (lf 34638307581975) (lf 13577312605488510795824) (lf 123157516910646) (lf 34638307581975)) (node (lf 6778626117) (lf 3162371) (lf 6778626117) (lf 6778626117)) (node (lf 120960373522580) (lf 3359055) (lf 120960373522580) (lf 120960373522580)))) (node (node (node (lf 22541666164741) (lf 68725987057741) (lf 3457383) (lf 22541666164741)) (node (lf 10847144912193109417990) (lf 7584161833) (lf 139648446742556) (lf 10847144912193109417990)) (node (lf 136902151184565) (lf 17249018089) (lf 136354475212896) (lf 136902151184565)) (node (lf 647245) (lf 3490073) (lf 647245) (lf 647245))) (node (node (lf 12147957909) (lf 69825364451415) (lf 3375481) (lf 12147957909)) (node (lf 7315234853) (lf 62129722662989) (lf 1835104) (lf 7315234853)) (node (lf 35738221912093) (lf 69826438225983) (lf 35738221912093) (lf 35738221912093)) (node (lf 1695823) (lf 3391797) (lf 1695823) (lf 1695823))) (node (node (lf 100615985504407) (lf 129757943210180) (lf 85771570872336) (lf 100615985504407)) (node (lf 62126769446929) (lf 13503584176538181550126) (lf 138549740404776) (lf 62126769446929)) (node (lf 140200686117047) (lf 141304358904001) (lf 140200686117047) (lf 140200686117047)) (node (lf 7583965261) (lf 3227975) (lf 7583965261) (lf 7583965261))) (node (node (lf 106113677910173) (lf 62129454243941) (lf 136349643374616) (lf 106113677910173)) (node (lf 12752191671) (lf 132507192107185) (lf 136351656640566) (lf 12752191671)) (node (lf 15302492357) (lf 3252619) (lf 15302492357) (lf 15302492357)) (node (lf 188022797295638) (lf 3473751) (lf 188022797295638) (lf 188022797295638))))) (node (node (node (node (lf 141838207991812) (lf 1843415) (lf 3211615) (lf 141838207991812)) (node (lf 123708011454609) (lf 7584161895) (lf 92369446043676) (lf 123708011454609)) (node (lf 106115288719541) (lf 9445818464106941382832) (lf 126456722931776) (lf 106115288719541)) (node (lf 5839052807) (lf 3449251) (lf 5839052807) (lf 5839052807))) (node (node (lf 2751668233) (lf 16980386013) (lf 3244399) (lf 2751668233)) (node (lf 10920940892388331929608) (lf 136905372803303) (lf 105563719991326) (lf 10920940892388331929608)) (node (lf 7084382990303170461848) (lf 16980599003) (lf 136354743648356) (lf 7084382990303170461848)) (node (lf 14631420108) (lf 3309863) (lf 14631420108) (lf 14631420108))) (node (node (lf 30238650343447) (lf 123710025097375) (lf 3539321) (lf 30238650343447)) (node (lf 7449468967) (lf 139104127590605) (lf 2064508) (lf 7449468967)) (node (lf 138551351550108) (lf 1153061709118554334) (lf 138551351550108) (lf 138551351550108)) (node (lf 7449731143) (lf 3211583) (lf 7449731143) (lf 7449731143))) (node (node (lf 13745439023113) (lf 1892455) (lf 86871619387416) (lf 13745439023113)) (node (lf 1387141674136010772) (lf 139654084813030) (lf 125356405981236) (lf 1387141674136010772)) (node (lf 1581121) (lf 141304224686273) (lf 1581121) (lf 1581121)) (node (lf 101553901350691461298487312) (lf 3539273) (lf 101553901350691461298487312) (lf 101553901350691461298487312)))) (node (node (node (lf 2617319431) (lf 1843353) (lf 3440993) (lf 2617319431)) (node (lf 55528894308389) (lf 66528037642341) (lf 117658213859356) (lf 55528894308389)) (node (lf 106115288719529) (lf 991333) (lf 139650862661696) (lf 106115288719529)) (node (lf 14362984647) (lf 3383707) (lf 14362984647) (lf 14362984647))) (node (node (lf 15944596496403) (lf 53332690034775) (lf 3375473) (lf 15944596496403)) (node (lf 127555161366664) (lf 132506789388457) (lf 136350046027806) (lf 127555161366664)) (node (lf 1548349) (lf 141304224653501) (lf 139653412798566) (lf 1548349)) (node (lf 6241755205) (lf 3506473) (lf 6241755205) (lf 6241755205))) (node (node (lf 47832447000599) (lf 1585320401457348688) (lf 3359103) (lf 47832447000599)) (node (lf 62125695688745) (lf 1957999) (lf 105564391079976) (lf 62125695688745)) (node (lf 35738356211759) (lf 1148555359906676926) (lf 35738356211759) (lf 35738356211759)) (node (lf 16040714439) (lf 3473729) (lf 16040714439) (lf 16040714439))) (node (node (lf 153933305774088) (lf 13208364209916567142438) (lf 100065759117336) (lf 153933305774088)) (node (lf 12617949332) (lf 1974385) (lf 138550545711156) (lf 12617949332)) (node (lf 9445602264933595545760) (lf 9482770506746634698944) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14698602707) (lf 3260747) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 22541666164743) (lf 1558297154291458074) (lf 3539297) (lf 22541666164743)) (node (lf 56628540153895) (lf 7047258153) (lf 131951865233436) (lf 56628540153895)) (node (lf 136901614297241) (lf 827445) (lf 125359358771296) (lf 136901614297241)) (node (lf 1477237857080344584) (lf 3408153) (lf 1477237857080344584) (lf 1477237857080344584))) (node (node (lf 29138736029701) (lf 53332690001951) (lf 3506545) (lf 29138736029701)) (node (lf 3288703013) (lf 1117024664621465768) (lf 1490998) (lf 3288703013)) (node (lf 35738221977645) (lf 1139548160517701820) (lf 138555109113976) (lf 35738221977645)) (node (lf 15906480325) (lf 3260715) (lf 15906480325) (lf 15906480325))) (node (node (lf 47832447049751) (lf 9445746397716005126304) (lf 3506559) (lf 47832447049751)) (node (lf 35737416572945) (lf 69826572574767) (lf 126455112319016) (lf 35737416572945)) (node (lf 69823350956063) (lf 141304359002305) (lf 69823350956063) (lf 69823350956063)) (node (lf 7583965263) (lf 3178821) (lf 7583965263) (lf 7583965263))) (node (node (lf 8117414157133615890572) (lf 130857454854342) (lf 125354526933016) (lf 8117414157133615890572)) (node (lf 170428463505446) (lf 13577312605488242360368) (lf 125356540198966) (lf 170428463505446)) (node (lf 6778560517) (lf 3187075) (lf 6778560517) (lf 6778560517)) (node (lf 1761367) (lf 3211601) (lf 1761367) (lf 1761367)))) (node (node (node (lf 1677795333) (lf 53332555702301) (lf 3506535) (lf 1677795333)) (node (lf 1384489) (lf 8121032745) (lf 1294366) (lf 1384489)) (node (lf 101716973658265) (lf 17249018041) (lf 138553498501216) (lf 101716973658265)) (node (lf 181425459019852) (lf 3522841) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 12147990677) (lf 52232909938719) (lf 3424633) (lf 12147990677)) (node (lf 7315365933) (lf 62129722662957) (lf 1867876) (lf 7315365933)) (node (lf 68723839311901) (lf 210015244632158) (lf 68723839311901) (lf 68723839311901)) (node (lf 5436465223) (lf 3359031) (lf 5436465223) (lf 5436465223))) (node (node (lf 118209782161559) (lf 15839592677) (lf 1179664) (lf 118209782161559)) (node (lf 132504104607913) (lf 140203907735783) (lf 139649252048936) (lf 132504104607913)) (node (lf 140200686117023) (lf 141304224751857) (lf 140200686117023) (lf 140200686117023)) (node (lf 62128917192781) (lf 3375433) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 123705863954589) (lf 66527500755045) (lf 138548666662936) (lf 123705863954589)) (node (lf 104465954168982) (lf 141303419347121) (lf 139650191573046) (lf 104465954168982)) (node (lf 1630279) (lf 3260675) (lf 1630279) (lf 1630279)) (node (lf 188022327394326) (lf 3490135) (lf 188022327394326) (lf 188022327394326))))) (node (node (node (node (lf 1409359877) (lf 2040023) (lf 3293535) (lf 1409359877)) (node (lf 29140078370853) (lf 8121032807) (lf 98966515908636) (lf 29140078370853)) (node (lf 101717107974313) (lf 2056403) (lf 131954281152576) (lf 101717107974313)) (node (lf 56630687883271) (lf 3482023) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 92919001391241) (lf 16980353229) (lf 3285391) (lf 92919001391241)) (node (lf 10920940892388331913224) (lf 132506789404841) (lf 125354929586206) (lf 10920940892388331913224)) (node (lf 9150449853405433594008) (lf 17114816731) (lf 139653278580836) (lf 9150449853405433594008)) (node (lf 5436448837) (lf 3375401) (lf 5436448837) (lf 5436448837))) (node (node (lf 47830836387863) (lf 140202833862815) (lf 3187075) (lf 47830836387863)) (node (lf 7449600047) (lf 131957302001868) (lf 2080894) (lf 7449600047)) (node (lf 1564735) (lf 1153061709118554302) (lf 1564735) (lf 1564735)) (node (lf 5302181903) (lf 3277119) (lf 5302181903) (lf 5302181903))) (node (node (lf 153933305790484) (lf 61029808136231) (lf 1245208) (lf 153933305790484)) (node (lf 12617973941) (lf 131957436235982) (lf 126455917625396) (lf 12617973941)) (node (lf 175926223028284) (lf 141304224555201) (lf 175926223028284) (lf 175926223028284)) (node (lf 132506252353743) (lf 3162443) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 2617434119) (lf 2039961) (lf 3473761) (lf 2617434119)) (node (lf 55528088969221) (lf 7584161893) (lf 123155772080156) (lf 55528088969221)) (node (lf 136902151184567) (lf 991285) (lf 125358687682646) (lf 136902151184567)) (node (lf 5436399625) (lf 3277077) (lf 5436399625) (lf 5436399625))) (node (node (lf 29138736029715) (lf 69825498701915) (lf 3441009) (lf 29138736029715)) (node (lf 127555698237576) (lf 136904835899561) (lf 139648580960286) (lf 127555698237576)) (node (lf 35738222026805) (lf 1153060609606910172) (lf 136355548954736) (lf 35738222026805)) (node (lf 7315628109) (lf 3522857) (lf 7315628109) (lf 7315628109))) (node (node (lf 47830836371475) (lf 193520556818524) (lf 3383707) (lf 47830836371475)) (node (lf 62126769446959) (lf 69826572574823) (lf 117659019165736) (lf 62126769446959)) (node (lf 35738356211743) (lf 141304359002361) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040845519) (lf 3506497) (lf 16040845519) (lf 16040845519))) (node (node (lf 10268893333) (lf 130857454854342) (lf 105563317338136) (lf 10268893333)) (node (lf 103366442524820) (lf 13577312605488510992464) (lf 139650057355316) (lf 103366442524820)) (node (lf 9445602264933595480224) (lf 9482770504547611443392) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1810629) (lf 3293515) (lf 1810629) (lf 1810629)))) (node (node (node (lf 1677795335) (lf 1810525) (lf 3359079) (lf 1677795335)) (node (lf 56627600613383) (lf 8121098345) (lf 136349911810076) (lf 56627600613383)) (node (lf 106115288703145) (lf 2039929) (lf 126458870415456) (lf 106115288703145)) (node (lf 1477237857751449608) (lf 3424537) (lf 1477237857751449608) (lf 1477237857751449608))) (node (node (lf 10182836931262867980292) (lf 69825498701903) (lf 3539313) (lf 10182836931262867980292)) (node (lf 7315267629) (lf 1941613) (lf 1572928) (lf 7315267629)) (node (lf 35738221977629) (lf 1153060608667254972) (lf 139654620758136) (lf 35738221977629)) (node (lf 15906611405) (lf 3309867) (lf 15906611405) (lf 15906611405))) (node (node (lf 47832446984199) (lf 1876069) (lf 3539327) (lf 47832446984199)) (node (lf 62126769446953) (lf 13503521126143398363182) (lf 131952670539816) (lf 62126769446953)) (node (lf 96114251522628260181950494) (lf 141304358969585) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 62128917192783) (lf 3227973) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 52231030431767) (lf 15973802182) (lf 126454038577176) (lf 52231030431767)) (node (lf 170428463505430) (lf 13577312604388730732592) (lf 126456051843126) (lf 170428463505430)) (node (lf 1459221259950268420) (lf 3195139) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 52232641372183) (lf 3359063) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 2751537157) (lf 68725987057693) (lf 3539303) (lf 2751537157)) (node (lf 26940786663433) (lf 132506789404901) (lf 92369580261406) (lf 26940786663433)) (node (lf 136901614280873) (lf 16712016057) (lf 139653010145376) (lf 136901614280873)) (node (lf 1695949) (lf 3309861) (lf 1695949) (lf 1695949))) (node (node (lf 1237015) (lf 69825364418639) (lf 3449251) (lf 1237015)) (node (lf 3288719399) (lf 13429788191944442740780) (lf 1884262) (lf 3288719399)) (node (lf 139101174472885) (lf 210015244632126) (lf 139101174472885) (lf 139101174472885)) (node (lf 6376005711) (lf 3424567) (lf 6376005711) (lf 6376005711))) (node (node (lf 118209782210711) (lf 15571132612) (lf 92368640737296) (lf 118209782210711)) (node (lf 132503030800529) (lf 132507192058063) (lf 100067638165556) (lf 132503030800529)) (node (lf 140200551833759) (lf 141304224751841) (lf 140200551833759) (lf 140200551833759)) (node (lf 7584096337) (lf 3424585) (lf 7584096337) (lf 7584096337))) (node (node (lf 123705863954577) (lf 7047274597) (lf 139648178307096) (lf 123705863954577)) (node (lf 12349530262) (lf 9445818464107210014896) (lf 117660629778496) (lf 12349530262)) (node (lf 5839118407) (lf 3293443) (lf 5839118407) (lf 5839118407)) (node (lf 1540282755446259734) (lf 3539287) (lf 1540282755446259734) (lf 1540282755446259734))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a29dc18303f1 0x4b409b83350452 0xe5c21f840c8a7b 0xe341fb81fe8a7f) (w 0x8d42a0c06b0726 0x151608c80e88a87 0x9aa2a3c44f07ed 0xe1e1fd83870836)) (q (w 0xe4c1dec44f0779 0xcfa1fdc06701ee 0x151c1c9441b859e 0xd022a4c06b03f6) (w 0xe161fc838508a2 0xcba2a5c05501ed 0x113c226454d8646 0xd841af85008a9f))) (q (q (w 0x14741b5850a86bf 0xd54199436b86be 0xd3c28545518646 0xd84286435986b2) (w 0xfa21acc3590a72 0xc8c19945538892 0x155e09f85508aab 0x1566237847d08fe)) (q (w 0x11342adc44f0815 0x14dc1aa85088abb 0x3f229ac3590a6a 0x156c1fb40fd82be) (w 0x10422afc1f90ab7 0x15861e784118826 0xc8c198456384a2 0x159e0a883408acb)))) (q (q (q (w 0x15522b4c44f0791 0xec243456b86a6 0x85c15b83348adb 0x15c616083368adf) (w 0x13a22b9c03b09dd 0x102c12845758076 0xedc20483ee8aef 0x7e22bcc0b3033a)) (q (w 0xe0c1dc41c7838e 0x51c0b443b98166 0x15b601c856c8af7 0x15f6264811109bd) (w 0x15f408e81090995 0xeee22583ba8afb 0xf4225c14301d1 0x5a42b4844c8aff))) (q (q (w 0x15a608f8320889b 0xf2c21ec43f0879 0x105e22784168b03 0x7ea1dbc3b70165) (w 0x102c1c6c38d07ee 0x12d22c1c25107ef 0xc4423a458581fe 0x16260a880f48b0f)) (q (w 0x11d22c5c3c902cd 0xff40fc458d862a 0x8cc07a83c10712 0x10fc1fc438982a2) (w 0x163e0fc845107f3 0x10341efc43f07bd 0x9442c9c1970b23 0x165e19183448b2b))))) (q (q (q (q (w 0x3d4228843f077d 0x8c22c43bf8682 0xecc21c83788047 0x77c2bb4599800a) (w 0xcb40f880ee8b37 0xea22cec25d04be 0x85c0f943a9887e 0x167e11981f883e7)) (q (w 0xe022d0c15102d1 0x104c1fe43818706 0xc9418443838782 0xff60ef82508783) (w 0x94a2afc55f049d 0x156c12745a383be 0xe0e1c180f88b4b 0xf8a2a1c0470a85))) (q (q (w 0xeb61d683e38826 0xa6c0ef80a5032e 0xe2c1ce45a781ae 0x16a601f806a873b) (w 0x122d5c1d104a5 0xb2a1bcc37b06f2 0x6ce17f83050366 0xeba165c3b90855)) (q (w 0xe2c1e142ff8716 0x77c14d8196860b 0x2ca1c5c02506f7 0x42c07543af8b32) (w 0xf0e2c882528773 0x6521d9c3b30165 0xa54291442b804a 0xfae1f5819c8b33)))) (q (q (q (w 0x16b60ef802509ad 0x103c218c4330861 0xd3c1ab85308b5f 0x14e41ae85328b63) (w 0x10cc1f045b18b62 0x1b42d9c39907c3 0x122dac02506f6 0xeaa1b9c37506e6)) (q (w 0xe0c0fe43758866 0xeae024806a8707 0x10ce046825f0a05 0x167a1cbc43f072d) (w 0xd1a2d2c2330b4a 0x52c16545b78646 0xcf41a080c705ae 0x16e600e806c8597))) (q (q (w 0x140a2ddc31509e9 0x102c12745bd862a 0x1706012806a8b7f 0x9422e1c15f0699) (w 0x1aa2adc1ff0ab6 0x8cc26e45b38b66 0x154c20245c5899e 0xc82202c243033a)) (q (w 0x6d412e45538216 0xadc17845c784be 0x9040aa83408b93 0x173601280a48b97) (w 0xb3c19e45cf8536 0x10fe21f84508ba3 0xba22e9c2a104e5 0x10b417a42e9839a)))))) (q (q (q (q (q (w 0x175e01d80ea8bab 0x3fa20cc43f0831 0x5f4139443f807e 0x176e11283368bb3) (w 0x12198c2c10661 0xa4c29143818702 0xb3c17845dd8532 0xf461e983d08bbf)) (q (w 0x11e21e9c18304d5 0x5a206cc45901b2 0x554226445987a2 0x16c07e444d8b96) (w 0x9fc1e940fd8212 0x71e11f81c687a7 0x121bfc37f0009 0xdf4002437786ee))) (q (q (w 0xdf61d880b2800b 0x672059c3b50165 0xfa40ce43b187ce 0xf9e1f6819c876b) (w 0x6721f4c3ef0339 0xfcc0e5419d87e2 0x85620082148397 0x8520e5c44f0395)) (q (w 0x104c1cd4215889e 0xec622383b08737 0xdf21bbc44906ed 0x11241da437d8892) (w 0xe8e21c83a2876b 0xf6a1ebc43907ad 0x109c00243db8872 0x2ce21380b2800b)))) (q (q (q (w 0x101a1f3c42707cd 0x10241bf43ed8812 0xfa620483e886ff 0x3da1f7c14f0a95) (w 0xfce22b83f1860a 0x1392200c58102cd 0x9c2203c30d061e 0xadc29e440985ba)) (q (w 0x109e096816a8827 0x66221cc1df0331 0x25c1d743c38786 0xc8c1a440938126) (w 0xadc16682f0875f 0x11260208378888f 0xbba227c22f0681 0xc4036453d8576))) (q (q (w 0x94c2b782f68a97 0x1ac07980a48adf 0xe42052c2ff073a 0xafa02cc059000a) (w 0x3da079c3e90842 0x8bc12740418082 0x13f40ae84a2857f 0x5640ad84ae8723)) (q (w 0x41407343918722 0x128e01e80ec8843 0xe3a257c15d075d 0x86415f4005800a) (w 0xe3e1868526857f 0x9aa2f0c30d0a05 0x6dc19945e3812a 0x1796016837e836f))))) (q (q (q (q (w 0xeba2f3c2cf04d1 0x72417745e986aa 0x12602484488bd7 0x1082224c355095d) (w 0x4fc2514421827e 0x41608280e88bdb 0xda2f7c15f075d 0x4fc0824005800a)) (q (w 0x4161ce8444806f 0x8822f8c13f01cd 0xf9c1bc8403005a 0x4fc07645f387d6) (w 0xd060a583408beb 0x17de1a883550a0d 0x17dc28683650a65 0x142c1ad85388bef))) (q (q (w 0xc621adc5f70a62 0x14e60358105820a 0x17de0a3812d02cd 0xcf22fcc025032d) (w 0x17ee11b82510382 0xeaa251c1430945 0xc3425e4015802a 0x17f61f184428757)) (q (w 0x16060b585810631 0x15522ffc05f0205 0xfc081455586a2 0x32c06883b68c03) (w 0x9442c881988c07 0xf1e1e381568b23 0x94a302c3d102cd 0x4ec1db45938b26)))) (q (q (q (w 0x18261d584c28c0f 0x159a305c3410af1 0x3da2b3c40b0a9e 0xb3419e460d877a) (w 0x182610386088c1f 0x3da308c1710329 0xa94204461382a2 0x8dc11783e88c2b)) (q (w 0x3d618280f4845f 0x1592121c2130485 0xa6c2cc4617869e 0xe5c2d480fe8b33) (w 0x5a22d4c1690796 0x85c1274619814a 0x18661e886188c37 0x1b430ec53f04a1))) (q (q (w 0x188601e84828c3f 0x692311c3110979 0x54430643c18782 0x18341e481688c1b) (w 0x6dc30b462582a2 0x93c2ae833c836f 0x143c18885128abb 0xb0c113854c8c4f)) (q (w 0x18a630484b88a9b 0x116022814f01ed 0x6640c880170311 0x7040de82688313) (w 0x70621182d8837b 0x94216cc4110885 0xd8c19741e183c2 0x18b6160832e8c57))))))) (q (q (q (q (q (q (w 0x93a131c2b704c5 0xa3426b43f787ee 0x604134428d89a6 0xb3c1a142d185a2) (w 0xbd42d782528c5f 0x18ce14384d48c63 0x135a264c30f0991 0xa941904635852e)) (q (w 0x18e611a82508c6f 0x96a31dc2ab0641 0x18f615b825b8542 0x15460a082290aa1) (w 0xc8231fc2a104e1 0x12c1c046418542 0x6740fd86438086 0x5fc0e381ca8c8b))) (q (q (w 0x7f20e3c54705a6 0xf740cb41cb8a8e 0x191e02681fc87bb 0xe1611981510709) (w 0xc621f8c3f107fd 0xc8c1a643ff852e 0xd1616e83448c93 0xcd22fec5fd0329)) (q (w 0x151c323464b8452 0xd3c1d7464d8876 0x1946160825c8c9f 0x184a329c43b0631) (w 0xf7c1e54655809a 0x196606b82f48caf 0xe2232dc151067d 0x46c1904389812a)))) (q (q (q (w 0x4de09b85808cbb 0x15c232fc235049d 0xd44197466186c6 0xc82197c3230582) (w 0x1996152866386ba 0x97a333c10701d5 0x4e40b3466983e2 0x9d616e82748273)) (q (w 0x42c335c03d01d5 0xb4614282d08cdb 0x19be0a08365066d 0xa1e14382970a51) (w 0xef4338c04d01ed 0x19d611981fa8ce7 0x150e01281830a85 0xcf233bc22b03f5))) (q (q (w 0xb742db46798466 0x7460e882508cf7 0x85c15b812d0669 0x78c12982f70b02) (w 0x8ac1a540db81b6 0xd5c19041e3859a 0x19fe0ef82f48cfb 0x632340c3690641)) (q (w 0x9cc0e6c271039a 0x6e60dc82c68d07 0x134342c3850ce9 0x1a2601f81fa8d0f) (w 0x19ea345c3570c6d 0x9f4135467b86a2 0x9ee13d85e684d7 0x71a0dbc323036d))))) (q (q (q (q (w 0xd3c0db41c7847e 0x9f61558650836f 0x17920e3c1d5038d 0xa7431945e58062) (w 0x8e01280228bcf 0xc82319c1b900e9 0xac4331468d8226 0x60c02181fc8d1f)) (q (w 0x1a4e158868c8d23 0x9a234ac2af0155 0x13403442698306 0x7f60c181fc80d3) (w 0x24234bc05101f1 0x4642eb4091816a 0x1a6618684c28233 0x15602a824103f5))) (q (q (w 0x3ca120c34f0b2d 0x2de17782f5016e 0x7ea2cbc23b0679 0x15e211ec047047a) (w 0x17ba34dc23b047e 0x11c035469d86a6 0x9440d4824e8d3f 0x81c10784708d43)) (q (w 0x1a961ae86928d47 0x10921f3c3e70805 0x7140c282d706f2 0xc020e2c53b0b3e) (w 0x181422b42eb85d6 0x5ac0a486028603 0x5fc0fc440382ce 0x41c0734605847e)))) (q (q (q (w 0x30606082d68d4f 0xdea354c29f04e1 0x13431246ab82fa 0x8cc1c281fe8c4b) (w 0x3d607a8444870b 0x16e088805b0201 0x14ea088c1830395 0x2542c446ad8a8e)) (q (w 0x29a2c4c445060a 0x116421b46af8116 0x162418c44598cfe 0x38e071816a8b13) (w 0x1154358c41107f9 0x1ace11982cf0cf2 0x1340a883f30685 0xdfc1d243f38466))) (q (q (w 0xe1413383be8d6b 0x1340a883f30466 0x11441fc853a84cf 0x15e21dfc2330cf2) (w 0x174215dc2bd0576 0x12215ec1830b1e 0xf640bb43f3803a 0x34405343f98702)) (q (w 0x61c13540898112 0x6b41294187812e 0x662135c1d90332 0x1ac42214199804a) (w 0x19e60b981908b1f 0x36026800d01f1 0x64235bc2170b45 0xeda35cc1bf0386)))))) (q (q (q (q (q (w 0x194a35dc1530296 0x153c2e84653882e 0x100620083188ba3 0x6fe0e481bf05e9) (w 0xd020e4c2470d39 0x1432123c19d0476 0x140427884a50392 0x29c05f809a8683)) (q (w 0x17bc286409b8146 0x29a051c4f1094a 0x72427740b98172 0x137c25084ed09c6) (w 0x13e407e84aa817f 0x1c00480a689db 0x5b60ac816c8013 0x129a13ac29f04e9))) (q (q (w 0x13d428a85270392 0x12240a084f08d3b 0x1afe0ad84b68d7b 0x1402360c2c104c1) (w 0x17a2361c36306ca 0xd9c28f415b82b6 0xd541a985008bd3 0xd4c2f4850c86a7)) (q (w 0x13c42e184a486a7 0x1aa2252c32306aa 0x640ca42dd85ba 0x25413645e9830a) (w 0x14602880f684db 0x13ba354c07302cd 0x112625084e10892 0x131c26082dd097d)))) (q (q (q (w 0x33417b42dd897a 0x3a2066c2ef05b6 0xbda250c4f30212 0x5341db46c581ae) (w 0x15540dc83348d8f 0x1d60a1832300ea 0x1ee283807b0929 0x97a0dcc6bf0691)) (q (w 0x4d41db46c98546 0x4cc2bc412f825e 0x4ce0998400876f 0x127a365c06101fd) (w 0x1b3626d84cb0392 0x144061c0c30131 0xdc28e40518d2e 0x1084262403789e6))) (q (q (w 0xd8c0f382548a3b 0x5b60a0816c83cf 0x130a0d4c1a90321 0x1a0a12ac4b30772) (w 0x16bc17a43b98552 0x3f411a84ac8b5f 0x1b3e154832081fb 0x19a1c3c3870c8d)) (q (w 0x9140f34647809a 0x71c0bf83dc83cf 0xf761b1862c848b 0x1b4616082ad04b9) (w 0x6de0db82c70c2d 0x5a2369c3610641 0x4441c946d5819e 0x147628e84b68223))))) (q (q (q (q (w 0x193c0a383f103f9 0x9ee0c1827a87e3 0x5aa131c17104c5 0x18f22b0c2530ac2) (w 0x1a3231ec2ef02e2 0x10c417b468d855e 0xd9c119851a8daf 0x1b6619485090a6a)) (q (w 0x14da363c1490d8d 0x12b411582330bde 0xba431f46db846a 0x1b7e36884c08dbb) (w 0x13d2307c60f04e1 0xeba370c4f70542 0x73e1918347039e 0x12ac24a807b02d9))) (q (q (w 0x5b60be85d280f7 0x12c414986510979 0x1774146429384f2 0x27414984c0851b) (w 0x56407d42938532 0x9c416f81a48bbb 0x972161c2c3064a 0xb9c2db46e3853e)) (q (w 0xb4c2ea45b7839e 0x4ba2eac1d5038e 0xeb421c46e5819e 0x5aa003c0070012) (w 0x45c2f843ad8ac6 0xa0e14185de822f 0x142161c2a50585 0x75412240038006)))) (q (q (q (w 0x91613f826880a3 0x1b2a034c02500d1 0x3c412a858500de 0x42c07080fb02be) (w 0xa6c145852880df 0xa84171827084ab 0x158e08480ea85c7 0xa2626882890a2d)) (q (w 0x177e14e829109a5 0x12c22f8c29d0c69 0x17642cf42938526 0xb0437145d98a8e) (w 0x1b9e20484c68c6b 0xb2a148c2910979 0x82c27146e98a9e 0x12f418a84b28dd7))) (q (q (w 0x1bbe18a85228ddb 0x1bc6297820b0a31 0x1494379c20b0a29 0xc5437946f5862a) (w 0x13040b685b48de7 0x5f4308416d84fa 0xf842e9825f0def 0x94150806d0732)) (q (w 0x5b413e86f10536 0x5b625884c30dda 0x8ac119864f08fd 0x10440b48251028e) (w 0x10dc21a86f187a2 0xa6c0ef82cd05ea 0x11cc23c863f01ae 0x11ec234820b04fa)))))))) (q (q (q (q (q (q (q (w 0x9420b6c6ed02da 0x43c2dd42f58b5e 0x16be2de83610642 0x137c270810f0da5) (w 0x56c29345af8b5e 0x1054128822b0466 0x940ef806d073a 0x1bbc2de85bb062a)) (q (w 0x8cc11a844882b7 0x77c30f84498456 0xa940ad84e9004a 0x14020adc16d0b5e) (w 0xc8410584f3021e 0x1baa1b5c32906d6 0x19a0adc15b0de6 0x8d402382510a7e))) (q (q (w 0x8ac11980a28a7f 0x141c0ef853f0c3e 0x187a051c2a106d6 0x77c05183590466) (w 0x12c41948507004a 0x193a051c2a106d6 0x8ac11984fd0722 0x940ef853f0c3e)) (q (w 0xd84190810f09f2 0xa841b5827d0146 0x28e0b684b102b6 0xd8419082a10b19) (w 0x11ac236846f021e 0x842051c16d0146 0x28c261415b83ea 0xa74082806c8147)))) (q (q (q (w 0xc3c26f4105804a 0x28c08284c882db 0xdae18784e086b3 0x13ba1c8c18f0b3d) (w 0xa7418c44df861e 0x163618784e88a7f 0xd64235c30f08d5 0xd4428f40a38146)) (q (w 0x1b940b4435986c6 0x9822cfc6bb02ce 0x138a162c2c502f2 0x7d41dc45af861e) (w 0x2ce05983c68b77 0x28e05185bb0985 0x1b3a161c2c30665 0x12ca1e3c12106c2))) (q (q (w 0x34c35d45bd861e 0x28e2de80a28c3f 0x5aa303c1310c0d 0x19d230fc1670c3e) (w 0x177436546d38a8e 0x187c058812e8bbb 0x19e22cfc37f0b3e 0x7dc11d83e903b6)) (q (w 0x101c31a84e88c3f 0x191c1cd844307fe 0x28a33cc0a3061e 0x82c28446cb8c8e) (w 0x1b2c1c983bd0c26 0x1b2e33c80a3009a 0x1402372c04d0719 0xef42a386130cea))))) (q (q (q (q (w 0x13436586470726 0x82c26146138146 0xbbc15d85248d97 0x2aa375c2790546) (w 0x104c17946ef8192 0xb3437586ef02d6 0x84c1158231069a 0x14bc0ef85a304a2)) (q (w 0x146c29b83230cf6 0xe6421880f1024e 0xe7420a839b079e 0x19c40a68149028e) (w 0x1b2c3238393077a 0x49e05186790c26 0x147c179c6770c9d 0x6140d68192869b))) (q (q (w 0xe8c0ec809904a6 0x8b411883b30af2 0x39405a816a8327 0x64c0fd40b5826a) (w 0xecc1d18099001a 0x8ac1fe400d809a 0x99405a800c81cb 0x5340a4804d01f2)) (q (w 0x51c026834d0ce2 0xf3c20a81270ce2 0xeec1de854707c2 0xe4c1cc839b073a) (w 0x1b2c04e8647072a 0x3605186790c26 0x19ec11583fd0a0d 0x105433881470692)))) (q (q (q (w 0x19c1c9839d077a 0x14d4280850d0646 0xca430986cb001a 0x360518679009a) (w 0x130a05ac2330dc9 0x3633c800d078e 0x13a2093c04d07f5 0x51c33d83af01ca)) (q (w 0x1054277834f024e 0x19c1c9839d016a 0x34275820b09c6 0x3633c80a3009a) (w 0x82c072c6790985 0x64e0e685d2824f 0x14ca0e6c5150542 0x149c13e85d30d56))) (q (q (w 0x51c0e6867505e6 0x151c1f083150ce2 0x941c98399077a 0x1340fa84b100d2) (w 0x49c07280a3001a 0x77c362400d8966 0x3600684668147 0xbba072c2a30d05)) (q (w 0xc3c2614127852e 0xd36187851a85e7 0x692071c0e3014d 0xc54248439582f2) (w 0xd4025859e8777 0x54c0e243fb805e 0x74c3228597089e 0xe342cd41c58466)))))) (q (q (q (q (q (w 0x104e17984b2871b 0x12ea275c58f07fd 0x151c33a858f8416 0x184e35883ce8b3f) (w 0x104a327c3fb0466 0x8cc2df45bb8b76 0xdd41e780e28b7f 0xa6c03583990736)) (q (w 0x146433ac0d7004a 0x2340e646798416 0xea4268829b014e 0x7d403283fb0796) (w 0x134406b8413001a 0x146428084d10cf2 0x16ec209800d0416 0x73413e86f4839b))) (q (q (w 0xfea0e6c413062e 0x8cc26684d70c26 0x9ac0e2825087f7 0x71611983e30822) (w 0x140a309c64f0981 0x26c04684330542 0x164420a817105fe 0x77c14d83a104a2)) (q (w 0xfec309850706ee 0x8cc017803504ca 0xfee36980650096 0x944219c1df0981) (w 0x3411983fb0816 0xfee0e685bb0826 0x164603580250961 0x23604682950135)))) (q (q (q (w 0x99425884bd0d6a 0xe9c2c8804b00ca 0xa9413e85d90726 0xd420981cd07f6) (w 0x7362dd800d005e 0x183a1d3c10f01fd 0xe9c265808d0dc2 0x77c128841505fe)) (q (w 0x1ea046c23304ca 0xe8404684f9021e 0x11c025806506ee 0xd42a7859f007e) (w 0x163c1b08165005e 0x8cc1fe402f8066 0x163c01784c10816 0xd6161866e805f))) (q (q (w 0x43c24486bd0452 0x5941b0802f0cca 0x340198413039a 0x163c209402f8b76) (w 0x8cc05a859a80cb 0x1ec342850680f7 0x15da046c3c7009a 0x942a441cd816a)) (q (w 0x8cc026807b09ae 0xbc2098065011a 0x2361e384b680cb 0xd7411481410069) (w 0x234092827d0776 0x194332858f0d0a 0x3c400680330826 0xbe259802f009a))))) (q (q (q (q (w 0x120201ac14b0c05 0x122424d848f0392 0x23606385c880cb 0x38e1e882ff01c5) (w 0x10541c581f704a1 0x35c33a80e307ca 0x38e14d802503be 0x120a092c02f098d)) (q (w 0x187403540338066 0x9f615286e68283 0x12c2124c2490481 0x12dc26083b901c6) (w 0x12ec0fa80330aa2 0xbc092827d0416 0x168a006c2f3001a 0x12ca017c3ff05b2))) (q (q (w 0x2ec0794033801a 0xde402981fa8177 0x7fc00785a680a7 0x1a007c1850032) (w 0x119a003c29b0016 0x35c09b400b8066 0x77c06b83ac8033 0x2c106834c8067)) (q (w 0x138c106800a824b 0x496005820f024a 0x4de03686ad0725 0xeaa0c2c13f0965) (w 0xb0e19181850662 0xfba16cc30d0a41 0x7ac18442f3877a 0xb8412441eb834a)))) (q (q (q (w 0x12fc12284bc8493 0xd362d981968663 0x7bc1ca83250c59 0xb0431f825b05be) (w 0x60c04a838283df 0xb7e107846884b7 0x12c21c1c20f08cd 0x96e1c1804d04b6)) (q (w 0x96c1d3c615097d 0x7d403784b484b7 0x39a037c25b062e 0x12dc08dc13f0236) (w 0x89419784de84b7 0xeee04a83d2875b 0x134a1f7c03b0a89 0xcbc26343fb861a))) (q (q (w 0x7fa209c22507fb 0x7fe0c18547087e 0xe1a212c3a30849 0x155c2de443f812a) (w 0x60c1c34481844a 0xc3429144e3812a 0x6e402386768a8b 0xc8c19c84f10682)) (q (w 0x135c14284d48373 0xa2c271425584aa 0x100e30384028683 0x7642a8c21d04a5) (w 0x15de06581688aaf 0x12da201c403029a 0x15da2c8c0e10586 0x4fc264457782a6))))))) (q (q (q (q (q (q (w 0xb0c277459b8ae2 0x131a161c30f09c2 0x15c2161c2c30b22 0x186c18784b7030a) (w 0x8cc18c84430822 0xeac258829d0586 0x10440e883028587 0xc642c084430192)) (q (w 0x10ec2a7833d059a 0xff414982330632 0x7461608571025a 0xc0a170c2e1098d) (w 0x110c06484110b56 0xb8414983190b02 0x88c10b82c1034a 0x88e0e8812d044e))) (q (q (w 0xb041118565098d 0x5f413785e68447 0x10f418c82790b4a 0x93c2ae840d059a) (w 0x74410b82230466 0x74625d83ab0586 0x5403380310be5 0x4fc2f04015809a)) (q (w 0xfbc1084223880e 0x88c18b81f5080e 0x35c2a242238bc2 0x11141e8816b0962) (w 0x88c096828d0632 0xc8c1c7422783a2 0x93c10b826f8666 0xb0e18c84430822)))) (q (q (q (w 0x3cc2bc80c705e1 0xca409d830d05c3 0x35c18c84410862 0x77411682310256) (w 0x1594223834a8607 0x8a412983030936 0xb0c115826f042e 0x35c2c08169028e)) (q (w 0x104422283d10a8a 0xc6422084310886 0x1512137c3fb051a 0x9bc11982c389d6) (w 0x88e0e88223044e 0x744283813f0b19 0x9be1878448844f 0x13ac137813f096d))) (q (q (w 0x7442604227844e 0x8d4257849c84df 0x110c208824f0456 0xc8c19982170632) (w 0x89c258826f0532 0x8d42754227896e 0x89e11384c68607 0x9ba19ec23309d5)) (q (w 0x89e113823309d6 0xfa21c7c0e70965 0x104435082bf0bf6 0x1aec21d84430a9e) (w 0x1604200831901a2 0xa642c043fd8466 0x89c258829981ae 0xcca223c26f025a))))) (q (q (q (q (w 0x104426e83230d6e 0x93a224c3190886 0xadc10b82f103c6 0x78e19185650666) (w 0x8c411681dd05c1 0xcce10b824f04a6 0x64277857301d9 0x12be06b814703c6)) (q (w 0x8a419b82b70145 0x51c0f184af0936 0x31c05940a381ae 0xadc01582f10c8e) (w 0x13bc199833701da 0x95c19480190276 0x28c23f812b073a 0x51c0f182990606))) (q (q (w 0x35c22283d102d2 0x110c20884410862 0x128c26f40198632 0x51c0f180190936) (w 0x104422283d102d2 0x110421880d70886 0x89c11184490632 0x7442f8826f088e)) (q (w 0x6625d826f067a 0x1b1a051c03b0941 0x2ce0b5816701a6 0x4b430380cf0add) (w 0x8b40e8c3e90166 0x77c27585570462 0xe442a5864483c7 0xafc35082510bf6)))) (q (q (q (w 0x181c04683348447 0x2362c08169025a 0x4b41f481dd0add 0x1542046c581011a) (w 0xf403a422783ba 0x13c02940758452 0xf9c110404f83f6 0x886119822280a7)) (q (w 0x56e125831702b5 0x92c00c83650bc1 0x13a409f83ee8447 0x88c2758523062a) (w 0x9bc275850684df 0xd54293426f8446 0xc0e119830d0a06 0x9be125801904de))) (q (q (w 0xcce00f81750871 0x8a611486330c95 0x8861ad822108f1 0x9360ee821d0499) (w 0x101a00dc01b0a95 0x17ec00a84f50842 0xd54293824f057e 0x934186850308ea)) (q (w 0x11141ce83290442 0x104421d854f0a8e 0xc0c14683190886 0x10ec2a785fa802b) (w 0x1482110c4430822 0x17b4293800b0ba2 0x148c281849106aa 0xa3418c843b061a)))))) (q (q (q (q (q (w 0xfec111826f002a 0x64181824b0032 0x13b427440158496 0x15dc15f860a8447) (w 0x4ec1e8854f0822 0x111421d84430442 0x886119831907fa 0x128c272424d8bbe)) (q (w 0x149c1268491061e 0x54125801906a2 0x5aa126c30d07f6 0xc62137c13b01a2) (w 0x1a84206843d0bbe 0xd442938233049a 0x936186824b0032 0xf4410b82190119))) (q (q (w 0x10c42218411088a 0xb82046c3190882 0x75c046824f045a 0x4b409d81310ade) (w 0xc8c194829902d2 0x6418b816506de 0xc3429180d70496 0x11141e883fb002a)) (q (w 0x110421884430822 0x236126828d0632 0xe601c80830451 0xf14272813506f9) (w 0x13403c815700ea 0x14c11e81fb094e 0x124419c8329049e 0x1d427240838256)))) (q (q (q (w 0xfa4253812f00f2 0x11d4041822d046a 0xadc17880c70072 0x4b42b7864b03ae) (w 0xf4406b829902d2 0x118421d8547088a 0x148c220843101b6 0xc8c18c84430822)) (q (w 0xdbc1fd808d0922 0x92c00c831702ca 0xc34126828d002a 0x1b140d782528073) (w 0x1044218803903ba 0x148c18c84430882 0x54186824d051a 0x1714275401587f6))) (q (q (w 0xd9426b81f506aa 0xe61258019099a 0x92c00c8365096d 0x1e627584c080eb) (w 0xdec0c8801f02ed 0x2c4079408383be 0x20c0c180cd05b6 0xec41da83d50846)) (q (w 0xd6c041c1df016e 0xf8c22084310466 0xca412b83190886 0x1e603c8231045a) (w 0x10c422183e30105 0x1e2046c3190882 0x6400a803900ea 0x129426340758496))))) (q (q (q (q (w 0x33421183770d2e 0x17a400f809f0306 0x8ac0cd826b0322 0xb3417b81ad046a) (w 0x77412981af05de 0xca4350823306b6 0xf8c208843100ea 0x11142218441060a)) (q (w 0xe412580190632 0xf5201cc039053a 0xc3c273407586e6 0x13a42ba856280f3) (w 0x7c356809b0116 0xfac1d2804f0002 0xcbc27c84d707d2 0xd0a000c2350a8e))) (q (q (w 0x14ec0aa844d0182 0x7e2a7854709ba 0x88435686e30a59 0xb041f48429003e) (w 0x8640e9800106de 0x197c31c84eb042e 0x92c18b823505e6 0x10ec22282ff02ca)) (q (w 0xc6422184110aae 0x100c18782228003 0xcbc26b801f87d2 0x155c22283d1002a) (w 0xe4127821909d6 0x110c208825103a6 0x884263404f8632 0x155c01c804f0962)))) (q (q (q (w 0x13e18c84430822 0xb342e181e30995 0x135c24f81df016e 0xf4401c82570652) (w 0x10c42218411088a 0xcbc19183190882 0x23400f409f802a 0x95c194832f013e)) (q (w 0x11141e88039002a 0xc6422184110aae 0x8b411882330456 0x13c11984c7009e) (w 0x13e1a884c0803f 0x93c0ef8233098e 0x400f821704a6 0xe400a824b0032))) (q (q (w 0x618c84430822 0x7e125804f0031 0x1602027c63509a9 0x131c16580d10172) (w 0x7e429d818f009e 0x111417f801503a6 0xc5c0b2836f0a8e 0x10ec2a7824b0032)) (q (w 0x110c20882510072 0x131a00ac01f0632 0x5600f80150466 0x1b14258401f89d6) (w 0x77c1298053035e 0x7c118822d0652 0x110c2088039002a 0x418c84410862))))))))) (q (q (q (q (q (q (q (q (w 0x17ca000c29302b6 0x4642034015843a 0x12fc15386e6803f 0xc6421d80010d5a) (w 0x26421282d68073 0x15c062853b0c0a 0x54430680f50686 0x151c000809d0bc2)) (q (w 0x7c18c843b0a9e 0x178201cc03905da 0x175c259401f803e 0x4187809d0afa) (w 0x53436a40398072 0x13e1f480b30c0e 0x1b7a01cc0390585 0xe601c800109d6))) (q (q (w 0x2ba02bc11d0895 0x124c013811d0546 0x12ca013c45b090e 0x15fc248408d8232) (w 0xd2c16683308133 0x15540968167028e 0x27e1a88323068a 0xf4c1da80c50381)) (q (w 0x76425f84bd048a 0xd1404f821704a6 0x131c176832306a2 0x8b411882330456) (w 0x105c22283d10072 0xc6422184110876 0x155c0e8409f803e 0x47404c40b183be)))) (q (q (q (w 0xc3427285230162 0x8b411880010646 0x104422283d10072 0xc6422084310886) (w 0x131c04f830f003e 0x12ca00fc0390466 0x6440c1802700ae 0x2c42b68053035a)) (q (w 0x36c12983230652 0x110421883e30982 0xf4436884430822 0x23425b8319088a) (w 0x8c4116801f061e 0x9e19180010072 0x13bc2b9811d01d5 0xc3c3688433004e))) (q (q (w 0xe41198001003e 0xe411a849c803f 0x12d40af805a804f 0x9e00f8001004e) (w 0xc3c27785730ccd 0x400f802709fa 0x2ca00fc0390466 0x13a013c3e9025e)) (q (w 0x1340fe4039844e 0xbbc0d7805280af 0x7e00f815a80a7 0x110c208805304a5) (w 0x13f2029c4410862 0x374055405b8d66 0x266143801e811b 0x1b7c00fc291003d))))) (q (q (q (q (w 0x26604c800105da 0x404c80e5003d 0x16241ac400183ea 0x11dc1dd8474803f) (w 0x100204cc46908da 0x7c361409f82a2 0x64268828909e6 0x83400fc0010a2e)) (q (w 0x166c26640b188d6 0x2e627184a88167 0x20413081e70729 0x2c405980b906d6) (w 0xc6421d854700aa 0xb0431585e7064a 0xd8c1d583ad044a 0x11ba02ac16d003e))) (q (q (w 0x1334278850509c6 0x176c02a813f041a 0xeac16085e706c6 0x5c42154055803e) (w 0x2c60c1842a8103 0x27c26584f708da 0x5c418c844307c6 0x154209820d04c2)) (q (w 0xd8c2ed812d0bce 0x7e1d582c1003e 0x7940bb80d50d5d 0xed41f583f507ae) (w 0x8ec0ca8197034e 0x42d74055847e 0x2e600084ba813f 0xd2060c02b0209)))) (q (q (q (w 0x1b4200816b0bca 0xc64222839d07a2 0x9430886c0806b 0x11ac26484070306) (w 0x83418c844307c6 0x1782062c5e70172 0x7e00f80c50842 0x984040c1830101)) (q (w 0x1984059813f08de 0x110c1f1801f0582 0x894062820d0632 0x12fc2f380b906c6) (w 0x15602a853a803f 0x79c010807f08bd 0x1b040b88395032a 0x1354234849f0306))) (q (q (w 0x2ce11283dd064a 0x124a011c07f0045 0x17a40f3803500fa 0xe5404084a9004a) (w 0x2cc235826102e2 0xeb409683250b96 0x101c160866107ba 0x10ec221854f07c6)) (q (w 0x2e4112820d0632 0x91a03ec01f0bce 0x5d40de80930702 0x69c0c383d30112) (w 0x5dc025807480ff 0x1fc248801b00d6 0x1a4405885f9034e 0xbfc1ce8183004a)))))) (q (q (q (q (q (w 0x153c20b8547088a 0xc6422183e30876 0x79c011819480eb 0x8e23b84650306) (w 0x124c01285e90069 0xe5425880230102 0xc9413085cb02e2 0x19841ee8413025a)) (q (w 0x153c1f183ab0582 0x83418c843b0886 0x179c00f807d0946 0x9a200fc0b9044a) (w 0x194c1364023882e 0xac0828472806b 0x4fc01a80370146 0xd4c28082cf013e))) (q (q (w 0x60c26880190652 0x60c2f140198002 0xd421380a2806b 0xf4406b800108e6) (w 0xc6421d8417088a 0xd40318210806b 0x134428c8019013e 0x17c400081f50a2e)) (q (w 0x9a200cc317003e 0x8a01ac4dd059e 0xc6421d8023859e 0x120426f84c1006f) (w 0x6e4286407d8be2 0x83423784e3006e 0x141c18c843b0a8e 0x1e42f8800100fa)))) (q (q (q (w 0x1e62648019003e 0xd4c28280370a0d 0x403c807d86ce 0x1e600c801f0be2) (w 0x3640a3808502dd 0xb3c141833f0192 0x130425880c10ab2 0x176c15b832901da)) (q (w 0x10c421d854f027e 0x89410683190882 0x7c2f8801900f2 0x403e84b7097e) (w 0x1e600c801f0be2 0x9434f830d0d39 0x11141ce807509c6 0xfec10684670632))) (q (q (w 0x17c400084070946 0x1d603c8019003e 0x72a03ec20d08d5 0xca432686cd008e) (w 0x105c26b80350876 0x14ca01ac1830876 0x13e425581c900aa 0xfe202ac18309d2)) (q (w 0x29c05f80970116 0x15406b80370b9e 0x2c42fc869f034e 0x1a4401a84e3004a) (w 0x95c00083290306 0x151c22282ff073a 0xc6422183e30876 0x6403c807500fa))))) (q (q (q (q (w 0x11a201bc01f0be2 0x83423c4055841a 0x1fe213856a80fb 0xf44112820d08fe) (w 0x5aa040c0d7088a 0x165c0d580f3017a 0xb3c0e382830cb2 0x15403e80d70102)) (q (w 0x11141e882570652 0x1104218843b0a9e 0x190c1ec40558632 0x1f600d806b02ee) (w 0xa0c05385970175 0x19406b81d5059e 0x1a7c0d3807d092a 0x138c01280b10bf2))) (q (q (w 0xf8c2188055006a 0x11041ce82ff0a9e 0xc64222843b0886 0x95c00083290306) (w 0x17c403a80370946 0xd603c8019003e 0xb6201bc61f0c0d 0x89403f4055806a)) (q (w 0x83423b406581ae 0x66203ac019006a 0x1a2203fc6c504c6 0x52c0a981010d36) (w 0x195427b8169028e 0x59409484e7010e 0x20626a806301ae 0x15dc2f485e50c0d)))) (q (q (q (w 0x124c03e810502d6 0x1fc0ed80810946 0x14b403a8025014e 0x10c402a825700ca) (w 0xe7417f854707c6 0x110c22083d1060a 0x35c18c84450876 0x1e401a84d50a52)) (q (w 0xc5c2f882b50032 0x45c2594019803e 0x18201ac30f003f 0x12d426381030392) (w 0x119c10680b880ab 0xc3c00f84b680c3 0x151c02b401f8032 0x11e02381fc80af))) (q (q (w 0xe941bb85e50b71 0x51c02a40658742 0x7d4353812d02ce 0x15c02380bf096a) (w 0x2e403180010652 0x10ec2a3844507a2 0x8c26040478632 0xc6421d830f008e)) (q (w 0x7c00c83ab0da2 0xeac368828700c2 0x39a00cc4bf0032 0x16e41bf401f884e) (w 0x409240238bca 0xe7403440018032 0xc642fa84450056 0xa4c2588467096e))))))) (q (q (q (q (q (q (w 0x11e05c8001041a 0xca4023851d0969 0x2440b540478002 0x8c096809b073e) (w 0x12c02680ed00ca 0x6c035802b005a 0xf441ce82ff020a 0xc640128483088a)) (q (w 0xa4c25884670946 0x834070825704ca 0xeac05c80470002 0x7d434140018032) (w 0xeac00082a30037 0xd9428440018032 0xaf4283401986ba 0x14bc36c82bc8047))) (q (q (w 0x6419485350a56 0x8cc0118504808f 0x14d4023835f06c2 0x137200cc0190652) (w 0x13542e284d7057a 0x130a011c1f509a2 0x16c27c40478002 0x15e07185b480ab)) (q (w 0xd7423f86b308f1 0x157a02dc47b069e 0xc4321819d0432 0x1362034c13700c3) (w 0x51c2c5407585be 0x4b403cc0fb03fe 0x1fe1c1804680fb 0x74c0ec80690a81)))) (q (q (q (w 0x10fc27d86db0b2a 0x136424b8281004a 0x60c000851b0a4a 0x20603f86ed0946) (w 0xe12042c06f09b9 0x4b40734087809a 0x21c265810b00f2 0x60c26880850466)) (q (w 0x1bc263407984b6 0x10fc034848880df 0x16540ec81d30a82 0x940c1828b0466) (w 0x21408580fe810b 0x1bc1198541007e 0x9437684a30306 0x20403f80790976))) (q (q (w 0x1bc420e40798dda 0x2640ef80d7083e 0x1d423c847308de 0x154c08d820f0002) (w 0xfc203fc2b30dda 0x77c026855b0456 0x134426b80230996 0x8b400a40818306)) (q (w 0x16542c980070462 0x169c0ef85b5012e 0x13cc27c848901ae 0x204012843f09e2) (w 0x11c08d855300fe 0x128c03c82550566 0x1e60c186ed0652 0xec084807d01d1))))) (q (q (q (q (w 0x128c03484968077 0x15042ca81d303b2 0x13ec01d847b004a 0x14dc14082330712) (w 0xd4428d852509b2 0x640c186ed06ba 0x1b12034c00100f2 0x10b4050819104b2)) (q (w 0x107420b82ff07c6 0x60c04a83bb083e 0x3f401d407d81ae 0x1f427d403b8002) (w 0xd340af860080fb 0x11ec2a18025095a 0xdbc0ef807d0076 0x146c29284d90a5e))) (q (q (w 0x640b281830dda 0x1a412a800100f2 0x16e02d84728077 0xe4c24a806100d9) (w 0x7fc0e981d903be 0x1860c185950a82 0xc42c980970029 0x126c0ef85b50b4e)) (q (w 0x8cc118822d0982 0x1840c180250652 0x9402a810b0afe 0x1aa00ac183087e) (w 0xf8c2bb816b006e 0x107424783d1073a 0xaf4028857f083e 0x147c08580d704f6)))) (q (q (q (w 0x5428a84f30a32 0x83c02d8025087e 0x95401d834f0046 0x60c03c801900d2) (w 0x182a00ac6ed0002 0x5425f401983a6 0x8e0a58578802b 0x11a018c2330a91)) (q (w 0x85200ac0150416 0xde415d80710432 0xecc00783330d8a 0x4c42a383df0862) (w 0x103420782d50276 0x94417a80330816 0x35c2ea823303be 0x8ac17a400f852a))) (q (q (w 0xc8c1a383af059a 0x102c0bf86e8806f 0x8cc14a82510b2a 0x146374840a8077) (w 0x1562bb860702cd 0x94415f80cb0031 0x104405380890aae 0xf2c1e7854f0752)) (q (w 0x15200cc2950792 0x14415f83e90d76 0x8cc01d81d303b2 0x712028c26f0077) (w 0x642a3854f011e 0x8cc14a83c9079e 0x1460288019804a 0x15623380250061)))))) (q (q (q (q (q (w 0x13427a80510911 0x119c028c0250086 0x154c176826500aa 0x1561ae82a50016) (w 0x15403a86870995 0x2c2a984a30002 0xd7400a82a5041e 0x2c03780470976)) (q (w 0x15600a8047041e 0x10e43628259014d 0x14cc02dc1df01ae 0xf841ba85990a4e) (w 0xdd402d40618862 0x20a02dc43107c2 0x16c12881c3045a 0x9ac26081df0716))) (q (q (w 0xe741f08431082a 0xca4026806b0732 0x15ea034c0250b32 0x35c02d8037079a) (w 0x13e427a84fd03be 0xde012859900d2 0x12f200fc3cd003d 0x130406b801f00b6)) (q (w 0x166401280370216 0x11c258800b08ce 0x7e25d801500aa 0x7e00f820f008d) (w 0x128c01bc20f0015 0x1be2b3825080d3 0xde00a8037008d 0x8cc073812d0065)))) (q (q (q (w 0x9402880308067 0x12c401984c080a3 0x11d400784628067 0x3c244407188f2) (w 0x14406b862509ea 0x42c258800f80e2 0x99401b820f0066 0x11c02a8069003e)) (q (w 0x3ea00fc4bb002a 0xde00580338216 0x184026839900d5 0x132a028c00f09fa) (w 0x15fa030c4dd02a2 0x940284069863a 0xdc030800f08fe 0x3e00a8265028e))) (q (q (w 0x1374265804d0061 0x1c423f403780a2 0x734265405188d2 0x942d684dd0b8a) (w 0xde0fa8051006e 0x148c24a80190075 0xc406b80d10086 0x6603880250b52)) (q (w 0x11fc06b80250b51 0x42c25880190b62 0x2c034800f006e 0xd3c00a82650652) (w 0x7c02a84bb041e 0x96c005400f808e 0x83c00a8047001e 0x11c007c20b008e))))) (q (q (q (q (w 0x6608380aa802b 0x40a00fc35d03dd 0x425c403180ba 0x8dc1698342806f) (w 0x6fc10984048077 0x1312021c25104a6 0x77429e40478616 0x156150825e80a3)) (q (w 0xbaa030c11100d5 0x14e2034c19f0362 0x12c41498071804a 0x1e616784be80eb) (w 0xc2203ec3130989 0x161203fc32303d2 0x12d402e84b5022a 0x20636e85d280bb))) (q (q (w 0x1f4041c34f0b6d 0x21e06b84b0810b 0x119c044c20f0985 0x23e0d681a88117) (w 0x12e4048c001008d 0x25e19381ea8127 0x12e2045c0910115 0x7b40d240998412)) (q (w 0x119c04580988137 0x6ec18580b68117 0x12c40d782a305ce 0x1104218865905de) (w 0xbc27583ff0426 0x77c12b8279059a 0x4402c40998982 0xe2c03b802903ee)))) (q (q (q (w 0x1ac03685cd0012 0xe7417f83df02d2 0xbd421b842f07a2 0x12c401280d70cb2) (w 0xb3404c84c3055e 0x13040ef808b04f2 0x196430c84368013 0x1012008c02501ae)) (q (w 0x6dc12284c50436 0x84c096814f082e 0x18c40b58169085a 0x77c176867f05ea) (w 0x90a02cc339097a 0x1de0a786c707da 0x6dc262821b076d 0x84c03b8167025a))) (q (q (w 0x104412285a304a2 0xbb42168435082e 0x1de19c84bd03be 0x131404185f70c2d) (w 0x33c03b82ef0572 0x77c176805901a6 0x101202cc4bf097a 0x168c1288213008a)) (q (w 0x10c4208824500a2 0xf341e783bd082e 0xce416380590792 0xb9c172819f0376) (w 0xabc15484bd097e 0x77c00884b105da 0x11616682790116 0x14616884190075)))))))) (q (q (q (q (q (q (q (w 0x1660a884530835 0x9c259811f071d 0x4b426181af0426 0x59c1ff85a304a2) (w 0x11541e8843d0822 0xbbc20d845708a2 0x12c40a880590862 0x22c0ef82cf0022)) (q (w 0x11640678051050a 0x461428151059e 0x9e12e85c70591 0x12f41e682b90dad) (w 0x2bc06482af02d2 0xfc1a680130152 0x12d404581130b0a 0xe2c32b816880a3))) (q (q (w 0x19241b8405981ae 0xb3419d84c70696 0x131a03bc1470456 0x27e25c809980fe) (w 0x8bc35d40a18002 0x5c435c85788147 0x97400482610292 0xdc415c834b097a)) (q (w 0x28c26380a1098a 0x34c06782b7035e 0x51c03b867f05de 0x8ac0ef824b05da) (w 0xf8c01784eb0426 0xc6422084310886 0x26261829702ca 0x86c19585eb0af1)))) (q (q (q (w 0x10c410984010266 0x5a406780d30882 0x1de18c844507a2 0x12d403383f300d9) (w 0x12cc07686a70056 0x22c1f483eb025e 0x8dc04c40a1825a 0x9dc03c84c68133)) (q (w 0x14c0be807f059a 0x264050821d011e 0x1dc26280010972 0x5a406b80cf0962) (w 0x84c1e8839d07c6 0x13ac01784450886 0x77c14b84010632 0x62c04d83c0805f))) (q (q (w 0x21c22c405384ee 0x17c07f811300ef 0x461428011096a 0x13434183f1097d) (w 0x9042f784b5008a 0x8d4263849d069e 0x8ac04581f50466 0xbc261809f008b)) (q (w 0x8e4008849c80bf 0x12e425f805f059e 0x4601784c3008a 0xaa40be80590961) (w 0x166045827104ee 0x17e13c82a900ed 0x1de19182010611 0xb3402f827305d2))))) (q (q (q (q (w 0x11425c801100b2 0x4601784c305da 0x1a0c1398077098d 0x164166805f0686) (w 0x14ec03f84b8808b 0x11425f862f098e 0x94420585470a9e 0xbc26181df0022)) (q (w 0x47c04381688023 0x3ac01e8144808b 0x12cc0228077871e 0x59420a83d10272) (w 0x44262802f0986 0x1e631080ea808b 0x60c02b80510961 0xbc26181df0ce2))) (q (q (w 0x4e41e483bd050a 0x14600884c50116 0x14402bc2070971 0x12c2028c02f0986) (w 0x47c25c808789c6 0x19b403c8207096a 0x120c14280510966 0x22c02285a3043e)) (q (w 0xbc2618011098a 0x17c10386828023 0x4425f8059059a 0x1272008c02f0986) (w 0x5440aa84b50bfe 0x81c004402f828e 0x12c00240458022 0x1cc07180070052)))) (q (q (q (w 0x5ac036806b0b46 0x16c1e68399081e 0x12c425e802501ae 0x1a0c1dc82790542) (w 0x22c25f80450972 0x12d2002c0110012 0x1dc085811f010e 0xc4c0b2808b0966)) (q (w 0x131c04184c5050a 0x440a380090d66 0x1e002826505da 0x12e40178085098d) (w 0x440a38009000e 0xa6002826505da 0x20c0b2811f00ed 0x1413282ed028e))) (q (q (w 0xbc26380290966 0x1c25c80110012 0x10dc1358042808b 0x35c05283e5082a) (w 0x53c02284b1004a 0x14142808b03be 0x4400384b9005e 0x1401984b4800b)) (q (w 0x51c00480290966 0x17c403840058022 0x43c08684c30962 0xc407d803f08ce) (w 0x1425b82ed0206 0x43c04984c2800f 0x1425b800701f6 0xc2c28e85bc800f)))))) (q (q (q (q (q (w 0xe2c2584009800a 0x9c413b82a902fa 0xd0c31782cd097e 0x102c206854f07be) (w 0x77c02e846704a2 0x1afc2638239028e 0x12dc0038159093a 0x12d400484c3000a)) (q (w 0x442c184b88023 0x130c08780ff007e 0x131c24e82390012 0x12d400386bf02b2) (w 0x1e00284b703be 0x2042e982e30319 0x4618584c28013 0x130c1e38009001d))) (q (q (w 0x22a004c1f50002 0x15c003838d009a 0x1312007c4eb0986 0x81c00840298c46) (w 0x25a017c4c50972 0x22a018c1a30342 0xabc25f84b109c6 0xbc02384c30542)) (q (w 0xa40138279000e 0x1d4233400785da 0x80c10482a3007e 0x130c02982e904e6) (w 0xb1411582ed0102 0x8cc25c81e9000e 0xad2013c00f098e 0x49c15b825d006a)))) (q (q (q (w 0xc5c18c84410862 0x1425b81df05da 0x12fc1678285000e 0x130a013c4c7004e) (w 0x12e40138029840e 0x9e00784c70466 0x1274261815d0105 0x12e411a80010012)) (q (w 0x9c1d5400980fe 0xbb400284b70012 0x12e40148007001e 0x1c00484c70466) (w 0x3c00284b705da 0x12ca003c58f000b 0x81425d400980ee 0x130c00084b9000a))) (q (q (w 0x1c2618047000e 0x8c40bf85408003 0x1e0128140800b 0x3e11881d30ab5) (w 0x9e15881210d01 0x7600e801706f1 0x1532017c18d04e9 0x48c23e403386a2)) (q (w 0x18d4260403f89b6 0x1302021c4c50002 0x17f429f40458002 0x12c2025c025053a) (w 0x119c261804b0032 0x5f40b882090aa6 0x97c13882f905f6 0x4260825d04e6))))) (q (q (q (q (w 0xa7c02240198d06 0x30c07c40198032 0x416e405181ee 0x14e1d380448003) (w 0x11202cc6c10089 0x6d4034405b811a 0x3e0bf800e80bb 0x196a02fc3690cb9)) (q (w 0x152034c1510602 0x941ef85d30dee 0x4f410f856080ab 0xbe171802e80db) (w 0xb3432c8055085d 0x15614d81df0c7e 0x3ba038c3130965 0xc4429140738cd2))) (q (q (w 0x1de17c825c80eb 0x10e203cc56900e1 0xb340ef829b0c7a 0x10a040c2a104e2) (w 0x6625a801900e2 0x11f2038c17103e5 0x136a041c3130016 0x1b2042c4d30622)) (q (w 0x140c24880d703be 0x64314406d8622 0x6602282a50036 0x12ca00dc2a500bd) (w 0x8b40fd405f81d6 0x14e1328052810f 0xb400b806500a1 0x47c335401780d6)))) (q (q (q (w 0x196364858680a3 0x47c03281f101d5 0x1312032c3130966 0x23e1e3808d8622) (w 0xd3c263823300dd 0x640ef8065098a 0x11cc367820708e2 0x196047846f0416)) (q (w 0x19423c86630119 0xcb416440658552 0x1cc0bc825d05f2 0x19423a863f0d92) (w 0x12ca032c6cf0552 0x81c23880650106 0x2e00586a280cb 0x48c0058313007d))) (q (q (w 0x2e04e811f0966 0x2e005820f00c9 0xfe15081f50325 0x11d400a831108f9) (w 0x1a8c107800b007e 0xfe09e80688017 0x142a032c0b50b7d 0x1a6266850700da)) (q (w 0xfe246803f09fd 0x1be00c815104f9 0x6e259801b0089 0x8ac1198349098d) (w 0x1342c7830703f6 0x14c2039c0190016 0x1c421c407580ea 0x105403980750b46))))))) (q (q (q (q (q (w 0xe641ce854707c2 0x64026806b0726 0xc8413c86370c82 0x212038c00b0b1e) (w 0x2c3208071004a 0x1c418f868280e3 0x12cc0fa84a3007a 0x102405a84c6807b)) (q (w 0xf418d868280e3 0x144259403d83ea 0x2a01ec057007a 0x1dc31f405180aa) (w 0x15615484b30ad2 0xf400c80f102c5 0x6201ec0530036 0x1c2039c00b0ce6))) (q (q (w 0x163c2e08393054a 0x1c600c800b009a 0x1262034c01500d1 0x1b4034822d009e) (w 0x204003826b002a 0x9400281df0536 0xf3c1cc843107c2 0x17041ce84150736)) (q (w 0x64005804d007a 0x1e2c7801b00e2 0x100c2ab808707d1 0x1c40038507092a) (w 0xe742a383cf082a 0x170400283930736 0x163c00d803d004a 0x1600c800b009a)))) (q (q (q (w 0xf3c266803909ad 0x1e1ce84150736 0x1ac003806f00e5 0x9941de8003003a) (w 0x64005804d0b1e 0xf4242801b099a 0xb400e40038746 0xc1c9864700d6)) (q (w 0x64005804d07d6 0xfda001c03d090a 0x191a003c22d0432 0x1054182839d002e) (w 0x3c00380030aae 0x9940268005090a 0x163c005803d0032 0x131c01f85128007))) (q (q (w 0xb34288802f003e 0x13fc267863f00a2 0x163c00c80030c52 0xe103803d0036) (w 0xe14245821f0a15 0x102c0358251031e 0x2d411980650726 0x131c1038627009a)) (q (w 0x6402a868b0d1e 0x163c005801b007a 0x1600184b3023e 0x1e27f807b0a0d) (w 0xf241c986a900cd 0x54402680b500ca 0xafc11b804e801f 0xf24205822704a2))))) (q (q (q (q (w 0xecc00e83c2802f 0x33c098821d02e6 0x16840b3804f01a6 0xec1de8041051e) (w 0x77c00b854f089e 0x5d4024401f82a2 0xf6c00e818900d6 0xe5c208822707d6)) (q (w 0x7c1e583cf07be 0x153c020803b089e 0xa3c0ef8017077a 0x994007850f0a22) (w 0x1ec24a400f82a2 0x81c003800f091a 0x6c2c7800b0032 0x16742638005007a))) (q (q (w 0x6c2c7824b06da 0xaa42598569023e 0xe02980050006 0xc070800d0971) (w 0x16103800b00c6 0x1312001c3130005 0x12ca001c003000a 0x42c2594005823e)) (q (w 0x2e07684b2800f 0x12ca006c1430965 0x9bc011400f8aa6 0x12e200bc1670aee) (w 0x2443654019802a 0x2200dc2050972 0x12d418a80070bba 0x12f400184bf0682)))) (w 0x22c031862903ea 0x27400a84c50022 0x118c52 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8456552548),(1,2040039),(2,136901614182452),(3,136901614297140),(4,138551351509044),(5,12617678900),(6,139100905775156),(7,1153058409375260724),(8,1867817),(11,6490685537142221997966909744947229),(12,139103523487912),(13,225),(19,136905372475561),(20,1761400),(24,2089179),(25,140204713058509),(26,139101174308985),(27,16980295801),(33,15504023676),(34,240),(35,2064505),(37,544974042382540825),(43,2039894),(44,16980418756),(45,127556302340265),(46,76775681921134051743801520),(47,12349243444),(48,463918592052871176),(60,1153058409375146109),(62,2064437),(63,17114833111),(68,1253496),(69,24),(130,66523205148692),(194,139101174472756),(217,77380550699847784446329008),(231,1153061709319626942),(240,193520556818449),(292,9408979025202968649887),(307,38387195238940657437827097),(309,12987985065750416695304),(351,1585336894333083677),(416,463918594066292761),(451,31435871731111196889497625),(469,1867897),(479,572017632728588375),(488,3547457),(496,3481929),(497,3514697),(520,3514721),(671,25233924137),(711,2039904),(772,1867991),(785,1867901),(788,1867862),(797,1153058409979617464),(808,139104396050661),(830,1148554810352271544),(838,1153058409173934249),(841,1153058409979240617),(842,1121522213646106793),(844,2031717),(850,1139547611097129129),(872,139104396026025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1881794,get4 s1881794 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1881794 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x2b406f802108b9 0x114158808b0026 0xeac26180110962 0x12d402680608027) (w 0x18a426383570d26 0x4425880450116 0xeac2618003097e 0x103c0f040158026)) (q (w 0x65406f83e108ba 0x5c40bd818300ba 0x4425880450562 0xeac2618003097e) (w 0x12ec11983390026 0x4600a86290036 0x12f4001827f097d 0x4625e86990022))) (q (q (w 0x440228651008d 0x48402d401384f2 0x12fc1338056802b 0xbf434a401d8006) (w 0x7425a868d0226 0xa2c2588015096e 0x130c001808b097e 0x6c25d825d0026)) (q (w 0x56022801104f2 0xd5c14580790961 0x131c00080130986 0x9e432884c5002a) (w 0x60088257008a 0x44155865100f9 0x7c402f4013808a 0x99c00384b4802b)))) (q (q (q (w 0x4c26384b70012 0x6c25d835706d2 0x12e400184bf0116 0x441558651040e) (w 0x254258401d808a 0x3c00284b5070e 0x60c0458001002a 0x11415582070972)) (q (w 0x740088003097e 0xafc00b400f8026 0x340c28483096e 0x1044005826b025a) (w 0x60401583d107c6 0x12c08284450886 0x1fc01284c70a7e 0xdc04584bf0962))) (q (q (w 0xc3c26280430da2 0x400784c30616 0x5c400d84bb0022 0x1643044001808a) (w 0x16400c400b8002 0x1314005c00b0002 0x402c83aa801b 0x73a007c029098a)) (q (w 0xc40d2824902c2 0x163a008c35d0066 0x12d400884c704ce 0x130c00186a5097e) (w 0x3400784b9006e 0x1314022808b096e 0x9c01a84c2801b 0x2c262800d008a))))) (q (q (q (w 0xac4258400b898a 0x3e06e84b0801b 0x12c2008c2ad0961 0xc2c0054005800a) (w 0x56189800a8027 0x97a00bc0130111 0xb340d940118022 0x12dc0078369077e)) (q (w 0x4433e84c704ce 0x4022800d000a 0x12fc00a800b0652 0xd0400b84670006) (w 0xc25f801708ce 0x18ec31140018b1e 0x12d400a80070016 0x22001c0450002))) (q (w 0x12d4003800306d2 0x2c19480450002 0x130c02b80150986 0x26) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h36 h44 h58 h59 h64 h81 h106 h108 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1881794 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u108 Z2198 108),Z3733,(R u1 Z3 1)⟩,⟨Z813,Z2651,Z3940,Z813⟩,⟨(R (R Z1392 u83 83) u123 123),Z2908,Z4070,(R (R Z1392 u83 83) u123 123)⟩,⟨(R u36 Z1771 36),Z3327,(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩,⟨⟨(R u36 Z159 36),(R Z2354 u42 42),Z3816,(R u36 Z159 36)⟩,⟨(R Z1011 u28 28),Z2675,Z3964,(R Z1011 u28 28)⟩,⟨Z1438,(R (R Z3100 u122 122) u123 123),Z4141,Z1438⟩,⟨(R u101 Z1891 101),Z3500,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z515,Z2401,Z3862,Z515⟩,⟨(R u21 Z1133 21),Z2790,(R u81 Z4010 81),(R u21 Z1133 21)⟩,⟨Z1542,(R (R (R Z3234 u59 59) u61 61) u64 64),Z1542,Z1542⟩,⟨(R u37 Z1961 37),Z3578,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3910,(R (R Z560 u67 67) u73 73)⟩,⟨Z1288,Z2840,Z4035,Z1288⟩,⟨(R (R Z1600 u87 87) u93 93),Z3303,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u36 Z2029 36),Z3656,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u108 (R u106 Z2253 106) 108),Z3756,(R u1 Z43 1)⟩,⟨Z896,Z2656,Z3945,Z896⟩,⟨Z1423,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),Z4076,Z1423⟩,⟨(R Z1791 u33 33),Z3337,(R Z1791 u33 33),(R Z1791 u33 33)⟩⟩,⟨⟨(R u1 Z408 1),(R u106 Z2374 106),Z3824,(R u1 Z408 1)⟩,⟨(R (R Z1036 u82 82) u83 83),Z2682,Z3974,(R (R Z1036 u82 82) u83 83)⟩,⟨Z1446,Z3158,Z4150,Z1446⟩,⟨(R u37 Z1907 37),Z3510,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z520,Z2428,Z3868,Z520⟩,⟨Z1182,(R (R Z2803 u86 86) u117 117),Z4017,Z1182⟩,⟨Z1554,(R Z3260 u123 123),Z1554,Z1554⟩,⟨(R u37 Z1972 37),Z3614,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z2615 u49 49) u59 59),Z3922,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z2856 u87 87) u117 117),Z4046,(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z3308,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 (R u106 Z2093 106) 121),Z3663,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u108 (R Z2274 u100 100) 108),Z3762,(R u1 Z104 1)⟩,⟨(R Z908 u17 17),(R u36 Z2661 36),Z3953,(R Z908 u17 17)⟩,⟨Z1428,(R u58 (R u57 Z2951 57) 58),Z4129,Z1428⟩,⟨(R (R u36 Z1839 36) u44 44),Z3427,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩⟩,⟨⟨Z470,Z2387,Z3829,Z470⟩,⟨(R u21 Z1044 21),Z2691,(R u81 Z3982 81),(R u21 Z1044 21)⟩,⟨Z1503,(R Z3206 u122 122),Z4163,Z1503⟩,⟨(R u101 Z1932 101),Z3519,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z528,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3883,Z528⟩,⟨Z1193,Z2812,Z4025,Z1193⟩,⟨Z1560,Z3292,Z1560,Z1560⟩,⟨Z2011,Z3619,Z2011,Z2011⟩⟩,⟨⟨Z625,(R (R (R Z2642 u83 83) u113 113) u123 123),Z3930,Z625⟩,⟨Z1341,(R Z2881 u64 64),Z4050,Z1341⟩,⟨Z1712,Z3316,Z1712,Z1712⟩,⟨(R u108 (R u106 Z2158 106) 108),Z3670,(R u108 (R u106 Z2158 106) 108),(R u108 (R u106 Z2158 106) 108)⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z2333,Z3787,(R u36 Z151 36)⟩,⟨(R Z959 u17 17),Z2665,Z3959,(R Z959 u17 17)⟩,⟨Z1432,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4137,Z1432⟩,⟨(R (R u36 Z1844 36) u44 44),Z3436,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩⟩,⟨⟨(R u106 Z498 106),Z2392,Z3854,(R u106 Z498 106)⟩,⟨(R u21 Z1081 21),Z2764,(R u81 Z3998 81),(R u21 Z1081 21)⟩,⟨Z1513,Z3211,Z4167,Z1513⟩,⟨(R u101 Z1941 101),Z3525,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z538,Z2560,Z3895,Z538⟩,⟨Z1201,(R Z2830 u53 53),Z4031,Z1201⟩,⟨Z1585,Z3297,Z1585,Z1585⟩,⟨(R u36 Z2022 36),Z3641,(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨Z805,Z2647,Z3936,Z805⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2887,Z4061,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u106 Z1755 106),Z3321,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R (R Z2191 u41 41) u44 44) u59 59),Z3719,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2222 u123 123),Z3746,(R u1 Z9 1)⟩,⟨Z814,Z2652,(R u81 Z3942 81),Z814⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),Z2909,Z4071,(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,⟨(R u36 Z1773 36),Z3328,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u36 Z160 36),(R u106 Z2361 106),Z3820,(R u36 Z160 36)⟩,⟨(R Z1013 u28 28),Z2677,Z3965,(R Z1013 u28 28)⟩,⟨Z1440,(R u121 Z3132 121),Z4144,Z1440⟩,⟨(R u101 Z1895 101),Z3501,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z516,Z2408,Z3863,Z516⟩,⟨(R u21 Z1140 21),Z2793,(R u81 Z4012 81),(R u21 Z1140 21)⟩,⟨Z1545,(R (R Z3236 u59 59) u64 64),Z1545,Z1545⟩,⟨(R u37 Z1969 37),Z3579,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z565,(R (R Z2593 u82 82) u122 122),Z3918,Z565⟩,⟨Z1305,Z2849,Z4041,Z1305⟩,⟨(R (R Z1601 u87 87) u93 93),Z3304,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2031,Z3658,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u108 (R u106 Z2261 106) 108),Z3758,(R u1 Z44 1)⟩,⟨Z897,(R u36 Z2657 36),Z3946,Z897⟩,⟨Z1424,(R u58 (R u57 Z2947 57) 58),Z4077,Z1424⟩,⟨Z1808,Z3339,Z1808,Z1808⟩⟩,⟨⟨Z459,Z2382,Z3825,Z459⟩,⟨(R (R Z1037 u82 82) u83 83),Z2684,Z3977,(R (R Z1037 u82 82) u83 83)⟩,⟨(R u21 Z1449 21),Z3178,Z4151,(R u21 Z1449 21)⟩,⟨(R u37 Z1908 37),Z3512,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z521,Z2435,Z3875,Z521⟩,⟨Z1187,(R (R Z2804 u86 86) u117 117),Z4018,Z1187⟩,⟨Z1557,(R Z3262 u123 123),Z1557,Z1557⟩,⟨Z1983,Z3616,Z1983,Z1983⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z2618 u49 49) u59 59),Z3923,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R Z2858 u87 87) u117 117),Z4047,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z3309,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u121 (R u106 Z2096 106) 121),Z3665,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z2278 37),Z3763,Z141⟩,⟨Z943,Z2662,Z3954,Z943⟩,⟨Z1429,(R u58 (R u57 Z2953 57) 58),Z4131,Z1429⟩,⟨(R (R u36 Z1840 36) u44 44),Z3432,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩⟩,⟨⟨Z471,Z2388,Z3830,Z471⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2696 u100 100),(R u81 Z3984 81),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1504,(R Z3207 u122 122),Z4164,Z1504⟩,⟨(R u101 Z1934 101),Z3521,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z530,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3884,Z530⟩,⟨Z1197,Z2814,Z4026,Z1197⟩,⟨Z1562,Z3293,Z1562,Z1562⟩,⟨(R u36 Z2016 36),Z3620,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨Z690,(R (R (R Z2644 u83 83) u113 113) u123 123),Z3931,Z690⟩,⟨Z1358,(R Z2883 u64 64),Z4056,Z1358⟩,⟨(R u36 Z1724 36),Z3317,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R u106 Z2168 106) u122 122),Z3680,(R (R u106 Z2168 106) u122 122),(R (R u106 Z2168 106) u122 122)⟩⟩⟩,⟨⟨⟨Z155,Z2343,Z3789,Z155⟩,⟨(R Z962 u17 17),(R u36 Z2666 36),Z3960,(R Z962 u17 17)⟩,⟨Z1433,(R u108 Z3095 108),Z4138,Z1433⟩,⟨(R u37 Z1873 37),Z3437,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u106 Z501 106),Z2394,Z3858,(R u106 Z501 106)⟩,⟨(R u21 Z1083 21),Z2765,(R u81 Z4000 81),(R u21 Z1083 21)⟩,⟨Z1514,Z3231,Z1514,Z1514⟩,⟨Z1958,Z3564,Z1958,Z1958⟩⟩,⟨⟨Z544,(R (R Z2588 u113 113) u122 122),Z3896,Z544⟩,⟨Z1202,(R Z2832 u53 53),Z4032,Z1202⟩,⟨Z1586,Z3299,Z1586,Z1586⟩,⟨(R u36 Z2023 36),Z3645,(R u36 Z2023 36),(R u36 Z2023 36)⟩⟩,⟨⟨Z806,Z2648,Z3937,Z806⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),Z2889,Z4062,(R (R (R Z1389 u83 83) u89 89) u123 123)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3322,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),Z3721,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u108 (R u106 Z2250 106) 108),Z3752,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z823,(R u36 Z2653 36),Z3943,Z823⟩,⟨Z1421,Z2910,Z4072,Z1421⟩,⟨(R u36 Z1774 36),Z3333,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨(R u36 Z161 36),(R u106 Z2367 106),Z3821,(R u36 Z161 36)⟩,⟨(R Z1014 u28 28),Z2678,Z3966,(R Z1014 u28 28)⟩,⟨Z1441,(R u121 Z3137 121),Z4145,Z1441⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3505,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z518,Z2417,Z3864,Z518⟩,⟨(R u21 Z1142 21),Z2796,(R u81 Z4014 81),(R u21 Z1142 21)⟩,⟨(R (R Z1550 u86 86) u93 93),(R Z3258 u123 123),(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨(R u37 Z1970 37),Z3608,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z567,Z2594,Z3919,Z567⟩,⟨(R (R Z1309 u25 25) u28 28),(R (R Z2854 u87 87) u117 117),Z4042,(R (R Z1309 u25 25) u28 28)⟩,⟨Z1606,Z3305,Z1606,Z1606⟩,⟨Z2035,Z3660,Z2035,Z2035⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u108 (R u106 Z2262 106) 108),Z3760,(R u1 Z91 1)⟩,⟨Z898,Z2658,Z3951,Z898⟩,⟨Z1425,(R u58 (R u57 Z2948 57) 58),Z4078,Z1425⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3341,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨Z460,Z2383,Z3826,Z460⟩,⟨(R (R Z1038 u82 82) u83 83),Z2686,Z3978,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1500,Z3199,Z4153,Z1500⟩,⟨(R u37 Z1910 37),Z3514,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z522,(R (R Z2456 u44 44) u64 64),Z3880,Z522⟩,⟨Z1189,Z2806,Z4019,Z1189⟩,⟨Z1558,(R Z3263 u123 123),Z1558,Z1558⟩,⟨(R u101 Z1996 101),Z3617,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z2619 u59 59),Z3924,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z2859,Z4048,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1655,Z3314,Z1655,Z1655⟩,⟨(R u121 Z2102 121),Z3666,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨Z149,(R (R Z2299 u41 41) u61 61),Z3764,Z149⟩,⟨Z945,(R u36 Z2663 36),Z3957,Z945⟩,⟨Z1430,(R u58 (R u57 Z2955 57) 58),Z4133,Z1430⟩,⟨(R (R u36 Z1842 36) u44 44),Z3433,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩⟩,⟨⟨Z473,Z2389,Z3831,Z473⟩,⟨(R u21 Z1077 21),(R Z2698 u100 100),(R u81 Z3986 81),(R u21 Z1077 21)⟩,⟨Z1511,(R Z3209 u122 122),Z4165,Z1511⟩,⟨(R u101 Z1937 101),Z3522,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z531,Z2485,Z3885,Z531⟩,⟨Z1199,Z2815,Z4027,Z1199⟩,⟨Z1563,Z3294,Z1563,Z1563⟩,⟨(R u36 Z2017 36),Z3632,(R u36 Z2017 36),(R u36 Z2017 36)⟩⟩,⟨⟨Z723,(R (R Z2645 u83 83) u123 123),Z3932,Z723⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2884 u64 64),Z4057,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u36 Z1728 36),Z3318,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2170,Z3690,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z2344,Z3791,(R u36 Z156 36)⟩,⟨Z989,(R u36 Z2667 36),(R u81 Z3962 81),Z989⟩,⟨Z1434,(R u108 Z3097 108),Z4139,Z1434⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3439,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u106 Z504 106),Z2395,Z3860,(R u106 Z504 106)⟩,⟨(R u21 Z1085 21),Z2766,(R u81 Z4002 81),(R u21 Z1085 21)⟩,⟨Z1516,(R (R (R Z3232 u59 59) u61 61) u64 64),Z1516,Z1516⟩,⟨(R u37 Z1959 37),Z3572,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z548,(R (R (R Z2589 u82 82) u113 113) u122 122),(R u81 Z3899 81),Z548⟩,⟨Z1226,Z2837,Z4033,Z1226⟩,⟨Z1589,Z3301,Z1589,Z1589⟩,⟨Z2025,Z3652,Z2025,Z2025⟩⟩,⟨⟨Z807,Z2649,Z3938,Z807⟩,⟨(R (R Z1390 u89 89) u123 123),Z2900,Z4064,(R (R Z1390 u89 89) u123 123)⟩,⟨Z1765,Z3323,Z1765,Z1765⟩,⟨(R (R (R Z2194 u41 41) u44 44) u59 59),Z3722,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u108 (R u106 Z2252 106) 108),Z3755,(R u1 Z37 1)⟩,⟨Z894,(R u36 Z2655 36),Z3944,Z894⟩,⟨Z1422,(R u121 Z2940 121),Z4075,Z1422⟩,⟨Z1785,Z3335,Z1785,Z1785⟩⟩,⟨⟨Z184,(R u106 Z2372 106),Z3823,Z184⟩,⟨(R Z1015 u28 28),Z2680,Z3973,(R Z1015 u28 28)⟩,⟨Z1443,(R u121 Z3143 121),Z4147,Z1443⟩,⟨(R u37 Z1906 37),Z3508,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z519,Z2418,Z3866,Z519⟩,⟨(R u21 Z1144 21),(R (R Z2802 u86 86) u117 117),(R u81 Z4016 81),(R u21 Z1144 21)⟩,⟨Z1553,(R Z3259 u123 123),Z1553,Z1553⟩,⟨(R u37 Z1971 37),Z3610,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2613,(R u81 Z3921 81),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R Z2855 u87 87) u117 117),Z4043,(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z3306,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2045,Z3661,Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u108 (R u106 Z2265 106) 108),Z3761,(R u1 Z102 1)⟩,⟨Z899,(R u36 Z2659 36),Z3952,Z899⟩,⟨Z1427,(R u58 (R u57 Z2950 57) 58),Z4125,Z1427⟩,⟨(R u36 Z1825 36),Z3417,(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩,⟨⟨Z462,Z2385,Z3828,Z462⟩,⟨(R (R Z1039 u82 82) u83 83),Z2688,Z3980,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1501,(R Z3205 u122 122),Z4162,Z1501⟩,⟨(R u37 Z1913 37),Z3515,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z525,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3881,Z525⟩,⟨Z1191,Z2811,Z4024,Z1191⟩,⟨Z1559,Z3291,Z1559,Z1559⟩,⟨(R u101 Z1998 101),Z3618,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z2641 u113 113) u123 123),Z3925,(R u108 Z595 108)⟩,⟨(R (R Z1340 u82 82) u122 122),(R Z2880 u64 64),Z4049,(R (R Z1340 u82 82) u122 122)⟩,⟨Z1656,Z3315,Z1656,Z1656⟩,⟨(R u108 (R u106 Z2154 106) 108),Z3668,(R u108 (R u106 Z2154 106) 108),(R u108 (R u106 Z2154 106) 108)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z2329,Z3784,(R u36 Z150 36)⟩,⟨Z946,(R u36 Z2664 36),Z3958,Z946⟩,⟨Z1431,Z3052,Z4134,Z1431⟩,⟨(R (R u36 Z1843 36) u44 44),Z3434,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩⟩,⟨⟨(R Z484 u42 42),Z2390,Z3832,(R Z484 u42 42)⟩,⟨(R u21 Z1080 21),Z2753,(R u81 Z3988 81),(R u21 Z1080 21)⟩,⟨Z1512,(R Z3210 u122 122),Z4166,Z1512⟩,⟨(R u101 Z1939 101),Z3524,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z532,Z2541,Z3886,Z532⟩,⟨Z1200,(R Z2829 u53 53),Z4030,Z1200⟩,⟨Z1579,Z3295,Z1579,Z1579⟩,⟨Z2019,Z3635,Z2019,Z2019⟩⟩,⟨⟨Z743,(R (R (R Z2646 u83 83) u113 113) u123 123),Z3933,Z743⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2885 u64 64),Z4058,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z1737 u33 33) u42 42),Z3319,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨Z2188,Z3716,Z2188,Z2188⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z2345,Z3792,(R u36 Z157 36)⟩,⟨Z995,Z2674,Z3963,Z995⟩,⟨Z1435,(R u108 Z3098 108),Z4140,Z1435⟩,⟨(R u101 Z1889 101),Z3495,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z512,Z2399,Z3861,Z512⟩,⟨(R u21 Z1130 21),(R Z2778 u53 53),(R u81 Z4004 81),(R u21 Z1130 21)⟩,⟨Z1539,(R (R (R Z3233 u59 59) u61 61) u64 64),Z1539,Z1539⟩,⟨(R u37 Z1960 37),Z3575,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z557,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3900,Z557⟩,⟨Z1227,Z2838,Z4034,Z1227⟩,⟨Z1598,Z3302,Z1598,Z1598⟩,⟨(R u36 Z2028 36),Z3654,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩,⟨⟨Z812,(R u36 Z2650 36),Z3939,Z812⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),Z2907,Z4069,(R (R (R Z1391 u83 83) u89 89) u123 123)⟩,⟨(R u36 Z1770 36),Z3325,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2195 u44 44) u59 59),Z3724,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
