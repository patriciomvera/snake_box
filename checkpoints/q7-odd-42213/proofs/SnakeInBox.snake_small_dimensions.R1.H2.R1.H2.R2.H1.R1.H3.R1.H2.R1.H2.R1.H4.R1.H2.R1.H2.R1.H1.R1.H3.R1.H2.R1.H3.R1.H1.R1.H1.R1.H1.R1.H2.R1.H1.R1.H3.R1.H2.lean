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
private def s1465463 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030849705) (lf 1843297) (lf 11275624488)) (node (lf 10035389090457605750792) (lf 1135011022429913244) (lf 141303419347121) (lf 15033983072)) (node (lf 13745439023113) (lf 5436448837) (lf 3326229) (lf 13745439023113)) (node (lf 11745435815) (lf 53332287332377) (lf 3457393) (lf 11745435815))) (node (node (lf 4630585349) (lf 103916265447589) (lf 125909249589412) (lf 876579)) (node (lf 12013723795) (lf 565315) (lf 827477) (lf 125358687682646)) (node (lf 51131384569877) (lf 16040730831) (lf 3522857) (lf 51131384569877)) (node (lf 6789194545579406164104) (lf 16846135515) (lf 12214992912) (lf 6789194545579406164104))) (node (node (lf 11208351879) (lf 101717107974313) (lf 68727060930661) (lf 15771959336)) (node (lf 99516339626131) (lf 125908377182341) (lf 141304224653533) (lf 15301853284)) (node (lf 88521357631633) (lf 15101206733) (lf 3522881) (lf 88521357631633)) (node (lf 1053944579064430754) (lf 68725987057693) (lf 125354526933016) (lf 1053944579064430754))) (node (node (lf 11342651529) (lf 1548349) (lf 69826572574767) (lf 1491011)) (node (lf 47830836387863) (lf 14564253833) (lf 3187075) (lf 47830836387863)) (node (lf 95119098552453) (lf 972894631594852500) (lf 3424599) (lf 95119098552453)) (node (lf 16040468655) (lf 69825498701915) (lf 138548935098396) (lf 16040468655)))) (node (node (node (lf 286739) (lf 132503030833297) (lf 1585320401323098192) (lf 1491107)) (node (lf 97317584773257) (lf 8523341883) (lf 1153054011731607728) (lf 16912449603)) (node (lf 1261056275853262856) (lf 14832738501) (lf 3424537) (lf 1261056275853262856)) (node (lf 12282355879) (lf 15101272279) (lf 3449251) (lf 12282355879))) (node (node (lf 11074117765) (lf 828761849185206420) (lf 15973761222) (lf 16107462768)) (node (lf 1220629) (lf 1728707) (lf 2097368) (lf 138552827412566)) (node (lf 6936696433977169445004) (lf 13893165199) (lf 3326251) (lf 6936696433977169445004)) (node (lf 828759099802173576) (lf 14967070875) (lf 138548129792016) (lf 828759099802173576))) (node (node (lf 7305658333200028598407) (lf 12416622761) (lf 132507057823949) (lf 12215287860)) (node (lf 117108257235077) (lf 14430101703) (lf 1139548160517701820) (lf 1032299)) (node (lf 303139) (lf 14430150867) (lf 3293511) (lf 303139)) (node (lf 11879686309) (lf 121510733455517) (lf 10201579544) (lf 11879686309))) (node (node (lf 9887797121271134789636) (lf 4094074909) (lf 132507191861423) (lf 15033876576)) (node (lf 100615985504407) (lf 972891882010476680) (lf 3293443) (lf 100615985504407)) (node (lf 125905424130181) (lf 1540282755513507910) (lf 3211615) (lf 125905424130181)) (node (lf 16040583343) (lf 69825498701903) (lf 92369580261406) (lf 16040583343)))) (node (node (node (lf 1335429) (lf 12282405043) (lf 141302345474257) (lf 14227767331)) (node (lf 7674638256168252833928) (lf 105015911309471) (lf 2056371) (lf 123159530176596)) (node (lf 119307280490633) (lf 15906480269) (lf 3522845) (lf 119307280490633)) (node (lf 10920688686960707141640) (lf 15101272277) (lf 3416479) (lf 10920688686960707141640))) (node (node (lf 13221798021) (lf 105015777091751) (lf 62129454227497) (lf 1335422)) (node (lf 15944596496389) (lf 11953940561512599404548) (lf 16980599003) (lf 15772418144)) (node (lf 8117414157133615890572) (lf 1712209) (lf 3522869) (lf 8117414157133615890572)) (node (lf 10994736881380318609442) (lf 53332555817045) (lf 10939990040) (lf 10994736881380318609442))) (node (node (lf 22541666164741) (lf 4228358203) (lf 139104127590605) (lf 117659824472116)) (node (lf 117110136283269) (lf 1630343) (lf 210015244632126) (lf 16912466044)) (node (lf 1466531) (lf 14430134419) (lf 3244363) (lf 1466531)) (node (lf 11611185293) (lf 139103053717709) (lf 12215091228) (lf 11611185293))) (node (node (lf 918820095555379332) (lf 95509714816837451367415836) (lf 62129856913489) (lf 16107618416)) (node (lf 118209782145171) (lf 118761216049288) (lf 3449251) (lf 118209782145171)) (node (lf 8412526040113757855906) (lf 999917878962176198) (lf 3440993) (lf 8412526040113757855906)) (node (lf 3288719377) (lf 69825364418591) (lf 116558836432926) (lf 3288719377)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 13134568226422339960868) (lf 15033172003)) (node (lf 10403094675) (lf 21475344444) (lf 137454121795762) (lf 131955623329876)) (node (lf 102815008792731) (lf 7449731143) (lf 3408169) (lf 102815008792731)) (node (lf 97318121824421) (lf 15101272217) (lf 3441023) (lf 97318121824421))) (node (node (lf 2617434119) (lf 855785096552530070) (lf 1958123) (lf 116559507521576)) (node (lf 46730922074117) (lf 15369674949) (lf 2072701) (lf 15301697636)) (node (lf 8191075032088930599054) (lf 12396716465226540220432) (lf 3408193) (lf 8191075032088930599054)) (node (lf 1532079) (lf 68725987057749) (lf 13087473688) (lf 1532079))) (node (node (lf 11342520455) (lf 16845889723) (lf 9298240007368015970476) (lf 15772057652)) (node (lf 1237015) (lf 14027382981) (lf 17249050849) (lf 1237015)) (node (lf 55528357437477) (lf 12544200349672429617172) (lf 3178833) (lf 55528357437477)) (node (lf 8707709976289488437388) (lf 9298167940976811344076) (lf 123155772080156) (lf 8707709976289488437388))) (node (node (lf 96217938927759) (lf 103915996946589) (lf 141303419363565) (lf 14228676692)) (node (lf 118209782145159) (lf 1695939) (lf 3326221) (lf 118209782145159)) (node (lf 1368103) (lf 1777753) (lf 3539297) (lf 1368103)) (node (lf 7583703085) (lf 122610245099679) (lf 131951999451166) (lf 7583703085))))) (node (node (node (node (lf 286725) (lf 132503030849681) (lf 1585320401457348696) (lf 12080021539)) (node (lf 10035389090457605734408) (lf 1135011022429847708) (lf 141303419117745) (lf 15301640259)) (node (lf 1261021641035644936) (lf 6241787981) (lf 3277079) (lf 1261021641035644936)) (node (lf 100616656707719) (lf 14564384981) (lf 3482023) (lf 100616656707719))) (node (node (lf 10000343173) (lf 101716973625493) (lf 129757741613220) (lf 1925155)) (node (lf 14161207443) (lf 581699) (lf 827445) (lf 14362173526)) (node (lf 10478164998020038557708) (lf 14027448463) (lf 3244331) (lf 10478164998020038557708)) (node (lf 828759099802173604) (lf 14832853147) (lf 116557896908816) (lf 828759099802173604))) (node (node (lf 11208417415) (lf 12416639157) (lf 62129722662989) (lf 131952670539816)) (node (lf 117108525670547) (lf 8412670172895966150788) (lf 1153060609606910172) (lf 16108052592)) (node (lf 1008894837821472912) (lf 14027432081) (lf 3547567) (lf 1008894837821472912)) (node (lf 1417261) (lf 105181121517887267174711324) (lf 15771828248) (lf 1417261))) (node (node (lf 6198790635083801870468) (lf 4094124085) (lf 13503521126143666798638) (lf 1597622)) (node (lf 47830433718279) (lf 14564335813) (lf 3227907) (lf 47830433718279)) (node (lf 125905692598437) (lf 990909030104334484) (lf 3490135) (lf 125905692598437)) (node (lf 12819226791) (lf 53332690034719) (lf 10470015004) (lf 12819226791)))) (node (node (node (lf 9518817198302440767492) (lf 132503030800529) (lf 141302345490653) (lf 548899)) (node (lf 7674566190327676371080) (lf 8523341871) (lf 1153054011597390000) (lf 16913031292)) (node (lf 1261056275853246472) (lf 15906480325) (lf 3473689) (lf 1261056275853246472)) (node (lf 12282290311) (lf 1777879) (lf 3187075) (lf 12282290311))) (node (node (lf 13221601413) (lf 846776247694688404) (lf 15973761190) (lf 16912449571)) (node (lf 15944596496403) (lf 1859779) (lf 2097336) (lf 14362329174)) (node (lf 8117414157133615939732) (lf 16040845519) (lf 3375413) (lf 8117414157133615939732)) (node (lf 828759099802157192) (lf 14698569883) (lf 85772107743256) (lf 828759099802157192))) (node (node (lf 1122313) (lf 12416622745) (lf 132507057823917) (lf 12080144436)) (node (lf 99516339626117) (lf 1695943) (lf 1153060608667254972) (lf 1925246)) (node (lf 319523) (lf 14698586323) (lf 3342663) (lf 319523)) (node (lf 12685025453) (lf 139103053766813) (lf 10469269532) (lf 12685025453))) (node (node (lf 86321394720901) (lf 8389107765) (lf 16040714415) (lf 15302312036)) (node (lf 100615582834823) (lf 114362498449544) (lf 3326211) (lf 100615582834823)) (node (lf 125906229502117) (lf 1540282755513507862) (lf 3318163) (lf 125906229502117)) (node (lf 16040452239) (lf 69825498701855) (lf 98966650126366) (lf 16040452239)))) (node (node (node (lf 1597573) (lf 12550840499) (lf 141302345474209) (lf 14228414548)) (node (lf 1204243) (lf 105015642808479) (lf 1859795) (lf 125358553464916)) (node (lf 17044376608787) (lf 8707854109071898083468) (lf 3359007) (lf 17044376608787)) (node (lf 10920940892388331929636) (lf 1777877) (lf 3506557) (lf 10920940892388331929636))) (node (node (lf 7231862348606289805445) (lf 105015777091735) (lf 893035) (lf 98967321215016)) (node (lf 29139004497941) (lf 14295867589) (lf 16980598971) (lf 131956428636256)) (node (lf 1302559) (lf 62128917192783) (lf 3277117) (lf 1302559)) (node (lf 1433773) (lf 68725987057755) (lf 92369177608216) (lf 1433773))) (node (node (lf 22541666230281) (lf 12819341499) (lf 139104127590573) (lf 123157382692916)) (node (lf 6641530511650192507012) (lf 14430101703) (lf 210015244501054) (lf 6641530511650192507012)) (node (lf 1859747) (lf 14698569875) (lf 3260747) (lf 1859747)) (node (lf 15906218149) (lf 121510330736797) (lf 10469531676) (lf 15906218149))) (node (node (lf 918828891648401540) (lf 103916399665309) (lf 13577312605488510992432) (lf 16912924796)) (node (lf 100615985488007) (lf 12175328519692063703106) (lf 3514795) (lf 100615985488007)) (node (lf 8412490009117514285188) (lf 999917878962176150) (lf 3473761) (lf 8412490009117514285188)) (node (lf 7583703087) (lf 105785658223678075989245982) (lf 117658348077086) (lf 7583703087)))) (node (node (node (lf 1597587) (lf 6863008549520194945170) (lf 130307497435301) (lf 15033720928)) (node (lf 12013707411) (lf 175926021685296) (lf 1024101) (lf 138552693194836)) (node (lf 120407194837147) (lf 7449862223) (lf 3424553) (lf 120407194837147)) (node (lf 101716168335525) (lf 1777817) (lf 3506559) (lf 101716168335525))) (node (node (lf 10134560903) (lf 828762948696850582) (lf 1925347) (lf 117659019165736)) (node (lf 46732801155093) (lf 14295801989) (lf 1711436585126035516) (lf 15772450916)) (node (lf 8191210140627843104918) (lf 15101206735) (lf 3440961) (lf 8191210140627843104918)) (node (lf 1925295) (lf 53332555767837) (lf 116558433779736) (lf 1925295))) (node (node (lf 10268778629) (lf 12550824091) (lf 9298226494919463764140) (lf 131953475846196)) (node (lf 17044108140563) (lf 14564253893) (lf 17248952545) (lf 17044108140563)) (node (lf 55528894308389) (lf 121510330671253) (lf 3375445) (lf 55528894308389)) (node (lf 7449600047) (lf 9298167940976811278492) (lf 125354795368476) (lf 7449600047))) (node (node (lf 96217938911367) (lf 139100905971885) (lf 141303419363537) (lf 14362001475)) (node (lf 7895918115861830975622) (lf 1794255) (lf 3211535) (lf 7895918115861830975622)) (node (lf 1324083581831888902) (lf 53332287348821) (lf 3391845) (lf 1324083581831888902)) (node (lf 3288670225) (lf 122609976598687) (lf 138549069316126) (lf 3288670225))))) (node (node (node (node (lf 548869) (lf 97318390276241) (lf 1585320401457348688) (lf 12080930868)) (node (lf 114909770817679) (lf 1135011022027194524) (lf 1153054011731837136) (lf 15302418532)) (node (lf 1261056275853262868) (lf 14027432133) (lf 3375385) (lf 1261056275853262868)) (node (lf 12282306727) (lf 14564384981) (lf 3539313) (lf 12282306727))) (node (node (lf 11074084997) (lf 846777897163571364) (lf 15235342503) (lf 1925283)) (node (lf 14161240211) (lf 1614019) (lf 696373) (lf 15772336214)) (node (lf 121508719763613) (lf 14966972615) (lf 3260715) (lf 121508719763613)) (node (lf 792726454291169416) (lf 14967070931) (lf 123154966773776) (lf 792726454291169416))) (node (node (lf 13355901063) (lf 12416639145) (lf 62129722662957) (lf 138549740404776)) (node (lf 117110136283283) (lf 1630279) (lf 1153060609606910140) (lf 16912449643)) (node (lf 1008894837687255184) (lf 16174948497) (lf 3178821) (lf 1008894837687255184)) (node (lf 4094009381) (lf 123709890978005) (lf 131951596797976) (lf 4094009381))) (node (node (lf 15944059559941) (lf 4094124061) (lf 16175194319) (lf 14228570196)) (node (lf 10256777031044682629126) (lf 14564237449) (lf 3252619) (lf 10256777031044682629126)) (node (lf 99517145063557) (lf 990910679573102740) (lf 3539287) (lf 99517145063557)) (node (lf 11745419407) (lf 69825498701911) (lf 10603487262) (lf 11745419407)))) (node (node (node (lf 1106053) (lf 797232803100295312) (lf 141302345490641) (lf 1597475)) (node (lf 7674638256168252850316) (lf 8523341855) (lf 2056419) (lf 1597566)) (node (lf 119307280507029) (lf 13758931085) (lf 3490073) (lf 119307280507029)) (node (lf 6715398561535624495238) (lf 14564384921) (lf 3219847) (lf 6715398561535624495238))) (node (node (lf 11074183301) (lf 846777897163456660) (lf 15168225446) (lf 16912769148)) (node (lf 29138736029715) (lf 1613893) (lf 17181638840) (lf 125359358771296)) (node (lf 8117414157133615939724) (lf 14966972559) (lf 3391797) (lf 8117414157133615939724)) (node (lf 385069) (lf 9224371956933029675162) (lf 86871619387416) (lf 385069))) (node (node (lf 22541666164743) (lf 12416524441) (lf 139104396091597) (lf 13087703092)) (node (lf 117108525670533) (lf 1761479) (lf 69826438225983) (lf 138554572243056)) (node (lf 1351843) (lf 14295916691) (lf 3162443) (lf 1351843)) (node (lf 15906250925) (lf 123709890928845) (lf 92369446043676) (lf 15906250925))) (node (node (lf 95118293082253) (lf 4094009373) (lf 1080995317913600174) (lf 1491051)) (node (lf 100615985488019) (lf 118760544960648) (lf 3350935) (lf 100615985488019)) (node (lf 125906229436549) (lf 1540279456911376406) (lf 3375457) (lf 125906229436549)) (node (lf 1450033) (lf 69825364451415) (lf 12215107614) (lf 1450033)))) (node (node (node (lf 1335431) (lf 12148170899) (lf 1876195) (lf 14362001443)) (node (lf 1543675923) (lf 105015844192430) (lf 1859763) (lf 14227955796)) (node (lf 32437673631771) (lf 5436465223) (lf 3309863) (lf 32437673631771)) (node (lf 10920940892388331929608) (lf 14564368537) (lf 3359103) (lf 10920940892388331929608))) (node (node (lf 1105927) (lf 101717107859607) (lf 909419) (lf 12215189544)) (node (lf 46731190542357) (lf 15369609413) (lf 16846119099) (lf 138553498501216)) (node (lf 10551960982613777399830) (lf 62128917192781) (lf 3350935) (lf 10551960982613777399830)) (node (lf 1532077) (lf 53332555816989) (lf 98966247473176) (lf 1532077))) (node (node (lf 9731907719) (lf 16845873339) (lf 139104127393965) (lf 125356405981236)) (node (lf 7822122132367603810436) (lf 13893165191) (lf 1720444884026638398) (lf 7822122132367603810436)) (node (lf 1351717) (lf 8043744303020015894674) (lf 3293515) (lf 1351717)) (node (lf 15906349229) (lf 139103053717661) (lf 116558702215196) (lf 15906349229))) (node (node (lf 9961593105864873598982) (lf 139100906021045) (lf 13577312605488242360368) (lf 1491070)) (node (lf 118208171532423) (lf 1695949) (lf 3547567) (lf 118208171532423)) (node (lf 8412526037914533249156) (lf 972895731106496662) (lf 3490145) (lf 8412526037914533249156)) (node (lf 3288703017) (lf 123710025195735) (lf 123155906297886) (lf 3288703017)))) (node (node (node (lf 873787397950718084) (lf 1482805) (lf 129757741859012) (lf 15301640227)) (node (lf 14161191059) (lf 21475344432) (lf 1024085) (lf 14228111444)) (node (lf 120407060603027) (lf 14027448519) (lf 3457321) (lf 120407060603027)) (node (lf 101716705222823) (lf 14967087323) (lf 3539327) (lf 101716705222823))) (node (node (lf 11208302727) (lf 855785096552431766) (lf 2056427) (lf 123156577386536)) (node (lf 83418980840616371454885892) (lf 15369543813) (lf 141304224768237) (lf 131956697071716)) (node (lf 8191210140627843072142) (lf 16174948559) (lf 3473729) (lf 8191210140627843072142)) (node (lf 1532067) (lf 68725987057741) (lf 117657945423896) (lf 1532067))) (node (node (lf 11342520453) (lf 16845856923) (lf 1957999) (lf 138550545711156)) (node (lf 47830433718291) (lf 13356277897) (lf 141304157569248) (lf 47830433718291)) (node (lf 55528088969221) (lf 990910679573217476) (lf 3391829) (lf 55528088969221)) (node (lf 11879702695) (lf 1826911) (lf 10469859356) (lf 11879702695))) (node (node (lf 927837190414786694) (lf 139100905971869) (lf 141303419363505) (lf 14362894422)) (node (lf 7896026202252887867526) (lf 1794243) (lf 3440913) (lf 7896026202252887867526)) (node (lf 100617059377319) (lf 48934106603545) (lf 3285391) (lf 100617059377319)) (node (lf 7583703081) (lf 1008928926708973774) (lf 10604232734) (lf 7583703081))))) (node (node (node (node (lf 155655) (lf 132503030833321) (lf 1585320401457315920) (lf 1490979)) (node (lf 97317584773261) (lf 1564735) (lf 1085498367919390896) (lf 16107724912)) (node (lf 10330573011789929414664) (lf 14832771277) (lf 3408153) (lf 10330573011789929414664)) (node (lf 11342766215) (lf 15101272279) (lf 3252619) (lf 11342766215))) (node (node (lf 13221568645) (lf 846777897163571348) (lf 16040648871) (lf 16107044899)) (node (lf 7748434236364146507923) (lf 1630403) (lf 17248755897) (lf 131955757547606)) (node (lf 121508719730829) (lf 16040714439) (lf 3309867) (lf 121508719730829)) (node (lf 828755251310133384) (lf 16846151899) (lf 125353990062096) (lf 828755251310133384))) (node (node (lf 13356032135) (lf 12416639129) (lf 139104396091621) (lf 11275321384)) (node (lf 99516339658901) (lf 1468216364241534982) (lf 1153060609606779068) (lf 16913358972)) (node (lf 1335331) (lf 8855446076609906966672) (lf 3227975) (lf 1335331)) (node (lf 4094009357) (lf 139103053766869) (lf 138548666662936) (lf 4094009357))) (node (node (lf 42333143965709) (lf 4094074925) (lf 16175194287) (lf 14362787926)) (node (lf 100615582834835) (lf 118761216065732) (lf 3260675) (lf 100615582834835)) (node (lf 125906229469349) (lf 1761367) (lf 3277149) (lf 125906229469349)) (node (lf 16040452263) (lf 53332690001951) (lf 10940039198) (lf 16040452263)))) (node (node (node (lf 1204357) (lf 1080961229026328720) (lf 123709890961617) (lf 1597603)) (node (lf 7674638256168252850312) (lf 69823216705567) (lf 2056403) (lf 117661971955796)) (node (lf 119307280507017) (lf 15906611405) (lf 3522841) (lf 119307280507017)) (node (lf 1384489) (lf 15101272277) (lf 3391869) (lf 1384489))) (node (node (lf 13221666949) (lf 101717107957927) (lf 15973531814) (lf 1032227)) (node (lf 46730922074131) (lf 11953868503918561476612) (lf 1769656) (lf 15033262176)) (node (lf 8117414155484147122316) (lf 16040714383) (lf 3506485) (lf 8117414155484147122316)) (node (lf 876591) (lf 1810525) (lf 10200834072) (lf 876591))) (node (node (lf 13745036271621) (lf 833265998702641304) (lf 139104396091565) (lf 116560312827956)) (node (lf 117110136348821) (lf 14430036103) (lf 210015244632158) (lf 16107159664)) (node (lf 1368227) (lf 14698602707) (lf 3195211) (lf 1368227)) (node (lf 12684992677) (lf 123709890928797) (lf 98966515908636) (lf 12684992677))) (node (node (lf 112710479126669) (lf 8389107741) (lf 1974385) (lf 1925302)) (node (lf 118208171532435) (lf 118761216065672) (lf 3416479) (lf 118208171532435)) (node (lf 6641602578041397330052) (lf 12617996333166656798742) (lf 3408225) (lf 6641602578041397330052)) (node (lf 3288719401) (lf 69825364418639) (lf 13087522846) (lf 3288719401)))) (node (node (node (lf 1597575) (lf 12550856883) (lf 1876069) (lf 14362632278)) (node (lf 10134659219) (lf 105015844126878) (lf 1728691) (lf 15772319828)) (node (lf 87421711769747) (lf 7449747535) (lf 3375401) (lf 87421711769747)) (node (lf 10920940892388331913224) (lf 1843417) (lf 3383707) (lf 10920940892388331913224))) (node (node (lf 1543577607) (lf 855785096552530086) (lf 1941739) (lf 13087604776)) (node (lf 29138736029701) (lf 13758931077) (lf 1135045110511911098) (lf 15033417824)) (node (lf 7010483411371519295630) (lf 62128917192721) (lf 3375425) (lf 7010483411371519295630)) (node (lf 1433763) (lf 53332555767885) (lf 12215058456) (lf 1433763))) (node (node (lf 10268778631) (lf 12819325083) (lf 8855504637150434525356) (lf 12080472116)) (node (lf 7822230220957885309074) (lf 14430036103) (lf 17249050865) (lf 7822230220957885309074)) (node (lf 29140078370853) (lf 1744981) (lf 3342667) (lf 29140078370853)) (node (lf 15906218125) (lf 139103053652125) (lf 117658213859356) (lf 15906218125))) (node (node (lf 87420906365063) (lf 139100906021021) (lf 13577312604388730732592) (lf 14227767363)) (node (lf 118209782210711) (lf 1679555) (lf 3383707) (lf 118209782210711)) (node (lf 8412526040113556504708) (lf 999917878962077846) (lf 3514795) (lf 8412526040113556504708)) (node (lf 3288702993) (lf 123710025162959) (lf 125354929586206) (lf 3288702993)))) (node (node (node (lf 1089541) (lf 1387141674136010772) (lf 129757741858980) (lf 15302156388)) (node (lf 10403111059) (lf 21475328048) (lf 1024053) (lf 123159664394326)) (node (lf 1286173) (lf 14966989007) (lf 3506473) (lf 1286173)) (node (lf 101716705222821) (lf 14832853203) (lf 98965710602256) (lf 101716705222821))) (node (node (lf 13355786375) (lf 855784546461073558) (lf 1941613) (lf 125355600674856)) (node (lf 117108257235091) (lf 125908377247941) (lf 141304224768221) (lf 138553766936676)) (node (lf 8191210140077751713934) (lf 14027448465) (lf 3506497) (lf 8191210140077751713934)) (node (lf 1925307) (lf 53332555702301) (lf 123155503644696) (lf 1925307))) (node (node (lf 11342585993) (lf 9224227824150620029082) (lf 69826572574799) (lf 12080627764)) (node (lf 17044108140551) (lf 14564335815) (lf 3162371) (lf 17044108140551)) (node (lf 99517413531813) (lf 990910679573217428) (lf 3359063) (lf 99517413531813)) (node (lf 12819243183) (lf 53332690034775) (lf 131951865233436) (lf 12819243183))) (node (node (lf 1187857) (lf 139100905906333) (lf 141303419347153) (lf 15033172035)) (node (lf 1253401) (lf 1053962173398220994) (lf 3277077) (lf 1253401)) (node (lf 96218610196615) (lf 53332287348761) (lf 3342703) (lf 96218610196615)) (node (lf 97318524493969) (lf 1008928926708908190) (lf 11274616867) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4e28485890ae1 0x8b236ac2110471 0x7236bc0cb02ca 0x15ea02bc05700b6) (w 0xc34039405b8b22 0xf9c1bf836e80e7 0xdbe2cb855e861b 0x14122bdc4950855)) (q (w 0x7236cc36b06de 0xd741af802f0186 0x1b762cb85948db7 0x1b7e06882bb06c1) (w 0x193a186c0e10619 0xe4c2dd46e18726 0xe5c2df46e38736 0x164429c46e58736))) (q (q (w 0x153e2c6854e8dcf 0x403a82f309f6 0x165c2b64001800a 0x101c03ac595000b) (w 0x16362c8855c89f7 0x10b2002c0050abd 0x15dc2ba46e9830a 0x14b2376c53f0dd7)) (q (w 0xb341ba46ef8dce 0x1bce159835c8de3 0xd9237ac5970a6d 0x10fc26446f78566) (w 0xae432a46f9875e 0x149c2b585548df7 0x89a37ec1b105e6 0x31400e46ff842a)))) (q (q (q (w 0x6c427685288e03 0x1c0e13e84c68a53 0xd7a382c2870539 0xf4c17f470787aa) (w 0xc1417747098792 0x1644296430585da 0xf5c22684ca8b23 0x1c3616783748e17)) (q (w 0x10ba387c2190039 0x9f41134711830a 0x1c5637a85948e27 0x1bbc14f4717853a) (w 0x1c6612484aa8ddf 0x1c6e0a6814f034d 0x6c238ec3cb05fd 0x61c0d445278a4e))) (q (q (w 0xd4c08e83ac8e3f 0x179c2f7801c823b 0x179e1088712875b 0x1c022f7c7090db5) (w 0x1bbc10f40d181a2 0xbfa36dc15b03fa 0xd841b2834b061e 0x66c0e9816f005a)) (q (w 0x1a8415c841d0842 0x1a940a786510946 0x9411546ef895e 0xf44183828305e2) (w 0xbfc00e82b306ca 0x1c0624b834b069a 0xbfc10a83a10931 0xd7c15d82b3003a))))) (q (q (q (q (w 0x1c06068870106c2 0x90c0c681b30372 0x53c08f86ef0492 0xd92377c4af0d4a) (w 0x741e982b3019a 0x17bc1a5834d05fe 0x1bbe37785d70e13 0xb2c16686a50d1e)) (q (w 0x11c0a782a70702 0x1bda389c379084a 0x1bde1a582ff07a6 0xacc178830706c9) (w 0xd2c1a682ff00ae 0x116c24384dc80af 0xae416c82ff078e 0x15c1b0835f0566))) (q (q (w 0x2fc00e4057854e 0x15e15380570192 0xde425782470ccd 0x2fe16687130b7a) (w 0x326198804b05e1 0x1c4e2da82430b6d 0x1c86123824b0c91 0x91c33247138e26)) (q (w 0x12fc24c47238b76 0x16cc0c285b68e4b 0x163e373858e8e4f 0x14ea373c3790951) (w 0x1162394c51b0b12 0x1c8c257472b8616 0x2fc1bd837f06f2 0xc941d483fc8e47)))) (q (q (q (w 0xd7a09bc13d026e 0x15a396c499097e 0x109c023814f0596 0x6cc0dd81dd00af) (w 0x53c123824d031a 0x12bc20084a9008e 0x16dc397c3790e46 0x1082398c0bf06fe)) (q (w 0xd2c17f47338572 0x1cde0fe829e8e6b 0x107424c84510e69 0x171c2e084b30572) (w 0x1ce62e1849f0946 0xb439986db0b81 0xf442e283650152 0x70239dc2b309ae))) (q (q (w 0x1cc40c4822f0e72 0x12bc212814f054e 0xb2c2e183790e46 0x1cc605f837f0e5e) (w 0x12c439cc49f0b8d 0x1cfe1a584990e7b 0x171c2e084530839 0xbfc159849f0946)) (q (w 0x63c0c6822f0e7e 0x170c1bc84af029e 0xa9c39887270366 0xb2c3918425008e) (w 0x1c8e05f837f0e5e 0x1c042f780cf0ded 0x17be0c681b30372 0xde425787230e25)))))) (q (q (q (q (q (w 0x1ce205fc0bf06fe 0x1bde1c982690e76 0x53c12482430bdd 0x16ca2f7c393095e) (w 0x12a42db82450dee 0x1bde2da8393095e 0xd341ae83d10e71 0xa9c15986f7003a)) (q (w 0x16d41c98047029e 0x126411785b68def 0x1bdc17f834b0e7a 0x1c242d585ef0b6a) (w 0xa9c1658393095e 0x170c2128047029e 0x554296821e8def 0xf94201452d89de))) (q (q (w 0x5540c947018b92 0x15862c485608e47 0x9a414f47278b32 0x1cc6146829c8e5f) (w 0x148c39dc58709c5 0x74c22c473d8016 0x70239fc41d0842 0x162428d474184f6)) (q (w 0x1d0613a87408e87 0x1cec2a84745844e 0x8a239dc2f30016 0xf941b447478422) (w 0x1d2e228841c8e93 0x702266c4cd080d 0x1c7213bc27704fe 0xbc189427f87ae)))) (q (q (q (w 0xbfc0e0801d08aa 0x4b408d81190132 0xc4e13f82770262 0xbfc00e84b10239) (w 0x9fc189806f00d6 0x1d4269406f8282 0xa341f58407023b 0x4e412b829487af)) (q (w 0x13b4275413d827a 0x13ae10a80a6852b 0x10840e684810e55 0x9240b3841f0356) (w 0xa440e781c089db 0x84436a8229044e 0x1c76060801c839f 0x158a395c2170931))) (q (q (w 0x100426e45638aee 0x1c0638085bc8e9b 0x7437fc0c10dfd 0x3042f346d78dae) (w 0x8e407685ac8e9f 0x86414e8287051a 0x1d4625185c08b5b 0x14dc2d684a50e25)) (q (w 0x17241b4855f09ee 0x1d422d6c1fd0b6e 0x1d4e017802d0842 0x1d56218815b0325) (w 0xbfc09783ab0931 0x10742288029097a 0x170415e812f8842 0x1c4c11787530eaa))))) (q (q (q (q (w 0x16dc2e18179054e 0x1d6610b81c08eaf 0x170420e8453025e 0x9dc15387530eaa) (w 0x32c2f3412f8b86 0x1d4c09785b48ea7 0x743ab84af05b6 0x16cc13b81fd0b5a)) (q (w 0x16ac2db81850312 0x15b438083af0776 0xda42af84f70a2e 0x17143a685c907ca) (w 0x11c0bc814f054e 0x16f416585c3084a 0x2fc37b85bb059a 0x15b4201412f858a))) (q (q (w 0x1c062af84f70b5b 0xf941dc875786d2 0x4bc26b85c90b8e 0x2fc16282cd0b7a) (w 0x100a097c6f70b76 0x1c4c257475b8772 0xe9425884988ebb 0x11540e043a587fa)) (q (w 0x131c25884b305fe 0x9fe13f82770996 0xff637b84a50b75 0xff422ac7130955) (w 0x734242412f825e 0x1c0418641cd8912 0x1bde1c284a887fb 0x1a62380c1fd0539)))) (q (q (q (w 0x1d7e1c982df0912 0x1d860ee819d0319 0x19923b1c3930d1d 0x7b414f47658726) (w 0xe4c34e47678912 0x1dae0c287648ed3 0x422287c4f50a1d 0xcdc203476d81b2)) (q (w 0x1394271800a8edf 0x139608c813a89c7 0x4223b8c3e50ccd 0x14a42bf477380a6) (w 0x6243ac82388aff 0x8441124775829e 0x85c12c84988eef 0x6240a781c10eea))) (q (q (w 0x148627a85208ef3 0x14c23bdc2150039 0x1cf40d844f589ea 0x1cf612187468a63) (w 0xbca291c5230361 0x9cc0e045518aa2 0x5943bd427384f2 0x160213cc22d044e)) (q (w 0x11dc2b985818b06 0x135c36745738812 0x12cc395477b8da2 0x6740e0818d0efb) (w 0x53c24481cd03ba 0x1dfe025810a833b 0x89a3aac1fd0ea9 0x90c3bb4781805a))))))) (q (q (q (q (q (q (w 0x1e1612186d48f07 0x2a3c3c453083d 0x1b5a26fc4e109be 0x128435f46d78492) (w 0x89c016871c8f13 0x84412182730f06 0x1de40b587888e3b 0xb400e809d012e)) (q (w 0x8442128783044e 0x53c02386c70486 0x28c24c4779854e 0x70412982550f0a) (w 0x10840b6816b003a 0xb6c3bc84a10d7e 0x6241218211095e 0x1094023814f054e))) (q (q (w 0x14723bcc6730d8e 0x160e285851d8b06 0x1de43c4c4a50cb9 0x1e2e14387848ef3) (w 0xf9c1fe478d81b2 0x1de624e877887fb 0x1c760a781890e39 0xbfa3c7c5d70cce)) (q (w 0xc4c09683430236 0x142208dc2770282 0x162629d83138b12 0x1e4e14e8791820a) (w 0x1bc035870f0749 0x17ac2e7859f0236 0xeec19883370596 0x100c203828d075e)))) (q (q (q (w 0x14dc2b681fd053a 0x6140c484f70c66 0xf943a486490abe 0x194432f86590cb6) (w 0x53c20082c5054e 0x72035c425008e 0x412387c74f0ea6 0x1e1411380d90152)) (q (w 0xa7414f828704c2 0x157c27b85050a6e 0x178c2ef81fd0e92 0x844121870f0b9a) (w 0x53c16282a7030a 0x1db23a7c0bf008e 0x50404781370096 0x101c19883370b42))) (q (q (w 0x157c27b85050ada 0xf943a486710bda 0x1db633a8401058a 0x19c431a828d0e01) (w 0x157c27b85370cea 0x774380c76d061a 0x1b5c0c681e503c6 0xa9c3a785d104fa)) (q (w 0x1ac023814f058a 0xb343bc84d7094a 0x1d5a36bc0bf025e 0x1e3414e474f87ca) (w 0x1d5e2828537020a 0x5ac3b6c4a10d81 0xa440e0827b0f06 0x157c1b680d90f0a))))) (q (q (q (q (w 0x191c0fe875709ee 0x19d42fe81850312 0xff43a7877b0d96 0xb1436b83bb016a) (w 0x129403584b9029e 0x4bc166877909ae 0x1c8c21043fd817e 0x128426886a108e2)) (q (w 0x13cc28d85750812 0xa7429d853f09e2 0x12bc14381fd05b6 0x61412187850c76) (w 0x1294035842502f2 0xff435386ab017e 0xeec3bc84d7059a 0x165416683fd0cce))) (q (q (w 0x5b4076801c88e3 0x128435086670842 0x100c15683eb0be6 0x13c42ae857106b2) (w 0x414283850909de 0x53c153847101b2 0x12940358425008e 0xb341fe86ab017e)) (q (w 0x2d41dd877909ae 0x128415842ad825e 0xbcc2a684e10a8a 0x841f483e1066a) (w 0x42c1ac84030812 0x13dc282855b0ada 0x4bc1dd80b5055a 0x1aac351867b017e)))) (q (q (q (w 0x135c16683fd0d4e 0xff4352878f0ef2 0xa9c26b84a500d6 0xb343bc80bf008e) (w 0x199c3a486748043 0x157c16680bf058a 0xff60a78760855b 0x17f2035c4a500d5)) (q (w 0x1942186c6ab061a 0xc343a48471894a 0x35c01980870276 0x5c41d58353003a) (w 0x111c13f819d05fe 0x12141068437089a 0xe940358489039a 0x6241218231045e))) (q (q (w 0xa9c06c82ad030a 0x109c023814f058a 0xb7c25580bf084a 0x12a416582db05c2) (w 0xd5c16687790042 0xce2af812f0802 0x199c255824308e1 0xb142af803306da)) (q (w 0xce1668021017e 0x90c035c4a50cbd 0x1c02043c4ab0cea 0x9fc0f281e30302) (w 0x12243a783bb0ba2 0xa9c1fe86670cde 0x109c023814f058a 0x130c1d7874e81af)))))) (q (q (q (q (q (w 0x5c621b843d0d4a 0x11c20cec4a50b9d 0x6741dd840307ca 0x624121817104fe) (w 0xb14153808701ae 0xb7c25580bf029e 0x1de401084a90596 0x13dc2b6812f059a)) (q (w 0x6243b240218066 0x15fa019c4a90042 0x134c0ed84630512 0x843af4087899e) (w 0x175206bc4270952 0x18e413f81fd0e5e 0x1b8416583930d2e 0x90c25482a70a6e))) (q (q (w 0x12ac023814f031a 0x13dc2af836882e3 0xb141f28171033b 0x35c3b48021017e) (w 0x35e01984a90042 0x1d2414f86f50abd 0x1a7413f85d504d2 0xb2c1c986e10d2e)) (q (w 0x8405f82c5054e 0xcc0c682430952 0x7b42558047029e 0x12a4010876b01ae) (w 0x35e16687628067 0x35a0b8c0210cc9 0xce25480210066 0x13dc0e6c55f0e91)))) (q (q (q (w 0x101c106c56d03b7 0x1a741f282c50662 0xab615a841c84ff 0x83634e82c50419) (w 0x175216fc2c50e91 0xa3413485f100de 0x13dc29b829d053e 0xcdc2d182df0abe)) (q (w 0xf9413f820d080e 0xb34165868f074a 0x624117863903fa 0xa9c3278171030a) (w 0x1094023814f0802 0x1a6434e8697017e 0x1be010803309ae 0x8403782430cc9))) (q (q (w 0xa7c090840280df 0x13dc29b856d0eae 0x7f406b83e5039a 0x61438786390baa) (w 0x53c16282a70cca 0x1a6434e80bf008e 0x4bc010803309ae 0x46a090c06f095e)) (q (w 0x168c229816f0052 0x107421085f10baa 0xa341348337075e 0xa7c20384030d26) (w 0x14dc2b68755053a 0x7f432786970a2e 0x35c1f281db0c72 0x6140c482cb05b6))))) (q (q (q (q (w 0x5e40a782c5054e 0x1a7405f8425008e 0x1bc25784d70d32 0x199401080330242) (w 0x6fc17f406f8042 0x2841e380d78436 0xd84396835f0612 0xf1c06b84988237)) (q (w 0xbc1ae84bf07a2 0xdcc08d8097003a 0xa9c16983850692 0x1dc42128047029e) (w 0xb2c37740d787ba 0x11c0a782a70d4a 0xd241b9411b884a 0xe4c25782350236))) (q (q (w 0x35e1ee83e501ae 0xbfa090c39300dd 0x126425884bf0de6 0x101c19882f082e3) (w 0x13dc1b2856d0046 0x742af83af0566 0xd343a4874f05fe 0xa9c32081710696)) (q (w 0x32420341bf858a 0xf441b280a90216 0x5c2064c56d0a0a 0x1d5435d41cd8e6a) (w 0x10dc32c86c3083a 0x145c26b80c9039a 0x19643aa86c28193 0xacc15c81cd0d76)))) (q (q (q (w 0x76c26b85170192 0xb34165811b037e 0x61409084af045e 0x5e40a782c5054e) (w 0x35c05f8425008e 0x326097803300de 0x192406bc4a30cd5 0x66c21287330237)) (q (w 0x32403784af049e 0x19d4064c06f0726 0x1b0401687328243 0xacc36d801d06ca) (w 0x9a4059834d07a2 0x8bc2f18171039a 0xb2c1c984af0e12 0x1b2c09081850c8e))) (q (q (w 0xa9c064877b0cbe 0x4bc2128047029e 0xce03780330972 0x604124874104f1) (w 0xb2c2f740c9829e 0x4862128047054e 0x53c0c682110e89 0x1bc090803282e3)) (q (w 0x6fe1c984ae8303 0x8360c681cd8486 0x53c0c781810376 0x606019806f008e) (w 0x32210dc6410241 0x60410d81850cde 0xa9c037803301a2 0x6fa019c047029e)))))))) (q (q (q (q (q (q (q (w 0xb04210406f8492 0x8340dd81208193 0x1be023814f00de 0x3461e0874f0d39) (w 0xb1406882cd0d1d 0x84037869b017e 0x1c7433240d18066 0x11c15380d10baa)) (q (w 0x1be010806f0d2e 0x1a6c037849f0c9d 0x19ca010c0330042 0x48601980d1893e) (w 0x53c15383930e11 0x5042d04181808e 0x76e0ed8504841b 0xbc415c84a30d7d))) (q (q (w 0x12c02985a9068a 0x1b343bd81db0216 0x1cca0edc0b30726 0xa7c35f85390a5a) (w 0x2cc0ed81fd0db6 0xb2c0c085e104d2 0x2fc21282c50d52 0x1914363812f0042)) (q (w 0xb340198121030a 0x45e08b80a6825f 0x48432441db8186 0x86e1c984a88243) (w 0x197a090c06f0241 0x10fc25d427987ca 0x167c32d8345090e 0xa7c0f681fb03fa)))) (q (q (q (w 0x15d42bb853f0b26 0xf0413782790806 0x196431981810b9e 0x1bc05f84270ca2) (w 0x48412282cd0596 0x127c0108393095e 0x2fc097865c817f 0xcc03780210436)) (q (w 0x3fc1ca875c8043 0x1be39080208067 0x1bc05fc39b095d 0xeec2f0406f8042) (w 0x91c1c684ae8243 0x6061ca84ae825f 0x8413cc247017d 0xb4e1a6870684ff))) (q (q (w 0x15c16dc4a50cc9 0x10040dd83fd0366 0x934023814f031a 0x9fc1cd84a9095e) (w 0x4e2010c02100de 0x9340c040578132 0x97412d849880df 0x96e12680be8273)) (q (w 0xfcc179854f0ad1 0x1f60f2807c84bb 0x12ba0f2c1fb053d 0x92c257427f848e) (w 0xb7e39084ae8497 0xa12125c39b0495 0x12a2140c281036a 0xe5c33442858736))))) (q (q (q (q (w 0xe361cb84a8861b 0xa7a1cac2430955 0x9bc14f43a58f22 0xff614684d287e7) (w 0x3a411c442587e2 0xe1425740e9848e 0x113605a85d0884f 0xa5a03cc079011d)) (q (w 0x10b2047c1b3036a 0x3407d4463882a 0x1e043c14471801e 0xfd41b844bf8422) (w 0xd441ba43f5869e 0x12ba268c0f10987 0x5cc11244e1872e 0x8ea277c1b50426))) (q (q (w 0x11b2022c045008e 0x105421544f1864e 0x13de0c4823689e7 0x10a2284c11904bd) (w 0x111c262451b88ba 0x153e01f842c8a5b 0x8a22adc4950449 0xa54005455d892a)) (q (w 0x157e1298296852b 0x8ea2b4c1e7046d 0x78e10886d503c6 0x15022afc6d50abe) (w 0x1c9c1b545418a86 0x157a2b8c3f1084a 0x84411381e3039e 0x15d60218236839f)))) (q (q (q (w 0xab227bc29309ed 0x105421442ad8892 0x109414687168aff 0xa40e881728b27) (w 0xae01580728053 0xa2020c04100f9 0x10f425b4029829a 0x1f6154835480e7)) (q (w 0x632161c2a50585 0x10e4236418d829e 0x115e21b845686ab 0x116a22cc43708b1) (w 0x5340b94437886e 0x5be0a6816e82e7 0x5da0bac14d02e9 0x10e42784177829a))) (q (q (w 0x5ee0a5817a88b7 0xb1a158c2a10561 0xa8415742c78546 0xabe02c871e8543) (w 0x1d22236c243097d 0x91425744b786f6 0x13c61c584ae897f 0x2a0dec1bd09dd)) (q (w 0x139c00544e989d2 0x6c629281b08017 0xbca273c54d05e5 0x155417944ef8aa6) (w 0xbce2ab82f28a4b 0x1432289c5970a25 0x150c288450d8aee 0x139e2c584e68a23)))))) (q (q (q (q (q (w 0x2a2a1c5870a8d 0x15f40d8400b8afa 0x13be2be84ee8363 0x13a22a3c56b0a91) (w 0x15ac29244e98ad6 0x140629a85008a4b 0x7227cc53509f1 0xaa400e42f985f2)) (q (w 0xa96152801c8553 0x7229ac60d0039 0xaac00e42a7854e 0xbde17b801c8557) (w 0x7217ec2fd0039 0x1a1400e45498c6e 0x154e33c801c8a9b 0x722aac68b0039))) (q (q (w 0x1a1c00e45578d1a 0x15de33e801c8ad7 0x722bec6630039 0x1a0400e45878b72) (w 0x76326801c8b17 0xbfa00dc01b05fd 0x4c17f45958c1e 0x5e00b82fe8027)) (q (w 0x14d217fc6250b29 0x54c1554535828e 0x152630085488557 0x154a2a6c61f0a99) (w 0x18b42aa45538c26 0x155e31885568aab 0x15da2b5c6290ad5 0x18242be45778c2e)))) (q (q (q (w 0x161e2d885868afb 0x722c5c61b0b15 0x1dd411e401d8c0a 0x165e15d82a88b2b) (w 0x16e6134826b0bc1 0x17be0b382150451 0x8a22f9c28d0ce9 0x10aa2fec21102ca)) (q (w 0xb4112460d830a 0x6f60de82130c1f 0x110e22183350ae5 0x89a2b9c1d308ad) (w 0xbca0dec213037a 0xdd230fc333066a 0x2c40854625891e 0x102437c84768c6f))) (q (q (w 0xf8e1f184028c83 0x11ca266c4cd08e9 0x64a219c433086a 0x13320a4c14b0292) (w 0x140a0a5c5790b0a 0x2bc01c80e50016 0x42c08481950172 0xe629081490a1e)) (q (w 0xec4072c3e10805 0xf8e1d883e288e7 0x36e05780db0209 0x133605481550455) (w 0x6c613881b10a65 0x65a138c3b70885 0x1d0c189810b099a 0x2e00584fe8887))))) (q (q (q (q (w 0xd7a072c3b501c9 0x1bca266c3d5019e 0x2ac27444ff87a2 0xcd619a84088a07) (w 0x422147c28f09a5 0xdc206fc04d01be 0xd241c18533859a 0x11d418d84068c9b)) (q (w 0x10ce219861f05e6 0x1c32331c38306bd 0x139c2ac40f581ea 0xe0c1b943398672) (w 0x79c3a044e78692 0x2f22acc14f0872 0x2e4085400b8016 0xc04150467980a2))) (q (q (w 0x2bc05583c28543 0x154427784e30ace 0xc061a486628157 0xf0e1158491098d) (w 0x10a221ac435099d 0xc5c26744ef859a 0x2a1f4c3e9080e 0xc4152400b812a)) (q (w 0x159e1808664812b 0x4c00d80170a99 0x57402881968cc7 0xd241c186f082bb) (w 0x199406785668cf7 0x160c0cb45678ba2 0x53404a45838216 0xd8418483da812b)))) (q (q (q (w 0x19f600d82a687b7 0xf8c06f80db0e75 0x1b4c08440db8cf2 0xdd41ee80d90806) (w 0x7d429340df86e2 0x62421543e383de 0x5c2bb468188ce 0x15de352801b0026)) (q (w 0x65614e87290329 0x1a1616780f906e9 0xa2c0e3800100d1 0xa7414f80830102) (w 0x42a000c53b09fa 0x1c5426a40698b12 0x12cc2644081853a 0x71e36e84d28107))) (q (q (w 0x6f227ec45d099d 0x12cc262458984aa 0x1ddc23681728d0f 0x119c217468b8486) (w 0x1a6034829c8d1b 0x1e142af808f0d15 0x1a8e00b80948abf 0x1c2a352c6ed0805)) (q (w 0x36a355c4d704fa 0x14ec29f83130dd6 0x36e040829d08be 0x100a365c0a90bcd) (w 0x53411246d78782 0x1b4c20346ed82a2 0xb3c33e46ef8216 0x74c21b467d8592))))))) (q (q (q (q (q (q (w 0x49404484870456 0x49612185ec8113 0xa611580290251 0x9cc09382030119) (w 0x85404f80890052 0xcac19680550afa 0xdc41ba82ef07fe 0x33c1e483d30cfa)) (q (w 0x174433785670c12 0xd141a486df06ae 0x16841c5818f0802 0x226250866a8053) (w 0x135c014808d8cca 0x5c15240298486 0xf241e983610036 0x19bc2b38609019e))) (q (q (w 0x27e1a483570ba2 0x1b0c00d80170ad5 0x137426685d0824f 0x4a61c584010692) (w 0x10c40fe827101b5 0x19b430385f30702 0x199433586710cc2 0xa4094867507d6)) (q (w 0x19ca014c1250486 0x36e26b866b0936 0x44c02681590a61 0x4d40ca8193022a) (w 0xdd421780d902f2 0x144c3a182cd02ba 0x117423085370a76 0x10c40fe8081053a)))) (q (q (q (w 0x19b430385f307d6 0x19d433586710cc2 0xe2c1a480db81b6 0xa404681250486) (w 0xd2436f40298486 0xea4159867c8227 0x29c1b084e706ea 0xd2410a80c501de)) (q (w 0x3d42be40ef8226 0x19bc1a4811301de 0x15417740ef8c12 0xc1416182ec822b) (w 0x4d62508664824b 0x90c1c5866b01de 0x79c0c640298052 0xbba0cac42d0852))) (q (q (w 0x18a101c055068a 0xcf41ba82ef0076 0x3fc094809f0592 0xe2c0898349031e) (w 0x4d41c5834901b6 0x1fc121866b0bda 0x9c173407f8052 0xb0c173409f85de)) (q (w 0x3be1c580ee81b7 0x10b4006803d0249 0x63c06f8493032a 0x19941dc83810716) (w 0x14c26b8673059a 0x4248844281bf 0x97413e84f90992 0x10fc2e886730866))))) (q (q (q (q (w 0xeec1dc83b10636 0x102423a8477075e 0x9c42bc8585080e 0x19c421883370072) (w 0x19940fd838101be 0x14c33586610cda 0x1fc07781330052 0x3141b040018486)) (q (w 0xe630782268053 0x61c58001095d 0xebc1dd87030ba1 0xe2c00084a880ff) (w 0xb3c07c83768003 0x37e1a882a8818b 0x1d62018075099d 0x3be0678273044d))) (q (q (w 0x1a840df84a10d1d 0x600086670486 0xfac089c28d0101 0x4a61bc84ae824b) (w 0xd52099c4d70435 0xae40b941358642 0x9c626c84ac84bb 0x153a167c2cd09a1)) (q (w 0x141b5431b807a 0xaec12e40058806 0xcb62ae842084bb 0xac626f85450561) (w 0xea621480210855 0x107a219c4d70955 0x14041794437882a 0x11d620a841c8887)))) (q (q (q (w 0x15a223bc3810eb5 0x3cc2a4448783d2 0xd241ba44f981da 0xe4c12e83648a03) (w 0x144e0c5846284bb 0x15d43c24531808a 0x474201454f8422 0x159e20a83a88abb)) (q (w 0xb9a2b4c4cf08ba 0x16161c58575859a 0xd722f9c34906b9 0x1402307c38f0572) (w 0xf7c002450181f2 0x105424c43b38766 0xd74017835e87bf 0x89c10a80948cdf))) (q (q (w 0x100a36fc363045a 0x1bd61bd83e50776 0x33437cc2bb06c9 0x1c2616584288e03) (w 0xd8a387c1d302dd 0xae41b047158836 0x1c7616682ec8e2f 0x36a38fc3d50991)) (q (w 0xc941ba40db813e 0xc241b0472186e6 0xf6c1af430986be 0x5540f681a487b7) (w 0x1c8e0fd829c834b 0x12a2393c30b08ad 0xd3c00b47298716 0xc141ba8377063e)))))) (q (q (q (q (q (w 0xf4021838b05de 0xd241c184fe860b 0xeac1d1835e89ff 0x1cbe15c83648e5b) (w 0x1a1a39ac34d06bd 0x10542104687888e 0x104620884a88e77 0xb340ca83050859)) (q (w 0xc1627d84d4832b 0x12a20cac4150329 0xae417344fb89ae 0x1d3e16582ee8e8b) (w 0x17ca3aac187034d 0xd3c1b945f38572 0x1d5e0c2823a869f 0x124c210870f0839))) (q (q (w 0x1d6e0c281a68e1f 0x1d7620a81690841 0x89a0c0c2470301 0x59c3a3475f8482) (w 0x1740d347478482 0x4c00d85528ec3 0x37a34bc697002e 0x37e1bb837305ae)) (q (w 0x8923b1c1e106a9 0x12a23b2c1670426 0xc40b747698722 0x1dc620a86e88ed7) (w 0x20a1dcc3b900e9 0x161a041c1c104ee 0x170c00980170036 0x15e04b80568b0f)))) (q (q (q (w 0x170e19d8341002d 0x2ec2ef83d50d31 0x4c09347758166 0xf3437941278d86) (w 0x1bce18a82c68d87 0xe6c25782470c0d 0x41436585ca8ef3 0x15b42b2850f0dea)) (q (w 0xe041f2836b06de 0x6fc25086108d97 0x18aa3c0c2430c3a 0x1e0c13d878d893a) (w 0x179414881c102d6 0x364070878503c6 0x9ee1218623028e 0x1e3612186cb0f19))) (q (q (w 0x4141f484430179 0x158c287856d0b36 0xef41e0856506de 0x24001800506d6) (w 0xecc1f286210c16 0x1e3410e862b06fe 0x260c282368007 0x734308827b0d95)) (q (w 0x172a05ec2430f02 0x11dc137861101de 0x166c2a086eb0532 0x78c14384d30b3a) (w 0x18ac00180d90f0a 0x8443118147017a 0x9c2001c3e50486 0x90c27040bd872e))))) (q (q (q (q (w 0x1854001862e81df 0x3bc30c84af0716 0x7ec03440038486 0xe6c2d7406980a6) (w 0xe12184af0006 0x51e0b28023034d 0x42a0b2c18909e5 0x111c21b41cd80a6)) (q (w 0x5c00d853484e3 0x13641c6427b8026 0xef60b587868767 0x13ba1e0c4930e65) (w 0xfec13d4437882a 0x133a13dc62307f2 0xc303444387ca 0xc24f86028007))) (q (q (w 0x13be162877088ef 0x75e18881d708ad 0x12aa188c3b70669 0x12943014335848a) (w 0x1de42d744f38006 0x172e26c87688a6b 0x11dc31584f30c22 0x13cc10d86108c17)) (q (w 0x13cc1c986108c43 0x1b2e36e85688c47 0x186431783e50ada 0x8c38747798c16) (w 0xd941ae82f1097e 0xcc41d782b90c0e 0xc3bc84070806 0x18bc1f284f30c22)))) (q (q (q (w 0x188c305861906fe 0x1e0625f86068ef3 0x1de430e84310bfe 0x18ac31084d70c4e) (w 0x180a3bcc62308ee 0x145a3c6c0030946 0x1e340a4861d0d96 0x181c25f85ff03fa)) (q (w 0x135c31386230ef2 0x18ac310862f07ca 0x182e305861908ee 0x182c2d781810c0d) (w 0x1e22d7c4f30c22 0xb5c280407983fe 0x135c24f862a8a03 0x184437b80030c06))) (q (q (w 0x180e2d7861509e6 0x179407b827b09cd 0x18bc27f829d051a 0x18540a4851d0a7a) (w 0x3fc001824f0b5e 0x180c31381fd031e 0x11d2001c4770c56 0x187415c85f30982)) (q (w 0x18ac00184310dee 0xe14301862708ee 0x185421385af0c2a 0xe143c040038b5e) (w 0xc2ff85af0c2a 0x13cc30840038a6a 0x90c2a740038006 0x9ee12085fc8293))))))))) (q (q (q (q (q (q (q (q (w 0x130a213c2430abd 0xedc1794477812e 0x2c428144c38762 0x123c38a40b18006) (w 0xf5426384cb0786 0x1a8a279c0cf04fa 0xb8c24484690036 0xc2c0b98457033e)) (q (w 0xd8c11381c10062 0x12c40a681d306be 0x10f424784910966 0x9f438183c30996) (w 0x4c20cfc3d5019e 0xc15841d783ae 0x12c41e587028563 0x10f612184ac8787))) (q (q (w 0x412234c0dd06d9 0x1aec33144ad8db2 0x14d606e836a8a07 0xfd22a7c2110ebd) (w 0xfb426743f5859a 0x157e2a582c687db 0x100a2d7c0e10211 0x21a181c4070606)) (q (w 0xc26f40878006 0xa56001829489bf 0x13a2271c00309c5 0xc29344e98006) (w 0x14a600185288a4f 0x1bf2291c0030a45 0xc1f145e58006 0x6c600181b087c7)))) (q (q (q (w 0x2a055c0030155 0x135c34c40038006 0x135c19a400b8d36 0x17f613c86728be7) (w 0x17922ffc24d0b6d 0xff20fbc33903ee 0x9140df43fd87d6 0x180e20a860c8bcb)) (q (w 0x19ec1668235085d 0x150414c460789e2 0xff614683fd0b3a 0x162a305c38b097d) (w 0x1ac400d8013002e 0xd4407883728c1b 0x8c18382e88c23 0xba615983090cde))) (q (q (w 0x18560d480250345 0x12b230cc37d06d5 0x9043bb461d81c2 0x61c16b842c8483) (w 0x8e40be87588c43 0xea211cc245047a 0x65a311c43b0872 0x11c214462782b6)) (q (w 0x11e21d84390856 0xb1e2a88543058d 0x157a2a1c50f020d 0x1dac20e455f852a) (w 0x36411f462b883e 0x664211462f850e 0xea41c686b08333 0x632331c4390876))))) (q (q (q (q (w 0x1ac2023c42b008e 0x10e402346a38752 0x1a8a023c43b0376 0x198c21d843909b2) (w 0x188c1cb86b08377 0x9240234439895e 0x1962023c4390486 0x6ec3638047093e)) (q (w 0x6ee352829e808f 0xd3410c80ed03b5 0x10e602884e883b7 0x10ee06e80e30529) (w 0x188e14582890a4d 0x41a32cc3330985 0x1532083c04d01c6 0x133a331c0cb0182))) (q (q (w 0x62434643198632 0x1a8e0c5858a8d1b 0x87a352c18b0859 0x122358c15704ce) (w 0x94426946bb80ee 0x39c075855484a3 0x3ae229816e81cf 0x16520e0c0470381)) (q (w 0x11c2764595808e 0x9de023827689db 0x1cfa139c04704e5 0x11c0b846c7808e) (w 0x1b2e023874082e3 0x4a0e7c047039d 0x11c00b4013808e 0x6e023801a802f)))) (q (q (q (w 0x65233ec0470cf9 0x11c2e14195808e 0x20e02380828b87 0x72023c0470471) (w 0x6c2be42398026 0x6c2aa46d98026 0xcec2e180130dfb 0x5c11c43418682)) (q (w 0x2ec2db42398036 0x5c37e45c38c92 0x99c29346fd8026 0x534114470384c6) (w 0xb2c175422982a2 0x82c0d44715867e 0x1cfe0b3873a8417 0x81e10082070381))) (q (q (w 0x4ac03681190381 0x90208cc2770262 0xa440e0412b82ce 0x57c12041318526) (w 0x5fc03d80488483 0xa460b3832c80f7 0x1b6201dc03b0341 0x179c2f141a1802e)) (q (w 0x1d5a196c0a9016a 0x125437446d98422 0xc5417947418eae 0x101c23983030876) (w 0xbce15183e50172 0x162a103c2070351 0x1ba23acc0ed01e6 0x179c2ed475f8556)))))) (q (q (q (q (q (w 0x116c301476b8d7e 0x85c10347718ee2 0x6143a0875705c2 0x4c427281c0840f) (w 0x5460a8875689cb 0x1cf60a6873d0c09 0xcd23bcc45b0855 0x2d42df478189b2)) (q (w 0x38c274478d8bb2 0x8f40f4845a8f1f 0x6143a087570af6 0xdac17983688e83) (w 0x134a179c5630dd6 0xdac14385630b36 0x15c607085708eaf 0xa4c09882730481))) (q (q (w 0x77c01d80fa8483 0x9cc0be82370482 0xb940d5403b8422 0x137207dc423095e) (w 0x5843b042418902 0x7a4103845a8527 0x8f42bd86e9095e 0x1daa103c23b092a)) (q (w 0x9f4316423d8e8e 0xee0b3812b0076 0x60c139812b0cc5 0x12060f1823b029e) (w 0x1d8606a8185028d 0x1dae1f283bb0009 0x1e4625085db0d5a 0x198c1f287570291)))) (q (q (q (w 0xd9c06c803b0d5a 0x120408f823d0182 0x8f6108811f047a 0x6ac0cc86cb0481) (w 0x51c02e802f02fa 0x4ac04b80d50022 0x3643c8874702ce 0xe5411e86d906ae)) (q (w 0x127425084e104b6 0x43401d8760805f 0x1b043a384af012e 0x72c0ea80fa8077) (w 0x94c36582730506 0x53c36081670256 0xec3c281e30476 0xd9c1ab802f0422))) (q (q (w 0xbe09484a1093a 0xda201dc1630f0d 0x15a42cc856109de 0x1364329865f07ca) (w 0x1954257833506f2 0x1274250802f0cba 0x17c105402f848a 0x8040bf81a881f7)) (q (w 0x156c3c381c0821b 0x6ac0ee86cb0eca 0x4ae0b3871b034e 0x1d520a3c5430ac9) (w 0x1274339416380b2 0x84c0af81c082fb 0x15520afc227045a 0x2220bfc0cb0182))))) (q (q (q (q (w 0xb942764199805e 0x12bc38c84150e7e 0x17bc15241a78332 0x17420d5c2290522) (w 0xac20e5c57d0182 0x48c1ac806700ca 0x15bc07185110b1a 0xf9437a80050af2)) (q (w 0xeec33086750b42 0x24c10a822504c2 0xd5c0e5811f01aa 0x16dc33481ab0152) (w 0x16402e805f017a 0x105c0b381a70256 0x4a412d802f0332 0x1924124802f0c92))) (q (q (w 0x81a017c4a5005e 0x9143394065830a 0x9142ff406789c2 0x11e09880468127) (w 0xa9a091c24500c9 0x3cc2aa4129808a 0x544032412b81da 0x1b7422e844280cb)) (q (w 0xf9c30e41518ace 0x1ba417081a882cf 0x7fc0e04199830a 0x187c20341a7840a) (w 0x72e23080808357 0x1920ffc3f10c39 0x3640914065848a 0x80627e83a88247)))) (q (q (q (w 0x11ac195832f0279 0x7ac09b8462827b 0xd540f381e9040b 0x1b4c0e6413d827a) (w 0x51c1b542078ede 0x8062468200828f 0x11cc02683330155 0x42400284070622)) (q (w 0x15b42b2850f0172 0x2ae1f2836b06de 0x702105c465085d 0xcac27242158a12) (w 0x8160c48204844b 0x4c4102822506a9 0x8962328488840b 0x108209bc1eb026d))) (q (q (w 0x1082075c41d01d6 0x1d720b6c2bd02da 0x1de421641eb857a 0x8fc0c48214847b) (w 0x70409b842c842b 0x4de10b822f0af6 0x1d2a105c2cb0415 0xcf41124241856a)) (q (w 0x8560988214844b 0x132c141c44f0381 0x131c24684b30d02 0x128425286548523) (w 0xcbe23287088563 0x122a1acc3970d6d 0x18ac20f82e30392 0xb8e254841508ea))))))) (q (q (q (q (q (q (w 0xac41f8c44709ae 0x12c41e584c88563 0xb8e22382e28887 0x4da230c1310b29) (w 0x4de2308131092a 0x8fc25e81890105 0x160a041c137042a 0x9e431a413780a6)) (q (w 0x1340a344818b66 0x4f42b3414781c6 0x6ae29481aa827b 0x1962142c2850b69) (w 0x19e420184070876 0x14fc18986eb020a 0xe3432944898a76 0x139602681088963))) (q (q (w 0x173c22981410409 0x1d41d783bb0996 0x18141b3856708ba 0x128432a83e50802) (w 0x167c06c829f04c2 0x81c25684890bd6 0x192c32b864903fe 0xa141f2865b03fa)) (q (w 0x7140bd8190840b 0x13a414585150c46 0x38c080829d053e 0x2e4055853f0a3e) (w 0x7f425c82f3015e 0x81414281c587ca 0x12c432d864b0cae 0x129431982b100d6)))) (q (q (q (w 0x5040e1808280d7 0xebc1dd85cf0362 0x194c32b86050972 0x159c32a408384c2) (w 0x20c03a84a108ba 0x136432983e506ce 0xa1c144828b0cbe 0x167c06c829d053e)) (q (w 0x81c25684890bd6 0x192c32b864903fe 0x194c1f2865b03fa 0x2fa041c65f09b2) (w 0x20c102c5b50e26 0x20c0e282048107 0x194c32d864b0cae 0x18cc035865f09b2))) (q (q (w 0x1c0a035c2b1094a 0xeac03e408383e6 0x85c395825f014a 0x2961c383f480fb) (w 0x157a102c05f0e29 0x1bb40af42858546 0xac615182c682bf 0x12b2114c229039d)) (q (w 0x10d404342c786fa 0xeae13e86fe810f 0xc2c172810d08ad 0x1bb410981c106be) (w 0x1b7c00681d302e6 0x132424b83630836 0x8b41ea82270922 0x67a0b9c27d019e))))) (q (q (q (q (w 0x3cc14b419f89e6 0x6cc0c581490476 0x8440de868b0aae 0x90c13e83ab0ea6) (w 0x6f42988556837b 0x84412187530756 0x70404e877c837b 0x159c13c848701aa)) (q (w 0x10540b584af06b2 0xe43bb86ed0eda 0x8441218357044e 0x121c0b24039837a) (w 0x84401c876d0d96 0x19d403582430c62 0x101c18a82848073 0x15843758679096e))) (q (q (w 0x16742cc859b0a1e 0xa1c26980d587ca 0xb1c06c80dd0daa 0x6f61f28243028e) (w 0x84e13c84a10b81 0x12cc395809d05f1 0x5c42ac81c108da 0xd542898463029e)) (q (w 0x159c1de848708b6 0x8440de8213082a 0xa720b8c2430866 0x5e40c9851d0a7a) (w 0x1d6436a823b050e 0x1b2c3bb846d02aa 0x1ab40fe843109ee 0x136430d86b30bea)))) (q (q (q (w 0x90c2198211072a 0x5b43ac8460837b 0xef426c861b0bea 0x7fc0de8415072a) (w 0x12ba0dec1710486 0xe40b881bd0dca 0x8320b8c06b0486 0x135c338813d040e)) (q (w 0x1d41dd807f0ba2 0x1284335856708ba 0x36406e80d50402 0x59c0a382c70bda) (w 0x92c33485b707ca 0x70203ac3670766 0xef4245848503c2 0x1d203fc48d067a))) (q (q (w 0x1d601c806b02e2 0x1ddc0b584a10c7d 0x78c3c286cb0262 0x18f41f282c701b2) (w 0x18d43008243017a 0x1d424081ff0bd2 0xe6017803900d6 0x131c26584b30505)) (q (w 0xecc329407584ee 0xde413f8668817b 0x3561be837b0b7e 0xe406a84d90dcd) (w 0x10bc19183548073 0x61c024807b05de 0x117c142404985a2 0x8940ee818c80f7)))))) (q (q (q (q (q (w 0x2ac2e640d58416 0x2d42ef85d30bba 0x2a42f384b9065a 0x17243b585aa8157) (w 0x1e3405485e70156 0x73c21985e701b2 0xe4054873d0486 0x4a055c06b043a)) (q (w 0xbaa006c00d01aa 0xb2c10580d5007a 0x68419e800d0586 0x135c1ab86ab0786) (w 0x111c343807e801b 0xf0c00681a10a5a 0x135c226827d0d56 0x10cc304821d0e26))) (q (q (w 0x18d40e28670801b 0xf633086750cda 0xc342db8379001a 0xe41bc806b0156) (w 0xdf41bd85be801b 0x16dc27d803c80ff 0x34055866900fe 0x9e4006c07f0072)) (q (w 0x34125806a8073 0x341bd8668801b 0x9440d8400d8072 0xa7414c81ef03ea) (w 0x5e41f181908073 0x404071823f09d2 0xecc006403d81b2 0x6a410b81a6801b)))) (q (q (q (w 0xbc006406b846e 0xbe365815e801b 0x117411f828709a9 0x364216842f092a) (w 0x1b743a4836b058a 0x1dc203fc3e506de 0x1dec10d40ab83d2 0xf5434b40b58d3a)) (q (w 0x356148870b0796 0xf5422782150be1 0x4f626b8291098a 0xb1409e868d04ed) (w 0xdac3a480d901c2 0x17520a3c3e5001a 0x4cc348415f8266 0x5c6379840682cf))) (q (q (w 0x125400280d90279 0xa4419783af091a 0x11bc05a83e501aa 0x41206ac4b9001a) (w 0x14dc28282990c5e 0x1a040c4849500fe 0x2d406a826104ee 0x35625c800d08de)) (q (w 0x154a09ec3b302cd 0x6400880150266 0x5637184fa8023 0x101c07283150671) (w 0x1bac3a481cd0606 0x14ac297836f0a1a 0x1a5431c815b043e 0xe4c13486930cee))))) (q (q (q (q (w 0x57c1f284a90dc2 0xf9400a861d01aa 0x342378011016a 0x135c006813d0972) (w 0x4412784328023 0x1a4c251864e8023 0x128c3604015801a 0x188c0e58526816b)) (q (w 0x37606e84ac81ab 0x33403f818b0a99 0x176c0a081d70186 0x9a42fb83af0992) (w 0xa7c398840304c2 0x1b7429f85790402 0xf94282850d0a1e 0x352072c6bd03fa))) (q (q (w 0x1d2209ec26304ce 0x14fc1b786eb02e2 0x152c09e829f0a6e 0x41c02884e9052a) (w 0x169c06e80e50216 0x1ae435e81fd040e 0x2d41f284a30d06 0x30c1a68116816b)) (q (w 0x13e411f818b0a92 0x151c379836881cb 0x45e041813c820f 0x41e08380e306d5) (w 0x2d409ec4a30c7d 0x14dc03d819c816b 0x1ee1f2829d0102 0x16c0a582a10831)))) (q (q (q (w 0x5640c985190a42 0xa2c311817b088a 0x137c28a854500f6 0x195c026805109d2) (w 0x196c0fe84310c96 0x41c06a405b8cbe 0x15e410082510c82 0x5641b786dd0b02)) (q (w 0x160c282850b0a1e 0x34130805b0216 0x3740fe84310cae 0x16e32d865f07ca) (w 0x101c199828506d1 0xdbc3a186eb02ba 0x14dc29d853f01c6 0x37402d829f074a))) (q (q (w 0x10c40fe865f07ca 0x2d432d86330caa 0x1ab2008c011002a 0xecc34840158766) (w 0x56251801480b7 0x2d634985cb0d59 0x5432785cb0ca5 0x16d2008c00d0022)) (q (w 0x46c00880158ea2 0xdfc25180b48023 0xdfc05e8011001a 0x972008c0150022) (w 0x3ac0e984c1005a 0xae4399821b083a 0x167427a86b0802b 0x20427484cf0c46)))))))) (q (q (q (q (q (q (q (w 0x1340fe83e501ba 0xfb40d5410780a2 0x164436e85790d62 0xa2c28385050a1e) (w 0x41c040810b0512 0x1a640fe869d07ca 0xfc400a86770d2a 0x159c22e8415001a)) (q (w 0x105400a805a820f 0x4400681070237 0x41c1bf811a820f 0x18e2083c011001a) (w 0x10540068107002a 0x5432741078022 0x4420a800d020e 0x41c00a85ba820f))) (q (q (w 0x460068011082a 0x1aea083c0c305a5 0x62c16880f300aa 0x101c36981048297) (w 0xd920acc3e701c2 0x20c14e415f805a 0x1cca041c6230532 0x1fc2824167882a)) (q (w 0x1a743a080d9020a 0x1a442f9824506fe 0x442f28185001a 0x3410d866482e3) (w 0x66c0b380d682f7 0xae406b418d837e 0xcc42d0805f05e2 0x64e33884070ede)))) (q (q (q (w 0x13a4083801f0af9 0x198413481170ba2 0x69410f41178cda 0x12c0248117053e) (w 0x150428784f50216 0xe4c0c681930af2 0x36407080e30bda 0x374338800d0cca)) (q (w 0x12b41bf867507ca 0x5ec26b867507ca 0x5c4324866906fe 0x172c33240498022) (w 0x4400680490f02 0x45e0fc86228093 0x32620a81690191 0x5a615582a70dd1))) (q (q (w 0x8cc09881610eb5 0x3ce07980ed02d2 0xa7a055c0ab0c05 0x1c0a08bc299022e) (w 0x20e0418117035a 0x1b8c25f411789d2 0x3400880490b6e 0x126061801c8023)) (q (w 0xa920b0c38f0e5d 0xafc17f80170036 0x13408b41718582 0x1fa0bdc0ad016e) (w 0x1e3c084418d830a 0x14dc282817b0106 0x45a0c9c0ad016e 0x45e05680b701c6))))) (q (q (q (q (w 0x17620cec0e309c9 0x19a20c6c5d1031a 0xdaa0d2c5cb0bca 0xdbc0d281a787ca) (w 0x46402f8078834b 0x101c2d083310282 0xf9429f86eb0ede 0x19a433885ed022e)) (q (w 0x19433086090cda 0x6340d280d901c2 0x1e62e580b30152 0x1c1c083859706c9) (w 0x13a401a83930233 0x19b42e886710106 0x14dc2f286610c12 0x2dc05980a900f2))) (q (q (w 0x16b203cc011015a 0xf542ec818d07ca 0x4cc03c418d875e 0x4405985cb031a) (w 0x1ac0f6870480f3 0x1dbc02585a30352 0x14dc282856d0212 0x1a4403f80d907ca)) (q (w 0x1e040c280650016 0x19943098335048a 0x2e00684b900f2 0x12fc25484d90cd1) (w 0x2e005837906fe 0xdb42c580350509 0xe4c08383650576 0x2cc2ec83d507de)))) (q (q (q (w 0x2a405b80ad0b96 0x189a01ac36f06d6 0x1ae08d80b50862 0x40408b853b0e86) (w 0x1abc33f8011001a 0x1aa03cc63d03fa 0xd429b851702f6 0x1acc31e81fd00f2)) (q (w 0x342e5867f0d5e 0xd6099800b0022 0x1be2035c36f034d 0x17342f480e507aa) (w 0x2d6151874880f3 0x188c3a181570079 0x45c03d853b0512 0x38c05b84e903fa))) (q (q (w 0x1dd408c403d815a 0xf405980a90bbe 0x53c0c58079016a 0x6fc03f822f0462) (w 0x10d403580e10726 0x2cc054836f0dba 0xbfc153403d87ca 0xaec159834d0696)) (q (w 0xbc41af82cb05a2 0xaa203cc39305de 0xd34216831b029e 0xd9401382dd0926) (w 0x9e1c9807906be 0x100c20383af0662 0x2a401e856d00f3 0x93c0df403d87ca)))))) (q (q (q (q (q (w 0xd40058011007a 0x3402d40358266 0x1d0c0ab8190807b 0x13a403d853b0c46) (w 0x1ac0718101022e 0xf40c9807f02f2 0x199405680b703fa 0x1a6431c86950cee)) (q (w 0x8bc0a3406b801a 0xdbc36e807f0402 0x1d9a03dc3e50866 0x1d4148846704c2) (w 0x101c2018331075e 0xf9403d85370ada 0x175403584d7007a 0x3401a86650c26))) (q (q (w 0x2e00580110166 0xb6415d86a30859 0x1c1c01383650926 0x19a42ec83d5020e) (w 0x16c1bc837f0b96 0x2a4006800b06fe 0x8e2005c0110166 0xd2c15983a90642)) (q (w 0x1c1c1b280270926 0xf542e586530dc2 0x2a400685cf0c9e 0xb6435282a8806b) (w 0x9c15d8493069a 0x2c201ec36506be 0xdbc06a836b01c6 0x6ec2b6826d04ca)))) (q (q (q (w 0x7f401e83af0806 0xd437084bf0c66 0xf94302864b0cae 0x3432785cb0ca6) (w 0x196a01ac6490152 0x193c00880350266 0xf8a01ac00d0016 0x16e14f82990512)) (q (w 0x172c329837f0069 0x2e006800b0c9e 0x2a401ac3930079 0x2c2f183d50c62) (w 0x2c33a80110166 0x34005869c807b 0x2c32f403d807a 0xccc292406b807a))) (q (q (w 0x56c0b385c080eb 0x9a40dd407b82aa 0xf542d985ab03fa 0x16c401a84bf075e) (w 0x1b8c2db85cb0b7e 0x16fc1f285b50b8a 0x2a400685bb0b96 0x2b603585c90022)) (q (w 0x3403581330b75 0x10c40cb40ad815a 0xbbc15c804b0b82 0x1bac202833105ce) (w 0xa7c29d853f0e86 0x1ec0fe82690596 0xf442d985ab0b0e 0x12fc1d783d5078e))))) (q (q (q (q (w 0x172c2df85b1006a 0xde42db84fb0b8a 0x172c2df83e5015a 0x16d400880a90b92) (w 0x46006806b0b76 0xd7201ac0770115 0x1de1e3806b8696 0x5c15480d306c5)) (q (w 0x5c417f801b0026 0x25c069407b88a2 0xa2c0f7829c8117 0x2c60288636815b) (w 0x187a05bc4350d91 0x38e2038403076a 0x8aa072c33f0e9d 0x1c7c18584c90ae6))) (q (q (w 0x13341b2848f092e 0x33c0b9827d094e 0x11942bf410187aa 0xe0405d8104822f) (w 0x1ad426d86cc8233 0x193c00686508237 0xe1c1648370828f 0x27c154415787ee)) (q (w 0x55c062861102e7 0xfdc1c3833b0592 0x15dc0068696818b 0x3e407882a482f3) (w 0xd14104809082f7 0x7c40f983388123 0xa9c1548370831b 0x199c00686648323)))) (q (q (q (w 0x65e0e385368327 0x1b8a0d2c26907f9 0xff20d3c27f01fe 0x9143ad41ab84d6) (w 0x53c0a9842c835b 0x6f630b82cd0363 0x6dc0a9814f0479 0x71e0fe8582838b)) (q (w 0x6c20e5c3cf01a5 0x10ac0db846f08b6 0xdc20a9c153029e 0xe2c1ba41b18712) (w 0xffc1c58190836f 0x54c17c82fd0802 0x7f428d80808323 0x2060a982a70556))) (q (q (w 0xf7404081690a91 0xa340c8860d0362 0xbe415382fd075a 0x155c0a982a905ee) (w 0x20407b81b68103 0x15f40a982a9054e 0x2bc05c84e88103 0x10a40f38354815f)) (q (w 0xe141b040b9885a 0x6c61e7835c8323 0x155425180eb0a05 0x87415282ab093e) (w 0xbf417b82f9031e 0xe4c1ae40eb82a6 0x54c15482a5036f 0xbb402f8346839b))))))) (q (q (q (q (q (w 0x1840e541cf85ce 0xe4c17681cf06c2 0xa9c152846f039a 0x54c17b82f90552) (w 0x1860758549043a 0x5e42aa849d0aa5 0xbdc17e808100c2 0x15f2030c15305f2)) (q (w 0x3ae0a982a70ebe 0x84424c858900e5 0x11bc363857d0486 0xbf415482a50556) (w 0x18400e815305ee 0x10f2039c4b901d6 0x6dc2be82110e4a 0x1cc2aa81790726))) (q (q (w 0x20415482a50556 0x54c17b82f905fa 0xd2030c061003a 0x163c39b403580aa) (w 0x36a02ac26f0976 0xbc26e40738596 0x36e02582ee805f 0xd940b0803102e9)) (q (w 0xae4387860e81d7 0x3ac016817502c3 0xae40ba40eb8722 0x57a0bcc35d0cde) (w 0xae4387415f8062 0x57e0af817502f2 0x6420bcc3f9069d 0x6cc1aa41918692)))) (q (q (q (w 0x73626e821a8397 0xdd41ce832502e1 0xdc206fc34901be 0xdda0e7c4290656) (w 0xa20ebc3270656 0xe2c27d4029869a 0xb34008865083bb 0x79e25f864883c3)) (q (w 0x4e33e82c90025 0xc8402180a302e5 0x118c05c81d7039e 0xb341c58567082a) (w 0xbd419080728087 0x8e2039c4290172 0x5ce1ce831f060e 0xe6416f41cf8aea))) (q (q (w 0x10bc11a864883db 0x496092845d03df 0x7f4319860b0c91 0x1cc2498375024a) (w 0xe2c20b82cd09e2 0xd5c0a381dd0cb6 0x19520f8c65f0cba 0x77430281f10086)) (q (w 0x7c632e8357028e 0x1bc4021849300e5 0x181432480f7059a 0xd5c0a381dd0716) (w 0x2f40f885eb0cba 0x4c1ba40438cba 0xd2427f84e707f2 0x2c328801381ee))))) (q (q (q (q (w 0x16d4370865f0c0a 0x1974021864f049e 0x194c092867a8017 0x441d981e10ca2) (w 0x10c327865f0cba 0x196c0fe800b0bd6 0x10c327865d0266 0x10c32780330c66)) (q (w 0x79c021864f037e 0x8e2005c0430dc2 0xe5c1a486c302ae 0x2f61cb81e68087) (w 0x65420a80c50171 0x27c00e40c5859a 0x93c07c80f1081a 0x12a427086f106e2))) (q (q (w 0x2f406280730926 0x181405282cd0086 0x10e1cb81ed08de 0x1ca052c0f70c91) (w 0xe9c24c40bd859a 0x31604b809b06e6 0xe8406f80a10931 0xd24062835f06c2)) (q (w 0x112423a40a1882a 0x37e0e7864c818b 0x496329840f0821 0xfac146811d0809) (w 0x47405285ea823b 0xebc198838b069e 0x296092865f02e6 0xdfc1f283af0009)))) (q (q (w 0x55e24e864e823b 0x4fc04281450792 0xa1c08e80d90276 0x15b42f586dd09a6) (w 0xf941bf840507ae 0xcc407f80a50ca2 0x4942008173075e 0x1154005865f0746)) (w 0xe141a48370810b 0xd5c37084a8814b 0x12e4183808507b2 0x21600581250802)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,207993875794555024665588318212),(2,3579091739248067010582),(4,855785096552530089),(5,12080611380),(6,16979255381),(8,139100301754455),(9,76472528052456167981727903),(10,9335083949870810562728),(11,119860593524871),(13,119860593524883),(14,810728206269186100),(16,13356032097),(19,120960574947476),(20,972894630655205523),(21,108313439240333),(23,5213173547063971396971955467075732),(25,14295441460),(26,7674566198024459092103),(28,63477127484277152055720209657339650076),(29,1139536614974136489),(30,9334863232798682423321),(32,113260906021007),(33,1013428125738868788),(34,896317493198864519),(35,6752283043033209102486),(36,64381941429492603098791988),(42,4612194984565083021341),(43,8191075032088595030158),(45,14906410433264178659369),(48,80273342496881),(50,12282306710),(51,138553565978748),(52,3246906202691444310033),(53,990912329042010308),(55,14295572633),(57,8855464100354936438982),(58,1002765587886708778216215642178),(59,1139531116745236676),(60,12987467175982525038680),(61,42041642864817066882996140408101372056),(62,619038331847659695132846284983),(63,124828343131208803626451031),(64,968354193227153521),(65,14906410433264648798261),(66,1153043014668943412),(67,14093884491045733515308),(68,15302312021),(69,6641530511650326749316),(70,15302557878),(71,12819210398),(72,8892109854234201129096),(73,12416524312),(74,108312969494662),(79,118761216065669),(80,567042734651289897722386210948),(82,122060220833990),(85,1080989817469591721),(86,175930383654953),(87,14942245541958624911366),(88,10330573020586492239877),(90,12618144956902229598275),(91,25636462686),(92,131956563624134),(94,8855464100354936463572),(95,1507481),(98,132506520756420),(100,125908376952965),(104,16912924725),(106,1000293939306801620494588444716),(107,15302311989),(109,118761216065545),(110,3468384250455038001171),(111,66801121495539135456641076),(113,8276094662233603991441754926104605),(114,118761148522632),(115,9297983256004196860028),(116,855784546461016217),(117,8302025742197389066405),(119,15100993717),(121,57732960156126928927121544),(122,972895731106177159),(125,1085468676608802961),(128,77682819043730490698145949),(131,1139529467276009619),(134,8892159402078049992839),(137,572017632124207135),(138,972891882010058887),(139,132506520772806),(140,10330613577174004998166),(141,1157563651021733984),(144,9297861642867715055701),(145,100616656666647),(146,995410428694364212),(147,1080983771162443888),(148,60150848751903525773131908),(149,9297983259302731743356),(151,14429905049),(152,860288145685758111),(153,16980517077),(154,131957436063918),(155,257518126310462717474587705361),(156,124258908332187),(158,125355600289832),(163,1139528367697461300),(164,104465887043719),(165,100615985438855),(168,1860112548709015639),(169,1335409),(171,116560313163828),(172,29319698144468880494632980),(174,89464348029139843910148101),(175,8117540287061784068261),(176,69219305198679717640994948),(177,101166412497031),(178,130857253134511),(179,15369674916),(180,6752269528384962347140),(182,125909249466501),(183,810742502202318980),(184,1031444175731146949),(185,1004424226965717044),(186,1026919682362613892),(187,1026919682631049348),(188,986407080079646870),(189,7932987261437885997188),(190,16912924757),(191,9297974251003831173244),(192,14295687321),(198,262470492148165809932798926895),(200,118211795779732),(201,139102583947446),(202,125908511277224),(203,176480139853886),(204,8338905703603208847529),(206,10330573045876064985095),(207,1153060607123431581),(208,119860593524918),(210,572010482547023901),(211,12282175572),(213,572025878662783007),(214,100616656683144),(216,8302007727800893079709),(219,120960574963908),(221,3579091739248066789424),(222,1335382),(223,1745080),(224,102266259734690),(226,1966243),(227,279805884196617546836234895368),(229,131957436039341),(230,138554573062357),(235,1076479072627450006),(237,959367336615452819),(238,16980517079),(241,828762948898250902),(242,175925887311889),(243,118759336779828),(245,15369314437),(246,15100747828),(247,8781541993528872329268),(251,18611342099260499994968268333337944110),(256,1720513054888435806),(257,1085486270740832391),(258,113812608196753),(269,2097365),(276,828762948898046100),(284,981897982156111924),(288,139103590695117),(301,1384601),(312,139104396026020),(313,851279847053607069),(316,1499289),(317,824258248953725061),(319,14497013913),(320,138551150149788),(327,1720444882952609823),(329,828757450534731909),(338,887298196832829572),(339,896305396087570564),(340,950348591616016516),(341,124804368744580),(342,132506520928461),(343,101166882300039),(344,3911115110478942625798),(353,1026937276964839556),(355,3468379745755899019284),(359,118761685704851),(365,14228570165),(369,9445872508951535714472),(372,7969952822025636069509),(377,71282427402458385694621018403612336149),(380,932334193106534532),(384,120960709206164),(385,1585320401457315917),(386,38387453493361539205955646),(388,972894631594926228),(390,14564114528),(392,12987016787981637427277),(393,3449113),(396,1720444882952773703),(407,16175087823),(410,17181368489),(416,1135030815786934396),(423,999919528296767638),(426,131957436039342),(439,3383639),(454,2097377),(458,17181368501),(468,15973761121),(473,2072801),(476,38388006954232195318480981),(480,125908377297060),(491,572010484896235551),(493,623989487689483388551901184148),(495,137454323122354),(497,1819512527466668073),(500,14094897809208430493775),(504,1139543212245287080),(505,175930249445405),(510,69825498415135),(530,210015244443679),(531,8412539555860442235030),(537,16980517048),(539,15973785815),(540,122406174390860263425384454),(541,15089828501747556081668),(545,1139540462795194525),(556,1135039063399170220),(557,131957435981998),(561,15369552038),(564,12617969311017995542547),(568,963857191877664901),(569,12987079838376621965397),(570,15839568068),(571,972895730300788883),(579,1076461478293684399),(603,12618144956902162473030),(607,14497013929),(609,123314344747336099095494722),(616,972895730301067411),(624,1843384),(625,1787965337157812228),(628,1823994134176776196),(629,7748447747163028619411),(632,1761464),(637,16980517080),(639,139102651064525),(640,972895731307700359),(646,3514649),(647,3547417),(657,1783483730447679532),(660,1842030525603495980),(665,122060287959250),(666,12617996333166656430099),(672,3547457),(679,846777347407683732),(680,14610298737421724516418),(682,1134987379439861884),(686,4685909895569302290494),(689,3514711),(691,15973785697),(693,1080944183911415920),(696,572005537026400281),(705,257518126310462717474587705352),(706,14430109892),(709,1008886589873487968),(712,3416373),(713,69824827228191),(727,10330573045875393896456),(732,138548934582325),(737,819754098429173781),(755,9334881264245931221140),(761,139104395649193),(766,16912687228),(769,130857253134505),(771,130856313856183),(773,14429905065),(774,1008926177124515936),(775,1031448024491663570),(778,828759099802173573),(780,12617996332616766398486),(784,124259243729031),(785,1819524075560099884),(786,1130522268155822230),(789,8707894651362471149736),(806,14899929301),(823,990910679573217413),(829,14430150806),(832,132506319249583),(834,972895731106373767),(837,8412562074958963245224),(843,981901280825409620),(850,124258102993031),(867,9298240002969432588484),(874,855785096552554646),(875,12987070831177568550941),(877,4169419057209629024276),(878,3383679),(880,119309091897396),(884,124258102993065),(885,3514721),(887,29319919509901364233928712),(888,118761685926038),(891,17181630677),(893,959375034605666356),(894,1135026966690889852),(896,990910679572783237),(897,1819512527668027438),(899,9335025395928627650708),(902,972895731106103431),(903,8449559153044570308740),(904,130855172759721),(905,12415565848),(907,1031443076219551892),(908,17181352105),(910,118761685811336),(912,972895731106570390),(913,175926021529617),(915,1080994217999245484),(916,2097367),(918,986407079945396372),(921,125909249728676),(922,990910679572709523),(923,175929444237353),(924,138548666081304),(925,15369535652),(929,3449129),(930,1031443076219535558),(934,141304157569121),(945,131957436039345),(948,17181712597),(953,10330573020586223779857),(957,141295700902000),(959,1261083218116026388),(961,103366375415972),(962,104465887043734),(964,138550545711189),(965,100617461874751),(969,3246906206539735023636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1465463,get4 s1465463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1465463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1b8208ec44b08e9 0x4fa09dc00b093a 0x36414385eb0082 0x1c8c1d1842500fe) (w 0x167c11c865f0ee6 0xc1c0b98345067a 0x1b742bc850f0a82 0xebc1bf84090ada)) (q (w 0x492020c1250662 0x21400584b90e9a 0x192425f86330082 0x12fc31940418276) (w 0x16d40c08156810b 0x10600586490082 0x1c5c15c84930d8d 0x2941ec413f8726))) (q (q (w 0x29618382fb063a 0x8e41cf838b0a65 0x10040208651014a 0xc1c00584b9024a) (w 0xa3426a404182e6 0xfac20340a587d6 0x51625c800a824b 0xd241c186850c91)) (q (w 0x1374021865a82e7 0x10e00584b90dee 0x1922024c0cd0091 0x22c33d4085810a) (w 0xd2433781730092 0xd6c06f40338066 0x11940f740338066 0xe7411c8721064a)))) (q (q (q (w 0xcc184835f0c9a 0xce1a48043095e 0xca021c3cd0471 0xf1402140cd870a) (w 0x37e0f483548087 0x5ce15d817b0cf5 0x175a0bdc6dd07d1 0x73e32885bd0166)) (q (w 0x1e0a0f0c2d10d49 0x7be0b5841f03aa 0x89c11880df0855 0x13aa0f8c21100fa) (w 0x7ce1088227046a 0x6240b281e9047d 0x6c15681f082cb 0x10b411f832704a6))) (q (q (w 0xd342478211082a 0xd4c051809d06a2 0x94c118822683d3 0xcbc00d41f18422) (w 0x108420f830b08b2 0x1b5413a822103eb 0x123c0da841500fa 0xd4c0518351069a)) (q (w 0x7c40f4842a80fb 0x1f620a809d00fa 0xc9c22d82ad0035 0x126425a842d0856) (w 0x6e420a821100fa 0x1b5411181f4813b 0x96404e81f3012e 0x4e42598255096a))))) (q (q (q (q (w 0x10540da807d0932 0x7bc0e0407d8422 0x1f400c84150312 0x107c22580de813b) (w 0x8fc11d81c10446 0x64108809702ca 0x10ac216832700fa 0x8aa051c415013a)) (q (w 0x37e0b5841f03aa 0x37c0e08243090d 0x1f404e842b0146 0x6610884150032) (w 0x5340a982710c51 0x5b4153407d8c5a 0x10ac214814f0316 0x11204ec019082a))) (q (q (w 0x10540c5842d0486 0x11e41ca40458422 0xa9405c841d0147 0x105402282a705f2) (w 0x10540b6809d0032 0x18a4051841e8033 0x27400c814d02a6 0x1842b54019882a)) (q (w 0x27616b86a4808b 0x28e2dd800d0b79 0x37e31c800d0c75 0xd8209cc1710839) (w 0x18c01183a90926 0xb9c176834508f6 0xae408e40238726 0x2c40ce84e280c7)))) (q (q (q (w 0x12606780488163 0x1d12067c3910361 0xe4c0af411d8726 0x4de0fd8136829b) (w 0xbca0a9c1af0319 0x54c0fb415f86f6 0x171c05d865c82a7 0x8640f5804482cb)) (q (w 0x31615a80c482d7 0xb9a0b8c24909e1 0xea4165846b026a 0x63615e8420826b) (w 0x5c36382d5022d 0xa4187834b0552 0xa620a836506c2 0x2208bc0c30e69))) (q (q (w 0x11c407e80f3048a 0x19c322400f801e 0xd7c1a5834080cf 0x8a2013c391004e) (w 0x3ce05481650486 0x3f6200811b0719 0x164410f815502cd 0x6be2dc87370a72)) (q (w 0xf3c06787010e1d 0x19c0c782b9035e 0x19e1cb821d01fa 0x1afc03384a50d35) (w 0x3bc00540678946 0x16a2033c67300ce 0xf3c01340cf80a6 0x594059869b0bc2)))))) (q (q (q (q (q (w 0x17f42e380ef0cba 0x9e03380a90ce6 0xa1c14680e90bf5 0x143c2bc817a80cf) (w 0x166c1f440e98a0a 0x101c18a84b70ac6 0xc6425b40fd87ca 0x3f42b6836f0dba)) (q (w 0x1b404840fd87ca 0x16a40a0804709ba 0x10ec028804f0c8a 0xeec2f080fd0986) (w 0x12c31686890d8a 0x3842fd80d90ce6 0x1004368837d020a 0x15743c5800a808f))) (q (q (w 0x19cc1f28047094a 0x1b441be810501b2 0xd1406786ee808f 0xdec2ae404f8662) (w 0x48401386b500db 0xe540054091818e 0x11c08540c78ce6 0x15e406c850f01e6)) (q (w 0x19cc1bd8403000a 0x11e01386b50b8e 0x16a40e881410069 0x1a402785550f06) (w 0x304143813104e6 0x78c07984270196 0x36400c82290f0a 0x171c322837b0c5a)))) (q (q (q (w 0xe6c02383bb0bc2 0x19cc0058243095e 0x31c237877b07ca 0xf8a01ac0270d6a) (w 0x67414f8289015e 0x166c28782610072 0x57c2b282270a7e 0xd416386190152)) (q (w 0xe6c2e380470776 0x31c3bd83e5095e 0x1b1400582430422 0x9c35a837b0d12) (w 0x129423786730c8a 0x13741ca8788806b 0xe63398027006a 0x11e01c825b0b8d))) (q (q (w 0x9c33984dd0669 0x48c163404f8072 0x18b433986d107ca 0x2ec01c80270d6a) (w 0x4441144047808e 0x15c42fd4069821e 0x1b441bd82290256 0x1a402e86b50b8e)) (q (w 0x12fc013800b0492 0x1a601c80470ce6 0x1b541dd82870ab9 0x1a406080970bc2) (w 0x19cc02e80590aaa 0x92436883e506f6 0x1ad402380390016 0xf940364059804e))))) (q (q (q (q (w 0xeec0bf85e080bb 0x8ec143818300ba 0x1b4401386b50daa 0x2c10880390492) (w 0x50c096405d808e 0x3ec13982570056 0x434047829705d6 0x4a419881490306)) (q (w 0x32c20385550256 0xeec1b785e10ada 0x25c0028619075e 0xdec316805d01b2) (w 0x92402786d107ca 0x1ad4005821100b2 0xe4023802701fe 0xa6c18b81528057))) (q (q (w 0xf5c14680a5051e 0xec41db85410b36 0x142b285630bf6 0x36413086190256) (w 0xac114854f04f6 0xf94237837b0d12 0x1ad4124804f0da2 0x11c362800b004e)) (q (w 0x9ec07340058072 0x171c03380910452 0x1b441f28211000a 0x11c01c800b0492) (w 0x1633980270d6a 0x85c25a834b07bd 0x1a0419781c10dfa 0x31403184150c5a)))) (q (q (q (w 0xe601386b48057 0x12023c101033d 0x19443278147093a 0x19541e0860e809f) (w 0x192425f80eb0936 0x1660a2865d071e 0xe3c1e7870102c1 0x51424d865c80bb)) (q (w 0x173c02e865500c7 0x34a02ec38f097e 0x4fc194802d00ae 0x195415c8423023a) (w 0x104c02a843f0882 0x10402183cd0816 0x17408f8059075e 0x7f432885930bd6))) (q (q (w 0x136c32f865b0066 0x7b40a2865d0ed2 0xb61c784bf0c66 0x13a019c2d10229) (w 0xb4324404386ae 0x193c24e800a805b 0x3340ab402d805a 0x1ac11c404f8016)) (q (w 0x167c020831d0686 0x12c02982f105da 0x14e02780430c9e 0x1560db814d0781) (w 0x124c38780250e65 0x143429f83f280af 0x2a4024810b0b9e 0xbc401f805706c2))))))) (q (q (q (q (q (q (w 0x195402a8041023a 0x19441bf806303fa 0x13c021864f031e 0x14c01686530016) (w 0xfc37d864e807f 0x196c027804300c6 0x1bac0bd403f810a 0x197a020c5370a7e)) (q (w 0x194c031865502a2 0x1260278651005a 0xd2c00b84650acd 0x45c1af82bf003a) (w 0xebc2e78365003e 0x100c36b80a90006 0x15b40ce81090216 0xdfc32580490a0a))) (q (q (w 0x18c32a865f07ca 0x18cc021864f007e 0xb4329800b03ce 0x14a001c04f0ca2) (w 0x18c32a80030572 0x79c31980430c9e 0xe2578713009e 0xa005c3e50771)) (q (w 0xf8404340038276 0x1c1588468802f 0x3424e86be800f 0x6140558236803b) (w 0xb63868044803f 0x1635480050d35 0x11201fc0110b8d 0x342021c0f901e2)))) (q (q (q (w 0x92400184150076 0xafc22c403b895e 0x12620a873b083e 0x924027c49f0005) (w 0xa029c673095e 0xc3c03d405581a2 0x28408381a10272 0x44333862100c2)) (q (w 0x118c215832700a6 0x93430484150336 0x32433884af0492 0x18404d849880a7) (w 0x199c31083490602 0x12425e84c10022 0x10540648053083e 0x12bc124824d0952))) (q (q (w 0xc16d86710076 0x34201dc4af0492 0x924001803b09ae 0x12a201dc4af0952) (w 0x5f4332404989ba 0x88c014847480a7 0x10540b382b902da 0x1543048053095e)) (q (w 0xd5c0ca81928053 0x68201dc0290076 0xae4120813500ee 0x136433484d7082a) (w 0xec33284a90052 0xe4c1c581928053 0xa2029c0290077 0xe2c0144055861a))))) (q (q (q (q (w 0x1994005867480af 0x14c339802906f2 0x105402a83a908ba 0xa41c980570cce) (w 0x2b4381805a8017 0xac1c580048053 0xe2c16740538952 0x78400282a500ab)) (q (w 0xc403e84150056 0x14c23c841d083e 0x662015c4150752 0x1054122833508fa) (w 0x14e00c804e8063 0xae20080490056 0x12024c4590c55 0xc0158393093e))) (q (q (w 0xae015838b0032 0x15e366849d0d31 0x1a3a02cc38b0e39 0x9402c805b894a) (w 0xac00882bd031a 0x17600c8003082a 0x64001801100b5 0xac02e804500aa)) (q (w 0x9e4005841503c2 0x12fc00a40458016 0x105400c80450726 0xb8a00ac00b0056) (w 0xac00a84d70be6 0xf7a00ac00b0032 0x27404a821906a2 0xc425f402b882a)))) (q (q (q (w 0x5bc01280588063 0x6423a873b03a6 0x9415e8042804b 0x6cc22d8624808b) (w 0x105420f862b0056 0x44c2fa402b8032 0xd3c0bc86b707ba 0x18f435981fd0c1a)) (q (w 0x2e40d9845a80ab 0xc2c02a84d90092 0xe2c25481d70056 0x94022843708ba) (w 0x2c00a8019082a 0x13640278026804b 0x1372015c4a90032 0x12a4015869f0022))) (q (q (w 0xe2015c01904fe 0x2c00a804580a6 0x14e1cb869e8093 0xe640d3800d0d3d) (w 0x154008805280ab 0x64012802b0092 0xfc2012c00b002a 0x2c01280450032)) (q (w 0x7840b54015802a 0x9143018031003e 0x2e20a800b002a 0x10ac0cc83270ec5) (w 0x560c282450dd2 0x23c0b180ed0555 0x240c282930392 0xb0c1024019892a)))))) (q (q (q (q (q (w 0x64098820f08e2 0x241aa82f5038a 0x5da00cc495090e 0x23c00fc1c5005e) (w 0xabc15580ed012e 0x121c00c86150346 0x138405f81bf030a 0x243058065066a)) (q (w 0x91425f8015092a 0x7240ef801e8033 0x5a40d681a9012e 0x1c4416882e1001e) (w 0x5424a80090032 0x2fc270860b00ca 0x9140e284bf066a 0x1992004c00b030a))) (q (q (w 0x1c64027400f837e 0xec004867309ba 0x100418640158012 0x5f200ac009002a) (w 0x1d420340198012 0x15e4041831108e6 0x414286850f0a7e 0x1bc41b880d907ba)) (q (w 0xc03983810926 0x5c416680930b86 0x64c257825b0cea 0x19b4330800b0032) (w 0x2433480150ce2 0x1c1c2e8401986ae 0x168200fc0a90166 0xcc419b82ef00be)))) (q (q (q (w 0x17b422e80a4804b 0x2040c380f5085e 0xebc180866f08ee 0x143c36e8579080a) (w 0x19341ee83490a0a 0x1c9a012c2cd004a 0x61c221842f0396 0x11dc1fe808104c2)) (q (w 0xfe418085ed0116 0xaec18f81a1078e 0x40c025805905de 0x193406c801f004a) (w 0x19ec166834909fe 0x2c00886750cce 0x19a403785b70ce2 0x199425782490006))) (q (q (w 0x137400480150032 0x19aa00ac0150952 0x19cc00cc00b0936 0x2600480150766) (w 0x56380811700c1 0xc4c2a880070161 0x1041da83bf06de 0xa7c0dd85370a76)) (q (w 0x13a2003c3e506fe 0xc4c29a815d033a 0x14dc29d836f0e86 0xdbc29a80b0803f) (w 0x38c2bc856d0a1e 0x7c05685230a52 0x1c132826d01aa 0x42e8837f07ca))))) (q (q (q (q (w 0x19d412781fd008e 0x19b433083b30cd2 0x19c400486350862 0x19cc07f800b0cd6) (w 0x2c06b401f8032 0x23200fc01f0e26 0x22200fc01f0016 0x3e00f800f0016)) (q (w 0x175a00fc04f01de 0x9a012c5d5001a 0xa00fc01f0766 0x2fc2e240278946) (w 0x6fc34c402b8486 0x190c00086b2805f 0x13741ca402b8056 0xba020c4b90063))) (q (q (w 0x104366402f801a 0xae121802b005e 0xbe01781bf00ad 0x19bc016c0430059) (w 0x1a9a022c3d5020e 0xc12017c02f09e2 0x17e4198845d051a 0x3dc04f83dd085e)) (q (w 0xdd40168371046a 0x134403986cf0926 0x44353838b059a 0x171434c80570702) (w 0xcac093402d848e 0x193430382e9073a 0xd241c2866f059a 0x11c02186f0808f)))) (q (q (q (w 0x782023c3850692 0xf40e640498926 0x171401680470d4e 0xac001802f048e) (w 0x3c004800b0d66 0x127c01f402b803e 0x73431c402d8b7a 0x18ec01e8645093a)) (q (w 0x91c00f80090b66 0xbe00782430006 0x127c01e81cd0009 0x1241af403f8006) (w 0x1a3c1ea8393002a 0x127c01f86a9039e 0xc05d80a9048e 0x5642fd403f8486))) (q (q (w 0xdfc019814b0662 0xf4c07286fc8067 0x12c01980150792 0x4dc0e385b90b52) (w 0x56c21886db0726 0xc01e86bf000a 0x127c1bf8243048e 0x1a8200ac2430006)) (q (w 0xfc00a80338946 0xc015801f0016 0xb4017800f0486 0x3c1218003048e) (w 0xb61c580bc802b 0x1704017c243004d 0xf600782470016 0x17da01fc02f001d)))))))) (q (q (q (q (q (q (w 0x36407b8793051a 0xb4249838b0de2 0xfc34983810d82 0x54007800b03fa) (w 0x49201fc03d0056 0x17a428783310af2 0x10c07b8119013e 0xe2c16686f101b2)) (q (w 0xb424986470702 0x24005803f0c72 0x5400782430006 0x128c349402d807a) (w 0xc005802d0176 0xb601e800f0486 0x1b040d280130bed 0x4e00182690db6))) (q (q (w 0x2c00984a30bb5 0x90c001802b038a 0x3c00a802d070a 0x2a40b981908027) (w 0x5400781c50026 0xe140224013805a 0x4c09e403d8692 0x90c00180090016)) (q (w 0x3c00a802d007a 0x137439480148027 0x13c4009c013003e 0x6fc00e8692802b) (w 0x4c00584a30d42 0x1274322401d802a 0xb60df80df0c72 0x600080bf0b79)))) (q (q (q (w 0x92018c0a30061 0x179c1308007800e 0x19dc34a8211044e 0x9f40034025801a) (w 0x3433b869504c2 0x188c0cb829c800f 0x160c028804d09d2 0x1a2c3c181c302aa)) (q (w 0x9405480dd000e 0x1a7421881fd07ca 0x3434986950cee 0xc41bf839509ba) (w 0xb40df8001017e 0x4c00a801d0006 0x7c00780090016 0x6fc34840018056))) (q (q (w 0x10435a800d000f 0x2602784f10d3e 0x1a7a009c12f0b7d 0x2435a800d09e2) (w 0x400f800f000e 0x7c00086ad005e 0x162a000c00b001e 0x16941018345013e)) (q (w 0x87c2c8853903ca 0xe2c01c84d104d6 0x56c05d81dd059a 0x11ec2c240078026) (w 0x1a4437b81730c0e 0x19a430d8001000e 0x46a003c00b0d5a 0x2610d8133093e))))) (q (q (q (q (w 0x1a44006849d0069 0x4003869f031e 0x1e000846f0012 0x1ab42f9849b0071) (w 0x18f433480010016 0x126c08d4007800e 0xc12183950866 0x2c33486ad000e)) (q (w 0xe32003c00108de 0x1a4a004c00109b6 0x1a006c49d0936 0xec27d40078012) (w 0x2600080190ce6 0xe2c00280110065 0xe54001800b0436 0x2425582470952))) (q (q (w 0x3e0048395009e 0x12008c2b70b09 0x13c40df8005801a 0x135c004800b0486) (w 0xa006c001001e 0xaa2009c00d094a 0x27434b847b0022 0xddc24983fb0752)) (q (w 0x17c407b86f102f2 0x1344009869b0356 0xd9c1c582cd037a 0x24003800b000a) (w 0xc000800f09ae 0x5cc0114005801a 0xd9c1668501037a 0xe4c0c0800f000e)))) (q (q (q (w 0x2400081bf048a 0xc00580328023 0x460028011001a 0x1e417780a90efd) (w 0x10bc282856d08f6 0x240c582d100fe 0x40028393001e 0x1c008837f07ca)) (q (w 0x18fc21c80288027 0xdc01386830d72 0x2a408580dd020a 0x14dc282856d00f2) (w 0x34001800b00fe 0x2400281bf048a 0x1c008837f07ca 0xcc406d810a802b))) (q (q (w 0x15b403c84070152 0x661c980070a0a 0x1c412f81d90381 0x7606180990502) (w 0x6c00e872d014d 0xcf41a2848308fe 0x127c2fd401b869a 0xf6c28781db0b5e)) (q (w 0x29c03c872d0af2 0x12c1a680030802 0x1b74100801b05de 0x441f2837f0032) (w 0xacc0058175054a 0x4c12280230576 0x8c411a822f0302 0x53c0048189037e)))))) (q (q (q (w 0x8400784d7001a 0xe4c0008007002a 0xa240a9401d800a 0xa6414f8303002e) (w 0x70429f85790386 0x97c286850f01d2 0x42c37782810b72 0x7405480c30132)) (q (w 0x80400d82ef0096 0xdbc36e80b5016e 0xacc0ba82a50032 0x8d411780230576) (w 0x53c0c480210462 0x2c1bf8013002a 0xc00784d708de 0x9141c98181001a))) (q (w 0x240008005037e 0x1e008800707ca 0xc00784d70e71 0x40028181001a) (w 0x1b02001c0070012 0x11bc3bd800b0936 0x800f0006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1465463 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1215,Z2435,Z3982⟩,⟨(R Z378 u16 16),(R Z1549 u96 96),Z2900,Z4086⟩,⟨Z567,(R u37 Z1906 37),Z3420,Z567⟩,⟨(R u115 Z969 115),Z2236,Z3829,(R u115 Z969 115)⟩⟩,⟨⟨(R u1 Z39 1),Z1325,(R (R Z2591 u116 116) u122 122),Z4005⟩,⟨(R u65 Z446 65),(R u37 (R u1 Z1666 1) 37),(R u58 (R u57 Z2954 57) 58),Z4125⟩,⟨Z690,(R u101 Z1987 101),Z3515,Z690⟩,⟨Z1036,(R u101 Z2310 101),(R Z3902 u27 27),Z1036⟩⟩,⟨⟨(R u65 Z126 65),Z1422,Z2764,Z4029⟩,⟨Z491,Z1758,Z3198,(R Z4147 u127 127)⟩,⟨Z805,(R u100 Z2048 100),Z3619,Z805⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2345,Z3932,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1500,Z2815,(R Z4051 u27 27)⟩,⟨Z519,(R u100 Z1853 100),Z3318,Z519⟩,⟨Z921,(R Z2167 u122 122),Z3719,Z921⟩,⟨(R u85 Z1159 85),Z2385,Z3959,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1224,(R (R Z2461 u16 16) u64 64),(R Z3986 u27 27)⟩,⟨Z396,(R u32 Z1557 32),(R Z2910 u116 116),Z4099⟩,⟨(R (R Z590 u16 16) u28 28),(R u101 Z1936 101),Z3434,(R (R Z590 u16 16) u28 28)⟩,⟨(R u115 Z980 115),(R u124 Z2255 124),Z3861,(R u115 Z980 115)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1338 u122 122),(R (R (R u115 Z2641 115) u116 116) u123 123),Z4010⟩,⟨Z459,(R u101 (R u65 Z1703 65) 101),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4131⟩,⟨Z718,(R u101 Z1997 101),Z3525,Z718⟩,⟨(R Z1040 u116 116),(R u101 Z2317 101),Z3916,(R Z1040 u116 116)⟩⟩,⟨⟨Z139,(R u124 Z1435 124),Z2791,(R Z4034 u27 27)⟩,⟨Z500,(R u100 Z1796 100),(R Z3209 u122 122),(R Z4160 u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2093 121),Z3649,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1103 85),Z2362,(R Z3939 u127 127),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z272 u5 5),(R u32 Z1512 32),Z2842,(R Z4056 u27 27)⟩,⟨Z544,(R u100 Z1866 100),Z3325,Z544⟩,⟨Z925,(R (R Z2191 u41 41) u59 59),Z3752,Z925⟩,⟨(R u85 Z1170 85),Z2390,Z3963,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1265 121),Z2475,Z3995⟩,⟨Z405,Z1591,(R u121 Z2941 121),Z4115⟩,⟨Z606,(R u101 Z1941 101),Z3458,Z606⟩,⟨(R Z1010 u28 28),(R u124 Z2261 124),Z3875,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1372,Z2660,(R Z4016 u127 127)⟩,⟨Z470,(R Z1735 u36 36),(R u121 Z3137 121),Z4136⟩,⟨Z723,Z2011,Z3570,Z723⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2330,Z3921,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z155,(R u21 Z1449 21),Z2796,Z4040⟩,⟨Z505,(R u115 (R u100 Z1801 100) 115),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4167 u127 127)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2106 121),Z3665,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1108 85),Z2372,(R Z3945 u27 27),(R u85 Z1108 85)⟩⟩,⟨⟨(R Z295 u69 69),Z1525,Z2865,(R Z4061 u27 27)⟩,⟨Z554,(R (R u100 Z1870 100) u116 116),Z3333,Z554⟩,⟨Z931,(R Z2217 u123 123),Z3760,Z931⟩,⟨(R u32 Z1190 32),Z2401,Z3970,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),(R Z2564 u49 49),Z3999⟩,⟨(R u65 Z437 65),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4120⟩,⟨Z647,(R u37 Z1970 37),Z3509,Z647⟩,⟨Z1016,(R u124 Z2268 124),Z3883,Z1016⟩⟩,⟨⟨(R u1 Z102 1),(R Z1390 u123 123),(R u101 (R u85 Z2742 85) 101),Z4023⟩,⟨Z474,(R u100 Z1752 100),Z3158,Z4142⟩,⟨Z772,(R Z2034 u36 36),Z3615,Z772⟩,⟨(R u85 Z1066 85),Z2341,Z3927,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1488 85),Z2803,Z4045⟩,⟨Z512,(R u100 Z1845 100),(R u124 Z3302 124),Z512⟩,⟨Z896,(R Z2139 u41 41),Z3689,Z896⟩,⟨Z1128,Z2376,Z3952,Z1128⟩⟩,⟨⟨Z334,Z1543,Z2887,Z4082⟩,⟨Z558,(R u101 Z1894 101),Z3380,Z558⟩,⟨Z936,Z2223,Z3764,Z936⟩,⟨(R u32 Z1197 32),Z2421,Z3977,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1218,(R (R Z2458 u16 16) u64 64),Z3983⟩,⟨(R Z379 u16 16),(R Z1550 u96 96),Z2905,Z4087⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 Z1907 37),Z3427,(R (R Z586 u16 16) u28 28)⟩,⟨Z970,(R u100 Z2251 100),Z3830,Z970⟩⟩,⟨⟨(R u65 Z63 65),Z1328,(R (R Z2593 u116 116) u122 122),Z4006⟩,⟨(R u65 Z447 65),(R u37 (R u1 Z1672 1) 37),(R u58 (R u57 Z2955 57) 58),Z4127⟩,⟨(R Z697 u16 16),(R u101 Z1988 101),Z3521,(R Z697 u16 16)⟩,⟨(R Z1037 u116 116),(R u101 Z2311 101),Z3907,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z128 65),(R u124 Z1424 124),Z2765,Z4030⟩,⟨Z492,Z1763,(R Z3205 u122 122),Z4155⟩,⟨(R Z828 u96 96),(R u100 Z2050 100),Z3620,(R Z828 u96 96)⟩,⟨Z1076,Z2354,Z3935,Z1076⟩⟩,⟨⟨Z188,(R u32 Z1501 32),(R Z2829 u51 51),(R Z4052 u27 27)⟩,⟨Z521,(R u100 Z1855 100),Z3321,Z521⟩,⟨Z922,(R Z2168 u122 122),Z3722,Z922⟩,⟨(R u85 Z1166 85),Z2386,(R Z3960 u127 127),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1227,Z2464,Z3989⟩,⟨Z401,(R u32 Z1562 32),(R Z2911 u116 116),Z4100⟩,⟨(R (R Z591 u16 16) u28 28),(R u101 Z1937 101),Z3436,(R (R Z591 u16 16) u28 28)⟩,⟨(R u115 Z982 115),(R u124 (R u100 Z2257 100) 124),Z3866,(R u115 Z982 115)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1339 u122 122),(R (R (R u115 Z2642 115) u116 116) u123 123),Z4013⟩,⟨Z460,(R u101 (R u65 Z1704 65) 101),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R Z4132 u127 127)⟩,⟨Z720,(R u101 Z1998 101),Z3563,Z720⟩,⟨(R Z1041 u116 116),(R u101 Z2320 101),Z3918,(R Z1041 u116 116)⟩⟩,⟨⟨Z141,(R u124 Z1436 124),Z2792,Z4036⟩,⟨Z502,(R u115 (R u100 Z1797 100) 115),(R Z3210 u122 122),(R Z4161 u127 127)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2096 121),Z3651,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1104 85),Z2365,Z3941,(R u85 Z1104 85)⟩⟩,⟨⟨Z284,(R u32 Z1513 32),(R u115 Z2851 115),(R Z4057 u27 27)⟩,⟨Z546,(R (R u100 Z1867 100) u116 116),Z3327,Z546⟩,⟨Z927,(R (R Z2193 u41 41) u59 59),Z3756,Z927⟩,⟨(R u85 Z1171 85),Z2392,Z3964,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1268 121),Z2477,Z3996⟩,⟨Z406,Z1596,(R u121 Z2942 121),Z4116⟩,⟨Z619,Z1957,Z3460,Z619⟩,⟨(R Z1011 u28 28),(R u124 (R u100 Z2263 100) 124),Z3878,(R Z1011 u28 28)⟩⟩,⟨⟨Z87,Z1373,(R u37 (R u21 Z2710 21) 37),Z4017⟩,⟨Z471,(R u100 Z1749 100),(R u121 Z3138 121),Z4137⟩,⟨Z724,Z2019,Z3602,Z724⟩,⟨(R u85 Z1060 85),Z2332,Z3922,(R u85 Z1060 85)⟩⟩,⟨⟨Z158,(R u85 Z1475 85),Z2797,Z4041⟩,⟨Z506,(R u115 Z1808 115),(R (R (R Z3234 u59 59) u61 61) u64 64),Z506⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2109 121),Z3666,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1109 85),Z2373,Z3947,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1532,(R Z2881 u64 64),(R Z4063 u27 27)⟩,⟨Z555,(R u37 (R Z1888 u5 5) 37),Z3337,Z555⟩,⟨Z932,(R Z2219 u123 123),Z3761,Z932⟩,⟨(R u32 Z1191 32),Z2408,Z3971,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1282,Z2586,Z4000⟩,⟨(R u65 Z440 65),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u58 (R u57 Z2951 57) 58),Z4122⟩,⟨Z648,(R u37 Z1972 37),Z3510,Z648⟩,⟨Z1017,(R u124 (R u100 Z2269 100) 124),Z3885,Z1017⟩⟩,⟨⟨(R u65 Z116 65),(R Z1391 u123 123),(R u101 (R u85 Z2745 85) 101),Z4024⟩,⟨Z475,(R u100 Z1753 100),(R (R Z3182 u61 61) u64 64),Z4143⟩,⟨Z773,(R u100 Z2042 100),Z3616,Z773⟩,⟨(R u85 Z1068 85),Z2342,Z3929,(R u85 Z1068 85)⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1490 85),Z2804,Z4046⟩,⟨Z513,(R u100 Z1846 100),(R u124 Z3307 124),Z513⟩,⟨Z898,Z2161,Z3707,Z898⟩,⟨(R u21 Z1144 21),Z2379,Z3953,(R u21 Z1144 21)⟩⟩,⟨⟨Z343,Z1544,Z2893,Z4083⟩,⟨Z560,(R u101 Z1895 101),Z3384,Z560⟩,⟨(R (R Z962 u27 27) u51 51),Z2224,Z3776,(R (R Z962 u27 27) u51 51)⟩,⟨(R u32 Z1199 32),Z2426,Z3979,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1220,(R (R Z2459 u16 16) u64 64),Z3984⟩,⟨Z388,(R Z1552 u96 96),(R Z2906 u116 116),Z4088⟩,⟨(R (R Z588 u16 16) u28 28),(R u101 Z1932 101),Z3432,(R (R Z588 u16 16) u28 28)⟩,⟨(R u115 Z971 115),(R u124 Z2252 124),Z3832,(R u115 Z971 115)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1336 u122 122),(R u115 Z2636 115),Z4008⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1692 65) 101),(R u58 (R u57 Z2956 57) 58),Z4128⟩,⟨Z713,(R u101 Z1995 101),Z3522,Z713⟩,⟨(R Z1038 u116 116),(R u101 Z2313 101),Z3909,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z129 65),(R u124 Z1429 124),Z2766,Z4032⟩,⟨Z495,Z1765,(R Z3206 u122 122),Z4158⟩,⟨(R Z829 u96 96),(R u100 Z2056 100),Z3632,(R Z829 u96 96)⟩,⟨(R u21 Z1081 21),Z2356,Z3936,(R u21 Z1081 21)⟩⟩,⟨⟨Z258,(R u32 Z1503 32),(R u115 Z2838 115),(R Z4054 u27 27)⟩,⟨(R Z538 u27 27),(R u100 Z1859 100),Z3322,(R Z538 u27 27)⟩,⟨Z923,(R Z2169 u122 122),Z3724,Z923⟩,⟨(R u85 Z1167 85),Z2388,Z3961,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1229 u96 96),Z2469,Z3990⟩,⟨Z403,(R u32 Z1563 32),(R u121 Z2939 121),(R Z4102 u127 127)⟩,⟨Z595,(R u101 Z1938 101),Z3437,Z595⟩,⟨Z983,(R u124 Z2259 124),Z3868,Z983⟩⟩,⟨⟨(R u65 Z69 65),(R Z1340 u122 122),(R (R (R u115 Z2644 115) u116 116) u123 123),Z4014⟩,⟨Z462,Z1712,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4133⟩,⟨Z721,(R u101 Z1999 101),Z3564,Z721⟩,⟨(R u21 Z1044 21),Z2325,Z3919,(R u21 Z1044 21)⟩⟩,⟨⟨Z149,(R u124 Z1440 124),Z2793,Z4037⟩,⟨Z503,(R u115 (R u100 Z1799 100) 115),Z3231,Z4163⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2100 121),Z3661,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1106 85),Z2366,Z3943,(R u85 Z1106 85)⟩⟩,⟨⟨Z287,(R u32 Z1514 32),(R Z2856 u127 127),(R Z4059 u27 27)⟩,⟨Z550,(R (R u100 Z1868 100) u116 116),Z3328,Z550⟩,⟨Z929,(R (R Z2194 u41 41) u59 59),Z3758,Z929⟩,⟨Z1182,Z2394,(R Z3965 u27 27),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1271 121),(R u121 (R u115 Z2516 115) 121),Z3997⟩,⟨(R u1 Z408 1),(R (R Z1601 u96 96) u127 127),(R u121 Z2943 121),Z4118⟩,⟨Z621,(R u37 Z1959 37),Z3505,Z621⟩,⟨(R Z1014 u28 28),(R u124 Z2265 124),Z3880,(R Z1014 u28 28)⟩⟩,⟨⟨Z88,Z1375,(R u37 (R u21 Z2716 21) 37),(R Z4018 u27 27)⟩,⟨Z472,(R u100 Z1750 100),(R u121 Z3150 121),Z4139⟩,⟨(R Z747 u16 16),Z2025,Z3613,(R Z747 u16 16)⟩,⟨(R u85 Z1062 85),Z2333,Z3923,(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1482 85),Z2799,Z4042⟩,⟨Z507,(R u115 Z1810 115),(R (R Z3236 u59 59) u64 64),Z507⟩,⟨Z883,Z2112,Z3668,Z883⟩,⟨(R u85 Z1111 85),Z2374,Z3950,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1533,(R Z2884 u64 64),(R (R Z4064 u27 27) u127 127)⟩,⟨Z556,(R u101 Z1889 101),Z3339,Z556⟩,⟨Z933,(R Z2220 u123 123),Z3762,Z933⟩,⟨(R u32 Z1193 32),Z2409,Z3972,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1288,(R (R Z2588 u116 116) u122 122),Z4001⟩,⟨(R u65 Z441 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u58 (R u57 Z2952 57) 58),(R Z4123 u127 127)⟩,⟨Z651,(R u101 Z1985 101),Z3512,Z651⟩,⟨Z1020,(R u101 Z2304 101),Z3886,Z1020⟩⟩,⟨⟨(R u65 Z117 65),(R Z1392 u123 123),(R u101 (R u85 Z2746 85) 101),Z4025⟩,⟨Z484,(R u100 Z1754 100),Z3186,Z4144⟩,⟨Z775,(R u100 Z2043 100),Z3617,Z775⟩,⟨(R u85 Z1069 85),Z2343,Z3930,(R u85 Z1069 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1493 85),Z2806,Z4048⟩,⟨Z516,(R u100 Z1848 100),(R (R Z3314 u96 96) u127 127),Z516⟩,⟨Z899,(R Z2164 u122 122),Z3708,Z899⟩,⟨(R u85 Z1156 85),Z2382,Z3955,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1545,Z2894,Z4084⟩,⟨Z562,(R u101 Z1898 101),Z3394,Z562⟩,⟨Z967,Z2227,Z3823,Z967⟩,⟨(R u32 Z1200 32),(R Z2429 u127 127),(R Z3980 u127 127),(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1221,(R (R Z2460 u16 16) u64 64),(R Z3985 u27 27)⟩,⟨Z393,Z1553,(R Z2908 u116 116),Z4096⟩,⟨(R Z589 u28 28),(R u101 Z1933 101),Z3433,(R Z589 u28 28)⟩,⟨(R u115 Z972 115),(R u100 Z2254 100),Z3854,(R u115 Z972 115)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1337 u122 122),(R u115 Z2639 115),Z4009⟩,⟨Z455,(R u101 (R u65 Z1698 65) 101),(R u124 Z3097 124),Z4129⟩,⟨Z717,(R u101 Z1996 101),Z3524,Z717⟩,⟨(R Z1039 u116 116),(R u101 Z2316 101),Z3910,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z130 65),(R u124 Z1430 124),Z2790,(R Z4033 u127 127)⟩,⟨Z497,(R (R Z1788 u36 36) u51 51),(R Z3207 u122 122),Z4159⟩,⟨Z830,Z2061,Z3645,Z830⟩,⟨(R u21 Z1084 21),Z2361,Z3938,(R u21 Z1084 21)⟩⟩,⟨⟨Z262,(R u32 Z1511 32),(R u115 Z2839 115),(R Z4055 u27 27)⟩,⟨Z541,(R (R u100 Z1865 100) u116 116),Z3323,Z541⟩,⟨Z924,Z2170,Z3746,Z924⟩,⟨(R u85 Z1168 85),Z2389,Z3962,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1232 u96 96),Z2472,Z3992⟩,⟨Z404,Z1569,(R u121 Z2940 121),Z4114⟩,⟨Z600,(R u101 Z1939 101),Z3439,Z600⟩,⟨Z989,(R u100 Z2260 100),Z3874,Z989⟩⟩,⟨⟨(R u65 Z70 65),Z1369,(R (R (R u115 Z2645 115) u116 116) u123 123),(R Z4015 u127 127)⟩,⟨Z463,(R Z1734 u36 36),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4135⟩,⟨Z722,(R u101 Z2000 101),Z3569,Z722⟩,⟨(R u21 Z1052 21),Z2329,Z3920,(R u21 Z1052 21)⟩⟩,⟨⟨Z152,(R Z1441 u96 96),Z2794,Z4039⟩,⟨Z504,(R u100 Z1800 100),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4164 u127 127)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2102 121),Z3663,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1107 85),Z2368,Z3944,(R u85 Z1107 85)⟩⟩,⟨⟨Z288,(R u32 Z1516 32),Z2859,(R Z4060 u27 27)⟩,⟨Z551,(R (R u100 Z1869 100) u116 116),Z3331,Z551⟩,⟨Z930,(R Z2195 u59 59),Z3759,Z930⟩,⟨(R u32 Z1187 32),Z2399,Z3968,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1274 121),Z2541,Z3998⟩,⟨(R u65 Z434 65),(R (R Z1603 u96 96) u127 127),(R u121 Z2944 121),Z4119⟩,⟨Z645,(R u37 Z1961 37),Z3508,Z645⟩,⟨(R Z1015 u28 28),(R u124 (R u100 Z2266 100) 124),Z3881,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1389 u123 123),(R u101 (R u85 Z2736 85) 101),Z4021⟩,⟨Z473,(R u100 Z1751 100),(R Z3155 u127 127),(R Z4140 u127 127)⟩,⟨Z771,Z2031,Z3614,Z771⟩,⟨(R u85 Z1065 85),Z2340,(R Z3924 u27 27),(R u85 Z1065 85)⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1487 85),Z2802,Z4044⟩,⟨Z508,(R u115 Z1811 115),(R u124 Z3301 124),Z508⟩,⟨Z894,Z2117,Z3670,Z894⟩,⟨(R u85 Z1112 85),Z2375,Z3951,(R u85 Z1112 85)⟩⟩,⟨⟨Z331,Z1536,(R Z2885 u64 64),Z4081⟩,⟨Z557,(R u101 Z1890 101),Z3341,Z557⟩,⟨Z934,(R Z2221 u123 123),Z3763,Z934⟩,⟨(R u32 Z1196 32),Z2413,Z3973,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1309 u25 25) u28 28),(R (R Z2589 u116 116) u122 122),Z4002⟩,⟨(R u65 Z443 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u58 (R u57 Z2953 57) 58),Z4124⟩,⟨Z671,(R u101 Z1986 101),Z3514,Z671⟩,⟨Z1026,(R u101 Z2307 101),Z3901,Z1026⟩⟩,⟨⟨(R u65 Z118 65),(R Z1393 u123 123),Z2753,Z4026⟩,⟨Z489,Z1755,Z3187,Z4146⟩,⟨Z776,(R u100 Z2044 100),Z3618,Z776⟩,⟨(R u85 Z1073 85),Z2344,Z3931,(R u85 Z1073 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1496,Z2814,(R Z4049 u127 127)⟩,⟨Z517,(R u100 Z1849 100),Z3317,Z517⟩,⟨Z920,(R Z2166 u122 122),Z3716,Z920⟩,⟨(R u85 Z1157 85),Z2383,Z3957,(R u85 Z1157 85)⟩⟩,⟨⟨Z353,Z1546,Z2899,Z4085⟩,⟨Z565,(R u101 (R Z1904 u69 69) 101),Z3417,Z565⟩,⟨Z968,Z2230,Z3825,Z968⟩,⟨Z1214,(R Z2432 u127 127),Z3981,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
