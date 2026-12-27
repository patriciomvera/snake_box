import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2506352 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 2031683) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685107379) (lf 123710025113761) (lf 3424553)) (node (lf 118209782210711) (lf 1441187618913386528) (lf 1117020816129425576) (lf 3408231)) (node (lf 94569275629730) (lf 14832771277) (lf 9445818463007429755056) (lf 1597468)) (node (lf 3288719399) (lf 122060220711062) (lf 69827243663455) (lf 125355600674856))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 68723839311901) (lf 107598678076773038304280644) (lf 3424567)) (node (lf 1302559) (lf 1728707) (lf 68727060930605) (lf 3359091)) (node (lf 127005875364007) (lf 14966989007) (lf 2056419) (lf 105563719991326)) (node (lf 62126769446959) (lf 53332555816989) (lf 141304359002353) (lf 15435874356))) (node (node (node (lf 17043571204103) (lf 139653010145376) (lf 17043571204103) (lf 17043571204103)) (lf 35738356146207) (lf 108203214782563847118569510) (lf 3342661)) (node (lf 35736342732817) (lf 118211393151111) (lf 69826572574823) (lf 3383707)) (node (lf 792726454291169416) (lf 62128917192777) (lf 17181909224) (lf 426019)) (node (lf 132504104607913) (lf 53332690034719) (lf 141303956250817) (lf 15772074038))) (node (node (node (lf 7674638256168252850312) (lf 2031723) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 140200551866551) (lf 62129454227529) (lf 3359067)) (node (lf 319523) (lf 1679555) (lf 9372026984762365821102) (lf 123154966773776)) (node (lf 1925307) (lf 1761491) (lf 17114816699) (lf 16107044899)) (node (lf 1387172460461703204) (lf 123710025097375) (lf 3514795) (lf 138551351017536)))) (node (node (node (node (lf 4630585349) (lf 17046683715) (lf 4630585349) (lf 4630585349)) (lf 16845856923) (lf 141302345375905) (lf 3195179)) (node (lf 1269787) (lf 869299194305052832) (lf 909419) (lf 3539303)) (node (lf 30239724216359) (lf 13758931085) (lf 958547) (lf 15301640220)) (node (lf 7449468967) (lf 6376104027) (lf 14093884496544902398014) (lf 131952670539816))) (node (node (node (lf 40134926016521) (lf 15772336214) (lf 40134926016521) (lf 40134926016521)) (lf 68723570745373) (lf 130307766132933) (lf 3359035)) (node (lf 122608365609119) (lf 55530236715013) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 1859763) (lf 117658348077086)) (node (lf 35737416572945) (lf 68725987057693) (lf 141304358969569) (lf 2031668))) (node (node (node (lf 96216999387271) (lf 131956697071716) (lf 96216999387271) (lf 96216999387271)) (lf 69823216705591) (lf 131407143297191) (lf 3424585)) (node (lf 10625756950164884652048) (lf 1035941177349128326) (lf 69826572574767) (lf 3506559)) (node (lf 1044931881915957384) (lf 132506252353743) (lf 17181909224) (lf 12886237248)) (node (lf 8855301943827497320592) (lf 53332689936415) (lf 9482770506746634698944) (lf 139650191573046))) (node (node (node (lf 47830836371475) (lf 17046683755) (lf 47830836371475) (lf 47830836371475)) (lf 140200551833759) (lf 132506789404901) (lf 3408225)) (node (lf 1368227) (lf 1794255) (lf 13577312605488510992464) (lf 131951059927056)) (node (lf 7315267629) (lf 14765670596) (lf 14020088513050675347548) (lf 16912449571)) (node (lf 11437512784544503578662) (lf 140202699579599) (lf 3490067) (lf 14362001475)))) (node (node (node (node (lf 9597689991) (lf 15301640264) (lf 9597689991) (lf 9597689991)) (lf 68723839311931) (lf 9445746397716005126304) (lf 3375413)) (node (lf 32437539397651) (lf 1153027620096835744) (lf 1958123) (lf 3211631)) (node (lf 56627600613383) (lf 1695823) (lf 974899) (lf 16107044892)) (node (lf 12819226791) (lf 16846135515) (lf 141304358756543) (lf 12214255668))) (node (node (node (lf 11342585993) (lf 139652339056726) (lf 11342585993) (lf 11342585993)) (lf 138551150198956) (lf 1044961022799544484) (lf 3408193)) (node (lf 8191210140627843072142) (lf 1630279) (lf 139104396091597) (lf 3375485)) (node (lf 10920940892388331929636) (lf 8781650092566125265038) (lf 8389566517) (lf 10604077086)) (node (lf 132503030849705) (lf 16980353243) (lf 141304358772929) (lf 12214362166))) (node (node (node (lf 927837191354310790) (lf 15435915366) (lf 927837191354310790) (lf 927837191354310790)) (lf 106115691405495) (lf 1071983720075411622) (lf 3244363)) (node (lf 123705863954577) (lf 40136939708425) (lf 140203907735783) (lf 92368640737296)) (node (lf 1433773) (lf 132505178579089) (lf 8389615675) (lf 14362632278)) (node (lf 3557187603) (lf 69825364418591) (lf 3187075) (lf 117660629778496))) (node (node (node (lf 10671546503) (lf 139654083887216) (lf 10671546503) (lf 10671546503)) (lf 9371806279240076607646) (lf 132506789404841) (lf 3539297)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 13577312604388730732592) (lf 10603446300)) (node (lf 11879686309) (lf 5839052823) (lf 114852565098911132447113276) (lf 11274715176)) (node (lf 104465887019174) (lf 9371950412022486253726) (lf 3211553) (lf 15301640259)))) (node (node (node (node (lf 11208351879) (lf 16107044936) (lf 11208351879) (lf 11208351879)) (lf 35738221977629) (lf 106993846205060452603936802) (lf 3506485)) (node (lf 119859250970779) (lf 680003) (lf 68727060930661) (lf 3441009)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 811091) (lf 10940039198)) (node (lf 16040452239) (lf 16846119067) (lf 1153061709118423230) (lf 589876))) (node (node (node (lf 42333143965709) (lf 15772418144) (lf 42333143965709) (lf 42333143965709)) (lf 69823350956091) (lf 108203214782563847118798918) (lf 3522881)) (node (lf 35736342749213) (lf 56630687948871) (lf 8855504637150434525356) (lf 3473789)) (node (lf 128104447402149) (lf 62128917192783) (lf 8523800631) (lf 138549069316126)) (node (lf 132503030833321) (lf 16980353229) (lf 141304224686305) (lf 123157516910646))) (node (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 140200686117047) (lf 57731273498665) (lf 3490127)) (node (lf 15101075617) (lf 5436416009) (lf 132507191861423) (lf 9664225296)) (node (lf 1433763) (lf 1728595) (lf 17114833147) (lf 15302156388)) (node (lf 33538661834789) (lf 123710025162959) (lf 3326211) (lf 12885778496))) (node (node (lf 14429642887) (lf 1441187619047702576) (lf 136904835899561) (lf 3424613)) (node (lf 55528894341157) (lf 7315497029) (lf 9445818464107210014928) (lf 426012)) (node (lf 15906218149) (lf 118211661586583) (lf 1153060609606779068) (lf 13087604776)) (node (lf 855784546461073558) (lf 12986944728738600452128) (lf 3162407) (lf 1925187))))) (node (node (node (node (node (lf 1335431) (lf 2031811) (lf 1335431) (lf 1335431)) (lf 12685107355) (lf 141302345490593) (lf 3457321)) (node (lf 118209782145159) (lf 141300197744817) (lf 1117024664621465768) (lf 3424615)) (node (lf 125355601207458) (lf 15906513101) (lf 974965) (lf 589852)) (node (lf 4228259887) (lf 999917328870719638) (lf 69826975227999) (lf 126455112319016))) (node (node (node (lf 7305658333200028598407) (lf 125358687682646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661785629) (lf 107598678076773038304280612) (lf 3473719)) (node (lf 18144022454295) (lf 1859779) (lf 68726792429645) (lf 3391859)) (node (lf 127005875298439) (lf 16040730831) (lf 2056403) (lf 10603749406)) (node (lf 35737416605737) (lf 68725718605853) (lf 141304359002337) (lf 876596))) (node (node (node (lf 25840603766799) (lf 126459138850916) (lf 25840603766799) (lf 25840603766799)) (lf 69823350956079) (lf 108203214782563297027211302) (lf 3293511)) (node (lf 53328528777233) (lf 127008023044231) (lf 62129856897103) (lf 3408255)) (node (lf 1044931881915957412) (lf 53331750363153) (lf 17181909224) (lf 1335348)) (node (lf 132503030800529) (lf 69825498701911) (lf 141303956119745) (lf 131953610063926))) (node (node (node (lf 7674638256168252833928) (lf 2031851) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200551866527) (lf 62129454227497) (lf 3391835)) (node (lf 417827) (lf 1794253) (lf 9372022478413690945710) (lf 125353990062096)) (node (lf 1053944579064430754) (lf 1794259) (lf 9372081034554964132026) (lf 16107462768)) (node (lf 11363716799950764785700) (lf 140202833862815) (lf 3547567) (lf 139650862661696)))) (node (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 1548349) (lf 1153045214564942032) (lf 3244331)) (node (lf 17044376608787) (lf 1153027620231151792) (lf 876643) (lf 3178861)) (node (lf 56628003282983) (lf 15906611405) (lf 958515) (lf 15435874332)) (node (lf 7449600047) (lf 8255152219) (lf 14093884496544365527102) (lf 16644374568))) (node (node (node (lf 9731907719) (lf 131955757547606) (lf 9731907719) (lf 9731907719)) (lf 139101174472891) (lf 128108474179749) (lf 3391803)) (node (lf 7010483411371519295630) (lf 11953832472922519257092) (lf 139104396091621) (lf 3449251)) (node (lf 8486322024707295297670) (lf 13893165199) (lf 1728691) (lf 123155906297886)) (node (lf 62126769446953) (lf 68725718491165) (lf 141304358969537) (lf 16912449588))) (node (node (node (lf 113810124972175) (lf 16644866148) (lf 113810124972175) (lf 113810124972175)) (lf 69823216705567) (lf 1071984270166999238) (lf 3490121)) (node (lf 10805829777) (lf 1035945575395639430) (lf 69826438291535) (lf 3539327)) (node (lf 1044931881915941000) (lf 123709085573265) (lf 2056315) (lf 1335363)) (node (lf 1466419) (lf 69825498701855) (lf 9482770504547611443392) (lf 12885450816))) (node (node (node (lf 47832446984211) (lf 17047576702) (lf 47832446984211) (lf 47832446984211)) (lf 140200551768223) (lf 136904835916005) (lf 3473761)) (node (lf 1466531) (lf 1925327) (lf 13577312605488510992432) (lf 16644177936)) (node (lf 4094009381) (lf 1761367) (lf 14020088513050675347516) (lf 16912769148)) (node (lf 11437512784544503578646) (lf 122609976598687) (lf 3391773) (lf 14362894422)))) (node (node (node (node (lf 10134560903) (lf 15435874376) (lf 10134560903) (lf 10134560903)) (lf 68723570860085) (lf 1153045214564843680) (lf 3391797)) (node (lf 12483543195) (lf 1597507) (lf 1925347) (lf 3342703)) (node (lf 56628540203047) (lf 5436465223) (lf 1007715) (lf 2031644)) (node (lf 11745419407) (lf 14832853147) (lf 140204578693311) (lf 12885426228))) (node (node (node (lf 92368641532038) (lf 125359358771296) (lf 92368641532038) (lf 92368641532038)) (lf 1564735) (lf 1062975421309026468) (lf 3440961)) (node (lf 8191210140077751713934) (lf 56630151028807) (lf 139104127590605) (lf 3391869)) (node (lf 10920940888539839889416) (lf 1712209) (lf 7852564533) (lf 15771877406)) (node (lf 106114751783057) (lf 15101305037) (lf 141304224751857) (lf 13087719478))) (node (node (node (lf 26939175854089) (lf 15772467302) (lf 26939175854089) (lf 26939175854089)) (lf 140200686117051) (lf 1908841) (lf 3293515)) (node (lf 123708011454623) (lf 5436416071) (lf 132507192058063) (lf 9664102416)) (node (lf 1417379) (lf 132506252353681) (lf 8523833435) (lf 15033172003)) (node (lf 3691405331) (lf 123710025195735) (lf 3227907) (lf 123158187999296))) (node (node (node (lf 12282224791) (lf 16913465468) (lf 12282224791) (lf 12282224791)) (lf 1581121) (lf 136904835915945) (lf 3309923)) (node (lf 29139809902597) (lf 1679437) (lf 141303419363565) (lf 286748)) (node (lf 15906250925) (lf 52232641470487) (lf 14020088509751603462204) (lf 100066832859176)) (node (lf 104465887019158) (lf 1843297) (lf 3178789) (lf 15302418532)))) (node (node (node (node (lf 13355835527) (lf 2031688) (lf 13355835527) (lf 13355835527)) (lf 68723839311925) (lf 15504023779) (lf 3522869)) (node (lf 10478164998020239958042) (lf 811075) (lf 62129722662989) (lf 3457393)) (node (lf 100617059377319) (lf 7449862223) (lf 811059) (lf 92369580261406)) (node (lf 1450033) (lf 9224371956933029675162) (lf 1153061708313116862) (lf 14362001460))) (node (node (node (lf 112711552868493) (lf 131956428636256) (lf 112711552868493) (lf 112711552868493)) (lf 35738356211759) (lf 108203214782563847118798886) (lf 3547567)) (node (lf 53328528793629) (lf 56630687883271) (lf 9298240007368015970476) (lf 3506557)) (node (lf 128104984289447) (lf 62127843418185) (lf 7986798679) (lf 139648580960286)) (node (lf 106114751766673) (lf 1135030266232520908) (lf 141304224686273) (lf 125356540198966))) (node (node (node (lf 7674566190327676371080) (lf 139653412798566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 140200686117039) (lf 62129454243913) (lf 3359063)) (node (lf 123708011454609) (lf 99135754491495030974873608) (lf 140203773452495) (lf 13087408144)) (node (lf 1532079) (lf 6107619411) (lf 16980599003) (lf 15435874339)) (node (lf 1387141674136125476) (lf 140202833862871) (lf 3350935) (lf 15772155968))) (node (node (lf 14429905047) (lf 1441187619047702560) (lf 136905372803241) (lf 3457381)) (node (lf 55528894275589) (lf 7315628109) (lf 9445818464107210014896) (lf 12214255644)) (node (lf 12684992653) (lf 122060220809414) (lf 1139548160517701820) (lf 11274879016)) (node (lf 4228358203) (lf 123710025212113) (lf 3227943) (lf 1925315))))) (node (node (node (node (node (lf 1597575) (lf 16912449603) (lf 1597575) (lf 1597575)) (lf 12819325083) (lf 141302345474257) (lf 3522857)) (node (lf 1319063) (lf 141300197744801) (lf 1925227) (lf 3457383)) (node (lf 125355869642914) (lf 14832738501) (lf 1007733) (lf 14362001436)) (node (lf 7449485359) (lf 6510272585) (lf 14093884496544902529118) (lf 11275165736))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 68723570810925) (lf 107598678058756990325784612) (lf 3506487)) (node (lf 34636696870935) (lf 1613893) (lf 68726792429613) (lf 3473779)) (node (lf 6715398561535624495238) (lf 14027448463) (lf 2056371) (lf 13087522846)) (node (lf 62125695672361) (lf 68725987057741) (lf 141304359002305) (lf 1925172))) (node (node (node (lf 43432789811215) (lf 15301697636) (lf 43432789811215) (lf 43432789811215)) (lf 69823350956063) (lf 131407277777095) (lf 3375433)) (node (lf 53330676293661) (lf 1035945575865442498) (lf 62129856897071) (lf 3441023)) (node (lf 8560081976655523119240) (lf 62127843385361) (lf 2097401) (lf 12215148598)) (node (lf 132504104607889) (lf 53332690001951) (lf 141303419248833) (lf 16644489270))) (node (node (node (lf 10109185075051814371347) (lf 16912449643) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 105015642808479) (lf 57731139051561) (lf 3318163)) (node (lf 811043) (lf 1925325) (lf 1974385) (lf 126453501706256)) (node (lf 1417261) (lf 14698602707) (lf 2072701) (lf 2031651)) (node (lf 1387172460931489828) (lf 140202699612375) (lf 3383707) (lf 589891)))) (node (node (node (node (lf 4764803079) (lf 14362001480) (lf 4764803079) (lf 4764803079)) (lf 35738222026805) (lf 1013431976714698912) (lf 3309867)) (node (lf 32437673631771) (lf 1153027620231151776) (lf 1007723) (lf 3309933)) (node (lf 30239321546759) (lf 15906480269) (lf 1007735) (lf 876572)) (node (lf 11879702695) (lf 104576584825608357357961242) (lf 14093884494345342271550) (lf 138549740404776))) (node (node (node (lf 92918464454791) (lf 16644751446) (lf 92918464454791) (lf 92918464454791)) (lf 139101174472877) (lf 1062977070778040516) (lf 3522875)) (node (lf 8191075032088930599054) (lf 15369609413) (lf 132507057823949) (lf 3187075)) (node (lf 1384489) (lf 16040845519) (lf 137454121795762) (lf 125354929586206)) (node (lf 62125695639569) (lf 15101305051) (lf 141304358904033) (lf 17046683700))) (node (node (node (lf 113810124955783) (lf 138553766936676) (lf 113810124955783) (lf 113810124955783)) (lf 69823216672815) (lf 1071984270166999206) (lf 3539273)) (node (lf 12953329823) (lf 44535120453701) (lf 69826438291503) (lf 9663905808)) (node (lf 385069) (lf 132506252353741) (lf 8523849851) (lf 1597603)) (node (lf 3691421747) (lf 69825364451415) (lf 9482761497348356702400) (lf 13087801408))) (node (node (node (lf 47832447049751) (lf 16644964464) (lf 47832447049751) (lf 47832447049751)) (lf 9371810785588751548590) (lf 128108608659625) (lf 3490145)) (node (lf 1859747) (lf 1794243) (lf 13577312605488510795824) (lf 138548129792016)) (node (lf 7315234853) (lf 6376054867) (lf 14020088513050675216444) (lf 17046683683)) (node (lf 11437512780695877238806) (lf 140202699579551) (lf 3490077) (lf 15033172035)))) (node (node (node (node (lf 11208302727) (lf 876616) (lf 11208302727) (lf 11208302727)) (lf 68723570860061) (lf 1153045214430625952) (lf 3424565)) (node (lf 14631026843) (lf 565315) (lf 2056427) (lf 3375473)) (node (lf 56628540137479) (lf 6376005711) (lf 1007699) (lf 16912449564)) (node (lf 16040452263) (lf 16846151899) (lf 1153061709118554334) (lf 548916))) (node (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (lf 35738356244535) (lf 1062977070777794724) (lf 3473729)) (node (lf 1318945) (lf 56630687899719) (lf 139104127590573) (lf 3416479)) (node (lf 10920940892388331929608) (lf 53331750412361) (lf 8523800679) (lf 131951999451166)) (node (lf 106114751766697) (lf 16980386013) (lf 141304224751841) (lf 12214403126))) (node (node (node (lf 82209907429036952849072136) (lf 131956831289446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106115691372719) (lf 62129454243941) (lf 3342667)) (node (lf 12953329809) (lf 44535120437257) (lf 140203907735759) (lf 100065222246416)) (node (lf 1532077) (lf 1080987069898670284) (lf 8523833403) (lf 15033720928)) (node (lf 12550856883) (lf 140202833862875) (lf 3252619) (lf 125357211287616))) (node (node (node (lf 14429708439) (lf 17047683198) (lf 14429708439) (lf 14429708439)) (lf 35738356260913) (lf 136905372803301) (lf 3375461)) (node (lf 55528894308389) (lf 6241787981) (lf 141303419314385) (lf 1335324)) (node (lf 12684992677) (lf 52232641372183) (lf 1153060609606910172) (lf 105564391079976)) (node (lf 100617260679318) (lf 6510338141) (lf 3227941) (lf 15435874371)))) (node (node (node (node (lf 11208417415) (lf 16912449608) (lf 11208417415) (lf 11208417415)) (lf 35738221912093) (lf 8634112179769926238370) (lf 3359031)) (node (lf 10478164998020038606860) (lf 1614019) (lf 62129722662957) (lf 3482023)) (node (lf 100616656707719) (lf 100949364644900102929432590) (lf 679987) (lf 10603626526)) (node (lf 35737416622121) (lf 1810525) (lf 1148555359906676926) (lf 15033172020))) (node (node (node (lf 11543904397) (lf 16644833376) (lf 11543904397) (lf 11543904397)) (lf 35738356211743) (lf 108202919607636519910162470) (lf 3227973)) (node (lf 35736342749201) (lf 98530627489893313900199942) (lf 9298226494919463764140) (lf 3539325)) (node (lf 128104984289445) (lf 44535388905489) (lf 7986798647) (lf 11274616867)) (node (lf 132504104607917) (lf 1826911) (lf 141304224555201) (lf 126456051843126))) (node (node (node (lf 7674638247921714299016) (lf 16107044971) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 140200686117023) (lf 62129454243881) (lf 3424599)) (node (lf 1008911880453079184) (lf 12175328519692063703106) (lf 131407143362735) (lf 9664266256)) (node (lf 1925295) (lf 5839151123) (lf 16980598971) (lf 15436374118)) (node (lf 11363716799950764785700) (lf 123710025162911) (lf 3416479) (lf 131954281152576))) (node (node (lf 100615985488007) (lf 11806208975238779502624) (lf 1117024664621465828) (lf 3539301)) (node (lf 88255274378863047984037892) (lf 7315496973) (lf 9445818464107209818288) (lf 12885426204)) (node (lf 15906349229) (lf 122060220809366) (lf 1153060608667254972) (lf 117659019165736)) (node (lf 94905178124558541550665754) (lf 141302345490653) (lf 3375401) (lf 16107044931))))) (node (node (node (node (node (lf 13020446854) (lf 16913031292) (lf 13020446854) (lf 13020446854)) (lf 12550824091) (lf 141302345474209) (lf 3162411)) (node (lf 10738647176) (lf 141300197630113) (lf 893035) (lf 3506535)) (node (lf 1368103) (lf 15906480325) (lf 958563) (lf 15033171996)) (node (lf 4228243495) (lf 1794139) (lf 14093884496544902529086) (lf 15771959336))) (node (node (node (lf 40133315338245) (lf 14362173526) (lf 40133315338245) (lf 40133315338245)) (lf 68723570810909) (lf 128108474425541) (lf 3522871)) (node (lf 105014166282395) (lf 55530505183301) (lf 110016382146554406048989228) (lf 3539315)) (node (lf 8486322024707362447522) (lf 14966972615) (lf 1859795) (lf 10603790366)) (node (lf 62126769446957) (lf 53332555702301) (lf 141304358969585) (lf 16107044916))) (node (node (node (lf 87420906365063) (lf 15772450916) (lf 87420906365063) (lf 87420906365063)) (lf 34638576148511) (lf 128108608413863) (lf 3408201)) (node (lf 53330676293649) (lf 963883583311200390) (lf 69826572574799) (lf 3473791)) (node (lf 1044928033423917192) (lf 62128917192721) (lf 2040040) (lf 12885426211)) (node (lf 8855301943827497320616) (lf 69825498701903) (lf 9482770506747171700928) (lf 138550679928886))) (node (node (node (lf 1237015) (lf 16913358972) (lf 1237015) (lf 1237015)) (lf 140200551833775) (lf 62129453998121) (lf 3375457)) (node (lf 1351843) (lf 1695939) (lf 62129856946225) (lf 15771762704)) (node (lf 3288703013) (lf 1728709) (lf 68726792364093) (lf 2031779)) (node (lf 1499191) (lf 122610245099679) (lf 3457297) (lf 1597512)))) (node (node (node (node (lf 4765048839) (lf 15033172040) (lf 4765048839) (lf 4765048839)) (lf 35738222026781) (lf 1153045214564941984) (lf 3326251)) (node (lf 50029859676187) (lf 1153027620231053472) (lf 1941739) (lf 3342701)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 974931) (lf 1925148)) (node (lf 12819243183) (lf 14967087323) (lf 141304358887647) (lf 139649252048936))) (node (node (node (lf 11342520455) (lf 138552827412566) (lf 11342520455) (lf 11342520455)) (lf 105565801365676) (lf 1062977070778040484) (lf 3375425)) (node (lf 8191210140627843104918) (lf 125358017388738) (lf 132507057823917) (lf 3219847)) (node (lf 26940786663461) (lf 16040714383) (lf 8389566565) (lf 126454441230366)) (node (lf 62126769446929) (lf 139103322218715) (lf 141304358904001) (lf 105565330604086))) (node (node (node (lf 783713206245908614) (lf 139653278580836) (lf 783713206245908614) (lf 783713206245908614)) (lf 69823216672799) (lf 1044962122311188646) (lf 3195211)) (node (lf 15100813471) (lf 4899528773) (lf 110620845065368920025317422) (lf 10939924496)) (node (lf 10994736881380318609442) (lf 123709085556881) (lf 8389615707) (lf 1335368)) (node (lf 3959857203) (lf 69825364418639) (lf 3162371) (lf 12885491776))) (node (node (node (lf 47832446984199) (lf 138554572243056) (lf 47832446984199) (lf 47832446984199)) (lf 9371810785588751483038) (lf 136905372803303) (lf 3514795)) (node (lf 1351717) (lf 1925339) (lf 13577312605488242360368) (lf 139647641436176)) (node (lf 7315365933) (lf 6376054807) (lf 14020088513050138345532) (lf 17046986878)) (node (lf 105015642841255) (lf 9371954918371161129118) (lf 3522845) (lf 15033983072)))) (node (node (node (node (lf 13355786375) (lf 1925192) (lf 13355786375) (lf 13355786375)) (lf 35738221977645) (lf 6913040483) (lf 3473717)) (node (lf 14631256219) (lf 581699) (lf 1941613) (lf 3408241)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 1007667) (lf 17046683676)) (node (lf 16040583343) (lf 14967070875) (lf 1153061709118554302) (lf 1597492))) (node (node (node (lf 24740957921293) (lf 15033262176) (lf 24740957921293) (lf 24740957921293)) (lf 35738356244511) (lf 1892455) (lf 3506497)) (node (lf 18144022470673) (lf 56629748359175) (lf 139104127393965) (lf 3441021)) (node (lf 10920940892388331913224) (lf 62127843434569) (lf 8523800663) (lf 16644292638)) (node (lf 97318390276241) (lf 139103322218701) (lf 141304224751809) (lf 117659958689846))) (node (node (node (lf 82209907429036952849055752) (lf 16644882534) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106115691372703) (lf 57731273498697) (lf 3457359)) (node (lf 15100813457) (lf 4899512329) (lf 140203907735727) (lf 105562780467216)) (node (lf 1925293) (lf 1080978823360118928) (lf 8255135803) (lf 15301640227)) (node (lf 102266796662946) (lf 123710025195679) (lf 3293443) (lf 126456722931776))) (node (node (node (lf 12282159239) (lf 139654889193596) (lf 12282159239) (lf 12282159239)) (lf 11806208975238779502624) (lf 132506789388457) (lf 3391845)) (node (lf 55528088969221) (lf 7315529805) (lf 141303419314353) (lf 11274616860)) (node (lf 11611185293) (lf 103367511432038389123694614) (lf 1153060609606910140) (lf 11274838056)) (node (lf 104465886920854) (lf 6510321697) (lf 3309861) (lf 15436636262)))) (node (node (node (node (lf 13355901063) (lf 17046683720) (lf 13355901063) (lf 13355901063)) (lf 68723839311917) (lf 1876069) (lf 3408183)) (node (lf 10478164998020239958028) (lf 1630403) (lf 68727060930637) (lf 3539313)) (node (lf 127005875314855) (lf 14027448519) (lf 111830139851395718072385586) (lf 100066161770526)) (node (lf 62125695688745) (lf 68725987057755) (lf 141304359002361) (lf 15301640244))) (node (node (node (lf 13691617421) (lf 138553498501216) (lf 13691617421) (lf 13691617421)) (lf 69823350956087) (lf 108203214755541699262988326) (lf 3293509)) (node (lf 53330676293663) (lf 127008023109831) (lf 1957999) (lf 3359103)) (node (lf 128104447385737) (lf 62128917192781) (lf 7986667575) (lf 11275624488)) (node (lf 106114751733905) (lf 69825498701915) (lf 141303956250849) (lf 12214689846))) (node (node (node (lf 7674638256168252850316) (lf 16108052592) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105015911309471) (lf 57731273269289) (lf 3490135)) (node (lf 303139) (lf 1695949) (lf 8855513644349823500462) (lf 117657408552976)) (node (lf 1532067) (lf 6107586579) (lf 17114816731) (lf 1925283)) (node (lf 1387172460931489842) (lf 140202833862863) (lf 3449251) (lf 16644571200))) (node (node (lf 118208171532423) (lf 1441187619047604256) (lf 1080992019110461608) (lf 3359079)) (node (lf 125905692598437) (lf 14027432133) (lf 9445818464106941382832) (lf 548892)) (node (lf 15906218125) (lf 118211594469526) (lf 2089087) (lf 123156577386536)) (node (lf 12819341499) (lf 141302345490641) (lf 3408169) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21e605c823d04f5 0x93c43dc54d0b11 0x96c0b1487d8a72 0x16c420a425384a6) (w 0x19de35a867684b7 0xfa41bd487f8d2e 0x196e360865a9103 0x21f2441c6c10c39)) (q (w 0x1ad435948858796 0x7a2444c669110f 0x3f40a7824d0212 0x17442ea85f30c16) (w 0x14e400085cf0ba6 0x174626085868b9f 0xaba2eac5230b29 0x156c2ba83690956))) (q (q (w 0x145c0f545f386c6 0x1894446c5891117 0x197c2ef85e10d8a 0x6a43c545df8cba) (w 0x223e015802f0dd6 0x1b4448c1cd03d5 0x22562ac85749127 0x1afa44bc07506f9)) (q (w 0x226e35888998d82 0x14dc1e8856d0b12 0x1c4003489d8a9a 0x22864438696913f) (w 0x25a451c4e90ad2 0x167c44a48a583aa 0x16dc2da87d2914f 0x20fc2e187e09153)))) (q (q (q (w 0x33c04348ab9152 0x22be0668086915b 0x17aa458c4170871 0x1ad431845eb8d6a) (w 0x16ac2cf87e09167 0x21dc2db87e2916b 0x1abc32748b5916a 0x364066872a8c9f)) (q (w 0x15e245cc087116f 0x1a8428f48bb8ab2 0x16c420746a18bca 0x22fe2cf8540917b) (w 0xdf230ac6ab0c29 0x1c743d6836107da 0x22e43e948c18f36 0x36406787209173))) (q (q (w 0x1f7a45cc0871172 0x22d443988750b4a 0x230e4418610916b 0x7ca462c26903ed) (w 0x11e43ea48c784d2 0x10b2464c7750fbe 0x19bc33648cb8956 0x233645986128cdb)) (q (w 0x23460ed88cf84ee 0x1b24469c66d07f1 0x235e1ee837c91ab 0x15da46cc6b50cd1) (w 0x8fc2c448db8ab2 0x237e360862e91bb 0x1ac2470c5a31175 0x220c31748e38d82))))) (q (q (q (q (w 0x18cc30a81e491cb 0x234646882770a16 0x76a473c61d03d1 0x142c0ed48e9839a) (w 0x1b0434a41db83ca 0x17b2475c67f03cb 0x21fc27845e18bc2 0x183433286528bdb)) (q (w 0x183a476c14f05ba 0x7da307c14f0bb6 0x146c21248ef823a 0x23ce29b887491e3) (w 0x58a44bc3ed112d 0x1ad430948f582e2 0x1d9c401800691ef 0x98613081629007))) (q (q (w 0x9fc46fc8df0d7d 0x23ee466828091f3 0xe0247ec4970af9 0x1b0433f48ff87ba) (w 0x1622481c6751203 0x14ac0fa49058aa6 0x240e481843e920f 0x102a484c55b0735)) (q (w 0x18340a7490b876e 0x33c1f184128c1b 0x7960f286be921b 0x237c2e846bf8b0e) (w 0x1c94003490f8a6a 0x1d403c87258e32 0x1fac44f87289223 0x1d1244fc9110ea2)))) (q (q (q (w 0x244e07480eb03ea 0x202c3e48077000d 0x245e472827a922b 0x1ada30ac6150d6d) (w 0x18542b649198d56 0x76a48dc1db0c2b 0x247607a81ab11f6 0x1f4248fc3a90ad9)) (q (w 0x89c10c882f0b6e 0x248e46681de9243 0x13c2061c0c307f1 0xd841be49258d2e) (w 0x24a644186b0924f 0x1ac413d83f70ad9 0x7a430e86c10c5e 0xfde2a6823f0a72))) (q (q (w 0x14e42b6892903d1 0x7a230ec54d047e 0x245c0f44929847e 0x1aca495c539047e) (w 0x24b613d88b39166 0x24be30986b50bfd 0x6ac23181dd0262 0x1aac319493181ea)) (q (w 0x14c41fb49338c02 0x111c2a343f78436 0x24de4918280926b 0x89c1d4861503b9) (w 0x193c34846158a62 0x1972327c4cf05ba 0x91413f465d8d56 0x1aac3244691817e)))))) (q (q (q (q (q (w 0x24e62ac85948c93 0x188636286ab0c41 0x174a49dc58903d2 0x174e000860b0d52) (w 0x10b421881790975 0x18063558600927b 0x24fe2ee86b30ad9 0x108a4a0c1cd03b9)) (q (w 0x7340f449438a26 0x9b24a3c539128b 0x252605880ad040a 0x197a2ecc5db0bb1) (w 0x7540b145db8cde 0x251e11f89468cbf 0x24ea4a5c54d0ad9 0x153429c83cb049e))) (q (q (w 0x77c46c8612929b 0x1eec24c87c291b3 0x2546496856c929f 0x77c4a9c8cd04f5) (w 0x13fc0b984f892ab 0x224e29f889292af 0x15aa2b0c56102c5 0x86c29882811166)) (q (w 0x192e337864a92b3 0x25624adc4e70ad5 0x24aa4aec1ab0932 0x1794473495f839a) (w 0x204424c88188bcb 0x48432f81f291cf 0x178c302412181d2 0x189e2f186268c0b)))) (q (q (q (w 0x53a30dc5e30c35 0x182c0a745d38ba6 0x197e28d81e88c17 0x21224b0c5130841) (w 0x194416e496388ca 0x259645985728ca3 0x19ac34dc69d0d35 0x167c2d3886e92cf)) (q (w 0x21dc2d9887092d3 0x178c34f496992d2 0x24a22f1c63909e2 0xd1c36e49298a72) (w 0x12d4217496b8682 0x25be28b858892db 0x180a4b8c6310501 0x12542b046038d3a))) (q (q (w 0x25ce2ac85968ac3 0x25424bac3410f31 0x1534495823f0a16 0x25e6134859c92ef) (w 0xb1a48bc9171289 0x145c2b642c7853e 0x1acc4bec1df12f7 0x25522eec5dd0c26)) (q (w 0x18644be46138466 0x2512359c5310d76 0x254c0ee497d847a 0x25fe24c856892a7) (w 0x260610482070a59 0x15aa4c1c1cd1299 0x9f24c2c4a1044a 0x6a41404987835e))))) (q (q (q (q (w 0x262e11386fc9313 0x26362c281e509d5 0x9ea4c7c8c303bd 0x9142c44991816a) (w 0x1cc0f9499387a2 0x265e28d8422932b 0x1afc275499983c2 0x266e26085848d7f)) (q (w 0x2676046808f11d9 0x16144cfc1e509dd 0x268e35586c49343 0x150a4d2c5c30a89) (w 0x9ba4d3c46f0b7e 0x113a4d4c15102aa 0x26b623589ab8836 0x15ac48cc9190cf1))) (q (q (w 0x26c61ec837a935f 0x16624d9c36106fd 0x238c33f49b587c6 0x105c24c843b0ad6) (w 0x170c2a448e38a5e 0x7c01081f4936f 0x26ee19484e09373 0x26f626584cd11d9)) (q (w 0x1a0c27586ab0d31 0x6460c881288d33 0x26fe295890703e6 0x92412683cd11d9) (w 0x161418a82f70942 0x1b1427784eb0b0e 0x1a0c36086ab0d2a 0x153408784410cfe)))) (q (q (q (w 0x10ea18ac4c10a6a 0x21a33fc4990d32 0x26e40c84699802a 0x1ec1bf81f503e6) (w 0x153426088e28323 0x105c260867e91c7 0x27061e8887c8cff 0x10e24e1c87f09d5)) (q (w 0x1aac33c49c58a26 0x268e4d186828cf3 0x1a124d0c54d1341 0xd2420946858d3a) (w 0x27261ee8412938f 0x6444e5c07b1225 0xd241ec84128323 0x273e24c856a939b))) (q (q (w 0x27461bf844703e9 0x1a7433d49d380f6 0x275623585468cf7 0x58a4ebc46f0a91) (w 0xa441288255037a 0x9440b141bd851a 0x276e1da857c93b3 0x23d234cc01d0d31)) (q (w 0x228427848f5831e 0x14842cb49dd8ad2 0xc36186803e93bf 0x26722ecc5d90001) (w 0x2dc04d809f006e 0x2de2a689dc806f 0xa324eec1730865 0x7d24f0c20b0466))))))) (q (q (q (q (q (q (w 0x1b439a49e38246 0x99c13049e58f86 0x9f446f858c84c3 0x105c21d49e78982) (w 0x27ae1ed837c93d3 0x176e36485db06ed 0x7da4f6c1ab13cd 0x27c608389ef8466)) (q (w 0x21a4f9c4c109d5 0x6a437449f58806 0x18ec31c49f78356 0x27e6365827d0c73) (w 0x10fa4fdc34509e1 0x27f629d82b5082e 0x272a341c6ab0d05 0x8ac0b146ab83ce))) (q (q (w 0x106c225422b845a 0x1b5c0d687dc93ff 0x15344fc89929403 0x161a501c537048a) (w 0x15344c94a058a9a 0x166426b85609327 0x91447c44d78b36 0x1cc46348f99326)) (q (w 0x28261e8887a940f 0x75a093c0e9024d 0x12542b14a0b81d6 0x138e24884e28ac7) (w 0xb1226fc49109bd 0xa7c16442c5853e 0x1076151841c8593 0x492157c29d055d)))) (q (q (q (w 0x3a4095412581d2 0x4a607481288257 0x1382165c29f0595 0x123c25c44e18922) (w 0x12ee24784ba8973 0x40225ec48f0979 0x39c081410181ce 0x41607381048207)) (q (w 0x23d20ebc20703ad 0x12444dd420781ce 0x12a624384a891eb 0x45a253c487094d) (w 0x38408c411781c2 0xaf614b82bc8233 0x133a155c2950555 0x122c20c44cf8912))) (q (q (w 0x3f606f80fc8833 0x27f248ac76f1229 0x14d42e849bb88ae 0x237629c88dc93fb) (w 0x28224c9c5371325 0x14e42ef4a098a6e 0x19fe22a867e8bbf 0x17ca471c45511c5)) (q (w 0x14e449d45f385da 0x27b629a89ec9277 0x23e24f3c53513cd 0x12244de48f98a6e) (w 0x6460f38190937b 0x173a18ac45d0629 0x175c00045cf81be 0x1962f480648003))))) (q (q (q (q (w 0x53a2ebc607029d 0x18a40fe414f8c12 0x181e31581fc8bd3 0xb720fec62d03f9) (w 0x195416e46098ca6 0x18a632c831c85bb 0xe3218ec6570639 0x198c1c6462b8cc2)) (q (w 0x10663398418871b 0x147a316c6a30a3d 0x1a9428f46538d4e 0x17a636085e88a3f) (w 0x181a315c6c10c55 0x1ad41c646078d6a 0x18b635a862c871b 0xc722f3c69d0bcd))) (q (q (w 0x19bc032431d8d3a 0x18a6337862880cb 0x7f22f7c63b0bdd 0x1ab42fc41fd8c76) (w 0x175e35685d68bf3 0x17d20a7c6af029d 0x1aa42fd45f58d52 0x18ee354863c8bf7)) (q (w 0x190a31ec6650c7d 0x1994000463f8cca 0x182633286088003 0x1a321c7fb000d) (w 0xa8400342e785ce 0xa7614e80068543 0x1a149c293000d 0xa8c003429f853e)))) (q (q (q (w 0xb8617080068547 0x1a176c2ed000d 0x1fcc00346558ef2 0x19663f380068caf) (w 0x1a330c7cd000d 0x202c0034663900e 0x19be3ff80068ccb 0x1a339c7eb000d)) (q (w 0x1fdc003469d8f66 0x1a963f780068d47 0x1a353c797000d 0x1c0400346a98db6) (w 0x1ab63a682f0800f 0x1ab2002c00505e1 0x1d7c32142f18ebe 0x1076076841c8c87))) (q (q (w 0xa4a0ebc0eb03ad 0x3b415142938e96 0x106607284188547 0x195a32ac73f0ca9) (w 0x1d3c32c46578eb2 0x19863a486608cb3 0x1992331c76b0cc5 0x1d8c33746658ede)) (q (w 0x19ce3a886728cdf 0x1a8a34ec7450d39 0x1d5435246a38eba 0x1a9e3a186a68d4b) (w 0x1a354c6cf0d51 0x4840fb40078dea 0x19fe29a867e8243 0x17ca356c53511c5)))))) (q (q (q (q (q (w 0x14cc49845f385c6 0x1ad607a89988d5f 0x8f444988e504ed 0x3d447881dc8d83) (w 0x86410d87148d9f 0x7440e785d28db7 0x76c0ef80f30e03 0x23dc33b86ce8e8b)) (q (w 0x1440146cf8a66 0x19dc211474990c6 0x257414085130c62 0x118c29980f50932) (w 0x1de603b829c8e9b 0x7723cbc0771005 0x1adc30d8679132e 0x12642b587b38d7a))) (q (q (w 0x1f3629880f508c6 0x1f9e11e806d03d5 0x113a3f5c52f139d 0x189c0f547ef823e) (w 0x73412789c10d96 0x5f42bc47f380da 0x4123fdc4b90fef 0x9840f947ff82e2)) (q (w 0x6bc24c89fa900f 0x1e6415a87a09017 0x1e9c26087a091c7 0x91411e87c891e3) (w 0x86c11086f89263 0x241c08e82a092bb 0x1fee3fd8574932f 0xf7c4ccc3490815)))) (q (q (q (w 0x1c9c11e87b4939f 0xda418387fa941b 0xed444a8559141f 0x1b0610c86c09423) (w 0x263e0e6898f1125 0x1dc3534a13847a 0x185c33d8422942b 0x118c3e681dd0a26)) (q (w 0x285e24c80f50a66 0xa340d981bb13b1 0x86c3a6428d8522 0x145c50b474d8356) (w 0x19c1bf47cd8f9a 0x108c289856893b3 0x285e2978677110e 0x174e08581110ba5))) (q (q (w 0x58a50cc5590b31 0x10ea0ddc1bb0366 0x286e20b84c1021e 0xb7250ec3bf1209) (w 0x27a250fc339067e 0x6ac1404a21821e 0x121c24484ea9447 0x38406f8130944b)) (q (w 0x182434684a8944f 0x28ae0e981ea9453 0x1d22516c25703e5 0x97450c4a2f87ca) (w 0xfa518c5a507da 0x43c21f4a338612 0x93c1e5858c946b 0xef4033888c946f))))) (q (q (q (q (w 0x28e629c837b06fe 0x15e250dc5391435 0xf9c3a4430b8616 0x143304a3b87d6) (w 0x43608681ec947b 0x28fe43580050cc9 0x105c520c4c10871 0x92e12585889487)) (q (w 0x37c07284230ead 0x189c44c888c948b 0x1082446c6710cce 0xa6c3f888050932) (w 0x15ac4324a47852a 0x1faa524c487091a 0xfac1c04a4b8a9a 0x8542a8856c949b))) (q (q (w 0x293e03f8802842b 0x161a528c0831005 0xdfa0c1c183030a 0x17643204a538102) (w 0x168449c46418556 0x295e040892694ab 0x27a252cc48b0845 0x1ce20c2c1850302)) (q (w 0x7a252dc87707da 0x134427f4a5d8466 0x1a2c2fc811894bf 0x29662438a588bf3) (w 0x9ea4b0c9610ad5 0x195a11bc211046e 0x48c0fc4a61800a 0x2996119858894c7)))) (q (q (q (w 0xe02533c08103f1 0x1f6c51e4a69877a 0x29a61588a68947b 0x24e2535c5550b0d) (w 0x1a342534a6d89aa 0x1a4c2674a6f8c12 0x20a40028672899f 0x2946528837c8d27)) (q (w 0x162a538c63904f5 0x237c2c5c58d0a1a 0x268c2c5458d84fe 0x293c51d838094e7) (w 0x7ac28b88dc94eb 0x288253bc8831132 0x148c1b44a798a7a 0x29f61dc874894f7))) (q (q (w 0x108253fc8990b11 0xc6421f49199232 0x14f420b84591442 0xac41c04319821e) (w 0x24b6496894a9443 0x2a0639c83cb10ed 0x14b2541c46f0a8d 0x169c2a245938b26)) (q (w 0x2a1e3138688950b 0x25461d4822112a1 0x9da2f2c5e50bf9 0x14e42c34a899266) (w 0x276615889d89517 0x2a3640f83ed0e4d 0x1502547c5a713ad 0xfb43914a918b4e)))))))) (q (q (q (q (q (q (q (w 0x167c46d4a939012 0x258e233896291b7 0xd5254ac59f1431 0x17042a24355863e) (w 0x2a66161837e952f 0x14f451a4a9b80fe 0x217c002866e953b 0x18bc44181ea953f)) (q (w 0x29de29c8a769543 0x259e278896707f1 0xa02446c5391119 0x259610f84a112ca) (w 0x49253bc23f14ed 0x2a8e227844b032a 0x26fa552c4930839 0xde60f383791226))) (q (q (w 0x236a489c19709bd 0x243c13f430b8616 0x15342c248db8a9a 0x12c41dc8894921f) (w 0x2a9e2e48544937f 0x2aa61e582450b19 0x1082555c5b70a89 0x128e29782a70946)) (q (w 0x7a2556c00f0579 0x8ee29e823b0226 0xc4e18b83130871 0x113218bc2ff0e91) (w 0x15aa557c44b126a 0xca41644ab18436 0x15344514445888a 0x15344c64ab38982)))) (q (q (q (w 0x15124c6c5350982 0x16a42a24ab58b6a 0x12642a686be956f 0x2ae62dc85748d7f) (w 0x15d255dc0150ca9 0xef446e4abd8956 0x2b0600b82c8957f 0x151246bc07511ad)) (q (w 0x23542c54ac38b56 0x2b1e44483f8958b 0x86c24c89190ae5 0x13d41aa49198a66) (w 0xb8c01f818f00ba 0xfbc4d480dd04de 0x7540fb85910152 0x26e416080210036))) (q (q (w 0x63e1b0837f06fa 0x1b0a1aac07b06f9 0x21ec27ac54d127e 0x151249fc3a9044e) (w 0x241c1bf4ac98b66 0x2aec0434acb80f6 0x2b3619382c89577 0x21a567c37f06fa)) (q (w 0x2b4601580cb00e2 0x2b4e26182b30871 0x21a56ac4c10b15 0x106c2174ad780f2) (w 0x150e23a854295b3 0x106c2164adb8b4e 0x14dc43d4add88d6 0x2b862d9854295bf))))) (q (q (q (q (w 0x2aba571c01d0251 0x266a572c46b0836 0x794274499b8a6a 0xda20f2c4c11336) (w 0x268c2c34ae786c2 0x2bae04189b295d3 0x2bb620b84550845 0x1f32577c23f1011)) (q (w 0x170c2074af18436 0xb2257ac0d915e7 0x2bbc3e54af788e6 0x2bbe2078af30b52) (w 0x177e1e885df06ed 0x1ac413c895b0b0d 0x18b435086310d86 0xa6c14c81cd0436))) (q (q (w 0x2b924adc23f0a9a 0xf442ed4af3897e 0xa6414b806d1326 0x33c20745db8a7e) (w 0x2bee268859495f3 0x177a57ec361112d 0x177e0368299052e 0x2bfe26a83df0b35)) (q (w 0x104c192c3250161 0x2c0e0bc81009603 0x28d614d82971469 0x12d42ac822d0aed) (w 0x2c1630d81de845b 0x1fa4583c3850fc9 0x2c2e30d867c9613 0x2c361be832706fd)))) (q (q (q (w 0x4da587cb070fd9 0xafc4404b118bfe 0x2c561f4837c9627 0x28d629e845f1469) (w 0x1662550caa104f5 0x2372104c209040a 0xd8446b4b178a9a 0x2c6e22d87e49633)) (q (w 0x150258ec4530a8d 0x268c21c4b1f8b52 0xa5c26089fd1643 0x14bc5234b238536) (w 0x1fd44ea8b258fe2 0x2c9e402854d1646 0xa5c2608b211335 0x1512590c54d0536))) (q (q (w 0x11ac2a04b298b7e 0xccc1ce840c9657 0x9fc2788569016a 0x19ec31c86970d72) (w 0x1264523867d0cee 0x2cb640287f10a5e 0xdf2597c36106f5 0x262598c37b003e)) (q (w 0x2cc44c0839707da 0x2c843fe409986c2 0x2845528a9308ea 0x1fd404b80951302) (w 0xdfc1de83970586 0x201403c83611662 0x2602549c4530526 0xda404b82ad083a)))))) (q (q (q (q (q (w 0xb0c16080050772 0x2cc41cb807906fe 0x1fe41498a9306c2 0xb061608380883b) (w 0x2fc13f4a9380fe 0xd845984b33847a 0x2cde22e8b22966b 0x130411f8a730871)) (q (w 0x167c3fe87cb1012 0x2c8a59cc5b30b6e 0xa5c59c4b3b847e 0x10742a34b398536) (w 0x2cf603c837e883b 0x10ba59fc2c30a4e 0x741bf4b418956 0x202459f80989687))) (q (q (w 0x107429e85390fea 0x25a04cc2930f62 0x103a20ec5a90412 0xe641c98599014e) (w 0x82404985a9083a 0xf8c04a40a78b52 0x13a204ac0a7072e 0x2492053c42110fe)) (q (w 0x1f9433b81ab0682 0x114c23984210eee 0x14bc24c829b052a 0x25458742098fe2) (w 0x256a04ac0990fd2 0x2afc59643938a62 0x1ddc33a81ab1132 0x27542298473164e)))) (q (q (q (w 0x1f2c2a6823f0a8e 0x16fc2e188050ffa 0x14fc58387ed0b6a 0x1ec404a85451012) (w 0x2cea04ac0990fd2 0x1ff43e5854d08b6 0x16fc2e18809100a 0x15141ccc5a90b6a)) (q (w 0x10763f6853f0fea 0x1fa243fc47b0a81 0xf44590441d883a 0x16544898598924b) (w 0x1a2431389289227 0x130459b84430a2e 0x8fc087829b052e 0x26420e87e48887))) (q (q (w 0x2c2204ac0950f62 0x2c5a04ac0950132 0x170440487cb0786 0x14c40ef40998b4e) (w 0xbc0a4441d839a 0x2afe2918b3092b7 0x1bfc43c88e50fcd 0x77a584c0cf0e46)) (q (w 0x2544004b21839a 0x1fe40028292812b 0xb0259dc349166f 0xf6459b42c180f2) (w 0x157c1cd4b3f87a6 0xc8c2cd4b4587aa 0xf5c59b4b478642 0x148c2ba4b4987c2))))) (q (q (q (q (w 0x2d2e17f830306d2 0x2d2c59b83631211 0x19dc2298b269213 0x9f43188b278a8e) (w 0x8fc29c81af0442 0x20143fe86d90dfe 0x2d406b87cb1012 0x2bd42d485b50b7e)) (q (w 0x104a5a6c40b081a 0xecc5a64b4f81b2 0x2d4606783f0969b 0x201458b8b270d85) (w 0x16fc3fe8539077a 0x15142e187cb047e 0x16d455b8809169a 0x14e41c94b278a8a))) (q (q (w 0x202440287fd0f96 0x16a42da85bf0b86 0x1ec459388008727 0x1f9451a87f4964f) (w 0x8fc0f54b4d88de 0xd142774b53839a 0x15144004b55835e 0x176c5a4872296af)) (q (w 0x2c8a2edcb3f0fd2 0x20142a687fd163a 0x1ddc0d58b2c9693 0x2d66229846b08e6) (w 0x151a5adc3ad0735 0x176c5a487f516b2 0x1f2c29c854d047e 0x170c40488050ffa)))) (q (q (q (w 0x2d5c2d485b50b7e 0x176e40087b1164e 0x103a593c3651661 0x7341c9821b1612) (w 0xeb457a87cb0f2a 0x1ec459387e90a7e 0x1fd21c9c2931002 0x4d451a810708a2)) (q (w 0x193432286051202 0x119c0d6802905b6 0xc7c3fe87e50db2 0x2cdc59d834b0646) (w 0x1ec414a82970726 0x2c921c9c5db0666 0x28d408387f5135a 0x181433b8901026a))) (q (q (w 0xb6c32686470c8a 0x1b6423381ad0052 0xd2c18f87fd0fca 0xa5414b8b371676) (w 0x2d6a323c5650666 0x2541c985210a4e 0x1ec440085db0c8e 0x114429087fa8727)) (q (w 0x28d408387f5135a 0x19143028901026a 0x6b401482db0c9a 0xc7c3fe87e50db2) (w 0x2cdc59d834b0646 0x16d41998295052e 0x191417489088c8b 0x1ec42a08453076a))))))) (q (q (q (q (q (q (w 0x20142da85db012a 0x177a04ac8010726 0xf5c4048723049e 0x1fa459b853f07aa) (w 0x1ec404a8b3f0642 0xffc2a240958bb6 0x177e2df887e8727 0x11cc2a346459002)) (q (w 0x14e45a487f50c8f 0x1014204880915de 0x19145ab85a90b6a 0x176c40087b10726) (w 0x2d2a04ac0950eee 0x2c9440243938602 0x1fc42308b2c880b 0x6bc1cc87f515ba))) (q (q (w 0x1f2c57785390a9a 0x10241ff8809100a 0x2d5c2d485b50b86 0xd3c3f287fd0db2) (w 0xc0417f834d0606 0x20043d885db012a 0x13ba1cccb0f012b 0x86c0ee43ff8356)) (q (w 0x110e29c84428813 0x226451c82c30525 0x31413d862f1106 0x2543f686ff0432) (w 0x8fc1cc87e906c2 0x16dc3e5859f1012 0x7aa2edc7b10a8a 0xef4313837d00ce)))) (q (q (q (w 0x11545218b390d12 0x8fc29c8361052e 0x16dc3e5859f1012 0x193623c85468c8b) (w 0x110c3bb86450fe2 0x1f2c40485db0fea 0x7342a285b70b3e 0x110e1cc87e90f62)) (q (w 0x28d42a384790eed 0x8f413d862f1202 0x1f9457e8723017e 0x1ec41cc87e90fda) (w 0x9cc2e488050436 0x151427280950886 0x1084582867c8733 0xe643f8849908aa))) (q (q (w 0x73414d82950436 0x110c40285310f62 0x1a1458d84388733 0x20242a684c10a3e) (w 0x14f41cc87cb0b56 0x151414d8299052e 0x201429887b1039a 0x114c52343998886)) (q (w 0x1a8433a854713aa 0x16ac40485390a9a 0x15143d8829b0532 0x27541044299900a) (w 0x1fd414c87cb0a8e 0x110c40285310732 0x1ec40e680950fda 0x2a5c3fe42098f2a))))) (q (q (q (q (w 0x1d449342998412 0xef439187e90733 0x202458b88850132 0x15142d985a7100a) (w 0x1ddc5a686850d8e 0x2543f687b108f6 0xa643e582090ffa 0xe143f640958a8e)) (q (w 0x82626c84fa8133 0x9ea14cc12d0901 0x2544004443818a 0x1366164837a812b) (w 0x249a1b2c36506f9 0x2c0c216451f80f6 0x191629385db8862 0x2c3a3d8c5471001))) (q (q (w 0x6ac13e4909956a 0xa1411386390f96 0x21c4028689016a 0x8cc29d8909087e) (w 0x7cc3f48107002a 0xa5c2958361120e 0x28d604a80770536 0x2663f284070131)) (q (w 0xd1416d864b0d65 0x21c012802b0db2 0x1f9414a82970132 0x2661ce809500ee) (w 0x21c0fb8285031d 0x5c01083fd052b 0x1b6603b8aeb166a 0x242440282270131)))) (q (q (q (w 0x28d41b486d90fd2 0x114c14987950dfe 0x1fd43bb80950a8a 0x11d423c89d50ffa) (w 0x10fa04cc8010f62 0x167c2a247b1820e 0x28d612c81f69213 0xd841b486d90525)) (q (w 0x200404a85450a8e 0x1e5236ccb070fd2 0x19ec35c87eb0436 0x1ff43e5854d080a) (w 0x16fc2e184531012 0x1fc42a28547156e 0x2ad44028099080b 0x27aa04cc6d90fda))) (q (q (w 0x14ac0f946d986c2 0x26604c88008f97 0x22523f8c3b506d1 0x7d24f5c3b50b46) (w 0x5c5654a39823e 0xb8c1f74a47802a 0x291c010829495bb 0xdfc2a385450526)) (q (w 0x254400807b06c2 0x1fb43f283850fd2 0x21c00b8292852b 0xd841be837f0806) (w 0x1ec14a88010a8a 0x1d2c3bc4aef812a 0x201204cc0950132 0x200414a8ab5080a)))))) (q (q (q (q (q (w 0x7dc00a8292880b 0x2c8c3918233115a 0x10144ea87f5124a 0x1ff429b854d0132) (w 0x2adc2df84531012 0x2bbc3f485450a8e 0x200414a8ab5100a 0x11ec2a34099812a)) (q (w 0x291c0c780868527 0xa5605a8086831f 0x2902202c3df14d9 0x462391c29b052e) (w 0xb0c15041198bf6 0x151a3a5c38106fa 0x934476477988ea 0x106c3f747f58492))) (q (q (w 0x249622d8ad28ffb 0x58a102c205012d 0x15e42ba817d03fe 0x1c0638081de9483) (w 0x247a102c2050159 0xe0248fc54d044e 0x11b43fe4a6d80f6 0x1bc08680fc8ffb)) (q (w 0x183430580010bea 0x66419784de8beb 0x37c071840895a7 0x225c56882a08813) (w 0x2bd6317827895df 0xdfa204c5310811 0x274c0c84b0380f6 0x274e260843a8323)))) (q (q (q (w 0x182583c0b904f5 0x21a584c35301ae 0x6ac5134b0f948e 0x188c342843a9637) (w 0x2c961da85749647 0x10ea58dcb1b0e79 0x18842c34a7394e6 0x2a4623d8a90964f)) (q (w 0x1612596c0d9051d 0x291259bc54d0786 0x1bca59cc7570932 0x37c07181e3044e) (w 0xb1a59dc7410a62 0x2d262268b3f8652 0x1d5c52284990ec1 0x14c4229847908f6))) (q (q (w 0x10243a04a458e82 0x1d042988b388813 0x1fbe5a487ee9673 0x2aba5a5c8f70811) (w 0x82c47e4b4d89a2 0xc86190841491fb 0x1bca5a6c46f1699 0x1d4c3b6854d0c2a)) (q (w 0x16cc2df85a70ed2 0x15143a080df01c6 0x2d5e2e0887e8ea7 0x10ec344861b03c5) (w 0x14cc26085350432 0x1d5c3ad876d0e8e 0x11e4239859f0b6e 0x37c07180e10a8a))))) (q (q (q (q (w 0x1d4c3b0874101ca 0x76a071c6f308a6 0x289c3abc6030c2e 0x2aac3a381ab0432) (w 0x37c37980e30e7a 0x114c3a987610e82 0x37c204876881bf 0x19ec5228b1a81c7)) (q (w 0x2d2c2ff80e30c2e 0x1da422987530ec2 0x14d44e940e381be 0x19ec59c846b0eb6) (w 0x38430886171202 0x114c3a9876101ca 0x1d1c561876d1676 0x151c06f876901c6))) (q (q (w 0x140419184e281bf 0x186c0f040e189f6 0x35c1a9841281c7 0x10264d1899a81cb) (w 0xa16043828503ed 0x106206fc0df0ec9 0x1694116429b8536 0x10662d689ce845b)) (q (w 0x1c8a27dc3611629 0xec42f946f38a6a 0x1c8e29c8a368be7 0x290a39ec45d1435) (w 0x14fc3f3474188aa 0x1b0605c86c08e8f 0xc2a3a9c4611015 0x14c448f430b8ab2)))) (q (q (q (w 0x1d862d18a108eb7 0x25423b2c4871451 0x2fc5544769818a 0x1ad629986b48edb) (w 0x25923f3c52f12c1 0x116453c480b834e 0x1d0629a8740923f 0x2cda185c59f0615)) (q (w 0x14c449f49518a6e 0x258629a8a72927f 0x105c07a85330849 0x38e0e680e292cb) (w 0x6140c585e50261 0x247c087853d08b2 0x17fc47b81e0830b 0x179607a81cd0a66))) (q (q (w 0x2416882f90555 0x38c33e84250846 0x183431e85e50266 0x43c22c843f0a66) (w 0x7340c284170a7a 0x37c48f848901ea 0x155c1af8652830b 0x194431d82aa86bf)) (q (w 0xd7c32042ab85f2 0xbe40b481850556 0x19f4212842305a2 0x79c04a853301c6) (w 0x4c448f84890632 0x116421f8133001a 0x37c20b853d021e 0x38e183857c801b))))))))) (q (q (q (q (q (q (q (q (w 0x14cc0f08b0b0849 0xb4632f843a8557 0x10e218cc53b10ad 0x155e20b835f856a) (w 0x3922f2c84714c1 0x4740a3463b87b6 0x1e4332463d805e 0x2ce04b80b28c83)) (q (w 0x194603581d303d9 0x194e1e583c51061 0x194c39483c30e75 0x1f1429f882c8ca7) (w 0x273e1278ac48cbf 0xd1c40b81bb0db9 0xd0c40c41bb8682 0x7341fb49d3868e))) (q (q (w 0x1b9c00286a887ef 0xc86190840e9423 0x6060c0818909dd 0xe024dac25d1369) (w 0xe0250dc01d0042 0x162a513c013002e 0x12744764a29933e 0x37c212842305f2)) (q (w 0x154c1e6858485f3 0xf341e788ec946f 0x18e413c4a4381be 0x12d42ba4a458d7a) (w 0x16cc2a044b58ff6 0x267606f899c94c3 0xc5201bc0df006d 0x37c4de431581be)))) (q (q (q (w 0x1d1606f8744937b 0x17622e9c0df0ba5 0x37c00045d981be 0x183606f860c8003) (w 0x182a307c0df0c1d 0x37c2eb460b81be 0x53e06f814e8baf 0x1fd2476c0df11d9)) (q (w 0x37c38047f581be 0x37e06f85f48e03 0x5222fac51112dd 0x4124b7c02f023a) (w 0xa9c2104a739352 0x16cc43f4a7991da 0x17d405f895490ff 0x9141e585890a0a))) (q (q (w 0x2b161c783ee9553 0x10fa58ac3851035 0x11b42264b1b856e 0x255259bc41b023e) (w 0xf2c2fa8aa90a06 0x1df2281c245017e 0x502554c82301ea 0x29c43654b398062)) (q (w 0x2fc122850314e3 0x3f400085f68a07 0x17de018808681fb 0x45e30585fb022d) (w 0x13ba2fdc3411451 0x143524b3b8682 0x146c21d4b4b9072 0x2c9e593894496b3))))) (q (q (q (q (w 0x2d6e08984cd049a 0x782071c30501c5 0x36420a430581ea 0x14ac03d81f296bb) (w 0x5440ad822e96bf 0x2d8e130859c96c3 0x8f40f588e510f1 0x123c24a857696cb)) (q (w 0x2d9e113870e8aef 0x7d25b4c0f5026d 0x15144314b6b80f6 0x190a141c28316db) (w 0x43c4a24b6f80ee 0x17462a685d096e3 0x150a35fc4c10d7d 0x40421745438b82))) (q (q (w 0x2dd62a1886296e7 0x2dde04380790c85 0xd9c5b78a0b0a59 0x3bc0128433010e) (w 0x58424a8131026a 0x217c22e8493091e 0x2dbc0fb4b798f0e 0x41c3c3810f0f82)) (q (w 0x2dd4141819b16f2 0x13ba143c287108e 0x2d2c43584c10376 0x1a7c43185c30b56) (w 0x1d7c0cd82870c0a 0xbbc17582e502c2 0x211c5ba885f08ba 0xd8426c41bb8f0e)))) (q (q (q (w 0x28842204287966a 0x123c241842e9443 0x55c0804b6f8926 0x211c5ba843716de) (w 0x2dd625088ec96df 0x6ee5b781bb0a89 0x123e24a848f1649 0x2d2c592c385102d)) (q (w 0x2dbe17782eb05ca 0x125443185ab0b2d 0x1d025bdc2830922 0x5bc0c24b7d8562) (w 0x7345b881dd0492 0x240444188f70a6a 0x17fc33b84230bfa 0x61622c841701ea))) (q (q (w 0x217a2bbc5b70aed 0x15dc4338499152e 0x2b8c0f945778416 0x15dc0ee81cb03e2) (w 0x19dc21181850f82 0xa0c0ae85ff11ee 0x21ac22c8417086e 0x1e1c07a886316f6)) (q (w 0x1ec0fb45778376 0x4c4083810f0f82 0xa0c0cd80f50aee 0x1a4c3c381bb08b2) (w 0x14cc17282eb05de 0x2632141c1bb0f4a 0x217c5a584990786 0xbac17285c10b86)))))) (q (q (q (q (q (w 0x2aac2a2886705de 0x21ac22c819b10c6 0x6ec3c3828316f6 0xa0e22d88168377) (w 0x15de4338aab10c5 0xb740b581fb0c1d 0x128c21187eb124a 0x19dc44389010712)) (q (w 0x1a5c34a8ab3030e 0x14bc33f86bf0932 0x17944d084ef082e 0x205c2298479068a) (w 0xbbc17582e50a92 0x130429a87f9090a 0x28440cd88630a9a 0xb9417782eb037e))) (q (q (w 0x6ec0e0885f0aee 0x211a0fdcb7b10d6 0xfd455984990c9a 0x170c5a583471342) (w 0x6fc508819b10c6 0x14d417282ef05d6 0x217c5bd886b0982 0x7ec2bb81bb0382)) (q (w 0x7ee29887a4837f 0x70442f8283037d 0x6ee0dd857703f6 0x6fe09b892f03b9) (w 0x7ee29980f5039a 0x2ca141c0ef085d 0xa7a172c01f0036 0x269441c43f58ebe)))) (q (q (q (w 0x205c1c288630aef 0xfd416188290cff 0x4921fac1bb10a6 0xdfc09d807b003a) (w 0x20a41b084510896 0x124c0ae84910cfe 0x6ee1fa81bb10a6 0x2aba1fac64710c5)) (q (w 0x218c1fa81c708de 0x124c0ae849102ae 0x1ec04343f58376 0xf0c1cc88288cff) (w 0x8643874399877a 0x24be1b087f0924b 0x7da483c90706f9 0xfb42ce4a1180e6))) (q (q (w 0x8f411f873310d6 0x2b8e24884950466 0x5ae0b5816f0845 0x7da0b7c54710c5) (w 0x85c3074b7b8102 0x233413c4b7f841a 0x1afe22a86be9703 0x2e0e0e781d10ba5)) (q (w 0x219a5c2c3851051 0x11e42cf88470932 0x2e26110870e970f 0x13c434f863904fa) (w 0x2e1c40b88670682 0x114c3ed819b0b3e 0x55c27b81c710be 0x2db4431815d0376))))) (q (q (q (q (w 0x3143874b8b82de 0x259a5c7c7db171b 0x167443383bd0752 0xd04431859f170e) (w 0x66c2488495102e 0x2e2c119885f08a6 0x55c0ae81c7171e 0x6ec0b78b6d09ee)) (q (w 0x16a443144918e1e 0x190a248c4911072 0x2db25c5c0870056 0x13dc2a244918922) (w 0x5740dd8157038e 0xe643994b6d82de 0x2ad441c876d0bf6 0x114c0cd86bf10ce))) (q (q (w 0x205c23c88470a6a 0x217c26081bb0fb6 0x21ac0b78b6d08f6 0xe661fa88530922) (w 0x8fc3998b7b0f81 0xe645c8c233048a 0x124443581bb0fb6 0x219c2da848e8733)) (q (w 0x2cec27588390932 0x66c1af89010d2a 0x105c40b853508a6 0x217c2608479108e) (w 0x21ac0b78b6d08f6 0x5be1fa88530922 0x218c0b783991051 0x49c0108aea82df)))) (q (q (q (w 0x845a141278252 0xfd601082c88733 0x151a247c4c511d9 0x4ee431816f0276) (w 0x71c43184f70a8d 0x57409d81bb02ae 0x2bd209dc8630a8a 0x2c820abc8830356)) (q (w 0x186c0b7c5310436 0x8fc2e886cb0377 0x12461cf89bc838f 0x219c3d28b670f99) (w 0xabc1b44af59556 0x1e1c57a885e9687 0x2bd62a3847308de 0x7945b3c3bd050d))) (q (q (w 0x114c17588170682 0x12642a688530a8e 0x1c3e1d4870e96db 0x217c5928b6d1051) (w 0x15142d5886b0b82 0x15dc555886715ea 0x11044ec81ec8aef 0x95c5bd49d9821e)) (q (w 0x189c34189d90f82 0x72c4cd86cb0d8a 0xa1c29683bd07de 0x57424a8361024e) (w 0x1e1c24982ef05d6 0x20a429a854d08f2 0x11d442f84c1070a 0x16ac43585c31072))))))) (q (q (q (q (q (q (w 0x11ac42988170a8a 0x2aac4338577108e 0x27f22bbc54708a6 0x1b1c3f584eb04ea) (w 0x240434288870d2a 0x153426084990d02 0x23ae475835e84eb 0x1ec21ddc3bb06d1)) (q (w 0x3bc0a082cf0a1a 0x240401884210ad2 0x1b9c33b8887142e 0xfe40d786690cce) (w 0xd0420b813b12ce 0xa1c1de870f0a5e 0x219c5928829171e 0x16a44848b871072))) (q (q (w 0x15dc3ed845305d6 0x11e4423847310a6 0x151423d885f102e 0x282a09dc5470f0e) (w 0x1d41bf8af7031e 0xd84143852d07de 0x16d441c83851052 0xbbc1758161092a)) (q (w 0x205c23985770926 0x4ec2a387870a8a 0x108416684e8831f 0x1b0c36386770d36) (w 0x20a40838b910ba2 0x9d43a0855713d2 0x63c433852f0932 0x4ec43585350982)))) (q (q (q (w 0x211c40b885f082e 0x11cc23c847b10a6 0x1f6c2a384530f0e 0x16fc5b7413b8aee) (w 0xb920c7c85f0a8a 0x14ac16489b904da 0x1ccc03a837d0702 0x5840ae83bd0796)) (q (w 0x9b643582ef05d6 0x43c05481f70f81 0xb2400b843f16ee 0x1b141bf86830562) (w 0x2e441f7858900ea 0x9b41b08127050e 0x14d42a6818f1052 0x16cc435883910ce))) (q (q (w 0x105c2a285a70b7e 0x11bc23a8853108e 0xbbc175815d10be 0x15dc3ed854708a6) (w 0x2e3a0c7c13b025a 0x1d343d2426d8aee 0x4ec136890910ce 0x9b60c785770fb6)) (q (w 0x19c431c8b890501 0x1c3c14383bd07f2 0xe14484882910ce 0x1f6c09d81ab05d6) (w 0x63c40b83410aee 0x9b4423854708d6 0x1b9c5778b8484db 0x1ccc40b875f018e))))) (q (q (q (q (w 0x9b42bb87db017e 0x127424d88ec84db 0x2874278855505cb 0x18d444c869b11ba) (w 0x9fc26484c70c5e 0x121429c8ae30b1a 0x2e444a9449b8ff2 0x24d407a8533124a)) (q (w 0x1f0403d837f0f4a 0x114c423847f0936 0x6ac272812d0a8e 0xd042bb87db0276) (w 0x72c136886b031e 0x124c24a83610a5a 0x124e40b83851052 0x49c2608b910bf5))) (q (q (w 0x574249846b10a6 0x6ac096854708a6 0x63c2bb87db0276 0xe14414826d10d6) (w 0x1d43994127902e 0x49c1de83cb06fa 0x205c1c2882906c2 0x1f6c5c6826d10d6)) (q (w 0x2adc41c41278aee 0x237c4cd415d824e 0x219c10d854d0502 0x2adc4358ab50f4a) (w 0x15dc3ed818f0356 0x214c09d81271072 0x219c57887a484db 0x49c41c8847156a)))) (q (q (q (w 0x15dc3ed813b031e 0x125603a874a8927 0x126e096810f16f1 0x1ec0438a470c85) (w 0x1b2c302849b0f82 0x1394136899b016a 0x15dc3ed818f0356 0x151c23588530276)) (q (w 0x2ad4433854d0926 0x57443581271072 0x124c23582eb16ce 0xac04342eb8a8e) (w 0xddc0338b8a8937 0x1a0c373835f0a32 0x2d436283450cba 0x14d4136899b1342))) (q (q (w 0xad4229854d0982 0x15dc3ed81ab102e 0x20a42a3846b10a6 0x20e455a886705d6) (w 0x4ec0ae886b024e 0x2b2136c493031e 0x22b432180970022 0xf4439980cf00e6)) (q (w 0xc543e0826d077a 0x219c1758829056a 0x12141778161156a 0x1f6c0c781ab0ff2) (w 0x49c41c813b0aee 0x11ac429815d10d6 0x25e2a38493102e 0x49e07a853303b9)))))) (q (q (q (q (q (w 0x71a09dc933026d 0x29143f5415d8a6a 0x174446f827882c3 0x6c164418f8a6a) (w 0x9b60e781dc838f 0xbae1e384cb0b09 0x29aa177c5d70d15 0x6ac13c44858472)) (q (w 0x1544109856a8927 0x175e2a6899a8aef 0x13a2321c1a10c19 0x183217ac56905ea) (w 0x27f22b4c2430472 0xd4c27e468b938a 0x1c3e289843a8dcf 0x10ea399c4c11336))) (q (q (w 0x218a0c3c1870316 0x4bc0ee4097812e 0x189c30d8279128a 0x16b42cd418b8c72) (w 0x1d3626883e304d2 0x15aa3afc4a50ad5 0x13a442e47878aa2 0x1ec60d581348f4b)) (q (w 0x76a3e0c1af09e1 0x1d7a3edc21701f2 0x4bc4f4475f843e 0x1e1e1088786825f) (w 0xae615c810b11d9 0x7ca08cc1190c15 0x76a305c54b14ca 0x92a3fcc0f1042e)))) (q (q (q (w 0x5a409b424b8aaa 0x20a6264858a902f 0x3d40e680f10b9d 0x8e02380228b9f) (w 0x12a214dc29b0d41 0x84c13646a185f6 0x9b606786f08427 0x7c607580e903e1)) (q (w 0x88e078822303b5 0x110241cc06b00c9 0x1a40324847821e 0x130414d40658116) (w 0x148421640698b02 0xa6e234842c8117 0xa6a035c06b1455 0x25c129429b8836))) (q (q (w 0x58e04b816284a7 0x24f2090c0970241 0x25c1034581812e 0x98604b8260840f) (w 0x8aa0dec0970379 0x25c403422b812e 0xa3604b828c900f 0x2902002c0970009)) (q (w 0x25c5b14853812e 0x217e06c8706812f 0x13c2431c07d03ed 0x14842ca48678356) (w 0x249600286a690d7 0x9a446385250b31 0x33437848c780e6 0x24f620b84229267))))) (q (q (q (q (w 0x2c2135c26b02c5 0x136038804d040a 0x7724b3c21b0ae5 0x85c3064a178a2e) (w 0x88437b420d841a 0x183650b856c842f 0x2c250bc4170849 0x9b43834a1d95a6)) (q (w 0x1bc406586cc84db 0x23be03b88ee8d9b 0x28ae0d881b902c5 0x2ce26f82e90165) (w 0x97c0b14a4195a6 0x153c1c6425f84ca 0x29160028654871b 0x13ba128c25102c5))) (q (q (w 0x4744314ae3898a 0x94612a825090c7 0x5040a484770209 0x2bd6264858695df) (w 0x2cda57bc51313f9 0x9e2592c7fd11ea 0x132427541838306 0x11dc255808a96c7)) (q (w 0x2d24227408b957a 0x23d42264b4988e6 0x1dc55a866296cf 0x2dbe4d1844096db) (w 0x1e8245dc59f1175 0x2bce4cd858515e6 0x1faa5bbc0ff12d9 0x1c44014b799142)))) (q (q (q (w 0xd2c1a7874896f7 0x2e1e1a98414970b 0x10425c4c3e10e91 0xf8c3fd85750606) (w 0x200a208c5590b46 0x16e455e4b8b805e 0x271626089c4971b 0x2e3e2558477085d)) (q (w 0x2e4601780711159 0x12ea5c9c02f0cc9 0x10c45cac42f060e 0x10545a8840a972f) (w 0x15d416f82e30606 0x18e434f4b518ff6 0x2dd624f8b749733 0xbe25cdcb9904fd))) (q (q (w 0xf7c3a442f98a26 0x2adc4384b9d87aa 0x90c0c14b9f9076 0x2d8e0d08b628307) (w 0xb1a5d0c2b50e81 0x2b4c2ce4ba389b6 0x1c434e4ba58162 0x2ea60388664974f)) (q (w 0x52c0a3818d0255 0x52e17784a68257 0x1052177c3490e91 0x157c4da4bab869a) (w 0x104c1808b470e92 0x9741f180d3081e 0x97634089ba81a7 0x1ef24dac0770cb1)))))))) (q (q (q (q (q (q (q (w 0x11425d6c53b0a7e 0x268c56a4baf8a52 0x2c940cb81f69763 0x13ba592c11f166e) (w 0x6bc13f4b37868e 0x178c13c4bb3818e 0x2ed606382808bc7 0x2ede1d783b70e91)) (q (w 0x279a5dcc24515a9 0x1c433049e7835e 0x39c5c787629777 0x173e07985ce971f) (w 0x1374196832f1291 0x8b6116825289bb 0xcb450c49498b32 0x2a8a2cbc5590b2e))) (q (q (w 0x1a6c59d4a19967e 0x2ef60ca81f6967f 0x186c3a2c2230e89 0x76c47e86b4977f) (w 0xd7e29d835e8d6b 0x162426484c705f1 0x21b217cc24b0b16 0x113a5e0c84b08c2)) (q (w 0x2264399401d803a 0xf5c4524bc39202 0x212a5e2c0b10156 0x2c8c0f64bc781ea) (w 0x1962285c50b0a0e 0xf845804b23800a 0xebc1db8a3c9603 0x24f622c893c876f)))) (q (q (q (w 0x26f246fc8df0be9 0x26f62c485850472 0x9aa532c89914c9 0x226446e426384c6) (w 0x2b662348ad884d7 0x2bb24b9c4df12e5 0x97c09049c39386 0x2f2e03980869793)) (q (w 0x2f36367863104f1 0x2b525e7c6090ad1 0x1fea5e8cb710c42 0x165c4b947fb8606) (w 0x2f4e0ff822e92e7 0x21423fdc7fb0ae9 0x12242458a2511d6 0x8360d0820c91d7))) (q (q (w 0x25e2247c4c3091d 0x28761348073143a 0x2552512cb8103b5 0x17d40ef48df91be) (w 0x18bc318889911ee 0x2e040ef4bd584f2 0x200a5ebc1cd047e 0x1cc5d34bd98056)) (q (w 0x10162d18404974f 0x28da4b2c45912c9 0x16b431d4a378a6e 0x194629f86508c77) (w 0x2d4a035c53f00d5 0x3b45c74b538a72 0x155e29d8556971f 0x9d235fc5350d7d))))) (q (q (q (q (w 0x14d42e8427588aa 0x2dc629e8b708ba3 0x2612423c53d108d 0x74c41c49858a62) (w 0xbae29a82ea83a7 0x2ac2032c35d00c9 0x14c44b348398a62 0x25fe297897e92cf)) (q (w 0x1252558c53916b5 0x136c26e4b5b87ba 0x2dd62438b7489bb 0x34a172c48705c9) (w 0x14d45e140d38b62 0x142e29e850a9787 0x1cca247c489091d 0x149430547338a6a))) (q (q (w 0x270e22a89c28c17 0x1a2006c0f50019 0xa5c15c40698b06 0xae629c8bd0852f) (w 0x27622c1c5351379 0x14fc06f49bd8a7a 0x155e22b855681bf 0x6120e9c35d03a5)) (q (w 0xba402641858a66 0x119c22f8854809b 0x27661e88bb886bb 0x2f462ad83af16a1) (w 0x32461c8c316e1 0x7e2006c9010c06 0xf5c5c44bdb8a4a 0x4c622e81309713)))) (q (q (q (w 0x9ea5eec00b1005 0x16cc4eb48df91be 0x2f8603e866497bf 0x2d4a5f1c0710d4d) (w 0x19dc35a4be580ce 0x1c0235ac0f511ee 0x14cc3ed81db01f6 0x2f9e1a5840c8fb7)) (q (w 0x2fa61d883b91489 0x1fde2ac87f71129 0x2fae07580e903e9 0x83613d820d04fd) (w 0x2c25e4cbeb1791 0x2aa5f6c3e10096 0xec453e4bef914a 0x1fbe08f87ee94fb))) (q (q (w 0xc125f8c2ff055d 0x14ac0fc43058a66 0x2fd60d4813697e7 0xab417880050539) (w 0x3d407880de97ef 0x2064231881081bf 0x73406f496392c6 0x249206fc1e7012a)) (q (w 0x2f125fcc3b10772 0x11c02d4bfb808e 0x126024805880b7 0x4325fec2190e0d) (w 0xdcc034406f80de 0x155453581eb0b12 0x22642e780010492 0x1fc2034c1cd00de)))))) (q (q (q (q (q (w 0x1417882a1053a 0x105419085f3069a 0x133a037c5b9076a 0x944090410d8c1e) (w 0xdce15787f08243 0x21c0128757026d 0x2aac5fe87d2899f 0x2e065c081268eaf)) (q (w 0x1c4a5ffc1cd024d 0xd8c1b44c018432 0x2312602c3b11807 0x23dc1824c0780e6) (w 0xa2a604c1cd0c3e 0x5541384c0b8382 0x2c2c5764c0d82a2 0x304630d8304981f))) (q (q (w 0x14cc07a893d0cfa 0x186c093493d839a 0x22c2ad8bf69827 0x2d343ae408b957a) (w 0xee451f4b4d81da 0x305606c806e947f 0x76a35ac3b50d69 0xf5457d4b0b9616)) (q (w 0x306606b806e982f 0x10924ddc10f1375 0x119407bc0f70552 0x28ac1048162884b) (w 0x12ac290855d16ee 0x96a045c08b08ee 0xa741b4420981b2 0x148c1c982f1000a)))) (q (q (q (w 0x3645a8841517a2 0xac02444ab876a 0x28ae06c83208093 0x12aa5bbc51b06bd) (w 0xa72255c3b51456 0x8ac51981b30092 0x156c6028579096a 0x10541c983570e92)) (q (w 0x1d9c1da80d91456 0x6ce29183728093 0x6ca115c1a90d81 0x12d61da87fb0726) (w 0x204a3fdc2f10541 0xd761ae881908ba 0x1e243bd845b0f05 0x116c3eb4a2b86ba))) (q (q (w 0x25ca519c7dd0f9e 0x23843fb8bd316c2 0x304c34447f7876a 0x30160ce827e91c3) (w 0x30125fac02917e9 0x29ec2bc4c058486 0x8740d1828094f7 0x1c5c05d873a8347)) (q (w 0x304e2608a36843b 0x39c0748b390d51 0x12243d24b398006 0x11c33247a5890e) (w 0x1fde2d187f69837 0x96a60ec07d03f1 0x16f406c84ab096a 0x864583425b876a))))) (q (q (q (q (w 0xed40458b8c8957 0x22e2dc84e5171e 0x240444c8af706bd 0x13845d74af78982) (w 0x2e3e0918c1c960f 0x16ee2d985bb0fbd 0x20f25d7c3850f9d 0x3144a94c1d962a)) (q (w 0x151c60e49538432 0x30861c2877e983f 0x1e62611caab0fa5 0x2b2423f4c25870a) (w 0x1dea240cc1f0902 0x2ad43c54c1f870a 0x30a655a87de984f 0x1ad40d480291621))) (q (q (w 0x16e442586eb01ea 0x117c6148ab50d6b 0x305403780d7184e 0xdcc16f83f09623) (w 0x102c20a8523019e 0xed425a8bd116a2 0x259416a83fe87e3 0x181433b8695026e)) (q (w 0x2e8434486811202 0x21b407a84c10356 0x212c3c587df10ea 0x96c3fb83f10b6a) (w 0x12045888a2b06d6 0xb5455a885685ab 0x2ad440d42d58902 0x1ea216ac48105aa)))) (q (q (q (w 0xb5624082d5156a 0x30721f8c5451839 0x49a240c2d517be 0x31410c8281119a) (w 0x1fde1c287028c0b 0x1caa466c3851021 0x914588c1f700e6 0x1abc5c081070466)) (q (w 0x6ac0e587070432 0x9144ca872a96a3 0xb5c09d4bd18466 0x3d42328bcd04f2) (w 0xb5e48282f88277 0x2f4417cc7570275 0x2104419879d16a2 0x1d5e3bf81ab0b3e))) (q (q (w 0x1ee411f82f90f39 0x20cc2cf88410eae 0x120441d81ab101e 0xbe660e83f10efe) (w 0x207a3abc3850cb1 0x1b3c4b84905870a 0x2d46568866e92e3 0x17d25e6c38505f1)) (q (w 0x1ed444c89950466 0x72c0e687270c5e 0x86430285030502 0xf0c0d58703018a) (w 0x1dec3cc881f1032 0x167c17c8bcd1022 0xbe660e848107e2 0xbe460e8aab175d))))))) (q (q (q (q (q (q (w 0xbe660e82f91846 0x2d448e43f1956a 0x1f7c3d484151802 0xdac436825b096a) (w 0x1e2c42582f9076a 0x1ad43d4425b87e2 0x305403787df01ae 0x96c3c5884b08ca)) (q (w 0x96e1f8881b05f2 0x1c4c39b86c10f89 0x298a240cb7b0f2e 0x8cc39b86eb17f6) (w 0x289405c80c10f8a 0x1c4c10c891d17ae 0x14cc07a81ab1006 0x4ea240c1ab0902))) (q (q (w 0x1c4c39b8219048a 0x6ac3d48481019e 0x168c3ef886d10ea 0x1e2c12d85bd0b72) (w 0xbe41f8881b1096 0x9242c4413b85aa 0xca426f425b8aaa 0x2f6c1c181950892)) (q (w 0xb562cc859b0a46 0xbe642e83410f49 0x21145788ac30fb1 0x24244ea885d10ca) (w 0x191c3c287a3151e 0x1126434886110a2 0x16441bf83f503ed 0x147c1b0854509f6)))) (q (q (q (w 0x209c430807b086e 0x112622488690f7e 0xdf2240c2270e19 0xbe440a44b58f96) (w 0xef42c542f988a6 0x137e0fb89070466 0xef442884470701 0x1224246858b13fa)) (q (w 0xfac49a83f489f7 0x1cc4295837d06fe 0x13ec119824503e6 0xbe434a889909be) (w 0x20dc2a387d910ba 0x122455a8aab1592 0x111c16442f980f6 0xdf41bf8399064e))) (q (q (w 0x1ec0f9852b0a8e 0x21441b089d089f7 0x1224245845312c2 0x8cc083807b0a8e) (w 0x10f20f7c4fb03de 0x111c428853515d2 0xe04158854708a6 0x122424681ef077a)) (q (w 0x8cc083807b0916 0x120452441ef89f6 0x14c426f86c3110e 0xbe443281ef0f46) (w 0x1efc430807b0912 0xbe626989fe83df 0x7be41381ef0891 0x1e6a1e4c3c907f1))))) (q (q (q (q (w 0x125c41c443d984a 0x20fc2df886e8893 0x161c27388388903 0x184430d88990d7a) (w 0x14c40e681df17ae 0x1032246c5390a9a 0xda2273c3d7075a 0xf845f344fb8c8a)) (q (w 0xf84192840c8beb 0x19162338b3a864b 0xb2235ac1ab0c09 0x1cc61be837f07d6) (w 0x113422580210249 0xba42f98356824b 0x103c068840b05c6 0x2e6427647a5875e))) (q (q (w 0xe6c101809289db 0x15e41d7855b06c6 0x80e3d283af0ab6 0x3ae07580ed0a59) (w 0x1221d7c3d30405 0x12655a85bd182a 0x1e961bd852708a1 0x1efe18f80050591)) (q (w 0xbc4422c29d125d 0xd5a178c34f000a 0xf4c178806f0726 0xed45ae840f0642) (w 0x15ca178c0d90b7a 0x112a2b7c56f0a0a 0x290a2b9c4db057e 0x172a428c21f0422)))) (q (q (q (w 0x15f62be857b0ab2 0x19dc341812f0845 0x13044c686c30d8a 0x126429784170bae) (w 0xa7c150837a825f 0x8fc2a681608b97 0x102c1ce896682c3 0x178c3188333110e)) (q (w 0x11141bd485d84f2 0x16642cd85230a82 0xf6c2d4885d0466 0x58624c81610cca) (w 0x1116307868f0951 0x140a42eca7f0c5d 0x11ac21848658432 0xa5601282948863))) (q (q (w 0x140a49ac3a9016d 0x2a2409b49618436 0x2dd24cac1a90052 0x8542b689d18a9e) (w 0x15444e849ff8752 0x28960d5818e93a3 0x3bc28b84490869 0x112610d81db03be)) (q (w 0x24961f483e51249 0x247a2edc4750bb5 0x722470c65711c2 0x54c0a1812b0062) (w 0x56407480e70006 0x1d5431c8bb48257 0x6bc5aa81610d3e 0x50e230821b0006)))))) (q (q (q (q (q (w 0x8f405a889f010d 0x1a7c31c82790502 0x2ce4018819b09d6 0x118424c81430d52) (w 0xc355869d06d6 0x19343ac41438436 0x2c1434f41438286 0x6ac55b87550c8a)) (q (w 0x1a740e681430caa 0x86c29880030d56 0x19520a1c9090ed6 0x2a4456d8b4d11c2) (w 0x1a740e681430cde 0x1dac10d80030d56 0x227c14a41439212 0x18c44be81350502))) (q (q (w 0x185c47b88830c06 0x43c29e81df0c22 0x6ac3ac89d50d46 0x7340018af108ce) (w 0x1c620e4c21b0a62 0xd042f1823d15fa 0x86c00181610eaa 0x2ce20b0c49908b6)) (q (w 0x1d6214ac19b035e 0x10dc0b0812b08f2 0xdac0e4873f052a 0x1a743b58a850ec6) (w 0x196448486a70d56 0x1132095c0030cc2 0x1cfc095875d08e6 0x12fc54287630392)))) (q (q (q (w 0x1a743b586a70286 0x3b407486ab1212 0xc32c836b0cc2 0x1d642358b968257) (w 0x39c0a9856515e2 0x2502073c76301da 0x1a720a1c23f1186 0x50a0a9c0031396)) (q (w 0x11ec32b865501ea 0xc0ae866f08ea 0x19520a1c21b0a62 0x1d74237847301ce) (w 0x151c3a180030286 0x4ac3b780030cc2 0x2cfc311414382a6 0x1a8c5b881ab0982))) (q (q (w 0xc23c89d50caa 0x2df20b0c453047e 0x227c34a83811202 0x17ec3b68b3b077a) (w 0x10dc260847f052a 0x114c3b1865906d6 0x1bd20e4c0030cae 0x11cc32a81ab0c0a)) (q (w 0x58432b81c90eba 0x2b242a387550ec6 0x7343b7823f156a 0x54c00186590d4e) (w 0x198409581430ed6 0x2a1c4dd412b8006 0xe143aa414396e2 0x50c39f85df02a7))))) (q (q (q (q (w 0x2e9c1374143847e 0xc34e81f117d6 0x1d3a0b0c15f02b2 0x19843b781610286) (w 0xc353812b0ea2 0x134c1634143950a 0x1d74237844f089a 0x4ac07680e90286)) (q (w 0x54a0a1c0030ece 0xc32c85410b7e 0x1d440a1875908ea 0x1d520a1c7670256) (w 0x4ac3a88ab50eae 0x15fc0b0815d0ed6 0xc3b386a70cc2 0x9e20a9c1430ec6))) (q (q (w 0x167c4b941618436 0x7c62a7848e8393 0x16a43aa83850e9d 0x1d440a986650a8a) (w 0x54e00187670256 0x3b407480031691 0x26b445f8b6684df 0x39c3b583f108d6)) (q (w 0x54c3ae826f0caa 0x4ac3a886a70286 0x56407680e90ece 0xdfa073c0030cc2) (w 0xd8403d851f159a 0x3b619580b081d3 0x175a095c9a501cd 0x1a1431686c706da)))) (q (q (q (w 0x105c2a68ba10d02 0xba41ca82868287 0xd840758aab0ac6 0x57c00183850ce6) (w 0x10dc09587550e9e 0x39c3b38ac301ce 0x54e4d287548257 0x104a097c459025d)) (q (w 0x2cea0acc5b107b6 0x89c3e6426f9736 0x4ac4ea875c852b 0xb8c1c88b42858f) (w 0x3ae0758ac30ac6 0x3aa1b6c24914d5 0x19cc1b082c71556 0xc1c280e70ece))) (q (q (w 0x13043b640eb82be 0x3ae075874e82bf 0xb1e21d8aad0871 0x734308800d0c2d) (w 0x3ae0758152801b 0x23d20a9c24f0571 0x11ac4d6844d163e 0xfc6180840e8723)) (q (w 0x13aa075c0eb01cd 0x1154260854d16f2 0xeb420744738932 0x200a302c3d30ac7) (w 0xe00186a981d6 0x23fa37ac3dd14ad 0xc422471980ea 0x1d4600185ca8e9f)))))))))) (q (q (q (q (q (w 0x1b2c3138b530d4d 0x19c03d869d162e 0xef41ed866506fe 0xa7c3a786630ea2) (w 0xdfa3a7c0030542 0x1d4600182a1053e 0x1d3c5a580bf113e 0xc17082e705da)) (q (w 0x24243a4474f86d6 0xc17082e705da 0xa8414f8b028eaf 0xe744bd47598006) (w 0x18c4443836912aa 0x1a9c298821b04f6 0x198c3a782a1053a 0x172a3abc0030eae))) (q (q (w 0x1a7411e872507da 0x1d5e3ab80030eb2 0x172a166c2cd0841 0x1fc45a54421877a) (w 0x198c10d86a68eb3 0x29dc317827b156a 0x1ec1f7869d0e92 0xa7c1bf806700ea)) (q (w 0x1d5c332874f0542 0xc17682e705c2 0x1d3e00185cb077a 0x1d3c122889f06fd) (w 0xa8414f87570cca 0x1a723a7c36b0006 0xdac03d889f049e 0x1b2c39947518ea2)))) (q (q (q (w 0x1d5e31186270d0a 0xa7c2e58a5307dd 0x1d3c51e89a50542 0xc17682e105ce) (w 0x2aac33145cb8afe 0x2244353476390f6 0x19c3b186cb0c4e 0x28f4150829f06fe)) (q (w 0x1a7429c87510e9e 0xbb417082e70b96 0x200c00184210006 0x1d3c5618a3c8843) (w 0xc17082ed05ce 0x172e40184210cca 0x27723a7c4790b01 0x7642b5475182e2))) (q (q (w 0x19dc443862d15da 0x14c42a68ba10d02 0x195c20b853b0932 0x1994331874f0d46) (w 0x2d2c55b87f10c8e 0xa7415184e5070a 0xb9c2e586930542 0x196400182ed05c2)) (q (w 0x50c34941d98d4e 0xbb417082e70b96 0x1424287851d0006 0xe145a541438cb2) (w 0x1a4c0a18665156e 0x196417682e70b96 0x1d3c32b866303b2 0xa8c001829d05c2))))) (w 0x14389ca 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(1,163),(2,119860593524871),(3,1097756),(6,93393320049403090404974596),(14,8560329705973257265287),(17,59847953106111429574983815),(27,386578382959305069783817540949021254983697),(36,16980385985),(38,999912927468445831),(45,62870046294216368882516103),(50,15827698255900247826451),(52,20741444523231729279874806125813757886948468496771042899017732),(53,1396163717401862163),(55,139104395993248),(69,1139543212245655721),(74,1491011),(75,77078245444448234050519202),(76,67),(83,2353039321721917269672125079879748),(89,39881687938962269401209586782764712078),(91,2576175539736601708340870654853168),(97,106389051217826614903808017),(105,1148554259522396319),(111,421967749017621098016838501415330152333316),(112,633902075796053850299794063534),(113,1153060606586691772),(114,1153054010859307153),(115,1573027),(116,126458267099270),(117,2039971),(118,67103020836979225140650134),(123,881448370657337264749163126789),(126,247607956756593339174915981316),(128,11544101029),(129,15302197413),(130,15302230181),(134,277332120402588641210264829996),(139,262460819745340580137078677510),(140,262474118076966323544475885574),(144,8523265057398753345686),(146,71939646596776408078729384),(147,11363649245956354228265),(148,1035923583082487942),(149,1335399),(151,314474553264290111771061764137),(152,89464680079540369936924708),(157,139103523110999),(161,9298280502374555328615),(165,277331515939669825596911108140),(167,1769972931565568044),(169,314470925933343350887830331423),(171,11474383756343523115049),(172,9408852905719489896608),(174,38388006967746290789048373),(175,38387564200849226951163935),(176,11806479192865823432752),(177,102266259734690),(181,107598678058756990325727277),(183,1387177409069375541),(192,13577312602188096593959),(193,945882908765622199109221318703),(194,89767428043307229095829545),(195,108203214755541699262930991),(197,71946858883413538964472055771764768809),(199,314474553079777614144354091056),(200,8597151127729539006632),(209,11806208965891655467037),(217,1139548709736685772),(221,1950127362490687541),(222,77380144655277889642840224),(223,2353017023687608002572683399430152),(227,126457663250575),(228,77078356174462170967818414),(233,1932092072588951571),(235,12215279771),(237,169328817643556),(242,314473646385435442613838397520),(247,7181353014),(248,2535605767862373051751216791896108),(253,257522055762161382530610438152),(254,130870721258093759498174490),(257,1153060607929073883),(258,67103426629303556990222478),(259,105015844151461),(260,1148541614803255489),(262,1000352269977598010409617891360),(265,11363757363134139375652),(266,14020088509750529450013),(267,756673461237555240),(270,1144001175227211809),(273,1387137825308483613),(277,215421213909605466986906886161),(278,9408979014204631015586),(283,11806479192865621934111),(285,11437445232199360462895),(293,14093884494344268242975),(296,869299743725289634),(297,1148524020670759074),(301,14093884494344268242999),(302,15348154995619142377510),(303,860288145685758111),(304,1148522920622260386),(305,1148522919883980959),(309,15237582629113283747895),(310,88517128732700),(311,2292184663456931848695686485114912),(314,108505778346419773397311553),(321,1062977070778040357),(322,9482495749231247278216),(323,126458737123534),(326,77378373745326065200660625),(329,16712081577),(330,4612194980714175078429),(331,17614360255194815450199064448174727207),(332,1117020816129425449),(333,1085497268072390852),(334,13221773446),(335,13355991174),(336,14161297542),(337,1859718),(341,31435797993673398306619428),(343,15302492357),(348,314470925933343354736255344681),(350,12027664488512367419398),(352,122060220784775),(354,126458200178887),(355,59489565169092874325779411905010057288),(356,126457663250566),(357,126458200121478),(358,7220825053633943386428761229041735),(360,7261870196599025378302320429162534),(362,633902377990552206066352316566),(363,285878856063415881603858892392999180880836598174089247),(366,15053020595190753755202),(368,13758644358),(370,279807395833728110513388732462),(371,13892862086),(373,14093884496543895789647),(374,14698168454),(375,9150670551779823460556),(376,139103322169537),(378,63145794036039534116643755205296193613),(380,8892375605650516467910),(386,1387164214124494889),(389,1148557009912176828),(390,15906209933),(393,108203214755541699263078479),(394,172884213875445638383925584918761343156265),(395,1117012568382750917),(396,136354877857879),(398,128452427041132916653998094),(400,1153045214430617760),(402,68010194853064910488985750),(426,122060220809399),(430,131956831232041),(431,108202919607636519910301769),(434,122060489285782),(438,14093884494345341984823),(441,1139536065151516876),(444,69521167678161807717236870),(454,126035128804232467466305562),(456,616566683636723465278641782950),(457,140754468610253),(460,118211594215559),(471,1153060607929049303),(475,9335065932723052347456),(477,9298167939327006965956),(484,106389051208812818512216095),(504,9445746397715266904224),(506,126457663250599),(507,38388006895667805359087654),(511,111225344864159681416273961),(514,1148557009375469775),(516,13245334269153927553118),(520,631425893449098665299302154399),(524,1148550411231920335),(526,1387177408733831221),(528,14429503615),(530,107598678045244540498288645),(536,9187519006130528878756),(542,14362091572),(545,11806353092076257116189),(546,307042076882518952194490089516),(548,7708078290577981584557798683320373),(569,38388006967746293205008432),(576,9482761497890326970464),(578,14093884494345342033979),(582,314474553079606475709112311861),(583,279808000370424893023302664236),(584,21104030009139818081447655068085469228),(585,11806425149670295044137),(586,1040453574143000735),(589,87970997739655),(593,107599010100150317097787465),(595,13429734148748914294828),(596,13429788191944442740780),(597,11806208975238309601309),(602,999917327528419478),(604,1080994217999302828),(605,1135039063399170220),(606,1135037413527748780),(615,396186151126750249011279896612),(619,77380661380303427791585442),(620,8486502191235264528518),(622,591805161882311353947127013526),(623,115460348697398782632910958),(624,1144046262788145326),(625,1144045712428351662),(627,1013430326641557663),(630,11843318662559812943920),(634,14130777986341454708796),(637,1044961022396891304),(641,4685909879624235917343),(645,35365138975855109248172054),(655,14899929271),(673,136905372770497),(683,13208364209366677250121),(688,1148555905367113890),(689,1153045214564933792),(692,14905541226988472623148),(695,1711436585126035516),(697,9408884439714182652111),(699,14020088509751603191861),(702,626472622134718654160500687036),(704,76171182117838041390874820),(705,63473212966837899587181743815665393708),(709,1720444884026638398),(710,38387453479834795660148768),(713,9408857413717297979570),(715,1153061709319626942),(733,141304224686144),(741,1761414),(743,421971238626495623837783361260723659489286),(744,14093884498193834369086),(745,2150190453584585897409895756611588),(746,1153061708313116883),(747,14093884498193834369118),(748,1842008532686258180),(749,9187564042126802583720),(750,15385147571205036277813),(751,136905372737705),(752,3514653),(753,279807093712908628154984661040),(754,1026940575633997924),(755,3481873),(756,124826092160020613624643610),(757,3416349),(758,13171484234767120597040),(759,3547421),(761,140754468872411),(762,8302025738897511932049),(763,92919471194257),(764,13466582570659865747462),(765,2576145827361938038853907807453232),(768,3449129),(769,3481897),(770,1153045214363574432),(771,126035017979635242799349786),(772,14942340130748496445506),(773,115461676862963292084027486),(774,940927521757207821935511511076),(775,1842030525603495980),(777,57730487823990608393289760),(778,37783433305389451108974621),(781,3547445),(782,2576175539735826751410799137669158),(784,3137847),(787,3547447),(788,129661352860747545828704270),(789,124826092304153396034289690),(790,126035018231867610875183154),(796,3547457),(797,1148550411231879313),(798,1044935730206638215),(799,3318087),(800,139652406370430),(801,122105677222655503525879852),(802,111225344864155832655675433),(803,16711999657),(804,3449161),(805,3514697),(806,16711983273),(807,2271904730338006202848682145497134),(808,1396163716931960851),(809,1144031963700273247),(810,11275386920),(811,15301918820),(812,1097800),(813,3383639),(814,3449175),(815,136353804632183),(816,12885999680),(817,16912531580),(818,17046749310),(822,3514721),(823,16107225200),(825,14362394710),(827,3416421),(828,3449189),(829,3481957),(831,118209782218888),(833,3449191),(834,3481959),(837,63477898215840277688793395428265082942),(840,11806488217657465503775),(841,981902380337037398),(844,11208491143),(845,3481969),(846,12214911030),(848,13429788191944442880044),(849,15436136550),(850,15033483360),(851,1097780),(852,1335430),(853,14429905059),(854,38388006967746293205008422),(855,279804976653788186214161260582),(857,1927609366165815349),(858,279804977834402324929709416477),(863,38388006967746293205024816),(864,26296534901074886576562205),(870,88512699531280),(871,126034354072493372836585513),(876,140202833797270),(877,138542827675701),(883,77380144857966263972266129),(889,13208440776058102145091),(890,123709488029855),(896,51177630859696522518938014279056539652),(903,108203399286036679835312166),(908,123709488152735),(913,14093884489946423025695),(914,10604298270),(920,8486470663285670854790),(921,945894393560867997995703713830),(926,108203546837467422882455593),(928,13208440776058035019846),(930,51177630859696522518938014278855401478),(931,11437373174605322534943),(932,136354073264332),(933,1040453574143000726),(934,9408924972110761615519),(936,1031448572636569773),(937,111225787599526599590420497),(939,93998668456996079970009126),(940,76472601816910617801949280),(941,14020097521897922011165),(943,114852565098911131977130029),(944,9408979020254294057170),(946,307042076661112988414421516332),(948,37783433390982034291671069),(950,4685968444011913281567),(956,16712081637),(963,14020088509751603241019),(971,16644497559),(978,8781690632659889864870),(984,89464680084053315413131272),(985,943345372769193743531072987172),(991,1035947775090065607),(992,111225344855152482161532945),(997,116011228913814),(998,4612194980714644938793),(1005,6247244631740855199448113017634822),(1011,940942028867007175288410374204),(1013,14020088513050473963580),(1015,70126220951341721758015622),(1016,139103322128580),(1017,38388006990255492161773599),(1018,2576128490155799620174094440783916),(1019,6510272540),(1020,1387144422915153961),(1021,981900731069595782),(1022,1040457421293019305),(1023,15302271141),(1025,2031750),(1027,9408663734191759048854),(1029,37783212016539602115731488),(1035,89464532510089730620424200),(1044,14093884491595489198127),(1052,14020088513050138124341),(1059,108202919607636518030991401),(1064,21104029996757999467943174895263260718),(1065,77380587633858430155210914),(1070,11843381719552337100862),(1071,106113677393948),(1073,855784545857036423),(1074,4685909879623765975069),(1075,111225344855152482161532969),(1077,1153061708313157854),(1084,11806208974138932191261),(1085,14093884498194169839678),(1086,14093884498192558907423),(1087,139104932995241),(1088,1148536116574019782),(1089,3383607),(1090,14093884498192760234015),(1091,3416445),(1092,3121505),(1093,11437535333329435811862),(1094,13023973324872827199510),(1095,1116968033194614833),(1097,11437373172956055117855),(1098,1153061709319864540),(1099,140202162667679),(1100,3383679),(1101,3137917),(1102,314474553190408551085338230815),(1104,3121521),(1105,2535603292889062664220725840937040),(1106,119859049816219),(1107,1148557009912430812),(1108,1157564209166024768),(1109,1157562001754161216),(1110,123705729663112),(1111,106113543618696),(1112,108203214782563847118823494),(1113,3121473),(1114,141295700901952),(1115,106113677393950),(1116,675614717339238430),(1117,1148557009912299708),(1118,9408852909568585900192),(1119,140204713124072),(1120,675609219109912606),(1122,1148518521434792086),(1123,1153061707239055519),(1124,1049444273005002792),(1125,9335137996365948010692),(1126,125351037247575),(1127,11400380605617169367072),(1128,19647332235247981995261984),(1129,15827743316089871400992),(1130,14130642861308592652320),(1131,123709488251039),(1132,1589834444163162162),(1133,314474553079777614144353992736),(1134,14093884496543291547703),(1135,314471832295536067992506245152),(1137,126449676247092),(1138,2629943),(1139,1080989263283986504),(1140,1387141674270367780),(1141,569488085552399661013181997104),(1142,262470492037476332793191841836),(1143,104465886945415),(1144,1080990362929848372),(1145,139654620700759),(1147,3416373),(1148,38388006850631808615448607),(1149,1391648023012311072),(1150,1153060607592603709),(1152,3383655),(1153,107900983300638041969311782),(1154,139646433239127),(1155,999917327058518166),(1156,17114833145),(1157,9445872500154973159629),(1158,1153061707440586911),(1159,14093884498194169970782),(1160,14429642782),(1161,77380661420845722727334094),(1162,139648111198262),(1163,292173496603584993958035767328),(1164,2535581006341135292622127065735221),(1165,37783433390979285176983588),(1166,34155880939183128199897120),(1168,77682671352606235182931997),(1169,1445719256087306290),(1170,1148540514956050484),(1171,14899929238),(1172,11437553318590417354790),(1173,38385793119740276106379296),(1174,314474553190408538990710325280),(1175,139103322169540),(1176,1144014365272825887),(1177,106113676853276),(1178,21104030021522241194728415153336221725),(1179,35061247115798946364391456),(1180,1153061709319880926),(1181,38387896201690914952200230),(1182,3984960646211910934569),(1183,314474553264218049226603929629),(1184,11363716799950899028004),(1185,107598936367221066481573924),(1186,11437512784544503603238),(1187,11437553318590417379366),(1188,633902378470293660471095992482),(1189,14020097521899197399100),(1190,38388006895662307465281567),(1191,8855464076159572877366),(1192,14093884498193632993367),(1193,287231407963689860433635999773),(1194,35061247124809994111172640),(1195,9445818464106941382829),(1196,37783433354935644281241632),(1197,1044931881915957383),(1198,8389140541),(1199,38385793119740276307705888),(1200,4686035998006323879967),(1201,131956697014313),(1202,13134545706772720951337),(1203,14020088505352482988085),(1204,1157562001888608368),(1205,79172421296209),(1206,9335097462319832473764),(1207,1044935730676441223),(1208,2109620683221846651329439890481184),(1209,77380661434356521609183406),(1210,62128917192756),(1211,314474552304843223513463832608),(1212,9408965508355497320607),(1214,93696104744499372399837215),(1215,14020088513050473963612),(1216,124258908332187),(1217,38388006895662307666608159),(1218,14020088513050473570349),(1219,96718234826099057001496593),(1220,11806208974137992675345),(1221,864759852227338293),(1222,314474553079800153585719427120),(1223,35062058781549237465686047),(1224,1441240395807178812),(1225,14093884498192089227295),(1226,2109551357672841624852033526038545),(1227,950360138031841430),(1228,9445818456959444811983),(1229,14093884496544566927454),(1230,2150128559605231334346751075393563),(1231,14130714927699528908848),(1232,2576175540341064627155384631164976),(1233,3137895),(1234,16711950529),(1235,136905372786913),(1236,1144019871287582878),(1237,1044962122512515238),(1238,1121523316177813670),(1239,13171538285660035973180),(1240,1013428127752904902),(1241,14430027926),(1242,12282159176),(1243,136904768757953),(1244,109413689344135),(1246,59489240890729806887272203039627690025),(1247,1153061709319905485),(1248,14093884498192089145375),(1249,287236245327382478658266857508),(1250,886403456061535570322036416582),(1251,9445818456959444705440),(1252,9445746393866908729503),(1254,9445818456958974943392),(1255,2576138395792324455417543477428255),(1256,37783470270965980770877486),(1257,131947905556497),(1258,16711999717),(1259,140754200436967),(1260,115457101755155196991250463),(1261,1153060608667295932),(1263,1153061708313157822),(1264,1153027618216861757),(1265,1040432131183132807),(1266,8855256897381701705751),(1267,2576145825245948775514051426123793),(1268,108203214782563847118823462),(1269,140204713017569),(1270,2576145825245948775514051426197536),(1271,100616455241791),(1272,100615380787239),(1273,111225861386506744800010288),(1274,1157548814258847880),(1275,1080943079768596521),(1276,14130498728526183006240),(1277,111225344855152481691631633),(1278,14093884496544566927422),(1279,517249969260299925194123394567616422330397),(1280,8855301925678172479529),(1281,314474552120375782775898505247),(1282,14093884498194169970750),(1283,140200014921887),(1284,14093884498192089202719),(1285,12483739827),(1286,819741998432395327),(1287,633901773896658357116427010258),(1288,104465886920863),(1289,35062058795060036347797535),(1290,12282159156),(1291,107598678058758090038738980),(1292,591805464999363113123472277638),(1293,122060220457095),(1294,631424986754742959874925396127),(1295,123314603042287727034376258),(1296,7261652348470038079608838326902822),(1297,11806425149670160670752),(1298,314474553079777614144354091049),(1299,122060220211335),(1300,314470926191642825358326612016),(1301,131956831748201),(1302,869295345343127702),(1303,9408956492909435797708),(1304,1148557007630377119),(1305,1080990367291875392),(1306,1148524020133838998),(1307,1720444884026613847),(1308,1040432131183288470),(1309,1117015317564457119),(1310,981897982156210240),(1311,9372085521660843245694),(1312,4868370109736605151514842136567958),(1313,2576128491667288936085707345477676),(1314,981897982156013608),(1315,118209782030471),(1316,1711506404651393084),(1317,14020097521898996146236),(1318,968387732626989206),(1319,136353871552663),(1320,1117014767808692407),(1322,1148557009375576286),(1324,13134604256868827963428),(1325,9298163434072474353694),(1326,11437841578103627202598),(1327,77380661380308928101482672),(1328,139104932995304),(1330,15237870862240094011486),(1331,7932955736241568268447),(1332,118207567093831),(1334,122060220711095),(1335,2271899778577775274351287710793772),(1336,1724914395572043808),(1337,9371972915725428105374),(1338,1117010918779699359),(1339,15237582613718174720022),(1340,266401423530833523479219857332663364526229284976967724),(1341,1153060607593316540),(1342,139104865722574),(1344,9372080983420290474079),(1345,16712081639),(1346,17114800369),(1347,2941239),(1349,14093884496544365264951),(1350,1004420922859913246),(1351,140204444623079),(1352,140204444623017),(1353,999917328669073543),(1354,1148557009912316094),(1355,16712081601),(1356,1040449725516660871),(1357,1040449725516734599),(1358,108202698242201285109932073),(1359,1080983771162443888),(1360,292173496603584993957834391574),(1361,70126220951332925597876358),(1362,15436906723),(1363,9372081033455855206592),(1364,8412679160296561352741),(1365,16980582593),(1367,1121527164670107874),(1368,4686022490505305563183),(1369,2576175539736601708340871393149008),(1370,16980582625),(1371,17114800353),(1372,9335178533710866424028),(1373,756696557357809704),(1374,9445872513900143747292),(1375,138003609215111),(1376,126457663250569),(1377,17114800321),(1378,9371954918371362455710),(1379,14056855885013754445856),(1380,16980582641),(1381,118210789040294),(1383,1035946125889290374),(1384,10671497351),(1385,131957436235919),(1386,14093884491596093440062),(1387,118208238518407),(1388,1085497268072390820),(1389,140204444623077),(1390,9371954918370355814558),(1391,14093884498192559169598),(1392,139104932995301),(1393,111225344837137533896097839),(1394,136905171460325),(1395,14765711556),(1397,118210789040263),(1398,107598678099293235598630948),(1399,8892123371631763832968),(1400,4612194980714980483113),(1401,7748497031950191416761025542471732),(1402,115457101795695841719599151),(1403,1022576860013929463193266626622),(1404,1153045214564941983),(1405,9445881521099398504670),(1406,17114521759),(1407,9445881516150522241214),(1408,77379554422519023688474774),(1409,118211594469559),(1411,628946084029473669839953707174),(1412,8892344050210917433480),(1413,196266852524068),(1414,118211594543254),(1415,968374535937245319),(1416,8264997129567534317598),(1417,1148544913002610895),(1418,16643792983),(1419,14093884498192558989367),(1420,15101255839),(1421,886400735277397600362601693191),(1422,2039913),(1423,140204444549345),(1424,1387172460931506229),(1425,119860593524808),(1426,76775645023141753464889494),(1427,314473646569911867457222909990),(1428,16712081633),(1429,140754200355045),(1430,1153045212618539184),(1431,14899929286),(1432,122060220809351),(1433,11806353092075787255839),(1434,14899929223),(1435,111225344864159682556985361),(1437,111225344864159682557190192),(1438,118211594469511),(1440,9335137996365948010660),(1441,125359091237068),(1442,9408852908469007302810),(1443,1153061706366836926),(1445,1008926177124515936),(1447,1153045214564843713),(1448,131952066830448),(1449,11437553318590417379350),(1450,111225344864159680946511889),(1451,136905372475561),(1452,108203214782563847118413862),(1453,1040455223410442399),(1455,118211661512887),(1456,12886450351),(1457,111225861386506744799698991),(1458,292173496529775496914805170198),(1460,89464348029142593159110664),(1461,118209782366374),(1462,1121520014555537532),(1463,115759001155155279460483110),(1464,11437445230550093045801),(1465,8707908163813707710632),(1466,309519165997544756919495245870),(1467,108202919607636519171989555),(1469,16644300951),(1471,15089914069593136472110),(1472,250083535267882063511752671273),(1473,2150190453584401461496005454520324),(1474,1117016417277452433),(1475,9445818456959310102673),(1476,1117016417612955807),(1477,16644382857),(1478,9335178533710396661980),(1479,8523251546600273862791),(1480,123706400825479),(1481,139649319247998),(1482,623994323909329235073576566948),(1484,3023169),(1486,1148554259522642124),(1487,1121528257067221088),(1488,108203546837467422882717769),(1489,9408915964910768808070),(1490,5172633491494854327299237135769750),(1492,139648648274046),(1493,9445818456959310471328),(1494,126456051982423),(1495,105559626539072),(1496,13245334264205454065726),(1497,11806425167262682431505),(1499,1139547060267884750),(1500,115457101755155197461012511),(1501,105563787812928),(1502,1076464776828543126),(1503,71946818293835833033059999595735785478),(1504,1117024664284897353),(1505,124826276857169123925016614),(1506,557130448407167381873001414798),(1507,1117018055470555173),(1508,1040432130780553366),(1509,100616052662408),(1511,2576128490155799620174094575067180),(1513,105565935607980),(1514,314471832295536067992506245168),(1515,38387674710156541732233264),(1516,16644186249),(1517,1130507972356915350),(1518,2031623),(1519,139104932995303),(1520,1144014921337593982),(1521,10671546420),(1522,11437661439067005837365),(1524,1139532215585407016),(1526,68009715161141307633746065),(1527,539799287857172058024413675662),(1528,15302533317),(1529,950363987262095510),(1530,89464347903048400192700433),(1531,125908712800453),(1532,139103053660212),(1533,4564012633351515192303627590049927),(1534,1008859097451700277),(1535,11363649245956488470569),(1536,136343804420149),(1537,14765744324),(1538,11806488200064071442464),(1539,140200014823583),(1540,1400675013140848681),(1541,9445818439365111021737),(1542,1144019320927789214),(1543,93393799718821342795833380),(1544,1950114167545806889),(1545,14093884491596093415511),(1546,139104395993281),(1547,77380661420846272550281435),(1548,139104395993233),(1549,1144001726258471038),(1550,16644833367),(1551,92365487005736),(1552,1008898681346793512),(1554,6510272564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e0a186470d45 0x7662e583850d25 0xc17682e105ce 0xbb40a187590cb2) (w 0xa8417082e7053a 0x2ddc0ef41438006 0x1ac430d89010a13 0x1534260856d0d7a)) (q (w 0x11ac3518ab70cca 0x14c43e685e50b02 0x1c1ce8663044e 0xa8c27283690fe2) (w 0x172c34982a1053a 0xc17682e105ce 0x50c32a84670d4e 0x7645a541438cb2))) (q (q (w 0xbb417082e70286 0xd7a0a1c6590006 0x50c40141d98982 0xf84067804c8287) (w 0x143e1ec8b30809b 0x23e22c0c0d91179 0x119c43645cb817a 0x1a8e2d182028d27)) (q (w 0x1d3e2938b310545 0x19ca3acc0770ce5 0x31c4c447638056 0x23dc443860c8ed7) (w 0x6a405e82808c1b 0x2116289856c8fe3 0x20c2448c9051081 0xe14420489f920a)))) (q (q (q (w 0x230e1c28830917b 0x382470cbe103e9 0x3860a8817102f2 0x6fa0bcca8310b5) (w 0x6ac23385310436 0x16d43f1887110ee 0x40a0dfc5c30b7e 0x288c4b448f58856)) (q (w 0x38623a80e091ff 0xa5c3e48acb1061 0x10ec1588107021e 0x153c24f848f0872) (w 0x15bc10a850d0a26 0x1a0430d86bd0ada 0xea4113860d03b6 0x21a4080871702ca))) (q (q (w 0x117429880ef1012 0x15142e088710f1e 0x2aac43b89d510b6 0xa5e4d288410206) (w 0xda42e4838f147d 0x249c47a8475064e 0x19041b0854706fe 0xa5c1f9889f0206)) (q (w 0x86438b460d8a8a 0x21a407781da90d3 0x4c244fc2970fc6 0x38443881318356) (w 0x43c44f86170c06 0x1e3c0778b2b10b6 0x40408182970fc6 0x32c60d805881c3))))) (q (q (q (q (w 0x227e1f383648207 0x24160d5846704dd 0x38248fcaf110ed 0x25ee30688410b6a) (w 0x9401481030ddd 0x3840b88177037e 0x1e3c077881f0202 0x1cec0e6860d1082)) (q (w 0x250430888830e8e 0x25ec43b85310436 0xa5c3f180ef039a 0xda44d487ca804b) (w 0x24542678407019e 0x86c43881ab0202 0x21dc2df845311ea 0x1f2455a85450a8e))) (q (q (w 0xa5c3f1878f01de 0x582070c60d1082 0x269c43881038356 0x220c3188b7110b6) (w 0x1cec30888f71262 0x86c1b088d71282 0x9443b88310a62 0x210407081e712f6)) (q (w 0x1e3c14b87e30c1a 0x1f8a012c87501de 0x2e4c04340e1934a 0x6fe06781719752) (w 0x23bc30d88e90f91 0x26a457686650cfa 0x11e442781050932 0x9cc10d81bf0a8e)))) (q (q (q (w 0x21c443b853101c2 0x216c07785df156a 0x254c38b40e18c8e 0x151c23c884f0a66) (w 0x1cec3e48931039a 0xa5e03d88c2837f 0x4e414b8a7303ed 0x6fc2a3881f08f2)) (q (w 0x38442080ef04e6 0x4e414b8284837f 0xa5e2a28547103e 0x101e0f182270e2d) (w 0x303a306c54710e9 0xa2c45a84070932 0x5440aa817504e2 0x4f442781050a66))) (q (q (w 0x1f240e6860d08f2 0x191c42d80ef052e 0x6fc3f180e11082 0x2d5c4388875004a) (w 0x9443a81bf0fc6 0x4fe09f854681c3 0x38643a802501c2 0x72c11988cf03c5)) (q (w 0x23a20dfc8e11422 0x8640df87c911f6 0x2d437787e3035e 0x5c438b8ad1115e) (w 0x213c29986651752 0x11ec23c813910e2 0x38409f80ef0a8e 0x1faa012c02510ea)))))) (q (q (q (q (q (w 0x186c35c81dd0a2e 0x1264576867d0cf6 0x943d640e18a62 0x112c196837a804b) (w 0xca419683808273 0x7600e8aa2827f 0x19920b8c2bf1361 0xaaa0dfc37f0586)) (q (w 0xecc5d54271882e 0x8a4250856e8517 0x88406082808453 0x9c607a8270852f) (w 0x102a203c3d306c9 0x10c2225c3490b7e 0xf9c5fb44318836 0x19f430d8b208c1b))) (q (q (w 0x3407b821b0a62 0x117c0e6821b024e 0x1eb442784170a5e 0x2d410d861281ef) (w 0x291c04387ad03ee 0x3a403d81cb0732 0x14bc07b87c90322 0x25a42e0884f0fc6)) (q (w 0x151c1b0854508ea 0x1e3c40f83851062 0x13940bc84370526 0x43c48140f790ea) (w 0x5e622c841712ca 0x49c0bc82a90019 0x25520bcc53d039a 0xaa611f8191839a)))) (q (q (q (w 0x224a3a3c2210a62 0x2adc41f47cb847a 0x2ad443b48939212 0x233e44988411187) (w 0x1eac29986db17a9 0x27543c6884d0356 0x238655a82450c8e 0x6ac13c86db0f55)) (q (w 0x2e8442684790f1a 0x2bdc362862f0d06 0x114c470885915aa 0x20742a285470902) (w 0x2ad446783d1048a 0x249c52389f491c3 0x18bc57b885891d3 0x30413f884d0722))) (q (q (w 0x1bb44fb8b8104ca 0x14a411987390f1a 0x2384017802b0396 0x21c0fa81f7103a) (w 0x16fc38a88cf0d32 0x1b6c2a384530902 0x20bc3d583f31156 0x198c2a28b6d11d2)) (q (w 0x238439c4265956a 0x23a44178265019e 0xfcc2a28b6d1156 0x2162132cab50cc6) (w 0x213444189d516e2 0x234413b80f50c5e 0x8fc36d81a90182 0x22ac2a2427f8e2a))))) (q (q (q (q (w 0x2b4439c448187e6 0x25540d780b90dda 0x22ae11f81cd17ae 0x22ac299864d1099) (w 0x1c5433185df10de 0x120436d83f3119e 0x2d92455cab50f56 0xac39c808700ce)) (q (w 0x9fc3768ad101ae 0x120436d88ab0f1a 0x1eac33181cd0e2a 0xfcc4678539156a) (w 0x9fc13287c684ff 0x16b452f4265956a 0x12b423b850084ff 0x1bb61d486f88903))) (q (q (w 0x15aa455c9a50f25 0x14bc361888712ba 0x23463cf88cf8932 0x1afa470c23f031d) (w 0x174235fc47313c2 0x82c119856b1136 0x1afc0cd8291051e 0x1afe2a6852f0932)) (q (w 0x13d64ae84f5162d 0x43c22e8b591251 0x1dc2474c4c10a6a 0x1a0c47488f58c9a) (w 0x174436586270d8a 0x1e4c2da87ab047e 0x1e9c2d487ad0b86 0x1e62474c5450b7e)))) (q (q (q (w 0x28c1bb48fb88b6 0x146442880c9071a 0xcdc2b38b750be2 0x13ac0a781d905ee) (w 0x19743418b5507fe 0x1a541088221043e 0x63c46d86c30d8a 0x130429a85d115ee)) (q (w 0x1cc38e40a38356 0x28c119824503ee 0x1e8c3ca81070216 0x90c11c8b748147) (w 0x13ac2e88a37066e 0x1a1434a86c707fe 0x238c05184411202 0x130429a84370f2a))) (q (q (w 0x235a051c1ab0f32 0x9140f9871d0a56 0x1082064c07b0466 0x236c05a8087148e) (w 0x28c3cd807b0192 0x114c23c87710356 0xfcc47487910a8e 0x16a43d685bf0f4e)) (q (w 0x16d43d585c30f26 0x27543d040a38a8a 0x54409240a38146 0x1460cc80508193) (w 0x24b20a7cab70f59 0x2ca43d34199848a 0x21f444d897e8423 0x291c35342f78a9a))))))) (q (q (q (q (q (q (w 0x21c2018544871b 0x2b7a1c6ca15071a 0x1a9c44c869913de 0x25743cd87eb0d62) (w 0x1514455838d0806 0x15341de8791142a 0xe360a780a30f3e 0x22ac2a688cf162d)) (q (w 0x53c1de80a30f3e 0x35c5c3414f871a 0x10860d485ca871b 0x53e132814f0421) (w 0x1a9a108cbf106d1 0x9d43a0456780f2 0x1d2c15887a10b97 0x17c63a185670702))) (q (q (w 0x115413a88e31161 0x1e6c29b87a111e2 0x1e4c2da87ab0be2 0x53c2df87a70b86) (w 0x16a43d680a30f3e 0x23444e047a38a8a 0x28545f187910e3a 0x1eac2f8879b0a9a)) (q (w 0x1eb42e187930b6a 0x15142df87a70b52 0x2146051879f029e 0x153412288cf1411) (w 0x16d43d585f10f36 0x16a43d685c30f26 0x53c2a285bf0f4e 0x27ea0a7c0a30f3e)))) (q (q (q (w 0x1ae40d586d30d36 0x1a9c3f587710056 0x1e4c37c82210c8e 0x1eac2a684990b86) (w 0x1e8c2d487ad0b6a 0x1e9c051879f08c2 0x1c7445685450b7e 0x28e3cc8851029e)) (q (w 0x53e3ce83850f35 0x53a228c86b08a1 0xfe20a7c7990146 0x2b0c3c945f1911a) (w 0x214648487aa8f47 0x17ea435c0750e39 0x21ac49345fb8356 0xdfa435c3bd0796))) (q (q (w 0x1d04158887d8ace 0x21ac56a86c50d06 0xd842a384790f3e 0x21fc3d388510f5a) (w 0x22ae3d58c250f36 0x1c7404088630e61 0x8cc11f82450f22 0xd8455587931156)) (q (w 0x1e6c42887ad0f56 0x1e82431c437184a 0x1e6a431c8630c8e 0x17ea455cc250ace) (w 0xabc57087a711e2 0x1c741f7824505c6 0x1eac555879307e6 0x1e8422f88510f5a))))) (q (q (q (q (w 0x17ee3cc88630ee2 0x233e564847f0a8d 0xb0c2fd83e717ee 0x2c345fc83690d4e) (w 0x21ac455892706fe 0x21443d6886306c2 0x17ee612879b0f56 0xb46313868305a1)) (q (w 0x17ec3d5c0a30f39 0x21461fa81f88bf7 0x22c2431c1b50209 0x1adc4808679059a) (w 0x1e7a166c4170d62 0x221c44c897f15e6 0x2baa455c6690cce 0x153445548d18586))) (q (q (w 0x9cc3d148ab8bf6 0x236e4ef8aae8f47 0x1b123d1c7a30f51 0x14e42c386cb05a2) (w 0x142c033892685a3 0x2dd44ba8ab28a17 0xef41df83c70a16 0xb4412682490f2a)) (q (w 0xf1e3d385fb0a9a 0x10ec28d83611379 0x243c3ab86c50d06 0x43c29c85fb078e) (w 0x10f42fd86ed0f4e 0x2a5c3d187ad0f52 0x2a5c47843c78f52 0x1eb43d48437078e)))) (q (q (q (w 0x17044eb43c78f46 0xdfc568829e8a17 0x1c740d680750da6 0x21ac37682f7016e) (w 0xd041c2879b06c2 0x1e8c3d687430f32 0x142c3d384990a5e 0xf1c3d089d50f3e)) (q (w 0x12d21e3c7a90bf6 0xf2c38e82570102 0x275415744b5877a 0xe3c29a8c030f42) (w 0xfbc1fc88ab05c6 0xd844938b0d0dda 0x1b4e2fd87ad07e6 0xd0436980bb0df1))) (q (q (w 0x12d403d80a10f32 0x1e443d187ad0f52 0x2dbc2eb46d3878e 0x111c3d088f10a6a) (w 0x41c2a3837f0562 0x95c51681f70a56 0x12d403d86d30e3a 0x1e443d187ad0bf6)) (q (w 0x10f427287a9078e 0xf1c54b87a6878f 0x27543cf43c78f52 0x1e9c22e84630f42) (w 0xf1c22985490b82 0x23ec3d043c78f52 0x1e6221ec7a913aa 0x10f621e879f08c2)))))) (q (q (q (q (q (w 0xef459a82e7050d 0xd041c281e50f36 0x126432387a10f32 0x1eb42a687430f3e) (w 0x1dc43d485fb0f46 0x1ea4326843d078e 0x1e9a0f2c3c70ee2 0xf1c3b881e516ae)) (q (w 0x69427841e58f52 0x7943d543c788ce 0x27e443d41e58f52 0x2fdc256829a887b) (w 0x1a9c161887c8537 0x111e492837c8587 0x1421c1c0810705 0x17544404051865e))) (q (q (w 0x2a2a25ac323063e 0x1d41b246a7847e 0xba41e982868da7 0x17de06b85f68e3b) (w 0x130448088990d15 0x10e624784388d17 0x165a061c3470185 0x16944a4422d845a)) (q (w 0x8b62d2822c8e87 0x1fd23cdc88b0d4d 0xb7c56e43bf877e 0x13541f48a548f47) (w 0x16e015805a8f57 0xfa435c5a1137d 0x218c0a3487d82f6 0x171437348638292)))) (q (q (q (w 0xd8458646e7838a 0x1ea454287ac9117 0x1e7c1ff88f49157 0x23c0468499091e) (w 0x1a6c04d856f0452 0x19a433585ef110e 0x116c1a083f90ce2 0x1e843cc88ab0f4e)) (q (w 0xbcc37c82c30442 0x1eb44608447017e 0x249c1de836b0f2a 0x1e741b086ed0ace) (w 0x1e4c3d485fb0146 0x159455342c383ca 0xb0c2bf81e50146 0x7da223c7a90bf6))) (q (q (w 0x252c3c886b114ca 0x1e7c29a852f09ea 0x2a0c23a87a107ea 0x8842fd854d0a8e) (w 0x1bb416184470df2 0xdfc58683bd0f3a 0x17ec49380a30f26 0xd842b387a903ca)) (q (w 0x2cbc59a829e8147 0xb0e3d182ae83cb 0x1cca223c5c50515 0x244a2b3cad513e2) (w 0x65c49c45fb8abe 0x65e2ac859910a6 0xfc02e45998b42 0x19dc44387e6807f))))) (q (q (q (q (w 0x19ae2308b548b43 0x1bb65dc89a30e81 0xf3c2b482fb0c11 0x243c2c3856b0ada) (w 0x186c44c86bd146e 0x1cce2a685370c22 0xdfa3c8c075115d 0x19ba3c9cb0d1582)) (q (w 0x1ec441547958286 0x27dc500479d8efa 0x10b65fb842c8f3f 0x1a4e3c586931035) (w 0x1e861d683b31489 0xa5a103c1d5040d 0x16fc59547a78352 0x9e40b4856a8f63))) (q (q (w 0x33c5e54169843e 0xeb41d98748843f 0x22ae05c88f88fcf 0x23060e6824f1275) (w 0x1a8a3acc07b0eb1 0xf9c36946a387aa 0x238e0688bec8da7 0x15da0acc0d902b1)) (q (w 0x11a417c45778a62 0x96e29c825a85f3 0x12d21b6c53906d9 0x121c22244b587d2) (w 0x4e615f8138888b 0x2c3a0ecc45b03b1 0x122408648e980ee 0x23c622d8af6821b)))) (q (q (q (w 0x9c21c8c41b0721 0x14d4345427188b2 0x1f603e8bfa8d17 0xb5a166c4570599) (w 0x14e403442d794b2 0x16b42af8c1680d3 0x135e13084d691eb 0x14842b0818d0899)) (q (w 0x15861a48330831b 0x1a7247cc5ad1219 0xa7e14f82a11606 0x23ee2a783890ad9) (w 0x1a92481c54d12fd 0xd3c591491580f2 0x2415549258696 0x6144a08133001a))) (q (q (w 0x3d420b81cd021e 0x4ce1ed8b308013 0x27220c2c5b913b5 0x1eea1f8c3dd07e2) (w 0x1f1c3e487af0b96 0xb7c55f84d89263 0xf5c2b149418a46 0x158e25a841287af)) (q (w 0x252620783010825 0x1a1431386c70f35 0x18ba3cdc23f0d12 0x11945b4495d8d16) (w 0x25d622e89f292d3 0x119443785431099 0x134446d454388ce 0xe1440e48db8b4e)))))))) (q (q (q (q (q (q (q (w 0x25fe132883f12f7 0xb5a4c4c0790cc5 0x19a433386771132 0x26c60d7829685af) (w 0x10ee262810b0875 0x126419d85ed0945 0x28e051814e8947 0x1ea20a7c23f0885)) (q (w 0x12841e340a38146 0x5fe0bf830c878f 0xeda186c2e90bf5 0x3b6178807501da) (w 0x18520e3c32b038d 0xf7c4e3432b8a9a 0x110e1ea8580876f 0x25ba2f6c5b91215))) (q (q (w 0x29ba2fdc63d0ffe 0x161c18d88ed15ea 0xfa4517463d90f6 0x242e4e2899a8fff) (w 0x20624b7c0791531 0x18fc15e49bb952e 0x26f620e87b6857b 0x2a7a4dfc3e506c9)) (q (w 0x20c3ca49c5875a 0x5400981f68107 0x15de2bb88ec938f 0x1382248c3a50921) (w 0x10c24e5c5c10b56 0x276e235841b172a 0x7c05849dd8202 0x6ac276828093bf)))) (q (q (q (w 0x12ec5b944ed8682 0x27862da83ae8977 0x20fa4f8c5171071 0x1e414f49f384ca) (w 0x2a6414f49f58006 0xc4fa89f986c2 0x27d41c287b693eb 0x28a4fac7b50f72)) (q (w 0x170c3d789fb95e2 0x27d455a85450f8e 0x27543dd87c30ee6 0x262c3e649f58c8e) (w 0x15142e18a018eea 0x195400587da9423 0x1ae430d869b16c6 0x114c3c78a4b0d7a))) (q (q (w 0x86c3c28547156e 0x191c0518a1115e2 0x25a2508c4990132 0x1345834a158052) (w 0x195c09189e3002e 0x1cb410f8bc902a2 0xc4fc88231156 0x1c244fa8ab7109e)) (q (w 0x22ac3964a2d93aa 0x28b403d80731046 0x27d455b884f0e12 0x26943ea81ab13aa) (w 0x191c4ea8a110f02 0x27c64f881de9157 0x28463848af10df9 0x1c42455c8ab04c9))))) (q (q (q (q (w 0x91436786310956 0x1f72516c8710436 0x1e2455b8a2d134a 0x28b60018b5b0e6a) (w 0x28be07a88f703b5 0x1cd403989e30cdd 0x1f741f98b9f1326 0xd84415852b134a)) (q (w 0x1f7410d8a2f0d86 0x2d4439a49e3934a 0x20ac3748993146f 0x1c441aa8a3f8f4e) (w 0x28dc37443fd87fa 0x28b451f8710946f 0x1f741fe8369054a 0x2e7c3c489e3134a))) (q (q (w 0x18c4361854507e6 0x1f7410d8789145e 0x28c1328963134a 0x275445587891092) (w 0x20621fec9f50c8e 0xff441d88ab870a 0xc03d89f893c7 0x27d44f1882b13f3)) (q (w 0x27e64fc89f493c7 0x1df2516c3851045 0x207251fc77b070a 0x1c0a529c81115e2) (w 0x48c4f74a5590ca 0x26d43818143127e 0x207440f83c30a6e 0x26d64068aab1586)))) (q (q (q (w 0x26d43e7813b14a5 0x86438249b5901a 0x294e05a8a2313df 0x18cc36f86011429) (w 0x1cc2678a530196 0x6ac07a85030e52 0x1f44484883113de 0x2bc441749ef8276)) (q (w 0x27bc1c28a158fa2 0x191c4fc89b512c6 0x28b44fa89e313aa 0x191c4fa89f9136a) (w 0x1c124b1c9e313aa 0x2aac41787cd044e 0x24d24f7c9b5070a 0x27e44f749358932))) (q (q (w 0x278c4ea864713ea 0x27544da8a2d12c6 0x27e44f189f50c8e 0x258c4fc8a3e92c7) (w 0xdda4b1c0a30c8e 0x1ecc52549b5859e 0x16ac4208707044e 0x27cc57884990fa6)) (q (w 0x27e42a288210276 0x14cc3bf80f508c6 0x191c4f188330146 0x2a0c4b183fd13aa) (w 0x118e0be84bc87fb 0xaae0e680f50555 0x12f605181cd0d69 0x144c4eb861511fd)))))) (q (q (q (q (q (w 0x28bc15588710c62 0x207c23280f50d6a 0x185606283fd039a 0x125c27984ed10e1) (w 0x2b94595842f097e 0x1854427841b08d6 0x28c4348717018a 0x1f8c420881f004a)) (q (w 0x13b6323878e885f 0x230a217c2a5085e 0xf4c5fb884f15e2 0x1f8c3b781e502e2) (w 0x28c21789a710e2 0x4ec48f417186ce 0x27541b3c12d109e 0x21c43f181711062))) (q (q (w 0x13b4051842f134e 0x10be4d2889082e3 0x5444e544ed82e2 0x11ac57289db0272) (w 0x142c1b080250836 0x2a6c33241398b6e 0x170c09c82af0f46 0x20c41b081e50a8a)) (q (w 0x4e63b7817109da 0x5c61b08641037d 0x1eb432383670f1d 0x170c3f181711062) (w 0x10c42a289a710e2 0x207c45e80250272 0x15ba012c1711062 0xfb424a41399112)))) (q (q (q (w 0x6fe11e895482e3 0x2d4a1b3c9850aed 0xef4033858b0c42 0x10c611f837b06fe) (w 0x20ea276c0790f29 0x89c38344f3934a 0x20cc051877f0f9a 0x11bc23584f3134a)) (q (w 0x27ca2bbc6470a8e 0x103a2bbc5771556 0x33c38c83dd01da 0x3b409d87d081db) (w 0x3b63e988a91656 0x107c3e682271421 0x54427081248b6f 0x11ac5dd89dd064a))) (q (q (w 0x79c2db87d50836 0x1f743ba80cf07fa 0x286406443258b7e 0x1f5420d846b0976) (w 0x1bf402682270f9a 0xc941d683b3147a 0x1f743ba83fd03ce 0x2c642a280a30b7e)) (q (w 0x1f4c39080ed13e6 0xff4012823f049e 0x2e643a940c98466 0x4ec4f940ed9362) (w 0x1c6c39a872915e2 0xc961ed83e30e5a 0x86c3e689d51065 0x167c4f9877f0fa6))))) (q (q (q (q (w 0x1b8225dc5a71076 0x1cac13680cb01da 0x151425d80a284db 0x191c0648ab70977) (w 0x15dc25d40c98aee 0x139455344bb8c8e 0x13862b284bb0aee 0x129a0c5c1cd0315)) (q (w 0x1a340a6819d1702 0xbec18d86090c9e 0x53658b85870712 0x6762708a831075) (w 0x28c253c1cd0609 0x151c235883309c3 0x1dfc1fe86cb0c36 0x151c235813a8b6f))) (q (q (w 0x5ae0b58a788c2b 0x5ac33e861b09c1 0x154c26484c705ca 0x16242c585050a26) (w 0x20cc49383bd04b6 0x254229846b101e 0x245429c883703ce 0x1854410854707fa)) (q (w 0x2f7c41d80250b6e 0x2ffc051416b8efe 0x18c447b89d51066 0x6ac1fe816b04f2) (w 0x1dfc3e98bdf1076 0x191c25d819d13e6 0x9da0b5c0c90aee 0x67605a80d713ee)))) (q (q (q (w 0xf6c19287cb1055 0x220c318819d081e 0x21245ff861111ee 0x96e1fe85a9151e) (w 0x252c524814d1071 0x15340c586bd0d96 0x7340f380950a72 0x11420a6c5310436)) (q (w 0x2a7a18fc4db063e 0x104c4a484b50c0a 0x16a429f882b07b6 0x252418f89c4864b) (w 0x2794415431f8826 0x41c18f83db07c6 0x674192894503d6 0x184447b88830c62))) (q (q (w 0x79c12d884917fe 0x2a3c2d4821b039a 0x2ad44f9814d004a 0x10dc1fe80c90c8e) (w 0x942d48b2b02d6 0x27cc1fe8437029a 0x676064816b156a 0x5ac0ce89a70f11)) (q (w 0x13b43a5419d8c8e 0x6760ce80a284b7 0x28c18fc21b0919 0x2ad44f983fd033a) (w 0x920cec0c902d6 0x5ac0ce8325956e 0x2a3c1ed825a833b 0x14e429f80250fa2))))))) (q (q (q (q (q (q (w 0x674500445187fa 0x1f72246c5770c8e 0x5ac0ce848d134e 0x12fc593448d8aee) (w 0x5441c88125020e 0x1ec458f802513ba 0x12343ea841b08d6 0x159406483fd03ce)) (q (w 0x5ac323819d08a2 0xc92064c57701ce 0x28c0b580c90a9a 0x32455a87e08193) (w 0x3262bb816b033a 0x1c8405d824f0be1 0x940338075077a 0xafc5898b0d165e))) (q (q (w 0xe741d883b9147a 0x4961b080c907fa 0xd84573896f0539 0x3245d787d082d7) (w 0xd04092816a833b 0x1f8437e819d0f9e 0x4963ee80e70192 0x1f5405186471401)) (q (w 0x49609287dd13aa 0x4920cec58f04b5 0xe3c0b541259506 0x89c4998288864b) (w 0x1c6c05187cd0416 0xe740b543918e6a 0x186c35e856d08a3 0x82c05181cd03be)))) (q (q (q (w 0xff41c880cd0512 0x153428580030c8e 0xc1437b43918a5e 0x1b2c30d81cd127e) (w 0xef4051853910f6 0x8cc182c00304b6 0x3241fe850b0c8e 0xd0422880b6891b)) (q (w 0xc39a87270932 0x221c1b344bb8a5e 0x1224263839f074a 0x268405b86f90d2e) (w 0x14bc2a6893509e2 0x2b440a140b78932 0x2de0cd80b712d6 0x2dc1b08a9b0cdd))) (q (q (w 0xc14126825b077a 0x12341c8819b0976 0xc32381e7012a 0x3241fe85390a16) (w 0x293205bc54708a6 0xc228424d80ea 0x28c49f871084b7 0xbdc12785390a16)) (q (w 0xff406483cb04b6 0x2a6c0a140b7816e 0x24fc38442f786c2 0xbdc396824f0796) (w 0x32405b88490146 0xff429c850b13aa 0x2dc5618024816f 0x2ec16b83f8816f))))) (q (q (q (q (w 0x1ce429c824f0e2a 0x2b0c17b80251502 0x28c07a853304b6 0x21342a1886f0682) (w 0x275405b881d0f1a 0x79c04a8aab0a16 0x256064864707fa 0x324555897b105d)) (q (w 0x1c0a05bc125012a 0x1dec0e680f50656 0x204406483fd0146 0x2b0c01289d50c8e) (w 0xb5e561812484b7 0x2dc12d83850191 0xcac382425b824a 0x96c05181cd1552))) (q (q (w 0x275404a864707fa 0x2dc06482d7004a 0x19c5864095824a 0x2b9c16181e4816f) (w 0x3244ea88cc824b 0x16e065805a84b7 0x15ba0a6c23f0299 0x275441142c38d7a)) (q (w 0x236c012425b84b6 0x2541fe8233047e 0x27ec41542d788de 0x254323877d1506) (w 0x27ec60f430584b6 0x25406486471156 0x20e212dc30504b6 0x96a182c52f1286)))) (q (q (q (w 0x314378425b9506 0x1722195c0c9012a 0x3241f9854502e2 0x159404a827301ce) (w 0x96e195817184b6 0xc7a0a6c5650299 0x1914393432b847e 0x18d4572869b097e)) (q (w 0x86c5788a230e5a 0x191c38d81ab0192 0x5c439a80a3012a 0x86c0df417184b6) (w 0x6fe05f8531039a 0x2540b883fd0146 0x21320b8ca830192 0x2caa12dc1711212))) (q (q (w 0x2a3c12d8ae5033a 0x67604a827301ce 0x213412dc13b1045 0x5c4323819d13aa) (w 0x26b426e872c833b 0x7a40f5810700ce 0x189c44c85870a2e 0x241434f8695016a)) (q (w 0x9cc0f384671676 0x1db4194823f0a72 0x67401280c90356 0xd9e25f83fd012a) (w 0x16341e184951019 0x11ac00e84dd016a 0xd9c40887270836 0x39c0f381ab0eda)))))) (q (q (q (q (q (w 0xff411f864704e6 0x32404a819d004a 0xd9e194832d097e 0x741c283810ef9) (w 0x1e043bd841b08d6 0xff432381e706ce 0xd9e194832d0192 0x17401f817712d9)) (q (w 0x20aa01fc19b13ee 0x2d42c683c3049a 0xfc3b6873509ba 0x26b400e8aa3002a) (w 0x1e24424841b08d6 0xca4191836710de 0x79c25f84d3065e 0x8fc0b8864704e6))) (q (q (w 0x2540ce802507fa 0x222a00ec2df0192 0x1a443178a7700ce 0xafc126872d0796) (w 0x21240d5813b1046 0x2b94426878117be 0x5c41fe8647003a 0x32404a819d004a)) (q (w 0x208c1dc816a803b 0x191c42685e50276 0x5c404a827301ce 0xd9200ec9d5003a) (w 0x18bc53b8067064a 0x1b4c39683cb0d22 0x941fe827301ce 0x6ac00e80c9033a)))) (q (q (q (w 0x5c44268bdf1092 0x96c3238781012a 0x27540b88647109a 0x14cc4a98714803b) (w 0x28c07a81cd05ae 0x2540b8801d0f1a 0x9606483fd0c8e 0x9443786b50e29)) (q (w 0x743c680a3039a 0xff4323809502e2 0x167c0cb40258192 0xd844b78794807f) (w 0x5ae0128bdf01cf 0x1df441584bd0e09 0x191c1fe841f0276 0x2f7c00e80950192))) (q (q (w 0x223200ec16b004a 0x85c3c6402580ce 0x88438240958eea 0x143ca40c98fa2) (w 0x5c64e986e882d7 0x2dd20cec0050ff5 0xe3c0b54217898e 0x15642cf830b0af2)) (q (w 0xec41dc816a849b 0xb5e1de892684b7 0x127c1d184c70fe9 0x19ec35e83048617) (w 0x14c40ee86170c36 0x226c52541dd8436 0x88420e43058bae 0xcbe2a68958864b))))) (q (q (q (q (w 0x13ac31f81670ad1 0x1a6c16385d115da 0x1ae418988990cf2 0x240c45186b10d6e) (w 0x130413a84170a6a 0x59e2a684550932 0x9d62e180d90d7d 0x69c44c8485022d)) (q (w 0x11cc00786b10342 0x86c2e588390d5a 0x130413a87cf02ba 0x206440888e70a9a) (w 0x1e642ef864d04ca 0x2054409881f0a6a 0x3e55b812d003a 0x69c24e80f91385))) (q (q (w 0x4c60878130858f 0x2912189c01f0ca9 0x2fdc1b4436587ca 0xc321c8c7a106cf) (w 0x1c6a186c01d07aa 0xef41e5892700ea 0x1d6c35888990b0a 0x153451f86f70146)) (q (w 0x2b0c3c785350982 0x26943bf801d0f06 0x2b9a1cfca970f12 0x114612d83fd97ee) (w 0xe7e1cf8aab0f19 0xfa444083291271 0x166443583648653 0x1bda1b2c73f0f56)))) (q (q (q (w 0x2e43a3446b8172 0x1dd41cf878a88df 0x4cc37b878f08de 0x1c6c1b087710caa) (w 0x12262b2809488e7 0x171c260801d0f05 0x17a2246c78f0f12 0xd342f6408d811a)) (q (w 0x1d7c1568780892b 0x16141ce849115ce 0x1ddc35e86cb1296 0x153400e87830a6a) (w 0x249c1de88df0472 0x1c6c15487730102 0x1dd4298821b12c2 0x72c42844bb873e))) (q (q (w 0x8cc25d861b03be 0x26cc49383bd11be 0x7415487730102 0x1c6c298821b05be) (w 0x1e34542878f12c2 0x1bda25dc39f0eea 0xe7c3ba84bb018a 0x841bc44bb8146)) (q (w 0x1ec1aa89070702 0x1acc1a088d286f3 0xef41d480c50ef6 0x1dc432a8b350dee) (w 0x122425d87890eea 0x177225dc78d073e 0x12ec51f44bd8a62 0x1e3c4b0871a8977))))))))) (q (q (q (q (q (q (q (q (w 0x2c3452283e507ce 0xd8432a8b3100f2 0x1e3460f877d0ee2 0x12ee25d839f0eea) (w 0xa1e17483e5050d 0x7da26dc3eb1489 0x137606780731576 0x1da4062851712a9)) (q (w 0x612270c5310432 0x72c0ef41858962 0x5642d884b489db 0x1ff400f87ee8a17) (w 0x150e236841b164a 0x173a2a9c0f103b5 0x269441645778492 0x163e34c86728b0b))) (q (q (w 0x1e2a2dbc75903ee 0x18c44d845cf9446 0x288c25e86308bbb 0x9140d7843c8bcb) (w 0xb7c3f383fc887b 0x24fc05145ed85c6 0x292c42585ed107a 0x17b643d86c3110e)) (q (w 0x2f0a286c50d0e1d 0xc043a445f18786 0x2b1c3ad438f871e 0x43c4bb46058752) (w 0x288c10c80a28c2b 0x1f143cb8a388c43 0x226447b88dd09da 0xe2c140862f0c62)))) (q (q (q (w 0xe2643a82190712 0x78c07d8bdd0bb1 0x18c42f488f70122 0x15540e7827d0c5e) (w 0x182416e82e50ad2 0x864299880110c2 0x14cc1c4849d05f6 0x221c4f8409190ea)) (q (w 0x2fda16ec53111ee 0xd844978b0d080e 0xe261ed856285cb 0x7340f680a51289) (w 0xe2e0788816814b 0xf6c0ac83010b01 0x27345db841482b3 0x73410c8aa08603))) (q (q (w 0x16fc50a882a89db 0x43c1fb45558b6a 0x32c3b18bca87ef 0x28bc318876b0dbe) (w 0x15142e484751046 0xfcc10d856504e6 0x2584394857f0a8e 0x20b43be83f70f6e)) (q (w 0x209400e882c8ac7 0x2aac41745638ac6 0x176655b88308ad3 0x15122f4c9a50fa1) (w 0x9cc411877d0aaa 0x1d4c2fb86de8aab 0x86c24c82dd0d2e 0x3c55a8759105e))))) (q (q (q (q (w 0x17622fbc5df1056 0x20942ef882b02ba 0x9942fb87b7003a 0x28c41688230aaa) (w 0x14322aac82d0bd2 0x176631182d10d0a 0x177e11f89470982 0x17a6087823f05a1)) (q (w 0x7dc39480cf0b1d 0x3240c78233048a 0x13042f487b70eb2 0x20ac2a6845d0356) (w 0x16a42df882f1062 0x16143e885450b6a 0x20b400e88250efa 0x155641685550c9a))) (q (q (w 0x1724149c2931059 0x15142bf85650aaa 0xea41614585905a 0x14c40ef87050c36) (w 0x11e441588230932 0x208441685471522 0x28c10d81cd0aaa 0xb0e3e885851062)) (q (w 0x9ba2c2cad10ce5 0x1c122c7c1af018e 0x1b7c2c2872910ca 0x1554410858f0bef) (w 0x242441884c1047e 0x20bc43f882b08b6 0x28c416801d104a 0xb0e40682c30fa2)))) (q (q (q (w 0xfe41e08237091d 0x16143828729018a 0x1d4c27480f90dbe 0x19e434d866d0846) (w 0x1adc35c86bb0c72 0x24642b782a70d7a 0x14cc22b84170fd2 0x20ac1a084990436)) (q (w 0x193441187d10526 0x20942aa8821101a 0x1c12149c82d003a 0x155441082930752) (w 0x9f449087048527 0x121415b8117030e 0x240444c874113d2 0x2d5434f86950c72))) (q (q (w 0x208441381af018e 0x203422b8417025a 0x130416385350a8a 0x20ac00e88251062) (w 0x242432688230a66 0x20b4149882f10fe 0x17dc3e885550586 0x20c43e885551042)) (q (w 0x20b4149882f1212 0xea455940c78146 0x208440687050682 0x14bc2d588310aaa) (w 0x7441284550932 0x20b406385c11056 0x20b432688230a8a 0x31e063882d0ad2)))))) (q (q (q (q (q (w 0x16320c3cac91059 0xf2c3e882450356 0x209426080c70efa 0x1554410882d003a) (w 0x20b40c3882b1556 0x2424418427d816a 0x20bc13e882d0527 0xa9e561882c84fb)) (q (w 0x131426189ff0e09 0xd0459d8867056f 0x18d4443869b101a 0x14c410d8a230c62) (w 0x155441080b50fd2 0x6ac00e882508ba 0x1df413e82a70fa2 0xa9e051882d018e))) (q (q (w 0x20b21e0c21b122d 0x2a14415448f950a 0xa9e41682a70b0b 0x18141a383431375) (w 0x1f4406a87050dbe 0x2d4063882d0ac6 0xa9c329883104fa 0x28c2aa88210142)) (q (w 0xfe41a1880c84fb 0x2d414b86370cda 0x1df406586df0352 0xea406687d1018e) (w 0x208413e87290e0a 0x158c05142a78aaa 0x208406687d1018e 0xd1e13e87290aaa)))) (q (q (q (w 0x169c56981950165 0x231c29281d50b3a 0x20c45038269118a 0x20b400e8073068e) (w 0xa9c1de827d0e52 0x4d4014880c8167 0x180400e882508ba 0x16140d482970c66)) (q (w 0x209430a8831021e 0xea406480b5003a 0x1c1405987b7105a 0x31c3be80cb0dbe) (w 0x9f439480cd0fa2 0x233a059c5551042 0x20b4059882f003a 0x301c41840c9818e))) (q (q (w 0x41c08784c10f6e 0x180434d879d07fe 0x8643b586330c6a 0x117c38280cd0fa2) (w 0x1df4014801d104a 0x32c36f8343018e 0x1554410827d0e52 0x20bc0648ae11056)) (q (w 0x2034051882d0166 0x32626083fe8167 0x1a7c31c86210e09 0x20ac1a084c107fe) (w 0x74412880d030e 0x31c3be85551042 0x3143824187905a 0x15544108187032b))))) (q (q (q (q (w 0x20aa0c3c82d0526 0x1df44118a15091e 0x20bc2b1883104e6 0x31c2aa8821030e) (w 0xa4e47b841c84fb 0x31c3be81951445 0x13c20cac5551042 0x221c34d8b3b056e)) (q (w 0x1fa40ca86310c6a 0x86c298801d104a 0x20ac0d5880d0682 0x20bc2b1883115b6) (w 0x20b42aa8821030e 0x61e063877d04fa 0x20940c3845f1019 0x31c3be882d003a))) (q (q (w 0x16dc4de40c78146 0x7441285d10466 0x1f4456188310166 0x20aa059c82d018e) (w 0x186c44c80b3152e 0x89c3ad86bd0d62 0x20c405185551042 0x20b406387d11586)) (q (w 0x43c2ec8b708167 0x1f440598568830f 0x2ce382882d018e 0x1aca063c10f12bd) (w 0x10ec380419591a6 0x77c07880f30a36 0x67c571427d83b6 0x89c1d484bc833f)))) (q (q (q (w 0x6761b1819c852f 0x104a153c21b0bc9 0x291215bcb9d0b62 0x1b621a3c9cd0516) (w 0x344206443b810a 0x158e2d68afe891f 0x2fa226dc3e709b5 0x19521b2c3650f56)) (q (w 0x1fe1b0837f00fe 0x2cec368819b00b9 0x1d04480869516aa 0x115c1cf87750982) (w 0x1e2222bc01d0f06 0xbfc3c084571592 0xda400b830917ee 0x1dfc3c78be90592))) (q (q (w 0xfb41f383eb09b6 0xac43bd836107ba 0x1e2c00e807f038e 0x115c189837c88af) (w 0x2ee203fc36100fe 0x2dfc051431391aa 0xfe427486a10d1e 0xd0413d81a1034e)) (q (w 0x15943c280bf04de 0x130451582450ef6 0x1b1c34d86cb0c72 0x1e245dc86c90cda) (w 0x2cc41de801d0f06 0xe7c3ba83610caa 0x68603f871b0f16 0x1dfc4f0850f0721))))))) (q (q (q (q (q (q (w 0x1e2c1b0841f0342 0xac459e41a18caa 0x1e240d087810dda 0xe7c3ba801d0f06) (w 0x2cc41de807f0e36 0x1fe1b0878b0caa 0x1fa0d0c0791619 0x11fa03fc78b1592)) (q (w 0xa1c45f83e908a2 0x2cc403f878f06ca 0x1e2c1b0801d0caa 0x69e55b878e80ff) (w 0x1e2c03f84bb0efe 0x147c239877284df 0x1e341b0837d00ea 0x1e2c03f84bb0efe))) (q (q (w 0x18e44c8834686cb 0x11fc24486cb0b7e 0x9141e9839110f6 0xef41ee83d90e36) (w 0xd841cf877506ca 0x1fc25d877f0f1a 0x743c1826f0a6a 0x1fe3c585470f16)) (q (w 0x186c39986bd1309 0x28a137c5310a9a 0xe7c3ba877302ba 0xd1e3c5801d0f06) (w 0x14ec2c3823309b9 0x13042a6807f0efa 0xd1c3c5801d0f06 0xd9628d81de868f)))) (q (q (q (w 0x1b14341877b03b2 0x28c298826f068e 0x1e0c3bb87850982 0x1df41cf8775003a) (w 0x2be21a3c78b00fe 0x104a1c8c78b0b7e 0xe443d08349019e 0x1e2c1a387890b7e)) (q (w 0x15943c5839f012a 0x1e2c132878b034e 0x8f403684ec834f 0x1e241e8843c868f) (w 0x1e342d485bf0f1e 0x1bdc10c8ab50a8a 0x2d406b80a30da2 0x1df429d839f0eea))) (q (q (w 0x1e2c00e878300fe 0x9ea1c8c1a70e36 0x1b2c31c82450912 0x1e3403f877d1326) (w 0x11ac3c5839f0eea 0x103c2da85a90f1e 0x1e2c1cf87750722 0x29c21c8c1a70e36)) (q (w 0x1e2a22bc993048a 0x1df422b878f156e 0xe7c3ba80b900fe 0x1bdc04a878d0f16) (w 0x69c38d8391076a 0x4ea04ac78b073e 0x69e2d9854108ea 0x2543bf807f147d))))) (q (q (q (q (w 0x1e2c55a8c20812b 0xe463bd807f0efa 0x77a235c5450f15 0x146c28380a30436) (w 0x1a0c3bd8a2b06be 0x243c36586c50c36 0x16a42df848d0f1e 0x1e3425d877f08d6)) (q (w 0x14ec04a83bd0722 0x1e0c3ba807f0efa 0x1fe3c5801d073e 0x1efa04ac2431051) (w 0x148c1bd840b1282 0x52c18d848486f7 0x7438e431b94de 0xe7e1e987488723))) (q (q (w 0x1d22235c4b302d5 0x11ce1da886b0832 0x6ca242c0cf00dd 0xed453d857901c6) (w 0x16d460087de81c7 0x124051820b01c6 0xb0e02482c28367 0xdca244c1cd1245)) (q (w 0x11c030834f033a 0x1bac01885f51006 0x8fc13c819b035e 0x1214208886d10ea) (w 0x10461da8737019e 0x28c20885330911 0x284a208cab51096 0x1044051884b0a66)))) (q (q (q (w 0x1f7c1618ab50366 0x15520d9c049156a 0x65a0d9c1b30276 0x168c4f584b3173a) (w 0x306460e4197876a 0x1f7c1a387a88587 0x2d42428737182a 0x11cc479806f0e26)) (q (w 0x104660e85b90be6 0x2e3431788990c15 0xed403f813b0fe2 0x2f4c071448987a2) (w 0x1224477808b1352 0x28c10c80851006 0x21d447984110f8a 0x1bac2f984730e26))) (q (q (w 0x16e403787df0e6e 0x307460a84850586 0x131c04880368117 0xbcc27888750992) (w 0x2f043b0866b08fa 0x200442585fb06e6 0x17ac0d7834510c2 0x261c31a869b0c62)) (q (w 0x28c389821910da 0x1f7c40188ef0466 0x23c442b40378092 0xdc0cb854310ea) (w 0x35c37589870c5e 0x2e440438737016a 0x23bc5c589970466 0x200c3cb808b10da)))))) (q (q (q (q (q (w 0x28c3ef87130432 0xdac60e87c50092 0xbf422240378ece 0x92c04a80570ff2) (w 0x226447b85e70bc6 0x9141e883450052 0x1bac31786310c6a 0x33c06b85cf0e6e)) (q (w 0x24603f81ab016a 0xe426085f90951 0x15c5aa84f10302 0x179c34d87f9026a) (w 0x18cc31a88f70c02 0xd1401485cf0c62 0x1fc0d582190182 0x8e41e685888073))) (q (q (w 0x1d1422287650a0a 0x13c427784c9098e 0x18bc44c81ab0432 0x23dc3fc86350d36) (w 0x8e42c440578c62 0x242c3a281190a0a 0x103409a83bd012a 0x86419982d305b2)) (q (w 0x18bc44c89010356 0x23dc3fc86330c02 0xbf404f40958c62 0x254278805705f6) (w 0x18c431a85eb0d36 0x6ac43088010b9e 0x307410c809100fe 0x27404480ac81c7)))) (q (q (q (w 0xbcc17d82fd1712 0x17ac34d84f100ae 0x20043188635012a 0x6ac10c8c1d10c2) (w 0x120c5fb84fa80af 0x2ac0588b8f072e 0x15c13c8233178a 0x2e439b804d008e)) (q (w 0x24401c86eb01c6 0x107c0cb887511e6 0x1fc09d86930356 0x200c10c800b006e) (w 0x21b42b287970e26 0x1d9c1da80a30116 0x30743e280490fbe 0x5fc2ad857a806f))) (q (q (w 0x1641a78b8510fa 0x2e41a3403980c2 0x141413540578a7e 0xaa41b780598c5e) (w 0x8fc29f8aa104f6 0x2b44375408b839a 0x15c39b808b0182 0x1ea438988030432)) (q (w 0x6cc3ef819710ea 0x1d9c60e80370092 0x2d842bc403786d6 0x1d02045c55912e6) (w 0xb8c1ab40918812 0x226c4c9409585d2 0xc6c2c1409d9496 0x226428689fc8157))))) (q (q (q (q (w 0x7f2071c4c11202 0x174c58d4119839e 0x73c0e880f304fa 0x77c0ed85110a36) (w 0x2e8c227413b88be 0x89c09d4181889a 0x26145c5871300fe 0x218440080870146)) (q (w 0x1f7c5aa86ea832f 0x19c0cb80d901ae 0x764283851906ee 0x221c32e86830d36) (w 0x1b0c36286c70c36 0x21cc2a685d70d96 0x23cc15a845b006e 0x20b443a88570982))) (q (q (w 0x56c117824c832f 0x7242cb8a9502a2 0x1f020adc59f003a 0x5c4d941b3868a) (w 0x4ae095875c8393 0x1e520b8c96b02e1 0x2a1c54e41cf805e 0x76603c880283a3)) (q (w 0x1a520fec0d50935 0x8fc08783ff01c6 0x74409422f8982 0x936326807e8497) (w 0xf44182426b9066 0xb0e017807e84fb 0x2962f080a50135 0x11742eb89a3108d)))) (q (q (q (w 0xf2c30242e98982 0x170c2d5884085fb 0x73e0e78790868f 0x1cbc39582750e69) (w 0x73c3964275803a 0x26943dc41cf8c9a 0x1d43c9879086df 0x26243c94373803a)) (q (w 0xe64142437786c2 0xe5e1b0807b01d2 0x19341fc839d0249 0x54c364807f0cda) (w 0xd041cb87c70e46 0x99409580a3103a 0x15142e0886f0982 0x2b0c540885910ee))) (q (q (w 0xd841b987390176 0x2aac1bb89f30e2a 0x25fc0594125803a 0x15d2092caab024a) (w 0x15dc0f04377941e 0x1d5c30882bb0ca2 0x2641e185f105d2 0x153416881cd0a62)) (q (w 0x1fc22e84c1021e 0x4e609c83f883c3 0x12641c2864d1021 0x1d6c38442bb824a) (w 0xf2c2eb86c3110e 0xaec059864d039e 0x49424c84e50146 0x12644d28832839f)))))))) (q (q (q (q (q (q (w 0x14c40f142bb824a 0x73c32682ba85a3 0x1c1c2e18290839f 0x13ac1a0819b10be) (w 0x89c381845b09d2 0x1ac434a856b0416 0xaee05181250a62 0x9d44db84790e59)) (q (w 0x254445c80710e56 0x7943ca80b3005e 0x49400e812b04e6 0x22642eb83bd09ca) (w 0x153426081cf0576 0x147c3dc402f824a 0xf4412780b3134a 0x175c1de802f0796))) (q (q (w 0x73c15d88990ba2 0xbe26081250a9a 0x744d283790f71 0x2f2c4e386a4839f) (w 0x269413ac7b90e56 0x73c05983d1116e 0x17442eb8233077a 0x1d120e7c02f024a)) (q (w 0x42c0888707044e 0x20dc40782b50882 0x28c09285310132 0x11742608535134a) (w 0x1b1434186cb0c36 0x73e0e7802f00fe 0xaee03d8793072d 0x2cc2a2836106de)))) (q (q (q (w 0x1caa0e7c01d039e 0xdbe4d2836106e6 0x23b4443869505e9 0x1a0448081a516ea) (w 0x110418a83cf079a 0x20dc40782b505d2 0x130429a854d0132 0x175a0d2c10f08ba)) (q (w 0x1b0c0f6884706ea 0x130429a861f0d02 0x692174c10f08ba 0x9241b780b3134a) (w 0x73c5588187049e 0x4942a680a30a62 0xbc03f845d0982 0x784243898c834b))) (q (q (w 0x73e03f845d0786 0x73c05983730de1 0xa4c10582890336 0x117426081870466) (w 0x260c443875b1266 0x494017807f021e 0x7820e7c0a3034a 0xd8431680b30916)) (q (w 0x153429881cf06b2 0x6940178535024a 0x26ca0e7c0a3039a 0x211c05980670562) (w 0x187c34082e903da 0x28c0e6810f039e 0x11742608535024a 0x1c7a0e7c02f00fe))))) (q (q (q (q (w 0x7861de83cb06f2 0xd842a2801d0575 0x221c3ad86fb0417 0xdcc0f085d70d86) (w 0x49400e80a306c2 0xbe0e781a5005e 0x1b0c443875b0e05 0xbc0598951070a)) (q (w 0x49405184c1034a 0x6961c280b2805f 0x204c4d288350416 0x2ca0e7c02f003a) (w 0x7861de83c30a3e 0x3e00787cd00fd 0x2cc105c36106e5 0x226444283850e5e))) (q (q (w 0x494051875b0d62 0x7440981cf0f7a 0xbc00e870b005e 0xa2629c87f2839f) (w 0xbc0e789a51069 0x2a5c42a402f803a 0x18120e7c01d005e 0x2d406a871102e2)) (q (w 0x23a407440d58146 0xe143e180b30577 0x74051893f049e 0xf2c06a81cf0a6a) (w 0xbc4dd8a970e6a 0xbc54b8711024a 0x35410581a481ab 0x2a5c279802f1376)))) (q (q (q (w 0xea42b7402f805e 0xbc21740d5844e 0xa5c33441cf9586 0xef40b883a907f2) (w 0x249c0fe8717043a 0x49405186410cca 0x15141a385c10416 0x73c0598ac3005e)) (q (w 0x1f12092c875005f 0x1e40178399146a 0x13f20b8c12b053e 0x214c43941cf895e) (w 0xa140fb860504aa 0x1f14375883d0686 0x2b141ca87131036 0xe6458683bd07de))) (q (q (w 0x49401780a31662 0x2d406c81fd02e2 0x4ac14f8079010e 0x1aac14f41258f22) (w 0x25bc09241718d3a 0x164c605412582e2 0x5040aa81751416 0x11f42d781c115de)) (q (w 0x212c0bc807f10c6 0x215c0f380a3154a 0x12020b8c02f1036 0x10e20bcc5af0382) (w 0x8542b6808f0a26 0x221c480809b0452 0x19c433486670bde 0x23e1d480c308b6)))))) (q (q (w 0x184430c88830149 0x5e403f810f083a 0xda41c7808f10da 0x1ffc179817117ee) (w 0xea43028875137e 0x28c04c8531044e 0x1e4439b8713016a 0x4944b788570a7a)) (w 0x36441e881b0686 0x7f401786eb010e 0xc9c15883bd00f2 0x8f8042)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(1,163),(2,119860593524871),(3,1097756),(4,2576153253188748146221171624812585),(6,93393320049403090404974596),(7,616562146253667680506291388469),(14,2040039),(17,59847953106111429574983815),(18,13024081429407973490743),(23,2040001),(27,139104864624713),(28,5132063715993552879311832900288648),(31,9408979025201693687970),(36,16980385985),(38,123708950962311),(40,131402243891334),(43,3210026233041367851037),(44,11843381716801947181111),(45,936836143399403655),(50,15827698255900247826451),(52,2531914614652288398279967414757634433193747661024521240580),(53,1396163717401862163),(55,139104395993248),(62,557130448407167381873001373831),(63,1376296),(65,131955825238167),(69,633902378470248625024443875518),(70,1022575346974888866813080494109),(71,552186245032612722319008260221),(72,38387896287281850947977286),(74,131956093886608),(75,77078245444448234050519202),(76,67),(78,314474553079768619039928582175),(81,52),(83,2353039321721917269672125079879748),(85,2341748230270809861282368854170147404992486148782904688684),(89,1753174),(91,118211594543127),(99,314467902216688642325637046304),(100,911162256478245238451875618857),(105,1148554259522396319),(106,14020088505352818434077),(111,421967749017621098016838501415330152333316),(112,37783101291044111051563044),(113,124826276857169123924754470),(114,1153054010859307153),(115,16108019927),(116,126458267099270),(117,2039971),(118,37783101282021518969380881),(123,139654150996065),(126,247607956756593339174915981316),(128,11544101029),(129,96718677764131257546350633),(130,15302230181),(134,33854018585804027250196524),(139,262460819745340580137078677510),(140,130870721258093759498199066),(144,8523265057398753345686),(146,968389381558698038),(147,11363649245956354228265),(148,1035923583082487942),(149,1884323),(151,314474553264290111771061764137),(152,89464680079549716725309476),(153,1148541614467727495),(156,309517654397566402960028041248),(157,3992252637689126252162794106061121367237296169),(159,131406069620886),(161,1097841),(165,277331515939669825596911108140),(166,314474553042879622396837797929),(167,96718751479049958212427805),(169,314470925933343350887830331423),(171,11474383756343523115049),(172,1148541614467686593),(173,9408979025202901418174),(174,38388006967746290789048373),(175,38387564200849226951163935),(176,11806479192865823432752),(177,102266259734690),(179,172884213936310199262715391661666451652673),(180,940931148534693700615275003949),(181,131956026753228),(183,1387177409069375541),(191,1941645),(192,77077581330138584218648710),(193,945882908765622199109221318703),(194,1139543211977056444),(195,314470019275912664308439752745),(197,8782575547291691768124030245576745),(198,631425288912419899384035377314),(199,314474553079777614144354091056),(200,35061247124809994245414944),(202,309514329740872984489873547296),(203,628948501844304988135467237449),(204,314474553190408538990575878175),(206,14161658060),(207,111225344837137533896089641),(208,118211594543239),(209,11806208965891655467037),(210,14362091593),(211,1139547611097006167),(217,111225344855152481691770897),(221,1950127362490687541),(222,77380144655277889642840224),(223,4612122903329062166559),(227,15436669071),(228,118207567437959),(231,77380144857962414540718253),(232,93997819861729392307134505),(233,1932092072588951571),(235,12215279771),(236,16644759703),(237,169328817643556),(238,309517654655852330344134361124),(240,100613837561951),(242,14899929250),(247,7181353014),(248,2535605767862373051751216791896108),(253,257522055762161382530610438152),(254,106112939597959),(257,1153060607929073883),(258,67103426629303556990222478),(259,860288146155643045),(260,1148541614803255489),(262,1000352269977598010409617891360),(264,125359091237073),(265,11363757363134139375652),(267,2576175538829833561149505236582446),(271,123707340349576),(273,1387137825308483613),(277,215421213909605466986906886161),(278,9408979014205570556066),(279,314470925970277385176596537385),(283,11806479192865621934111),(285,11437445232199360462895),(293,16710942792),(294,16711983144),(296,869299743725289634),(297,1148524020670759074),(301,139104328851662),(302,15348154995619142377510),(303,860288145685758111),(304,1148522920622260386),(305,1148522919883980959),(306,16711950460),(309,1121519459229237288),(310,4543658405693725349446865696333854),(311,420610109544294034534921802653665629536309),(312,3800484180133484576809),(314,8264997116918452633630),(318,314474553079777633937241112607),(319,77077913376038260135559344),(321,1062977070778040357),(323,140203169374423),(324,4686035992508094652447),(325,1153054010859167904),(326,77378373745326065200660625),(329,1878069768117215285),(330,4612194980714175078429),(331,1878069770600226845),(332,1117020816129425449),(333,8892371100950639263949),(334,13221773446),(335,118208372719670),(336,14161297542),(337,1859718),(339,37783101241484723471327264),(340,38387674710156541732233248),(341,31435797993673398440861737),(343,15302492357),(347,77078171598917448884560032),(348,314470925933343354736255344681),(349,126458267099296),(350,14942250052158476574726),(352,122060220784775),(353,9195020328),(354,126458200178887),(355,287236245327359959558202499117),(356,126457663250566),(357,126458200121478),(358,7727890247903465320234632484626505),(360,11363757332347411120164),(362,633902377990552206066352316566),(363,14429634655),(366,15385147566805177827381),(368,13758644358),(370,1139536614907371670),(371,13892862086),(373,14093884496543895789647),(374,14698168454),(375,9150670551779823460556),(376,139103322169537),(379,127008022716529),(380,1085494519158923462),(382,314474552489378214395135647773),(384,633901773822875877823273894048),(386,38388006967746293205286972),(389,1416267480067752096550160367624577235917570077),(390,9445881520549575532763),(393,21103786600415720133422095515993243679),(395,1117012568382750917),(396,136354877857879),(397,285857938220870061722431707456769164950692345787301932),(398,128452427041132916653998094),(399,38388006967725399866794037),(400,1153045214430617760),(402,11363757335096324431901),(404,9445881522746920943823),(405,4686036006802416918581),(407,38388006945207401125904416),(426,122060220809399),(430,131956831232041),(431,108202919607636519910301769),(434,1387172463548792885),(435,1031445275578351822),(438,1720444884026351671),(443,77380587633869427754893522),(445,633901168695811224612172939479),(449,8191322758108935544991),(452,9445881507353758130336),(453,89464532510094128935411720),(454,1153054010859290769),(456,136904298946775),(457,140754468610253),(460,118211594215559),(463,9150598493086072553676),(471,1153060607929049303),(475,9445881516150522241184),(477,9298167939327006965956),(479,21103644608692609047026881622398394412),(480,309520675531379683284700413984),(483,111225787599515054718165033),(484,106389051208812818512216095),(491,1153045214363123871),(504,9445746393866707402911),(506,126457663250599),(507,314474552710815711071929016361),(510,1031445275578392782),(511,111225344864159681416273961),(514,1148557009375469775),(515,123709756727446),(524,1148550411231920335),(526,1387177408733831221),(528,38388006850631808145678353),(530,107598678045244540498288645),(534,8707908163813708087502),(536,532377692803725957057456037941),(541,140202833797281),(542,21104030026474000835185441459411345425),(545,1148541614803345601),(546,37480722248663321169739820),(547,1085491219013312672),(548,7708078290577981584557798683320373),(549,9187564039927511089359),(552,9335133491116314910926),(555,38388006850631809420754975),(561,1135037413527748797),(565,9335133495515099644110),(567,38388006751547119590694941),(578,139104395993247),(583,8302034753246813479057),(584,2576175538225075449395465035399212),(585,11806425149670295044137),(586,1139543211977195725),(593,309519165813126866774155403312),(595,1387164214258737193),(597,11806208975238309601309),(602,1153061706769506511),(604,1080994217999302828),(606,1878069770264739893),(615,396186151126750249011279896612),(619,77380661380303427321823394),(620,8486502191235264528518),(623,115460348697398782632910958),(624,4612122903329531928605),(625,1144045712428351662),(627,1013430326641557663),(630,292173496603562474858977927190),(634,38388006981252143680856119),(641,4685909879624235917343),(644,59489200080768248438570253706703896629),(645,1148541614467702977),(655,14899929271),(681,1387141674136084521),(683,13208364209366677250121),(688,72846562295392469364818062),(689,1148550411231813822),(691,7748766888976957276835357435682910),(697,9408884439714182652111),(702,626472622134718654160500687036),(704,1148541614937571521),(709,1720444884026638398),(716,9408979020803647176866),(720,126035128867289459990233148),(733,141304224686144),(741,38388006967746293205090369),(744,14093884498193834369086),(746,1153061708313116883),(747,14093884498193834369118),(749,9187564042126802583720),(750,15348254081406537539601),(751,314470925970277376929588224038),(752,3514653),(755,3481873),(756,314473646274736963220765335593),(758,337595835146166118671608627403066255573021),(760,1022576860013929463193937829926),(761,140754468872411),(762,8302025738897511932049),(768,3449129),(769,3481897),(770,314474552489441279634735104029),(771,126035017979635242799349786),(774,8449613206687204286623),(775,1842030525603495980),(777,57730487823990608393289760),(781,3547445),(782,2576175539735826751410799137669158),(788,129661352860747545828704270),(789,124826092304153396034289690),(796,3547457),(797,1148550411231879313),(798,285857938298936282707408083334315654616395251412582444),(801,122105677222655503525879852),(804,3449161),(805,3514697),(808,1396163716931960851),(811,15301918820),(812,1097800),(813,3383639),(815,136353804632183),(816,12885999680),(817,16912531580),(822,3514721),(825,14362394710),(827,3416421),(829,3481957),(831,118209782218888),(833,3449191),(834,3481959),(837,124826276857169123924820030),(844,11208491143),(845,3481969),(849,140204712927451),(850,15033483360),(851,14093884496544365289527),(852,1335430),(855,279804976653788186214161260582),(857,1927609366165815349),(864,26296534901074886576562205),(870,88512699531280),(871,126034354072493372836585513),(873,14698602655),(876,140202833797270),(877,138542827675701),(883,8892402629996791210129),(886,314470925933374897526839713823),(889,13208440776058102145091),(890,123709488029855),(908,123709488152735),(913,14093884489946423025695),(914,10604298270),(920,8486470663285670854790),(926,108203546837467422882455593),(928,13208440776058035019846),(929,77078356178959722744389794),(930,51177630859696522518938014278855401478),(931,38388006751547119590703133),(932,136354073264332),(934,9408924972110761615519),(935,15235530967),(936,1031448572636569773),(937,111225787599526599590420497),(941,14020097521897922011165),(946,307042076661112988414421516332),(949,11806353092076122742801),(956,16712081637),(963,14020088509751603241019),(968,118210453299336),(970,1966214),(971,16644497559),(973,108505778314892924187762710),(975,1080969473349263401),(977,1144037465621373086),(978,8781690632659889864870),(979,11806479192864413949969),(981,1148557009375387855),(991,1035947775090065607),(1005,6247244631740855199448113017634822),(1011,136354543149262),(1013,14020088513050473963580),(1017,38388006990255492161773599),(1018,2576128490155799620174094440783916),(1019,6510272540),(1023,1148554259388358860),(1025,2031750),(1027,9408663734191759048854),(1029,37783212016539602115731488),(1052,14020088513050138124341),(1058,14020088509750999482428),(1059,108202919607636518030991401),(1070,11843381719552337100862),(1074,4685909879623765975069),(1075,111225344855152482161532969),(1076,1143983578947231797),(1077,140204713058509),(1084,11806208974138932191261),(1087,139104932995241),(1089,3383607),(1091,3416445),(1095,1116968033194614833),(1097,140204443664480),(1098,1153061709319864540),(1099,140202162667679),(1100,3383679),(1102,314474553190408551085338230815),(1103,120410952949910),(1104,3121521),(1106,119859049816219),(1107,1148557009912430812),(1110,123705729663112),(1111,106113543618696),(1112,108203214782563847118823494),(1113,3121473),(1114,141295700901952),(1116,675614717339238430),(1117,1148557009912299708),(1120,38387896201687066527186975),(1122,1148518521434792086),(1124,1049444273005002792),(1125,9335137996365948010692),(1128,127008022913159),(1129,15827743316089871400992),(1131,123709488251039),(1132,1589834444163162162),(1135,314471832295536067992506245152),(1136,314474553079777614144219832368),(1137,8301967182756440096913),(1138,2629943),(1139,1080989263283986504),(1141,569488085552399661013181997104),(1144,124826276857168573095288894),(1145,139654620700759),(1146,1148550411634614491),(1147,3416373),(1148,1148550411231821983),(1149,14020088509750731038780),(1150,1153060607592603709),(1152,3383655),(1153,14020097521898996146268),(1156,17114833145),(1157,7748766872050815147554488925798470),(1158,1153061707440586911),(1160,14429642782),(1161,77380661420845722727334094),(1162,123159731953760),(1165,37783433390979285176983588),(1166,34155880939183128199897120),(1170,1013429776952729672),(1171,14899929238),(1172,11437553318590417354790),(1173,38385793119740276106379296),(1174,314474553190408538990710325280),(1175,139103322169540),(1176,5152356030023180206816579912515638),(1179,35061247115798946364391456),(1181,38387896201690914952200230),(1182,3984960646211910934569),(1183,314474553264218049226603929629),(1186,11437512784544503603238),(1188,1153045214564819104),(1189,14020097521899197399100),(1190,38388006895662307465281567),(1191,8855464076159572877366),(1192,14093884498193632993367),(1194,35061247124809994111172640),(1195,9445818464106941382829),(1196,37783433354935644281241632),(1197,1044931881915957383),(1198,97020983006032652906577982),(1200,4686035998006323879967),(1202,13134545706772720951337),(1203,14020088505352482988085),(1204,89464237222577361335427080),(1205,79172421296209),(1207,127008023134343),(1208,2109620683221846651329439890481184),(1210,111225861386506744732450857),(1212,9408965508355497320607),(1214,93696104744499372399837215),(1216,124258908332187),(1218,14020088513050473570349),(1219,96718234826099057001496593),(1221,864759852227338293),(1222,314474553079800153585719427120),(1223,35062058781549237465686047),(1225,14093884498192089227295),(1226,2109551357672841624852033526038545),(1228,9445818456959444811983),(1229,14093884496544566927454),(1230,2150128559605231334346751075393563),(1231,14130714927699528908848),(1232,2576175540341064627155384631164976),(1234,16711950529),(1236,1144019871287582878),(1237,1044962122512515238),(1239,13171538285660035973180),(1240,11806479219254303629329),(1241,14430027926),(1242,846786653651258483701507989526),(1244,109413689344135),(1247,140202431144086),(1248,14093884498192089145375),(1251,104465886683271),(1252,9445746393866908729503),(1255,2576138395792324455417543477428255),(1256,37783470270965980770877486),(1260,115457101755155196991250463),(1263,67102725648525156399825031),(1267,2576145825245948775514051426123793),(1268,108203214782563847118823462),(1269,140204713017569),(1270,2576145825245948775514051426197536),(1273,138555176222816),(1281,314474552120375782775898505247),(1282,14093884498194169970750),(1283,140200014921887),(1284,14093884498192089202719),(1285,12483739827),(1286,819741998432395327),(1291,107598678058758090038738980),(1293,122060220457095),(1294,631424986754742959874925396127),(1295,123314603042287727034376258),(1296,7261652348470038079608838326902822),(1297,11806425149670160670752),(1298,314474553079777614144354091049),(1299,122060220211335),(1300,314470926191642825358326612016),(1303,1878056573977665577),(1304,1148557007630377119),(1305,1080990367291875392),(1307,131948911771664),(1309,1117015317564457119),(1312,4868370109736605151514842136567958),(1313,2576128491667288936085707345477676),(1315,118209782030471),(1317,14020097521898996146236),(1319,136353871552663),(1320,1117014767808692407),(1322,4685909883472862158879),(1325,9298163434072474353694),(1326,11437841578103627202598),(1328,139104932995304),(1331,7932955736241568268447),(1332,118207567093831),(1334,122060220711095),(1335,2271899778577775274351287710793772),(1338,1117010918779699359),(1342,139104865722574),(1346,17114800369),(1350,1004420922859913246),(1353,999917328669073543),(1356,1040449725516660871),(1358,108202698242201285109932073),(1362,15436906723),(1363,9372081033455855206592),(1368,4686022490505305563183),(1369,2576175539736601708340871393149008),(1370,16980582625),(1371,17114800353),(1372,9335178533710866424028),(1374,9445872513900143747292),(1378,9371954918371362455710),(1380,16980582641),(1381,118210789040294),(1383,1035946125889290374),(1384,10671497351),(1386,14093884491596093440062),(1387,118208238518407),(1388,1085497268072390820),(1389,140204444623077),(1391,14093884498192559169598),(1395,14765711556),(1397,118210789040263),(1400,4612194980714980483113),(1405,9445881521099398504670),(1406,17114521759),(1408,77379554422519023688474774),(1412,8892344050210917433480),(1413,196266852524068),(1414,118211594543254),(1416,8264997129567534317598),(1418,16643792983),(1420,15101255839),(1422,2039913),(1428,16712081633),(1430,1153045212618539184),(1431,14899929286),(1432,122060220809351),(1433,11806353092075787255839),(1435,111225344864159682556985361),(1437,111225344864159682557190192),(1440,9335137996365948010660),(1441,125359091237068),(1442,9408852908469007302810),(1443,1153061706366836926),(1445,1008926177124515936),(1447,1153045214564843713),(1448,131952066830448),(1450,111225344864159680946511889),(1453,1040455223410442399),(1455,118211661512887),(1456,12886450351),(1458,292173496529775496914805170198),(1461,118209782366374),(1464,11437445230550093045801),(1466,309519165997544756919495245870),(1469,16644300951),(1472,250083535267882063511752671273),(1473,2150190453584401461496005454520324),(1474,1117016417277452433),(1476,1117016417612955807),(1479,8523251546600273862791),(1484,3023169),(1486,1148554259522642124),(1487,1121528257067221088),(1490,5172633491494854327299237135769750),(1494,126456051982423),(1495,105559626539072),(1496,13245334264205454065726),(1497,11806425167262682431505),(1499,1139547060267884750),(1502,1076464776828543126),(1503,71946818293835833033059999595735785478),(1504,1117024664284897353),(1507,1117018055470555173),(1509,100616052662408),(1511,2576128490155799620174094575067180),(1513,105565935607980),(1515,38387674710156541732233264),(1516,16644186249),(1517,1130507972356915350),(1522,11437661439067005837365),(1527,539799287857172058024413675662),(1529,950363987262095510),(1530,89464347903048400192700433),(1531,125908712800453),(1534,1008859097451700277),(1535,11363649245956488470569),(1537,14765744324),(1538,11806488200064071442464),(1540,1400675013140848681),(1542,1144019320927789214),(1544,1950114167545806889),(1545,14093884491596093415511),(1550,16644833367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256a052c5bb0be5 0x28a40cd81410856 0xae4260845b00fe 0x21d412780a510da) (w 0x9cc17183e5055e 0xd0c3c887370146 0x21c06c883d1036 0x1e40fe802f0dd6)) (q (w 0xc1c44a40a5877a 0x2941f780050b4a 0x23c4398a7d06d2 0x4943c883270042) (w 0x215c03c808701b2 0x1e44d9802f12de 0x23e0a3807e8043 0x8603c802106f9))) (q (q (w 0x2961dc83b10009 0x2aca061c01d1079 0x215a092c49f074a 0x2fc378414788b6) (w 0xfa40b54171818a 0xf5c606416b87ca 0x5e61d680d90886 0x200a0fec4771195)) (q (w 0x3ac14e420b805e 0x176c40140eb9006 0x3ac151879503fa 0x3dc57e872483fb) (w 0x23dc318814f10f2 0x7f432b853303be 0xa7c00381cd0432 0x3ac3ca892f0d4a)))) (q (q (q (w 0x82c33086630d52 0x1d2443f81a6800f 0xb9c3ca80070ce6 0x198c35482e105da) (w 0x16a418640078146 0x7f61f58a92834f 0xa6a105c5310425 0x3442fa421385be)) (q (w 0x87600e8912842b 0x1d0a097c535025d 0x121c0a542298ab2 0x67e22e819e8297) (w 0x1e6a03ec0d100f9 0x121c53740d18a72 0xa1623084a284ab 0xb1a14dc53109e9))) (q (q (w 0x132410b429d8a66 0xa7e10d82dc842f 0x60a004c4590011 0x14d448541838a9a) (w 0x2f605e843c8547 0x112206fc0f301bd 0x11ec03f42b98a62 0x6d60da807e858f)) (q (w 0x1fa0dbc1b700fd 0x70403f41b98372 0xb7623c807e8383 0x1fa16fc47700fd) (w 0x11c403f42e388da 0x70e0e1807e85d3 0x1fa0d8c1b100fd 0xc403f413d827a))))) (q (q (q (q (w 0xb6016807e8063 0x1fa08dc11b00fd 0x3fc03f411f823e 0x47608e807e81ff) (w 0x1fa0a0c14100fd 0x51403f41498292 0x4a6096812880ff 0x120a080c12d0201)) (q (w 0x4b423f4145825a 0xce096803285eb 0xeea096c4870c79 0xa842b280eb1652) (w 0x7409582ed05c2 0x1e40180070f2a 0x3ae0cd89690381 0x4ae00e802f0fad))) (q (q (w 0x6c60dc81b102c5 0xa8636486870545 0x1a5448088990545 0x18a416d80531676) (w 0xacc1a182a10c96 0x239459940538986 0xace11e81ab16e2 0x1a170c3390791)) (q (w 0xf641cf42ed8586 0x8fc29c81ea861b 0xc56002800683d7 0x46031801100bd) (w 0x10cc18781770201 0x5de1a684ad00c7 0x106c171828305a1 0x292c2b5884b092e)))) (q (q (q (w 0x28a141c5310a9a 0x21cc39b88750512 0x16c42de882d0f8a 0x1dc00342898b86) (w 0x1a1a3c08705a3 0x8cc1acc347138e 0xdce176834686df 0x7dc5af8399159d)) (q (w 0x25bc003437580f6 0xac4151437986c2 0xb0c010438f877a 0xe5e0188086872b) (w 0x15120c8c23d0321 0xfd41cfc1f70b22 0x7403d835506fe 0xec603d83a5961a))) (q (q (w 0x99c2c88a1b0251 0x151c0fa81f305ba 0x7ce00e807b0a8a 0x8f44be88e50205) (w 0x87409f85948773 0x2a7209fc3ed00ea 0x220c48081ed06e2 0x37a0f6c10f0a76)) (q (w 0x30744104235846a 0xeee2a3883c86e3 0x7345ff81ed0c21 0x4ea0f6c459082e) (w 0x14c428443c9930a 0x18c447b862f1202 0x8640888744879b 0x131431888f70a62)))))) (q (q (q (q (q (w 0x4441b2843e8223 0x86415a853b079a 0x23dc31789010a62 0x2e413a41118c62) (w 0x9d601787d3016a 0x208413a81111445 0x20d441b87ed06ea 0x20ec4078219003a)) (q (w 0x1ee444985450b4e 0x4ea088c02f0fa6 0x18bc318890111ee 0x8cc130816102ca) (w 0x20ec0d5880f0222 0x151444985a70a62 0x20dc3aa87ed0f72 0x86400e883508a6))) (q (q (w 0x20f401787d30e0e 0x8ec11a81308223 0x220c30181e90ca2 0x73429e86110c2e) (w 0x208420e8131821e 0x20ec1dc872b15fa 0x1c1c10c883708ea 0x43c29e802f0fa6)) (q (w 0x20f400e88350222 0x19ec2128a0c82c3 0x185c00681e915fa 0x7b45ff8c091042) (w 0x14c40b08833082e 0xbc3e987070432 0x43c0e6853d03ce 0x7441a83bb0222)))) (q (q (q (w 0x1eac059400d907a 0x17cc4198b4b03da 0x7441a8adb10d6 0x5862cf87070432) (w 0x56c119815716e1 0x7441a82191076 0x344f981610fa6 0x20f401787d30222)) (q (w 0x3605187070776 0x240435e88451539 0x1672088c6110c36 0x2a7425f851b14ba) (w 0x14f44418901108e 0x2bf41b84157821e 0x9b4043415b8e56 0x20ec35282c300e2))) (q (q (w 0xb1c4498833101e 0x340ad854705ba 0x7dc3dc40718e56 0x64448a83990b22) (w 0xd8435280a303ca 0x8842a280b90eaa 0x9820adc7071126 0x3bc0fb8141036e)) (q (w 0x28c06e80e1023a 0x1d5417680870d4a 0x58602b80a281c3 0x28413980e10f72) (w 0xb1c41d801d106a 0x56c41087070442 0xb7441988930a5e 0x1a92070c83d0a8e))))) (q (q (q (q (w 0x3840b087b900ee 0x224c297815b1042 0x20f42a382dd1066 0xd4402e40778e0e) (w 0x1c4006807680bb 0x1f4c017837080e3 0x84352407780e2 0x1c43e9807706c2)) (q (w 0xb0c48a8ace80e3 0x34061836100e2 0xb0c45c400d80ee 0xef40838a2080e3) (w 0x240444c856709be 0x291c01040778982 0x71c05840c386c2 0xe520adc38101c3))) (q (q (w 0x7445b8416186c2 0x1f4c017883c83a3 0x5240ea81b083db 0x29a4345422196d6) (w 0x20f211ac89915aa 0x17f409a423b963a 0x43c11780e305b2 0x1112071c1ab047e)) (q (w 0x68c602820f0676 0x1c1c27789751446 0x21c3178695016a 0x130429a807b00ee) (w 0x151c17a841f0356 0x203c41d80e30f72 0x3442081ed106a 0x7411d883f1592)))) (q (q (q (w 0x8e4249420f907a 0x1c1c05184450432 0x4dc09a816d0216 0x13bc4ba833b05b2) (w 0x130431785fd0d2a 0x7b400e88350356 0x2c420b6c00d1082 0x11044ec8233020e)) (q (w 0x240444c868b045f 0x83c41082b502da 0x1ee42a382f5083e 0x2b2441d84c101c6) (w 0x20d429a81ed101e 0x8ec0068841003a 0x9aa107c83d107e 0x3442084c10aae))) (q (q (w 0x9b6480801d106a 0x8d428b806703d5 0x2b2c3dc823f0d4e 0x22c44f482b1020e) (w 0x9b4410824d1066 0x7b444189011132 0x3442084c10a6a 0x28a136c01d106a)) (q (w 0x5040778a170a66 0xb4c08384ef0336 0x14d445889e9059e 0x20cc00688410982) (w 0x20f400e8835049a 0x19c16b858a84eb 0x1a14363823f01a2 0x20f400e88350982))))))) (q (q (q (q (q (q (w 0xb5e0f6800d1082 0x137c16cc11d000d 0x1b1c16b87b900f6 0x1a5433a82750d0a) (w 0x2104260820f04da 0x20f400e8835001a 0x2b4435242758476 0xf44376826a85af)) (q (w 0x208415a82d70e56 0x1a545aa86e104ea 0x3442084c104da 0x8ec00e883503da) (w 0x1522135c20f107a 0x203a136c5b3058e 0x83c136883b04d6 0x29a107c83d107e))) (q (q (w 0x172c24c82cf05a6 0x203c41984170a5e 0x13042e4854905ba 0x159400e883509ca) (w 0x7b4139800d1082 0x9d6163854684d7 0x20f411d826b1076 0x11d4553426b841e)) (q (w 0x91416b872a858f 0x18c45fa827b0dc2 0x76c30b88f70c06 0x210411d8087016a) (w 0x83c0f6821b001a 0x1b0a167c26b01ea 0x20843958993145e 0x2104167807b00e6)))) (q (q (q (w 0xb1c419821b04d6 0x20f410785650776 0x203c00681ed04e6 0xbec18d42cf8146) (w 0x23ec317883902d2 0x187444186bd0d96 0x2dc4004818b1276 0x28c10d8531039a)) (q (w 0x43c2f484cd0982 0x9ac16787b9047e 0x1fb411d820f0a9a 0x20d429a81ed106e) (w 0x34420883d003a 0xef45d8874082d3 0x83e4d989270562 0x1cc211dc361159d))) (q (q (w 0x9ae00e83610392 0x1a94009c0130391 0xb1c2a341c982d2 0x7b4139800d0aca) (w 0x23c2163c833107a 0x7b44808899045e 0x72441082b50a6e 0x5b400688410982)) (q (w 0x117c2a285b31076 0x20d4163883f101e 0x20ea0b6c83d003a 0x5b43dc80e31592) (w 0xb1c41f880f08be 0x210441e801d106a 0xbd2006c1ed001a 0x742a285470b66))))) (q (q (q (q (w 0x38e006841f107a 0x2fd4370802b0d49 0x86c07a8a2f0bfe 0x20d422c880f0146) (w 0x20fc0f68169003a 0x208460e800d01c6 0xb0c352400d8392 0x522006c00d02d2)) (q (w 0x38e0fb81f5040e 0x7540fb811b02c5 0x231208dc80704c2 0x1304137416385b2) (w 0x23e071808e82d3 0x38e12184cd1409 0x5b622e810f0bbd 0x14c425280f90845))) (q (q (w 0x89425289af0393 0x11ac44a41ed8a62 0x8b4114825b07ca 0x8a61ec8998840f) (w 0x1c643d28193009d 0xafc2b080e50582 0xa640d8404f87b2 0x14020d8c4f909fa)) (q (w 0x8b616f84af0372 0x8be1ed813309b1 0x8b2130c43b0711 0xc3c293803d02ee) (w 0xe345fb84ad06d2 0x255c0c6403d869a 0xd620bbc4d104fe 0xa420c6c25901b2)))) (q (q (q (w 0xa1c18a422d81b2 0xa620acc1590a16 0xd2426a84ff039e 0x5e41db8314839f) (w 0x2cb414581ff0462 0x5e60e080d9045a 0x103c1a483ad0629 0x96606c8b4f0516)) (q (w 0xc52137c0d906e5 0xc5213fc3d707c2 0xbb4043428787be 0x47401681408523) (w 0x9a404082d4805b 0x125418a408187da 0xb062588314857f 0x642163c1af166d))) (q (q (w 0xd3418a42cf817e 0x14840bb857305ab 0x23d42d683db15f6 0x5c00f808e85af) (w 0x106c17189ab0302 0x2ef404b4017823e 0x55a00fc15104ce 0xdf41c085230562)) (q (w 0x4a60c98128812f 0x124c05a82331749 0x6409441519446 0x2c450e8bdb0033) (w 0x40c051412980e6 0x101410182be82af 0x62a0c0c3db0b5a 0x277c164418b8436)))))) (q (q (q (q (q (w 0xba416b4193838e 0x4cc00342038006 0x47c0fb413386c2 0x1a133c07b06ea) (w 0x86c4c5416182c2 0x1bf405d8720857f 0xbb4110417182e2 0x412110c2e9023e)) (q (w 0xd04064410585be 0x1f1448487c88193 0x2ecc5cc82c68593 0x886001822085b3) (w 0x1ffa16ec5250af5 0xb8e001859910d6 0x1f1413380a90cfd 0xab442585330552))) (q (q (w 0x1c59882679476 0xd84062821905da 0xda417dc8650e6e 0x1c4c171887506c2) (w 0x8041ba8a0a861f 0x2a942be85910a5a 0x2fdc4b7830706ee 0xdf458680070e92)) (q (w 0xda42ac81d9137e 0x9cc43a820186c2 0x2572183c30f07e6 0x1f14158814f047e) (w 0x99c10c851f0702 0xbb4003896f10ae 0x293c1b080c50432 0xc1c1b488650e6e)))) (q (q (q (w 0xd84389830f10da 0xc1e0a3881a84cf 0x99c187886d06f2 0xf941604267873a) (w 0xc3d588a7007e 0x22c25b8bd28583 0xfc45d859f02d6 0xb04001801d114e)) (q (w 0x8fc1ba86fa807f 0x1c03c820f0466 0x74385824d0e12 0x24da045c7170e22) (w 0xb0629981af039a 0x21c442786ef0592 0x1f0c29982a88593 0x164154430f9092))) (q (q (w 0x2f3a02cc219029e 0x13041078053053a 0x1ef43da87bb0daa 0xb24187805903de) (w 0xdd404583a10432 0x21c56880b50152 0xabc03c82f30f46 0x26422982ed000e)) (q (w 0xfc136824d0a8e 0x79457383bd054a 0xe741b58267003a 0x22e00183f304e6) (w 0x21cc0f7c3a90e25 0x20c1cf42678116 0xa7408e823a853b 0x64438b86fb0106))))) (q (q (q (q (w 0x9cc0b886f10a06 0xc14384429d803a 0xfac1f3871717ee 0x1c2c388829d07da) (w 0x7941de8ae7003a 0xea400185310436 0x6443e3429d873a 0xdd429980c514b6)) (q (w 0x213438a86db0afe 0x151412685c90b22 0x741f981e5053a 0x99c045800304e6) (w 0x2592045c26704ea 0x5aa133c0f51616 0xfac306416b95b6 0x1c5c4b086f1053b))) (q (q (w 0x99c38482ad02d6 0x79457382a50e16 0x1c4c001801d0436 0x5ae045839d0752) (w 0x13c41ff84c30ec9 0x18d447b869b0446 0x6ac1a08a230c62 0x88e22f80c50432)) (q (w 0x1f12182c10f1255 0x1cdc14e8355018e 0x21b4171887510ca 0x3141b088010446) (w 0xa94133884b1036 0x215c43987130432 0xda41bc83a70742 0x22c1ce83610e26)))) (q (q (q (w 0xa7439740c782d6 0x25c442d884310ca 0x1c2c10c80c5007e 0x9cc0f28ae7054a) (w 0xc3e00181ab003a 0x2164045839d06ba 0x31c00e885502d6 0x740b588591592)) (q (w 0x145c048431b818e 0x88c40e409184e2 0xe9c1d080c5123a 0x201443787150db6) (w 0x2474111881e8677 0xe9c1d08219018a 0xd9638b880910e2 0x741b8c2f50a8d))) (q (q (w 0xe1c1d382228713 0xa745fb87270de2 0x6ac048815f0712 0x2b9c15281e5077a) (w 0x26cc1588b0d0132 0xe741b0800700f2 0xa7442440918006 0x86443282670e6a)) (q (w 0x2b9c15280910e22 0x9cc01f836503ca 0x22c19d8003073a 0x24618d80c702d6) (w 0x1ec0f9852b0749 0x2b243bc884c83e7 0x2b9c15282668447 0xe741118ac90db6)))))))) (q (q (q (q (q (q (q (w 0xc6c063816b0116 0xe4416a408b8122 0x31e133884e8123 0x102c25a837b0439) (w 0x5ae2d481a707b6 0x8fc4418be50469 0x268419b8b74843b 0x88e2608535131a)) (q (w 0x8d61a5834f0629 0x289447082450e3d 0x43c1dc42d58356 0x740b5431b8a7a) (w 0x102c225809082d7 0x2462d483db02d6 0xa945fb82671091 0x79457383d907a6))) (q (q (w 0x100c1ac416b8006 0xcde001854503ca 0x91419b8b190e3d 0x5ac0b68a250466) (w 0x2fdc421416b9652 0x2b9c57883d907a6 0x2ca40b5885503ca 0x7455a89f30db6)) (q (w 0x31a0b5c003001a 0xf641e982a517ee 0x216c10c81e515ce 0x24400e816b0e2e) (w 0x2b5a063c003001a 0x1514003840305da 0x31c0b5c00303ca 0x31e045839d001a)))) (q (q (q (w 0xef415886ed1095 0x2944575873705ca 0x21d41b086f50106 0xc32041c86d0266) (w 0x16e4180840f069a 0xc064d48bd28267 0x12541d782290629 0x138c0d842298b72)) (q (w 0xf455c83790aba 0x10041e983d90b72 0x8a418684b10266 0xc340c28b610006) (w 0x4ce2bf82730452 0x20c29982a90f89 0x25bc5fb88571096 0x6161b08795125e))) (q (q (w 0x6120d8c0d7072d 0x2e41e983d90432 0x1baa0c2c3dd0e6e 0x2d5405a819b0072) (w 0x18bc34a827b04f2 0x8fc10e81c70982 0x1f141c08857060e 0x206c03c8a2712de)) (q (w 0x8641b087950a3e 0x1c4c099818510da 0x31c41e839d0073 0x91446f41858116) (w 0xef41ee87370172 0x14c410c808b107a 0x31c389818510e6 0x10341a986ea8453))))) (q (q (q (q (w 0x1f143a380b50182 0x20f41ce82290a3e 0x1c4c0c288730116 0xde442b4229818e) (w 0x9142f6853504f3 0xef41ee830d0e6e 0x1d1a13dc86d0432 0x147c20787c5016a)) (q (w 0x21cc11485c704f6 0x9cc1ce857f030a 0x22c063883d0e26 0x21d40ec86d8830b) (w 0x22c063883d030a 0x24f447e80088117 0x8cc0c340c78a66 0x8942a941858982))) (q (q (w 0xf4c1ec83fc844b 0x8a409787d48453 0x2443f181e5077a 0x246001801d0fae) (w 0x22c097c1610fbd 0x21d40c28192861b 0x3340fe829d14ea 0x21b418388571462)) (q (w 0x61615680c30f8a 0x81a0a9c3cb02a5 0x1cdc0a98875116a 0x734138884b030a) (w 0x1c42b80c30f8a 0xd841b48379054a 0x21cc04587df073a 0x20f4186800310da)))) (q (q (q (w 0x2fdc0ec8b0c830b 0x2af4291855b06d2 0x1f120c9c5bb073a 0x30c20b84590556) (w 0xde400382a510ae 0x1f7c1ce836106d2 0x5840c9884b0116 0x22c3ef8873030a)) (q (w 0x211a0b0c83d03de 0x9242b5886d042e 0xe045b885c50562 0x220c48086bd081e) (w 0x212c308861b0452 0x1f142a68009083a 0x215c15d887508be 0xe741bc81d902b2))) (q (q (w 0xc3429880d90132 0x21cc40d83a3044e 0x58404587df05e2 0x1fd43d740098e26) (w 0x1274054805306ea 0x29c043820f0dae 0xd04260807515a2 0x1f743d182ed000e)) (q (w 0xabc3e78a33116a 0x242413683bd054a 0x1f840f28ae70a8a 0xe741d383a10752) (w 0x1f4c3ec801d0132 0x9343ea84170a66 0x22c004812b005e 0xbc04586fd0006)))))) (q (q (q (q (q (w 0xc041ba40538012 0x156c0a9857b0f5e 0xa7421484510e42 0x151c56487dd05ea) (w 0x2b9c0f2812b003a 0x2c34017803f0fc6 0xc1b0800700f2 0x1bf41d487e1007f)) (q (w 0xbc04587d3073a 0x1f52029c0530012 0xe7404840a7818e 0x5ac01787dd04ca) (w 0x22c00480531652 0x1eac53e82e28013 0x14ac00c81f880a7 0x94a00cc1c70706))) (q (q (w 0xc0de408b8006 0x31e001828c8123 0x2d6a0b0c00305cd 0xc12841858006) (w 0x6f6001825e8327 0x98a090c0030241 0xc26b41e58006 0x7e6001820683df)) (q (w 0xb5a0bbc00302ed 0xc08d41fd8006 0xe001801e8237 0x4402f80510dcd) (w 0x95c0c9817b02fa 0xd4c06d80c7051e 0x96c1b340118b8a 0x7e1b08b0d113e)))) (q (q (q (w 0x2a64003405180ea 0x941fc405f86c2 0x54c42b805f0176 0x14439b83cb049e) (w 0x20f440d83410012 0x17c074402590da 0x1463e2807b0186 0x30443444025804a)) (q (w 0x21b413c81cd0e7a 0x9601280511096 0x96a00cc0190161 0xd840fc83770652) (w 0x9443a88b50ab2 0x1f7c3898565025e 0x1460ec823a804b 0x174417583bf0f89))) (q (q (w 0x215c15d81251336 0x206c1a0880110c2 0x14c406682f70a9a 0x1c4c3ad86b11132) (w 0xbf202fc83d10e6 0x119c02f40c38176 0x1d6c35c869b078e 0xd0443980c30e6e)) (q (w 0x17e389883d1036 0x14459883bd0329 0xd8443982270012 0x20f457e87370176) (w 0x20f41a083790e26 0x4bc02f88751036 0x963ef886d004a 0x53a02fc0770d29))))) (q (q (q (q (w 0x2ee10c821d0c5e 0x1dc33381e107f1 0x1cdc03a80bb0f8a 0x31400488650a6a) (w 0x30e0a388570682 0x1cdc12d80b716c9 0x9cc1b08afd0402 0x31e29e81cd0432)) (q (w 0x3a41008b0d0149 0x31c3e2807b06c2 0x215c061887504e6 0x31e436883d1036) (w 0x14c410c80c50321 0x33457e8736819b 0xb2066c8730e26 0x37423e81b701fe))) (q (q (w 0xb0c08e8347011e 0x46c040807b01d2 0x173406687c500f6 0x9cc0618875018e) (w 0x21b440d80250e26 0xacc3e2402d907a 0xef457e851f0e6e 0x19b406483f910ea)) (q (w 0xa0431a86370d36 0x215c0a3802d0356 0x1c4c10c80c50012 0x21b440d8341004a) (w 0xb1a012c379107a 0x14d426080770d2a 0x1c6403a80e0805b 0xdd43e2824f0e6e)))) (q (q (q (w 0x17442eb8233077a 0x15342b686b11132 0x2442b815910ea 0xbc4439853101b2) (w 0x30e113841c8103 0x21cc11383790101 0x20643687df05e2 0x57443983b50071)) (q (w 0x1cda063c02510da 0x1b6457e806716ca 0x14f404081cd0432 0x204063887510ae) (w 0x31e42b8713004a 0x130429a805f09dd 0x17c36c887480bf 0x2040d7814710ae))) (q (q (w 0x1ec0d886eb068a 0x31c3e2886d1036 0x3360738713004a 0x21cc3ca807905c9) (w 0x18c442588f70186 0x1cdc11e88791702 0x1f140e680c7030a 0x20406681ab0432)) (q (w 0x30e4368713004a 0x147c13d808310e5 0x20642b808101d2 0x101c06782050031) (w 0x6653681c700f6 0x30c38980810049 0x1ec36c80248103 0x20443a40258186))))))) (q (q (q (q (q (q (w 0x23443ca4025804a 0xfe2012c0c3004a 0x230428981d105a6 0x19b41e5845f021e) (w 0x2061278b710c4a 0xd8402880130041 0x2d02010c3790fbe 0x76c1de80ef0e9e)) (q (w 0x18c447b80c500b2 0x212c16f8219029e 0x45408988f70fb6 0x21d40a7892b0c62) (w 0x94400886100a6 0x1c4c06281cd0432 0x2bf40c8873680a3 0x864298874710ea))) (q (q (w 0xc1443a4083818a 0x20c439805300a2 0x3140e68219004a 0x21d2028c0210e26) (w 0x940c083b50072 0x20e0dd86bc8073 0x30e29882191296 0x21d42d68261045d)) (q (w 0xd8401c88730186 0x8401287130012 0x14642b8051107a 0x1cdc14e82671095) (w 0xda443282a505f6 0x9402980a510ea 0xd8438980210432 0x299c0658bee80a7)))) (q (q (q (w 0xd0c44f82330dd6 0x14d43028737127e 0x1c4c062881b10ca 0x26cc00d83990042) (w 0x2c340298873077a 0x3a428f807b06c2 0x30e42b80510f8a 0x3740dc803b00b9)) (q (w 0x17603d867f0236 0xfe40d183351339 0x19b431882410136 0x1acc14b84e10bc2) (w 0xbcc02e80c50432 0x21d457e87ff0e6e 0xef402988730186 0x26cc58680130036))) (q (q (w 0x241b080e90a3e 0x94389880110c2 0x215c01082731036 0x20f402887c500f6) (w 0x4c01c80208027 0x1cdc0cc88748037 0x1ec00486f50db2 0x30400d88730a62)) (q (w 0x8410c81b10dd6 0x1443e2807b0e26 0xde4009401b8026 0x21cc23787368027) (w 0x1c4c1b0803911ae 0x21d411087c50042 0x94009801b0406 0x914298892c8037))))) (q (q (q (q (w 0x1cdc43a88730172 0x2437a86d90072 0x8400987130432 0x14401cc7c500f6) (w 0x2edc269804e80a3 0x16e40c088750266 0x1440098021004a 0x13940a68038809f)) (q (w 0x10dc010801b004a 0xe6027887300a2 0x6a442581fb0f89 0x114c23483550052) (w 0x18ec0fe85d50dd6 0x21d426885ad07b6 0x4c00d80510072 0x1c4c40d80210432))) (q (q (w 0xf2c1894013804a 0x8f41e0401b817e 0x40a010c53d021e 0x86c122894b1166) (w 0xe652a8726804b 0x1d02027c31113a1 0x83c158806701a2 0x13041b0823f0862)) (q (w 0x14e15487bc80a3 0x130429a82cd1565 0x1cb202ec4991206 0xecc18a409b8dea) (w 0x1cba061c3d90452 0x14c43eb885b004a 0x1bcc30d813a818f 0x246c34086bd01e2)))) (q (q (q (w 0x14c42a684bd0ada 0x2a41ba8052819b 0x1cbc03a8087124e 0x14cc06288650432) (w 0x4ac42d88430e16 0x14e176824d003a 0xac405a88d30541 0x1c8a068c9b3010e)) (q (w 0x1d0439086850d8e 0x2cbc49382b100ea 0x273a06dc4c1005e 0x34403a872102e2) (w 0x1f543d780db077a 0x1c2206dc4c1005e 0x34206ec0bb00a2 0x1c7a068c927077a))) (q (q (w 0x1ec06d801b01ba 0x1cea068c0d100ea 0x36e033807516ca 0x6441648ad10e75) (w 0x73429e80db0476 0x21a438b801d0f92 0x213c299802f0fc6 0xb7206dc013049a)) (q (w 0x26a43d183010972 0x2c3405489b904b6 0x3a428f867f1366 0x3761b0807b06ea) (w 0x1f8c38b80c501b5 0x36e009802f00a6 0x2552068c34101a1 0x8fc29980c50432)))))) (q (q (q (q (q (w 0x1f744248711039a 0x37406d80d10f86 0x93400e800900a6 0x151c229802f05da) (w 0x244404340538026 0x8fc05d82d90d9a 0x14c55340bb8982 0x1ee2029c013005e)) (q (w 0x20d417680dd00a2 0x934419883b003a 0x20fc01787d31082 0x210422d853300ba) (w 0x14c41a883b1066 0x4c126801d0012 0xef415f813880a3 0xbc0438927016a))) (q (q (w 0x17603c814280a7 0x1f8424c805380a6 0xbb4126802f0faa 0x1cb2068c3411212) (w 0xfe206dc84d037e 0x2d41de86db11b2 0x14cc02e8087124e 0xbb41a081cd01b6)) (q (w 0x253c029405d849a 0x14e176824d0f8e 0x14a06dc3610761 0x24241a080d100ba) (w 0x1f0a029c0db15fa 0x21bc3ee8735037e 0xbc57e80db00a6 0x5bc3dc40539212)))) (q (q (q (w 0x259c35e80db0c36 0x1f4c41989f30932 0x14448480531076 0x4c126802f0012) (w 0xaf2028c01302d6 0x2fc10686ed0672 0x18bc08a83cb0036 0x8fc10e85df0176)) (q (w 0xe2029c45506d6 0x19fc01686dd0196 0x203c02987b500f6 0x207c0b3881d156a) (w 0x1f3c40a82ed06d6 0x204422a8533005e 0x744098819049a 0x1c9c16787b4805b))) (q (q (w 0xbc3e78afd01b6 0x207410d800f101e 0x2044299802d1212 0x93402888190f9e) (w 0xb6009802f0012 0xfc12d81a102c1 0xbc1b085450b92 0x31405b84ec8073)) (q (w 0x74187870b04b6 0xa4c318403f86c2 0x2164081821b00a3 0x216c29c823f007e) (w 0x44420e403f803a 0xac452d853100a7 0x213c4d98927003e 0x21a439d86af00ea))))) (q (q (q (q (w 0xfc0b682b3021e 0xfe00e835d039a 0x22644d9838f124d 0x1c7c34a80751202) (w 0x1f243de801b0192 0x15ea00dc341003a 0x14941808c030852 0x26e400f845104b6)) (q (w 0x26cc58682f50b92 0x3a42a3854506ea 0xd8401f801b00f6 0xe4017801d06ba) (w 0xe605a836e8037 0x1dc3178a230926 0x1c1c3dc821900f6 0x1f4c420853502da))) (q (q (w 0xd74017801b106a 0x33c0ad401b803a 0x93c390807507ba 0xfe3eb81870466) (w 0x14c42a682bf0ad9 0x1ec03b82650d62 0x130429a803f0f5e 0xfe017801d0fae)) (q (w 0x1c644e483f10f7d 0xbc01f87e280bb 0x99201fc01d06ba 0x741b088d7018e) (w 0x1af44a54077805e 0x8fc29c821b0316 0x99418d873a816f 0x2ee0b6836111ae)))) (q (q (q (w 0x1da02ec0cf00b9 0x4c016803f0176 0xf7400c40778012 0x1ef413280c70033) (w 0xdd205dc02f003a 0x86c0c7871f0466 0x235c1328531004a 0x960d5801d06c2)) (q (w 0x62061c0c30a3d 0x30c4274019803a 0x943e4826515e2 0xfc1c880770176) (w 0x24009802d0036 0x1c4410c814e8037 0x43c49488830c5e 0x1f7400e8855039a))) (q (q (w 0x219439a403f805e 0x172417a801f0e22 0x1f0c03d85450a8e 0x21c400e883b007e) (w 0x2da00fc02f0fba 0xbc3ee82650a62 0x4c438802d0012 0x66405c8710807f)) (q (w 0x99439a85310436 0x7c01f87c30032 0x2400d88710fba 0x660168013005e) (w 0x26cc15882bf00a5 0x14c4017800700f2 0xd7448487e10037 0x7e017801d0fae))))))))) (q (q (q (q (q (q (q (q (w 0xbc00f80db0f5d 0x21640df872e803f 0xfe57e801d106a 0x14e395831b107d) (w 0x2bf4159801b0e71 0x242457e803f00a6 0x6e00f801d06ba 0x1ee43e380bf054d)) (q (w 0x242457e80db0e3e 0x6e55b801f0036 0x1cd200fc0bf0041 0x8642a801f15fa) (w 0xfe00e81f306e1 0x20ec484802110dd 0x1f0c01787dd003a 0x6455b801b007e))) (q (q (w 0x6601680130012 0x25ac3938ad10cb1 0x94407401b82be 0x1ed403d805f0036) (w 0x204c1ae881f02da 0xbc3e781ab003a 0x86c40e401b9032 0x18bc09f81510b3e)) (q (w 0x1d444b80970a46 0xd741598727151a 0x1f3c40c801d1026 0xfc3da857f005e) (w 0x8455b880e8043 0x2401680190036 0x26c41940198026 0x29423a80a68037)))) (q (q (q (w 0x743eb85b314c2 0xafc08881de8043 0x73401087e10a62 0xdd2010c01d0fae) (w 0x1ebc012cbcb0152 0x9ac58682b10042 0xd8449389b30476 0x1f5c3e7827508be)) (q (w 0x8603a802f003a 0x23dc23a84a70fa9 0x7a43f0861f14c2 0x734087824f129a) (w 0xb600e87d70a6a 0x2c343d18ac51685 0x1de403d83610a3e 0x1c8401687af007f))) (q (q (w 0xbc3f182750042 0x31402c402187e6 0x21dc3e38715005b 0xd4401a805a80a7) (w 0x1bec36a80c5013e 0x207c22f8110806b 0xd414d816f10b6 0x1acc31885e10ed6)) (q (w 0x1b6c0298531097a 0xac40028ac9004a 0x8ec1358b0d077a 0x741b089271366) (w 0x1b4c03a82750042 0x744289893a800b 0xdf41bf83bd0562 0x2162012c10f039a))))) (q (q (q (q (w 0x20201ac7bd029a 0xfdc39c881d017e 0x1c7c4b087c680a7 0x1cea01ac03500a6) (w 0x216c43b87c9003e 0x74564803f006a 0x9d401083f309ca 0x16fc02e4005800a)) (q (w 0x6a00fc6d3003a 0x1ee448d877901ea 0x27cc14d85310a9a 0x249c5fe83bd1592) (w 0x9d442080750142 0xbc002801f0fa6 0x1ee448a80248037 0x1f4c01f845f048a))) (q (q (w 0x210440788350e56 0xbc00e83611652 0x2a14002801b04ea 0x1600480130032) (w 0x20b2004cb89091d 0x22ba009c005162a 0x22841e3401996f6 0x42406f401b930a)) (q (w 0xa40d68137026a 0x21740ab401f88ce 0xbb404740218a9a 0x1a012c2e9023e) (w 0x5c5e04035808e 0xfe436881b028e 0x1a029c2190581 0xd6c315405995a2)))) (q (q (q (w 0xcfc50f899d0a9e 0xb841fc82410c1e 0x18e433684ab046e 0x202c35e86b10d76) (w 0x18202ec3a901aa 0x1a02fc0cb006a 0x1860508b7b00e2 0x1b0c30d88870505)) (q (w 0xf444e081970d96 0x734002882d10ea 0x4c41e804910e6 0x1a640a040718e6e) (w 0x5d403ac00705da 0x2d1c04581b5045a 0xef42c08b4f0fce 0x14144807101b2))) (q (q (w 0x21cc11380611036 0x1f7c009883d0092 0x4f421640778f8a 0x1e61b485270866) (w 0x8b403a81750115 0x26d203ac0d9165a 0x168432d87eb0a2a 0x13c434b8695110e)) (q (w 0x1e44258bc10932 0xbfc18180750336 0x110c1908333173a 0x144168415081e) (w 0x21cc113886d01b2 0x4c41e87df0092 0x22c0da807480f3 0x1f9c1d982b7168e)))))) (q (q (q (q (q (w 0xa24038807700f2 0x21b406c865f1036 0x1f7c0248873044e 0x18439b806d107a) (w 0x1441687c50026 0x184606406d8e26 0x12459681ff0462 0x1b42e281c1045a)) (q (w 0x5e43ef8013107a 0x20f403685c50092 0xd5a030c7df0026 0x10541908393170a) (w 0xc7c439406d876a 0x33c43683d700da 0x20b438980570e6e 0x4c41e823f000a))) (q (q (w 0x1c401b85c680e3 0x14139882d1036 0x1f14030807190ea 0x14c4060861280eb) (w 0x1d2443986eb168e 0x2524486806d170a 0x33c10c81cd07ae 0x20b402b873707c6)) (q (w 0x1de009883d000a 0x3fc083842700fd 0x7944a2852d036e 0x2c41b481d70466) (w 0x11c2af83630736 0x18c44d886eb046a 0x5bc30888f71106 0x184002865f000e)))) (q (q (q (w 0x10342d188730f8a 0x20f45bd80cf07c6 0x1e1c32140798026 0x74c35e84f10002) (w 0x2c30c861b0d2e 0x14c4003816f053e 0x157c1b1839b0112 0x33c2068333046a)) (q (w 0x77407d80f907c6 0x259a000c1cd0932 0x1bac000839d0106 0x212c5e0849901da) (w 0x1cdc43688611002 0x21cc416881b00ae 0x18438980770b46 0x20f403a87c5000a))) (q (q (w 0xbb403c40018026 0x1f9c026800680f3 0x1dc000807900f7 0x1c4c02b873710da) (w 0x14030882d0f8a 0x603a8013107a 0xf5c20a8321062d 0x13e027856c80eb)) (q (w 0x70c01880351611 0xa2c1eb82ee806b 0x1e606785ad11f2 0x1d1c06080350dd5) (w 0x1214439807910ea 0x20f400080610f8a 0x15c39b40018026 0x184002882d0002))))) (q (q (q (q (w 0xdca000c7130f8a 0xdc4164035819e 0x1fe40d8061800a 0x78c16d802701f9) (w 0x18dc47b864900ca 0x261c15286310c66 0x72c29482330866 0x5040fa81f702e6)) (q (w 0x59407f800b023a 0x2e410c811b000e 0xad43cb841f068a 0x206c400801710ae) (w 0x280c43a803f0a62 0x1bac0d7821910e6 0x20b4436834701ae 0x1f7c01a87370172))) (q (q (w 0x4009883d04de 0x4740fb4017800a 0x261c00380850466 0x212c3a9869f0c72) (w 0x1bac03f8873002e 0x206c436834701ae 0x1cdc38980b90432 0x413787df006a)) (q (w 0x5e1768013107a 0x4009826f1079 0x5040828148804f 0x21d44d48a030336) (w 0x1f7c00b8005105a 0x1544046403f8e6e 0xd7c21f8189022e 0x105c0f186111202)))) (q (q (q (w 0xb7c0a0884b01de 0x5940dc81cb08a6 0xfc08d81f5011e 0x47415a81f70466) (w 0x1c42b83190016 0x144168861004a 0xd439b801703ce 0xd1c3898219016a)) (q (w 0x1f7c009883d0002 0x21cc3cb8531004e 0xbb4000881b00fe 0x15b4185806a8003) (w 0x3cc03484ef09e2 0x6c441869b0d7a 0x184430b861b099e 0x1bac20e81ad068a))) (q (q (w 0x1c4c5ec8295044e 0x20b443088010032 0x3640008467000a 0x124439854d0a62) (w 0x1fcc39b8013107a 0x20f4416804910e6 0x1432f881b0026 0x1f7a00bc86d0f8a)) (q (w 0x1f1443a801700e2 0x661a78208802f 0x104c2cd83230fcd 0x6e2d880d90b02) (w 0x7a00cc3b30031 0x1bac441860300ca 0x91c30886170c32 0x89c4c7841d17b2))))))) (q (q (q (q (q (q (w 0x21cc39b87130a62 0x36402480d3010e 0x4002882d10c2 0x4c41e886d039a) (w 0x23dc2ee86ea804b 0x22b4439816f17b2 0x15c03b87370b46 0x4c41e886d105a)) (q (w 0x1f1400b80250fbe 0x5e38980051036 0x1fcc012cb7b0e6d 0x1f14002865f105a) (w 0x4c41e804910e6 0x2e7400c86ea804f 0x180c032801b003e 0x186411982471106))) (q (q (w 0x10744c786110c2e 0x4002882d10c2 0x21cc1138531039a 0x1cdc009883d0092) (w 0x21b4009883d01a6 0x9c43a87131036 0x9200cc0170f8a 0x5c3e2882d00ae)) (q (w 0x1c4c00c80050fbe 0x1cdc127898e802f 0x96429882271712 0x1242e2844710e6) (w 0x20f4002882d01b2 0x1baa00cc7130026 0x33c06b87370456 0x4c41e8005105a)))) (q (q (q (w 0x223c5eb401b8002 0x21c43980070a62 0x1f7c10c801b00de 0x20f43e287130032) (w 0x23dc192401f8026 0x7ac037861f10e6 0x1c4c00c87df0036 0x19c0e68013107a)) (q (w 0x6600b87c5003e 0x3642238b9d04b1 0x394375401f8b5a 0x1b0414581a9173a) (w 0x4002882d0036 0x1f7c03c87370b5a 0x1c4c009883d003e 0x5c3e2801910ea))) (q (q (w 0x1b2c2648bbe802f 0x1cdc1e88a091452 0xcc11982570016 0x20b4430880106b2) (w 0x5c06c8467000a 0x12443982270a62 0x40d68013107a 0x206c5ec86eb068a)) (q (w 0x20f400b80d9068e 0x184439400b8026 0x33c39b84570033 0x20f4002882d016a) (w 0x2fca00dc8750026 0x1c1b481230466 0x1d41de81970042 0x1fc43985c7081e))))) (q (q (q (q (w 0x4c41e80170002 0x86400d882d11e6 0x21d400587df000a 0x55a012c81b10da) (w 0x2c0435e82330c72 0x21cc2e385311296 0x941ce87e7076a 0x6c0008013107a)) (q (w 0x21d400587df0432 0x6200dc81b10da 0x412283d10042 0x20b447988751036) (w 0x1cc00d4019800a 0x2c3ef80190e6e 0x2e43a886d002e 0x1c4a00cc03710e5))) (q (q (w 0x254452400b8016 0x10340038047171e 0x1cc06780af0162 0xf8c134812900f6) (w 0x20f40058001019e 0x1d1200dc0170026 0x125c4f588730a62 0x1540d980410086)) (q (w 0x21844008029068a 0x18c447b81ab08ce 0x288c31a869b0bce 0x4009883d0172) (w 0x1a8c03640218432 0xf5411a40258b46 0x4ea013c40f082a 0x14c41998033878e)))) (q (q (q (w 0x2e7415682b8807f 0x215c0a2803f081a 0x18bc48088611002 0x1a6c318888711ee) (w 0x86405c8a230c6a 0x944398af11096 0x1cdc01086eb01ae 0x21b440d87130036)) (q (w 0x20f4005818d0fbe 0xfe00080170026 0xd8c5a289810125 0x18c24b829e8083) (w 0x2e142068b9d055a 0x18c401f841b0082 0x212c10c80b91446 0x35c012887315e2))) (q (q (w 0x6c39b80210dd6 0x1f7c436881b0e26 0x4c41e800b031a 0xa9a01fc001002e) (w 0x94439803f073a 0x2e401086eb01ae 0x4389801b0e6e 0x6343ef886d1036)) (q (w 0x5c009883d0016 0x1bac21080188017 0x33c06b87df0e6e 0x4002882d01b2) (w 0xc7200cc013107a 0xccc12a80450996 0x221c51784150ad6 0x1b1c1ce83a30756)))))) (q (q (q (q (q (w 0x2b7c44e81650d86 0x1cdc1ac82330326 0x96422383bd1712 0x139400b88010b8a) (w 0x15341138531056a 0x20b4000806f10e6 0x215c00c800b000a 0x4c41e881b0e26)) (q (w 0xeac055401b90ea 0x38c4a5838b0746 0x22644438a2f0c02 0xcbc31786310c66) (w 0x1f7c0d480c10f4e 0x14c4113854d0036 0x2184400806f10e6 0x2c2728013107a))) (q (q (w 0x117c002882d11e6 0x1c4c43a88570032 0x1bac40d80010052 0x460e280108037) (w 0x10d44258a2f04b9 0xc2408384f70202 0x8c02f817f0076 0x20b40038bd900b6)) (q (w 0xe3440d8001000a 0x20f400583530012 0x1410a82c50026 0x1bc43982270036) (w 0x21d442b80190016 0x1c4c009883d1036 0x8e05c84568043 0x226419884bf1409)))) (q (q (q (w 0x12c35882cb0466 0x252c02683e111c6 0x1cc010839d0fce 0x14c411380230e6e) (w 0x20b4479806f10e6 0x1c4c43a8019000a 0x443ef83531036 0x20f400b800b0036)) (q (w 0x2b6410840198026 0x1e5c090817502fa 0x111c1908415033a 0x5c06c85c50122) (w 0x6e009883d0016 0x196c093851d1369 0x17f403388f70d9e 0x66c07584cf0bfe))) (q (q (w 0x118c07a846509fa 0xcb419382f91096 0x111c3f383bd07f6 0x4002882d04b2) (w 0x2c2e280911036 0x4c41e80d9002e 0x21cc11388f30036 0xa4002882d006e)) (q (w 0x6e40d80010dd6 0x5940a582430259 0x2b6407781010416 0x252c42583a30756) (w 0x226447b8887145e 0xcbc3178631092e 0x1f7c0d480c10f4e 0x440086eb0036))))) (q (q (q (q (w 0x14c4479800b09ca 0xdc439854d044e 0x21d4002882d1036 0x1c03e8b8e8037) (w 0x28bc36185890466 0x103410983bd1096 0x139c2a688f30012 0xd4c11380230e6e)) (q (w 0x5c00580110fbe 0x401b887310ea 0x35c002882d1036 0x20f438980190036) (w 0x46408640098026 0x28140b280890306 0x6f405686391132 0x12c35e86b10466))) (q (q (w 0x252c18883e111c6 0x1cc004839d0fce 0x443ef80230e6e 0x89c2a6801b01ae) (w 0x10dc01b88730a62 0x20b443a88f30032 0x206c009883d000a 0x1c4c00584e5002e)) (q (w 0x20f400f800a8013 0x28bc2ff40118026 0xf5401e401992d2 0x2d1200dc5ad173a) (w 0x5543a4819d0126 0x6c20581ef069a 0x5c03c80191096 0xa438982190b5a)))) (q (q (q (w 0x1f7c00081a91036 0x20f400484190022 0x181a00cc00b0026 0x42c5c1814b133a) (w 0x15c416d8135067a 0xa9444386490c02 0x18c431980f501e6 0x14842a582990ea2)) (q (w 0x5940e78277132a 0x7bc119859512ae 0xf7c1a4856309aa 0x1e43f387370622) (w 0x16b427288611002 0xad410c80170016 0x206c014845f105a 0x1f7c06080010352))) (q (q (w 0xe7438980090022 0x641da88730a62 0x14009883d10ae 0xa2c5ce80e48037) (w 0x7e37580d70b5a 0x24009883d0036 0x2f1c4ca401b8016 0x8cc0bb845308d2)) (q (w 0xf7c1a4856315f6 0x8642d6881b0002 0x6c3a687370172 0x4c41e800b002e) (w 0x1c4c00480110fbe 0x43f380188003 0x2400f8013107a 0x60058013107a)))))))) (q (q (q (q (w 0x1b72004c0c10e8d 0x2e36f86e1070a 0xb1c08385f10d29 0x151c039845303ee) (w 0x279c119823f0f6a 0xf0c39380cb0016 0x207c260821910ca 0xe1440988190f9e)) (q (w 0x343fb802f016a 0x400e80050166 0x46126884e8017 0xb2009c0050349) (w 0x5e00280b30786 0xa444e3823313d9 0x1ed40398bcb000e 0xf0c4328727002e))) (q (q (w 0x4c4098819103e 0xbc5d780c50432 0x7400280b30fee 0x2e005800d0002) (w 0x58a00bc0011212 0x29044bc401980e6 0x1cc29281d50006 0x1b72001ca0704d2)) (q (w 0x934408805300b2 0xa9c01787cf018a 0x1f3c06280570e4e 0x144068001005e) (w 0x5c40e87030752 0x1c9a00dc0131032 0x741de83c50006 0x1c9c473805c8007)))) (q (q (q (w 0x20543f28019049a 0x1f3c06288190a62 0x144068003005e 0x1f3c06282a70002) (w 0xea400d87b5005e 0x4c40c881d0e06 0x3400b800b0002 0x1cec02c86ee8007)) (q (w 0x4e01787d88017 0x159a00bc02f0fc5 0x9fa00cc9011132 0x200dc4150766) (w 0xbc000401f84ca 0x15ac1e78b748043 0x1af42eb8c1306da 0x77c308861b1132))) (q (w 0x13040e685311562 0x1405980990a9a 0x2adc00b80010256 0x1ebc0018001044e) (w 0x96001801f0042 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031669),(1,16107962421),(2,1761333),(3,134),(4,38388006751547119590678545),(5,139646432690192),(6,1835104),(7,616562146253667680506291388469),(8,1144051203006300200),(9,16710983744),(11,139654687866944),(12,1022593786340566717746348089438),(13,9445746398264955240607),(14,2040039),(15,15100510261),(16,1581109),(17,38388006850631809420746781),(18,8855256872639468576797),(19,9445881507354093289617),(23,2040001),(24,9731907624),(25,275402997032959604222334835558349425582274791095050281),(26,123707340349480),(28,12281438241),(39,63142528568091532698277589014886711342),(40,1445724203889647669),(43,3210026233041367851037),(44,1302673),(76,67),(78,314474553079768619039928582175),(81,52),(89,1753174),(94,2576175540341064555076347834392593),(102,172884213875445638686747434715817770917929),(118,37783101282021518969380881),(123,139654150996065),(149,16710942784),(152,6267544374017579297857590547357737),(174,38388006967746290789048373),(180,420610109544294033325885302574594197520437),(183,1387177409069375541),(207,13577312601638340780073),(211,1148554810285105371),(217,111225344855152481691770897),(228,107599010100150317097590829),(246,37783433336941040000999469),(248,2535605767862373051751216791896108),(271,123707340349576),(273,1416267480067610104824027446399264823448043566),(274,1387177408263987241),(282,123709689569425),(293,16710942792),(294,16711983144),(314,16712081448),(318,314474553079777633937241112607),(322,37783101282035263670394928),(323,1148541615004664012),(337,945894393560867997995703713862),(360,1499287),(362,3691789775305025165071558646399017),(405,4686036006802416918581),(419,12282232968),(428,12752183456),(430,131956831232041),(484,284382463092720672748760136570124221054430188711354409),(491,1153045214363123871),(584,2576175538225075449395465035399212),(741,38388006967746293205090369),(827,3416421),(833,3449191),(845,3481969),(963,14020088509751603241019),(975,1080969473349263401),(979,11806479192864413949969),(1013,14020088513050473963580),(1075,111225344855152482161532969),(1091,3416445),(1100,3383679),(1112,108203214782563847118823494),(1124,1049444273005002792),(1141,569488085552399661013181997104),(1147,3416373),(1152,3383655),(1158,1153061707440586911),(1165,37783433390979285176983588),(1170,1013429776952729672),(1176,5152356030023180206816579912515638),(1188,1153045214564819104),(1192,14093884498193632993367),(1194,35061247124809994111172640),(1196,37783433354935644281241632),(1229,14093884496544566927454),(1231,14130714927699528908848),(1234,16711950529),(1251,104465886683271),(1273,138555176222816),(1282,14093884498194169970750),(1297,11806425149670160670752),(1298,314474553079777614144354091049),(1303,1878056573977665577),(1305,1080990367291875392),(1307,131948911771664),(1313,2576128491667288936085707345477676),(1346,17114800369),(1370,16980582625),(1371,17114800353),(1380,16980582641),(1391,14093884498192559169598),(1428,16712081633),(1448,131952066830448),(1487,1121528257067221088),(1494,126456051982423),(1495,105559626539072),(1509,100616052662408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506352 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1c82014c02f0fb9 0x27cc01a88c904fa 0x42a383f3156a 0xd144cf8a04805b) (w 0x271c36b879f0466 0x33c5e580070056 0xde1f98ab513e6 0x6435886110791)) (q (w 0x1b14341853105a2 0x1c841e8854d1336 0x5c260802d006e 0x14ec0098099156e) (w 0xa409580050166 0x89c00e8a330f9e 0x41f98ab513e6 0x40148025134a))) (q (q (w 0x2442d40138006 0x1cbc02c8ab70dca 0x5e00e87bd00ae 0x15fc0ae824d1261) (w 0x5c15a856504e6 0x2c0768010802f 0x1f22005c057156e 0x2e00b800b156e)) (q (w 0x8d437280510f4d 0x216c2d481a7121a 0x1ef402b872f0656 0xa8a008c219003a) (w 0x127c48088991486 0x288c4ac862f0942 0x90c11c854d0356 0x6c2094017944a)))) (q (q (q (w 0x6606783d7046a 0x5c06080590da9 0x26410c815d05aa 0x73409881de8037) (w 0x13a012c5310432 0xd5c1ce8867033e 0x644a4840f0666 0xd7406783e3121a)) (q (w 0x18c444385a9003a 0xca00cc6350d36 0x18bc4808531068a 0x18d434d863111ee) (w 0xecc14384128053 0x16a406b8027046a 0xa601487a6804f 0x1f240d380270daa))) (q (q (w 0x4415a801b004a 0x6ac47580990432 0x2c1ae801d175a 0xc000801d003e) (w 0x2e00280b30026 0x249436e80190f4d 0x16a40d3890d049a 0x15c40f88110e4e)) (q (w 0x7c298815d001e 0x7400588130f6a 0x4c10c80030002 0x2e00280b30132) (w 0x2adc397809d10b5 0x741268843006a 0x1405982190002 0x35c01883468023))))) (q (q (q (q (w 0xf4405e86e30033 0x14ec2e580350e5a 0x1e1c0f888b08037 0x221c48081c90fd6) (w 0xa1434b86950cee 0x6437781af0366 0x6c42784170932 0x14c404c824d156e)) (q (w 0x4422d82b50a76 0x1405982190002 0x3c12688108023 0x3e10c80010022) (w 0x304008c1cb12a9 0x54372823303ea 0x1cc003802b138e 0x216c011872f043e))) (q (q (w 0x14c410c801d156e 0xeac52182228033 0x90c06682250746 0x86451281690472) (w 0x864014401b8356 0xd1c0158006804b 0x2adc01286ef01ae 0x6429d88eb0036)) (q (w 0xd7400280b30132 0x3c0d58001003a 0x33c1ac4019803e 0x289401182330e4e) (w 0x644098ab7103e 0x74005801f001e 0x4c10c80030002 0x28da005c0050166)))) (q (q (q (w 0x8645cf80090046 0x2c00f800107e6 0xc00980050166 0x8cc00881f48013) (w 0x1c06089c7002a 0x87c0398b510dd2 0xfcc5cf80230e6a 0x243e185310432)) (q (w 0x4c059800b003e 0x1e0018001000a 0x1c5a004c01f0005 0x93455b87090b96) (w 0x1c1415a801d0e16 0x1bf400e870b000a 0x2438180010042 0x2e00387110006))) (q (q (w 0x1c1437d813102dd 0x1c3400e870b000a 0x24010800b0dfa 0x3e00080070e22) (w 0x1c5c00b80391449 0x1c3437f82b5156e 0x1c4422e86fd0436 0x3c381801d0e16)) (q (w 0xc01080050e0a 0x4003800b0012 0x1e0178bae8007 0x262a384751021) (w 0x340008b290005 0x2cc00380008017 0x2003c00b000a 0x246a006c00304ea)))))) (q (q (w 0x254456f82390922 0x3e51781ed0d86 0xc1c28ac91039 0x4600080050166) (w 0x3d420b8459001d 0x153410d824b0012 0x3dc1e180110a62 0x2640018001070a)) (w 0x1c00680050166 0x40018a850016 0x146 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h44 h60 h64 h74 h76 h92 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4097 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1478 85),Z2470,Z3510⟩,⟨Z557,(R (R Z1632 u28 28) u64 64),(R Z2697 u100 100),Z3786⟩,⟨(R (R Z930 u66 66) u90 90),(R u101 Z1933 101),Z2911,(R Z3948 u78 78)⟩,⟨(R u21 Z1130 21),(R (R Z2221 u108 108) u123 123),Z3225,Z4026⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1516,Z2562,Z3575⟩,⟨Z724,(R u101 (R u65 Z1703 65) 101),Z2768,Z3833⟩,⟨Z980,(R u101 Z1986 101),(R u121 Z2939 121),Z3966⟩,⟨Z1191,Z2333,Z3292,(R Z4043 u90 90)⟩⟩,⟨⟨⟨Z305,Z4140,Z305,Z305⟩,Z1561,Z2619,Z3641⟩,⟨Z791,Z1809,Z2811,Z3881⟩,⟨(R Z1036 u92 92),Z2028,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z3983 u90 90)⟩,⟨Z1226,Z2386,Z3308,Z4060⟩⟩,⟨⟨⟨Z404,(R Z4156 u60 60),Z404,Z404⟩,Z1592,Z2659,Z3733⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),Z2856,Z3909⟩,⟨(R u85 Z1073 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z3144 121),Z4009⟩,⟨(R (R Z1312 u10 10) u28 28),Z2417,Z3337,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4101,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1493 85),Z2481,Z3519⟩,⟨Z618,(R Z1653 u92 92),(R u37 (R u21 Z2716 21) 37),Z3792⟩,⟨Z941,(R u101 Z1938 101),(R u57 Z2917 57),(R Z3953 u78 78)⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),(R Z3234 u64 64),Z4030⟩⟩,⟨⟨⟨Z160,Z4128,Z160,Z160⟩,Z1520,Z2579,Z3589⟩,⟨Z760,Z1728,Z2778,Z3854⟩,⟨Z985,(R u101 Z1996 101),(R u121 Z2943 121),Z3971⟩,⟨Z1199,Z2345,Z3296,(R (R Z4047 u60 60) u90 90)⟩⟩,⟨⟨⟨Z332,Z4144,Z332,Z332⟩,Z1566,Z2639,Z3654⟩,⟨(R Z799 u12 12),(R Z1814 u100 100),Z2815,Z3885⟩,⟨(R Z1040 u92 92),Z2045,(R (R (R Z3104 u92 92) u108 108) u122 122),Z3988⟩,⟨Z1232,Z2391,Z3314,Z4064⟩⟩,⟨⟨⟨Z525,Z4160,Z525,Z525⟩,Z1598,Z2674,Z3759⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),(R Z2880 u64 64),Z3914⟩,⟨(R u21 Z1080 21),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3179 u64 64),Z4013⟩,⟨(R Z1363 u28 28),Z2425,Z3408,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4106 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1504,Z2485,Z3563⟩,⟨Z624,(R Z1658 u92 92),(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨Z946,Z1958,(R u57 Z2922 57),(R Z3957 u78 78)⟩,⟨(R u85 Z1166 85),(R u101 Z2310 101),Z3247,(R Z4034 u90 90)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4132,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1551 u78 78) u90 90),(R Z2591 u122 122),Z3615⟩,⟨Z775,Z1765,Z2793,Z3873⟩,⟨(R Z1011 u28 28),Z2009,(R u57 Z2953 57),Z3975⟩,⟨Z1215,(R u106 Z2361 106),Z3300,Z4051⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4148,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1580,(R Z2646 u123 123),Z3665⟩,⟨Z812,Z1822,Z2837,Z3900⟩,⟨(R u85 Z1060 85),Z2053,(R u57 Z3112 57),Z3998⟩,⟨(R u57 Z1245 57),Z2401,Z3318,Z4069⟩⟩,⟨⟨⟨(R u76 Z543 76),Z4164,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1605,Z2680,Z3764⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64),(R Z3940 u78 78)⟩,⟨(R u85 Z1103 85),(R u44 Z2179 44),Z3183,(R Z4017 u90 90)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2434,Z3470,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4110 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1512,Z2511,Z3569⟩,⟨(R (R Z670 u69 69) u73 73),(R u37 (R u1 Z1677 1) 37),Z2764,Z3828⟩,⟨Z962,(R u37 Z1970 37),(R u57 Z2926 57),Z3962⟩,⟨(R u85 Z1171 85),(R u101 Z2322 101),(R Z3260 u123 123),(R (R Z4038 u90 90) u100 100)⟩⟩,⟨⟨⟨Z262,Z4136,Z262,Z262⟩,Z1557,Z2615,Z3619⟩,⟨Z780,Z1782,Z2802,Z3877⟩,⟨Z1019,Z2019,(R u57 Z3012 57),Z3979⟩,⟨Z1221,(R u106 Z2372 106),Z3304,Z4056⟩⟩,⟨⟨⟨Z400,Z4152,Z400,Z400⟩,Z1586,Z2651,Z3686⟩,⟨(R u76 Z822 76),(R u44 Z1836 44),Z2842,Z3904⟩,⟨(R u85 Z1065 85),Z2064,(R u121 Z3132 121),Z4002⟩,⟨Z1293,Z2413,Z3327,Z4073⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z1628 u28 28) u64 64),Z2688,Z3778⟩,⟨Z901,(R u37 Z1911 37),Z2906,(R (R Z3944 u78 78) u90 90)⟩,⟨(R u85 Z1109 85),Z2211,(R Z3207 u122 122),Z4021⟩,⟨(R Z1393 u123 123),(R Z2459 u64 64),Z3498,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4098 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1481 85),Z2471,Z3512⟩,⟨Z558,Z1641,(R Z2698 u100 100),Z3787⟩,⟨(R (R Z933 u66 66) u90 90),(R u101 Z1934 101),(R u57 Z2914 57),(R (R Z3949 u78 78) u100 100)⟩,⟨(R u21 Z1131 21),(R Z2222 u123 123),Z3228,Z4027⟩⟩,⟨⟨⟨Z139,Z4125,Z139,Z139⟩,Z1517,Z2563,Z3577⟩,⟨Z725,(R u101 (R u65 Z1704 65) 101),Z2770,Z3835⟩,⟨Z982,(R u101 Z1987 101),(R u121 Z2940 121),Z3967⟩,⟨Z1193,Z2339,Z3293,(R Z4044 u90 90)⟩⟩,⟨⟨⟨Z308,Z4141,Z308,Z308⟩,Z1562,Z2620,Z3649⟩,⟨Z792,Z1811,Z2812,Z3882⟩,⟨(R Z1037 u92 92),Z2029,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3984 u90 90)⟩,⟨Z1227,Z2388,Z3309,Z4061⟩⟩,⟨⟨⟨Z405,(R Z4157 u60 60),Z405,Z405⟩,Z1595,Z2660,Z3735⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),Z2858,Z3910⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2096 106) 121),Z3155,Z4010⟩,⟨(R Z1313 u10 10),Z2418,Z3339,Z4078⟩⟩⟩,⟨⟨⟨⟨Z88,Z4102,Z88,Z88⟩,Z1500,(R Z2482 u108 108),Z3521⟩,⟨Z619,(R Z1654 u92 92),(R u37 (R u21 Z2719 21) 37),Z3810⟩,⟨Z943,(R u101 Z1939 101),(R u57 Z2918 57),(R Z3954 u78 78)⟩,⟨(R u21 Z1144 21),(R u37 Z2284 37),(R Z3235 u64 64),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4129,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1530,Z2583,Z3591⟩,⟨Z771,(R Z1734 u42 42),Z2790,Z3861⟩,⟨Z988,(R u101 Z1997 101),(R u121 Z2944 121),Z3972⟩,⟨Z1200,Z2349,Z3297,(R Z4048 u90 90)⟩⟩,⟨⟨⟨Z335,(R Z4145 u60 60),Z335,Z335⟩,Z1569,(R Z2641 u123 123),Z3658⟩,⟨(R u76 Z808 76),(R Z1815 u100 100),Z2823,Z3886⟩,⟨(R Z1041 u92 92),Z2046,Z3105,Z3991⟩,⟨Z1235,Z2392,Z3315,Z4065⟩⟩,⟨⟨⟨Z528,Z4161,Z528,Z528⟩,Z1599,Z2675,Z3761⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1896 101),(R Z2881 u64 64),(R Z3915 u60 60)⟩,⟨(R u21 Z1081 21),Z2170,(R Z3180 u64 64),Z4014⟩,⟨(R Z1364 u28 28),Z2426,Z3452,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4107 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1507,(R Z2486 u108 108),Z3564⟩,⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z1659,(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨Z954,(R u37 Z1959 37),(R u57 Z2923 57),(R (R Z3958 u60 60) u78 78)⟩,⟨(R u85 Z1167 85),(R u101 Z2311 101),Z3253,(R Z4035 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4133,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1553,(R Z2592 u122 122),Z3616⟩,⟨Z776,Z1771,Z2796,Z3874⟩,⟨(R Z1013 u28 28),Z2011,(R u57 Z2955 57),Z3976⟩,⟨Z1216,(R u106 Z2366 106),Z3301,Z4052⟩⟩,⟨⟨⟨Z359,Z4149,Z359,Z359⟩,Z1583,Z2647,Z3668⟩,⟨Z813,(R u44 Z1823 44),Z2838,(R Z3901 u90 90)⟩,⟨(R u85 Z1061 85),Z2057,(R u57 Z3117 57),Z3999⟩,⟨(R u57 Z1251 57),Z2409,Z3321,Z4070⟩⟩,⟨⟨⟨(R u76 Z544 76),(R Z4165 u60 60),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1606,Z2682,Z3773⟩,⟨Z897,Z1905,Z2887,(R Z3941 u78 78)⟩,⟨(R u85 Z1106 85),Z2183,(R Z3184 u64 64),Z4018⟩,⟨(R (R Z1390 u92 92) u123 123),Z2435,Z3488,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z4111 u60 60) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1513,(R u121 Z2516 121),Z3570⟩,⟨(R Z694 u10 10),(R u37 (R u1 Z1678 1) 37),Z2765,Z3829⟩,⟨Z967,(R u37 Z1972 37),(R u57 Z2927 57),Z3963⟩,⟨Z1182,Z2325,(R Z3262 u123 123),(R Z4040 u90 90)⟩⟩,⟨⟨⟨Z289,Z4137,Z289,Z289⟩,Z1558,Z2616,Z3620⟩,⟨Z781,Z1785,Z2803,Z3878⟩,⟨Z1022,Z2023,(R u57 Z3013 57),Z3980⟩,⟨Z1222,(R Z2379 u78 78),Z3305,Z4057⟩⟩,⟨⟨⟨Z401,Z4153,Z401,Z401⟩,Z1588,Z2653,Z3716⟩,⟨Z823,Z1841,Z2849,Z3905⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),(R u121 Z3137 121),Z4003⟩,⟨(R (R Z1309 u10 10) u28 28),Z2414,Z3328,Z4074⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z1629 u28 28) u64 64),Z2691,Z3780⟩,⟨Z903,(R u37 Z1913 37),Z2907,(R Z3945 u78 78)⟩,⟨(R u85 Z1110 85),(R (R Z2217 u108 108) u123 123),(R Z3209 u122 122),(R Z4022 u100 100)⟩,⟨(R u21 Z1449 21),Z2463,Z3501,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1487 85),Z2475,Z3515⟩,⟨(R u76 (R u74 Z592 74) 76),Z1642,Z2700,Z3789⟩,⟨(R (R Z934 u66 66) u90 90),(R u101 Z1936 101),(R u57 Z2915 57),(R Z3951 u78 78)⟩,⟨(R u21 Z1133 21),(R u44 Z2228 44),(R Z3232 u64 64),Z4028⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,Z1518,Z2565,Z3578⟩,⟨Z736,Z1712,Z2771,Z3839⟩,⟨Z983,(R u101 Z1988 101),(R u121 Z2941 121),Z3968⟩,⟨Z1195,Z2343,Z3294,(R Z4045 u90 90)⟩⟩,⟨⟨⟨Z309,Z4142,Z309,Z309⟩,Z1563,Z2626,Z3652⟩,⟨Z793,(R Z1812 u100 100),Z2813,Z3883⟩,⟨Z1038,Z2030,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z3986⟩,⟨Z1228,Z2389,Z3310,(R Z4062 u60 60)⟩⟩,⟨⟨⟨(R Z429 u10 10),Z4158,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1596,Z2663,Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),Z2859,Z3911⟩,⟨Z1076,(R u121 Z2102 121),Z3158,(R Z4011 u60 60)⟩,⟨(R (R Z1314 u10 10) u28 28),Z2420,Z3341,(R Z4079 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4104 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1501,(R Z2483 u108 108),Z3524⟩,⟨Z621,(R Z1655 u92 92),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨Z944,(R u101 Z1941 101),(R u57 Z2919 57),(R Z3955 u78 78)⟩,⟨(R u85 Z1156 85),Z2299,(R Z3236 u64 64),Z4032⟩⟩,⟨⟨⟨Z173,(R Z4130 u60 60),Z173,Z173⟩,Z1541,(R Z2588 u122 122),Z3596⟩,⟨Z772,(R u106 Z1755 106),Z2791,Z3866⟩,⟨Z989,(R u101 Z1998 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3973⟩,⟨Z1201,(R u106 Z2356 106),Z3298,(R Z4049 u90 90)⟩⟩,⟨⟨⟨Z344,Z4146,Z344,Z344⟩,Z1571,(R Z2642 u123 123),Z3660⟩,⟨(R u76 Z809 76),Z1819,Z2824,(R Z3896 u78 78)⟩,⟨(R u21 Z1044 21),Z2051,(R u57 Z3106 57),Z3992⟩,⟨(R u57 Z1239 57),Z2394,Z3316,Z4066⟩⟩,⟨⟨⟨Z531,(R Z4162 u60 60),Z531,Z531⟩,Z1601,Z2677,Z3762⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),(R Z2883 u64 64),Z3916⟩,⟨(R u21 Z1083 21),(R u44 Z2171 44),(R Z3181 u64 64),Z4015⟩,⟨(R Z1365 u28 28),Z2427,Z3456,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4108 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1510,(R Z2487 u108 108),Z3566⟩,⟨(R (R (R Z666 u69 69) u73 73) u78 78),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3826⟩,⟨Z956,(R u37 Z1960 37),(R u57 Z2924 57),(R Z3959 u78 78)⟩,⟨(R u85 Z1168 85),(R u101 Z2316 101),(R Z3258 u123 123),(R Z4036 u90 90)⟩⟩,⟨⟨⟨Z247,Z4134,Z247,Z247⟩,Z1554,(R Z2593 u122 122),Z3617⟩,⟨Z777,Z1773,Z2797,Z3875⟩,⟨(R Z1014 u28 28),Z2016,(R u57 Z3010 57),Z3977⟩,⟨Z1219,(R u106 Z2367 106),Z3302,(R Z4053 u100 100)⟩⟩,⟨⟨⟨Z378,Z4150,Z378,Z378⟩,Z1584,Z2648,Z3670⟩,⟨(R u76 Z820 76),Z1831,Z2840,Z3902⟩,⟨(R u85 Z1062 85),(R Z2058 u100 100),(R u57 Z3118 57),Z4000⟩,⟨(R u121 Z1274 121),Z2411,Z3322,Z4071⟩⟩,⟨⟨⟨(R u76 Z545 76),(R Z4166 u60 60),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1608,Z2684,Z3775⟩,⟨Z898,(R u37 Z1907 37),Z2902,(R Z3942 u78 78)⟩,⟨(R u85 Z1107 85),Z2188,(R Z3205 u122 122),Z4019⟩,⟨(R (R Z1391 u92 92) u123 123),(R u44 Z2436 44),Z3491,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z4112 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1514,Z2537,Z3572⟩,⟨(R Z696 u10 10),(R u101 (R u65 Z1692 65) 101),Z2766,Z3830⟩,⟨Z970,Z1983,(R u57 Z2928 57),(R Z3964 u90 90)⟩,⟨Z1187,Z2329,(R Z3263 u123 123),(R Z4041 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),(R Z4138 u60 60),(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,Z1559,Z2617,Z3635⟩,⟨Z785,Z1787,Z2804,Z3879⟩,⟨Z1028,Z2024,(R u57 Z3014 57),Z3981⟩,⟨Z1223,Z2382,Z3306,Z4058⟩⟩,⟨⟨⟨Z402,Z4154,Z402,Z402⟩,Z1589,Z2654,Z3719⟩,⟨(R Z827 u78 78),(R u37 (R Z1888 u5 5) 37),Z2851,(R Z3906 u100 100)⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),(R u121 Z3138 121),Z4004⟩,⟨(R Z1310 u28 28),Z2415,Z3331,Z4075⟩⟩,⟨⟨Z555,(R Z1630 u64 64),(R Z2694 u100 100),Z3783⟩,⟨Z906,(R u37 Z1915 37),Z2909,(R Z3946 u78 78)⟩,⟨(R u85 Z1111 85),(R (R Z2219 u108 108) u123 123),(R Z3210 u122 122),Z4024⟩,⟨Z1470,Z2464,Z3508,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4100,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u85 Z1490 85),Z2477,Z3517⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1652,(R u37 (R u21 Z2710 21) 37),Z3791⟩,⟨Z936,(R u101 Z1937 101),(R u57 Z2916 57),(R Z3952 u78 78)⟩,⟨(R u21 Z1140 21),Z2276,(R Z3233 u64 64),Z4029⟩⟩,⟨⟨⟨Z154,Z4127,Z154,Z154⟩,Z1519,Z2570,Z3579⟩,⟨Z753,Z1724,Z2776,Z3841⟩,⟨Z984,(R u101 Z1995 101),(R u121 Z2942 121),(R Z3969 u100 100)⟩,⟨Z1197,Z2344,Z3295,(R Z4046 u90 90)⟩⟩,⟨⟨⟨Z331,Z4143,Z331,Z331⟩,Z1565,Z2630,Z3653⟩,⟨Z797,(R Z1813 u100 100),Z2814,Z3884⟩,⟨(R Z1039 u92 92),Z2031,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z3987⟩,⟨Z1230,Z2390,Z3312,Z4063⟩⟩,⟨⟨⟨Z512,Z4159,Z512,Z512⟩,Z1597,Z2666,Z3758⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),Z2863,Z3913⟩,⟨(R u21 Z1077 21),(R u106 (R u74 Z2152 74) 106),Z3178,(R Z4012 u60 60)⟩,⟨Z1341,Z2421,Z3395,(R Z4080 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4105 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1503,(R Z2484 u108 108),Z3525⟩,⟨Z622,(R Z1657 u92 92),(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨Z945,Z1957,(R u57 Z2921 57),(R Z3956 u78 78)⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3245,Z4033⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4131,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1547 u78 78) u90 90),(R Z2589 u122 122),Z3614⟩,⟨Z773,(R (R Z1761 u66 66) u100 100),Z2792,Z3868⟩,⟨Z990,(R u101 Z2000 101),(R u57 Z2951 57),Z3974⟩,⟨Z1202,Z2358,Z3299,Z4050⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4147,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1572,(R Z2644 u123 123),Z3663⟩,⟨(R u76 Z810 76),(R u44 Z1820 44),Z2829,Z3899⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2052,(R u57 Z3111 57),(R Z3994 u100 100)⟩,⟨(R u57 Z1242 57),Z2399,Z3317,(R Z4067 u100 100)⟩⟩,⟨⟨⟨Z532,Z4163,Z532,Z532⟩,Z1603,Z2678,Z3763⟩,⟨Z883,(R u101 Z1901 101),(R Z2884 u64 64),Z3917⟩,⟨(R u21 Z1085 21),(R u44 Z2177 44),(R Z3182 u64 64),Z4016⟩,⟨Z1378,Z2432,Z3458,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4109 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1511,(R u57 Z2490 57),Z3568⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R u37 (R u1 Z1672 1) 37),Z2753,Z3827⟩,⟨Z957,(R u37 Z1961 37),(R u57 Z2925 57),(R Z3960 u78 78)⟩,⟨(R u85 Z1170 85),(R u101 Z2317 101),(R Z3259 u123 123),(R Z4037 u90 90)⟩⟩,⟨⟨⟨Z261,Z4135,Z261,Z261⟩,Z1556,Z2594,Z3618⟩,⟨Z779,Z1775,Z2799,Z3876⟩,⟨(R Z1015 u28 28),Z2017,(R u57 Z3011 57),(R Z3978 u60 60)⟩,⟨Z1220,Z2369,Z3303,Z4055⟩⟩,⟨⟨⟨Z379,(R Z4151 u60 60),Z379,Z379⟩,Z1585,Z2650,Z3684⟩,⟨(R u76 Z821 76),(R u44 Z1833 44),Z2841,Z3903⟩,⟨(R u85 Z1064 85),(R Z2060 u100 100),(R u57 Z3124 57),Z4001⟩,⟨(R (R Z1282 u73 73) u90 90),Z2412,Z3325,Z4072⟩⟩,⟨⟨⟨(R u76 Z546 76),Z4167,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1627 u28 28),Z2686,Z3776⟩,⟨Z899,(R u37 Z1908 37),Z2903,(R Z3943 u78 78)⟩,⟨(R u85 Z1108 85),Z2196,(R Z3206 u122 122),Z4020⟩,⟨(R (R Z1392 u92 92) u123 123),(R u44 Z2448 44),Z3495,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),(R Z4113 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1515,Z2541,Z3574⟩,⟨(R Z697 u10 10),(R u101 (R u65 Z1698 65) 101),Z2767,Z3832⟩,⟨Z971,(R u101 Z1985 101),(R u57 Z2929 57),Z3965⟩,⟨Z1189,Z2332,Z3291,(R Z4042 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4139,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z1560,Z2618,Z3639⟩,⟨Z787,Z1808,Z2806,Z3880⟩,⟨Z1031,Z2025,(R u57 Z3015 57),Z3982⟩,⟨Z1225,Z2385,Z3307,Z4059⟩⟩,⟨⟨⟨Z403,Z4155,Z403,Z403⟩,Z1591,Z2657,Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),Z2855,Z3908⟩,⟨(R u85 Z1069 85),(R u57 Z2083 57),(R u121 Z3143 121),Z4008⟩,⟨(R (R Z1311 u10 10) u28 28),Z2416,Z3333,(R Z4076 u60 60)⟩⟩,⟨⟨Z556,(R (R Z1631 u28 28) u64 64),(R Z2696 u100 100),Z3784⟩,⟨Z922,(R u101 Z1932 101),Z2910,(R Z3947 u78 78)⟩,⟨(R u85 Z1112 85),(R (R Z2220 u108 108) u123 123),Z3211,Z4025⟩,⟨(R u85 Z1475 85),Z2469,Z3509,Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
