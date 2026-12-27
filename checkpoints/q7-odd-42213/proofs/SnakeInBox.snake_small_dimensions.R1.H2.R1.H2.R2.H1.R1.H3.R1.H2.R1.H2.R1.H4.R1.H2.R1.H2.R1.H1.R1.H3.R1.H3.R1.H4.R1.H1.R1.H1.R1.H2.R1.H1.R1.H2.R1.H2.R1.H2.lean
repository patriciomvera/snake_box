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
private def s2506352 : Store4 := (node (node (node (node (node (lf 286739) (lf 68723570860061) (lf 7584161833) (lf 3416479)) (node (lf 14631256219) (lf 1153027620096835744) (lf 132507192107185) (lf 1335348)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 1153060609606910140) (lf 131953610063926)) (node (lf 35737416622097) (lf 140202833862863) (lf 3375413) (lf 15772467302))) (node (node (lf 13355835527) (lf 35738356244511) (lf 1941613) (lf 13087408144)) (node (lf 35736342749201) (lf 56630687899719) (lf 974899) (lf 15435874339)) (node (lf 1044928033423917192) (lf 122060220809414) (lf 1153061709118554302) (lf 1597512)) (node (lf 132503030833321) (lf 1153045214564941984) (lf 3522881) (lf 132503030833321))) (node (node (lf 113810124955783) (lf 106115691405471) (lf 8855504637150434525356) (lf 1597468)) (node (lf 417827) (lf 1794243) (lf 8389566517) (lf 117659019165736)) (node (lf 4094042157) (lf 9224371956933029675162) (lf 3162371) (lf 17046683715)) (node (lf 12550856883) (lf 1062977070778040516) (lf 3309923) (lf 12550856883))) (node (node (lf 12282159239) (lf 1581121) (lf 140203773452495) (lf 105563719991326)) (node (lf 125355869642914) (lf 7449862223) (lf 8389615675) (lf 15435874356)) (node (lf 3154436111) (lf 1826911) (lf 3178789) (lf 131955757547606)) (node (lf 104465887019158) (lf 1908841) (lf 3482023) (lf 104465887019158)))) (node (node (node (lf 13020446854) (lf 68723839311917) (lf 132506789404841) (lf 3383707)) (node (lf 52229017165847) (lf 680003) (lf 132506789224625) (lf 12886237248)) (node (lf 1384489) (lf 1728595) (lf 2089087) (lf 13087801408)) (node (lf 62126769446957) (lf 122610245099679) (lf 3522869) (lf 16107044971))) (node (node (lf 1122313) (lf 35738356146207) (lf 68727060930637) (lf 126453501706256)) (node (lf 12953329823) (lf 127008023044231) (lf 111830139851395718072385586) (lf 1925283)) (node (lf 368675) (lf 794711) (lf 141304359002353) (lf 15033983072)) (node (lf 132504104607913) (lf 6913040483) (lf 3342661) (lf 132504104607913))) (node (node (lf 7674638256168252833928) (lf 140200686117047) (lf 62129856897071) (lf 15301640220)) (node (lf 1466531) (lf 6241787981) (lf 974935) (lf 15771959336)) (node (lf 7315365933) (lf 68725987057741) (lf 3260675) (lf 15301640264)) (node (lf 1387172460931489842) (lf 1892455) (lf 3539301) (lf 1387172460931489842))) (node (node (lf 118208171532423) (lf 1441187619047604256) (lf 8855513644349823500462) (lf 117658348077086)) (node (lf 30239321546759) (lf 14966972615) (lf 17114833147) (lf 16912449588)) (node (lf 91277957943850287122137102) (lf 69825364451415) (lf 3375401) (lf 126458870415456)) (node (lf 1531963) (lf 57731273498665) (lf 3252619) (lf 1531963)))) (node (node (node (lf 2617434119) (lf 68723570810909) (lf 893035) (lf 3539327)) (node (lf 122608365609119) (lf 1728707) (lf 9445818464107209818288) (lf 589859)) (node (lf 10920940888539839889416) (lf 1794259) (lf 14093884496544902529086) (lf 125357211287616)) (node (lf 91882494649641645491191824) (lf 140202699514015) (lf 3391803) (lf 17046683755))) (node (node (lf 11342520455) (lf 69823216705591) (lf 139104396091621) (lf 10603446300)) (node (lf 12953329809) (lf 12175328519692063703106) (lf 1859795) (lf 16912769148)) (node (lf 1925293) (lf 6376104027) (lf 141304358904001) (lf 15436636262)) (node (lf 8855301943827497320616) (lf 1876069) (lf 3293515) (lf 8855301943827497320616))) (node (node (lf 30238650327047) (lf 140200551866551) (lf 69826438291503) (lf 16107044892)) (node (lf 29139809902597) (lf 14027432133) (lf 8523800631) (lf 12214255668)) (node (lf 12684992677) (lf 12839366271999406604316) (lf 3416479) (lf 16107044936)) (node (lf 1499191) (lf 108203214755541699262988326) (lf 3178861) (lf 1499191))) (node (node (lf 10805764233) (lf 141300197744817) (lf 62129856946225) (lf 10604077086)) (node (lf 88859811084653856798556166) (lf 16040714383) (lf 17114816699) (lf 13087719478)) (node (lf 12819226791) (lf 69825364353055) (lf 3162411) (lf 138553498501216)) (node (lf 12685107379) (lf 7047274569) (lf 3449251) (lf 12685107379)))) (node (node (node (lf 10134560903) (lf 139101174472877) (lf 1941739) (lf 10939924496)) (node (lf 1318945) (lf 11953832472922519257092) (lf 1007733) (lf 15033172003)) (node (lf 128104984289417) (lf 14765670596) (lf 141304358887615) (lf 131954281152576)) (node (lf 106114751783057) (lf 1843297) (lf 3277119) (lf 139654889193596))) (node (node (lf 43432789811215) (lf 69823216672799) (lf 139104396091565) (lf 426012)) (node (lf 1008911880453079184) (lf 1925325) (lf 1024117) (lf 100066832859176)) (node (lf 1532067) (lf 14832853147) (lf 141304224555201) (lf 16107044931)) (node (lf 3691421747) (lf 107598678058756990325784612) (lf 3211615) (lf 3691421747))) (node (node (lf 10256777031044682629126) (lf 140200551768223) (lf 132507192058031) (lf 10940039198)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 206716105818216) (lf 589876)) (node (lf 1433647) (lf 15101305037) (lf 3522823) (lf 125358687682646)) (node (lf 11437512780695877238806) (lf 1071984270166999238) (lf 3285391) (lf 11437512780695877238806))) (node (node (lf 50029859676187) (lf 1153027620231151792) (lf 13577312605488242360368) (lf 139648580960286)) (node (lf 127005875314855) (lf 62127843385361) (lf 14020088513050675347516) (lf 125356540198966)) (node (lf 16040452239) (lf 123710025195679) (lf 3309867) (lf 131956697071716)) (node (lf 35738222026805) (lf 62129454227529) (lf 3187075) (lf 35738222026805))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738221977645) (lf 7047028777) (lf 3441021)) (node (lf 51131384602653) (lf 1597507) (lf 141303419363537) (lf 12214255651)) (node (lf 8486322024707362447522) (lf 132506252353681) (lf 1153060609606779068) (lf 138550679928886)) (node (lf 35737416605737) (lf 123710025097375) (lf 3391797) (lf 131956831289446))) (node (node (lf 11208417415) (lf 69823350956091) (lf 68727060930661) (lf 9664266256)) (node (lf 53330676293663) (lf 56630687948871) (lf 1007715) (lf 15436374118)) (node (lf 1044931881915957384) (lf 122060220809366) (lf 1153061709118423230) (lf 14362001475)) (node (lf 106114751766673) (lf 1153045214564843680) (lf 3547567) (lf 106114751766673))) (node (node (lf 82209907429036952849072136) (lf 140200686117051) (lf 9298226494919463764140) (lf 589852)) (node (lf 811043) (lf 1925339) (lf 7852564533) (lf 123156577386536)) (node (lf 7315267629) (lf 1810525) (lf 3187075) (lf 17047249022)) (node (lf 102266796662946) (lf 1062977070778040484) (lf 3375461) (lf 102266796662946))) (node (node (lf 14429642887) (lf 11806208975238779502624) (lf 140203773452463) (lf 10603749406)) (node (lf 1368103) (lf 14027448519) (lf 8523833435) (lf 876596)) (node (lf 7449468967) (lf 69825498701915) (lf 3211559) (lf 138552827412566)) (node (lf 100617260679318) (lf 62129454243941) (lf 3359091) (lf 100617260679318)))) (node (node (node (lf 4630585349) (lf 68723839311901) (lf 132506789388457) (lf 3408255)) (node (lf 52229017165839) (lf 811075) (lf 9445818464107210014928) (lf 1597475)) (node (lf 26940786663461) (lf 6107586579) (lf 69827243663455) (lf 12885491776)) (node (lf 35737416572945) (lf 140202699579599) (lf 3359031) (lf 16108052592))) (node (node (lf 40134926016521) (lf 69823350956079) (lf 68727060930605) (lf 15771762704)) (node (lf 15100813471) (lf 963883583311200390) (lf 2056419) (lf 16107044899)) (node (lf 10994736881380318609442) (lf 712777) (lf 141304359002337) (lf 15301640259)) (node (lf 132503030800529) (lf 106993846205060452603936802) (lf 3162443) (lf 132503030800529))) (node (node (lf 1237015) (lf 106115691307167) (lf 69826572574799) (lf 15435874332)) (node (lf 1859747) (lf 7315529805) (lf 974903) (lf 131952670539816)) (node (lf 11879686309) (lf 53332555702301) (lf 3293443) (lf 15435874376)) (node (lf 1387172460461703204) (lf 61029942616103) (lf 3359079) (lf 1387172460461703204))) (node (node (lf 118209782210711) (lf 1441187618913386528) (lf 9372026984762365821102) (lf 123155906297886)) (node (lf 56628540153895) (lf 16040714439) (lf 16980599003) (lf 17046683700)) (node (lf 11879702695) (lf 69825364451359) (lf 3408169) (lf 15033262176)) (node (lf 4228358203) (lf 7584161895) (lf 3375481) (lf 4228358203)))) (node (node (node (lf 4765048839) (lf 68723570745373) (lf 909419) (lf 9663905808)) (node (lf 7010483411371519295630) (lf 1859779) (lf 9445818464106941382832) (lf 1335368)) (node (lf 10920940892388331913224) (lf 14698602707) (lf 14093884496544902398014) (lf 126456722931776)) (node (lf 106114751783081) (lf 8265145767599913156766) (lf 3440955) (lf 17047576702))) (node (node (lf 11342585993) (lf 69823216705567) (lf 132507057823949) (lf 286748)) (node (lf 15100813457) (lf 1695949) (lf 1859763) (lf 17046683683)) (node (lf 1433763) (lf 6241869907) (lf 141304358772929) (lf 1925187)) (node (lf 8855234388183685070992) (lf 59930430971941) (lf 3342667) (lf 8855234388183685070992))) (node (node (lf 47830836371463) (lf 140200551866527) (lf 110620845065368920025317422) (lf 16912449564)) (node (lf 55528894308389) (lf 14832771277) (lf 7986798679) (lf 12885426228)) (node (lf 15906218149) (lf 15101305051) (lf 3482023) (lf 16912449608)) (node (lf 11437260579116744491030) (lf 108203214782563847118569510) (lf 3260781) (lf 11437260579116744491030))) (node (node (lf 1319049) (lf 141300197744801) (lf 62129856913457) (lf 15771877406)) (node (lf 100617059377319) (lf 1712209) (lf 9372081034554964132026) (lf 12214403126)) (node (lf 11745419407) (lf 105784551419033653416149022) (lf 3195179) (lf 139653010145376)) (node (lf 12685107355) (lf 7047274537) (lf 3473785) (lf 12685107355)))) (node (node (node (lf 11208302727) (lf 105565801365676) (lf 1958123) (lf 92368640737296)) (node (lf 18144022470673) (lf 15369609413) (lf 958563) (lf 15033720928)) (node (lf 792726454291169416) (lf 1761367) (lf 141304358756543) (lf 138551351017536)) (node (lf 132504104607919) (lf 12986944728738600452128) (lf 3375425) (lf 132504104607919))) (node (node (lf 87420906365063) (lf 69823216607263) (lf 132507057627309) (lf 12214255644)) (node (lf 1335331) (lf 1695939) (lf 958565) (lf 105564391079976)) (node (lf 1925307) (lf 16846151899) (lf 141303419248833) (lf 16107724912)) (node (lf 3959857203) (lf 130307766132933) (lf 3318163) (lf 3959857203))) (node (node (lf 10671546503) (lf 7084410014100092207262) (lf 140203907735759) (lf 92369580261406)) (node (lf 125905692598437) (lf 15906611405) (lf 2056315) (lf 14362001460)) (node (lf 3288719399) (lf 16980386013) (lf 3522833) (lf 126458199326806)) (node (lf 11437512784544503480342) (lf 1071984270166999206) (lf 3375473) (lf 11437512784544503480342))) (node (node (lf 120409073901723) (lf 1153027620231151776) (lf 13577312604388730732592) (lf 11274616867)) (node (lf 127004935774343) (lf 62128917192721) (lf 14020088513050675216444) (lf 126456051843126)) (node (lf 1450033) (lf 123710025162959) (lf 3326251) (lf 138553766936676)) (node (lf 68723839311931) (lf 7047258185) (lf 3219847) (lf 68723839311931))))) (node (node (node (node (lf 1335431) (lf 35738221977629) (lf 132506789404901) (lf 3539325)) (node (lf 1302559) (lf 565315) (lf 141303419347121) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 1008921229322190992) (lf 1139548160517701820) (lf 139650191573046)) (node (lf 26941055115281) (lf 140202833862815) (lf 3424565) (lf 138553901154406))) (node (node (lf 13355901063) (lf 35738356211743) (lf 62129722662989) (lf 117657408552976)) (node (lf 35736342732817) (lf 127008023109831) (lf 1007667) (lf 1925155)) (node (lf 1044931881915941000) (lf 118211594469526) (lf 1153061708313116862) (lf 14362894422)) (node (lf 132504104607917) (lf 1153045214430625952) (lf 3227973) (lf 132504104607917))) (node (node (lf 6493974569610265067656) (lf 106115691372719) (lf 1957999) (lf 14362001436)) (node (lf 1351843) (lf 1053962173398220994) (lf 1040503) (lf 125355600674856)) (node (lf 4094009381) (lf 68725987057755) (lf 3227907) (lf 14362001480)) (node (lf 1387141674136125476) (lf 1044961022799544484) (lf 3391845) (lf 1387141674136125476))) (node (node (lf 14429905047) (lf 1441187619047702576) (lf 131407143362735) (lf 13087522846)) (node (lf 30239724216359) (lf 14966989007) (lf 8523833403) (lf 1925172)) (node (lf 4228243471) (lf 69825498701903) (lf 3227943) (lf 139652339056726)) (node (lf 104465886920854) (lf 7047274597) (lf 3391859) (lf 104465886920854)))) (node (node (node (lf 1105927) (lf 33538661785629) (lf 128108541542568) (lf 3441023)) (node (lf 86441664369572614550798358) (lf 1614019) (lf 9445818464107210014896) (lf 1335363)) (node (lf 26940786647049) (lf 12470404365078690807826) (lf 69826975227999) (lf 117660629778496)) (node (lf 62126769446953) (lf 122609976598687) (lf 3408183) (lf 16912449643))) (node (node (lf 9731907719) (lf 69823350956063) (lf 110016382146554406048989228) (lf 131951059927056)) (node (lf 123705863954577) (lf 1035941177349128326) (lf 2056403) (lf 16107462768)) (node (lf 1433773) (lf 794697) (lf 141304359002305) (lf 15302418532)) (node (lf 132504104607889) (lf 15504023779) (lf 3195211) (lf 132504104607889))) (node (node (lf 30238650327059) (lf 140200686117039) (lf 69826572574767) (lf 876572)) (node (lf 1351717) (lf 7315497029) (lf 8523800679) (lf 138549740404776)) (node (lf 12685025453) (lf 68725987057693) (lf 3326211) (lf 876616)) (node (lf 11363716799950764785700) (lf 108203214782563847118798918) (lf 3424615) (lf 11363716799950764785700))) (node (node (lf 118209782145159) (lf 106115691421873) (lf 9372022478413690945710) (lf 125354929586206)) (node (lf 56628540203047) (lf 13893165199) (lf 16980598971) (lf 105565330604086)) (node (lf 12819243183) (lf 69825364418639) (lf 3457321) (lf 15772418144)) (node (lf 94905178124558541550665754) (lf 62129454243913) (lf 3408249) (lf 94905178124558541550665754)))) (node (node (node (lf 79187223900077411688054791) (lf 95509714830349899919622172) (lf 876643) (lf 86871082516496)) (node (lf 8191075032088930599054) (lf 1613893) (lf 9445818463007429755056) (lf 14362001443)) (node (lf 97318121824393) (lf 1728709) (lf 14093884496544365527102) (lf 12885778496)) (node (lf 97318524493969) (lf 9371954918371161129118) (lf 3522875) (lf 138554572243056))) (node (node (lf 13691617421) (lf 34638307647519) (lf 132507057823917) (lf 1335324)) (node (lf 15101075617) (lf 1679555) (lf 1728691) (lf 17046986878)) (node (lf 1532079) (lf 14967087323) (lf 141304224686305) (lf 1597547)) (node (lf 8855301943827497320592) (lf 107598678076773038304280644) (lf 3277139) (lf 8855301943827497320592))) (node (node (lf 47832447049751) (lf 140200551833775) (lf 140203907735783) (lf 17046683676)) (node (lf 55528894341157) (lf 15906513101) (lf 7986798647) (lf 548916)) (node (lf 12684992653) (lf 139103322218715) (lf 3547567) (lf 17046683720)) (node (lf 11437512784544503578662) (lf 131407277777095) (lf 3309933) (lf 11437512784544503578662))) (node (node (lf 10738647176) (lf 141300197728433) (lf 13577312605488510992464) (lf 131951999451166)) (node (lf 127005338443943) (lf 62128917192777) (lf 2072701) (lf 117659958689846)) (node (lf 16040452263) (lf 123710025195735) (lf 3244331) (lf 126459138850916)) (node (lf 12819325083) (lf 57731273269289) (lf 3506553) (lf 12819325083)))) (node (node (node (lf 13355786375) (lf 138551150198956) (lf 1925347) (lf 9664102416)) (node (lf 35736342749213) (lf 125358017388738) (lf 958515) (lf 15301640227)) (node (lf 1044931881915957412) (lf 6376054855) (lf 140203773386943) (lf 139650862661696)) (node (lf 106114751766697) (lf 1153045214564942032) (lf 3408193) (lf 106114751766697))) (node (node (lf 96216999387271) (lf 96114251522628260181950494) (lf 139104127590605) (lf 12885426204)) (node (lf 303139) (lf 1794255) (lf 958517) (lf 13087604776)) (node (lf 1053944579064430754) (lf 14967070875) (lf 1157564759124345024) (lf 16912449603)) (node (lf 3557187603) (lf 128108474179749) (lf 3490145) (lf 3557187603))) (node (node (lf 12282224791) (lf 9371810785588751483038) (lf 140203907735727) (lf 10603626526)) (node (lf 94569275629730) (lf 6376005711) (lf 8523849851) (lf 15033172020)) (node (lf 4228259887) (lf 139103322218701) (lf 3277079) (lf 14362173526)) (node (lf 105015642841239) (lf 1044962122311188646) (lf 3441009) (lf 105015642841239))) (node (node (lf 12483543195) (lf 9445602264933595480224) (lf 141303419363565) (lf 11275624488)) (node (lf 127005875364007) (lf 132506252353743) (lf 139104127525053) (lf 12214689846)) (node (lf 35737416622121) (lf 140202833862871) (lf 3457327) (lf 139653278580836)) (node (lf 33539064504349) (lf 7047258153) (lf 3375485) (lf 33539064504349))))) (node (node (node (node (lf 1597575) (lf 68723839311925) (lf 128108608659625) (lf 3359103)) (node (lf 52229017165851) (lf 581699) (lf 141303419314353) (lf 12885426211)) (node (lf 8486322024707295297670) (lf 1080978823360118928) (lf 1153060608667254972) (lf 12885450816)) (node (lf 35737416605713) (lf 140202699612375) (lf 3473717) (lf 139653412798566))) (node (node (lf 13356032135) (lf 69823350956087) (lf 62129722662957) (lf 125353990062096)) (node (lf 53330676293661) (lf 118211393151111) (lf 811059) (lf 1335403)) (node (lf 385069) (lf 122060220711062) (lf 1148555359906676926) (lf 15033172035)) (node (lf 106114751733905) (lf 1859683) (lf 3293509) (lf 106114751733905))) (node (node (lf 7674638256168252850312) (lf 106115691372703) (lf 69826572574823) (lf 15033171996)) (node (lf 1368227) (lf 1679437) (lf 974951) (lf 126455112319016)) (node (lf 7315234853) (lf 68725718605853) (lf 3252619) (lf 15033172040)) (node (lf 11363716799950764785700) (lf 1062975421309026468) (lf 3457381) (lf 11363716799950764785700))) (node (node (lf 100615985488007) (lf 1441187619047702560) (lf 140203773255855) (lf 10603790366)) (node (lf 56628003282983) (lf 16040730831) (lf 8255135803) (lf 16107044916)) (node (lf 7449600047) (lf 69825498701855) (lf 3309863) (lf 125359358771296)) (node (lf 855784546461073558) (lf 57731273498697) (lf 3539315) (lf 855784546461073558)))) (node (node (node (lf 4764803079) (lf 68723570810925) (lf 131957033582760) (lf 3473791)) (node (lf 86441664369572614550765582) (lf 1630403) (lf 8892402629997261095088) (lf 1597603)) (node (lf 10920940892388331929636) (lf 1761491) (lf 14093884496544902529118) (lf 123158187999296)) (node (lf 62126769446929) (lf 140202699579551) (lf 3522871) (lf 16913358972))) (node (node (lf 92918464454791) (lf 34638576148511) (lf 110016824868412175078228012) (lf 138548129792016)) (node (lf 123708011454623) (lf 40136939708425) (lf 2056371) (lf 16912449571)) (node (lf 1532077) (lf 1794139) (lf 141304358904033) (lf 15435874371)) (node (lf 7084346957107568115856) (lf 8634112179769926238370) (lf 3244363) (lf 7084346957107568115856))) (node (node (lf 47832446984211) (lf 140200686117023) (lf 69826438291535) (lf 1925148)) (node (lf 29140078370853) (lf 7315628109) (lf 8523800663) (lf 139649252048936)) (node (lf 15906250925) (lf 68725718491165) (lf 3350935) (lf 1925192)) (node (lf 1387172460931489828) (lf 108203214782563847118798886) (lf 3457383) (lf 1387172460931489828))) (node (node (lf 1319063) (lf 106115691323553) (lf 1974385) (lf 126454441230366)) (node (lf 88858040197222780681601030) (lf 16040845519) (lf 17114816731) (lf 12214362166)) (node (lf 16040468655) (lf 69825364418591) (lf 3522857) (lf 131956428636256)) (node (lf 12819341499) (lf 62129454243881) (lf 3424633) (lf 12819341499)))) (node (node (node (lf 9597689991) (lf 139101174472891) (lf 1007723) (lf 9663963152)) (node (lf 8191210140627843072142) (lf 55530236715013) (lf 974965) (lf 14362632278)) (node (lf 128104984289447) (lf 1810629) (lf 14093884494345342271550) (lf 15772155968)) (node (lf 132503030849705) (lf 9371950412022486253726) (lf 3277117) (lf 139654083887216))) (node (node (lf 25840603766799) (lf 69823216672815) (lf 139104396091597) (lf 11274616860)) (node (lf 123708011454609) (lf 1794253) (lf 137454121795762) (lf 11274715176)) (node (lf 1925295) (lf 16846135515) (lf 141304224686273) (lf 1925315)) (node (lf 1466419) (lf 107598678076773038304280612) (lf 3178845) (lf 1466419))) (node (node (lf 47832446984199) (lf 140200551833759) (lf 132507192058063) (lf 10603487262)) (node (lf 55528894275589) (lf 14832738501) (lf 7986667575) (lf 1597492)) (node (lf 15906349229) (lf 16980353243) (lf 3383707) (lf 123159664394326)) (node (lf 11437512784544503578646) (lf 128108608413863) (lf 3211631) (lf 11437512784544503578646))) (node (node (lf 32437673631771) (lf 869299194305052832) (lf 13577312605488510992432) (lf 138549069316126)) (node (lf 100616656707719) (lf 53331750363153) (lf 14020088513050675347548) (lf 123157516910646)) (node (lf 16040583343) (lf 140202833862875) (lf 3260715) (lf 15772450916)) (node (lf 1548349) (lf 7584161893) (lf 3539321) (lf 1548349)))) (node (node (node (lf 11208351879) (lf 1564735) (lf 2056427) (lf 9664225296)) (node (lf 53328528793629) (lf 1630279) (lf 1007735) (lf 15302156388)) (node (lf 8560081976655523119240) (lf 6376054807) (lf 1153061709118554334) (lf 589891)) (node (lf 97318390276241) (lf 1013431976714698912) (lf 3440961) (lf 97318390276241))) (node (node (lf 113810124972175) (lf 106115691405495) (lf 139104127590573) (lf 548892)) (node (lf 319523) (lf 1925327) (lf 8389566565) (lf 11274879016)) (node (lf 1417261) (lf 14698569883) (lf 1157564759124213952) (lf 16913031292)) (node (lf 3691405331) (lf 130307497435301) (lf 3514795) (lf 3691405331))) (node (node (lf 14429708439) (lf 9371806279240076607646) (lf 132507191861423) (lf 100066161770526)) (node (lf 125355601207458) (lf 7449731143) (lf 8389615707) (lf 15301640244)) (node (lf 7449485359) (lf 16980353229) (lf 3522847) (lf 15772336214)) (node (lf 104465887019174) (lf 1071983720075411622) (lf 3457393) (lf 104465887019174))) (node (node (lf 14631026843) (lf 1153027620231053472) (lf 132507192107217) (lf 426019)) (node (lf 127005875298439) (lf 132506252353741) (lf 1153060609606910172) (lf 15772074038)) (node (lf 26941189333009) (lf 123710025162911) (lf 3178801) (lf 15435915366)) (node (lf 68723570860085) (lf 7584161865) (lf 3391869) (lf 68723570860085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6e04e822504cd 0x8e43cec4dd0a25 0x93409e479f89a2 0x14cc1d242438486) (w 0x171630085c48f43 0x162a3d1c38b0641 0xd9c3cf47a58c12 0x1ea630085fe8f4f)) (q (w 0x4ac11b80e503a9 0x151c2b0857501b2 0xc2a085450a86 0x12cc1ed40d989a2) (w 0x150e22385108a83 0xa722b0c4ad0a3d 0x13ac27f83190862 0x6e40eb47ab8622))) (q (q (w 0x13fa3d7c0550f5b 0x17c19147b189d2 0x1ed630486068f67 0xdbc27d85130bfa) (w 0x222fec4dd099e 0x70404047b780b6 0x1eee29687b08f73 0x1b9c37484310dbd)) (q (w 0x1efe05580748f7b 0x906120824b0279 0x17aa125c0a900e9 0x140a3e0c6070c12) (w 0x16723e1c4e90a5a 0x10c43d847c58c02 0x1c6c38e87190e22 0x1f262fd85ac8f8f)))) (q (q (q (w 0x19aa2e9c5d90ba5 0x1d43e5c0b50152 0x1f3e27485028f9b 0x178e2ab85e30951) (w 0x4f23e8c5330741 0x17c42c2425984b2 0x1f4e1f584788b0b 0x1c3a3eac49b09b1)) (q (w 0x2ac33047cd8f9a 0x1f3603a87cd016a 0x7543ebc7a50b01 0x1f6e22a85208fb3) (w 0x7923eec4e90492 0x95c0f047df84ae 0x16f62df85bc8fc3 0xc8a2dfc7c50b05))) (q (q (w 0x13a428047e386fe 0x1f9e11385128fcb 0x1f3a3f4c6090b35 0x1e942cd47eb8a56) (w 0x1fbe0ce813c8fdb 0x5860b2816103a9 0x72a0b2c58b03a9 0x12740e247f18372)) (q (w 0x18242ed41c5839e 0x10c428341cf8b96 0x15e42dd85b08bb7 0x25a3f9c12b0562) (w 0x7dc28147f58152 0x4ac2a7857a8fef 0x1f663ec87f08af7 0x1fe62c186010bd9))))) (q (q (q (q (w 0x1f660dc84cb0fb1 0x4f23fdc0f703c9 0x87c13447fd89da 0x1ece1c787b28fff) (w 0x160a400c14b0279 0x94409e48038c02 0x181e3f48606900b 0x16fc13547e984d2)) (q (w 0x1b7405a86d2900f 0x1d5c05a870c9013 0x31406381209017 0x203e2108506901b) (w 0x167c408c5f10bdd 0x9a4409c4d90b3f 0x205e1028642902b 0x172a40cc37f064d))) (q (q (w 0x18262e185cb8c12 0x78a40dc4e30a25 0x18241e8481d896a 0x207e27583408c13) (w 0x78a410c35d0739 0x15e40954823836e 0x20961ad87ea8af3 0x209e05583850745)) (q (w 0x20a60f7817104bd 0x177c26c85530be5 0x20ae175846c8aa7 0xba419a82d70589) (w 0x22416c3a3074a 0x18c332c6590cca 0x1edc334482f80be 0x1ede41786970e4a)))) (q (q (q (w 0x31c06481e30d09 0x16162c28602905f 0x13ea418c5f10c05 0x201c0e248338b0a) (w 0x72241ac0d3031a 0x26413548378b7e 0x20ee18783229073 0x17fa41ec22703a9)) (q (w 0x9aa3e2c2670f8a 0x20cc0e34837906e 0xac43e485d69067 0x147a420c453107f) (w 0x17a42a2484389d2 0x13ea422c0030aea 0x762423c5510bfe 0x71a2c5c5570b16))) (q (q (w 0x6e40ea48498372 0x1532426c4d11097 0x70425b454d8a9e 0x213e0e0813c8a9f) (w 0x12da426c2271099 0x137427d485189d6 0x1be4211870090a7 0x1f163e284fa90ab)) (q (w 0x215e0e485bf04cd 0x1234171843b0589 0x122a42cc28f0926 0x1eba42dc493029e) (w 0x216c22147af89ae 0x13c409e485d8916 0x151c2a2800290bf 0x5962ab81648a8b)))))) (q (q (q (q (q (w 0x31c07e884f03c1 0x155e2aa856e8a8f 0x4f22b7c5550b1d 0x15542c440f581ea) (w 0x1626422812a8aab 0x7522bac5750255 0x16bc158458f894e 0x177e2f085de8b5f)) (q (w 0x188a41ec4d11079 0xf0a422c2f505f6 0x12942894861887e 0x21962ce826a90c7) (w 0x217a2b6c5e10ad9 0x13a4290485f883e 0x76c25081d290cf 0x76e0dc81d883a7))) (q (q (w 0x149a434c2390ce9 0xd84191486b84ae 0xa3c155486d8096 0x13ea437c0270557) (w 0x160c2ff81c9094a 0x87c42b45518aa2 0x6dc0f04583836e 0x94e12985268bff)) (q (w 0x212a438c4a50391 0x83c27c4873844a 0x1f242dc48758856 0x13c412945b98562) (w 0x1f26108863c84a7 0xe7a43bc7d70391 0x8b4289487985c6 0x129c1db487b86de)))) (q (q (q (w 0xb54246487d8396 0x111c287487f8926 0x1dc03c87f29103 0x17c62f8860c80f3) (w 0x220e096812f04b9 0x6ca442c3ad07b9 0x9fc13d816f029a 0x22261bd8320910f)) (q (w 0xc62445c30f0649 0x9c0f1488d8536 0xbac235488f804a 0x113c22887f29123) (w 0x22561d683da9127 0x1e7a44bc01b00e9 0x128c1e6489986de 0x17362f885cc9137))) (q (q (w 0xe8a2e7c5e10b9d 0xdfc1d145f185fa 0x227e032882e913b 0x228617e837b0745) (w 0x13e203cc03700f1 0x17842e348a38846 0x22960b5827e8b8f 0x8fc12281a50279)) (q (w 0x17ba453c27b0502 0x20c627d85ef9062 0x4f2454c53b0919 0xd6c28348ab847e) (w 0x22be12481de915b 0x1d2a44bc023112d 0x1402458c40307e6 0x5b440048b38862))))) (q (q (q (q (w 0x22d625585209003 0xa45bc2d50749 0x10141ee454d8a9a 0x87c13d48b9875a) (w 0x22940ef48bb83ee 0x133c43d48a5848a 0x201612a8804917b 0xc8a45fc3a9079d)) (q (w 0x111c23b48c186fa 0x16862d185a09187 0x11ea462c16b03c9 0xea41e848c785f2) (w 0x9fa269c4d30542 0x227a464c0af0482 0x85c09e489f83a2 0x4d410e48cb8432))) (q (q (w 0x5bc43348cd825a 0x12bc29048cf9196 0x234e1d683d891a3 0x231612288c504fd) (w 0x13fa2afc5a30abd 0x137428843bb8776 0x21ee26e887a91ab 0x1494291845d10bd)) (q (w 0x21ec11687e891af 0x100c20087508fd3 0x94c12c88d691b3 0xdbc3ce425988aa) (w 0x40e063810291af 0x13ca0e1c0c90385 0x106c23644f3883e 0x11a620d846888db)))) (q (q (q (w 0xeba156c28f0559 0xa3414e43af8526 0x4060638100853b 0x412083c0c7020d) (w 0x106c2354105818e 0x110620c844088d7 0x372221c4190885 0x31406f40dd818a)) (q (w 0x38606280e081bf 0x2002415c41b1055 0x106c4484801818a 0x10be208842e9123) (w 0x3ba216c4110859 0x2fc07840ef817e 0xc36144830c81e3 0x114a14cc2850531))) (q (q (w 0x10541d544538826 0x1fc625e87f08757 0x150a1f3c3e709a5 0x131428944d3899a) (w 0x1f9e26887e68a87 0x21ea3ecc4bd0fb1 0x133c46b487b899e 0x20b6146882c91af)) (q (w 0x1eaa42cc13110b1 0x9d446747ab8582 0x1fa626787e884eb 0x362449c4131125) (w 0x152c00140d9817a 0xe2a480028a97 0x4aa00ac5590029 0x15cc09545498ae2))))))) (q (q (q (q (q (q (w 0x4ae2bb812a8ab3 0x7b20b4c57d02d1 0x164c0f645718b22 0x7b62ca81ec8ae7) (w 0xac22bbc5ab0561 0x16c4158457d8b5a 0xac62d982b08b23 0xeaa186c5b50619)) (q (w 0x179425443ab8b82 0x12a62f384a88b27 0x164a2b8c6010ae1 0x17840b445938c02) (w 0x156e2d1855a82d3 0x7b200ac5a30029 0x17e42a441ed8b46 0x15de2fc85768a93))) (q (q (w 0x15f22acc5fb0ab1 0x17a42b2457d8bf6 0x16562f485a48acb 0x4aa001c5d90005) (w 0x16ec2d3412b8bb2 0x152e2dd854a8b47 0x222c8c5bb0b21 0xaec00445a58e6e)) (q (w 0xa4614880088577 0x22146c28d0011 0x1cd400445a78d16 0xa0e14180088b57) (w 0x22147c28f0011 0xad400442938526 0xb061608008856b 0x222d6c6bd0011)))) (q (q (q (w 0x1c8400445b18e5a 0x16d638480088b67 0x222ddc73f0011 0x1cec00445c18e86) (w 0x178639280088bb3 0x222f2c6f10011 0x1ca400445e78e62 0x17e636b80088bd3)) (q (w 0x222fdc6210011 0x1a3c16240098c82 0x1e00382c48c03 0x1692162c6a90c01) (w 0x32c1d745a58d52 0x169e05d85a6875f 0xa0a2d5c6a70b55 0x32c14942838d1a))) (q (q (w 0xeae06183aa8527 0x16c22d6c67d0b59 0x1a4c2d945b18d3e 0x16d634485b48c03) (w 0x17022ddc6b10b75 0x1ab42ec45c18d6a 0x178634b85e08bb3 0x179a2f2c6850bc9)) (q (w 0x1a6c2f445e78d46 0x17e634085f88bd3 0x222fdc6190bf5 0x151c0f240098c6a) (w 0x186615b87aa8a8f 0x21f213ac26d04e9 0x204c135462181a6 0x1ebc3f682628c6b))))) (q (q (q (q (w 0x8b440a4263844a 0x81410386528c83 0x100c1fe87488cfb 0x6f40dd85888d17) (w 0x6f60e281c901a2 0x1626112805503ad 0xf72347c4bf1145 0x15bc0eb46bd81f2)) (q (w 0x6e411c88990c22 0x122a36bc4c900aa 0x1a245c43305fe 0x140a378c3770702) (w 0x1106220870982ae 0x722390c2390f5d 0x1c960dc84d90ff2 0x99a394c80503c1))) (q (q (w 0x81431a459f8b3e 0x167e2cf84d88e5b 0x108c4634731845a 0x111c3704735831e) (w 0x63c40a47378dce 0x1cfe409879a8e77 0x1d0e37c83f70e01 0x1eae3aa83fb0ef9)) (q (w 0x204e33683fb0ccd 0x20561fb83ff0e91 0x21f637c83fb0de5 0x22663bd83f70f29) (w 0x228e103820b0c71 0x231e40e80f70521 0xe72220c44109fd 0x236e1c088cf85fa)))) (q (q (q (w 0x237633382250de5 0x237e25d84bd0dbd 0x238618c82d90881 0x238e1ad87b109d2) (w 0x239636c83fb0dbd 0x239e3bd83fb0ea5 0xe40468079011d 0x8141314039811e)) (q (w 0x6e443b87ae80f3 0x3e41ed408d844a 0x9d4126827e811f 0x201c0e342639196) (w 0x6640d188aa84eb 0x9fa403c28104f6 0x232c0cc8877848a 0x98c13d4807900e))) (q (q (w 0xedc25184f684c7 0x12fe25f85c50f52 0x141c281814f0ff9 0x1ff62748522829f) (w 0x6660d181990279 0x22fa0d1c3631035 0x634135436381d6 0x2fc05e810e9037)) (q (w 0x16442ea842e9157 0x6fe0df81d6885f 0x145a474c0eb07a1 0x16d2475c23906ce) (w 0x12c19148ed800e 0x1e4c00385c091df 0x23ce22383cc91e3 0x8cc28948f58752)))))) (q (q (q (q (q (w 0x30c1db869c91ef 0x1b42e048f9817a 0x105c27c878c91f7 0x137434748fd8822) (w 0x5740af851091ff 0x240e29687e49203 0x6460c885490afd 0x153614c854d0b51)) (q (w 0x1ff22bfc5291085 0x1ac41d45a984ae 0x57c0ad88be920b 0x171e2e385f2920f) (w 0x143a249c4550925 0x150a484c4170826 0x1c62485c22309ca 0x1e5a486c5290a5a))) (q (q (w 0x2436486871d0a6e 0x1e5438d85310f31 0x108427f490d921a 0x7ec1108266921f) (w 0x22fe26388be83f7 0xc9a488c0c50519 0x1c5c476491386c2 0x244e14f891291db)) (q (w 0x8a413449158096 0x24662728510922f 0x1f3a48dc5cf0be5 0x3f41ed47cf8a52) (w 0x1c2f0445988b2 0x166411e491d8ebe 0x16662d08266847b 0x145628b849f0a29)))) (q (q (q (w 0x1ed40eb84a50fcd 0x13541b145178f4a 0xd8c16f83d0923f 0x3ac26a83a907d2) (w 0xd8e276850085bf 0x248628f84ab07b1 0x1f161a6820b0f89 0x14420b2c1650ad1)) (q (w 0xe3c333492389a2 0x66c09e49258eaa 0xaa41924927834a 0x23a626a88e89253) (w 0x24ae2cd87a503ad 0xb1228bc4d10a2d 0xa4c14780c910a2 0x145e113851690a3))) (q (q (w 0xf741ec81750201 0xebe20e83ae925b 0x2172497c4dd0a1d 0xd7c3d8485d88b6) (w 0x96c2934931886e 0x6060c089169267 0xc8248bc2d90539 0x81c27c4935870e)) (q (w 0xf5417582ac926f 0x24e6012828e87ab 0x182a49dc05701e1 0x11a4290493d8b26) (w 0x25061b08542927f 0x13fa4a1c25d03c1 0x92413149458862 0x232c493887684c7))))) (q (q (q (q (w 0x1f8a4a3c8a7042e 0x19419147e380be 0x9e424089029293 0x1176433845d1196) (w 0x1e7426e88470c15 0x98a240c34d0422 0x14b443342638a5a 0x251e29b89469297)) (q (w 0x2536032881d0649 0xc8c4a7c2e90559 0x111c28a4951864a 0x2556031807492a7) (w 0x255e35f83f10d8d 0xf0a4acc3ff0d95 0x1334440495b875a 0x257618783189103))) (q (q (w 0x222a403c0b7100d 0x1e942f5495f80da 0x258e196871e92c3 0xfdc26c85c70769) (w 0xa1614582850976 0x1c8a1dac3ff0e3d 0x8942c481d711de 0xa1621182848b8f)) (q (w 0x147a477c9630e4d 0xc3c3d9496588aa 0x259e179839e8f67 0x1fa43cc37b10f1) (w 0xcac38f49698156 0x14924b6c72312d7 0x25c622d896f8702 0x13624b9c32b0e45)))) (q (q (q (w 0x13742c989758bda 0x14ec14287388b27 0x116c1c88524850b 0x13a410c850092ef) (w 0x13443a04979887e 0xa2426d84e90bc6 0x15542e4497b8516 0xc8c174832492fb)) (q (w 0xc94174839492ff 0x1260d580489303 0x1c1a495c92b04cd 0x13743f34983840e) (w 0x261618787e28fcf 0x111c26985cd0799 0xc822e6c28b050e 0x941914987861e))) (q (q (w 0xa9c19349898642 0x1fc00380691317 0xc3c4c4406986ba 0x263e0118324931b) (w 0x264621884370539 0xcf417282ff000d 0x7224c9c3a1074a 0x265e0dc89958982)) (q (w 0x7224ccc0310245 0x8440e4499b840a 0x267e0d48998933b 0x1fe19e837f00fd) (w 0x264a4d0c4ad1311 0x22dc28349938a6a 0xf340e787d29347 0x1d0430f8447031e)))))))) (q (q (q (q (q (q (q (w 0xbcc18087390e0e 0xe7c4c985390a56 0x25a403480070742 0xa9c1458733050e) (w 0x1c7c154872f07e2 0x1362034c063064e 0x132c11384d30932 0x14e405a83a0839f)) (q (w 0x12f410287248c3f 0x1c1c36a863f1327 0xfc403483390c3e 0xc9c154871f0e5e) (w 0x25ac391806300fe 0x1c9c37784cb0506 0x26244b6406992c6 0x25ca19cc33d067e))) (q (q (w 0x6e40e4433d80c6 0x25ce03f8326867f 0x1ce403f82ff073d 0x1c1f885cd06b2) (w 0x25cc15482a70e5e 0x23043a084dd044e 0x1ccc1958723061e 0x1c7c19e89690996)) (q (w 0xa0c034873d0672 0x1a64b187270dde 0x6419589730e45 0x2554391407f803a) (w 0x1c7c03f80b50656 0x258c39380690e0e 0x6a424a40698506 0xa9e187896c80ff)))) (q (q (q (w 0x136219cc0070505 0x5c413f433d8bd6 0x10c41b145cd823a 0xce6399833886c7) (w 0x262a399c2d305fa 0x25ce1bd896980c6 0x262e1ba837b0671 0x26961bb84ef0681)) (q (w 0x149617282e70a49 0x18fc10884bd0e49 0xed4265835b0e7a 0xa941878888876b) (w 0xfc4195872f0e46 0xd641a983390e3e 0xa2c1448592934f 0x198c39f87068b27))) (q (q (w 0xe041d18827016a 0x269c2c987410a5e 0x18fc10883b50e72 0xd4c1ac873d0672) (w 0x12f40dc84cb06b6 0x1ccc1da87388b27 0xa0a1dac59306a6 0xcac391832700c6)) (q (w 0x164e17282e30e3e 0x1e6c2cd87a50b8d 0x18fc3838663040a 0xdec1cf80b50156) (w 0x132c1958723061e 0x1c7c1da85930372 0x24f43cf45938daa 0x132c145828909ba))))) (q (q (q (q (w 0x7dc4bd85048b8f 0x132c26c87250bd6 0xfec399c4bd0372 0xb6414d872b127b) (w 0x171c39e871f0632 0xdd433187410672 0x1c8c187837f06fa 0x12f40dc836112d6)) (q (w 0x1bbc2c986d5076a 0xc6425684fe8b8f 0x207a4bdc2d105aa 0x18fa40fc3390622) (w 0x178c2c081c90422 0xa24188834109b6 0x1c924d3c4bd0516 0x1cac1fd82851306))) (q (q (w 0xb4414d871f073a 0xa9c25e84cb0632 0x164c2e389a70672 0x132c36a81b9076a) (w 0xf02142c0690dde 0xc64258873307c2 0x24f2153c29b087a 0xc3c18c871f05b2)) (q (w 0xa9c395896b0e46 0xa1439e881f076a 0xed403485930b8e 0xe8a034c6ef0daa) (w 0x2ac1cb4285816a 0x6e411381d6854f 0x63c17c84788673 0x164e1898988876b)))) (q (q (q (w 0x11e22e3c2d312f5 0x81c0e346ef831a 0x1cce02f883a8e57 0x103222fc45f0919) (w 0x29c133440d8212 0x207e11c87b68e7b 0xc82034c06911dd 0x87c0f3493d855a)) (q (w 0x25ee189832292d7 0x176a4c1c0651075 0x14a427f49a78a6a 0x7924d4c4e90862) (w 0xc3c46049ab8492 0x7824d7c065135b 0xd6418c49b1896a 0xc3c191898b1367))) (q (q (w 0x1c7c195872300ca 0x258e4b1872700d2 0x1ec24c5c35b0631 0x26de1ad89b58a56) (w 0x1cc24dcc0f903c5 0x1c7c39784c507e2 0x257c46082a90e82 0x1c1c31f8205062a)) (q (w 0x1efc04c80b50cc6 0x19436a84bd00ea 0x253218ac96300d2 0xc5431fc01b003a) (w 0x23bc4b680690506 0xc5615b83948507 0x23ca331c37d0a3d 0x217236ac28b050e)))))) (q (q (q (q (q (w 0x1c1e29782b305fa 0xc9c19182a90521 0x1d060c987ee8e5f 0x1af23f7c15101b9) (w 0x125c0eb485d875a 0x7d4040449d893a 0xfc41ff87828103 0x23be402886683eb)) (q (w 0x13fc0ab81ef0279 0xc4c49a494d8a06 0x2060408094926b 0x217204ac065064d) (w 0xbc4234485d880e 0x12bc452417982f2 0x2f4060872a85e3 0x194192472b8982))) (q (q (w 0x258e3988686914b 0x167a4b6c32b0d21 0x1a424ddc20b013a 0x17cc26c49bd865a) (w 0x246c1e749bf8ada 0x108447c491b89b2 0x12fe25f85ec9383 0x22524e1c09d04cd)) (q (w 0x2cc023489581fa 0x1bc42d340478606 0x271e31f8074938b 0x22ae200818d1155) (w 0x13fa4e4c4030d21 0x258426c49cb86b6 0x273e1fd8690939b 0x274635583ff0d21)))) (q (q (q (w 0x9ea4e9c0070b4d 0x26f434c49d58152 0x276622a886693af 0x1a941c4838d13a5) (w 0x277605a827e93b7 0x13624efc3f10d21 0x1a6225fc423097e 0x84431949e1865a)) (q (w 0x130405e80c1039a 0x1cac33f41cd8cfe 0x79407b85a68e57 0x100426c49e38492) (w 0x7362aa81cc93cb 0x203a3eec7dd0d65 0x2c413f480f83ee 0x27a617283a493cf))) (q (q (w 0x1a1c00380b50c3e 0x18cc4c5820505b2 0x140c25684eb0b4e 0x19fc35281f7115a) (w 0x8b413349eb86b6 0x271635289c493db 0x1a7447c83f70d55 0x1ff44e2843d086e)) (q (w 0x1ec42108157100a 0x12f435280bb0fd6 0x169a34ec35b0cfe 0x6a420480f91332) (w 0x271639586ae91f3 0x7624e9c6a513a5 0x12c03286830996 0x25b434a80c1017e))))) (q (q (q (q (w 0x1a0c34e86b293df 0x12f426c84cb098a 0x17dc19686990cfe 0x71a34ec3ff0b92) (w 0x12f405e89eb93d6 0x15544f080c10cfe 0x1a7635586910d3a 0x123424a82e708d9)) (q (w 0x91411f813d0872 0x232a236c6a50176 0x11b413c81e501e6 0x1a9405d81a913c6) (w 0x11b62aa81ca84f3 0xfcc4f0c4d90bee 0x1a8426382790cf6 0x19fc25e80bd0182))) (q (q (w 0x13143ee42798d3a 0x200c2f689c909b2 0x9e447c867b0396 0x19fc25e80bd0182) (w 0x8e432b42798d3a 0x1f8a3eec6b30152 0x23e62f186570612 0x2f406089c913c1)) (q (w 0x1a0c265867f097a 0x1f7413f49e384f2 0x6a43ec821f13b2 0x2f405f89e30cf6) (w 0x9e4341869d0cfe 0x8e422e86b28fbb 0x87c13f80a90cae 0x2ec05f81a90fb2)))) (q (q (q (w 0x1a7433f80bd0d4a 0x278222ec2790d06 0x19fc25e80bd0182 0x19ec1f984cb0d4b) (w 0x1a0c3ee86a108ba 0x814319427984f2 0x2f4060845d838e 0x1cf23eec67f097a)) (q (w 0x1cf633f8633040a 0x185c32b83031139 0x99c04c80a5013a 0x25b434a867f040a) (w 0x167439e86990c66 0x9e434387dd1006 0xd7c27f46178d3a 0xe2c1c389d3086e))) (q (q (w 0x1cf64b6869509d2 0x200c0bd80a710c9 0xb4c0e384950c66 0x30428084ff03ee) (w 0x10dc33f84bd017a 0x18cc25781e08c67 0x1a0c1bf89db0d32 0x1acc11682270cae)) (q (w 0x1a744b686950e7a 0x9e43438617043e 0x9e64b686951076 0x12f405e880313d5) (w 0x16344eb80c10cfe 0x268a13cc27913de 0x260c34a461786ba 0x2704280463392da))))))) (q (q (q (q (q (q (w 0xc8c0fb84ad1166 0x15542e289ef038e 0x3042fb85ed0ade 0x12f44b68695017a) (w 0x1a7413c83e10cfe 0xf8433f84bd09b2 0x18cc34184cb04f2 0x2cc18183a28c67)) (q (w 0x1acc1be89d68e7b 0x18cc4b68695098a 0x2d40fb89628fbb 0xbfc1d285070132) (w 0x274c32b835d086e 0xdec1bf83750d66 0x1f744de869906fa 0x9e41f0869d0c66))) (q (q (w 0x12f44b686950d5e 0x277c26c42798cfe 0x17b433f84bd098e 0x18ce13c872b1006) (w 0xc342e989cf0859 0x13e42f182cf0666 0x131426e885309b2 0x4a406180010182)) (q (w 0x81c23784bd12da 0x200c2f685810cfe 0x9e439585550c0a 0x15844f788c08003) (w 0x4359837d08aa 0x25b434a86330d42 0x9e439585810f4a 0x274a000c9bd0d32)))) (q (q (q (w 0x274a094c35906a6 0xe841d2837505fe 0x4a44b686951142 0x1a644b686951142) (w 0x26f434c80b5137a 0x1362000c0010d0e 0x433f84bd13a2 0x1acc03288c08003)) (q (w 0x1a5426584c50d06 0x7342fb412992da 0x1a6413c81290002 0x25b434a830f137a) (w 0x4a64e286868003 0x73603a827303c9 0xc942d3801d01ee 0x25b434a830f00ca))) (q (q (w 0x8e447c42738002 0x13743f887d90b02 0x30405f85390d5e 0x25b434a80c3017a) (w 0x1a0c2628001097a 0x30e4eb867f04e6 0x27bc2c6880308b9 0x19fc25e80bd0182)) (q (w 0x1a441f886a084e7 0x169c4b686950552 0x200c2f684d9064a 0x9cc4b68695098a) (w 0x30405e84bd0396 0x231c33f80c30d0e 0x1e9441e868304e6 0x30c34381cb0b02))))) (q (q (q (q (w 0x2f405d80c1017e 0x1a5205ec67f097a 0xad2061c96d061e 0xe2c0f289d301ee) (w 0x194191851b070e 0x25b434a80bb0186 0x2ee05e86b30002 0x429585330251)) (q (w 0x12c2c585808187 0xc3c4eb88c10186 0x1acc05d86830996 0x1a5406080bf017a) (w 0x272433d40bb92da 0x22aa05ec6a50176 0x1aac34385870ada 0x1acc29785330186))) (q (q (w 0x19ec00080bd098a 0xeaa000c9d70176 0x14b44bc40bb8516 0x2fe29489d8817b) (w 0x22fa060c52f11b5 0x133436a40c387ca 0x9ce1ab86188253 0x23d213cc4d111d5)) (q (w 0x135c2c4430d87c6 0x1e604e80788667 0x6021d5c3f90e69 0xafc38341818142) (w 0xfe648687c687c7 0x238a22ec4cb0e49 0x104421745618a56 0x162605387c4885f)))) (q (q (q (w 0x73a0c9c1930b99 0x14e440341cf87d6 0x169e25e872c8b17 0x1cfa2e6c4c50e61) (w 0x130c31045d38996 0x188626286408c33 0xc32319c3e9123d 0x12f422e430d899a)) (q (w 0x1206260848088bb 0x19061f983fd0ee9 0x195e192882f118d 0xea406984c30771) (w 0x19fe45889568cf7 0x43a236c1b908d9 0xfa4483816702ca 0x59631980eb09aa))) (q (q (w 0x130c2b588030395 0xa62341c0d30372 0xedc00582af059a 0x44423685c90772) (w 0x130c2bc85a30d06 0x135407583e907a2 0x34c0dc81650752 0x59600086330826)) (q (w 0xc2e273830b0951 0xb342d785950531 0xa64185854c8533 0xabc166814302ca) (w 0x11b42e483b9076e 0xb7c0e880690986 0x3c08786330826 0x3ac1f483d10222)))))) (q (q (q (q (q (w 0x3e00083a909aa 0x141a14cc52b1085 0x25f41dc42af85b2 0xf3a166c4c30396) (w 0xb7e0af815d0b1e 0x482185c37d0e79 0x1702254c03101ee 0x132c38244e780c6)) (q (w 0xfec3a8454d898a 0x1bd22c7c8150ef2 0x1d1a2cac4c90996 0x16be3ab85a38656) (w 0x18ce194832d0e89 0x1a0e17d82f70ea1 0x1a1e31580070bf5 0x11e2348c9e90741))) (q (q (w 0xc9a0adc15b02c6 0xc9a34ac023004e 0x136234cc019003a 0x13143cf869d8f82) (w 0x138c1b4850e8d43 0x16a629585a889c7 0x6f2352c0011125 0x400141bd8002)) (q (w 0x151600085448007 0x15e22a5c0010a95 0x401c45798002 0x15ee000857a8073) (w 0x15222bac0010ae9 0x42ac45498002 0x4ae000812a8ab3 0x642355c0010fe5)))) (q (q (q (w 0x128443140018002 0xc407b81228323 0x64405188568d5f 0x8b41b385130932) (w 0x152c2b380f08d67 0x1b5619a83948acf 0x78a174c32505d2 0x101c1ed47078a82)) (q (w 0x215a395c3ad01f2 0xd9c0c886b3092e 0x1b021b3c22d0146 0x18ba24bc75901a6) (w 0x184217bc75305ee 0x8b41b385998b32 0x52c24743678146 0x159407746b382a6))) (q (q (w 0x1c2f440ef8aea 0xb5c157472d8eda 0xb5e06981ca855f 0x1e1a398c4af09fd) (w 0xe9239ac4c5098e 0x31c07a473f816a 0x12d403281e081eb 0x15dc2db83508f83)) (q (w 0x1cbc15683268f8b 0x143c16e84748f8f 0x177c2f587b50896 0x4d410d47d98be6) (w 0xaa41ee4135825a 0x57c22947dd81f6 0x1ca4079884e8fe7 0x1fb43cd480783ca))))) (q (q (q (q (w 0x1b2241ec22503ae 0xff4427c78b0352 0x107c280486387ee 0x6a43c545018832) (w 0x224e196874e90cb 0xae415f88ab8e5a 0x84432748b38586 0xd0c3d484fb117f)) (q (w 0x137446b83a10c16 0x91c3c98673072e 0x87c16182bf0492 0x7415548c78ebe) (w 0x1bfc45f845c91b7 0x231e25e831b118e 0x16920e1c13b0385 0x70c0ee83250552))) (q (q (w 0x231c48e830f096e 0xb0c15f82b9083e 0x1e3c13788b3083a 0x70e138826d0a02) (w 0x1d3c06e83ff10c9 0xf8443187770786 0x107420c81310386 0x77646b86728387)) (q (w 0xf62431c40507b5 0x106c432c3db004e 0x70c37248b3883a 0x231e03281e28387) (w 0x72428088bf0f1d 0x3ac0ea858d1006 0x75625e84c70372 0x1d431f832b0ebd)))) (q (q (q (w 0x75437f80610e9e 0x27340eb41d5843e 0x18437f81b90a03 0x1e2c03a83eb0096) (w 0x75436481a90062 0x9b4138826f043e 0x12f40e18781098e 0x1d3a0e1c5a50dca)) (q (w 0x3ac42541d58656 0xfac1f9884e84e3 0x213e06e83c28b1b 0x22fe20e84190262) (w 0xafc15c832d0e59 0x12f437248e38586 0x137441884d891d7 0xdf43c787931063))) (q (q (w 0xe8c1a1835b03ee 0x247405a873f04f6 0x1d3c47188eb0656 0xafc0e188bf0912) (w 0x163426382b90586 0x122429d88aa8913 0x122615c82c3057e 0x22fe03a80630b49)) (q (w 0x238e26388eb09b1 0x23d64c6830f1279 0x107420c840f0785 0x23e409880dc91f3) (w 0x12263bb84890792 0x272a47cc42b0d55 0x1482483c41f0832 0x70e20f841b0386))))))))) (q (q (q (q (q (q (q (q (w 0xae40e185331155 0x1b920e1c2c3057e 0x22ae1f4811301a6 0x243601480b5117d) (w 0x1db448689bf1155 0x1b241f4817b1126 0x24740e18793099a 0x12ec15c82bf0586)) (q (w 0x5240b244898912 0x6e413881c70462 0x172c3d28803099a 0x15ac2e283b70ad2) (w 0x5961f483a901a6 0x1bfc2b5c06503c9 0x12260ea84889157 0x1db2087c165021d))) (q (q (w 0x154c3e9490d86b6 0x1f4c17d890c8aa7 0x13fc26c85f30bbe 0x106420f817b11d6) (w 0xb0c15f81a70d0e 0x1e3c22384cd0572 0x12240d4878b0b1a 0x238a475c1c30f26)) (q (w 0xbec3e985dd1022 0x163447585390e5a 0xafc0d3868702f6 0x1e4c22382b90586) (w 0x12240d4878b0386 0xfb43a742fb8f1e 0x5ec17c855287db 0x1a1c3a78447099a)))) (q (q (q (w 0xae416182bf034e 0x1e4c24481a90f16 0x130437241a78386 0x1e2c1f681a68387) (w 0x122417d81c30352 0x70e26e84f6834f 0x1db215cc0610555 0xafe3a7832d130a)) (q (w 0x1d7a161c6a9051d 0xb0c15482fb83aa 0x4021f6c1a70f02 0xc9408b80650046) (w 0x1d7c18783df07b2 0x107409b841b03aa 0x45e1f681a70f02 0x193c0d3c09d0c41))) (q (q (w 0xc2c3bb87930976 0x6bc0d88487080a 0x1c5c0bd81370262 0x22fa0d7c3e1022e) (w 0x46420481b50166 0xc3c3f18673035e 0xcac196875f0eda 0x45c09b81310e9e)) (q (w 0xf6445982c2835f 0x6be20e841b035e 0x23a0d8c06500e9 0x193a047c41d0836) (w 0xc3c4c542c3840a 0xfb640e83228617 0x149a243c05d03c9 0x149a244c793071e))))) (q (q (q (q (w 0x149e20d841f06fa 0x89411384890ce5 0x1c5c20d841f043e 0x99410f88ab022e) (w 0x122608b871702f6 0x12222a9c3f10e9d 0x154c26c85f70b42 0x6bc3c084c70586)) (q (w 0x45c38b86e5097a 0x106c20f86628913 0x16362df8264883f 0x3ac06984c3021d) (w 0x8b42a1410f87d2 0x260c3f183610ce6 0x169c37245bf861e 0x13622eec0990c9e))) (q (q (w 0x122417d464f8976 0x225c032810685f7 0x257c3af410780ea 0x40c013874f0656) (w 0xbec0d78137020a 0x1d7c2ee81068207 0x5ec09b83f10656 0x1c5c0d78781098e)) (q (w 0xbec0818115022e 0x260c12d41038e9e 0x4ec09b837d0a4e 0x9c4c741078f66) (w 0x45e01382ac822b 0xcfa09bc4dd09f1 0x21320d7c4c1040e 0x23c1ed86ff01c6)))) (q (q (q (w 0x1cba047c41d0836 0x18fc2d242fb80be 0x1226032841d80ea 0x71a293c02d00e9) (w 0xab22d2c0d30986 0x113c28745dd8042 0x15242e8436586ca 0x1a1e11189188cc7)) (q (w 0x15162ba80e90a89 0x1aa626f833109ed 0x1aaa3bbc539120d 0x9415541418282) (w 0x22ae26e88808fa7 0x12e4262869d0f39 0x22fe34e88aa9167 0x11d2471c5590ac5))) (q (q (w 0x1ea421484f70592 0xb262f985df0bda 0x113427bc8e301e1 0x8ac111857891c7) (w 0x2436123827e91d7 0x99a269c89b09a5 0x14d44834919814a 0x91c0ee49078f16)) (q (w 0x1e7c33941dd843e 0x188248fc36106fe 0x2cc339862b031e 0x1b9425e80990156) (w 0x241c0328717083a 0x238e4718514883b 0x1c5c37282c308b9 0x117220ec41d0dfe)))))) (q (q (q (q (q (w 0x10743af490783ee 0x10763b6878f03aa 0x1ed40ea85bf0ebd 0x12f426c84dd0bd6) (w 0x1c5c262876d0dca 0x117437f45bf883a 0x1c5c20e82070b7e 0x87413b441d8dca)) (q (w 0x40c09d813103ba 0x13642f587b5016a 0x1b9425e87770f1e 0x12243af4131898a) (w 0x19ca098c0b50262 0x12c02f81d70472 0x15bc0dc883b098a 0x1b9425e84d90bee))) (q (q (w 0x7543af891f098a 0x17ac3da81310dfe 0x10743bb878f09b2 0x13143b686e5097a) (w 0x107c29981068263 0x4c43c981d50ebe 0x100c3a741078eda 0x154c0834131820e)) (q (w 0xffc454878a8277 0x40c20c841b0e9e 0x77608383e10eda 0x18ac16180a113d9) (w 0x123c15f83030ce6 0x1e941ff859b0f16 0x7543af808f0e9e 0x1db408184190836)))) (q (q (q (w 0x4c4364813b0f02 0x1c5c372810707c2 0xffc3c5408f83ba 0x1d7c20f852f0e9e) (w 0x41c047879303aa 0x62c2d3408f8eda 0x41e25183ce8207 0x23a098c4471102)) (q (w 0x42c0e3408f9126 0x15bc2aa82651096 0x34c236413b8b42 0xb8416e847883ab) (w 0x9de1c285a883bb 0xafe28284db0a1d 0x11ea161c4750f11 0x8140e242dd831e))) (q (q (w 0x4ac2cb441981a6 0x39c3554215842a 0x3fc1ee42a38546 0x914063813c8837) (w 0x23c0f081e3047e 0x33c10181c4883b 0x11b627288f6883f 0x36223cc44d0a29)) (q (w 0x36606981b9019e 0x1226202845511a5 0xf1a05dc0bb0bc5 0x2ac318448f89fa) (w 0x14d429b870e89fb 0x154e29c87728a1f 0x165e296852b0e1d 0x154e2cb85530e39))))) (q (q (q (q (w 0x836067820d0389 0x218a2d4c1bb0bc5 0x148a2dfc3ad08aa 0x3ac1e945e38492) (w 0x1b7429a86e687a7 0x142c22380ba8c57 0x44e0a381128177 0xf02285c4ab0781)) (q (w 0x13c0df4673880a 0x6fe1d68672809f 0x4f2121c08f0485 0x23c416413d811e) (w 0x90604782408ce7 0x9622a3c08f0a8d 0x23c4004259811e 0x1b9604788048d93))) (q (q (w 0x232237fc08f114d 0x23c4654717811e 0x1ca604787288e9f 0x6620a7c08f029d) (w 0x23c0034199811e 0x1bc604786f0800f 0x251a3afc08f124d 0x23c131476d811e)) (q (w 0x162e047858a84c7 0x23ba3bbc08f1299 0x23c3a04781811e 0x3d604780f48e83) (w 0x191a047c08f100d 0x63423d478b816a 0x1e3e45785e488f7 0x24323c9c0070bcd)))) (q (q (q (w 0x1c2fc48018352 0xa040ce8242900b 0x31c3c7480784f6 0x23a3c7c0c9000a) (w 0x148a416c05d04ae 0x17412b87e1095e 0x224e10b874090c7 0x85c121874104fd)) (q (w 0x229e29688070432 0xa0413d823f0e81 0x1d3c3a088769153 0xeda43bc8a9042e) (w 0x20404b43b78752 0x15e2020c05b0082 0x122040c1f90406 0x25a024c0b30606))) (q (q (w 0x13f4323417982f2 0x1fee03087fa89fb 0x22a60cb81a10279 0xe4a131c78f04c5) (w 0xe4e3fe886705de 0x22047c6e5011d 0xe4449f478f800e 0x1f7c43184af01f2)) (q (w 0x141a1c8c2570fc2 0x5ec3ff486382a2 0x80c06a81c68fff 0x22be00385ac81ab) (w 0x1af211fc23f0279 0x902464c9b90966 0x232e4ea8281033a 0x86410b87410e2d))))))) (q (q (q (q (q (q (w 0x8fa38bc5391196 0x1134288423f848a 0x2174448872a9197 0x1c5e055871691df) (w 0x99247bc147038d 0x9923f9c5110fe6 0x113423b490d9202 0x232620488c8923f)) (q (w 0x251420584310a15 0x249e44883da8a17 0x48a12ac2550eed 0x36c430493d91b6) (w 0x251e18183a4927f 0x226a4a6c5351289 0x102c1e1489b888e 0xa9c1ce49578862))) (q (q (w 0xacc15b82d5074a 0xf6a153c44109fe 0x247a4b1c511088a 0x10a447c491f9202) (w 0x12762b7849c91f3 0x201214cc4610531 0x24f24b6c35506ba 0x7042a082eb1152)) (q (w 0x232607c89b91192 0x16ea486c22b1219 0xa84186493d80b6 0x25e623082aa8543) (w 0xa3a4bec05b0bc9 0x198c216498f911e 0x236e17588da8cc7 0xe46047812d0721)))) (q (q (q (w 0x18024d1c2ff0749 0x31c08e49bd80c2 0x65409e49bf818a 0x8b44a9419f833e) (w 0x36c25989569383 0x17441683910fc2 0x3144ab86ac8723 0x36606880d8905b)) (q (w 0xaaa0a7c16d029d 0x2f412149578042 0x1ff2291c523138b 0x1ff6274852105de) (w 0x15544e4c20d0379 0x71440786189397 0x8e01183dc8c33 0x2322407c8d90d7d))) (q (q (w 0x26fc07c812300e2 0x20343a0812280e3 0x252e231894a901b 0x20324dfc46307b5) (w 0x1ed4098480d81ea 0x17446241318b96 0x5bc44a49cf8152 0x249e49383dc82df)) (q (w 0x25c04983790f71 0x864121894a8127 0x1c30047b98e9e 0xd8e1b1875e9297) (w 0x22a40f881ef03bd 0x4f407a89be93a3 0x26fe21c813c81eb 0x12ac27684590a0e))))) (q (q (q (q (w 0x53424644598a06 0xfa41db49d38872 0x27563038190876f 0x275e427814b0785) (w 0x219a4adc40512b5 0x22dc220446988d2 0x17403a486789fe 0x2062a58080916f)) (q (w 0x276627f84ab109d 0x1102165c2cb085d 0x1ff423442d585aa 0x11060f7821a885f) (w 0x1fda16ac2d509fd 0x218c430446989b6 0x118c44a47f7887e 0x1740bc886a88c7))) (q (q (w 0x33c0e3417984ae 0x218e4ea885690c3 0x6e4113858d0391 0x25f602e897c90d7) (w 0x138a33dc3e90cf5 0x131449744cf899e 0x70e25c81c289c7 0x122027c4d7009d)) (q (w 0x134419c40498066 0x20b6065882c8673 0x27924eac4bd067d 0xfac46149db8972) (w 0x9c626a82709187 0x21d21e9c4d507a5 0x13341b248758982 0x35626180d486cb)))) (q (q (q (w 0x24da131c1d104c5 0x74432b49378982 0x23e620888f88caf 0x1a82098c4cd0261) (w 0x3b416f46a1897a 0x232620488c885bf 0x2ea007c0d3001d 0xa1c15140bb8a1a)) (q (w 0xe604d8038850f 0x1020b2c4c302c9 0x135416f4041857a 0x141c27689be8547) (w 0xdbc4e042df8a06 0x13ac1aa82a68a1b 0x172c2b6800e937f 0x277e25781e6801f))) (q (q (w 0x217446482eb0fa5 0x218c13347d38e56 0x10bc0f7825a90bb 0x1a2c35f425b826a) (w 0x1b141f286c690c7 0xfec36246418c82 0x203a362c68b10c6 0x782407c8d912b2)) (q (w 0x1fbc4ad48638966 0x22a442c80f48fdf 0x1df41f2878681eb 0xfec1f2874a9193) (w 0x1d241f8877487cb 0x5dc47743e587ca 0x2566025833891df 0x27863a883eb0e95)))))) (q (q (q (q (q (w 0x34c40185c50c31 0x278e27584fe8c33 0x279621887ef134d 0x7123dcc7b90f85) (w 0x1c243d8410d821a 0x66c13e470989d2 0x32406381e284fb 0x72410f85fe93d3)) (q (w 0x14d429487728bff 0xe0c01f809693d7 0x10f414d83c6807f 0x9ec0a78280878f) (w 0x4ae095823c829f 0x8f61ab835f0f1d 0x1af6149828f0d79 0xc623c7c8ef0e55))) (q (q (w 0x238439848ef85b2 0xa724f7c4af096a 0x6ec0e442d185a2 0xb5e26182d693e3) (w 0x626101818910d5 0x15c18f890b11c5 0x80e1138339109a 0x21ae19c893b1099)) (q (w 0x238e25584db12c5 0xa3249dc2e707bd 0xa6c4b1c2c5000e 0xd5c1af880493e7) (w 0x27de0f9821a93eb 0x15962ba856510d5 0x15d611b80e51095 0xe9421082f308f5)))) (q (q (q (w 0xec049447b89fe 0x1efc441821a8127 0xa9c01885050a72 0x262c3c7828d122e) (w 0x20740f284af0382 0x3e41ad89e91372 0x2410289d48f1f 0xf4022481d8bca)) (q (w 0x11629c814e807b 0x27520a7c2050c8d 0x1c35e486b8aaa 0x1a4413982ff058a) (w 0x102429a835b074a 0x11644e880708d7b 0xd6c20480f90d7a 0xa344c540718a6a))) (q (q (w 0xbfc00382c50522 0xd6c1d2869104e6 0xa744c544598a6a 0x26e600681bc8d7b) (w 0xc622c6c58d0b49 0x12424e8c3570622 0x4bc12f49e985ca 0x7c425b412f825a)) (q (w 0x26a438483af0436 0x2fc1c983570622 0x53424840bf89d2 0x81431d41f18872) (w 0x2fc281421b8dda 0x2fe274839306ae 0xb5a0f8c2e503e1 0xedc2e482e58aaa))))) (q (q (q (q (w 0xe4e0dc84c301a6 0x251428584eb13e5 0x142e05a8458875f 0x17b42e4c35b0c31) (w 0x1e040f8884293f3 0x5ec03c41f188b6 0x14944bb84910cd6 0xddc4b2407988b6)) (q (w 0x27ee148898a92ef 0xf9a4fec32b0ea9 0x1d3c16f49ff81d6 0xd5c1af872c85bf) (w 0x4f2501c3af1403 0x13b449f88a908be 0x281620584310956 0x117e0d4845f0e9d))) (q (q (w 0x9cc4a589310ea9 0xcac3854a078656 0xd6c06089fc9413 0x281650283ae8183) (w 0xb54505c0b50f41 0x27ea506c35b09d2 0x1bc44fdc9f3058a 0x10f41ad861f06ee)) (q (w 0x27dc4d246f1936e 0x26961ad87eb0622 0xb14003828d0631 0xe944df84ad0b8e) (w 0xa9e1ad80b5054e 0xb6160802d0079 0xd6c01ec0b50d21 0xe742208524937f)))) (q (q (q (w 0x1bc416a49f78702 0x282e274835b1416 0x46a0fac1f513c1 0x38412d80fb036a) (w 0x1cc14880b3026a 0x1fac4138561074a 0xd6c27482d50e12 0x1a240468680836b)) (q (w 0x7dc0e881b50cb2 0x13a416a88270fd6 0x20bc0da425b86b6 0x1bc12d844103c2) (w 0x1fac4f783a511be 0xd6c27482d50e12 0xd6c01e82a6836b 0xa9e2c5830684b7))) (q (q (w 0x209e28181f70391 0x10dc417c4ad0d79 0x20ba4f0c8ad0a06 0xb561ad82d50b8e) (w 0xeee27583bb13a1 0x1c242208135085d 0x27be1ad882f8fd6 0xa623b6c0b50ed9)) (q (w 0xca42d142998702 0x9a60be82688b47 0x12ec1db810b0185 0x9a611582688187) (w 0x30a1dbc4030e8d 0x17b42e288c3088e 0x17cc2ef85eb0b96 0x27cc149848e8187)))))))) (q (q (q (q (q (q (q (w 0x123e1af8357000e 0x4c2487c4db121d 0x59c095413181d6 0x220448788c28257) (w 0x17cc2ef85eb0f6a 0x108420789d8921f 0x1e424ecc3c91186 0x20c22e49099212)) (q (w 0x14540b185648107 0x1fe29b807e82c7 0xb0e20884130585 0x159638083ff0de5) (w 0x283e38883fb0e15 0x284638983f10e15 0x27cc00382930781 0x123413985c705ce))) (q (q (w 0x10c40d4853700fe 0x123c0a884409427 0xe443f280bf03e2 0x20b421885291352) (w 0xfc43aa40bf88de 0xfc436c43918f0e 0x27e4388448f8dc2 0x116428588090d76)) (q (w 0x143e46f84d90a1e 0x28562d1850b1411 0x1bdc3b381d50db9 0x27fc36c41d58d86) (w 0x1adc36886e10dbe 0x1afc4fc874893ff 0x7544ff832b0a6a 0x13642fb85eb0b96)))) (q (q (q (w 0x190419484c911be 0x190619586d883ab 0x14d445681f708ba 0xcac37949f98862) (w 0x75433f89f913ff 0x1bc4a141d58b46 0x26a4398813509da 0x4d621889a7129a)) (q (w 0x142c22c850f0156 0xca433f853506b6 0x13b60ea85a30992 0x189a398c32b0d7d) (w 0x172629a861d0b92 0x62c31a81f713c1 0x13642f687310b92 0x14d41ad84c911be))) (q (q (w 0x4d422c80b30132 0x14d41ad84590156 0x19fc2d181d504c2 0x11a445e413589da) (w 0x283412d41d593da 0x4d418d832b0e16 0x26fc37844698b46 0x252c21089e289db)) (q (w 0xbcc2e385df08ea 0xf426c83a50be6 0x1b6422384bd016a 0x132419587550ea2) (w 0x11d6276835b101e 0x10f44fb89a511d9 0xd6c4db87eb0e12 0x11d623a8a0889db))))) (q (q (q (q (w 0x11d42e4c32b0e95 0x11a62d1813508d2 0x168c23485391411 0x1b6430c874888d3) (w 0x13642f6835b0656 0x203c39884c911be 0x20e223ac5a3026a 0x13a43f5847b03ee)) (q (w 0x4fc165447b831a 0x230c37784cf06da 0x1d54223890f13b2 0x16843da85df08f6) (w 0x13642fb85eb0be6 0x1d4436c818d097a 0x13d4141832b0d7e 0xec41ad880f0992))) (q (q (w 0x11d423485a3026a 0x133c34382868597 0x109c212830d079e 0x17ac06185cb0f6a) (w 0x12ec1d4844709b2 0x1d443a687490eaa 0x203c264832b0d7e 0xb2c2958469026a)) (q (w 0x12c44c540c38b46 0xe0c1bc89f30782 0x108417980ab073e 0x143446186ef0cce) (w 0x17ac2f987b50bbe 0xa1e223818d06b6 0xa1c26c84bd0db1 0x1afc3a887550992)))) (q (q (q (w 0xb2c29580c30656 0x168c09a840f101e 0x27ba061c5c908d2 0x19c0f341358a56) (w 0x96c16a87a0850f 0x28241ad8539016a 0x168c50a831b04b7 0x1bcc15087008597)) (q (w 0x109610289c285ab 0x19d433c82a10ccd 0x3060608a068543 0x89c06044278a6a) (w 0x127430840c18a6a 0x166c2f581d509b2 0x199c1b780550a2e 0x26405580c1084e))) (q (q (w 0xd6c264853508b2 0x254c3a840c18656 0x15bc3da8339063e 0x12f426c85f70bd6) (w 0x11a6113832b0992 0x11d61b780550a2d 0x1d44186831d12a5 0xc762f585cb0f6a)) (q (w 0xcac26484bb09b2 0x4d43aa8749044e 0x168c16582610182 0xd6c0ea40c18656) (w 0x168422c80990a6a 0x13642f587b50bee 0x199c26487490976 0xb2c22c80ab0656)))))) (q (q (q (q (q (w 0x27f20eac5a3084e 0x168c1658261026a 0xf9c300413583aa 0xb5424387fb01c6) (w 0x87c11685090542 0x132426c85eb0b96 0xcac18e42a18976 0x132425d82a109b2)) (q (w 0xb5619587488543 0x3040ea81350542 0x3061f282cb0186 0xfe2094c1290e71) (w 0xd6c4d383af08be 0x10c420583b109ea 0x240a09ac46f105a 0x1c3c3b98a0308be))) (q (q (w 0x27ac218840b026a 0x1bda09ac46f105a 0x280c05f864700f2 0x27ac218831b0ee6) (w 0x253203cc13504c2 0x11bc416835b140a 0x116c4e98440817f 0x1dcc50180790fca)) (q (w 0x27ac09a8261017e 0x282a03cc40b0862 0x9fa09ac4ed137e 0x2d435a80451126) (w 0x168c1ad81350e3a 0x756194855300f2 0x1a6c38789c50ee5 0x64c1df84fe8543)))) (q (q (q (w 0x1d3c27583bb13a2 0xf430f8045072e 0x1c7435a8717016a 0x754150835b026a) (w 0xca403c831b0aa6 0x269400389fa80f3 0xd6c3f5852b13ee 0x4d64db843f087a)) (q (w 0x1e42d189fd04c2 0x199a03cc0c30182 0xcac38586930e2e 0x14e405a88768327) (w 0xcac38586f30d26 0x15bc390819283ab 0x12f426484d90bee 0x1e42d180c303aa))) (q (q (w 0x2fe29a80be8327 0x1743df80310c01 0x1d44379850d0cce 0x1ed403c832b08d2) (w 0x13240c984d90bd6 0x3042d180bf097a 0x2fc3a340798186 0x19020c9c1f507e2)) (q (w 0x304194819300f2 0x6d203cc5c90186 0x1732060c4270a56 0x21bc1ed40c383ee) (w 0xfec3a3419387b2 0x143c12d41b58ece 0x13242d183290636 0x1b6420c864283ab))))) (q (q (q (q (w 0x99212dc6bf0e92 0xcac12d42a18456 0x13642fb855503aa 0x3020eac8df0992) (w 0x58a060c5a30a12 0x89c06a831f1216 0x1d540dc8339109a 0xcac3a4874d0db2)) (q (w 0x42403c83c90182 0x15bc2aa87b504c2 0x132426c85f70bd6 0x58e16581d511be) (w 0x1c412dc9bd0f1d 0x30419586930de6 0x7542d180790636 0x1c60b182cb04c2))) (q (q (w 0x58e195836f0ccd 0x217207fc0ff050d 0xdbc116832b102e 0x204c50480c10f56) (w 0x142c22c80990156 0x163c2d188df11ca 0x1a4a038c0710d8a 0x279a060c69f07f6)) (q (w 0x85c0c88199043e 0xc1c2758503104e 0xe941b085c71296 0x2d430f803d0eaa) (w 0x1a4c1ad85390f72 0x107c4dc860083ab 0x1d3414182650456 0x1d44385818d0b42)))) (q (q (q (w 0x75409a87550d7e 0x17dc2aa85eb0f6a 0x12f440784c909b2 0x1e41ad89e50db2) (w 0x205c19580710b46 0x15543da81d50e16 0x12f426c85f70bd6 0x13244f286d9101e)) (q (w 0x168c1ad807100f2 0xcc40641d58656 0x1142e38307042e 0x14e405a803d074a) (w 0x1f5c101403d86b6 0x21ac0c489d50c22 0x96c3794045897a 0x1d543218205008a))) (q (q (w 0x1d4401e870b026a 0xcac3a686930db2 0x2fc08483c90636 0xeb4203893f0b46) (w 0xf60ea807900e2 0x11627282310a25 0x35c2ac81f9038d 0x130c07885670ac6)) (q (w 0x13c0eb805701aa 0x6e42b785551096 0x1e2417a82c2809f 0x1d34196876a80af) (w 0xc3c03288c100e3 0x1e63c8875d0dfa 0x136206ac4bd09b1 0xd844c140d78bde))))))) (q (q (q (q (q (q (w 0x1b8c49b871481e3 0x62631f85aa826b 0x1d202bc0570e99 0x246a0c4c0650312) (w 0x75620a841307e6 0x8b421286070a21 0x105c05586710c9a 0x62405a87150826)) (q (w 0x1bf43718071098a 0x62622b88d280e3 0x1c63ae807100f1 0x15c203cc0e50a89) (w 0xd4c1cf420380ee 0x1940f3425b86f2 0xb0e29d8800850f 0xf6c1ec80270201))) (q (q (w 0xaf413983068597 0xe84056839d056e 0x8142e642f586aa 0xc7e01e870c863b) (w 0xc441a081f300f9 0x13ac281835509d6 0xa9a03ec2f506aa 0xa9e15b82bd0eda)) (q (w 0x12da081c0a50205 0x141a15bc0c90196 0x1f210cc4390432 0xc4629c82f586ea) (w 0xe921ddc3770bc5 0x1a5c29c8355054e 0xa9e01e80b50622 0x1a5a188c4c50ec9)))) (q (q (q (w 0xff43ac43e7913e 0x1941cb43f98d82 0x185c3a789cf118a 0xe8434883a5060e) (w 0x2d413182a70a72 0xf9a131c58b0eda 0x98e1ad8263007a 0xa9e17180070559)) (q (w 0x1c162828d0615 0x171c18343978602 0x1a441ba839708b2 0x14e41ad873f0742) (w 0x1b41464397816a 0x9741be80b887cf 0x46403a83ed0122 0x7940b68741033e))) (q (q (w 0x1940f181c1113e 0x78c0e086c90952 0xa3a08cc06503ca 0x16fa08cc119113e) (w 0x26ca013c489004e 0x83c430416d93e6 0x136c4a08322833f 0xd1415843ed895a)) (q (w 0xa3c1488320868b 0x109e29f8494882b 0x180221cc4030c01 0x8141b3443f865a) (w 0x151c0bb870686cf 0xb0a22bc12d01fa 0xe1c40242c3815e 0xf436d445f8716))))) (q (q (q (q (w 0x32c06383de88d3 0x121e3d9865888f7 0x13a424ac30f056d 0x12a61038264893b) (w 0x1252256c43112b5 0x13642f587b511c6 0x30444f85e5044e 0x131425685b10976)) (q (w 0x4cc06286b51122 0xf42f083db07ba 0x31c06580050d62 0x1ac401e85e1093a) (w 0x121c2e044b7800a 0xa1c2f28227044a 0x140648287843e 0xe7434d4487818e))) (q (q (w 0x11fc19683370676 0x256c22a84f308fa 0x3041ff85d9056e 0x18043518139018a) (w 0x1442060c4f5000a 0x12e426e84c50d3a 0x75c0dc8680856f 0x20ec4c1804b0bca)) (q (w 0x179219bc00506fa 0xdf419b89830996 0x17dc2b7832d0d36 0x179219bc0050c02) (w 0x132c1cec69b135e 0x170419b84d9065a 0x121c18780c1056e 0x32c06383db088a)))) (q (q (q (w 0x12dc25c80050c02 0xcac34b40c18d46 0x18042da80c1066f 0x81c34040c1800a) (w 0x121e19b860088fb 0xb3c3e244b7800a 0x13e43cd87a706d6 0x1ed42f287b710a6)) (q (w 0x260c19185a10f52 0xb842fb85ed0bd6 0xadc45984d906c2 0x1a3425c847d09ba) (w 0x14187831b0d4e 0x1941f644c3898a 0x17ac22e87b50bca 0x12ec2fc84d9040a))) (q (q (w 0x214400483c70b62 0x131426186b1092a 0x1418780cb018a 0x11742c4839c878f) (w 0x1426d85f90012 0x260c499439d8972 0xe74196869b06fa 0x1ecc24e86b108fa)) (q (w 0x4e409983c70b82 0x32414380050b6a 0x32600285b5018e 0x32209cc5b906e5) (w 0x1a8c25b847b054a 0x3041f080050c02 0x1ad411682b68193 0x261c192837d0f6e)))))) (q (q (q (q (q (w 0xf84196869b061e 0x11aa143c31b088a 0xc94177806f08b2 0x1a6c1878987093a) (w 0xa1c3588133065a 0x32406083d50c02 0x180419b80050b6a 0xcac30040c1800a)) (q (w 0xc92099c0050193 0xc3c0328983129e 0xcde1f88692850f 0x155400282871039) (w 0x12f419b84d90bee 0x178406084c70792 0x30634080050b6a 0x30219bc44f0271))) (q (q (w 0x267400440c18266 0xcb43494373800a 0x17841cb869b073b 0xf1e0608005007a) (w 0x13642fb855506e5 0x6e426a869307e2 0xdce1e386b1097a 0xdcc2f2889f090d)) (q (w 0x75a1b9c681000a 0xdf41d143c7903e 0x3c2c343d58a66 0xe82007c1b90b02) (w 0xd4c1d0444f85a6 0x1a4a24ac37508fb 0xd4c162449d87fe 0xb8c49d42c586b2)))) (q (q (q (w 0xe8416280cb018e 0xdcc05a83d50d46 0x1a6c1be80c10a66 0x1409985e1073a) (w 0x6e411c85008197 0x20ec4c1804b0bca 0x1f8c33284c5097a 0x1a8433242e3861e)) (q (w 0xc3c17187e306c2 0xe5c358889f0bca 0x12742fc839d0d36 0x32c35a81330bc2) (w 0xdfc48240cb800a 0x32e06580c08267 0xada171c05f1031 0xc921cec3eb088e))) (q (q (w 0xf560658291051e 0x12760dc82071255 0x1943db82390bc9 0xcb44a544b78636) (w 0x12dc1ea44c38e5a 0x133e06585b2896f 0xf741ec817508d5 0x4c61f7813082eb)) (q (w 0xf841f581750bcd 0xaec147829308de 0x17e20bac5090196 0xf521f7c4d9097a) (w 0x38c42585e500d6 0x17e42f3844507be 0x15bc3da89530a2a 0xc2c2fb85eb072a))))) (q (q (q (q (w 0xd8445985bb07de 0xaec147828d0526 0x5d426285090582 0xa3c19080cb096e) (w 0x130a0bac0cb0522 0xaec0ba85c106fa 0xc8406582c1056a 0x5d60658291051e)) (q (w 0x804109891f0d55 0x2472100c34f068e 0xad415d81750656 0x5d626780cb0582) (w 0x1061c180ab0081 0x26221eac37b1311 0x2d43e843df86ea 0x11ae05087e887df))) (q (q (w 0x13bc27880f507b1 0x259422a84090956 0x14ac03e40f58a5e 0x77422584e287b3) (w 0x23ac23c857883bb 0x23e410984f8896f 0x44c27c44c38af6 0xa4a089c213030a)) (q (w 0x1a3a0c2c4b11312 0x13740e187d90402 0x1ed42f687a90846 0x8062f985df0bd6) (w 0x1782109c0610bc1 0x6e416644cf8062 0x1f541e844e38e0a 0x15a42b685cb0be6)))) (q (q (q (w 0x626152818889db 0x19520edc0eb03b5 0xe244bd44f1840a 0x12a60c684a889e7) (w 0x4f2280c2110ca9 0x1d9220ec41d0382 0x1f74367450d93fa 0xf841c88403075a)) (q (w 0x24a439a450f8eaa 0x145625e86ea8a27 0xdd44f989b311e1 0x170228bc30f06f6) (w 0x260c2a6450f8a1e 0x1dcc28a851709b2 0x143e2878755065a 0x1dca28ac40b1425))) (q (q (w 0x260c28b8545865a 0xd4c1ac82a68a2f 0x143a2a3c3a10746 0x1c143f888030bda) (w 0x1d5406686eb0a2e 0x145e19687548a1f 0x2222011c0231259 0x143c06f4553854a)) (q (w 0x158e28b877281bf 0x38c37588230599 0xc3c192829f07a2 0xee42e185cb0e6a) (w 0xa5406687870752 0xee6287877d0976 0x1e1c1dc83a909c5 0x143c14a877d019a)))))))))) (q (q (q (q (q (w 0xaa42e043b98dd6 0xee2271c30f064a 0x139c28784e31192 0x4b441586b28773) (w 0x12fe25f8798825b 0x12fc271c30b0a89 0x12fe1a187970976 0x153447d85130b81)) (q (w 0xc3c0668319097e 0x139e28081c4897f 0x3ec19280190245 0x1baa2a2c4090552) (w 0x17dc2aa80cd09ce 0x1df425d87ab09b2 0xd644d144e78a1e 0x139c27187988acf))) (q (q (w 0x23c2271c3b90eaa 0xc641af88fb12fe 0x109a273c30f13a2 0xd6416d82d30296) (w 0x25fc19a88f101c2 0xc3c18c88fb0646 0x1eac25f84e70812 0x15142e0414b8efa)) (q (w 0x153439a814b0352 0xc3c3aa84bf09c6 0x37c1dc87ab0efa 0x9aa06fc50d0a1e) (w 0x25ea0a5c20b014a 0xe244f942d386ea 0xcfe2aa833e85b7 0xea433d80eb0c11)))) (q (q (q (w 0xa5c00743b987d2 0x13540dc85a50772 0xee60dc8856852f 0x82c2608427844e) (w 0x13562978492897f 0x1f8a271c34d0c71 0x221c29044e7896a 0x15161ac88048a1f)) (q (w 0x17e22b4c0b3128d 0x15c6192856d80c6 0x22844b689a31009 0xbfc402458785ea) (w 0xe841d2837505fa 0x162445085448b13 0x2d42a2c58906a6 0xaa44af45898a76))) (q (q (w 0x149629283a28b17 0xd8e0cd874f06c5 0x15122d2c6410db5 0x1b6419686dd1012) (w 0x18822a2c5a504c2 0xcb436c45ab8142 0x18e22dcc6dd0b67 0x13642fb85a10296)) (q (w 0x211a2e1c4b9098a 0x52c31a859d093e 0x12e431c88a3014a 0xeb421089d68bc7) (w 0x131c3d486e109f2 0x52c31a859d093e 0x42431c88a3014a 0x151436984b902f6))))) (w 0xbdf 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,277330607695589446404865884176),(1,1805979735667294212),(3,119860593524871),(4,1097756),(7,93393320049403090404974596),(10,130868802688602808906743815),(17,70126220951332925597876375),(19,1148550411634647175),(22,66195182666033899047624844),(28,389300641935232441916208542080267184160785),(30,2072663),(31,68009715161141307633746065),(32,123708950962311),(34,14093884494344268242999),(35,8892344050210917433480),(36,1085491216597000332),(39,39553203948530946810815529063941601174741299085352),(43,1657456611449176161),(52,1491011),(56,7181353014),(60,2150098843603716459575852614696964),(62,1153060607929073883),(63,76473450484245892672528553),(64,2150098845719558045365482201071620),(65,3837341632337058996253),(70,35062058795060036347797535),(71,9408663730893022838934),(73,4564012633351515192303627590049927),(74,122060220711095),(93,68629589690347990210229843445890564146),(94,1148557008569901229),(95,1139543212245655721),(96,1573027),(97,57126430972260686472937503),(100,1097815),(101,1335409),(106,206716105719861),(107,209464884887656),(108,421971238626495623837783361260723659489286),(110,11544101029),(111,17047003262),(112,15302230181),(119,262460819745340580137078677510),(120,14429904991),(122,77077913371531361771659426),(127,8523251546600273862791),(128,819750800968704134),(129,35667148894162007829487633),(130,1035923583082487942),(131,108203399286036679835312166),(134,11363464594523072831497),(135,38387195256937462955900969),(137,517278381691273799240357174214102670778376),(138,118211594215559),(139,126457663250599),(140,7932996268638147518630),(148,13208949690512576405571),(149,311994441502403637526588129310),(150,628946386297930153534623686821),(151,1144019320927789214),(152,124826276857168573564903465),(153,123709488029855),(154,14020390255875379265643),(155,14020097521899197530172),(156,2150173131189928875084353894891550),(157,71946858883413538964472055771764768809),(158,102266259734690),(160,2150158270771006118243477641109550),(165,11806479192864883712017),(167,1008859097451700277),(173,13577312602188096593959),(176,11437512780695877312527),(177,86869942198359),(178,89767428043307229095829545),(180,128452426897000134244352014),(182,8449622215535994978509),(183,8560329707621518287023),(186,1097841),(188,631424986754742959874925396127),(192,1441187618040832017),(194,15235530967),(196,8892375605650516533455),(200,1720444882952634419),(201,8781695141208057888974),(204,869296994543485073),(207,93091900318791571029205033),(209,14093884494344469831742),(211,38387674885799675508809757),(215,1387177409069375541),(216,118209782218888),(218,125359358812256),(222,51177630859696522518938014279056826374),(223,1085497268072390852),(225,1711437685778645084),(226,169328817643556),(230,9482495749231247278216),(231,115466288296759797763022903),(233,1396149973036613654),(234,4353954077783013793830),(237,93696104915636158239940630),(238,945897415875471082712038236208),(246,130870721258093759498174490),(248,633902378470253115977607078050),(250,16108011625),(253,11806479192865621934111),(256,62642445476904501575201048702302568477),(257,1032478867289171909012273487901),(262,1387137825308483613),(265,117660026331222),(266,307041168638452088749129302044),(268,9445872508950931841197),(269,864791188107345973),(286,139103053660188),(287,869299743725289634),(288,869299742987010207),(289,1148524020670759074),(293,106113543618696),(297,1148548761762881695),(298,633902378470293655521213210786),(300,633902378027486230457500319903),(301,1013430326641557663),(305,139103321989303),(308,11806488200064071442464),(312,11437445230550093045801),(313,140754468872411),(314,287221736372624968617094840352),(315,1148557008301383839),(316,14093884489946423025695),(318,77380144655278989490118816),(321,67),(322,1153045214564843713),(323,126458267099270),(326,13221773446),(327,13355991174),(328,14161297542),(329,1859718),(331,255046176163273525740431646761),(332,1148557008704381135),(334,15302492357),(336,11806488200064943915055),(337,108210298305266000844955695),(339,1035947775090065607),(341,117661570228358),(342,126457663250566),(343,1153060606586691772),(344,15053020595190753755202),(346,13758644358),(347,572025879535616062),(348,963883583311110295),(349,13892862086),(351,7748506937589557275769059312255070),(352,14698168454),(353,8892344059559316627615),(354,123709890871459),(356,933444573054567718107344601165),(357,71939646596776408078729384),(358,31435797993673398306619428),(360,15302533317),(361,123709756727446),(362,15301640279),(363,1387164214124494889),(365,8449613206687204286623),(366,111225344855152482161532945),(367,77380587593326033643094178),(369,123709488152735),(370,1950114167545806889),(372,628941248031114869486241693846),(376,9445863475360914858144),(378,1153060607929049303),(379,1134986279256858705),(381,1040453574143000735),(389,139103322169540),(390,13208440776058035019846),(392,139652338999382),(394,9371954918370355814558),(398,314471832664470944517015724061),(399,139102583783488),(409,11437373174605322534943),(411,172881887584468717800025651669693069017118),(412,11437553318590417379350),(414,226507315118184),(415,1950122414352818229),(418,1010196854899879905402200621122),(433,77380587593330981445443746),(434,14093884496543895789647),(435,4685909879623765975069),(441,1335399),(456,139653412798569),(457,3984960646211910934569),(459,139103322169537),(462,572025879736934462),(469,111225787599526599590420497),(471,77380587593330983257620649),(474,111225344864159680946511889),(475,123152349528105),(476,35061247124809994245414944),(477,77380661420837475651690679),(483,767568465992630689449749397526),(489,108202919607636518030991401),(490,1013428127752904839),(492,1148557008301703387),(495,1013430327111729287),(497,77078319244940828349309135),(498,15436906601),(499,968382234062241943),(502,14094442994028134785086),(503,1148541614937571521),(508,1026938374059794518),(518,128108541542441),(522,122060220416134),(524,11363649248705133223965),(525,8560329705973257527431),(526,7121267466852751392918),(527,1387144422915153961),(530,11806208975238309601309),(531,38387674710156541732233248),(534,13429734148748914294828),(535,77380661434356521609183406),(540,8993447977),(543,1097825),(544,105565935607980),(545,1135037413527748780),(551,9445746397715266904224),(553,13503521126143398363182),(555,1044962119425319062),(556,139104395993248),(558,57178631626805),(559,1148540514956050484),(561,9408884439714383716527),(564,16980295732),(565,38388006850631808615440401),(566,14093884494344268242975),(570,15237582609869884022815),(572,14093884491595489198127),(573,130857387475107),(574,1153045214564933792),(576,314474553264218049226603929629),(579,14362632326),(580,1148550411634647238),(581,77380144857964065217847501),(583,15435898932),(585,77380661380308928101482672),(586,1153045214363574432),(587,8412679160296561352741),(590,309520675531379683284700364822),(596,96718677764131257546350633),(598,1139543212379906212),(603,8195039304452853096163089016373292),(607,38388006751547119590703133),(609,37363872916020383205422857533858124810202204454941),(615,117659086692438),(617,63477898215840277688793395428265082942),(618,77077913376038260135559344),(625,68725987057716),(627,123709487997087),(630,10957897461721020809254),(632,1143983578947231797),(633,120410952949910),(635,262474118076930293647676858374),(638,88517128732700),(640,1143983582973763637),(645,139104395993281),(646,17047404670),(647,5192928283521582204839591849230480),(649,9371914378823125229687),(650,1139543212245393577),(651,17046683745),(657,633902378470293660471095992482),(658,77380661308245834894655648),(659,87970997739655),(672,1071984270166614182),(673,1720444884831944766),(674,140753663172660),(675,9445768917363543564448),(676,1751958533056086060),(677,1823994134176776196),(678,17047142519),(679,1126024165750956215),(680,15385147571205036277813),(681,1040455223410835663),(682,3547445),(683,3547433),(684,1769972931565568044),(685,3547409),(687,3547423),(688,9408979020254294057170),(689,17047486590),(690,131953610006582),(691,1153054010859167904),(692,1153054010859290769),(693,118210252169382),(694,14429642804),(695,3547447),(696,118211594469428),(697,126941712344346214680379418),(698,93696437024583479422476329),(699,14352044320389790793794),(700,1819512527466643500),(701,1842030525603495980),(702,14499618272979467206722),(703,1148557009375576286),(705,57732812343430226041544736),(706,3121461),(707,77380587593328783898443828),(708,1085491219684401204),(709,127008022913159),(710,250083535267882063511752671273),(711,16107995241),(712,14942340130748496445506),(713,122060489285767),(714,14362787959),(715,1157565308946088000),(716,1724914395572043808),(719,35667591791666760805482528),(720,3547457),(721,1835095),(722,1753140),(723,35667148894162008299274269),(724,1022575349041176426090307477557),(725,38387674885799675508809745),(726,11275386920),(727,15034138720),(728,15301918820),(729,794676),(730,12885999680),(732,1835060),(733,16912531580),(734,3514721),(735,1148550411634647206),(736,17046749310),(737,38388006927193002549313553),(738,3416421),(739,140754468610253),(740,15435874391),(741,3383655),(742,38387674885799676314124319),(743,3481959),(745,35062685984358542472372253),(748,16107225200),(749,9445872508951536042172),(750,126457663250575),(751,3481969),(752,14362394710),(753,37782769200091396632346641),(754,12214911030),(755,15436136550),(756,15033483360),(759,42540184500305183747793791514673750033),(760,9445818456959444705440),(764,1097780),(765,9664774160),(766,314474553190408551085338230815),(767,93094040294261144156602421),(768,1097800),(779,9445872500153832145056),(783,1139534415682830529),(784,38387674885799675508817951),(789,1157564199972110388),(793,1753185),(794,35667591791666760671166496),(799,118209782030471),(807,206716105719909),(811,968382783818113174),(817,277331515939669825596911108140),(818,10604298270),(825,9445746390018014355616),(829,13134545706772720951337),(830,138542827675701),(831,15436415081),(833,131947905556497),(837,15301681193),(840,1153045214430617760),(842,122060220457095),(844,122060220211335),(846,210564396515432),(848,38388006927208945669283871),(850,314470321470415540720478142508),(852,14020088509751603486811),(853,262470492037476332793191841836),(855,1044935730676441223),(862,1139536065151516876),(866,15302197353),(868,105015844151461),(874,9371954918371362455710),(875,4686035992508094652447),(882,1148522920622260386),(887,111225344864159681416273961),(895,77380144655277889642840224),(912,11437553330685045284895),(914,4353954076130860785717),(916,9408663734191759048854),(917,1071983720276615337),(918,1008926177124515936),(919,1040453574143000726),(920,11275001896),(921,14899929247),(922,17047535735),(923,1080990362929848372),(925,292188912289551139880153907217),(926,1153054010859307153),(927,1153045214430625985),(929,1080989267109158966),(935,1139516821281816738),(943,1085473625552068770),(955,77380587633858430155210914),(960,77380661434355418943291554),(965,106113677393948),(969,1035947774888738918),(973,11806208974138932191261),(974,14093884498194169839678),(975,14093884498192558907423),(977,1148536116574019782),(978,3383607),(979,14093884498192760234015),(980,3416445),(981,139653278580841),(982,11437512784544503603222),(983,11437373172956055117855),(984,1153061709319864540),(985,17114521759),(986,3383679),(989,1148557009039884481),(990,1067421288924741684),(992,118211661512887),(993,1148557007965921468),(994,262472305979671133941301526556),(995,8191322755907496099974),(996,864759852227338293),(997,106113677393950),(998,675614717339238430),(999,1148557009375428796),(1001,72846304058985436283216034),(1004,933445177517486532621052477519),(1005,9445881521099398504638),(1006,8560329705974398263431),(1007,1148518521434792086),(1008,1148518522240098454),(1009,123709488251039),(1011,14093884498192558989367),(1014,2629943),(1015,8892393620049025802408),(1016,169328482099236),(1017,4259940559476217273453168278638742062718500924),(1018,8191223667919399600270),(1019,77380587552798587014054061),(1020,3088693),(1022,1153061709319626942),(1023,1441256895997812768),(1025,3416373),(1026,119860593524788),(1027,77380661164111952570761376),(1028,88517129011252),(1029,963858837386477632),(1031,16107503721),(1032,3449209),(1033,125354929627166),(1034,15301746793),(1037,11806425149670160670752),(1040,9445872500154973159629),(1042,140204712927420),(1044,9371806280889343991966),(1045,1144045712428294318),(1047,633902378470248625024779649216),(1048,38388006990271438369030204),(1049,309521886338902304169849667620),(1050,34155880939183128199897120),(1051,35061247115798946364391456),(1054,292173496529775496914805170198),(1055,13540387581146570522690),(1056,2271904730338006202848682145497134),(1057,1153061709319880926),(1058,79172421296209),(1060,11363716799950899028004),(1061,11437512784544503603238),(1062,11437553318590417379366),(1063,8707908163813707710632),(1065,14020097521899197399100),(1066,8855464076159572877366),(1067,35061247124809994111172640),(1068,633898146676441616215547707565),(1069,9445818464106941382829),(1070,314471832295536067992506245152),(1071,1148555905367113890),(1073,124807321936022),(1074,1071984270166999175),(1075,633901773896658352168423358624),(1076,8855148793948214386743),(1078,118211593625623),(1080,1387176312980340789),(1081,93696104744499372399837215),(1082,14020088513050473570349),(1084,8302025743298712887456),(1085,14093884498192089227295),(1086,125356540239926),(1087,9445818464106941358256),(1088,14093884496544566927454),(1089,1144019871287582878),(1090,1044962122512515238),(1093,14430027926),(1094,125908847050957),(1095,109413689344135),(1098,8781695141208258961583),(1099,11208491143),(1100,1135039062794535017),(1101,886403456061535570322036416582),(1102,9445746393866908729503),(1103,14429905059),(1104,9445818456958974943392),(1105,8389140541),(1106,118211594469559),(1107,9408978994411810865312),(1108,1085469776657326242),(1109,14093884498193834369118),(1110,1153060608667295932),(1111,981897982156013608),(1112,15435898921),(1113,572025879132880958),(1114,1153061708313157822),(1115,100616052662408),(1116,1085494519158849702),(1117,1153027618216861757),(1119,314474553264303628067703414878),(1120,1148541614467727510),(1123,118209782366374),(1125,115457101795695841719599151),(1126,16912982191),(1127,9445818456959444811983),(1128,1153061708312854707),(1130,14093884498194169970750),(1131,14093884498192089202719),(1132,16106987561),(1133,131406002446473),(1134,819741998432395327),(1135,1867893),(1136,633901773896658357116427010258),(1138,15301681204),(1139,138553766936681),(1140,108202698242201285109932073),(1142,981897982156210240),(1143,130306893562061),(1145,886403455877045606638934573126),(1146,126458737123534),(1147,93091568245876895357747245),(1148,309519165997544756919495245870),(1150,1711506404651393084),(1151,14020097521898996146236),(1152,14093884496544902029359),(1155,103910828597301),(1156,1720514703551979614),(1158,945882908765622199109221318703),(1160,13221798022),(1161,118207567093831),(1162,118203875909655),(1163,15906668741),(1164,11806208975238779346961),(1166,981902380337037398),(1168,77380661366798129219485894),(1169,14093884496544365264951),(1170,1004420922859913246),(1171,76775645027646455489609894),(1172,1040449725516660871),(1175,14093884498194169970782),(1176,1153061709319905485),(1178,140202431144134),(1179,14020088513050138124341),(1180,13355991191),(1182,138549136646268),(1186,9445872513900143747292),(1188,122060220809399),(1189,119860593524808),(1190,9335178533710396661980),(1192,1035946125889290374),(1193,14093884491596093440062),(1194,118208238518407),(1195,117661570228367),(1196,11437661439067005837365),(1197,1085497268072390820),(1198,14765711556),(1200,3088695),(1201,119860593524933),(1202,9445881521099398504670),(1203,1013431976714305617),(1204,122060220784775),(1205,824256599484973119),(1206,1139534415615606836),(1207,9445881514501254799550),(1208,9445881516150522241214),(1209,123709488226439),(1210,228706338373736),(1211,77380661420846272550281435),(1212,9408915964910768808070),(1213,122060489285782),(1214,10671546422),(1215,118211594543254),(1216,628941248031101358687359582358),(1217,14899929271),(1218,15101255839),(1219,14899929286),(1220,122060220809351),(1221,139103322128580),(1222,14899929223),(1223,109413689344162),(1224,139104396091589),(1225,4353900011494520037405),(1226,1387177408733814834),(1227,1387177408733831221),(1228,1044931881915957383),(1229,11363716802699543855133),(1231,8892375584755768672391),(1232,138003609215111),(1236,1148557009375502556),(1237,1148524020133838998),(1238,140202833797270),(1239,140202833797303),(1240,116011228913814),(1242,1148557009039925468),(1243,140204713017569),(1245,309520677413136735485586300957),(1246,12282159176),(1247,1153060607928950977),(1248,115457101755155197461012511),(1250,9408979014204631015586),(1251,968374535937245319),(1252,51177630859696522518938014278855401478),(1253,71946818293835833033059999595735785478),(1254,170981977915496),(1258,169328817659957),(1261,1693422187287814185),(1262,1153045212618539184),(1263,1130507972356915350),(1268,77380144857966263838302384),(1270,11806488200064943783967),(1272,1387172460931538997),(1273,125908712800453),(1274,139103053660212),(1278,17046683735),(1279,12214526006),(1280,1139533865859792992),(1284,12885614656),(1287,125357211328576),(1288,126456722956352),(1289,9335137996365947740329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8436d837d01e9 0xd3426384c90dba 0x12e434085e30c6a 0x3d631c80a51146) (w 0x5ec07a85c30dd5 0x15142f786b70da6 0x5b60b6880481eb 0x6fe4f98433037d)) (q (w 0xeb435b87dd0bf1 0xf8436c848f0806 0xf7c2fc448f91ca 0x5b6187855302da) (w 0x15162fc82a90ae1 0x1b4a0b6c16d0b71 0x1b7431c85890416 0x108427c81c309c6))) (q (q (w 0xec43de84dd0972 0x131c24780d708de 0x1ef425c816d0dc2 0xc8a271c46f0762) (w 0xcb436e457188be 0xac30e83030b13 0x33409684ed0222 0x1b441e1884f01d6)) (q (w 0xc9c4c18185053e 0x5b437084c7091e 0x15c437584e30d6e 0x1b64187829b0ada) (w 0x6161ba85b8825b 0xab2096c9f3025a 0xc0e22f89350b26 0xc3c096856d12fd)))) (q (q (q (w 0x138e06b81c2825b 0x1872276c9690bf1 0x47c0d5848501ea 0x11bc1d887bd077e) (w 0x69c25c86e881eb 0x1ec0f9865d0a0a 0x1b4c18b86390682 0x1a040bd81a91152)) (q (w 0x47e05f858880f7 0x18e430e820b1231 0x1ec246853f008e 0xc3c01889a10042) (w 0xd8419382b7088a 0x123c37586e91166 0x89c3f383610f8e 0x13d413089f30d02))) (q (q (w 0x17ac3da85f70b42 0x131c24784b909b2 0x15c4375816d0dc2 0x4b4187829b0ada) (w 0x45408c86ae80f7 0x4661878657050e 0x1b6403d811f0dd1 0x4b42b681190da2)) (q (w 0x1a544cc407b82da 0x1e7c32e411f8f8e 0x1ed408f83610712 0x1ba425c84d90bd6) (w 0x1ec36981a91426 0x1b84263848f0d02 0xc3c14d85710dd6 0x15b408c86d113e6))))) (q (q (q (q (w 0x162203dc16d025a 0xc407a411986ea 0x1ec08c87c70d2a 0x1b64247868113e6) (w 0x162203dc12d0ada 0x1b6403d84ed06f6 0x122401382aa80f7 0x12e445185d281eb)) (q (w 0x47e11389228233 0x134a096c18f0b55 0x7ce22385cb0f6a 0xaae25c84c51061) (w 0x161a18bc69d12a5 0xd0637484690156 0xd8a1dfc45f12c9 0x27143fe43638a6e))) (q (q (w 0x1216296852288bf 0xf3222fc52d08bd 0xacc18a4489853e 0x116c1c5857e862b) (w 0x626202818889a7 0x26421b80c30a0d 0x161c32e86d3100a 0xd041cb896d05ea)) (q (w 0xfec2d986dd0c56 0x237c23486df0db2 0x24c2061c46f09ea 0x30c37583418a52) (w 0x20141df8302886f 0x14a42748469086e 0xd2061c0c30dd6 0x8e4459403582aa)))) (q (q (q (w 0xc9400e85f88607 0x20221dfc56d061e 0x23042dc4437865a 0x27ca234c56d061e) (w 0x27d446f8319030a 0x61618784b90dd2 0x1cdc35b840b00f5 0x123c1e883cd01d6)) (q (w 0x5b4370849b098a 0x25342c4407b91be 0x12e437486d911be 0x8e43fa865c87a3) (w 0x73c28886d3043e 0x183c1e886e70e6e 0x1ec2e585cf0bd6 0xc9c368829f0042))) (q (q (w 0x17e427581851306 0xc3c4fa831913e6 0x11a437584c50ada 0x1b8425c86e90932) (w 0x25fa010c8df02da 0x862b68021061e 0x1ee1af888d0185 0x18ac1ad89450185)) (q (w 0x13ac2d986dd08de 0x1ee187807b100a 0xefc03a84370db1 0xd3415540c38ada) (w 0x30c24786390416 0xc3c4bf807b0dd2 0x5b623486eb0ada 0x18e4451809d0b99)))))) (q (q (q (q (q (w 0x5b436e87e30cba 0x25fc03d86e90186 0x1bac247856d061e 0x270203dc02108d2) (w 0xcf43da81f31226 0x151432e86e1045a 0x30c2d986dd130a 0x1314010807b0dce)) (q (w 0x15b418784690dd6 0x14ec2b34021891e 0x30e25c813680f7 0xc4209bc05f0495) (w 0xf43a9416d8992 0x8a41108548830b 0x5d60ba85d8839f 0x1ab2125c2a90835))) (q (q (w 0xd7c28243118196 0xefe4f983c0867b 0x1d8c1e8c32b0ea5 0xa2414585a88837) (w 0x114c2eb857d0ab2 0x57c23982cf0286 0x24dc47e82e10662 0x144413284d910a6)) (q (w 0x16742f686050a86 0x160440185550f6a 0x137425c84f5098a 0xcc44204289840e) (w 0x14440af847105c2 0x168426282650a86 0x23f42f587b50bee 0x137449b82cf09ea)))) (q (q (q (w 0x1ea425c820710a6 0xd64457415f8bda 0x704364428b86a6 0x62e0c5814a886f) (w 0x8e426c896103a5 0x20fa0e9c4cb0972 0xaac27c87f3059e 0xcc426e84c50972)) (q (w 0x17dc2d084dd09f6 0x17ac3da85ed0f52 0xb8425c84c509b2 0xfba229c2b71166) (w 0xcb434d837d058a 0x115423d82a50d26 0x32c35683730d46 0x32e1218005090e))) (q (q (w 0x824132814309f1 0x8261ad8a008287 0xf62109c0650425 0x2b401f424386ee) (w 0xa9627783ba807f 0xf7a022c4d10089 0x2a445b42c58626 0xb7e29b82de8627)) (q (w 0x67a0f8c52903e1 0x1844e3419f8982 0xf66289816c8777 0x7ca0eac4c703a9) (w 0x19c04941f3899a 0x24e1fb820080cf 0x1bea027c4d7009d 0x4d2100c6f307e2))))) (q (q (q (q (w 0x13bc4bb41358822 0x5ac1ed43df8a5e 0x252a0b5c4ab10be 0x192a234c79307e2) (w 0x70a238c64307e2 0x12e447c84c306a2 0x15dc2db82b109ba 0xa4445285e486a3)) (q (w 0xcc427d4473851e 0x18c2f4447b89be 0x3c00582cc890f 0x3ac0b288490222) (w 0x2e06983a90372 0x252a007c37d1311 0x22b2166c35306b2 0x113c44e448f8a6a))) (q (q (w 0x1b40f3444f86fe 0xd7c1ab84688933 0x14dc24682e7075e 0xf941f0843100fe) (w 0x1fe0fa867f0352 0x6e40eb88bb0391 0xde61bc847c85cf 0x1d4a1d7c4af0fc1)) (q (w 0x6a413f4469865a 0x143c17881b288fb 0x92413f827b029a 0xbc629884928367) (w 0x16920a5c18f0295 0x39c1e740218042 0x217c2a740e78892 0x14c423e4449827a)))) (q (q (q (w 0x894050873a8927 0xbb42ee449b8996 0x12be1c085f085db 0x275203ec37700f9) (w 0x101416544c38422 0xfba165c455075a 0xe0448e43ef86ee 0xbf448e44df86ee)) (q (w 0x159c1d083a306a6 0xb141ea800689db 0xf5629a8820858b 0x1c3a277c03d0e89) (w 0x1bb438e870d135e 0x132c26284c9065a 0x5d2283c3ff09b2 0x226c440450f9252))) (q (q (w 0x1c4c49482b48a27 0x17ac2e587b50a26 0x131401084bd0a0e 0xd8414f871d11da) (w 0xc944d682d312fe 0xffc34480651306 0x1c3c195870d061e 0xb141604523865a)) (q (w 0x24a2294c68911da 0x14a415a853f80c6 0x14a618786890aa6 0x141415f83611341) (w 0x262c22387b505b2 0x141c38d871d0bd6 0x12f40fb8211001e 0x8422e863d056a))))))) (q (q (q (q (q (q (w 0x132c187868906b2 0x14a438985230dda 0xcb4387832b0e1a 0xb140ba450587fe) (w 0xcac386846f061e 0xb16282832d0e1e 0x1172282c4bd0041 0xa8c0b445078422)) (q (w 0x8dc0b0845101da 0x5861c3897a81db 0x30a0b4c06d02e9 0x12f410880d781ae) (w 0x1324263875a8547 0x6c00c81e48a47 0xdc0bf80428037 0x180401886bf1392))) (q (q (w 0x12c02980750052 0x188c179809b0072 0x15542ad8569074a 0x18441a1834f0abe) (w 0x1d541b7879d0bfa 0x91c124813f0cce 0x1d3438f821f047e 0x132413187530972)) (q (w 0x1bfc0fb86430042 0x1072014c53b0d26 0x98c37f88cd137a 0x14ec13f81a50d26) (w 0x1d443a280b50052 0x159c24a894a8053 0x14ec01480b51142 0x51c0e240298ea2)))) (q (q (q (w 0x8cc11d86aa806f 0x14e01e87568087 0x24a204dc03d0eb1 0x25a011c2a90046) (w 0x129449b4147804a 0x200c0e2417f8392 0x5a428741a581a6 0x10761b386428553)) (q (w 0x1912294c2050c89 0x115445a45458422 0x110e0ab84428a9f 0x25ba2a9c06302e9) (w 0x6e409d455988c2 0x5f42c6842c8277 0x164442085d5024e 0x144419882cf05c2))) (q (q (w 0x214c47e89370fce 0x137409d86050c22 0x6e40e8806909a2 0x1cba034c4c1040e) (w 0x6e417241278aa6 0x13d4113806885c3 0xc3c29f817480d3 0xcc6003817485cb)) (q (w 0x23e22a9c6830c59 0xd7c198455b8896 0x564493456d86ae 0x38e1e480e309ee) (w 0xcc224ec2250939 0xe941d0830106ee 0x23dc27c40b7816e 0xc6227bc4c1041e))))) (q (q (q (q (w 0x27cc4ae457193e6 0x1e8c17588428aef 0xcb435f457d8716 0xe941c0828a8aff) (w 0xddc1d045878746 0x161c17e828b115e 0x624362428b8ace 0x141426c43778cfe)) (q (w 0x16b22c3c4d10cfe 0x8e36283ad0046 0x8425e84d907c2 0x8c33f4589861e) (w 0x16b2011c30f07c2 0x15bc0eb804b1252 0x8e401085f70372 0x7443f1865b0b12))) (q (q (w 0x161a2c4c4cb061e 0x8440e488030bda 0x6e400786370d9e 0xc3c35b85ad0982) (w 0xf5617f83d4801f 0x23d22a8c4c10aa1 0x1e3215ec2bd070e 0x14dc10c4587807a)) (q (w 0x163602082ba8433 0x189405285a70041 0x163448e43018602 0x131419786450602) (w 0xd841ad839f0d2e 0x11643b0818d0802 0xda41b586690156 0x82180c3690e1a)))) (q (q (q (w 0xe7e3b186450422 0x163626c84030e89 0xe7c23d86031022 0xda426287630972) (w 0xd6c30f8300873f 0x1d12180c361073e 0x15424e439f87fe 0xb2e165875a80ab)) (q (w 0x10e1b8836b0085 0x177c2f587b503b9 0x8d42bc41dd8be6 0x152c2ae8059045e) (w 0x1f4c3ac40038006 0x100c1fd875b0d82 0x1d202cc69707e2 0xb3c01c804b099e))) (q (q (w 0x1ea431280c309f6 0x184430580490abe 0x8fc3ce813f02aa 0xb0c23e8669043e) (w 0x191425c87230eba 0x1a5c37f81f706c2 0x137c3b284dd02da 0x2d403d853b09da)) (q (w 0x1a9201cc2630ec6 0x1fbc015875b0226 0xd1c1a781e90c4a 0x1d64497875f035a) (w 0x6943da827f09f6 0x108410f85570f52 0x22cc2fb85ed0bd6 0xe436084d90546)))))) (q (q (q (q (q (w 0x7dc0b6876509ba 0x1bfc322836109be 0x1a5c05a807b09da 0x1d8c25c853b0e46) (w 0x1d84014805904c6 0x14cc29240398042 0xaea024c3810492 0x1a5c10981e5112e)) (q (w 0xd0c2a284fa80b3 0x1d6404986448187 0x1c8c3ae872b0127 0x111426282630ec6) (w 0x44e01c84470eb6 0x1c8c47c82a30c89 0x556226844b098a 0x5540d6c1ff13e1))) (q (q (w 0x136401085f70aaa 0x1d8c01c84b9098a 0x26c20aac75704c6 0x1644f983190426) (w 0xcbc180879d043e 0x202c01080c302aa 0x17b43d484dd04c2 0x44c36085eb0f6a)) (q (w 0x1d8c25c84c509b2 0x1d74049875704c6 0x131426c80390e46 0x1d5c13187630972) (w 0x7ac480814080b3 0x35c3ec84770d52 0x17cc2ef85ed0f52 0x17ac3da892f056e)))) (q (q (q (w 0x12e426284d90592 0x8ec1a8409389ba 0x1782061c1390466 0x1741898097002e) (w 0xdac1b880c2802f 0xd8400b86690187 0xadc49782c9043e 0x17ac3d487b500b2)) (q (w 0x137426284d90bda 0x98440587230eba 0x98c3b184b90072 0x23c0d940178eae) (w 0xcc41ac80b70426 0x9ec13f82a5029a 0x12612485330092 0x133c3608401002d))) (q (q (w 0x1243b2821300ea 0x1d5c34b803908de 0x8200bc2611016 0x117437a403988ba) (w 0x841cc80170093 0x185c348833080b3 0x12f418e408f8a72 0x41e24f8106816f)) (q (w 0x130440187a902fd 0x117410886308227 0x15442f641418d42 0xd1c19b414d89b2) (w 0x55615582b71166 0x82c0aa834f0555 0x123c4c8830a82ab 0x1d8c099870282ff))))) (q (q (q (q (w 0xc7a0d9c7710cee 0x7a613186610266 0xbd434882af12c5 0xd6c057874f0a72) (w 0x197c34286ed0616 0x1a720f4c1e90dea 0xb643b782bf07fe 0x1cb41b082df0632)) (q (w 0x25fc27983230412 0x12f4187874f098a 0x1a6c3a3806b0042 0x1d5c387866b0dee) (w 0xcac035c1b303d2 0x59c035803d0ea6 0x564115823b046e 0x25fc16989f280d7))) (q (q (w 0x7620acc30f0616 0x1632028c0e900a2 0x3a636084bd0996 0x13ec49b82cf0859) (w 0x1d5a0b3c2070982 0xcb440541b38c66 0x7a61ff805883b3 0x7ae3cd87ed10e5)) (q (w 0x15ca105c803132d 0x125a109c1ff09c2 0x1dc10940bd817a 0x3444e280790ec6) (w 0x1eb402687f1092e 0x20442b785551096 0x1d7436080e90bee 0x87c26587230d2e)))) (q (q (q (w 0x93c33480cb027e 0x14cc3ab40778372 0x36c3ac40798c66 0x11741f083f7024a) (w 0x1d8c29882110ec2 0x229c403819d099e 0xb2c3b040e98d2e 0x1b0420083f307f2)) (q (w 0x1d8c05e81ca827f 0x11742fb82110aaa 0x1914074813f09b2 0x74401084bd0372) (w 0x2f612680cb0996 0x1de01080770c89 0x117426783e10249 0x84136815100ee))) (q (q (w 0x1de06580bd03ee 0x2f60fb80590365 0x1dc05e807904f5 0x124c3b0839f0eca) (w 0x191203cc76500ee 0x17dc2aa80bd8986 0x132c03c86c113b6 0x7dc09f845c81d3)) (q (w 0x14c413f827b0336 0x9ea09fc07703a2 0x3a43b1852d120e 0x1dc09f87610802) (w 0x8403c86c10eca 0x1e602583c680ef 0x1d1200bc633002d 0x5c38640e983b2)))))))) (q (q (q (q (q (q (q (w 0x1bd42848076827f 0x3a609f870d01d2 0x7240de84a701cd 0x17ac2aa85cb041a) (w 0x1dac4ed82110bee 0x1b0c3b4876f0c8e 0x14a073c771097a 0x1b94290405386b6)) (q (w 0x13a428d82548337 0x22842b388ae8397 0xddc0df88ae841b 0x26b2109c67f0d8a) (w 0x1b3c297828b00de 0x14ec1ba820c845f 0x1ae435d8983016a 0x836459879f045a))) (q (q (w 0xe5c04c80b70d75 0x3a11ac02108b2 0xd844a486b90b12 0x1ed411a86cd041a) (w 0x8bc26284d90bd6 0x3e282830f0c6e 0xc3c00787e30cb5 0x16b434c8954801f)) (q (w 0x16244a986c6841b 0xd841be86cf0472 0x13642f587b5041a 0x261432d85050996) (w 0x16b2106c00f0d96 0x1ed428986c70b16 0x131426c85eb0b96 0xdf444586cf053e)))) (q (q (q (w 0x1ae44c1806506c2 0x3c3658505041a 0x1ae44d786ce841b 0x1aec0c7849b034e) (w 0x2cc05a86370c36 0x141400786cb041a 0xb4a007c9850cb6 0x203c011821300ca)) (q (w 0x14bc4b8400f801e 0x3c39886c08047 0x3c2bf86c2801f 0x69e25e899a801f) (w 0x1662106c0ab0745 0x3ba109c87b045a 0x7e44f840138026 0x7e6115847881df))) (q (q (w 0x8be1b583710561 0x8d61e089110785 0x4642580110f59 0x23a11bc539137d) (w 0x2d429c850309d6 0xb2047c35b0a16 0xc1c01a83310332 0x85c3a783a50b8e)) (q (w 0xc4405a835b011e 0xb629c82370a16 0x116201ac43d0661 0x14a418f408f8156) (w 0x66601680210656 0x6643ac83fb0071 0x66640181c88073 0xed201cc32b0071))))) (q (q (q (q (w 0x11842174217888e 0x8de3c086e508ce 0x57a126c4b91375 0x25e41ee424f844e) (w 0xbe416e425587b6 0x6ce01681b284c7 0x19a2136c5050b99 0x1d14201826d011e)) (q (w 0x26a42ed876503ee 0x9b629a835b0132 0x1f3c1a081f11239 0x14d41ad869700fa) (w 0x1bd401c874480fb 0x2fc136800e83e3 0x2fe22c802d0e1a 0x2643b280b70c89))) (q (q (w 0x116403e80210cd2 0x1bd43ac83fb011e 0x1f63a280bf0072 0x1bd2136c20510b9) (w 0x74445428b80ee 0x496092800e854b 0x1bca157c3730d45 0x21142a942b1865a)) (q (w 0x2c60588526856f 0x13fa018c031001d 0xeec14342bf91c2 0x1bdc14b87668587) (w 0xb2e15886f6852f 0x11cc03181151356 0x10d424842dd855e 0xc06196864285f3)))) (q (q (q (w 0x46a183c4690902 0x7d418380e701b6 0x9bc3bb882b05f2 0x79410f823f048a) (w 0xa0c1ec82cb039a 0x2d400682af0042 0xcec18c829d00ea 0xc541ca86d5060a)) (q (w 0x454445897f06c2 0x2c416e85631312 0x11cc0318075016a 0x11ca073c137055e) (w 0x39a0e6c5e5113e 0x145a073c1cd0a7e 0x8fe23481418282 0x11a422e82110601))) (q (q (w 0x48400742458042 0x19fc4cf81f48243 0x141c3b8426f87c2 0xbe6196874a85bb) (w 0xadc1cd43058ed2 0x1a94007834b0a2a 0x8e413c82710346 0x68e02280210506)) (q (w 0x85213cc32d0ccd 0x98407680450346 0x9e428b80210372 0x16f43f88909028a) (w 0x15bc2aa85cb0f6a 0x17dc2f585f50be6 0x12f4265845d09b2 0x50414e82f90042)))))) (q (q (q (q (q (w 0x8429f8315047e 0x1eec122404586c2 0x5841c5800705b2 0x39c09b826f008a) (w 0x2d404c80b10a7e 0x262418c806300ea 0xb740104045822a 0x1da43a383f10f16)) (q (w 0x14fc0318075016a 0x82447787b081db 0x5841c585970e5a 0x14dc13989808283) (w 0x1dcc11c83170ede 0x1f2c1f880ed0282 0x4dc13087690e8e 0x18c03a80b50a7e))) (q (q (w 0xd8401084bd0996 0x1d405a82e881db 0x190a09bc063026e 0xcb417b81458422) (w 0x13642fa85bd0736 0xd7c25e84cb08ba 0xe2c08a800704de 0x1141a18335026e)) (q (w 0x2c429f836101da 0x39c03180750132 0x17a2022c9890042 0x3b618780b18a7e) (w 0x1d1c076832b0ead 0x14843ff887e826f 0xe341c4872c8347 0x1ae03588ca842b)))) (q (q (q (w 0x28e05380a30c61 0x1bd211fc03d0c89 0xde40974245807a 0x9be1a980b507de) (w 0xf6c339847f12b5 0xabc29d80b51172 0x244414981750182 0xaba13cc28d018e)) (q (w 0xa3413c82b7880a 0x14ec39f427982ea 0xa34060835902ea 0x9e613c82d1053a) (w 0x9e4146c43f0bd1 0x9e4185828c84f3 0xf42f0428d8b76 0x137a146c5bb051a))) (q (q (w 0xdfc10a42d186fa 0xba62688574842b 0x1eb209ac4170269 0xacc0df42f78996) (w 0xace2748484837f 0x42093c311024d 0x104433140118996 0x19e056806685f3)) (q (w 0xa8a056c4c509c5 0x131406b42a3898a 0x2de04e80b681af 0x44a183c44d0ab5) (w 0xfa40054113840e 0xc4626e890c8017 0x152189c4cd0a25 0x131418b405589ae))))) (q (q (q (q (w 0xe1418002862f 0x3a0cec19d001d 0x6a400741a18342 0xc76205800e8353) (w 0x3a197c407001d 0x6ac00743318812 0x65e0cb800e8357 0x3a0cac195001d)) (q (w 0xbc00740338066 0x3ce079800e805f 0x3a07dc0fb001d 0x36c00740f981f2) (w 0x3de07b800e81b7 0x3a08ec11d001d 0x48c007411b8236 0x4060848100801f))) (q (q (w 0x372082c1090209 0x42420740dd8212 0xb440e985c08213 0xa3419284150096) (w 0xc6c15a8291051e 0x5d420282868247 0xb8c091866483a7 0xf84147832d0bd2)) (q (w 0x74c2f280eb0c02 0x5d418e84050bce 0xc6c16883208247 0xf140a980dc83a7) (w 0x9e414981538782 0x16140e143218246 0xd0c2e080cd0fe2 0xc640e983c50842)))) (q (q (q (w 0xcb42f48473077e 0xad4148828f051a 0x48c01082bb0582 0x48e300829304f2) (w 0x123412f851d0829 0xa04466844303de 0x6a429d80b504fe 0x5d400481190b6a)) (q (w 0xfec15a828d09ea 0x199409185b10c02 0x11cc0e8828f05c6 0x70e18e83c48247) (w 0x16d401082070c69 0x5d4146817b0352 0x1cc09241d38996 0xabc198811c80e7))) (q (q (w 0x1782063c0c5018e 0xcb419585e90246 0x49646881de8247 0xa0413f81ef0439) (w 0x48a12fc0b50a76 0xc740e18601018a 0x316149827902ea 0x30606081a9018d)) (q (w 0x74c26484730bc1 0x16d42fd80a50c6a 0x12e40bd81a90356 0x84406285b107f6) (w 0x5d406086010012 0x46433240c7851a 0xa3c146847305c6 0x46419585e08233))))))) (q (q (q (q (q (q (w 0x2406285b107f6 0x304300832d0bd2 0xb444c340c582ea 0x11cc17181d1025e) (w 0x97c13f832b0bc2 0x3142da80b50a76 0x180419685e9018e 0x5d4060828f056a)) (q (w 0x22060c28d09ea 0x13642f681a50422 0x132c060828d0972 0x54a004c5e1039a) (w 0x242d88321056e 0x304149827902ea 0x2606084390bc2 0x22060c87109f1))) (q (q (w 0x5c408040098192 0x260048020818b 0x4f2063c43512b5 0x22064c1a1032e) (w 0x3dc09241018062 0x48e00380088233 0xf04219839f0ec1 0xf8414d83190962)) (q (w 0x4961ac829b12ba 0x4be3b180d70ec9 0x199a0b8c6d707a1 0x65e0b881758656) (w 0x1d143b0821103d1 0x70e29c853b0ec6 0x840e1819713f9 0x14320e1c5330a72)))) (q (q (q (w 0x65c32241cd8a66 0x14e401081c3039a 0x70e1a388f8832f 0x65e0cb89ff0de9) (w 0x2200dc01b0011 0x73603a806180c2 0xcac321401b8036 0x235c10f801a83a7)) (q (w 0x236c00741e9816a 0x163c442816f112a 0x3f607e83e111b2 0x163c07e83ad124d) (w 0x4040e640fd87c2 0x7a60f4870a82df 0x22cc2f5822d0f6a 0xdbc26288d913b6))) (q (q (w 0xf43a981710de6 0x21ec0f4427988de 0x13620f4c03d0ea6 0x7a4306881101fa) (w 0x1bcc2d1827901f2 0xcac333803d02e2 0x11bc2628509097a 0x1d4a07ec5c90636)) (q (w 0x12f4195803d117e 0x3f40b183eb098a 0xc0c1b0812681fb 0x8e41ce874b08de) (w 0x1114432800882c7 0x7220b8c3ad07c2 0x4427b80e303fe 0x15bc2aa87a91096))))) (q (q (q (q (w 0x5c446a86110c16 0xf8446c858f075a 0x8e41ce874b02c6 0x131428484bd0372) (w 0x1d4c26e874d08de 0x11bc0b481e48023 0xeb449383db02ee 0xf8446c858f01f2)) (q (w 0x44379846f0a12 0x14fc1eb823481c7 0x87c3e0856b064a 0x2ea0b1c065075a) (w 0xc1c2c883090376 0x112c1b0836b0646 0x1940b188d51166 0x35c3a484210852))) (q (q (w 0x1ea43a6871f11fe 0x13642f587b50bda 0x38c0a284c5097a 0x4600886f30ea6) (w 0x22ac1b5837111f1 0x24c11d82330f6a 0x1364223839d0bd6 0x12f400881f50e96)) (q (w 0x1d3438f846f098a 0x4544a840118ea6 0x24e03281e50f82 0x22008c0110e89) (w 0x38e18780bb8a7e 0x220a2c22d02bd 0x1c406141638b16 0xe7445582c90472)))) (q (q (q (w 0x1ed42f687a9088e 0x137426284d90bd6 0x5a6108864a8187 0xb0c37d81b9132a) (w 0x1da40a282c5016a 0x1554141832d0186 0x12f41ff84d90bee 0x12241934171898a)) (q (w 0x144402583610946 0x15bc11c82f7062e 0x17ac3da85cb0bee 0x111c26284bd09b2) (w 0xd8414f831282ef 0x1c0c03289831116 0x1ed40b8878502ee 0x12f426c85eb0b96))) (q (q (w 0x5c600883ff098a 0x7920f4c0310089 0x5c2036c0f700da 0x1620b8c0fd01c6) (w 0x51438680598a8a 0x1d8c3ab84d90186 0xcb41ff828302e2 0x3f426284bd0022)) (q (w 0xb1405b86448023 0x18cc3ab83ff005a 0x30e00880fd0e8a 0x7d405b83170c95) (w 0xc3c4c183610552 0x516116846f097a 0x1c2a0b8c03300e9 0x2dc31d4235858a)))))) (q (q (q (q (q (w 0x51623781450aca 0x12c325830f0a1d 0x5dc2fb856f05ee 0x131425e80b709b2) (w 0x8ee11a822d08de 0x81441e804b02b1 0x163c1ff87470c86 0x6e423784c50476)) (q (w 0x440618235028a 0x39c31f85e8828b 0x8ee18783970dee 0x5dc058c0b10ed1) (w 0xffc1cb830f0476 0x440a283970e8e 0x2ec3a541458186 0x10fa0bbc30f02ee))) (q (q (w 0xcb437980e70c7e 0x2ec03f40e7861e 0xd9c38580e702ee 0x514196830f0c86) (w 0x22008c0c30022 0x6944ba405b80b6 0x1fe1fe84bb040e 0x174a05dc2250771)) (q (w 0x121c0a040c3897a 0x1c3c187869b0566 0x23a41d3815281cf 0x16044bf85cb13e6) (w 0x39c3b884c3090e 0x1ecc15e866b0186 0x191c2d18757061e 0x7441fa82970792)))) (q (q (q (w 0xa7c243888a81cf 0x39e2d1875701ce 0x1dc424c821f0499 0xc640a9835f0966) (w 0x506396830f13e6 0x6943b7859d1035 0x1d9c03f87710682 0x26ac387809d0282)) (q (w 0xa1c4bf81150e5a 0x191c07386f700ca 0xfd43d9866b061e 0x168c3ab82bd098e) (w 0x15f410440e78792 0x1dc438785970f86 0xc3c0fb8211040a 0x45407380b0822b))) (q (q (w 0x191c2d18757061e 0xec420640e78e8e 0x51625e814c8283 0x25fc4f983190686) (w 0x5043b382bd090e 0x39c1f08769098e 0x1dc43238115061e 0x134c084414181da)) (q (w 0x5844f9840c8213 0x4241048319090e 0x39c187814101da 0x16ba073c0210b5e) (w 0x160a076c66b0f66 0x263c03684bd022a 0x19444585e90042 0x30a084c6470d36))))) (q (q (q (q (w 0x14fc08a876907e2 0x1bdc18785e90042 0x168c3ab809d0212 0x191c07680e70e8e) (w 0xc3c02285e88187 0x30e061870f0b5e 0x30c018848712a1 0x16bc0738137061e)) (q (w 0x1dcc008866a8187 0x1bda008c0210186 0xd7c32383bb05ba 0x8544f983190bd2) (w 0xc3c0108389071a 0x42073c70f0152 0xc43e640ed8e66 0xa7c18680b08063))) (q (q (w 0x193c2f585cb064a 0xc3c0618773098a 0x3b4073876700be 0x1dbc3a383ff0022) (w 0xc3c31f80448023 0x3b638785e9008b 0x4440a4802b0001 0x2c087839302ca)) (q (w 0x25a000c0eb01a6 0x39c005c32705da 0x87c11880010ece 0x1dcc3b582e904e2) (w 0x4423784bd0186 0x18c01080ed0dee 0x17a429f876907e2 0x1f2c3358747061e)))) (q (q (q (w 0x12f401889cd0e1e 0x840618773098a 0x14fc3b483f100c6 0x63a3830f0bd2) (w 0x26341ca82ef13d1 0x7a2008c43106c6 0x2734138402b861e 0xfc400082390056)) (q (w 0xc3c2f4853f0ed2 0x1dcc26284bd0e8e 0x8407686f70186 0x322000c5af0e1e) (w 0x39e463800f0382 0x191a076c0b70c8d 0x1dcc4c1836104da 0x12f404c80010186))) (q (q (w 0x19ac116802100ea 0x42606187730002 0xd840db898f064d 0x43e25e885d10ae) (w 0x43c10f806d0bd1 0x1d404c84fd040a 0x30c3b9869b0042 0x17a2087c0850002)) (q (w 0x1c9c088c9c9001a 0x410284bd0ed6 0x17b41db84d8822b 0x8ac08a81379006) (w 0x40618773098a 0x4da08ac10f097a 0x12f40618773098a 0x69c0788190826f))))))))) (q (q (q (q (q (q (q (q (w 0x30c3b98115026e 0x191c0008109021e 0xedc06a40f18042 0x131418a810f0042) (w 0x3564c180c30ee6 0x8b401084250c8d 0x260c06a82150cd6 0x166c06187730002)) (q (w 0x19407887b50bd6 0xfc405840d58b5e 0x3b43a385af061e 0x19ac06187730002) (w 0x69c32340b18042 0x1364078c5f70aaa 0x131401084bd0372 0x30c3b980d50dee))) (q (q (w 0x6fc10a41098002 0x1dbc3b482fb09e6 0x2c408483ff07e2 0x2c62d7869b0e8e) (w 0x1ed44a9891303e5 0x16bc24380b08213 0x202087c1b50163 0x3c43274081809a)) (q (w 0x2c43b384c5021e 0x6e406187730002 0x601080d50dee 0xa92058c30f12a1) (w 0x16bc00085e90032 0x78c21b800e8003 0x3cc09e401983ca 0x1ca437281c103ca)))) (q (q (q (w 0x3e4198800e81ab 0x3e41978884801f 0x6600c812081e3 0x3ce115845111a9) (w 0x382066c0cd0235 0xd43d8410f82a2 0x117c159856d070e 0xd741aa8122806b)) (q (w 0x4de1bd88ce822b 0x122a06ec7f701b9 0x216c0b5413d880a 0x6a0a0c45509aa) (w 0xa020a4c249016a 0x12bc091414d816a 0x7bc10e826f02a3 0x2d40a689dd0ace))) (q (q (w 0xbf409141618352 0xcc40d482f110fe 0x12420b2c45507be 0x9c20b5c2ff0876) (w 0x1c0c33b81778472 0x48a0dac7990f0a 0xd4c09141e38ace 0xa142b383a105fa)) (q (w 0x228409141e9816a 0x2be057844f06f2 0x78a0f7c0b502dd 0x48a0f9c8a1092a) (w 0x2772104c3790706 0x5340f7811d1052 0x159c10483310352 0x31a08ec0b503d2))))) (q (q (q (q (w 0x36c1e140c781b6 0x1d60808074843b 0xbe07b802f0235 0xeba09ac1350f19) (w 0x2ac1c2817900ba 0x1600280088457 0x44a11dc0a50b3d 0x22124c1ad05f2)) (q (w 0x9b619783ad0496 0x94408080c9001d 0xcc407c854103be 0x6840b5400f88aa) (w 0x12ac28f819b05a2 0xcc422a80f907b6 0x9400c416b8a5e 0xcbc4428255003a))) (q (q (w 0x216200ec0f9075a 0x94c12c89210192 0xf7c1988455070a 0x6cc386419b8a5e) (w 0x94e04e85a68367 0x4ea082c1730209 0x89407282f70102 0x6e42b7805110e6)) (q (w 0x10f44da40818996 0x516263814481cb 0x13642fb85550fe1 0x1fc20b9c4cb097a) (w 0x13400180d181a2 0x1442aa827103b6 0xe2b781b90996 0x5e44ef801f0209)))) (q (q (q (w 0x31200fc05d012e 0x67a013c5bf004e 0x81c41940c58372 0xf7c09e8122820b) (w 0xcf209ec4550a5e 0xc6416c89d503ee 0xd5c091417986be 0xbb40a382ac844b)) (q (w 0x95611a8718828f 0x19dc329867d0ba5 0x96625e87030e36 0x872137c32d0e15) (w 0x2624004421d886a 0xd415f4279861e 0x9fe2c784d8806b 0x200c18c85ed0536))) (q (q (w 0x13a41a0817906be 0xd2140c4cb097a 0x13a41a0835f0a5a 0x79201ac005061e) (w 0x796032809301f2 0x9e41be832d0185 0xf1406d8448850b 0x163c23183ad13e6)) (q (w 0xefa146c00507c2 0x48c12583e50866 0xf8413c838b070e 0x944064887e8497) (w 0x12cc24c851d0a36 0xe1c09183e10496 0x1407b82790716 0x9460d287108497)))))) (q (q (q (q (q (w 0xa0437981cb03c9 0x48c187875306be 0xa1413c838b070e 0xd340a241cb800a) (w 0x2429f86430e96 0x81c0a2c285061e 0x72c142870b03cb 0x81c05d82ca8503)) (q (w 0x12f438581f5051a 0xdf418782810396 0xa1413c838b070e 0xa1413c8509124a) (w 0x87c04988dc8397 0xe3c3a584c70b3e 0x167a140c28504f2 0x3c16588dd0996))) (q (q (w 0xdf438582070502 0x12f41428279071e 0x92c1654281800a 0x12f41be80bb0012) (w 0xa04142870b040e 0x9e4284892504f2 0x72c1a08753050a 0x9e41c583870246)) (q (w 0x8440a240bb850a 0x220e5c2850c86 0x2ee05d802b8056 0xc6441a829b0e91) (w 0xd041af82050ea2 0xc3c38587530c86 0x9e41c583870246 0x23640a2424b850a)))) (q (q (q (w 0x92c142870b040e 0x22c40df868a828b 0x1c2c0a281e5037f 0x9e41c583870246) (w 0x1f220a2c24b050a 0x51405d41e5840e 0xd41428752828b 0xe2c1c38123028a)) (q (w 0x1d4201ac1cb04f2 0x48c01a8401037e 0xa1413c838b070e 0x27c32140358176) (w 0x9e41428509124a 0xdf40618021006a 0x404073403584f2 0x38204fc33101f2))) (q (q (w 0x47c03840bb863a 0x12a2061c4170826 0x642070c6ef0256 0x1f7a073c1b712d6) (w 0x1404f411f81f2 0x4ae1c682da813f 0x4220a2c0eb1099 0x42611387a512b2)) (q (w 0x23520c8c43d0245 0x4dc09141cb8f6a 0x4de29a83d505ea 0x15da0b8c0b302e1) (w 0x7ca125c37506f6 0x1412041f38a76 0x9e600286e48483 0xb7a140c0051271))))) (q (q (q (q (w 0x141f34285800a 0x8de0028236851b 0x322007c005001d 0x140a040c9800a) (w 0x4600280108283 0x3520b5c00502d5 0x140cd40d5800a 0xd6c1258136800b)) (q (w 0x13cc2b68570826f 0x220cdc30f12fe 0x114143830f1252 0x2d40f9404580ca) (w 0x4ce099866c83e7 0xdec12583590245 0x227422782a68497 0x260a147c0ab05c6))) (q (q (w 0x4cc3b342918496 0x3e419783da8267 0x90413e4293875a 0x6210cc219050a) (w 0x90619880f90202 0x2201dc03b0011 0x67406540318062 0xcc01d80468197)) (q (w 0x2ac0b7403b8356 0x17408f822a808f 0x67604e8212823f 0x19e004806701fd) (w 0x732052c0a5097d 0x9e2019c0b30066 0x8e011845b10b6 0x194a07fc32d0001)))) (q (q (q (w 0xb438641ab847e 0x8cc04381ec839b 0x17dc0ff81bb08da 0x137426285eb0f6a) (w 0xf3400983ce810f 0x6ee0e687628027 0x7244e484a500d5 0xf43cc406b897a)) (q (w 0x30625e80c0839b 0x566185828d02b1 0x7b637a80350e09 0x7fe3c380350eb5) (w 0x8ae3cc80350ec5 0x19e2057c53b015d 0x1c32119c669006a 0x1dca11fc71d006a))) (q (q (w 0x153a13ec757006a 0x9143814285843e 0xa3618f871a848b 0xde10780370181) (w 0x5e2060c4bd01dd 0x89c09b86bd07da 0x45406e40ef861e 0x6241d68405095a)) (q (w 0xd7c11240dd8a6a 0x15640118026822b 0x14bc07a840505fa 0x9e0dd87568047) (w 0x9c01a802d0ee5 0xd43ac41798456 0xd43cb420f8efa 0xf401342258ec2))))))) (q (q (q (q (q (q (w 0x5e60bc823e852f 0x1d5205fc0bf0ec1 0x1912152c745006a 0xd12153c655006a) (w 0x155401b42a98692 0xde2f687a90bee 0xab638580290de5 0xabe21183f70545)) (q (w 0x21d409480431101 0xb243d485cb0f6a 0xe7426c85ed0bd6 0x12f4237844707d6) (w 0x1d42021c4dd098a 0x1d2c3aa8667000a 0x12f401b82488253 0xde2fb85550bda))) (q (q (w 0x67e0cf84a510e9 0xf4a089c4230225 0x4c609881db122a 0x1d62124c4bd0391) (w 0x27c159c74507f6 0x90204fc3e50b1e 0x9b417587610572 0xa4215ac29301e2)) (q (w 0xaee03282b785a6 0x27c15a87690eb6 0x7d41368744813f 0x27c23783ff102a) (w 0x1d8c03e8026813f 0x38c159407d8002 0xa240e4426d87ca 0x6e425e8227040e)))) (q (q (q (w 0x97e0d4825e8567 0xbf415ec14112c9 0x3d4297812505a2 0x97c38682b30eca) (w 0x1bd403e83e1018e 0x9b40008761017e 0xdd41254125813e 0x38c0924127824e)) (q (w 0x92e0f98712824b 0x4dc3c242bf8566 0x1d6c3c186fb057e 0x9b4092876903fe) (w 0x4961cf809f813e 0x205409281270e8d 0x49604f83ff08de 0x49404f846f03e9))) (q (q (w 0x114c1168668813f 0x5ac120876500ba 0x1d843ad875d0506 0x1261038049040e) (w 0x14ec0a6810f0239 0x3a4386810f8352 0x1d6c3b0807d0092 0xbda024c09f0002)) (q (w 0x198411c879f10da 0x15bc3da830f0fc6 0x1bb2074c5f70bd6 0x12208ec703072e) (w 0x139c337412581c6 0x19410f822d03c2 0x192c102823a826f 0x1940b88629026e))))) (q (q (q (q (w 0x4de01a8735097a 0x1bec0b5c9930c95 0x1cd40ff809f026e 0x1e0c1258137806a) (w 0x402481250353 0x49615786448093 0x191405b80470cd1 0x43ac8125004e)) (q (w 0x4092876303e2 0x52c31241258eb2 0x13642ca80330c8a 0x12f4089859d0bda) (w 0x1bc0f381ec8297 0x219c22e844101f6 0x12d40fb81570012 0x13a42b0882500a6))) (q (q (w 0x52c3b189b70a56 0x1d943ac846f04c2 0xa2a037c001024a 0x1bc386880b0292) (w 0x43ad81250eca 0x4da037c049013e 0x130a092c06f01c6 0x11bc172414b8aaa)) (q (w 0x192a0f0c04900de 0x79e1cb8785055e 0x1c4a0f8c1ef0df5 0x4940f0877503ce) (w 0x7fa092c06f0092 0x124092846f05ca 0x97a024c00100de 0xaf2037c70d018e)))) (q (q (q (w 0x14bc092c2fd0702 0x1bc127876501ea 0xad437a859509b2 0x1d8405f807d065e) (w 0x27c14184bd0eb6 0x38c0d4806f8092 0xae422b406f80de 0xa4c078892708ca)) (q (w 0x2fe1d6832f01f2 0x27c26289930c89 0x1d6c28480bf0dea 0x3d6024806f08de) (w 0x1663868059004d 0x6420d4c20708b9 0x1d8c4db82990486 0x1d9400e86f50352))) (q (q (w 0x27c3ad805901ea 0x49c02440598092 0x3d602c806f08de 0x7c426c820b0bd9) (w 0xe5c3c2864b0422 0x131407a81370e26 0x27e02c809f097a 0x16404f812703fd)) (q (w 0x4024806f08de 0x27fc03082408093 0x28410940598092 0x11c103862d0cea) (w 0x16438087950066 0x1660248001007a 0x164000832b0559 0xcfc30240598092)))))) (q (q (q (q (q (w 0xcac3a483b3126e 0x81c14484d91092 0xa0c25e84dd049e 0xf4411380490992) (w 0x7a2030c049007a 0x2d429d807b0412 0x43c504804880df 0x164284800100c2)) (q (w 0x12f4127827e80b3 0xcac3a840618506 0x166024805900f7 0x189c336818f08d5) (w 0x1d0c1fb8033008e 0x11c336409f88de 0x57c2118855045a 0x81c04f84d901ae))) (q (q (w 0x42648283097a 0x19da04fc46f0092 0xcc023862f025a 0x12f404f88990e06) (w 0x124000803d08de 0x1242648060813f 0xbcc1b0820c80c3 0x21340ad81f90cee)) (q (w 0x13c3da84750bbe 0x17dc2f585f30ade 0x22643bd858709b2 0x14f404f822700c2) (w 0x132414184bd04c2 0x401e846f0a12 0x11c330404f8092 0x25f4018406183de)))) (q (q (q (w 0x3f2030c0610cbe 0x1860008061010a 0x27e16a82af03a5 0xf404f893d0061) (w 0x12407e804f0092 0x1c8444c89cc813f 0x13c030809f0dae 0x12426484bd007a)) (q (w 0x1eaa027c05908de 0x48202cc87d001e 0x3e400780df0202 0x2640d1400f8662) (w 0x48c17f85670282 0xf7c297845507c6 0x17dc2d0800f0e0a 0x12f4198805909b2))) (q (q (w 0x71c08080cc80b3 0x87c2aa81df036e 0x18d42cf85f702f6 0x18b4050858f09b2) (w 0x3e408f80330cea 0x1e5c3ca8701040e 0x1eaa02cc4bd00b2 0x2640f14061800a)) (q (w 0x1541ef852f07c6 0x18447388130f56 0x4a202ac331007a 0x17dc2b783330656) (w 0x16402a84d90372 0x13c01e84c9097a 0x12403d80490002 0x1d0c089897480ab))))) (q (q (q (q (w 0xc6c25e82450df2 0x199a02cc46f0992 0x185433b866d0756 0x17b408982d480c3) (w 0x27e26484bd09b2 0x18bc0c782530355 0x17cc2ef8061013e 0xcc023858f09b2)) (q (w 0xf4264831b097a 0x19f422e406188de 0x20540d483d0813f 0xf402a806100b2) (w 0x58202ac0490002 0x1bb438280598a66 0x5243cb400f801e 0x8d2030c7190e02))) (q (q (w 0xf4007806103de 0x124000804f00aa 0x1eaa007c04913fe 0x1c72030ca0f00b2) (w 0xa143d740a1821e 0x141f186610326 0x284297816508aa 0x18426c85f70ade)) (q (w 0x132418d84bd0662 0x1172002c1d1007a 0x1862c781cd0a02 0x28638d81e508b9) (w 0x2d40a680cb04f5 0x18405089070a66 0x15400780050b1e 0x124000804f007a)))) (q (q (q (w 0x3c41408240800b 0x13e15983d0801f 0x12401e800f13fe 0x1a441df400f800a) (w 0xd0c21080ab06f2 0x81c15580d701fa 0x12f412285650e02 0x142401e853d0636)) (q (w 0x3c05f804f04c2 0xf41d6832f0636 0x14240248001000a 0x31c12f8a08801f) (w 0x1240008005007a 0x1ec024404f801e 0x21402d803080ab 0x3c027805501fa))) (q (q (w 0x49409e400f8092 0xcbc4fe80318a5e 0x27fc00e80be809f 0x14000800f009e) (w 0x25a00ec0490636 0xf741d089570a32 0x10407d8865059a 0x1d541c280ab0012)) (q (w 0x1561958048809f 0x199a027c05b009d 0x1540278061811a 0xcbc18d84bd040e) (w 0x4002800f075a 0xf41e8801d0092 0x97c38e401d8092 0xc619780c70062)))))))) (q (q (q (q (q (q (w 0x9607d802507b9 0x22027c0b504a9 0xc40278075004a 0x401e800f003a) (w 0x141d6832f0092 0x18ca002c0490b92 0x3e1e4800501c6 0x109a00ec32d0549)) (q (w 0x9625e80a7040a 0x1d4a018c6330009 0x252a027c03d0352 0x2ac1bc8567095e) (w 0x13c0fa80610a5e 0x1c2c3aa8753040e 0x12f431980010656 0xb9a027c03d001e))) (q (q (w 0x12f42fb856f0aaa 0x15605a80750096 0x3c0fa80590721 0x16402a84d880b3) (w 0x2d403a805b032e 0xf402786330002 0x7440078523097a 0x12f41f88724809f)) (q (w 0x2cc3124055840e 0x108416882630742 0xe429589b701ca 0x1f43b1822500a6) (w 0x2f401cc7570eca 0x17dc2aa870d0c66 0xfc426c85f30bbe 0x12f402781ff054a)))) (q (q (q (w 0x1da02cc00f0a46 0xa9402c826103b2 0x159c0a8404f809e 0x16629780ab06f2) (w 0x59a030c1190011 0x111400984a30752 0x73c29785d100c2 0x63c0c387510027)) (q (w 0x7ec133826b043e 0x188c33380990302 0x1d54019804702de 0x172c09a832b0de6) (w 0x17b42f585a10f52 0xf425e84d90bee 0x218c10e4061840e 0x1ca03bc9bd01aa))) (q (q (w 0x1dc13c80db0342 0x8041f8839102de 0x1841f083e503ea 0x282401886330002) (w 0xf44027800f0a46 0x13c4ff4031807a 0x1ce0f785a280c3 0x892018c03100c2)) (q (w 0x87c0c781870026 0x6040fd859f0c6a 0x5bc31286690132 0x18cc3ab8033008e) (w 0x1bd43ae8765040e 0x1ea42fb85a1009e 0x13642f585cb0bda 0xc40ff82a507e2))))) (q (q (q (q (w 0x4e0078523097a 0x1f4029852b105d 0x4c3b186330eae 0xc43868765001e) (w 0x5e00b86f48027 0x4e0188013009e 0xdb41b480830f89 0x22cc2cf8411059e)) (q (w 0xa0c25e80d70556 0x188a018c227040e 0x190c01dc0a50076 0xc40fa83f10cce) (w 0x14504800f0dae 0x148c194800113fe 0xf41e88013001e 0x27fc36b8174800b))) (q (q (w 0x405a807500b6 0xf4400280130652 0x84c0ba4005807a 0x79404c80471412) (w 0x4c194800102de 0xf440028073000a 0x1543a24005807a 0x19a404c89ec8063)) (q (w 0x18cc3ab804702de 0xfc426c85f70b42 0x1bd410384bd0e8a 0x148c009875b0062) (w 0x1d2018c005001e 0x15bc319880b00f2 0x1d141f884d90bee 0x1d6c0098523097a)))) (q (q (q (w 0x6e40028031001e 0x14018870d002e 0x1c344c981aa802f 0x1d6c3a283f1002e) (w 0xc60078523000a 0x1d14018802d01fd 0xb600280170ec6 0xcc3b082170c49)) (q (w 0x177c319875700fa 0x148c25e84d90be6 0x5c01682450026 0x143ad874507e2) (w 0x6ec07f4013801e 0x5c00287450026 0x21c0a1857a800b 0x12f411685cd045e))) (q (q (w 0x168410384dd0506 0x4e2f687a90bee 0x275200bc0350a2d 0xc6c0f6823f09e2) (w 0x12f426c85f70aaa 0x1400780350e6a 0x15540778650805b 0xce402585eb0f6a)) (q (w 0x53c04f85f70ade 0x6e44c981090492 0x13642fb85550bd6 0x3c01a8735097a) (w 0xc6002831b0092 0x1cd413789930601 0x1bcc002800f006a 0x23cc3804033865a)))))) (q (q (q (q (q (w 0x197c171808f053e 0x86c0e480b7094e 0x155401887030c76 0x13642f585cb0bee) (w 0x3c01a8735097a 0x1418d8049005a 0x22ca018c0330002 0x13ec167822d0026)) (q (w 0x137449b84bd040e 0x18ea009c5ed0f52 0x21e40a3821f02aa 0x197c17180ab06fe) (w 0x81c27d83430026 0xc426e81af01e6 0x17dc2aa82830186 0x17ac3da85ed0f52))) (q (q (w 0xd439a84bd09b2 0xc6c024802d001e 0xc600280330002 0x3a438d890702fd) (w 0x401886ed04aa 0x12f426c802d0066 0x3c00280350e6a 0xc617a828e805b)) (q (w 0x94019c00f08e1 0xfc43214047805a 0x1418d80470092 0x274213404f805a) (w 0x13e25e804f040a 0x1d1c33385350061 0xfc4027875303ea 0xc6c00780470092)))) (q (q (q (w 0xb2018c02d000a 0xc6018800f0402 0xb4018800f1421 0x166c1e581ca8063) (w 0x1cd4019842503d6 0x89c103800f006a 0xce002831b0092 0x1d1c333803b08e1)) (q (w 0x1241f8803303ea 0x1418d800f008e 0x3c1008031005a 0xb40078a11005a) (w 0xd4007802d0722 0x3fc333402d800a 0xae01580048063 0xef4017402d805a))) (q (q (w 0x97414e80b9032a 0x640e083150632 0x3dc44780910daa 0x260c445897f0202) (w 0xc3c03a82870126 0x19401a800f0732 0x2ea017c005005a 0x1b408d80191106)) (q (w 0xb4032803501ee 0x3b43874019800a 0x231c0e080c88067 0xb400280f70032) (w 0xb4002800f050e 0x194200cc101010a 0x2dc3108613031e 0x26400c8255097a))))) (q (q (q (w 0x1940b881010362 0xbc0198005005a 0x2642ff859e8033 0xd439a84bd0362) (w 0x140168065001e 0xee01780008067 0x81426c87f90065 0x4040d887cd09fa)) (q (w 0x3c01a8735097a 0xbc002802d00ca 0x40401940198032 0x12f426c85f70aaa) (w 0x3c00280350e6a 0x6411f82a7040a 0xf9200cc0050636 0x3c01d82d30522))) (q (w 0x64002802d00ca 0x8144e440058056 0xa0c25e80c304d2 0x17dc2aa85a1000a) (w 0x7c5eb0f6a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835104),(1,8782545832802514736971937229381663),(2,434216),(3,119860593524871),(4,134),(5,69521425950588288814538902),(7,933445176189082235543264403462),(8,348491351847953543707536760620921853821063),(9,7646782895129501277528825178472479),(10,130868802688602808906743815),(11,14429438049),(13,12752183456),(14,8456511574),(15,5172608729671458778632950497140777),(16,52),(17,77077913371533560996610089),(18,4685909879623900373021),(19,963838496421363776),(20,1013416031312281672),(24,15033679902),(26,2089175),(27,933444572685560758695130210350),(28,61148828553759682048724892443380031543),(30,2072663),(31,8301967182756440096913),(32,123708950962311),(33,38388006967747942606610463),(34,14429986999),(40,93696104699460626541699079),(43,1657456611449176161),(44,140203907621023),(51,8523409176435858071697),(52,314474553042879622396837797929),(53,285874471558512056004217382805433978183863804300075014),(55,132506252222623),(56,7181353014),(62,1085485166262747222),(63,4612217498713117335593),(64,71946818293835833217536451380376756228),(74,122060220711095),(77,139103523487844),(81,86867928686625),(86,4686036008454570442844),(87,1085491219684401311),(88,126458266828934),(91,4685941404821157568541),(94,11364158188450589630517),(96,169329153237045),(97,1720444883825246273),(98,11363757329598632009769),(104,1387138925356982277),(108,421971238626495623837783361260723659489286),(110,76473450461726246409265193),(112,2256072900093568039018618189265635848134810929226922139678),(113,1892567),(114,9408979014206778736845),(115,115459168029208073919512627),(126,711638567696916533),(127,1835081),(129,35667148894162007829487633),(130,309521886338902306918628737060),(131,13208422760010325221414),(134,11363464594523072831497),(136,419265096783500150959896003963733691146269),(138,16980353230),(139,126457663250599),(142,8302003207153063034934),(145,14631420108),(149,1031446924644360351),(151,628949710179337841771832590396),(152,37729003268980329118183571615975312358373125955625),(153,8412683672143465807902),(154,208924122284139),(156,2150173131189928875084353894891550),(157,8782575547291691768124030245576745),(159,117660025798720),(162,93696436957034982704324649),(164,140202833617079),(165,1950127361819582493),(167,1008859097451700277),(169,1044961022799544361),(172,1139536614907371703),(177,15503909047),(179,7708216907519667890909367100678188),(180,1035896640617553973),(181,69517588527873013701861429),(182,17047404663),(185,57178296066084),(187,93696436957029485011869727),(188,567521729212760128),(194,8322211912),(196,1085494519158989007),(197,11806479192864413949969),(204,1878064820314873906),(205,9335133491116113125526),(206,38388006850631809420746781),(207,114859316620751256066301993),(210,1878056573977665577),(211,1387144422915194909),(213,14362312732),(214,1387177412491960373),(215,1387177409069375541),(217,139102582915136),(218,6288175926842787762340842975961129),(221,1013427572224737344),(222,51177630859696522518938014279056826374),(223,1085487370721894441),(225,2535581007851997329148947311476765),(226,169328817643556),(233,712732),(234,522476387559612454),(237,93696104915636158239940630),(238,113945944534685604750417968),(242,105561505374261),(249,132506252402881),(257,1032478867289171909012273487901),(261,1878069768117215285),(263,125352782102614),(266,1004420928095117408),(268,633901773564526867605167014047),(277,138546921832534),(281,86869875015710),(283,77380661434356520065622188),(286,139103053660188),(289,140204712927451),(290,117659959001142),(292,169328817643570),(294,37783285762968656699187229),(296,126038929274849019872845865),(297,35667148894162008299266077),(300,76169411005187944396685365),(301,1013430326641557663),(311,12885696576),(312,11437445230550093045801),(313,140754468872411),(314,287221736372624968617094840352),(315,1148557008301383839),(318,123153758814294),(321,67),(326,117660630089792),(328,1031448024357462199),(331,1139528361791193152),(336,11806488200064943915055),(337,4686036004056255078429),(338,8456421448),(339,8456421404),(340,123315045764145496264917058),(341,572025879132864572),(344,12214607926),(347,1031448024155873430),(349,125909182636215),(358,123709890871368),(360,1148541615004549206),(361,123709756727446),(363,1387164214124494889),(368,1950114167680049193),(369,123709488152735),(372,11437553313092724973609),(380,33853944789819433645621292),(384,794652),(386,15436873830),(389,139103322169540),(392,945882908765635709908103430191),(414,1139548160517578940),(434,14093884496543895789647),(444,1153045214363123871),(459,139103322169537),(462,572025879736934462),(488,16912449623),(492,1144029764140458103),(502,14094442994028134785086),(524,11363649248705133223965),(525,16913186940),(526,4685909883472862158879),(527,1387144422915153961),(596,96718677764131257546350633),(603,8195039304452853096163089016373292),(631,16980295752),(633,120410952949910),(640,1143983582973763637),(657,15436791927),(673,1720444884831944766),(675,9445768917363543564448),(676,1751958533056086060),(678,17047142519),(682,3547445),(691,1153054010859167904),(692,1153054010859290769),(695,3547447),(701,1842030525603495980),(709,127008022913159),(712,14942340130748496445506),(714,14362787959),(719,35667591791666760805482528),(720,3547457),(721,1835095),(738,3416421),(741,3383655),(742,38387674885799676314124319),(745,35062685984358542472372253),(751,3481969),(793,1753185),(794,35667591791666760671166496),(829,13134545706772720951337),(830,138542827675701),(837,15301681193),(875,4686035992508094652447),(926,1153054010859307153),(979,14093884498192760234015),(980,3416445),(986,3383679),(1005,9445881521099398504638),(1016,169328482099236),(1037,11806425149670160670752),(1042,140204712927420),(1051,35061247115798946364391456),(1074,1071984270166999175),(1076,8855148793948214386743),(1093,14430027926),(1112,15435898921),(1132,16106987561),(1150,1711506404651393084),(1155,103910828597301),(1163,15906668741),(1166,981902380337037398),(1172,1040449725516660871),(1198,14765711556),(1203,1013431976714305617),(1209,123709488226439),(1215,118211594543254),(1217,14899929271),(1218,15101255839),(1225,4353900011494520037405),(1243,140204713017569),(1253,71946818293835833033059999595735785478),(1273,125908712800453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x17dc2b7814502d5 0xac400284bd09b2 0x38c13780350a9a 0x4ea00cc31b003a) (w 0x9f43878227029e 0x13642fb831b0dee 0x1425e80350a9a 0x3c18040198032)) (q (w 0x3e006831b0146 0x19f4095823d0631 0xb5c0e481a70c92 0x2c408b80e7001e) (w 0x1ed42aa8005097a 0xc3c4bf888b0bd6 0x17dc4c1836100ca 0x12f426284d902c6))) (q (q (w 0xa82007c26f0032 0x44400ec00502fa 0x3c3878647040a 0x13642fb85a10aaa) (w 0x1414184bd098a 0xc6c00c81d100e2 0xd400b8772801f 0x5744e5400f801e)) (q (w 0x13642cf86350bee 0xc3c00483d9001a 0xd40028283097a 0xc6c0e8807100ca) (w 0x740de4017840a 0x1420f8283097a 0x25414f80148033 0x42c1b0808b0112)))) (q (q (q (w 0x8b42e682650a86 0x640e285eb0f6a 0xc6c0e880710b42 0x17dc2aa81c9094a) (w 0x1425e84c509b2 0x6bc009865e802b 0x1ed4061855504b2 0x168433e801d0bd6)) (q (w 0x12f426284d90bee 0x2dc00986528033 0x17dc2d0867d003a 0x4e25e84c509b2) (w 0x4c0d282bb0265 0x3c1cc867d0032 0x17ac3da80c30bda 0x1425e84c509b2))) (q (q (w 0x34404040138636 0x155414180b70c76 0x12f426284d90bee 0x264c32f4019800a) (w 0x30c00c84c50c62 0x131426c85eb0f6a 0x245c19e4019897a 0x25cc003830b0522)) (q (w 0xfb4004806505a6 0x8b403285eb0f6a 0x1e25e84c509b2 0x7dc132810d0029) (w 0x15542d0822d000e 0x12f426284d90bee 0x3c00c8013000a 0x40c00240078636))))) (q (q (q (q (w 0x10640ac866c802b 0x4c00c80070c62 0x131426c85f70aaa 0x3c18d8005097a) (w 0x1c1404e8016800f 0x8cc15382050ba6 0xd418d84bd000e 0x80a003c00f130a)) (q (w 0x13406c84e503fa 0x8e402881d702e6 0x15bc2f682830372 0x12f426284d90bee) (w 0xa441284013800a 0x131426c85ed03ca 0x1425e80350e3a 0x3c03282d3000e))) (q (q (w 0x1c4433d8712802f 0xc2c148858b052a 0x131426c85ed0b8a 0x1941698005097a) (w 0x1bb400b871b001e 0x1c7431e86610026 0x240038715006a 0x22c2003c00f130a)) (q (w 0x18c002830f1252 0x1bcc0128642801f 0x100c18d8747054a 0x1a43a94017800a) (w 0x1a2c15286f301ba 0xc6c00b88d91162 0x141f984010806 0x10741524017800e)))) (q (q (q (w 0xadc3a340198636 0x100c03286670032 0x5c00380050d16 0x13cc0df81228033) (w 0x22c434581890032 0x194002800711b2 0x1c201870b002e 0x5dc3354007800a)) (q (w 0x1413e87690dee 0x4e009864a802f 0x9c417082390cd9 0x662fb856f000a) (w 0x172c2fb856f0261 0x1425e84d90bd6 0x44058401d888e 0x140ed80190096))) (q (q (w 0xe5c2fb856f006a 0x46003853704e6 0x66337877f0025 0x6d425e84d90022) (w 0x153426c85f70ade 0x4600284bd006a 0x87c005837f01fd 0x143a9878504e2)) (q (w 0x2a402f85f70ade 0x241c10c4025800e 0x452015c5370152 0xc3c012802b12fe) (w 0x1364012c00700be 0xd42a68011097a 0xc06787f08023 0x1e443c380250466)))))) (q (q (q (q (q (w 0x17dc2aa831b0022 0x12f401a854d09b2 0x1e9c0184011800a 0x13642f587b50732) (w 0x7cc00b4025897a 0x15bc003831b004a 0xd42a684d90bee 0xbe2012c011097a)) (q (w 0xaa409180ad058e 0x2c2bd838d0712 0xd940ea821f0462 0x12f4075827105c2) (w 0x3142f587b50506 0x15bc00282e90aaa 0x2a402f84dd0bee 0xae1cc8305000e))) (q (q (w 0xc6417c83430159 0x8543b389f3058e 0x2c1bf838d0712 0x9c4170821f0462) (w 0xba42aa80c5097a 0x17c2fb856f000a 0xac18780070152 0xb40578768805b)) (q (w 0x9423780070056 0xd42a684d90022 0x14041244025897a 0xae2fb8555006a) (w 0x153426c8011004a 0x460dc84bd006a 0x15bc138801d10d1 0x1425e84d90bee)))) (q (q (q (w 0x94009866e804b 0x6d41cb801700ae 0x17dc2b780070636 0x153426c85f30bbe) (w 0x4400284bd006a 0xd7c14d895c8027 0x2c1c683890246 0x7410f87790f2a)) (q (w 0x17dc2b7827105c2 0x17c00284bd09b2 0x3fa00bc0070152 0x5c3a58785072e) (w 0xd42a680070026 0x9400c40138022 0x5e01a854d0022 0x12f426c801d0059))) (q (q (w 0x17b40b4820a8033 0x136400980170032 0x4e25e80350a9a 0xc062832d02f1) (w 0x155400382610636 0x1401a87550f22 0xc6c0cd822a8007 0x83c00182330056)) (q (w 0x1e1c0ed82e10096 0xc6c0dc80110026 0x153426c85f70ade 0xe00284bd006a) (w 0x1c130811d01fd 0xac2008c0030de6 0x7cc37b40138006 0x10c38080070026))))) (q (q (q (q (w 0x197c01a87050022 0x5e00186fb0dfa 0x14ec10f839d0e01 0xb8c1bf85470016) (w 0xd438280130dee 0x2a402f80030df6 0x38c0088007002e 0x6a001c007008a)) (q (w 0x3c0044007848e 0xf433b40038006 0xa32005c0030cd2 0xc319400f8006) (w 0x4ec10281aa8023 0xc00284bd044e 0x5e001841a8027 0x5c01e803909dd))) (q (q (w 0x17dc00780110026 0x165426c85f30bbe 0x3e0018245097a 0xc19481b30ec5) (w 0xf42009c00f04c2 0x9840098027052e 0x2f2007c003001e 0x13642fb85550006)) (q (w 0xcac37a4013897a 0x199a00bc6f30006 0x52c2fb401980de 0x4c25e84d903a6) (w 0x5c0018595001e 0x155425e81ac801f 0x1f43b040138bee 0x18cc00040178006)))) (q (q (q (w 0x34035401b8006 0x17ac2aa87b50012 0x12f426284d90bee 0x5c3ae80050506) (w 0x6ec32282050732 0x26a006c0030036 0x394250827501a6 0x8dc48e8253013a)) (q (w 0x26dc12181570016 0x1d9441282770a56 0x6343228205001a 0x6ec1ad801700fa) (w 0x1425e801b0732 0x2e0018763001e 0x148a006c0030c89 0xc002816d0046))) (q (q (w 0xc441a78036802f 0x2c108801b8556 0x1ed42fb85a10762 0x5c25e84d90bd6) (w 0x1d840088001001a 0x2cc2b3401d8006 0x1d94297873d05a2 0x5c00a8625003a)) (q (w 0x1d840088001001a 0x15a431240178006 0x414297818b0686 0x128424f816d0b3a) (w 0x1d64069807f034a 0x1425e8761002e 0x4005800d0422 0x66200bc0030022))))))) (q (q (q (q (q (w 0x62c00a859d0942 0x2c0068211097a 0x30425b401d800a 0x4e42c885550f6a) (w 0x10ac2fb85eb068e 0x94c15581dd0852 0x5b43b2812f09b2 0xc3ae8283097a)) (q (w 0x2c006821109ea 0x7a012c005031a 0x19a412b838500ce 0x11bc006800f04a6) (w 0x7431280b3031a 0x940018001000a 0x20da00fc011002e 0x95c0334027897a))) (q (q (w 0x148c013809d0cd2 0x1894012801f0942 0x400b818d003a 0x3c00180050022) (w 0x4fc005800d0422 0x168c005c00f0006 0x5e0e9800a801b 0x6a00ec1850015)) (q (w 0x17ac3da85f70b42 0x12f400584c909b2 0x41c3a5401b8422 0x1f6c290810b088a) (w 0x59c25284db038e 0x8a40c185490ba2 0x9341298221043e 0x155429780590cce)))) (q (q (q (w 0x4d42f585cb0bee 0x6c3aa803d0f52 0x340d280290e16 0x17b400b801d0422) (w 0x12f400584c909b2 0x6e3a8800f000a 0xc440ee82230385 0x1ed414182a30556)) (q (w 0x168425482110bd6 0x2c26484d90bee 0x7e002818d097a 0xfc07082cd12cd) (w 0x1d541c286230026 0x264333805d003e 0x63440d821f04a6 0x3c0e880150952))) (q (q (w 0x342f985df0b42 0x6c2fb8555033e 0x5c00e821111fa 0x132426c85ed0f52) (w 0x12f4005803d000a 0x1d5400380fc8027 0x4c3858149016a 0x34005800f0036)) (q (w 0x13ba003c00b0656 0x1400384030006 0x100c00187448017 0x1c2a006c005000e) (w 0x1d5403486d70032 0x100446c88b10046 0x100c005875307e6 0x40068005000e))))) (q (q (w 0x1c34580030022 0x674321400f800a 0xa43858207001a 0x1d4c200800f0de6) (w 0x236401187550016 0xc00880011162 0xe00280070806 0x27cc12d848306f1)) (q (w 0x240a9804110ca 0xeb400186670156 0x41f088d91162 0x1400384030022) (w 0x8400280070d16 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h74 h76 h92 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1510,(R u60 Z2665 60),Z3875⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R Z1658 u92 92),Z2889,(R Z3984 u90 90)⟩,⟨Z983,Z2052,(R Z3206 u122 122),Z4061⟩,⟨Z1190,Z2416,Z3563,Z4149⟩⟩,⟨⟨(R u65 Z127 65),Z1556,Z2753,Z3905⟩,⟨Z785,Z1773,(R u57 Z2922 57),Z4003⟩,⟨(R Z1039 u92 92),(R (R Z2217 u108 108) u123 123),(R Z3259 u123 123),(R Z4080 u100 100)⟩,⟨Z1221,(R Z2484 u108 108),Z3619,Z1221⟩⟩,⟨⟨Z344,Z1582,Z2802,(R Z3948 u78 78)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R u57 Z2953 57),Z4024⟩,⟨(R u21 Z1078 21),Z2325,Z3317,Z4101⟩,⟨(R u121 Z1274 121),(R Z2588 u122 122),Z3773,(R u121 Z1274 121)⟩⟩,⟨⟨(R u76 Z546 76),Z1606,Z2849,Z3966⟩,⟨(R (R Z934 u66 66) u90 90),(R u37 Z1972 37),(R u57 Z3112 57),(R Z4043 u90 90)⟩,⟨(R u21 Z1141 21),Z2382,Z3488,Z4129⟩,⟨(R (R Z1390 u92 92) u123 123),Z2647,Z3830,(R (R Z1390 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1515,Z2680,Z3881⟩,⟨Z731,(R u37 (R u1 Z1677 1) 37),Z2904,Z3988⟩,⟨Z989,Z2064,Z3211,Z4066⟩,⟨Z1197,Z2421,Z3570,Z4154⟩⟩,⟨⟨Z141,Z1561,Z2767,Z3911⟩,⟨(R u76 Z809 76),Z1811,(R u57 Z2929 57),Z4008⟩,⟨(R u21 Z1045 21),(R u60 (R u44 Z2229 44) 60),Z3292,Z4086⟩,⟨Z1226,(R u57 Z2490 57),Z3641,Z1226⟩⟩,⟨⟨Z405,Z1586,Z2813,(R Z3953 u78 78)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),(R u60 (R u57 Z3002 57) 60),Z4029⟩,⟨(R u21 Z1085 21),Z2343,Z3323,(R Z4106 u100 100)⟩,⟨(R (R Z1311 u10 10) u28 28),Z2594,Z3783,(R (R Z1311 u10 10) u28 28)⟩⟩,⟨⟨Z556,(R (R Z1631 u28 28) u64 64),Z2855,Z3971⟩,⟨Z944,(R u101 Z1995 101),(R u121 Z3132 121),(R Z4048 u90 90)⟩,⟨Z1154,Z2394,Z3508,Z4134⟩,⟨Z1447,Z2651,Z3854,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1519,(R u37 (R u21 Z2710 21) 37),Z3886⟩,⟨Z760,(R u101 (R u65 Z1703 65) 101),Z2909,(R Z3993 u100 100)⟩,⟨(R Z1013 u28 28),(R u121 (R u106 Z2096 106) 121),(R Z3233 u64 64),Z4071⟩,⟨Z1206,Z2428,Z3591,Z4160⟩⟩,⟨⟨(R u76 Z175 76),Z1566,Z2790,(R Z3940 u78 78)⟩,⟨(R u76 Z820 76),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z4014⟩,⟨(R u85 Z1064 85),(R u37 Z2278 37),Z3299,Z4090⟩,⟨Z1230,Z2541,Z3668,Z1230⟩⟩,⟨⟨Z529,Z1592,Z2824,(R Z3957 u78 78)⟩,⟨Z897,(R u101 Z1932 101),(R u57 Z3012 57),(R Z4034 u90 90)⟩,⟨(R u85 Z1107 85),(R Z2351 u42 42),Z3331,(R Z4110 u100 100)⟩,⟨Z1341,Z2618,Z3810,Z1341⟩⟩,⟨⟨(R u76 Z596 76),Z1641,Z2863,Z3975⟩,⟨Z959,(R u101 Z2000 101),(R u121 Z3144 121),Z4052⟩,⟨(R u85 Z1166 85),Z2402,Z3517,Z4139⟩,⟨(R u85 Z1478 85),(R u60 Z2655 60),Z3861,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1541,(R u101 (R u85 Z2736 85) 101),Z3899⟩,⟨Z777,(R Z1734 u42 42),(R u57 Z2915 57),Z3999⟩,⟨Z1034,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3246,Z4075⟩,⟨Z1216,Z2435,Z3610,Z4167⟩⟩,⟨⟨Z309,Z1572,Z2794,(R (R Z3944 u78 78) u90 90)⟩,⟨(R Z827 u78 78),(R u101 Z1892 101),(R u60 (R u57 Z2947 57) 60),Z4018⟩,⟨(R u85 Z1069 85),(R u101 Z2311 101),Z3306,Z4095⟩,⟨(R u57 Z1239 57),Z2565,Z3752,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z534 u12 12),Z1599,Z2839,Z3962⟩,⟨Z906,(R u101 Z1937 101),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z4038 u90 90) u100 100)⟩,⟨Z1129,(R u106 Z2366 106),Z3349,Z4125⟩,⟨(R Z1365 u28 28),(R Z2641 u123 123),Z3823,(R Z1365 u28 28)⟩⟩,⟨⟨Z622,(R Z1654 u92 92),(R Z2884 u64 64),Z3980⟩,⟨Z971,Z2030,(R Z3180 u64 64),Z4057⟩,⟨(R u85 Z1171 85),Z2412,Z3524,Z4144⟩,⟨Z1501,Z2659,Z3866,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1511,(R u60 Z2667 60),Z3876⟩,⟨Z687,Z1659,Z2893,Z3985⟩,⟨Z984,Z2057,(R Z3207 u122 122),Z4063⟩,⟨Z1193,Z2417,Z3564,Z4150⟩⟩,⟨⟨(R u65 Z128 65),Z1557,Z2764,(R Z3906 u100 100)⟩,⟨Z787,Z1782,(R u57 Z2923 57),Z4004⟩,⟨(R Z1040 u92 92),(R (R Z2219 u108 108) u123 123),(R Z3260 u123 123),Z4083⟩,⟨Z1222,(R Z2486 u108 108),Z3620,Z1222⟩⟩,⟨⟨Z378,Z1583,Z2804,(R (R Z3949 u78 78) u100 100)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),(R u57 Z2955 57),Z4025⟩,⟨(R u21 Z1080 21),Z2329,Z3318,Z4102⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z2589 u122 122),Z3775,(R (R Z1282 u73 73) u90 90)⟩⟩,⟨⟨(R u76 Z547 76),(R Z1627 u28 28),Z2850,Z3967⟩,⟨Z936,(R u101 Z1985 101),(R u57 Z3117 57),(R Z4044 u90 90)⟩,⟨(R u21 Z1142 21),Z2385,Z3500,Z4131⟩,⟨(R (R Z1391 u92 92) u123 123),Z2648,Z3833,(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1516,Z2686,Z3882⟩,⟨Z733,(R u37 (R u1 Z1678 1) 37),Z2906,Z3990⟩,⟨Z990,(R u57 Z2083 57),Z3225,(R Z4067 u100 100)⟩,⟨Z1199,Z2425,Z3572,Z4155⟩⟩,⟨⟨Z160,Z1562,Z2768,Z3913⟩,⟨(R u76 Z810 76),(R Z1813 u100 100),(R u121 Z2939 121),Z4009⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u60 (R u44 Z2231 44) 60),Z3293,Z4087⟩,⟨Z1227,Z2511,Z3661,Z1227⟩⟩,⟨⟨Z512,Z1587,Z2814,(R Z3954 u78 78)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1908 37),(R u60 (R u57 Z3003 57) 60),Z4030⟩,⟨(R u85 Z1103 85),Z2344,Z3325,(R Z4107 u100 100)⟩,⟨(R (R Z1312 u10 10) u28 28),Z2601,Z3784,(R (R Z1312 u10 10) u28 28)⟩⟩,⟨⟨Z557,(R (R Z1632 u28 28) u64 64),Z2856,Z3972⟩,⟨Z945,(R u101 Z1996 101),(R u121 Z3137 121),(R Z4049 u90 90)⟩,⟨(R u85 Z1156 85),Z2398,Z3509,Z4135⟩,⟨(R u21 Z1449 21),(R u60 Z2652 60),Z3858,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1520,(R u37 (R u21 Z2716 21) 37),(R Z3896 u78 78)⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),Z2910,(R Z3994 u100 100)⟩,⟨(R Z1015 u28 28),(R u121 Z2102 121),(R Z3234 u64 64),Z4072⟩,⟨Z1213,Z2430,Z3593,Z4161⟩⟩,⟨⟨(R u76 Z184 76),Z1569,Z2791,(R Z3941 u78 78)⟩,⟨(R u76 Z821 76),(R u101 Z1889 101),(R u121 Z2943 121),Z4015⟩,⟨(R u85 Z1065 85),(R u37 Z2281 37),Z3300,Z4092⟩,⟨Z1231,Z2554,Z3670,Z1231⟩⟩,⟨⟨Z530,Z1595,Z2829,(R Z3959 u78 78)⟩,⟨Z898,(R u101 Z1933 101),(R u57 Z3013 57),(R Z4035 u90 90)⟩,⟨(R u85 Z1109 85),(R u106 Z2356 106),Z3335,(R Z4112 u100 100)⟩,⟨(R Z1362 u28 28),Z2619,Z3814,(R Z1362 u28 28)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z1642,Z2866,Z3976⟩,⟨Z967,Z2011,Z3155,(R Z4053 u100 100)⟩,⟨(R u85 Z1167 85),Z2404,Z3519,Z4140⟩,⟨(R u85 Z1481 85),(R u60 Z2656 60),Z3862,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1547 u78 78) u90 90),(R u101 (R u85 Z2742 85) 101),Z3900⟩,⟨Z779,(R u106 Z1755 106),(R u57 Z2916 57),Z4000⟩,⟨(R Z1036 u92 92),Z2170,Z3247,Z4077⟩,⟨Z1217,(R Z2459 u64 64),Z3614,Z1217⟩⟩,⟨⟨Z331,Z1573,Z2795,(R Z3945 u78 78)⟩,⟨Z830,(R u101 Z1894 101),(R u60 (R u57 Z2948 57) 60),Z4019⟩,⟨(R u85 Z1073 85),(R u101 Z2316 101),Z3310,Z4096⟩,⟨(R u57 Z1242 57),Z2579,Z3756,(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z543 76),Z1600,Z2840,Z3963⟩,⟨Z922,(R u101 Z1939 101),Z3105,(R Z4040 u90 90)⟩,⟨(R u21 Z1130 21),(R u106 Z2367 106),Z3399,Z4126⟩,⟨(R Z1366 u28 28),(R Z2642 u123 123),Z3826,(R Z1366 u28 28)⟩⟩,⟨⟨Z660,(R Z1655 u92 92),(R Z2885 u64 64),Z3981⟩,⟨Z972,Z2031,(R Z3181 u64 64),Z4058⟩,⟨Z1182,Z2413,Z3525,Z4146⟩,⟨Z1504,(R u60 Z2661 60),Z3868,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1512,Z2674,Z3879⟩,⟨Z724,(R u37 (R u1 Z1666 1) 37),Z2900,Z3986⟩,⟨Z985,(R Z2059 u100 100),(R Z3209 u122 122),Z4064⟩,⟨Z1194,Z2418,Z3566,Z4152⟩⟩,⟨⟨(R u65 Z129 65),Z1559,Z2765,Z3908⟩,⟨Z791,Z1808,(R u57 Z2925 57),Z4006⟩,⟨(R Z1041 u92 92),(R (R Z2220 u108 108) u123 123),(R Z3262 u123 123),Z4084⟩,⟨Z1223,(R Z2487 u108 108),Z3635,Z1223⟩⟩,⟨⟨Z400,Z1584,Z2806,(R Z3951 u78 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3000 57) 60),Z4026⟩,⟨(R u21 Z1081 21),Z2332,Z3321,(R Z4104 u100 100)⟩,⟨(R (R Z1309 u10 10) u28 28),(R Z2591 u122 122),Z3776,(R (R Z1309 u10 10) u28 28)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z1628 u28 28) u64 64),Z2851,Z3968⟩,⟨Z941,(R u101 Z1986 101),(R u57 Z3118 57),(R Z4045 u90 90)⟩,⟨(R u21 Z1143 21),Z2390,Z3501,Z4132⟩,⟨(R (R Z1392 u92 92) u123 123),(R u60 Z2649 60),Z3835,(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1517,(R (R Z2697 u100 100) u124 124),Z3883⟩,⟨Z747,(R u101 (R u65 Z1692 65) 101),Z2907,Z3991⟩,⟨Z1001,(R Z2086 u42 42),Z3228,Z4069⟩,⟨Z1200,Z2426,Z3574,Z4158⟩⟩,⟨⟨(R u76 Z172 76),Z1563,Z2776,Z3914⟩,⟨Z812,(R Z1814 u100 100),(R u121 Z2940 121),Z4010⟩,⟨(R u85 Z1060 85),(R u60 (R u44 Z2240 44) 60),Z3294,Z4088⟩,⟨Z1228,(R u121 Z2516 121),Z3663,Z1228⟩⟩,⟨⟨Z524,Z1588,Z2815,(R Z3955 u78 78)⟩,⟨Z883,(R u37 Z1911 37),(R u57 Z3010 57),Z4032⟩,⟨(R u85 Z1104 85),Z2345,Z3327,(R Z4108 u100 100)⟩,⟨(R Z1313 u10 10),Z2615,Z3787,(R Z1313 u10 10)⟩⟩,⟨⟨Z558,Z1634,Z2858,Z3973⟩,⟨Z954,(R u101 Z1997 101),(R u121 Z3138 121),Z4050⟩,⟨(R u85 Z1157 85),Z2399,Z3512,Z4136⟩,⟨Z1470,Z2653,Z3859,Z1470⟩⟩⟩,⟨⟨⟨Z113,Z1524,(R u37 (R u21 Z2719 21) 37),Z3897⟩,⟨Z772,Z1712,Z2911,Z3997⟩,⟨Z1021,(R u106 (R u74 Z2152 74) 106),(R Z3235 u64 64),Z4073⟩,⟨Z1214,Z2432,Z3596,Z4163⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1570,Z2792,(R Z3942 u78 78)⟩,⟨(R u76 Z822 76),(R u101 Z1890 101),(R u121 Z2944 121),Z4016⟩,⟨(R u85 Z1066 85),(R u101 Z2304 101),Z3304,Z4093⟩,⟨Z1232,Z2562,Z3703,Z1232⟩⟩,⟨⟨Z531,Z1597,Z2837,(R Z3960 u78 78)⟩,⟨Z901,(R u101 Z1934 101),(R u57 Z3014 57),(R Z4036 u90 90)⟩,⟨(R u85 Z1110 85),Z2358,Z3339,(R Z4113 u100 100)⟩,⟨(R Z1363 u28 28),Z2626,Z3816,(R Z1363 u28 28)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1647,(R Z2880 u64 64),Z3977⟩,⟨Z969,Z2028,Z3158,Z4055⟩,⟨(R u85 Z1168 85),Z2409,Z3521,Z4141⟩,⟨(R u85 Z1487 85),Z2657,Z3863,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1551 u78 78) u90 90),(R u101 (R u85 Z2745 85) 101),(R Z3901 u90 90)⟩,⟨Z780,(R (R Z1761 u66 66) u100 100),(R u57 Z2918 57),Z4001⟩,⟨(R Z1037 u92 92),(R u44 Z2175 44),Z3257,Z4078⟩,⟨Z1219,(R Z2482 u108 108),Z3615,Z1219⟩⟩,⟨⟨Z332,Z1579,Z2796,(R Z3946 u78 78)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u60 (R u57 Z2950 57) 60),Z4021⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2317 101),(R Z3312 u124 124),Z4099⟩,⟨(R u57 Z1245 57),Z2583,Z3762,(R u57 Z1245 57)⟩⟩,⟨⟨(R u76 Z544 76),Z1603,Z2841,(R Z3964 u90 90)⟩,⟨(R (R Z930 u66 66) u90 90),(R u37 Z1960 37),(R u57 Z3106 57),(R Z4041 u90 90)⟩,⟨(R u21 Z1131 21),Z2369,Z3427,Z4127⟩,⟨Z1379,(R Z2644 u123 123),Z3828,Z1379⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z1656,Z2887,Z3982⟩,⟨Z980,Z2045,Z3204,Z4059⟩,⟨Z1187,Z2414,Z3540,Z4147⟩,⟨Z1506,(R u60 Z2662 60),Z3873,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1513,Z2677,Z3880⟩,⟨Z728,(R u37 (R u1 Z1672 1) 37),Z2903,Z3987⟩,⟨Z988,(R Z2060 u100 100),(R Z3210 u122 122),Z4065⟩,⟨Z1196,Z2420,Z3568,Z4153⟩⟩,⟨⟨(R u65 Z130 65),Z1560,Z2766,Z3910⟩,⟨Z793,Z1809,(R u57 Z2927 57),Z4007⟩,⟨(R u21 Z1044 21),(R (R Z2221 u108 108) u123 123),(R Z3263 u123 123),Z4085⟩,⟨Z1225,Z2488,Z3639,Z1225⟩⟩,⟨⟨Z404,Z1585,Z2811,(R Z3952 u78 78)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,(R u60 (R u57 Z3001 57) 60),Z4027⟩,⟨(R u21 Z1083 21),Z2339,Z3322,(R Z4105 u100 100)⟩,⟨(R Z1310 u28 28),(R Z2592 u122 122),Z3780,(R Z1310 u28 28)⟩⟩,⟨⟨Z555,(R (R Z1629 u28 28) u64 64),Z2852,(R Z3969 u100 100)⟩,⟨Z943,(R u101 Z1987 101),(R u57 Z3124 57),(R Z4046 u90 90)⟩,⟨(R u21 Z1144 21),Z2392,Z3505,Z4133⟩,⟨(R Z1393 u123 123),Z2650,Z3841,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1518,(R (R Z2698 u100 100) u124 124),Z3884⟩,⟨Z749,(R u101 (R u65 Z1698 65) 101),Z2908,Z3992⟩,⟨(R Z1011 u28 28),(R u121 (R u106 Z2093 106) 121),(R Z3232 u64 64),Z4070⟩,⟨Z1202,Z2427,Z3579,Z4159⟩⟩,⟨⟨Z173,Z1565,Z2778,Z3916⟩,⟨Z813,Z1822,(R u121 Z2941 121),Z4013⟩,⟨(R u85 Z1062 85),Z2276,Z3298,Z4089⟩,⟨Z1229,Z2537,Z3665,Z1229⟩⟩,⟨⟨Z528,Z1589,Z2823,(R Z3956 u78 78)⟩,⟨Z894,(R u37 Z1913 37),(R u57 Z3011 57),Z4033⟩,⟨(R u85 Z1106 85),Z2349,Z3328,(R Z4109 u100 100)⟩,⟨(R (R Z1314 u10 10) u28 28),Z2616,Z3789,(R (R Z1314 u10 10) u28 28)⟩⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z1640,Z2859,Z3974⟩,⟨Z957,(R u101 Z1998 101),(R u121 Z3143 121),Z4051⟩,⟨(R u85 Z1159 85),Z2401,Z3515,Z4137⟩,⟨(R u85 Z1475 85),Z2654,Z3860,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1530,(R u37 (R u21 Z2720 21) 37),Z3898⟩,⟨Z775,Z1728,(R u57 Z2914 57),Z3998⟩,⟨Z1022,(R u106 (R u74 Z2161 74) 106),(R Z3236 u64 64),Z4074⟩,⟨Z1215,Z2434,Z3602,Z4164⟩⟩,⟨⟨Z308,Z1571,Z2793,(R Z3943 u78 78)⟩,⟨Z823,(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4017 u90 90)⟩,⟨(R u85 Z1068 85),(R u101 Z2310 101),Z3305,Z4094⟩,⟨Z1235,Z2563,Z3742,Z1235⟩⟩,⟨⟨Z532,Z1598,Z2838,Z3961⟩,⟨Z903,(R u101 Z1936 101),(R u57 Z3015 57),(R Z4037 u90 90)⟩,⟨(R u85 Z1111 85),(R u106 Z2361 106),Z3341,Z4124⟩,⟨(R Z1364 u28 28),Z2630,Z3820,(R Z1364 u28 28)⟩⟩,⟨⟨Z621,(R Z1653 u92 92),(R Z2881 u64 64),Z3979⟩,⟨Z970,Z2029,(R Z3179 u64 64),Z4056⟩,⟨(R u85 Z1170 85),Z2411,Z3522,Z4143⟩,⟨Z1500,(R u60 Z2658 60),Z3864,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1553,(R u101 (R u85 Z2746 85) 101),Z3904⟩,⟨Z781,Z1765,(R u57 Z2919 57),Z4002⟩,⟨Z1038,(R u44 Z2177 44),(R Z3258 u123 123),(R Z4079 u100 100)⟩,⟨Z1220,(R Z2483 u108 108),Z3616,Z1220⟩⟩,⟨⟨Z335,Z1580,Z2797,(R Z3947 u78 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R u57 Z2951 57),(R Z4022 u100 100)⟩,⟨Z1076,(R u101 Z2320 101),(R Z3313 u124 124),Z4100⟩,⟨(R u57 Z1251 57),Z2586,Z3763,(R u57 Z1251 57)⟩⟩,⟨⟨(R u76 Z545 76),Z1605,Z2842,Z3965⟩,⟨(R (R Z933 u66 66) u90 90),(R u37 Z1970 37),(R u57 Z3111 57),(R Z4042 u90 90)⟩,⟨(R u21 Z1133 21),(R u106 Z2372 106),Z3467,Z4128⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z2646 u123 123),Z3829,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),(R Z1657 u92 92),Z2888,(R Z3983 u90 90)⟩,⟨Z982,Z2051,(R Z3205 u122 122),Z4060⟩,⟨Z1188,Z2415,Z3545,Z4148⟩,⟨Z1507,(R u60 Z2664 60),Z3874,Z1507⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
