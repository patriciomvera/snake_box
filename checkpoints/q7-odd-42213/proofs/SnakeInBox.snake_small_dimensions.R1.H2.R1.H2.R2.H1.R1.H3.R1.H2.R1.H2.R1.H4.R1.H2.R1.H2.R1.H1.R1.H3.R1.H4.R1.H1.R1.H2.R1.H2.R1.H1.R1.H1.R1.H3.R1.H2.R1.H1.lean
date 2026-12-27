import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 123159664394326) (lf 125906229469349) (lf 125906229469349)) (lf 7896134315035445444742) (lf 12986944728738600452128)) (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 6376005711) (lf 66527500738633)) (node (node (lf 46731190542357) (lf 9664552976) (lf 46731190542357) (lf 46731190542357)) (lf 33538661720085) (lf 117112149942421) (lf 130857454665904)) (node (node (lf 981886983952629915) (lf 16643981347) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819226783) (lf 6241869909) (lf 2089087))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 96218610196615) (lf 136354743648356) (lf 96218610196615) (lf 96218610196615)) (lf 119311039013063) (lf 1876069)) (node (node (lf 9887797121270329483268) (lf 3309933) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 14966972559) (lf 15638241449)) (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (lf 12752142502) (lf 122610110881991) (lf 2007219)) (node (node (lf 990895282651873428) (lf 13087703092) (lf 990895282651873428) (lf 990895282651873428)) (lf 565315) (lf 123709890863261) (lf 8658034785))) (node (node (node (lf 1543577607) (lf 3490121) (lf 1543577607) (lf 1543577607)) (lf 3288670217) (lf 647235) (lf 8707908163813707907236)) (node (node (lf 113810124972175) (lf 3424633) (lf 113810124972175) (lf 113810124972175)) (lf 26941055115281) (lf 123709085556937) (lf 1941613)) (node (node (lf 47830433718279) (lf 126454307012636) (lf 47830433718279) (lf 47830433718279)) (lf 12819325083) (lf 136903762043033) (lf 8121147479)) (node (node (lf 104464276209806) (lf 14362894422) (lf 104464276209806) (lf 104464276209806)) (lf 97926681079912863791333380) (lf 69825364451415) (lf 3326221))) (node (node (node (lf 40133315338247) (lf 3359063) (lf 40133315338247) (lf 40133315338247)) (lf 368675) (lf 6241755205) (lf 131407277777063)) (node (node (lf 936845489248256136) (lf 3441023) (lf 936845489248256136) (lf 936845489248256136)) (lf 1466419) (lf 102157552558725185994768402) (lf 17114718439)) (node (node (lf 118757524668552) (lf 10604077086) (lf 118757524668552) (lf 118757524668552)) (lf 12685058205) (lf 1794139) (lf 1007675)) (node (node (lf 303139) (lf 117661166649416) (lf 303139) (lf 303139)) (lf 56630687899719) (lf 140202699579599) (lf 3440925)))) (node (node (node (node (lf 286727) (lf 3178801) (lf 286727) (lf 286727)) (node (lf 125905692565637) (lf 15772336214) (lf 125905692565637) (lf 125905692565637)) (lf 44535120453701) (lf 12987084341976316379168)) (node (node (lf 92919001391241) (lf 3391845) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 7449731143) (lf 15638257893)) (node (node (lf 46731190509573) (lf 85772107743256) (lf 46731190509573) (lf 46731190509573)) (lf 134702322458773) (lf 8117540287063797563540) (lf 974931)) (node (node (lf 33537319477275) (lf 13087604776) (lf 33537319477275) (lf 33537319477275)) (lf 140200551866527) (lf 53332555767837) (lf 115457138711704186634616894))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 136354877866086) (lf 127004935774343) (lf 127004935774343)) (lf 119310502125705) (lf 59930430971941)) (node (node (lf 112711552868493) (lf 3260783) (lf 112711552868493) (lf 112711552868493)) (lf 91277957943850287122137102) (lf 53331750412361) (lf 16712016073)) (node (node (lf 117110136316053) (lf 139648178307096) (lf 117110136316053) (lf 117110136316053)) (lf 8120508441) (lf 118761685926086) (lf 1859795)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (lf 1614019) (lf 1008927827197264028) (lf 3227907))) (node (node (node (lf 2617368583) (lf 3260747) (lf 2617368583) (lf 2617368583)) (lf 92919941079177) (lf 1794253) (lf 1892455)) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 14027432081) (lf 13429720636300764741676)) (node (node (lf 1253401) (lf 139648446742556) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 136903762026697) (lf 2039929)) (node (node (lf 122058542669966) (lf 15302418532) (lf 122058542669966) (lf 122058542669966)) (lf 125908377215173) (lf 69825364418591) (lf 3178773))) (node (node (node (lf 22541666230281) (lf 3490135) (lf 22541666230281) (lf 22541666230281)) (lf 876591) (lf 14027432133) (lf 1071984270166999238)) (node (node (lf 1812111379) (lf 83572547584016) (lf 1812111379) (lf 1812111379)) (lf 1482931) (lf 14698602707) (lf 17114718383)) (node (node (lf 118757524668552) (lf 11274616867) (lf 118757524668552) (lf 118757524668552)) (lf 1564735) (lf 14832853203) (lf 17114816699)) (node (node (lf 1351717) (lf 13422649416) (lf 1351717) (lf 1351717)) (lf 56630687883271) (lf 9371954918371161194702) (lf 3211553)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026919682362613892) (lf 126458870415456) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12101424440460528091144) (lf 123709958095064)) (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611185293) (lf 100949364644900102929432590) (lf 16712016103)) (node (node (lf 83418980732527781374738436) (lf 98966247473176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1098977826827436180) (lf 9003002018649834291348) (lf 1007667)) (node (node (lf 85837127537679366701088780) (lf 123156577386536) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819341489) (lf 51132995575837) (lf 140204511707358))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583082487942) (lf 17046683755) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119310502109321) (lf 13134550210374361710628)) (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 53331750395921) (lf 893035)) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (lf 4094124083) (lf 119311441764553) (lf 16712114405)) (node (node (lf 34636696870935) (lf 15772057652) (lf 34636696870935) (lf 34636696870935)) (lf 1613893) (lf 53332690034775) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (lf 97318121808009) (lf 1925327) (lf 61029808365639)) (node (node (lf 82209907429036952849072140) (lf 3391869) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686313) (lf 15101206673) (lf 1067481769849749676)) (node (node (lf 2214797335) (lf 10603749406) (lf 2214797335) (lf 2214797335)) (lf 4094074925) (lf 123709622395033) (lf 136905574121688)) (node (node (lf 53328528793629) (lf 1925187) (lf 53328528793629) (lf 53328528793629)) (lf 125907840311429) (lf 140202833862875) (lf 3162391))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532077) (lf 15906480325) (lf 1071983720075411622)) (node (node (lf 12013707411) (lf 98965710602256) (lf 12013707411) (lf 12013707411)) (lf 1466515) (lf 1744981) (lf 16040960209)) (node (node (lf 50029859676187) (lf 13422362659) (lf 50029859676187) (lf 50029859676187)) (lf 1432213954964701214) (lf 16846151899) (lf 8658051133)) (node (node (lf 55528088969221) (lf 117661971955796) (lf 55528088969221) (lf 55528088969221)) (lf 127007486189767) (lf 9371954918370892693662) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 12101532530700077006856) (lf 6913040483)) (node (node (lf 15944059559941) (lf 3506535) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 14966972615) (lf 136904835915945)) (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 12752142502) (lf 12618104422856248672278) (lf 13651140118577370775602)) (node (node (lf 85837127663781805736230924) (lf 15771959336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12752224432) (lf 123709890977949) (lf 1148555359906676926))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (lf 3288670247) (lf 8560226109437932765320) (lf 130307497681093)) (node (node (lf 9961593105863934074886) (lf 3506547) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 123709085573321) (lf 1941739)) (node (node (lf 17044108140563) (lf 116558702215196) (lf 17044108140563) (lf 17044108140563)) (lf 12819341499) (lf 136904298930391) (lf 16443547829)) (node (node (lf 86441664369572614550798358) (lf 13423370312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 46734143692805) (lf 69825498701911) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957412) (lf 5436448837) (lf 108203214755541699262988326)) (node (node (lf 114908697059465) (lf 3539325) (lf 114908697059465) (lf 114908697059465)) (lf 11879653521) (lf 6107603027) (lf 69826438094895)) (node (node (lf 2214797321) (lf 117658348077086) (lf 2214797321) (lf 2214797321)) (lf 12685107381) (lf 8265118743802991411352) (lf 16712007896)) (node (node (lf 53328528777241) (lf 16644595832) (lf 53328528777241) (lf 53328528777241)) (lf 8412670170696942895236) (lf 140202833862815) (lf 3375385))) (node (node (node (lf 110511187370119) (lf 3375457) (lf 110511187370119) (lf 110511187370119)) (lf 1925307) (lf 15906480269) (lf 57731273498665)) (node (node (lf 46730922074131) (lf 117657408552976) (lf 46730922074131) (lf 46730922074131)) (lf 29140480991253) (lf 1531274456545771540) (lf 130857723298000)) (node (node (lf 120407194837147) (lf 15301640227) (lf 120407194837147) (lf 120407194837147)) (lf 17114325179) (lf 1810525) (lf 1711438235333132348)) (node (node (lf 99517413531813) (lf 14227955796) (lf 99517413531813) (lf 99517413531813)) (lf 127007083520135) (lf 53332690051105) (lf 3457321))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 125905424130181) (lf 125358687682646) (lf 125905424130181) (lf 125905424130181)) (lf 8486430125394151096454) (lf 12987084341976450695200)) (node (node (lf 92919001325701) (lf 3539297) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 7449747535) (lf 66527500738601)) (node (node (lf 29138736029701) (lf 15771762704) (lf 29138736029701) (lf 29138736029701)) (lf 11363464594523139899412) (lf 121510599237829) (lf 129757943038128)) (node (node (lf 981886983818403986) (lf 17046683683) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325167) (lf 51133398294557) (lf 70927023726687))) (node (node (node (lf 2483101701) (lf 3178813) (lf 2483101701) (lf 2483101701)) (node (lf 127005338443943) (lf 139653278580836) (lf 127005338443943) (lf 127005338443943)) (lf 128107132035271) (lf 59930162520133)) (node (node (lf 86321394720901) (lf 3342701) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 16040714383) (lf 136904835899593)) (node (node (lf 117108525703317) (lf 10201423896) (lf 117108525703317) (lf 117108525703317)) (lf 3557105689) (lf 122609976631495) (lf 2056419)) (node (node (lf 990895282651873420) (lf 109963242962996) (lf 990895282651873420) (lf 990895282651873420)) (lf 581699) (lf 121510330736797) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (lf 7046832169) (lf 12175328519692063703106) (lf 9003056068993060733092)) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (lf 1369121227842879528) (lf 14027432137) (lf 7315693645)) (node (node (lf 47830836371475) (lf 10469859356) (lf 47830836371475) (lf 47830836371475)) (lf 16845889723) (lf 123709622493385) (lf 8523800679)) (node (node (lf 122056462254222) (lf 15033172035) (lf 122056462254222) (lf 122056462254222)) (lf 117111747322053) (lf 52232909938719) (lf 3293455))) (node (node (node (lf 40133852209159) (lf 3408215) (lf 40133852209159) (lf 40133852209159)) (lf 483373) (lf 7315497029) (lf 128108608413863)) (node (node (lf 936845489248239752) (lf 3473791) (lf 936845489248239752) (lf 936845489248239752)) (lf 3959857203) (lf 14430150867) (lf 16040911055)) (node (node (lf 14496768148) (lf 15771877406) (lf 14496768148) (lf 14496768148)) (lf 12684992669) (lf 6376104027) (lf 8523833435)) (node (node (lf 319523) (lf 123158724870216) (lf 319523) (lf 319523)) (lf 47833655336967) (lf 122609976598687) (lf 3522845)))) (node (node (node (node (lf 548871) (lf 3211569) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 136353804124246) (lf 125906229436549) (lf 125906229436549)) (lf 57729796874311) (lf 123710025212121)) (node (node (lf 110511187435657) (lf 3424613) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 5302181903) (lf 136904835916005)) (node (node (lf 46732801187861) (lf 86871619387416) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 9003002018649834406036) (lf 974899)) (node (node (lf 33537051025429) (lf 109962437656616) (lf 33537051025429) (lf 33537051025429)) (lf 12819226783) (lf 6510321741) (lf 115457138711704186097745982))) (node (node (node (lf 9463472261) (lf 3309887) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 139653412798566) (lf 11745419399) (lf 11745419399)) (lf 128106595147913) (lf 59930162274341)) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 44535523123217) (lf 16712016041)) (node (node (lf 99516339626117) (lf 86871887822876) (lf 99516339626117) (lf 99516339626117)) (lf 171531867422760) (lf 122060287959238) (lf 1859763)) (node (node (lf 34636831121435) (lf 125356405981236) (lf 34636831121435) (lf 34636831121435)) (lf 1630403) (lf 995415378645057692) (lf 3252619))) (node (node (node (lf 4764852231) (lf 3293515) (lf 4764852231) (lf 4764852231)) (lf 97318121824393) (lf 1925325) (lf 61029942616135)) (node (node (lf 44531361898505) (lf 3187075) (lf 44531361898505) (lf 44531361898505)) (lf 11879702673) (lf 15101206729) (lf 15906676941)) (node (node (lf 18143619768341) (lf 10603487262) (lf 18143619768341) (lf 18143619768341)) (lf 33539064504349) (lf 119311307448473) (lf 8121147497)) (node (node (lf 999903581552459918) (lf 15435874371) (lf 999903581552459918) (lf 999903581552459918)) (lf 117111478853765) (lf 69825364353055) (lf 3227925))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 40133852274697) (lf 40133852274697)) (lf 876603) (lf 14832771277) (lf 1071984270166999206)) (node (node (lf 3422724115) (lf 85771570872336) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 14430134419) (lf 140203773452495)) (node (node (lf 1269787) (lf 12080021539) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 16846135515) (lf 16846119099)) (node (node (lf 55528357437477) (lf 15772221512) (lf 55528357437477) (lf 55528357437477)) (lf 98530627489893313900199942) (lf 8265145767599913156766) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049348) (lf 15033262176) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 99135754491495030974873608) (lf 123709958095056)) (node (node (lf 7379382255801213173892) (lf 3408231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 14027448519) (lf 15638257865)) (node (node (lf 86321931657363) (lf 10201096216) (lf 86321931657363) (lf 86321931657363)) (lf 9002857884217955877012) (lf 1761367) (lf 811091)) (node (node (lf 85837127663781805736280084) (lf 125355600674856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12752224432) (lf 6241820701) (lf 140204511707326))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 17047576702) (lf 1384489) (lf 1384489)) (lf 119311039013001) (lf 13134568224772871192612)) (node (node (lf 17043571204103) (lf 3359091) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 53331750363153) (lf 909419)) (node (node (lf 6641530511650192507012) (lf 10469531676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228341811) (lf 136903762043093) (lf 16712114389)) (node (node (lf 52228882915351) (lf 136351522422836) (lf 52228882915351) (lf 52228882915351)) (lf 46734412161093) (lf 69825498701915) (lf 3416479))) (node (node (node (lf 9597689991) (lf 3277139) (lf 9597689991) (lf 9597689991)) (lf 128104447385737) (lf 1794243) (lf 61029808136231)) (node (node (lf 82209907429036952849072136) (lf 3416479) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686289) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 1677910025) (lf 13087522846) (lf 1677910025) (lf 1677910025)) (lf 4094074909) (lf 136904298930329) (lf 16712106216)) (node (node (lf 53328528793625) (lf 1597547) (lf 53328528793625) (lf 53328528793625)) (lf 125908377182341) (lf 123710025162959) (lf 3211543))) (node (node (node (lf 84122371432583) (lf 3178845) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 13758931085) (lf 1908841)) (node (node (lf 14161191059) (lf 13087408144) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 51132995510293) (lf 16040927409)) (node (node (lf 10404369013426501148690) (lf 14227767331) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1432213954964602910) (lf 14967070875) (lf 8255283293)) (node (node (lf 55528894341157) (lf 123159530176596) (lf 55528894341157) (lf 55528894341157)) (lf 113812943986823) (lf 9371950412022486253726) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 56627600613383) (lf 126459138850916) (lf 56627600613383) (lf 56627600613383)) (lf 119310502125765) (lf 106993846205060452603936802)) (node (node (lf 24740152582149) (lf 3539303) (lf 24740152582149) (lf 24740152582149)) (lf 8707709976289488437388) (lf 16040714439) (lf 128108608430249)) (node (node (lf 117108525670547) (lf 117657945423896) (lf 117108525670547) (lf 117108525670547)) (lf 1556658) (lf 12618104419007622332438) (lf 2056437)) (node (node (lf 103914386137229) (lf 136350717116456) (lf 103914386137229) (lf 103914386137229)) (lf 1556656) (lf 121510733455517) (lf 8658083961))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (lf 2751782921) (lf 8560262138234951729288) (lf 128108474179749)) (node (node (lf 87420906365063) (lf 3252619) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 14027448521) (lf 1958123)) (node (node (lf 47830433718291) (lf 117658213859356) (lf 47830433718291) (lf 47830433718291)) (lf 12685107379) (lf 123709622509721) (lf 16443416757)) (node (node (lf 86441664369572614550798350) (lf 14227767363) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 55530236715013) (lf 53332690001951) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3473749) (lf 13355835527) (lf 13355835527)) (lf 1044928033423917192) (lf 6241787981) (lf 108203214782563847118569510)) (node (node (lf 792713258540826760) (lf 3359103) (lf 792713258540826760) (lf 792713258540826760)) (lf 1450153) (lf 5704933395) (lf 13503584176538450182222)) (node (node (lf 10330320810210796666888) (lf 123155906297886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685107357) (lf 9150593986187843240088) (lf 2056315)) (node (node (lf 53328528777233) (lf 17046683715) (lf 53328528777233) (lf 53328528777233)) (lf 8412670172895966150788) (lf 140202699612375) (lf 3408153))) (node (node (node (lf 110512261111943) (lf 3408225) (lf 110512261111943) (lf 110512261111943)) (lf 128655344124076) (lf 8707854109071898083468) (lf 66527500755017)) (node (node (lf 46731190509587) (lf 123154966773776) (lf 46731190509587) (lf 46731190509587)) (lf 4094074917) (lf 1531270608053633044) (lf 130857723297968)) (node (node (lf 120407060603027) (lf 15435874339) (lf 120407060603027) (lf 120407060603027)) (lf 1564847) (lf 53332555817045) (lf 1711438235333001276)) (node (node (lf 95119098552453) (lf 15772319828) (lf 95119098552453) (lf 95119098552453)) (lf 127008023109831) (lf 70925010329681) (lf 3522857))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 126458199326806) (lf 99517413499013) (lf 99517413499013)) (lf 8486466157489704943750) (lf 106390194929471084095471648)) (node (node (lf 110511187370117) (lf 3309923) (lf 110511187370117) (lf 110511187370117)) (lf 7315234829) (lf 5436465167) (lf 57731139051561)) (node (node (lf 46730922074117) (lf 136349106503696) (lf 46730922074117) (lf 46730922074117)) (lf 103915996881045) (lf 121510330671253) (lf 1007735)) (node (node (lf 981886983952621714) (lf 98967321215016) (lf 981886983952621714) (lf 981886983952621714)) (lf 17114325151) (lf 53332555767885) (lf 115457138711704186634747998))) (node (node (node (lf 2483134469) (lf 3326269) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 15435915366) (lf 11342766215) (lf 11342766215)) (lf 114912455614601) (lf 59930162520101)) (node (node (lf 95118293082253) (lf 3211631) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 8781650092566125265038) (lf 136904835899561)) (node (node (lf 99516071190661) (lf 15771828248) (lf 99516071190661) (lf 99516071190661)) (lf 8120606761) (lf 999917878962176198) (lf 2056403)) (node (node (lf 8117414155484147122316) (lf 116560312827956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 680003) (lf 1008927827197329612) (lf 3187075))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (lf 89464347790445215167578120) (lf 1695949) (lf 9003074083391570215076)) (node (node (lf 927837190414786694) (lf 3473785) (lf 927837190414786694) (lf 927837190414786694)) (lf 1369121227842879504) (lf 15101206733) (lf 7315693613)) (node (node (lf 47830836371463) (lf 15771861020) (lf 47830836371463) (lf 47830836371463)) (lf 12550824091) (lf 136904298930389) (lf 8523800663)) (node (node (lf 122058542669978) (lf 15033983072) (lf 122058542669978) (lf 122058542669978)) (lf 125907840344261) (lf 69825364451359) (lf 3440913))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 13745036271621) (lf 13745036271621)) (lf 876589) (lf 7315628109) (lf 127008828350631)) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 14698586323) (lf 16040911023)) (node (node (lf 118757524668552) (lf 136350046027806) (lf 118757524668552) (lf 118757524668552)) (lf 103915996946589) (lf 104576584825608357357961242) (lf 8523833403)) (node (node (lf 417827) (lf 125357748158536) (lf 417827) (lf 417827)) (lf 56629748359175) (lf 140202699579551) (lf 3440927)))) (node (node (node (node (lf 286739) (lf 3277107) (lf 286739) (lf 286739)) (node (lf 810742502202318980) (lf 139652339056726) (lf 810742502202318980) (lf 810742502202318980)) (lf 57729796874309) (lf 123710025179345)) (node (node (lf 110512261177481) (lf 3457381) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 7449862223) (lf 128108608659657)) (node (node (lf 46732801122309) (lf 10200834072) (lf 46732801122309) (lf 46732801122309)) (lf 1098981675319574692) (lf 9002984002601856041108) (lf 1007715)) (node (node (lf 33537319477269) (lf 116559507521576) (lf 33537319477269) (lf 33537319477269)) (lf 17114325167) (lf 6510321693) (lf 115457138711701987074490430))) (node (node (node (lf 10000343173) (lf 3326271) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 16643981419) (lf 15503581351) (lf 15503581351)) (lf 119311039013061) (lf 13134568226422340206660)) (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 53331750412305) (lf 15638012073)) (node (node (lf 117108525670533) (lf 10469269532) (lf 117108525670533) (lf 117108525670533)) (lf 1531963) (lf 122060220809414) (lf 1728691)) (node (node (lf 34636831121431) (lf 126455917625396) (lf 34636831121431) (lf 34636831121431)) (lf 1728707) (lf 1008927826794610844) (lf 3293443))) (node (node (node (lf 2617434119) (lf 3342667) (lf 2617434119) (lf 2617434119)) (lf 128104984289447) (lf 1695939) (lf 61029942616103)) (node (node (lf 82208726765350394861289480) (lf 3219847) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1450159) (lf 123709085524113) (lf 15906676909)) (node (node (lf 1677910037) (lf 92369580261406) (lf 1677910037) (lf 1677910037)) (lf 4094124085) (lf 136903762026649) (lf 8658034793)) (node (node (lf 18144022470681) (lf 15436636262) (lf 18144022470681) (lf 18144022470681)) (lf 125907571875973) (lf 105785658223678075989245982) (lf 3277077))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 15906513101) (lf 1044962122311188646)) (node (node (lf 1812127763) (lf 86871082516496) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 14698569875) (lf 140203773452463)) (node (node (lf 17044376608787) (lf 548899) (lf 17044376608787) (lf 17044376608787)) (lf 69823216607263) (lf 14832853147) (lf 1144052309766652090)) (node (node (lf 29139809902597) (lf 136352864600136) (lf 29139809902597) (lf 29139809902597)) (lf 98531217785703672605851654) (lf 9371954918371161194654) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 15772418144) (lf 1368103) (lf 1368103)) (lf 12101532526851584983048) (lf 123709958062288)) (node (node (lf 7379454313395251101828) (lf 3424615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992653) (lf 14966989007) (lf 15638257833)) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (lf 1098981675319459988) (lf 12618104422856248672326) (lf 811059)) (node (node (lf 85837127663781805736280076) (lf 126455112319016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12752224432) (lf 105180088500219139439820828) (lf 140204511576254))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 139654620758136) (lf 2751782949) (lf 2751782949)) (lf 8560262142083443769540) (lf 13134568226422339960868)) (node (node (lf 25840603766799) (lf 3391859) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 12396576851988690042896) (lf 876643)) (node (node (lf 7822122132367603810436) (lf 13087506460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228341787) (lf 119311441764505) (lf 16712114357)) (node (node (lf 34636696870927) (lf 139650057355316) (lf 34636696870927) (lf 34636696870927)) (lf 55530505183301) (lf 53332690034719) (lf 3449251))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (lf 128104984289417) (lf 1925339) (lf 108203214782563847118798918)) (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450157) (lf 1728595) (lf 69826438291535)) (node (node (lf 2214797333) (lf 109961766567966) (lf 2214797333) (lf 2214797333)) (lf 4094009373) (lf 136903761928345) (lf 16712106200)) (node (node (lf 53328528793617) (lf 1925315) (lf 53328528793617) (lf 53328528793617)) (lf 7822338331541218279556) (lf 140202833862871) (lf 3277079))) (node (node (node (lf 92918464454791) (lf 3211615) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 15906611405) (lf 66527500755045)) (node (node (lf 945853788618653843) (lf 109960827043856) (lf 945853788618653843) (lf 945853788618653843)) (lf 3557187621) (lf 1531274456545771588) (lf 16040730801)) (node (node (lf 87421711769747) (lf 14362001443) (lf 87421711769747) (lf 87421711769747)) (lf 1564859) (lf 16846119067) (lf 8255283261)) (node (node (lf 55528894275589) (lf 125358553464916) (lf 55528894275589) (lf 55528894275589)) (lf 127008023060679) (lf 1843297) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 15301697636) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 128106595147973) (lf 15504023779)) (node (node (lf 24740957921293) (lf 3178861) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 13893165199) (lf 16712016101)) (node (node (lf 117110136283283) (lf 123155503644696) (lf 117110136283283) (lf 117110136283283)) (lf 1458342) (lf 12618104422856248573974) (lf 2007267)) (node (node (lf 846763051944411276) (lf 139649252048936) (lf 846763051944411276) (lf 846763051944411276)) (lf 1540272) (lf 123709890928845) (lf 8658083937))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (lf 3288670245) (lf 8560262142083443769480) (lf 9003074085041039229124)) (node (node (lf 96216999387271) (lf 3375481) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 15101206735) (lf 1925347)) (node (node (lf 17044108140551) (lf 123155772080156) (lf 17044108140551) (lf 17044108140551)) (lf 12685107355) (lf 136903762043081) (lf 8523817079)) (node (node (lf 86441664369572614550765582) (lf 14228676692) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 55531042086981) (lf 69825498701903) (lf 3260681))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957384) (lf 7315529805) (lf 108203214782563297027211302)) (node (node (lf 936828446616682632) (lf 3383707) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879653521) (lf 6107619411) (lf 13503516619794991923246)) (node (node (lf 119307280490633) (lf 125354929586206) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665309) (lf 9150593986187843141784) (lf 1040507)) (node (node (lf 53328528744465) (lf 17047249022) (lf 53328528744465) (lf 53328528744465)) (lf 1630279) (lf 122610245099679) (lf 3522841))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 1695823) (lf 66527500754985)) (node (node (lf 46732801122323) (lf 125353990062096) (lf 46732801122323) (lf 46732801122323)) (lf 4094074901) (lf 12544200348022960848916) (lf 1071986469257216176)) (node (node (lf 102815008776339) (lf 876579) (lf 102815008776339) (lf 102815008776339)) (lf 1564831) (lf 6510321755) (lf 1711434935858593852)) (node (node (lf 125905692598437) (lf 136353669906516) (lf 125905692598437) (lf 125905692598437)) (lf 118211393151111) (lf 53332689952801) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3522863) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 14362173526) (lf 125906229502117) (lf 125906229502117)) (lf 1646665) (lf 12987084341976450596896)) (node (node (lf 110512261111941) (lf 3375461) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 6375989319) (lf 66527500509225)) (node (node (lf 46732801155093) (lf 139647641436176) (lf 46732801155093) (lf 46732801155093)) (lf 134702859460757) (lf 9003002018649834406084) (lf 974947)) (node (node (lf 1286173) (lf 11274838056) (lf 1286173) (lf 1286173)) (lf 17114325179) (lf 6510321749) (lf 115457138711704186634747966))) (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (node (lf 15503532199) (lf 15772467302) (lf 15503532199) (lf 15503532199)) (lf 128107668906183) (lf 59930430971973)) (node (node (lf 112710479126669) (lf 3244399) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 1712209) (lf 128108474212521)) (node (node (lf 117108257235077) (lf 136349643374616) (lf 117108257235077) (lf 117108257235077)) (lf 8120606745) (lf 122060287959250) (lf 2056371)) (node (node (lf 990895282651824268) (lf 117659824472116) (lf 990895282651824268) (lf 990895282651824268)) (lf 811075) (lf 1008927827197329564) (lf 3195139))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1543626759) (lf 1543626759)) (lf 97318121824421) (lf 1679555) (lf 9003074085041038983332)) (node (node (lf 927837191354310790) (lf 3506553) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702697) (lf 123709085556881) (lf 7315497005)) (node (node (lf 10256524826167014998022) (lf 136349911810076) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16845856923) (lf 123709622493337) (lf 7986798679)) (node (node (lf 999903581552459918) (lf 15301640259) (lf 999903581552459918) (lf 999903581552459918)) (lf 112713432342661) (lf 69825364418639) (lf 3522833))) (node (node (node (lf 40133852209157) (lf 3473751) (lf 40133852209157) (lf 40133852209157)) (lf 483375) (lf 7315496973) (lf 131407143297191)) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 11289668610479358230546) (lf 14295916691) (lf 17114718415)) (node (node (lf 14496768136) (lf 139648580960286) (lf 14496768136) (lf 14496768136)) (lf 851282596235411612) (lf 14967087323) (lf 17114816731)) (node (node (lf 811043) (lf 126457259802696) (lf 811043) (lf 811043)) (lf 56630687948871) (lf 140202699514015) (lf 3522847)))) (node (node (node (node (lf 548883) (lf 3309875) (lf 548883) (lf 548883)) (node (lf 1026915284316102788) (lf 125359358771296) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12101532530700077023300) (lf 123709890961617)) (node (node (lf 110512261243017) (lf 3506533) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 7449731087) (lf 128108608659625)) (node (node (lf 83417800140907063963435012) (lf 92369177608216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1098981675319574676) (lf 9003002017000365523092) (lf 1007699)) (node (node (lf 33537050976269) (lf 117659019165736) (lf 33537050976269) (lf 33537050976269)) (lf 17114325151) (lf 6241820749) (lf 115457101795695841518534718))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 16644923512) (lf 15503515783) (lf 15503515783)) (lf 114912455598217) (lf 13134568226422340206628)) (node (node (lf 918828891648401540) (lf 3342703) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 53331750395977) (lf 136904835670185)) (node (node (lf 117110136348821) (lf 92369446043676) (lf 117110136348821) (lf 117110136348821)) (lf 4228358203) (lf 123709622509781) (lf 1126034062429536434)) (node (node (lf 17044242358287) (lf 12080472116) (lf 17044242358287) (lf 17044242358287)) (lf 1859779) (lf 1826911) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3359055) (lf 4764917767) (lf 4764917767)) (lf 128104447402121) (lf 1794255) (lf 57731273252903)) (node (node (lf 82209907356971112272592904) (lf 3375485) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686313) (lf 14027399313) (lf 15906480301)) (node (node (lf 18143619768329) (lf 98966650126366) (lf 18143619768329) (lf 18143619768329)) (lf 4094124061) (lf 136904298930377) (lf 1693423836756623464)) (node (node (lf 18144022470673) (lf 876611) (lf 18144022470673) (lf 18144022470673)) (lf 125908377247941) (lf 123710025195735) (lf 3326229))) (node (node (node (lf 40134926082057) (lf 3440987) (lf 40134926082057) (lf 40134926082057)) (lf 1433773) (lf 14832738501) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 92368640737296) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 8043744303020015894674) (lf 9372022478413690945710)) (node (node (lf 32437673631771) (lf 1597475) (lf 32437673631771) (lf 32437673631771)) (lf 1432179320012783646) (lf 14967070931) (lf 8658051181)) (node (node (lf 55528894308389) (lf 139651399532616) (lf 55528894308389) (lf 55528894308389)) (lf 118211393167559) (lf 9371954918371161129118) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 25841275035655) (lf 136354475212896) (lf 25841275035655) (lf 25841275035655)) (lf 12101532530700077023240) (lf 123709823844560)) (node (node (lf 7379454317793297612932) (lf 3457383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906349229) (lf 16040730831) (lf 136904835915977)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 12819259559) (lf 12617996332616565440534) (lf 679987)) (node (node (lf 85837127663780156267462668) (lf 11275165736) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1556668) (lf 123709890978005) (lf 140203706269886))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 7969930299079227113608) (lf 128108474425509)) (node (node (lf 43432789811215) (lf 3424627) (lf 43432789811215) (lf 43432789811215)) (lf 12819226767) (lf 12396644407632502292496) (lf 1007723)) (node (node (lf 7822230220957683957892) (lf 109961632350236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 94905178124558541550665754) (lf 123709622509769) (lf 16443547861)) (node (node (lf 34636696838159) (lf 13422362691) (lf 34636696838159) (lf 34636696838159)) (lf 55531042054213) (lf 53332690001999) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 1053962173398220994) (lf 108203214782563847118798886)) (node (node (lf 114908697059469) (lf 3506557) (lf 114908697059469) (lf 114908697059469)) (lf 11879686289) (lf 5839167571) (lf 69826438291503)) (node (node (lf 1677893641) (lf 116558836432926) (lf 1677893641) (lf 1677893641)) (lf 11658617006051033448476) (lf 9150593986187843240136) (lf 136905574121688)) (node (node (lf 18143888220177) (lf 16643981379) (lf 18143888220177) (lf 18143888220177)) (lf 8412634141899923931268) (lf 123710025162911) (lf 3326231))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 92919001325703) (lf 92919001325703)) (lf 1925295) (lf 14832738445) (lf 57731273498697)) (node (node (lf 1220629) (lf 116557896908816) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 12544200348022960848916) (lf 15906513073)) (node (node (lf 102815008792731) (lf 15033172003) (lf 102815008792731) (lf 102815008792731)) (lf 12819325087) (lf 9224371956933029675162) (lf 1711438235333132380)) (node (node (lf 88253503491431971867082756) (lf 126458065109076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 118210990497927) (lf 53332690051153) (lf 3408169)))) (node (node (node (node (lf 106662426886276) (lf 3359035) (lf 106662426886276) (lf 106662426886276)) (node (lf 11745435815) (lf 15772450916) (lf 11745435815) (lf 11745435815)) (lf 110514274869385) (lf 1053968771944571074)) (node (node (lf 42333143965709) (lf 3260781) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 16040845519) (lf 15638241481)) (node (node (lf 86321931657349) (lf 125354526933016) (lf 86321931657349) (lf 86321931657349)) (lf 1556646) (lf 119311441748167) (lf 2007251)) (node (node (lf 990878240020267148) (lf 12080144436) (lf 990878240020267148) (lf 990878240020267148)) (lf 1597507) (lf 123709890928797) (lf 70927023808609))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (lf 2751766537) (lf 8560262142083443753096) (lf 9003074085041039229092)) (node (node (lf 96217938927759) (lf 3408249) (lf 96217938927759) (lf 96217938927759)) (lf 26941189333009) (lf 14027448465) (lf 2056427)) (node (node (lf 47830836387863) (lf 125354795368476) (lf 47830836387863) (lf 47830836387863)) (lf 16845873339) (lf 119311441666201) (lf 8121147495)) (node (node (lf 122606218076303) (lf 14362001475) (lf 122606218076303) (lf 122606218076303)) (lf 55531042021381) (lf 69825498701855) (lf 3178765))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (lf 1044931881915941000) (lf 5436448781) (lf 128108608643239)) (node (node (lf 936845489248256140) (lf 3408255) (lf 936845489248256140) (lf 936845489248256140)) (lf 1450129) (lf 5839151123) (lf 13503584176538449985582)) (node (node (lf 10268868744) (lf 126454441230366) (lf 10268868744) (lf 10268868744)) (lf 12685058221) (lf 9150593986187708924056) (lf 1007707)) (node (node (lf 10625473221738958618640) (lf 116561655005256) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 47834058006599) (lf 140202699612319) (lf 3326235))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 5436465223) (lf 57731273269289)) (node (node (lf 29139004497941) (lf 126453501706256) (lf 29139004497941) (lf 29139004497941)) (lf 3557072917) (lf 1531274456545656852) (lf 130857723101360)) (node (node (lf 120407194820755) (lf 1925155) (lf 120407194820755) (lf 120407194820755)) (lf 2089151) (lf 53332555816989) (lf 1711438234393477180)) (node (node (lf 99517145063557) (lf 139652204838996) (lf 99517145063557) (lf 99517145063557)) (lf 127008023044231) (lf 12987084341976450695248) (lf 3195179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145251bc3e10a29 0x7a51cc3e70b6e 0xc5251dc07300fa 0xc6a185c30b0e42) (w 0x7fc185431585d2 0x1d743c44a3d8256 0x290626b8518947f 0x290e3bb870f09e9)) (q (w 0x29161bc838304f5 0x291e384870f0f11 0x292603c8085003d 0x145a525c8d31111) (w 0x2ba28bc51d0e12 0x16ec28b451d88e6 0x293e1b0830e949b 0x20e4528c8dd10c1))) (q (q (w 0x295646988d094a7 0x29663bb8a5790f6 0x1b0c2c58a5b8c06 0x297e15a832094bb) (w 0x1906320871d0c8d 0x19aa323c2bb0189 0xcf40c24a618e56 0x1462531c19f034e)) (q (w 0x1422532c70b0e2e 0x13e2284c5110e3e 0x49400f451189ae 0x237446d4a67822a) (w 0x1e24535c8cf14d3 0x1d743a285c90ef6 0x174c1f7852a94db 0x4c41e5850c94df)))) (q (q (q (w 0x293609f8a4c94e3 0x9ea3f7c8ab0fdd 0x19521bbc3770702 0x15544ef43818c32) (w 0x152c4fe4a738a9a 0x246253aca7313da 0x29d449389170a92 0x15542a989e294ef)) (q (w 0x285c2a889ec94f3 0x153c48e4a7994f2 0x29ee53c8927122e 0x29f64d1854b1349) (w 0x29fe46d88dd1179 0x2a0643088dd10a9 0x13de26b851509ee 0x227a541c8cd1089))) (q (q (w 0xe140e0489f9156 0x26342a38990950b 0x2a2646e8878950f 0x2a363038a8b91b6) (w 0x135c28a8a8109f5 0x1eec4598718951f 0x2a4639987569167 0x2a4e4f1854b13e5)) (q (w 0x2a4c2a8854713bd 0x138c2f285269527 0x269c4a789a5136a 0x278c29f8a00952b) (w 0x14ec2a889e0952f 0x22c44334a97952e 0x1e4a54dc8971533 0xe3c18f4a9d8dc2))))) (q (q (q (q (w 0x2a863578758953f 0xc6a551c7130c61 0x234c42b4aa5871e 0x18f2554c87b154f) (w 0x2a244304aab8d4e 0x19b2556c5151513 0x220443f4aaf844e 0x2ac61fa852890ff)) (q (w 0x149a559c8c310b1 0x1c3c3c24ab58bae 0x286255cc515156f 0x14aa55dc9ef0aa2) (w 0x287c13d4abd87ee 0x2a3a55fc1f90402 0x19d45074a8f8e82 0x2b0e46e88ce9583))) (q (q (w 0x1d623e9c7d3028d 0x7e413d4ac58d52 0x24c40948938958f 0x2b2e167827a9593) (w 0xe72566c3c30a11 0x132c30b4acf85b6 0x2b605681a295a3 0x1bea569c6af0ead)) (q (w 0x4a44ff4ad585b6 0x2ac44d64ad7936a 0x21dc4254ad9934e 0x2b6e13684431006) (w 0x268a56ec2250639 0xc3a56fc9ed0e6a 0x2ae2570c11d05da 0xe52245c48b091e)))) (q (q (q (w 0xfdc00f4ab985b6 0x2b961b4831a95c7 0x2012573c3850735 0xc6a402c26d0f62) (w 0x89418f4ae986fe 0x722576c37d15d7 0xbc418d4aef870a 0x2bce3a28a3495e3)) (q (w 0x2b2409081231349 0x2bd6390831c9593 0x1f5a57bc2e9061d 0xa1c13d47d78f62) (w 0x204e469881295f3 0x197257dc9d9003d 0x15545054afd8e86 0x15044f04aff8a7e))) (q (q (w 0x216a57fcaff13da 0x1822580c88d1162 0xbc400f4b039552 0x2c1e10f831e960b) (w 0x2c26181871709f9 0x2172581cb0309fd 0xeac5714b0b9102 0x2c3616d825e95c7)) (q (w 0x22fa587c8c31181 0x165c22b4b11954e 0x23744484b138b3a 0xc7258bc887162b) (w 0x200c1364b198e5a 0x1a6c114825c9007 0x2c7624d86ee9637 0x89c1fc8b050639)))))) (q (q (q (q (q (w 0x159c2378456960b 0x2c7e30a86170932 0x15de276817b0aed 0x97a590cb110e9d) (w 0x7e412f4b2385a2 0xb6c1cd4b25859e 0x2bbe2ec8aee964f 0x5a2594c71b0f29)) (q (w 0x254c00f4b2b8242 0x2cb614986fa92a7 0x972597c6ad04be 0x2cce3568b3185b6) (w 0x1dea59ac8c311a9 0x168c5664b378b1a 0x2ce60458160959b 0x1dea59dc08b02cd))) (q (q (w 0x29ac3bc4b3d8e0a 0xac41558392967f 0x2d0e07b81649683 0x29225a2c11f02d1) (w 0x2d1e0b381630226 0x190a2f4c5730bd1 0x1dac3974b498792 0x2d2e261843e8ed7)) (q (w 0x2d3639985490ead 0x1b742218a831149 0x2d464618864969f 0x230c41e4b5391c2) (w 0x105c5abc87d16ab 0x22ec3d44b598c0e 0x2d76008880116b7 0x110c0088b5b108d)))) (q (q (q (w 0xc6c1a1876c96b7 0x1d4a5afc2f10e5e 0x2d8e3998b618cc6 0x1e6252cca590bfd) (w 0x23443bd4b658e4e 0x295c3bd4b678f66 0xc425b5c60916d3 0x22ec4234ac7958e)) (q (w 0x2dbe174831096db 0x1d145b8c5b90a29 0x215c469883a96e7 0x2dde0f7863096eb) (w 0x1eba5bcca8b0f11 0xbb407a47af8f62 0x13d4389862c8f63 0x2dee3d988571112))) (q (q (w 0x9ea5bec88110d1 0x42c27c4b7f85de 0x188c38c4b818b12 0x1ddc27c84f505ee) (w 0x1e742c3875d0ef6 0x21545b08731123e 0x22d443087bb119e 0x1d1428a88630f66)) (q (w 0x246426b83dd0b72 0x1cd43a94b8396c6 0x198c5c18911170b 0x2e1e25387009707) (w 0x18c25c4ca570c11 0x2b525c5c1ef0d0a 0xbfc1db86330d82 0x13d43898b8b121e))))) (q (q (q (q (w 0x1ed442c888b09fe 0xedc333866311aa 0x2e0c48d83f5122e 0x2444398891f0b0e) (w 0x24644948b610e6a 0xdd41cb4ad596c6 0xaac16a827b1707 0x1ddc1a486c10df6)) (q (w 0x198c56a89250ef6 0x1e742c3875d0cce 0x2b565b189191252 0x1c6c3c885210eb1) (w 0xdfc3c94b638ea6 0x199c5b08b8d8e36 0x180a56acad516c3 0x1b2c31e4aad955a))) (q (q (w 0x2e4638d8752971f 0x1b3c22b4b938f26 0xeac38086fb0926 0x2e5e36786f8972b) (w 0x1be25cccb690c05 0x180a5cdc701051a 0x2e6c13d4b9d9512 0x15642f5842108aa)) (q (w 0x12642908387071e 0x1d6438d87910f26 0x17d4278822d0ea6 0x1d425cfc6670cc6) (w 0x1b423a8c7330a66 0x10845d0c6f91736 0x11543a987590e62 0x12642f584010892)))) (q (q (q (w 0x2e4402e83ab0f22 0x9ec5cb84569747 0x1d64399842113f6 0x12642ef84010ea6) (w 0x2e8c1c48b910f22 0x1742fa83ab0562 0x199c3318b930a26 0x1ccc4f84389973e)) (q (w 0x9ea2efc75316c6 0xe242ef4b918ed2 0xe263338663173e 0x21022efc4930e01) (w 0x1ee43ee4b939102 0xe6c1b183768fbb 0x89c4c64b97873a 0x1cd439989a50646))) (q (q (w 0x2e7e56a86630ea6 0xedc4d383f515bd 0x2e8e27c84ff09ae 0x24c25d2c3b709e9) (w 0x129c3044ba78202 0x2eae55988d49753 0x21743bd870f09f1 0x20643da87b711aa)) (q (w 0x1ea400847b7902a 0x1cc431e47a98f56 0x89c191899c8f57 0x2dc240acad50712) (w 0x135c3a284f91502 0x2ebe26986f8975b 0x1be25d8c32315a9 0x7743044bb3894e))))))) (q (q (q (q (q (q (w 0x1be416f84a711de 0x23543bb86c10df6 0x21643d987b510f6 0x161c1db84ff10ae) (w 0x1cc43a94bb5820e 0x262c5da8993176f 0x2eb45d8898f07ea 0x41c40a879d0eba)) (q (w 0x161c333866307ba 0x205656a8b9f044e 0x10525d8c663176d 0xedc3428ba316ea) (w 0x1cd44c289ab00de 0x1b425d1c3dd0e92 0x2ed637d870108da 0x198c5d88ba30ea5))) (q (q (w 0x2b545cf82270b0e 0x2e144da4ba3902a 0x2ee634284149763 0x1b0437c81551751) (w 0x1ed4468887d0eee 0x105441d883d0f66 0x1a143ce875d076e 0x26144da89ab00de)) (q (w 0x2e8c3a987350e62 0x161c333866307ba 0x2b541c48b9f044e 0x55430147b5902a) (w 0x2dc443087bb10f2 0x135c3a285b9175a 0x26d41fa879d134e 0xf743a4873515be)))) (q (q (q (w 0xd243bd47bb8b0e 0x1ed43dd875296e3 0x198c1c48b9f102a 0x13a43b5438995aa) (w 0x1ed60378bb88ed7 0x1eee4d183b71355 0x1dda40ac805115d 0x2dfc18d4ad588c6)) (q (w 0xf625d1c22d173f 0xba41864ba9807a 0x2eee1a1872e9773 0x8b413d8ba305de) (w 0x2efe17489b0977b 0x9ea3fdc7b90ff5 0xda43c34bc18446 0x1ee63dc881a9787))) (q (q (w 0x2ee240dcb5d04d9 0x2d5c3044b5d840e 0x2f1e1d88642978b 0x13e2400c80104d9) (w 0x2f2e3bb8bc99756 0x1dda5e6c7050e12 0x215446784f90e1e 0x211e4238442979f)) (q (w 0xc2a5e8c35904f5 0x9ea5e9c63103d2 0x2b1a1aec36506ba 0xcfe35f8727067e) (w 0x234427a870f0ef5 0x2f4a563c7b310ae 0x292c41d4bd38e26 0x2f5e080893697ab))))) (q (q (q (q (w 0xc3a5ecc039061d 0x22c441f4bdb851e 0x2e9e0838ba697bb 0x1ece3d9885709fd) (w 0x1f6a5efc7110f11 0x1e8c0084be1954e 0xdf41c947a38f4a 0x2f8e2c486028f4b)) (q (w 0x2e425f2c3690629 0x2f8427c4b918d7e 0x2fa62d7860297cf 0x2dca5f5c38f0629) (w 0x2dca5cec5b9173a 0x843d44bed89ae 0x2fc643c860297df 0x1e625f9c3d30c85))) (q (q (w 0x1c8418d4bf5871e 0x2fe60ba81a097ef 0x37a5fdc0a501bd 0x2a243034bfd85a6) (w 0xf4c2844bff8a2e 0x263c2dc899c9803 0x139c178872e9807 0x46c0ba80f4980b)) (q (w 0x832603c4e705e2 0x13bc3974c09805e 0x2a462a68a909817 0x105a606c1750381) (w 0xdf45fb4c0f80be 0x304e3db83029823 0x30561a981d11731 0x1c6436e81e71029)))) (q (q (q (w 0xd3417b8483054e 0x1e1451f86b10506 0x22e43bb877b0bfe 0x2204467887911c2) (w 0x219443488dd1186 0x135c5f68bad10c2 0x20562c3875d0e8a 0x1cba432c4e30a4d)) (q (w 0x20521a2c347068a 0x12bc2ff43478b72 0x21a602f815e902b 0x17342218a8310e9) (w 0x21d615980c48b9b 0x103a45cc08f02d1 0x2d945524a839072 0x1cd43ab4b65871e))) (q (q (w 0x2f461af8bd0975b 0x2e8260bc1db1731 0x100422884450926 0x1d6439885410aaa) (w 0x198c02e83ab0ea6 0x1d621c4c3890cce 0x306650c8ba18aa6 0x15543c884990801)) (q (w 0x1d4c3ac8b630e36 0x2d8e02e8c190756 0x89c4ce83231761 0x198c5b18b611252) (w 0x14325b0c3890cce 0x23744434b6389c6 0x30665d5877a9763 0xd4c08585930a22)))))) (q (q (q (q (q (w 0x1c0423686fa9837 0x307e15980c6983b 0xe740958287041d 0x30861b0830f061a) (w 0x1962611c54f1589 0x223c44c8631046a 0x105430c88411102 0x268c33f87bb1356)) (q (w 0xc7c1be894e984b 0x1a746124c27827e 0x26943a38c2987c2 0x1d4c29c8545134e) (w 0x26b44d1806f0eaa 0x172428b4c2b8646 0xba418e4c2d87c2 0x308c57a8c2b185f))) (q (q (w 0x30c62c9851095eb 0x1cd43aa4c338202 0x30de34e8752986b 0xe5c1ce82d31489) (w 0x30ee29c87549873 0xc6261ec2cd0735 0x164c27c4c3f85d2 0x310e16a839c9883)) (q (w 0x31160b7817115b5 0x26ca46dcbb111b5 0x2bd41918c47985e 0x2f840ad4af58652) (w 0x1ccc2a2875497c3 0x312e34887529893 0x312a626c61d0cd9 0x1c8418c4c4f8e6a)))) (q (q (q (w 0xe6c144839698a3 0x2dd65ba841898a7 0x1de462acb351115 0x1c74348866c98af) (w 0xc8c57a8c471896 0x14e42944af58652 0x311e38f8735134e 0x13fa62ccc3b134d)) (q (w 0x1fe4458885b0b26 0x280c122893b076e 0x81c0f480f71842 0x2f4413d8bb9061e) (w 0x1bc18a82b106ea 0x153c33989f113c2 0x1d543a98a090a8a 0xba410a82331876))) (q (q (w 0x31763fd824498b7 0xba45eccbd91771 0x311c62d8c5898bf 0xc6a623caf50646) (w 0x318e5e88c618562 0x31961748a2f061e 0x115c27485cf0a49 0x14dc21b84b90982)) (q (w 0xe46318bb898cf 0x26cc63282e9145e 0x31ae275852898d3 0x115c13d85a10159) (w 0x175c1ba8135030a 0x29bc5e8850109d2 0x319c294852b062a 0x31ac57d80550456))))) (q (q (q (q (w 0x2b64ec8a2f0a6e 0x61422b85a10345 0x138c27485d3026a 0x140663585290a56) (w 0x31b61db8aa309f5 0x2224280852f13fa 0x1fdc45888d310b6 0x288434282450ff2)) (q (w 0x2ee4103829103d2 0xdf41ba8bd104f6 0x28bc10a83150562 0x2b44f680f713b2) (w 0x31a405689ed00de 0x31964d9814918ca 0xe74146828b08f5 0x1ce418380ad07b2))) (q (q (w 0x14a4306860b0e76 0xc54158837504f6 0x174c51785cf08ae 0x2b64ec871f0a5a) (w 0x2f441ce82870615 0xac41ba827b015a 0x251a056ca2f062a 0x13d40808579034e)) (q (w 0x2224318871309f6 0x1fdc45888d310b6 0x1a141db82450ff2 0xd463389ed00de) (w 0xc2c0f4803d005e 0x318a183c9d9145e 0x11ee4d982e9145e 0x182e37f86610e05)))) (q (q (q (w 0xb5413d83750635 0x2d04118860b0c1b 0x18323fbca2f0d82 0x17543ca460d945e) (w 0x18341ce4c6386fe 0x18b430c8a29045a 0x223c20c84a70fee 0x217446988811076)) (q (w 0x1a141db84ff10ae 0x319c2c989ed00de 0x4ac016803b128e 0x4c23d830701ee) (w 0x1cec51089fd015a 0x282c1748c650e72 0x311c51789d91366 0xca419181490466))) (q (q (w 0x9ea056caf5042a 0x2f44183c3751886 0x28bc19189b30562 0xa1c1ce447b8652) (w 0x290454084f88c1b 0x26cc23d83148fef 0x11ee57a83290646 0x13ba623c2e918c1)) (q (w 0x11544ea872f01e6 0x2ee45b78bd10d7e 0xc3a630c2e90e6a 0xedc5e884fb01ee) (w 0x216c619893f128a 0x1bc12287f91162 0x1a2c6108673042a 0x197c63081e905d2)))))))) (q (q (q (q (q (q (q (w 0x311c5c282330462 0x144c39a87550a8a 0x183410747f989ae 0x27ac632cbd118be) (w 0x3184345854f0ff2 0x2e1411982310cbe 0x1cd43aa8545188e 0x27ec63247f98a26)) (q (w 0x197c3458c610ff2 0x144c1198c470462 0x1cd43aa8545170a 0x1afc22a8c0a8cbf) (w 0x3084103863704f6 0xba45dc830f026a 0x1cd43aa8545170a 0x115435e8c0a8c6f))) (q (q (w 0xdd431b8bd10d7e 0x4c00d822b062a 0x1d542a2865f0032 0x524119873505d2) (w 0x220444c46378a26 0x268c0378c288cbf 0x1d542a2854f134a 0x26b43a387f98ea6)) (q (w 0x13e2605c323045e 0x21842c988dd10aa 0x14644988c29974e 0x9ec09f85c906c6) (w 0xdd426b894f136a 0xc6c4d2837d06fe 0x1d1c60587210e66 0xc8c4d8822f135a)))) (q (q (q (w 0x135c6148a409817 0x30a64988733134a 0x1d142e483631896 0x253c4da827b027e) (w 0x26c41be837f06ea 0xd6c1b1827a988f 0x8c4623831a98c3 0x312a632c6370466)) (q (w 0x302c1188c650e42 0x302e19186370466 0xaac632c2b10735 0xb5413d4c0b9816) (w 0x1d1c19187f898cf 0x31a64d883068ff3 0xe5a5f3cbe702b5 0x18dc6058b4118d2))) (q (q (w 0x2b0c4484c0b8646 0x31be35187569587 0x2f243bd4c718a9e 0x197e32f88409793) (w 0x2bd40568c0b08f5 0xbac107830c815b 0xdfc18a447b84e2 0x318a639ca3515eb)) (q (w 0x31d64d38c590e36 0xdfc63a8c0b063d 0xca419189b3136a 0x30bc31b8c5a98ef) (w 0x31dc63986378e6a 0x2a6428d4c5b8652 0x234c449483f907e 0x31de02e831c9533))))) (q (q (q (q (w 0x8c463cc37b0629 0x2f565ea841498f7 0x31f636a86d715b5 0xc1e5e883070629) (w 0x196263fc22d145e 0x132c21f4c818e26 0x8cc63f8c7a9907 0xca431b82e918ee)) (q (w 0x269231bc0ad185e 0x26cc3988733184a 0xc8c4d1806f0652 0x26b43a18c231856) (w 0x26cc0568c5b07ba 0x30ae19483230c6e 0xedc26b883f0829 0x151461389ab134a))) (q (q (w 0x1d5460586730d16 0x2b41ee8c590ea6 0xca419186371366 0x31a241fc06f1856) (w 0x1d62613c37b188e 0x31a629c8c478d22 0x31ee6288c27134e 0x269c63fc5390eb1)) (q (w 0x26cc0568c0b0cc6 0x30ac19483230c6e 0x268c3a2883e815b 0x31ec62c87530d2e) (w 0x18dc4d98c2b015a 0x2b6194832318b6 0x8c231bc6970ead 0x302e18d883f8562)))) (q (q (q (w 0xc7418d8c77107d 0x1540b3483f8a52 0xc7418d82b10462 0x105411d86589857) (w 0x2224469883b1126 0x8ee30c83b71716 0x1cc439a891f1222 0x19fc1f087470ea6)) (q (w 0x151453d891b1232 0x17d43ac85530a72 0x1d1c11d4c5b8e92 0xedc35489168477) (w 0x2c2263dc6730c62 0x2c2608583530b26 0xe6c1ce837b18c1 0x9ec6308b82990b))) (q (q (w 0x2e0e64282d5059a 0x245c1db8b091212 0x216c40b89250d52 0x7bc63d888d1162) (w 0x247c48c89110c32 0x316c39887330e6a 0x105411f863098f7 0x224446e8839110e)) (q (w 0x30bc10a8659047f 0x18641db823b1222 0x247a11dc74707c2 0x316c339823b0d3a) (w 0x246c2fa874914f6 0x1d542a289191876 0xd7c621423b98f6 0x22465d5877c910f)))))) (q (q (q (q (q (w 0x230c4454c4389fa 0x1df462a862e9117 0x27aa0f5c6c503d6 0x2c043164c5b8d52) (w 0x321e0b8819298f7 0xe5c1ce82d506ed 0x225e45888969913 0x13ea54cca9910ad)) (q (w 0x322e20384d70f76 0x1d1c3a18c751369 0x7ae1aa81ea98eb 0x323625e85d30c29) (w 0x323e2e785990c21 0x30aa648c6f30735 0x154c3aa87210466 0x8ee056823b1927))) (q (q (w 0x29b25a2c0851689 0x325e1a98c958b26 0x5b405980b51035 0x73c0dc81bd02de) (w 0x326639987548167 0x1d5264dca8109e9 0x324c4904c9d97ee 0x19c211dc0ad0476)) (q (w 0xc62649c6d307ba 0x327e1bf87930cc2 0x328613d82d31909 0x205e42d88171611) (w 0x2c2629486630639 0x252651c2150639 0x58c18e8055005a 0x22c44464ca582ce)))) (q (q (q (w 0x59c0168162994f 0x32ae2bc85089953 0x1a2c656c7310ead 0x58c08a8a3a995f) (w 0x154c6234cb182ce 0xe6a65ac23b1967 0xb4c1bb4cb78556 0x319a65cc397073a)) (q (w 0xe5c1ce837506f6 0xc0a65dc92518cf 0x2e2c44087151032 0x22c427a888d10ba) (w 0xedc40b85930216 0xb34630485d83de 0x2424458cc85111b 0x246448d84d710ba))) (q (q (w 0x1ccc29c8a7b123e 0x17d46258c470e62 0x32f61a489250e92 0x32ea65fc22d0631) (w 0x32d46278911197a 0x230211dc0ad0476 0x1d3c3bd88c1966a 0x32d63ae879b166b)) (q (w 0x32de1bd8cb70631 0x249465dcc7917a1 0x249c1928911197b 0x330e52888bc9983) (w 0x33161f0874f0a2e 0x331e39e85931969 0x146253fca7f0e9d 0x330e26b874f1986))))) (q (q (q (q (w 0xba41bd8b410631 0x9ea664c3251222 0x33361038ccb86ea 0x2ee41748c21072e) (w 0x30bc4884c21826a 0xdfc18c4ccf864a 0x1e6c53f8a3e99a3 0xb4c0704cd38e7a)) (q (w 0x129c02f806d11d2 0x307c420840f082a 0x231c1db83fb1102 0x1a0c3a789170462) (w 0x14dc1ee8c770f36 0x149c296891f1232 0x8cc38f87390e76 0x24941ba827b05d2))) (q (q (w 0x172448d85af0e7a 0xdf4485837f1252 0x198c33386fa99ab 0x8c400f84eb0a5a) (w 0x646104cd7922a 0x246c2d7823319ae 0x242c1bf89290b92 0xa1c174830f06fa)) (q (w 0x33545dc82050526 0x24941ba827b199e 0x13c419289111992 0x333e29788649843) (w 0x172448d8c211232 0x24a41be890b0b5e 0x31dc00f4c2186fe 0x335e293852b01e6)))) (q (q (q (w 0x2d7a66cc3b10c61 0x148c118801f0cca 0x140466b8c770b9e 0x334c49445019236) (w 0x2ee4103891f0d06 0x148e493892504f6 0x1ce448f868319a5 0xdd44948c210a46)) (q (w 0xc94488836906fe 0x148e4938cc11992 0x1996016802f0615 0x6825afc6d30cd1) (w 0xc544884c2182ee 0x2b42918927064a 0x2c4427c45238476 0x19f44f34b118e9e))) (q (q (w 0x183413d4cc18d0e 0x28bc5e88bb906ea 0x14ec0b3460d8562 0x1cbc53384ef00aa) (w 0x1afc22a86bd13aa 0x454094828704f6 0xba457b8bb9073a 0x27ec64a8a0889df)) (q (w 0x299a64ac5470a76 0x32540b1816700aa 0x251451989630f36 0xd241b08bd113aa) (w 0x135c50244ef89de 0xdd42774a6793ee 0xac4306837d06fe 0x2182277c31506d2))))))) (q (q (q (q (q (q (w 0xedc28d86311762 0x30ba306c61907c2 0xab457c44ef89de 0x2be602b866c90c3) (w 0x24ac46988571881 0x334c3a785c9117e 0x2ec63cd874109ae 0x143264ac7411985)) (q (w 0x1b843c84cc38252 0x1cec2718cc29993 0xe6c157879299b7 0x1c0266fca4519bb) (w 0x2c2670c69f0996 0x1ebc008447988f2 0x66404e8c448f5f 0x14aa622c1cf0326))) (q (q (w 0x1a243364ce38baa 0x1b420c4ce58c3a 0xba465b830699cf 0x33ae11d8a2f19d3) (w 0xc2c676c37510c1 0x32dc5e88397073a 0x8ec2774cef85d2 0x16ac2f9861099e3)) (q (w 0xeac22384530a52 0x59c6528a49089a 0xdf41ba827b05a6 0x4541cb839d06fe) (w 0x8cc6778bd10242 0x33c465b873b0e3e 0x4545244cef85d2 0x58c0b38cb1194a)))) (q (q (q (w 0x8cc6778cb193aa 0x17244b14cef85d2 0xc541b4837d19a6 0x28245c686831466) (w 0x32dc18386bb143e 0x14ec277873905d2 0xc1e11d8ceb19de 0x59c277c0550639)) (q (w 0x33be117831c99d7 0xdec13d8c35145d 0xe741cd835906be 0xdec5e84cf1857a) (w 0x28bc679c39d0736 0xc1c15e8cf10aa6 0xba46588cf299e3 0x32c618382bd0466))) (q (q (w 0x28cc4a28cc713f5 0x33cc1a4836106fe 0x255a67ac39d0736 0x151c67a4cf78b92) (w 0x90c15e8cf11962 0x1b841184307860e 0x33c6017820e9963 0xc4267ac5930ef5)) (q (w 0x1e4a67cc7390416 0x1e6c64a4cfb8da6 0x33fe30c865699fb 0x310267ec5c919f9) (w 0xc42680c4d71642 0x17446644bdb97b6 0x34162ea85269a07 0x722680c7411a01))))) (q (q (q (q (w 0xe2c18f8d078566 0x342630c86588717 0xc3a685c74707c2 0x343617489251976) (w 0x31e41b48cd519a5 0x343e1748315063a 0x1404688c5c919a5 0x9ec1868291040a)) (q (w 0xdf41ba8bd11216 0xc5418e8c7906d2 0x1e041748925122a 0xaf41ca45019a1a) (w 0x8cc68785009a1b 0x140457a89288a03 0x32dc5e883948a03 0x247a687c2e906fe))) (q (q (w 0xc3407b820718da 0x245c48c8cd517b6 0x246c29b852f063a 0x334c485827b0b92) (w 0xda41be837506f6 0x215c4448cbd1a1a 0x1e6c3a788bf11a6 0x140468789290e7a)) (q (w 0xaf4194892505d2 0xc1c2918243047a 0x14065c887928487 0xc4428683c9041d) (w 0x15402c80da9113 0x28bc15e8cf2997b 0x40409f8be099ab 0x27ec4b18c33039a)))) (q (q (q (w 0x2f4449289451412 0x15141be839d06c2 0x30d461d831518f2 0x90415e8cd50e6a) (w 0x90e12183070a46 0x8fa183c3770735 0xf8430c8d0b076e 0x312c34e8921123e)) (q (w 0x230c44a423f8ce6 0x22561bd8c3c8a47 0x26c466388b11261 0xf1431e4be18692) (w 0x18542b385ab0d96 0x132c30e8b470c2e 0x268c4d689ab0aa2 0x19cc343867d0d06))) (q (q (w 0x2d1e12183251342 0x2e7a61ec2ef0635 0xe6c144837f059a 0x33564da8b9f86fe) (w 0x90c4d88b4717c2 0x18425a3c4f1064a 0xda42bc8cd30b5e 0x7c02a831f196a)) (q (w 0x58c0b38ca9022e 0x26942a387411342 0xa3c604843e99e7 0x132c30e8b490792) (w 0x1a0c4d189ad1356 0x8cc33986870cfa 0x343602a801e9813 0xd244d88cf319a9)))))) (q (q (q (q (q (w 0x2d1c4d285471812 0x2d7a5a3c3250486 0x16bc28a878507ba 0x234c30a886311be) (w 0x26b446885510996 0x1a1c33e877b1346 0x1d745f085930ce6 0x32dc63089310f36)) (q (w 0xd2412183251362 0x2d1c390871d0e82 0x1a0c67948d189ae 0x23444d287371356) (w 0x26c45a38b9f136a 0x23461a48243064a 0xbc42948057003d 0x131c06f4b478e5a))) (q (q (w 0xa543248ad9012a 0x1544d8827b0462 0x307c00f80f306f6 0xdd41c8805508ae) (w 0xc742eb85cf0ba6 0x32a45a38cd70636 0x269c29d816302ce 0x26c44d0823311a2)) (q (w 0x319a468c243064a 0x234412183251362 0x59c6548d0c91a3 0x2a42638bfc95b3) (w 0x115c60f83f5012a 0x174c13d8c6b0462 0xdec56c80550b9e 0xc7466b837d06ea)))) (q (q (q (w 0x59c6548b470636 0x28a25a3c53b02c6 0x42c6204b5f8ce2 0x9bc13a8366973f) (w 0x2ff6393879297c3 0x1bfc1ba829704f5 0x18743344c098736 0x13442658ca499ab)) (q (w 0xe4413d82970c16 0xc6c18e8c2b06ea 0x3184278813705e2 0x32a40b18a2f112a) (w 0x2cc0f68302994b 0x230c44087e51032 0x28a2059c83d1082 0x104c31f83e10d12))) (q (q (w 0x129c26283b107ae 0x27b44ec86170a0e 0x185424f8c088827 0xcdc63e47e5897a) (w 0x354069809f035e 0x20643c78303047a 0x22043e2882111c2 0x20f442080b31186)) (q (w 0x19cc34484131452 0x13142b083d70c7e 0x185c28385f3094e 0x28b43f28b130c22) (w 0x144c4c089d713b2 0x1d741a487450f02 0x251c4b281cf0b92 0x90c4d98a2f18c2))))) (q (q (q (q (w 0x9ec13e828f052e 0xe4417087210e56 0x24141b4837d06ea 0x292418f831d1632) (w 0x27f408b8ad91476 0x32a407b805f194a 0x2764119816302ce 0x23441218a2f112a)) (q (w 0x6b40d881928167 0x187433486d30f1e 0xf741f08a290d12 0x1d142e48a410a2a) (w 0xbbc1b340d589ae 0xe6c18d81af8512 0x1f8406a896506fa 0x234c461886311be))) (q (q (w 0x3104510885710b2 0x135c085859310ba 0x2cc2a38a7913fa 0xd2463089470eba) (w 0x26cc44a8a2f0bea 0x1fda059c8d10486 0x2cc63340d589ae 0x6ba059c8d1145e)) (q (w 0xe5c1cd831b18c2 0x22540598a3506fe 0x2ce4688243145e 0x105a0d7c6d30ce1) (w 0xc4286441394a6 0x1f861be831e8f8b 0x27640598b471415 0x2ce4688233145e)))) (q (q (q (w 0x1d543908c471855 0x2cc2a982330fcb 0x1fde1a9885c8167 0x28fa3f3c8310fcd) (w 0x2c2441f4819967e 0x244419489b29043 0xc941918926907b 0x30a241ec83d1083)) (q (w 0x31d43fc85c9027e 0xdf44d689b5129e 0xe6c6428c2706fe 0x244405682bd1362) (w 0x1fe612180b3107a 0x31d461283dd0a51 0x9046118c47135a 0x14e462489a5015a))) (q (q (w 0x17411840ad8486 0x1cc405642418a52 0x1fe44d38c590e3e 0x90c059883d1222) (w 0x8e411f8752815b 0x246461189170476 0xc8c121883d1892 0x247a11cc0b3015a)) (q (w 0x8e448b873110ba 0x32141a489091846 0xaf449284d7073a 0x20f462489190476) (w 0x2b405983230486 0x205c6538b8a8473 0x248411fc3b70c32 0x24246118c47122e))))))))) (q (q (q (q (q (q (q (q (w 0x30ec398891f190a 0x246411c891b0a72 0x249415e823d1892 0x20f405683230476) (w 0x2bca056c2430166 0x1ba45c840b38e82 0x20ca11cc7970f2a 0x8ee1e0844316da)) (q (w 0x83a11ec5c9147d 0x191a121c0350522 0xdc28e43c18946 0x191e02c8c1e8a3b) (w 0x1db23fcc05910e9 0x1aec377476d8d7e 0x10161d584048ddf 0x187a201c3ab0805))) (q (q (w 0xeac200461f875e 0xf6e1d483da8803 0xf5a1eac3a907a9 0xea41ec43d78752) (w 0x205e29b8a6e87b3 0x2c72368c6b90da1 0x1cd45dc48338d76 0x21661d48ba890af)) (q (w 0x336a42ec73516dd 0x48452748d18a6a 0x1b2635886c893b3 0xb9a10ec1e30439) (w 0xe9427042e783ca 0xfae1d183ea89c3 0x7da1f6c3a307d9 0x1acc36f41f783c2)))) (q (q (q (w 0x1b6e35986da8dbf 0x186a36ec6b30db9 0x1ec58d461b8d6a 0x292639b8b489477) (w 0x330a527c73717e5 0x19dc6854a538e76 0x28de3a38a3694df 0x30b251cc7471471)) (q (w 0x1cf465a4ad9827e 0x8f63a2823c95e7 0x2c7a589c2d1165d 0x9cc5ca4b1b8752) (w 0xcfe38d833e963b 0x122a582c3ab1609 0x163460a448b8b8e 0x2cbe3a38cc4963f))) (q (q (w 0x30a259fc6b318f9 0x1d1c3064b478e6a 0x1eb63d680108c1b 0x9b2008c7a70021) (w 0x1ffc13647a78ffa 0xaa640382a884db 0xb9a3fec80d05cd 0x204417347ff901e)) (q (w 0xcde40f833685cf 0x110a403c8430885 0x2124221480d908a 0x20464258442901f) (w 0x1242221c84d0885 0x214c2704491909e 0x207e436856489c3 0x1592421c8710ac9))))) (q (q (q (q (w 0x221430d456590de 0x211645a87188c37 0xcda38cc8b70e31 0x2374248433791ba) (w 0x207e469881e8923 0x1c62422c8d31089 0x220442147199186 0x1f8e41887e29087)) (q (w 0xaa23e3c8310f8d 0x232c3e842a99062 0x1e9e46587a68fa3 0x42403c8cb100d) (w 0x23341364011919a 0x2036466880c84db 0x1fb23e5c8bb0f95 0x22ec41b47ed9176))) (q (q (w 0x1fae45587ea9063 0x1ef241bc8ab1151 0x22ac40747bd9156 0x1f0e43b87c2901f) (w 0x20423d6c8770f59 0x20bc416481190ee 0x1f7e41787de905b 0x1f3a3f9c82f0fe5)) (q (w 0x20bc41247cf905e 0x1f0641787c0904b 0x7a173c82f05cd 0x113400f482f93aa) (w 0xeb61d6801e889b 0x7a1d4c3a9003d 0x274c00f484992de 0xe7e1cf801e9097)))) (q (q (q (w 0x7a1d5c3ab003d 0x111c00f43af875e 0x114e229801e888f 0x7a426c989003d) (w 0x26e400f484f9392 0x21b64de801e90a7 0x7a437c9dd003d 0x273400f48719382)) (q (w 0x220648a801e90ef 0x7a442c9c5003d 0x23cc00f48a99342 0x7e49a801e9157) (w 0x115a00ec01d08ad 0x6c22b4017802e 0x115e39a8c5e8037 0xc7a30dc1e70c35))) (q (q (w 0x1d1424548b59746 0xd1e3ce83468917 0x183245bc67b165d 0x1a0c4f2460d8cee) (w 0xf2421f48bb8d0e 0x232e26588c38d3e 0x23361888bdb19e1 0x5c00d801d15f5)) (q (w 0xbb418848d3945e 0x291418d48dd8402 0x45c093884c91e7 0x268c1f089ac922b) (w 0x1a5437086fa926b 0x137c1f187a892df 0x27ba4c4c5190a2e 0xc424d0ca23076e)))))) (q (q (q (q (q (w 0x1a0451149b983fe 0x1a044aa49bd93de 0x1a044ef49c192ba 0x1d0452049c593ea) (w 0x2c6411283ac9393 0x268c34089aa939b 0xc641c3886093a7 0x1a54530825d04b6)) (q (w 0x29821c3c2270dc2 0x89c33549d58d2a 0x1a8430e86e113bb 0x2d261c1839a965f) (w 0xc325b6c3b10a1d 0x11ee23d82eb0072 0x90e1858243034d 0x2954317870d0eed))) (q (q (w 0x13645ad4b6f9496 0x40427f4b5b89b6 0x16240808b02972b 0x2ea65e284189747) (w 0x13fc27a80f717a5 0x14b25e2caa71496 0x14cc3aa4bd38b5e 0x86c40d4bf38e66)) (q (w 0x11ec187481b8432 0xb2c13d447b85d6 0xda41c94c0985a6 0x1b4c2d78790982b) (w 0x309e1be831a984b 0x16cc3014c2985d2 0xdca2bdc57b185b 0x259a133c37104ce)))) (q (q (q (w 0x13e21b8c37d06fe 0x21e45538a69148e 0x22ca1b9c60310f6 0x15fc6164c598c46) (w 0x11cc16980b08aff 0x1bc1db841885a7 0x5c00d886e985b 0x2040714c5f9466)) (q (w 0xe141cc40818146 0x31d61b587888147 0x6e263eca690fb1 0x1822652c8e70fce) (w 0x1adc3bc4cb58b0e 0x208c1ab4cc38d62 0x335e1bf8798998b 0x1dea66dc6b70eed))) (q (q (w 0x29c2678c34f0ec2 0xe8427a4a718e76 0x20444504cf3874a 0x214640388509a17) (w 0xfd429244b5896a 0x138c29885269a1b 0x344e35a862e9a1f 0xdfc1ca835f0471)) (q (w 0x336e3588cda9a2b 0x345e36183bd16f5 0x33fa68cc04f0cb1 0x231214fc2a1053e) (w 0x13468c42a1994e 0x346e37087009a33 0xe5268ec6190c59 0x1acc3c24d1f86fe))))) (q (q (q (q (w 0x1b843cb4d218d6e 0x349630c8d189a47 0x138c2874d278e7e 0x34ae26784389a53) (w 0x1e12684c73f1a11 0x34b62de86070906 0xea2689c6b11a25 0x12cc20c4d2f807a)) (q (w 0x7400d884e9a63 0x1cfc67f4d33802e 0x34de5c988c69a6b 0x334a69cc6e10cdd) (w 0x4bc2874d3b8b5e 0xda43c44d3d89c6 0x350616f89069a7f 0x350e35886b50c59))) (q (q (w 0x3516286846f0b51 0x2f0a462c8971189 0xfec2524bc38da6 0x178c06084bf0dc6) (w 0x351e00e83aa894b 0x352622c845d1485 0x352e40888a10d91 0x10f2457c8af0db9)) (q (w 0x8b43354d4d894e 0xb5411c4d4f8dca 0x21c268ac37f1a2a 0x282400e80170036) (w 0x354e16f80e09aa3 0x22226aacb570831 0xfdc294488997b6 0x356626c84f49aaf)))) (q (q (q (w 0x1e2e3c687050f15 0x291411c478d94d2 0xb3452285008473 0xeec20a450185aa) (w 0xd840978af69ab7 0x18b26afc73b1abb 0x1b0c22c877718aa 0x14c42718d0c88b3)) (q (w 0x35861a48c149a1b 0x358e34983f50879 0x359625d84c311a5 0x359e27185330a4d) (w 0x142c286846f07ad 0x35ae00a811d1ad3 0x35b627a86270eed 0x83a6b7caa714aa))) (q (q (w 0x35c639a8bb908ae 0x1e746b9c75d1731 0x16cc4084d758b7e 0x16cc4234d778b7a) (w 0x7462f4d798b7a 0x1e3443c4c5f9466 0x2d5e5ab86008f1b 0x35ee27185330a15)) (q (w 0x35f64ed85e512a1 0xe526bfc5870c05 0xb3413d4d8186c2 0x1e445194d8385aa) (w 0x14b26c2c6bb0d7e 0xffc2944d8787ba 0x35566aa85fe9b13 0x2f165e28349158d))))))) (q (q (q (q (q (q (w 0x362e0978131003d 0x351a6c6c2df0739 0x1b426a3c3ef07ee 0xf1c21f4d8f8526) (w 0x362e08e8d8a9b23 0x10d230fc6bd0c3d 0x14326c9c43d0062 0x2aa427c4d95823a)) (q (w 0x29a43c34d978c06 0x366e43f86029b33 0x1e126cec4eb0759 0x1e126cfc6031516) (w 0x1aa45a64da18eba 0x34c60358d30969b 0xed61da86c30c59 0xfaa6d1ccf31375))) (q (q (w 0xef4521405180a2 0x290e52a8aa70d86 0x3696241847f0ca9 0x37a6d3c8a50dbd) (w 0xc626d4c0e10056 0x176c2924dab843e 0x1b8434986689b5b 0x1c243878b349b5f)) (q (w 0x1c14587874e966b 0x36c63018b9910fa 0x1e043348b610cd5 0x36ce2a0875496c3) (w 0x169e2d684490b4d 0x180c2d6c87f118d 0x222653888889b6b 0x36de0ee84b30c0d)))) (q (q (q (w 0x3126dcc215063d 0x36ee0e281c3056e 0x14326dec4990809 0x135c5884dbf8e66) (w 0x370e03c884c9b83 0x37160b18167022a 0x58c0b381131b85 0xfd46354dc3968a)) (q (w 0x325c4c7883f1b8f 0x245417880f3131a 0x58c0b38079109a 0x1e6c6e1892f1952) (w 0x325e1b4837f133a 0x3714042812502d1 0x266c2a88c97130a 0x213264bc94d1846))) (q (q (w 0x32a40b3807915e2 0x21d264bcc970aa2 0x70418f81c50942 0x22c42680ef06fa) (w 0x32a40b1816700f2 0x20fa077c551192e 0x19ec3a748759562 0x370e02a884c992f)) (q (w 0x59c29480571229 0x26526e2c4e302c6 0x235c59e4dc98d22 0x2a9c45f8b0b0e9e) (w 0x372e0908162967b 0x1d52536c57914d9 0x1c4c6214dcd8aa6 0x2c2c27e4c438e1a))))) (q (q (q (q (w 0x1df4316870f111e 0x8f44a64dcf9886 0x374618f836906fa 0x261460d88b1125d) (w 0x1d344cc88b199d2 0x1d743398ba11336 0x374e4c7899918ce 0x1d744cc88b118cd)) (q (w 0xe6c3668a449163 0x375637085010df6 0x30f26ebc6e10a01 0xde64cc8d8306f2) (w 0xde46ecc37f0735 0x22c63cd88b086f3 0x14ec543899b131e 0xde44ce81670aa6))) (q (q (w 0x22c44cd4ddb8bea 0x1543f048b18aa6 0x34044978113109a 0x3dc6548ddb0f36) (w 0x32726eec8b102c6 0x22c46ee899b06fa 0x20045f7884c9163 0x22d418d827d05e2)) (q (w 0x145402a83e1132a 0xdb41b58a51063e 0x22f40a2814306d2 0x1e6c3a78cfd19a6) (w 0x265c4c389691332 0x2fbe2e484d70e8a 0x2fbc4cd85530fc9 0x262c6ed88b1129a)))) (q (q (q (w 0x15c20147e581de 0x149c29485d31163 0x2ad629d8ab497df 0x1f944c7853b188d) (w 0x1c8438f853b107e 0x33f63f2898f1876 0x2bcc2c9888d125d 0x26641cb839b0692)) (q (w 0x370a446ccd306d2 0x32a418d831f05e2 0x37761b4853b1b87 0x17144034ddf9bb6) (w 0x3224364894d113a 0xd2414183b3076e 0x129c57987770832 0x266430886150af2))) (q (q (w 0x29543ae8997130e 0x1d3c4638b93117e 0x12342d7873d0f36 0x29a44468ddf0f0e) (w 0x1e6c39e874f117a 0x263c29d8cfd1336 0x17c077898b0fca 0x252246c75d1bb6)) (q (w 0x187433480571952 0x237c1a48b668b8b 0x1b4c37a8787073a 0x15e426885c50eba) (w 0x14ec30886151bba 0x6c00b80948b8b 0x2be23f2c4d1098a 0x1b2c320488d80aa)))))) (q (q (q (q (q (w 0x2be60178031002e 0xb7c00e86cb0e05 0x223457c8095109a 0x32342e285cf0fca) (w 0x374c30e89990a76 0x1a043a689951326 0x2e844cd874b0cf6 0x3bc4c5848d0ce6)) (q (w 0x1cc43aa448d9bb6 0x26723f2c5530b8b 0x294a246c48d06f2 0x1546e84af98762) (w 0x22f45348163122a 0x322639e879b0e9e 0x1874446891502c5 0x19ec34089951326))) (q (q (w 0x262c4c78c890ce6 0x2a1c4c68ddb01de 0xde44ce85f5091a 0x2a1c4c68dc51336) (w 0xc0a077c5f5091a 0x31240774a878f72 0x2452077c48d131a 0x6bc3c5448d99d6)) (q (w 0x21e41f08a69132a 0x6be2dc860716b2 0x6bc3cf87551335 0x6bc1bf899c835f) (w 0xda40ed84b3035f 0x15c4c5831f11de 0x17c03c805500e6 0x12344c781670e56)))) (q (q (q (w 0x245407789911b8a 0x32263398123125e 0x322664487210919 0x1234390872b035d) (w 0x15c02f8dc5131e 0x76c02a831f06d2 0x23bc2598123125e 0x59c03c898b00e6)) (q (w 0x6be0778991122a 0x26544c9861d1119 0x266a246c67b0d02 0x262c0d7848d1522) (w 0x2454644816700f2 0x295c30241af82c6 0x180c5448518922b 0x16341a98db094af))) (q (q (w 0x3226396831a9513 0x2c7e2df875d163d 0x28fc3ae8b6711bd 0x1d3a675c58d06a6) (w 0x370c0b34cfd8b5a 0x371607b81629b87 0x17415a86670461 0x327664e899a9ba3)) (q (w 0x161c5cc82fd06e5 0x23ba6e9c75d0f3a 0x24bc6e98ca103aa 0x6bc4c68999163e) (w 0x16fc1ba837b06d2 0x26443ce837d129a 0x370c1bf899d01de 0x370e08f81a6835f))))) (q (q (q (q (w 0x31826e9cb190a51 0xeb266fc36319be 0x1a8c6564ddb80f2 0x6bc6e589849bbb) (w 0x378624c84029bbf 0x1cc0b34de38a4e 0x49408a884c9bcb 0x37966f28de782c6)) (q (w 0x37a661a87a11335 0x1d3a6f5ccfd17c5 0x295458787770e0a 0x23ba6f6c87b10fa) (w 0x26126f2c1db1bca 0x26526f7c1af15ea 0x58a6f8c98b0cf6 0x19cc2464df3822a))) (q (q (w 0x182443e8b0f0e9e 0x1e4477898b0966 0x123639e816500e6 0x123407b8be506e5) (w 0x16246f48de51bce 0x379602b8166891b 0x12342d78c030a56 0x26346f7899d1bce)) (q (w 0x6bc4c28ddf125e 0x266a246c0ef1322 0x6bc4c2848d186a 0x377e0948af6891b) (w 0x295a6f3c69d1521 0x19526f4cb990e1e 0x30961f08a37184a 0x2614246812902c5)))) (q (q (q (w 0x1b8433441af835e 0x37be042815e891b 0x6bc2a585871319 0x57a6fac0ef1322) (w 0x2e243bf4df780f2 0x37e65ed820e9713 0x305c4974dfb8622 0x37f657b89d90692)) (q (w 0x28fc6698d6f11bd 0x1ce418a899306d2 0x22c3ae88ef1bfa 0x2bd40af899d1806) (w 0x135c6fb884d05da 0x263c3a0854b131a 0x15544cd87a10a7e 0x37bc0778991035e))) (q (q (w 0xb4c06e4d6f9bea 0x253421c80bb01c2 0x76c0e884a711de 0x145430185ff07ba) (w 0x2f441cb40dd925e 0x25341c281c90186 0x3742d78c030b76 0x21545538a5110f6)) (q (w 0x16246e084f90ce6 0x48408a892f109a 0x35bc07b815d024a 0x3bc4c889990f42) (w 0x1d042a5898d09ae 0x15544cd853f131e 0x32c43cc40c3835e 0x72439380590566)))))))) (q (q (q (q (q (q (q (w 0xdc44a68aa5153e 0x16bc2dc8c030b76 0x14fc4c7899105a7 0x744613894c9963) (w 0x213408980f1125e 0x5dc6c183929adf 0x16411581c118c2 0x8ae4cc837d063e)) (q (w 0x9ec60480a501c5 0x16405e831f06ea 0x25340ea88ef1aa6 0xec6b780dd0456) (w 0x17fc1ee84a70872 0x294443d85150c06 0x13e43398855154e 0x266407b815d1b82))) (q (q (w 0x1d042a5898d09ae 0x15544cd853f131e 0x20d424483ec817b 0x43453480110f16) (w 0x180c1b9804f10f2 0x26740ea8b9d14ae 0xda41be837f129a 0x261c4b486490636)) (q (w 0xbc460540dd89ae 0x192c3a7422b909a 0x21f45348b0f0f16 0x7543018aad10f2) (w 0xda41be899d129a 0x2654115831f19a2 0xbc404588ef01ba 0x101c426815f01ca)))) (q (q (q (w 0x37dc4c2874109ae 0x266c29f898f017a 0x37bc2a5898d0aaa 0x161c4c88cb1017a) (w 0x26344cd80c30f42 0x3bc4c8854b0aaa 0x13e44c640bd835e 0x1d3c2d685fe8187)) (q (w 0x1d4a06ec7410b76 0x20d6398822b8d16 0x28dc1db89951326 0x21e45538a5109ea) (w 0x135c2c385ff10f6 0xb4e169898e9817 0x326e1db8c9b146d 0x1a442c38993132a))) (q (q (w 0xdfc5fb87530d3a 0xda46754cb189ae 0x32141cd8985125e 0x12cc47782df19d2) (w 0x1d144cc879d1816 0x26341698cb1133a 0xb4e2a0854d131e 0x26744c98dd51329)) (q (w 0x1d7433986810cf6 0x2954587877b0e9e 0x16342ff887b10fa 0x319c1a48b83125e) (w 0xb4c4cd87a11332 0xda4675899c9817 0xe6c6ec8985125e 0x23bc16f8ce91706))))) (q (q (q (q (w 0x1e844cc8c0b0966 0xb4c4cd898f0e82 0x26440d780bd1316 0x1cec1874c0b81de) (w 0x354e53083189963 0x854640cc81146d 0x22f418f8a51162a 0x1d04669874f06d2)) (q (w 0xe6a6b7c3e10cf6 0x375618d82ef1b06 0x10343648d591a15 0x1ddc2ff845d0952) (w 0x9f45538a5510fe 0x9ec34088df11ca 0xdec1ba8cd3147e 0x342e3ae858706d2))) (q (q (w 0x1b3442682090c7d 0x264c4ca88b5045e 0x266433986810cf6 0xd241c94def863e) (w 0x37bc6fecaf31beb 0xbbc1788def9b06 0x342c18d87210e56 0x265c4c389990b0e)) (q (w 0x266c29a898d0f42 0xdfc6ea4d0b85a6 0x267439e8d0a9bff 0xb4c4cd8c0b06f2) (w 0x26440d780bd1316 0x161c6f74c0b81de 0x1c8439582ef05e2 0x14d41be898d0636)))) (q (q (q (w 0x1e042df8c03129a 0xb4e169899b1332 0x1e54685c7270635 0xb4c4ce8def86fe) (w 0x3bc4c88c0b0b5e 0x2f605e898b035e 0x6be36682070c7d 0x18c2169c10b01a9)) (q (w 0x19aa17fc4fb05fe 0xbfa605c6690712 0x1d3a17fcaa71496 0x36d43a74e01917a) (w 0x47c03e815e9b6b 0x1a2c30e87aa9c07 0x381e3a28a3e9c0b 0x14a252fc2b914bd))) (q (q (w 0x1d1c5204e0989c6 0x1b0425386fe9c17 0x383e5f9898e9c1b 0x145a5cac3b71729) (w 0x357c4c24e1187c2 0x384e05e890f064e 0x1bb45fecbfd19a1 0x1c8457446ed845a)) (q (w 0x263270bc7531c2b 0x30245cb4e0f9c1e 0x1cc461b4e1986b6 0x2634709892e986f) (w 0x180a709c5870b1a 0x74c6cd4b7996f2 0xdf451f894d11ca 0xb7c4774d9b86d2)))))) (q (q (q (q (q (w 0x180c70dc1dd0726 0x384c6cd88e510fe 0xde44ce873d0f3e 0x386a70ec0bd121e) (w 0x1cf43cf8e131b36 0x243c1bc899d1336 0x19d436e4e1b817a 0x12c625884ad0d92)) (q (w 0x11ec5d1873b1319 0x2f448786210c4e 0x3dc0da819088f7 0x1ce42338af701a2) (w 0x12c423d89930d92 0x266416f8d8311de 0x2f44878327130a 0xd5c1618393054e))) (q (q (w 0x208c44e874f06de 0x2c3c4058827114a 0x9b43d387e30f8e 0xa0c197888310fa) (w 0x386c52d8b990c06 0x387451f8785054e 0x25a43ae8e131b36 0x1e7c39e8327132e)) (q (w 0x243c4cd8379133a 0x7645cc40d1817a 0xd84497875d1c26 0x1e7c4c280d10692) (w 0x2f4487899b064e 0xcaa068c379133a 0x28fc153826d103a 0x1d244cb89691b3e)))) (q (q (q (w 0xa0c301887914d2 0x26743ae8b9914b6 0x26320c8c0d106f2 0x2bdc07b8c4117e6) (w 0x6443848745131e 0x180c43d8aa7069e 0x26743ae8b990692 0x3444c2873506f2)) (q (w 0x357407b80c2836b 0x642061c70915ee 0x24bc0618a3f065e 0x3444c28735036a) (w 0x21e4534887b154e 0x1d745cc83490c06 0x3752061c379133a 0x2f44878d9b1332))) (q (q (w 0x383a0c8c379133a 0x644384874509f2 0x3445cc80c305fa 0x1d74301887b154e) (w 0x9ea061c379133a 0x26645c140d186f6 0x30e061858d125e 0x15620c8c48b0921)) (q (w 0x6d63a987590e66 0xb0e28b8a9b0ca9 0x30a195cc371325 0x30e1bc899d0f3a) (w 0x3521bcc4e30a0d 0x14f43ab447b8e8a 0x32e2248c6a30917 0x23bc0ec892f1c32))))) (q (q (q (q (w 0x30c0e9894d03ba 0x30e4cc80bd121e 0xe5c3cb82af18c1 0x2ba2157cb97070a) (w 0x297c5c844b18e4e 0x189e52287970f2a 0x18da330c6610461 0x30241c946378a7a)) (q (w 0x16fc614894c8d47 0x55c581480b933a 0x1e54601481d9752 0x1c9c396805d0a5a) (w 0x208e2d7831b063e 0xdf44ce85bf1299 0x1984668482786fe 0x1e543cb872714be))) (q (q (w 0x341c11846618ea6 0xc7c396852d0712 0x2ca43304ba38636 0x16fc5d1894c8cc3) (w 0x208c330899d1806 0x198606185af104e 0xc9c4c28d151015 0x30c2d786611336)) (q (w 0x319a061c0bd121e 0x2e344ce46619332 0x8b44ca867515e6 0xdec52f85930632) (w 0xd241b08bd1125e 0x266c4c9898d0cc2 0x1c8439a87390e76 0xf2428346619332)))) (q (q (q (w 0x266465d48238a86 0x2ca6611898a904f 0xe745c6cced1771 0x19844cc8ba3872e) (w 0x20e420b4661904e 0x20e62658702904f 0x1bea5d4c4e31aad 0x1b4c3608b3f1b92)) (q (w 0x1df4233817102de 0x360c0cc81930f1e 0x2c2c3f18a6911ae 0xd4c5ca885f10aa) (w 0x25a44cc81cd0b26 0x300e3ae8107130e 0x26346018b83125d 0x266c06189911892))) (q (q (w 0xdfc4ce8369064e 0x9ec13e837d129a 0x26141bd899906ea 0x2ca405e890f0cc2) (w 0xc9c4cd80c31322 0x2f44878661130a 0x2614193899b0656 0xcae05e890f0cc2)) (q (w 0x30ec594c71f0a4d 0x16bc2e4898f0a72 0x266c06189910656 0x25341bf899d064e) (w 0x243c330898506fa 0x31ec27d432b817a 0x263c63489949807 0x267419587450e86))))))) (q (q (q (q (q (q (w 0x266c061899106fe 0x261405e890f064e 0xc9c64e432b8cc2 0x2f44878661130a) (w 0x54c28d4c698656 0x20ec4318153882a 0x18643a383e105fe 0x1a444c98995076e)) (q (w 0x153c4c586730d3a 0x263429c898f09ae 0x266c06189911892 0x243c3308985064e) (w 0x2fdc3a940c3817a 0xc9c4cd832b0186 0x2f44878661130a 0x29445ee8152817b))) (q (q (w 0x135c27d885510b6 0x2f605e8c688187 0x13fa0a9c36516b9 0x137452b432b876e) (w 0x1852330c57d0b62 0x89c18e49958996 0x31a630e872e97ef 0x3276283803b0a15)) (q (w 0x1a642014cb98e66 0x161c6794ced8d5e 0x4042c484fe99e7 0x4b41e585089a0f) (w 0x1efe3df80a09abb 0xc2a6cdc3f10cd1 0x34dc20a4dc98402 0x7400b839e9a6f)))) (q (q (q (w 0x383e149820c9bab 0x1044709c4a70c25 0x14542d7815f00be 0xe941d189bf0aae) (w 0x22f452887490742 0x38664db88c71726 0x2a3a70dc5891b45 0xf242864e1d81ee)) (q (w 0x1b9c2f387969c3f 0x272c55889b68bcf 0x21545288bec9c43 0xe8c2a084f5137e) (w 0x2dda711c3a1074a 0x271a712c3a70742 0x216c6538e250d3a 0x19cc1d083a509ea))) (q (q (w 0x149c24c85289c4f 0x38ae2a981629c53 0x1432716c08902bd 0x142a717c50b08de) (w 0x1b9c3cb4d459a8a 0x38ce1e38b4a9c63 0x261a71ac3690735 0x1aac4c34e37815a)) (q (w 0x38ee26286169c73 0x1c745b0c6e116c1 0x38fe3488e3d8ea6 0x19dc3a98731138d) (w 0x15545694e418ce6 0x391603b825c9c87 0xe4a70fc7371c3d 0x12ec21f4e4786ee))))) (q (q (q (q (w 0x392e03c89b69c93 0x10ea726c1d30c05 0xf242844e4f87f2 0x139c2854e518252) (w 0x375600d8dd49ca7 0x31961648c6504b1 0x387a6eac9d11ba9 0x34dc3a74e5589ce)) (q (w 0x375272bc3a10746 0x1e5a72cc5cf0ba6 0x1d6272dc495092e 0x13a42934e5d8d56) (w 0x398608b839e9cbf 0x3982731ca8d0f15 0x29c0714e61824e 0x12ec3804e658992))) (q (q (w 0x1a7c1e484349ccf 0x1132734c3ef0976 0x20c1cf4e6b80f2 0x16ec3014e6d80ee) (w 0x3942738c1d11cdf 0x2c8427a4e518a96 0x386e70d89ba9643 0x10ea1bcc3c906f1)) (q (w 0x351c6ea8c6b1cd6 0x23c41f4e6b93a2 0x1e743024e739562 0x21ec739843f094e) (w 0x16240e884fd154e 0x44c08b89331376 0x254417880f501ee 0x17741cf89c313b6)))) (q (q (q (w 0x16bc2b98e590bb6 0x39ac27485271aae 0x18165a583a1074a 0xe7c17884eb10e9) (w 0x1816302808f00f2 0x1816302808502cd 0x22fc43acaa719e5 0x218272cc74f1697)) (q (w 0x97418e831f05de 0x261c1138e6b84b6 0x274433d86871396 0x2bcc0e88d7c9ce7) (w 0x270c3d083531512 0x24cc2d785790b3a 0x48c293899f0a0e 0x138c46887370a1a))) (q (q (w 0x2a9c5a184fa9afb 0xc9473689869687 0xc6c4cf82f11ceb 0x7f44c34e77862a) (w 0x16fc66986410d0e 0x254413d89db0d9a 0xdf41bd837506fe 0xe7a73cc9d106d2)) (q (w 0xbc402a8643005e 0xc6c18f87210e56 0x237273cce791cf7 0xc7246ec739022a) (w 0x89c7368e7d85e2 0x19ec34389cb130e 0x3a061138bee9cff 0x39b417884eb063a)))))) (q (q (q (w 0x59c73c89c31c6e 0x32b44eb8605136e 0x190c707863c8c0b 0x2542741c71f0e52) (w 0x16e42dd89db17d6 0x18f423a85a89d0b 0x4a439484e50a12 0x1ce417489d914a6)) (q (w 0x14544318aa71c36 0x1ce44ec8e851266 0x26fc1d283a305d2 0x59a70dc9c30c0a) (w 0x16e42dd83711cf6 0x2a3a73dc605137e 0xe8c73d83a11b8a 0x39ee30289bf1386))) (q (q (w 0x39d2742c325130d 0x386c4cf8163022e 0x26ec30289bf0e82 0x38da70dc1671cf6) (w 0x13ec4dd81171cda 0x22fc553816301ee 0x59c70d83a1074a 0x23c73f89b69ceb)) (q (w 0x39d43a780ad01de 0x386c30289bf0e82 0x89c12d40ef82ce 0x261c4e582030c0b) (w 0x276a70dc6870cf6 0x39d64e8879b1bfe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(8,14499438098204019703812),(11,1053962173398220933),(13,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(40,12027664488512367419431),(64,7674750854955835465861),(81,140200350449823),(86,1843241),(89,139654620700759),(94,1376296),(97,2393581851056341321034930111848468),(104,128655679766700),(106,35666780080896418227863572),(110,316949223900460359985526341663),(119,574473397201465614564166934595),(169,1099004215307903133),(200,562209947727090106860807830451635083665478),(215,9003056068993060610221),(218,9187523506980571906200),(245,302088805383626473667295518749),(251,10773132750418941878276),(270,1324083581899038726),(277,136905574113509),(284,140203437834412),(285,2150183033198643116711202311913476),(286,14093889002891228200991),(287,255046176606008890459112636445),(288,69521204589670400355795111),(289,68916889132202542184505492),(307,174830805049374),(310,14499618255385133416482),(335,108203214755541699464142895),(336,3088741),(340,130870278536229392593764366),(343,1148546562739396765),(353,2393596711475411674350242536931350),(361,292182262422703458124738830358),(371,1842004136921817106),(383,1032473428562000832011971362869),(387,128654673019039),(389,103366241058964),(394,1556661),(405,12544240884268099248148),(411,124826092160020613624643610),(415,9261116804849248575636),(418,1099002567986733211),(419,38387158345452511361024053),(430,1053946228801650845),(440,12818825246),(441,2596462895357311828773586547769364),(443,128655679651999),(444,73752924596188818339176649),(448,108203214782563847118823494),(451,1148546563343458440),(452,1121523314164293729),(453,14899601567),(463,80273342496835),(468,108311694327940),(469,109411205955716),(470,116008275722372),(471,124804368744580),(474,13134550210374361784393),(480,131401304367238),(490,954875284611965060),(491,1026932878649892996),(492,1026937276696404100),(493,1026937276964839556),(501,12027664488512367419398),(502,12027736546106405347334),(512,963883583378350214),(513,1035941177416278150),(514,1035945575865442438),(521,12654934852911363571720),(545,15053020595190753755202),(547,112709740839044),(550,113809252466820),(553,120406322233476),(555,136901815607429),(556,316949526131933281340199936077),(572,1067447680156934276),(573,38386863175029333870952468),(581,1121530463204860105),(582,1148545463832297670),(584,1121530463003533513),(594,1040449725315408017),(600,2089211),(602,262470492148165809933201719312),(624,14757800630218742456338),(631,11946500231),(635,292182262422703458125880000532),(640,140203706368177),(644,990910679573102740),(648,1531274456680013844),(651,1540282755446259734),(654,108313439240333),(657,3449191),(690,126941712488478997090025498),(699,9224371956933029240979),(701,106390195064580722116960288),(703,106390195064580722116526109),(723,123160135106716),(726,3088737),(738,16711983320),(742,2555846082063747991168796903096350),(751,1071984268556165296),(755,140201625632927),(756,9371954918370892693659),(770,1044962118485704840),(773,1062976519612530855),(774,255046176679849925894545375254),(781,1819510331262394434),(783,15436906723),(787,1148546562739552428),(795,1121530463137751241),(800,1062977070777794724),(803,113260906135695),(815,2941257),(816,38689980096168726517514262),(818,103366240837765),(849,1053946779027325073),(868,1639370194458083372),(872,130307430383788),(877,1648386740300070990),(878,1648378493358686254),(879,1648386740299874350),(886,140203236245679),(887,1144045712428351662),(908,15532708014095745040434),(936,136904768676053),(949,9003029041897000100018),(950,139654822838458),(965,14093889002892771967038),(966,13023977846617617973310),(977,14351864145614343290884),(978,12617908383),(979,14352044302795457003554),(980,14647012050793696116740),(981,9187541525778134745284),(982,14942159955973048942596),(983,15089733908562725355524),(984,945855437886095507),(985,1878051627853185044),(986,99135643779503741924089881),(987,11400664348888045944852),(988,3547445),(989,8412616116498780954676),(990,3285257),(991,14315015698960621871108),(992,3350797),(993,3318031),(994,73752444949314401467441285),(995,3547409),(997,3252501),(999,3350805),(1000,3186967),(1001,14462382474972792766470),(1003,3350807),(1006,3547417),(1007,3350811),(1008,1360031),(1009,3547421),(1010,136904567431321),(1011,3547423),(1013,3285285),(1014,3252519),(1015,3285287),(1017,3350823),(1019,30528513261097222461005853),(1020,113260906021007),(1021,3547433),(1022,1801471740275482642),(1023,1819486138784964626),(1024,14610298719827390726178),(1025,14905446625006743552034),(1026,15089914065743839068194),(1027,14352044320389790793794),(1029,9371761233342493351976),(1030,14499618272979467206722),(1031,14794766178158820032578),(1032,14942340130748496445506),(1033,3416373),(1034,106390194929471084095447113),(1035,123709488226505),(1036,316951037953367152971569676348),(1037,17614360195764927671581866039235985412),(1038,21269757543345609791706733917619093529),(1039,126035018123768025208995866),(1040,8597155634079757385896),(1041,73752924618709015365042377),(1042,3350845),(1043,15200585535083281694728),(1046,3350847),(1047,129202415255684),(1048,3252551),(1049,1144045712428294318),(1050,16711999717),(1051,3285359),(1052,1062977070509400240),(1054,136351522684969),(1055,8486475169637500076200),(1056,136349642825769),(1057,129661795582611912733114394),(1058,15385134061506068627506),(1059,14610298737421724516418),(1060,80273342496803),(1061,80273342496875),(1062,756685010740740136),(1063,1026900988382969956),(1064,12433582936723997425730),(1065,900800198816596040),(1067,136901815607460),(1068,1026937276696404133),(1070,136901345706132),(1072,1053947328648847525),(1074,122060287959253),(1076,10268868617),(1078,954843394345042004),(1079,1143994578694602878),(1080,963850593599782998),(1082,229254684647491),(1083,1035908187637710950),(1087,3514721),(1088,684627416702812184),(1090,1008886589873487968),(1091,1482925),(1092,4949442797771027300034890150772884),(1093,3449189),(1094,1044962122310688903),(1096,1535794550391144508),(1098,175),(1099,3481959),(1103,3285357),(1108,810728206269186100),(1109,657604719426961424),(1111,1837529677708247086),(1112,1035941177416278153),(1113,15237560108916392214578),(1114,128658364154028),(1115,38690090803656415806824470),(1116,972888031773270164),(1117,1026930674324283433),(1120,3121529),(1121,8449581680390435315848),(1122,3088743),(1125,8449622214436684636296),(1126,73752887527039391577047177),(1128,968391031027835033),(1129,1117012568181407864),(1133,3137893),(1134,1031423831812808851),(1145,140203437473964),(1162,115154907121677145612091424),(1178,8486403092793753395252),(1193,711649014467035166),(1207,1148547662855143593),(1220,65969876167093161302309371872576454660),(1226,123709958062281),(1232,9371972920119111884869),(1244,9002826357370692731013),(1246,9371972920119112179817),(1248,8412616104406569263134),(1250,8412670170691841892436),(1252,12618117933655130808342),(1254,116009819324548),(1257,8412616116501197168692),(1258,1071983716921057446),(1260,1098977826827378841),(1262,1071984270166999209),(1307,12618036868861838114889),(1308,12618036870511105556559),(1309,1040442026653720711),(1310,846776247090651269),(1311,14093889002893308837950),(1312,12618104422856248696854),(1313,15385161073757581385805),(1314,140203437580460),(1315,14093889002891698135102),(1316,8560320698775009566884),(1317,3416421),(1318,12618009843414641926169),(1319,8560320698775009263749),(1320,3383639),(1321,7969952822025031950489),(1322,3416445),(1323,2596440612436604691929739217338390),(1324,38690127719664211100139600),(1325,38690127719664211100139552),(1326,38690127688139013708423200),(1327,16040476847),(1328,1071984270166614182),(1329,66498963570875804693971084),(1330,1540282755446104086),(1331,1035945576267300947),(1332,3383679),(1333,3137917),(1334,66797874472196117140832287),(1335,13208332683068834390054),(1336,7969952822025367494789),(1337,1121515614495211592),(1338,977365239832674376),(1339,977347095474798616),(1340,977365239832772680),(1341,977347096280104984),(1342,8006697660041149349940),(1343,1724949034148216936),(1344,2810197),(1345,15200585535083281694788),(1346,140198404112526),(1347,15975150612950527803412),(1348,316949223900460361082755874845),(1349,3137889),(1350,14130782474546442797088),(1351,36573474423088291454156820),(1352,136904768659609),(1353,977365238222061640),(1354,65288635654557348558962718),(1355,977365238222078024),(1356,2941269),(1357,2941271),(1358,140204511649982),(1359,17114120351),(1360,136903694819497),(1361,13134550210373355077668),(1362,17114218655),(1363,3416405),(1364,2892117),(1365,73753182891143743537709225),(1366,2596440612436604691929739217649696),(1367,1044962122311188649),(1368,1040450275608510665),(1369,3449173),(1370,1013428127752511641),(1371,115457138711701987074490451),(1372,12752224425),(1373,9371923354684687646792),(1374,999917878962102407),(1375,6863004042621361627236),(1376,8412724170455587283040),(1377,3121511),(1378,16711876809),(1379,15385161068809309159484),(1380,689132662241525788),(1381,1053944579265773737),(1382,7969952819276588228756),(1383,1540265),(1384,123709823844553),(1385,1121530462131003561),(1386,14020102023847946592325),(1387,9371635122109512581172),(1388,103367843513964111937658905),(1389,2150158270771006118241827568320546),(1390,11946762375),(1391,1103491867922202676),(1392,1098995419684708499),(1393,968384434159108228),(1394,1458239),(1395,17114202271),(1396,2089138),(1397,12752068743),(1398,11342700679),(1399,140202833338510),(1400,1556627),(1401,572023680109609020),(1402,2089141),(1403,134153036538004),(1404,7969952822024025088069),(1405,1116972980930379896),(1406,108203546823956623799140390),(1407,977365239832690760),(1408,2924885),(1409,316941969902766764647575191572),(1410,1040442028197224580),(1411,12752117929),(1412,8597223188624259563698),(1413,3514709),(1414,127554691563656),(1415,3449209),(1416,316949224417000719246651179028),(1417,1071967223843987592),(1418,3383655),(1419,2941285),(1420,1728678),(1421,8634089655173444591813),(1422,8781695134059420057773),(1423,4722938493352192237597),(1424,316949224417000719246651179076),(1425,1044930232648499336),(1426,1044934630963486856),(1427,1556649),(1428,134705074340055),(1429,972877035851686024),(1430,1071984266475577509),(1431,140203236565161),(1432,127554691580040),(1433,110512261349512),(1434,4722911475605336383548),(1435,14020102023848281997341),(1436,972888030699487377),(1437,118760745934993),(1438,12581255985549651181628),(1439,2576140873485644109582156943425570),(1440,12617900199),(1441,126038486377390449472716868),(1442,972888030967963781),(1443,5050926629080976591855696627310614),(1444,17114202287),(1445,207264452091971),(1446,16711852233),(1447,274854729019115366590001463342),(1448,3449175),(1449,3137879),(1450,3449161),(1451,12138394501347961077792),(1452,2596405950115504647231149126713352),(1453,2150145892881844370974053398265860),(1454,1099004215777730733),(1455,74962182484208473156288614),(1456,1148554809748283618),(1457,9002984003701568995476),(1458,140203706269855),(1459,1878071421545709628),(1460,1589841045393997884),(1461,38690127670121865480208416),(1462,9003002017000365129797),(1463,126035239547753902247739428),(1464,1711471770840547420),(1465,12618144956902162448454),(1466,12581147876616525348872),(1467,107598235323386771133603881),(1468,2596462902913983667603504900849696),(1469,126034501659974905484714052),(1470,3514711),(1471,128654874362028),(1472,12544222866021097578525),(1473,1917085),(1474,16712007861),(1475,130857454403665),(1476,38689611161287801612763168),(1477,107598124629397786098835497),(1478,9003065055299044286641),(1479,9003056068993060806852),(1480,140204578291884),(1481,3514697),(1482,102762421323924269040902169),(1483,128654672912541),(1484,38690127670122965797142560),(1485,130857454665901),(1486,316951037030912844150103130144),(1487,1531270608053510173),(1488,136904768757913),(1489,134156123603125),(1490,12544240884268099321929),(1491,810733700538114069),(1492,972895731307847815),(1493,3121493),(1494,136904768684213),(1495,589330793883496443754443243664),(1496,3205006993057080318881943945461780),(1497,130857723297873),(1498,8781704148957202350252),(1499,16712007909),(1500,134153036538020),(1501,9003029036947587162290),(1502,73753109113174648558026919),(1503,15772049460),(1504,8634116660276118233255),(1505,115461234177122225445879926),(1506,1032496701380179623998428717124),(1507,9003056068993060470853),(1508,38690127647600019186876436),(1509,38690127719661461717008404),(1510,4722902470605104914452),(1511,15200693636868776566804),(1512,128655545508014),(1513,118211594469471),(1514,13171443683126738976776),(1515,7379400237759766667285),(1516,1098981675319574661),(1517,1098977826827509908),(1518,3481929),(1519,115457138711701986000486451),(1520,103915929854108),(1521,106390194929471083625316381),(1522,1482815),(1523,227806659927586938473215590408),(1524,12987512200983682449440),(1525,17114243231),(1526,12618144956902162473030),(1527,69521536635570077950345353),(1528,15200693630821596889120),(1529,16711868629),(1530,1148555359906676895),(1531,15503605929),(1532,8117414156583860076691),(1533,7674638263315883761806),(1534,140203706007718),(1535,316941969976562748141802356758),(1536,8449599696438547349637),(1537,267426484283635822124312592404),(1538,1126034062429560979),(1539,117108659953811),(1540,128655344148625),(1541,9187550532977523703905),(1542,855771350912098446),(1543,12101681162682389569606),(1544,2007199),(1545,316940458487125224493873922068),(1546,12617908287),(1547,316949525873647335810191826961),(1548,1535797849865551932),(1549,4722915969858644910109),(1550,130857454641328),(1551,927833343063613574),(1552,8117414171977157157012),(1553,16711950537),(1554,487341179100237139451086789161653472215113),(1555,1458335),(1556,1482911),(1557,1035946673497768089),(1558,812120101569144593535388164121),(1559,1482918),(1560,1531271707766267924),(1561,1531271707766267929),(1562,16711876789),(1563,2040037),(1564,140203437555857),(1565,136905574064343),(1566,1556667),(1567,12752167078),(1568,1531270608053313556),(1569,32644649999299481734447124),(1570,25942836127355921462632720756362311845709443399697),(1571,16711999704),(1572,16711950549),(1573,16712106215),(1574,1044962122512515238),(1575,16711999669),(1576,16443228326),(1577,1556653),(1578,3121509),(1579,1607855443903610940),(1580,1022575349041144902542183407666),(1581,136904970149960),(1582,130870057112246264401264648),(1583,1144034165945630846),(1584,128655545450653),(1585,140204511600855),(1586,127555094257828),(1587,1917116),(1588,9224471042172816867506),(1589,118761685827731),(1590,881516070503235676836121051156),(1591,1121530463003541705),(1592,1121530463003615433),(1593,136351589580920),(1594,945824880326280696910781571103),(1595,13356122247),(1596,1482927),(1597,12581165904211053658180),(1598,3137817),(1599,136904768757975),(1600,59489889687644719326842746525016703014),(1601,8560302678878136598664),(1602,15704916125),(1603,703177750965524787600768081940),(1604,1728702),(1605,841868142126996347231526092820),(1606,123709555400911),(1607,1013430327178879133),(1608,16040927422),(1609,1040455769877504071),(1610,38690090808160015434293270),(1611,13872528070710259408969),(1612,16711876821),(1613,255046176938135870873455444041),(1614,9003002018649834406021),(1615,1148555359571206322),(1616,1053944579064307857),(1617,1458215),(1618,115758115495227372037423126),(1619,3481957),(1620,14496768133),(1621,972894630654935133),(1622,136904768790744),(1623,136904701681880),(1624,959370086871089300),(1625,136904701649049),(1626,12987084341975846617120),(1627,1458351),(1628,9187469459386929922181),(1629,15705022645),(1630,792725353370058887),(1631,127006345150639),(1632,1035937873579024425),(1633,208915800088636),(1634,14314948152665208881180),(1635,4686017987457447329821),(1636,140204511650014),(1637,128655679668396),(1638,8634107655826246582437),(1639,123709958054101),(1640,17114218662),(1641,572023680109625406),(1642,1071984270167023814),(1643,140204511707358),(1644,13134969046789176180772),(1645,208915800088668),(1646,140204511314095),(1647,1148555359637971101),(1648,1071982620496699568),(1649,1148541614534877382),(1650,127008962560166),(1651,99135754491495030840434705),(1652,1917109),(1653,316951037805698617090989531165),(1654,9187528000683587739782),(1655,15503605895),(1656,1711438233319464989),(1657,186923486978115),(1658,14020102023847476690973),(1659,7822131125819338842196),(1660,1031423832416747653),(1661,140204511314031),(1662,1589841045327102056),(1663,108203214782563847118823462),(1664,38690090808156167008919572),(1665,1148555359436939483),(1666,1148541614534877394),(1667,12544222866020157857817),(1668,108203325436006141721624614),(1669,2056382),(1670,1040453574143418569),(1671,122060220833993),(1672,4686017987457581563935),(1673,1603340298196131876),(1674,17114579125),(1675,15385052987366524493901),(1676,108203214755541699262603271),(1677,1148545463832150192),(1678,13134568226422474448964),(1679,17114300592),(1680,14093889002893308944478),(1681,140203236507838),(1682,108203214755541699463929863),(1683,108203325436006141721239559),(1684,9003002018100078477460),(1685,8560194582591139094664),(1686,7748752017072907259828267026866208),(1687,108312969494662),(1688,99135754568056224505602065),(1689,8634103167071704154212),(1690,108203325463028289376133158),(1691,13909313446075121041416),(1692,1148545463832068262),(1693,1004372544013008958),(1694,73752592532275842887622813),(1695,115459463005963822713192542),(1696,139649856028688),(1697,1603340298196131908),(1698,604182447060917304153515196564),(1699,70730204196258027646017668),(1700,114860497225871229635403853),(1701,269902968788186869195566759980),(1702,8560262138234951237713),(1703,127558852821167),(1704,981902380337037398),(1705,1071984270166704294),(1706,2596405950115504701278193147478024),(1707,972895731106521223),(1708,1531274456948449348),(1709,99135754586070623149162501),(1710,8117540287063193264261),(1711,14295670941),(1712,11811676221),(1713,8523368657784785150088),(1714,1117012568382709880),(1715,136904097587413),(1716,604183655912936430039030988932),(1717,604183655912936430039031259283),(1718,7708157487304476525842498000166994),(1719,38690312245655041886314569),(1720,9187505472788638302376),(1721,38690312137563702892658720),(1722,4685909894467642720287),(1723,122408425186410819356295234),(1724,119688342092277903713206338),(1725,9187577547977144311956),(1726,38053532912196205379338906785620492355),(1727,12987084341976450637856),(1728,104465752785053),(1729,15704998065),(1730,15772401790),(1731,122060220809287),(1732,1040450275608510599),(1733,959366236432547868),(1734,1540241),(1735,130307430383781),(1736,70125667467949770584162437),(1737,8560262142083443769477),(1738,73752444949314404689027219),(1739,316941969976585268889523585044),(1740,124826313813717562738720830),(1741,8781695141208057831625),(1742,118211661054084),(1743,2596462902913983726151949458571296),(1744,14093889002893308969054),(1745,186931204554819),(1746,108203214755541699263078479),(1747,1765480330611507246),(1748,936845489248256133),(1749,104465551450281),(1750,9408825884671951388870),(1751,1148544913740734662),(1752,316949223900460361085373349920),(1753,136905573982361),(1754,316949224417000721996034310176),(1755,106390194929471082819952657),(1756,1556519),(1757,8191282197671789592710),(1758,1035950524204638342),(1759,9187451443338951557268),(1760,316949224417000719246785421332),(1761,8117414155484079947909),(1762,14496768021),(1763,1040450275608436883),(1764,1031427680908943508),(1765,118759403790489),(1766,136905574064281),(1767,7707583075871918369900481097465876),(1768,131404995559591),(1769,118761685827750),(1770,119860593524803),(1771,140203437908145),(1772,2089136),(1773,7785431306752970793092),(1774,136904567357641),(1775,1098995419684708505),(1776,1035950523265114246),(1777,69521204589670402100879494),(1778,118760611717255),(1779,136904567333017),(1780,2596440612436604691929737740943382),(1781,2596448046424069914591512599199773),(1782,13023977843318948954204),(1783,2089182),(1784,8486403086198965608488),(1785,118759403757715),(1786,12752126013),(1787,110511187460231),(1788,604183654621506695800311414916),(1789,73752887527039391577047172),(1790,7010555451371156209756),(1791,2089194),(1792,1855553423341961320),(1793,86321931624581),(1794,1121526065091354820),(1795,14093889002891698167870),(1796,118761685950662),(1797,12618036868861838139414),(1798,130853695758417),(1799,1067452079008948356),(1800,12618036868861838041110),(1801,123709958094929),(1802,2089205),(1803,17114800360),(1804,513182367488472074498948213792419575939139),(1805,574473394249702818400384393283),(1806,45036951316096973902757956),(1807,8449581680390569533588),(1808,7969961829217977565251),(1809,616559729435109167572779180099),(1810,13134550210372281212969),(1811,75264228868126914235506729),(1812,118761685926095),(1813,136904298406036),(1814,92919001415825),(1815,9002984002601856114836),(1816,140202632405182),(1817,8560262140434175819909),(1818,1441855),(1819,15100870723),(1820,136904834572328),(1821,123709823844557),(1822,140204444549351),(1823,17114800359),(1824,1121454038488522819),(1825,1121530461124108441),(1826,8560081976655523029127),(1827,1053945678710276255),(1828,8560262141533687939208),(1829,689126068594475075),(1830,106390194929471084095070233),(1831,70126220906298579530875015),(1832,8449599694788474871961),(1833,9003002018649833898131),(1834,8449581680389965119635),(1835,38690090871215906835947528),(1836,38690090871215908446707779),(1837,140201759989950),(1838,16711876777),(1839,122060489294039),(1840,959350843269759043),(1841,316951037510550711912844738592),(1842,923334691171475592),(1843,1071984268556181680),(1844,8449581681490282537161),(1845,1053969867496276104),(1846,761192459464155203),(1847,106390194929469984247906335),(1848,106390194929469984247898141),(1849,8559901806278054846531),(1850,8658034755),(1851,855768051034824771),(1852,574473396463330121643503198275),(1854,1360019),(1855,5645320746231573061699),(1856,557138307605726131259400577161),(1857,70126147096801536703266948),(1858,92367097454645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59a72ac1171ca9 0x39d40774e7b80f2 0x3bc65689d681df 0x2d0a656c69d01df) (w 0x1d3c72b88bf00be 0x2c625a1c3a1074a 0x338e6828ce30cc6 0x149c2b384991ba9)) (q (w 0x138c6be85070a52 0x270a6bec0ef0ce6 0x3a1e3d08dd5815a 0x261c4e5873f1686) (w 0x35f44dd86a10d12 0x32b44eb80ef0ce6 0x2d0c34f89b69687 0x1a7c0774b4381de))) (q (q (w 0x395c02f81669afb 0x261c74387411d13 0x26dc07786730d42 0x26fc65689d71afa) (w 0x1a844c34b439686 0x2d0c39c899f064a 0x3be0778cad13ae 0x272a5a1c6891395)) (q (w 0x15044df87470456 0x22d2115c0ef0e62 0x267a656c9d1148a 0x7f41038987064a) (w 0x3a2e36686409afb 0x276c6beccad1afa 0x275c39f89cb0e7a 0x1cfc4e586890456)))) (q (q (q (w 0x35f2115c22b13ae 0xa4c3214d7d8d12 0x1cc43458e05195a 0x1a2e30e8d7d13ae) (w 0x16e45be88e51c0d 0x32b61d283a316e6 0x26dc73c8e731cb1 0x14d429f89bb1afb)) (q (w 0x3bc3d08cad137e 0x275c34589db0456 0x3dc0af4cad906a 0x17c73ccaa709f6) (w 0x3a363a78e57117e 0x1e6c747c3a1074a 0x39ce73f8e729d23 0x15444dd89b71d22))) (q (q (w 0xda465689c30a8e 0x8ac07789d1116a 0x20d44eb868b13b6 0x187431e86430526) (w 0x14fc6be89c2995b 0x26ec11580ef0a76 0x275c656879b0e6e 0x35f634589db106a)) (q (w 0x395a73fce730e9d 0x13ec07b8e7310d2 0x26dc73f88bf154e 0x26fc1a389c30aa2) (w 0x26ec4cf879b1afa 0xe8c65687370e72 0x8ac07783a1074a 0x275c34589db0c92))))) (q (q (q (q (w 0x3862345c689106a 0x3dc67989c30a76 0x2a9c6d184fb0af2 0x13c473a874f117e) (w 0x19ec20383a1074a 0x21a65288e00906b 0x196432a82a50dbd 0x1d3c41b88bd162a)) (q (w 0x14542dd81470faa 0x11041d188690a36 0xe9c007800b074a 0x2dca005c67b0292) (w 0x26fc3d0800b10d2 0x26ec2a385351386 0xe941d1867b106a 0x2a9439387948017))) (q (q (w 0x16ec4a8800f871e 0x2dcc28a89db0b5e 0x218a220c3a50746 0x261c04784411cf2) (w 0x26ec3d08e590cfa 0x14fc2a589c3137e 0xe9400589b70aa2 0x272c11580ef0742)) (q (w 0x30dc4eb40ef8d16 0x1b845b240ef81de 0x16e42dd89db12a2 0xbbc18e422b8b5e) (w 0x89c0478e6a8883 0x1a0434189b7130e 0x22f43d0874f0ce6 0x272c115851514a2)))) (q (q (q (w 0x1d041d289d10746 0x85454f89508d17 0x34243eac9db0b76 0x294458a8b730a2a) (w 0x19d43a083a50746 0x22f43d0874e906b 0x1d043458675106a 0x1ccc2a687548d17)) (q (w 0x20de67989ba906b 0x2112434c855106a 0xb8418d42f985f2 0x1f5432c4cad908a) (w 0x294458a8b730a2a 0xe9c1d283a310d2 0x155455047d58e8e 0x19e44db898710d3))) (q (q (w 0x272a3eac7d50cee 0x38f44ed4d7d988e 0x26ec6be85871c46 0x1f544e586911522) (w 0x3bc4e3868b13ae 0x386629a81629b47 0x3982711cda3137e 0x138c2948e231bca)) (q (w 0x388e6d189bf0a6a 0x89c71ec37f063d 0x1cfc4ed89cb1cb3 0x3882735c74f0e7a) (w 0x59a710c6810cea 0x1cf44ed837f1cee 0x2a9c45f87a10e9e 0x39dc6e284fa9cef)))))) (q (q (q (q (q (w 0x26ec1d083a51c42 0x21d643a89ba9cef 0x1cf473cc37f13b5 0x21d445f8e7f8e9e) (w 0x272c11389869d23 0x3a42749c6750d06 0x2c6418d8e930f42 0x39fa73bce770e5a)) (q (w 0x1a047484b4b9696 0x2316462874e9cff 0x39fe73f879f1cf1 0x3a147358875117d) (w 0x39fc18a899f0f42 0x39dc29f89b70d02 0x271c6d189bf1c46 0x1624499487581de))) (q (q (w 0x261c0b28e27023e 0x100c676839f0856 0x14a424c866300ba 0xbc44cf87570a4e) (w 0xc6c18a87210e5a 0x389a735c541063e 0x389e35589870b0e 0xe242018aa10461)) (q (w 0x149c294849918ee 0xac418b85410e3e 0x26fc43a89d71cd6 0x26ec2a087551b46) (w 0x368c4df887513ae 0x1d5c713899e9cd7 0x39ac18e872105d2 0x21d44eb85411376)))) (q (q (q (w 0x21d67118da3137e 0x368e43a8dcd1385 0x388e1d083a509f5 0x19cc4e38e251c71) (w 0x154c6e28e229c4f 0x270c713888f1616 0x1cd44cf80ef10ea 0x1d646d187331376)) (q (w 0x368e43a89c30aa6 0x261c265808f087d 0x271c3408683136e 0x275c43a89c301de) (w 0x23c71b4e239b46 0x275a713c8751386 0x39ae6d18e399cea 0x34161bf8c891a09))) (q (q (w 0x1d0439e89bf13b6 0x368c4eb88751386 0x389c72b89b69cff 0x388c0b3805f1cfe) (w 0x388e7358da313ae 0x26dc3a086811d19 0x151c2a889bf1376 0x270c1d083a50a76)) (q (w 0x271c6d189d710ea 0x275a077ce6b01de 0x19cc7358da31d12 0x59a735c0ef1c46) (w 0x26da713c0ef1c4e 0x272a713ce271cd6 0x1cfc4df89db19c6 0x388c71387410e7a))))) (q (q (q (q (w 0x275c43a89c301de 0x1cec18840ef9b46 0xec0b248758252 0x11a430b4ce38062) (w 0x15c6e94da388de 0x11242f74e2380aa 0x31ac20e87589c4f 0x355c38f8754883b)) (q (w 0x1076671841d073e 0x388c72b8741137d 0x58c0b38e6100be 0x39ae3558a909caf) (w 0x398273fc72b0639 0x151c0b1816700ee 0x25440e88a889d0b 0x48c4cf8aed1266))) (q (q (w 0x16bc0b181291cc2 0x14d427185271c42 0x3a144e1868b137e 0x3982499ce6b13ae) (w 0x58c0b38e571c96 0x261c41a89d70d06 0x1a2c4df49339266 0x151c29a89c30d17)) (q (w 0x24ce41a89d71266 0x24cc544c8351c71 0x8ac52885149267 0x2c3a789cb117a) (w 0x14d44e189bf0e82 0x26dc1d283a30a8e 0x379c4eb80ef0792 0x26da115c933138e)))) (q (q (q (w 0x275c07783c91cae 0x2a2449989c71bce 0x38e63398e729c43 0x2a2471c822b1c41) (w 0xf244db8de713ae 0x8ae0778933138e 0x171667185c507b1 0x270a499c22b01de)) (q (w 0x2c2c499855319e6 0x261a544c22b1376 0x1f5471289cb070e 0xc401d885d133e) (w 0x27444e383d910b2 0x309242ec22b01de 0x30dc42e4c258e8e 0xe941d18b7313b6))) (q (q (w 0x24ca42eca89111e 0x2174499c9c30aa6 0x1f563ea89c690bb 0x2a9c499822b106d) (w 0x171241bc85d10c6 0x3bc41b89bf0a82 0x155420e45c58456 0x31c220ec5c501de)) (q (w 0x308c2e248378e62 0x10743ea89be90bb 0x377220ec85d1386 0x10746be47d58aaa) (w 0x10762e285550faa 0x10742e2c6730eb1 0xc430289868fab 0x271c1ec88590d0a))))))) (q (q (q (q (q (q (w 0x39044e5867301de 0x10743ea8555136e 0xae413d47d58456 0x7f418e831f05de) (w 0x1f5242cc9d1044e 0x107620e8673176e 0x38e41158e8f1375 0x1f5620e89d7136e)) (q (w 0x267c3728ccd0629 0x10744eb89d1064a 0x5942dc8e1c90bb 0x106c1fa841f137e) (w 0xe841d1873d0faa 0x275c11589bb01de 0xbc418d8e79083a 0x19a4335822f073e))) (q (q (w 0x10744eb87a110ba 0x2ee220dcdd50c3a 0xc944cf87391976 0x10744eb89d10836) (w 0xbc4736825a8837 0x89c335831d10b2 0x106e30e841b130e 0xae431f86cd04f5)) (q (w 0xc7418f872105de 0xf430e89d10cd6 0x2ef242cc0ef0836 0x1c84396863f0d9a) (w 0x106c01e861d13a2 0x38da42cc85901de 0x106c018803d0c0a 0x1e845a5460581de)))) (q (q (q (w 0x216418d86051386 0x26dc70d822b1376 0xc420e89d7079a 0xc4220dc0ef0836) (w 0x26da302c2e90e72 0x58c0af800b0862 0x10744eb873f01de 0x10c6743874e8017)) (q (w 0x13ec42cc0f70015 0x19f421888bf154e 0x8ac4dd83a1074a 0x10c620e89d70e7e) (w 0x276c2dc8859151d 0xb6c12f81fd11e6 0x2ccc112839f05e2 0x26ec1d089d10746))) (q (q (w 0x23c07783cd0456 0x275c39f87a10faa 0x272c2188987083a 0x14fc0b348598836) (w 0x23c42c89bf10bb 0x275c39f87a10faa 0x272c2188987083a 0x23c0b347d58836)) (q (w 0x26dc499c55110b3 0x10744eb874f1c72 0x13ec55388bf1cea 0x26ec1d083a501ee) (w 0x10744eb873f0456 0x10c44c387d51386 0x272c005841b1396 0x106e350800b8836))))) (q (q (q (q (w 0x106c4c384311685 0x14fc73b400b8016 0x271c20e89d70456 0x10744eb868b0016) (w 0xf6a20dc00b138e 0x270c2a88ce31b46 0x2c11580ef0836 0xec018815e8837)) (q (w 0x8ac005841b07b2 0x5ec07a400b81de 0x1972115c4ed01df 0x1b3431f43d9842a) (w 0x280c3a38a1a8837 0x5c00e886c883b 0x21b2218c9fb0036 0x3672276c115024a))) (q (q (w 0x1a2e295852707fe 0xbae10082eb0619 0x9723eac2c71595 0x1012111c2230592) (w 0x10d421f849b00ae 0xec28283da8593 0xf8411b84148a0b 0x1d7452d423794de)) (q (w 0x8324c3c79d0b0e 0xa9410e49bf807a 0x2aba4e5c6550cb2 0x53c30349d18c3a) (w 0x1d746cf414f882e 0x161c5634a898b0e 0x6c00e88809597 0x1ec25a1c925002e)))) (q (q (q (w 0x6a3d8c4e7023a 0x9ea260c4b90982 0x1fe418f4b4b8672 0xd40158256976f) (w 0xe4016825698e3 0xde639b83789977 0x2cda666c4e91b59 0x1dea59bc75d06a6)) (q (w 0x152c0b44cf386a2 0x7543034d7d811e 0x12842964d9d8966 0x155a6d1c0c507f6) (w 0x36b60af81630116 0x32da4e8c68f13a1 0xe5c6308cdf0e4e 0x11fc1f64cb786fe))) (q (q (w 0x183626b860c99bf 0xf845378a9b0a2d 0x375611383189537 0x2f426d5c37b1b55) (w 0x2e8a6eecc7912fe 0x2e8e4bf8ddd0e6a 0x19626eecaf51305 0x79c0f1874707c2)) (q (w 0x25cc57c86309bcf 0x222257cc4d712f2 0x25cc356873b0252 0x16e46b784d712e2) (w 0x22fc42284d505d2 0x1d74339879b0e9e 0x2e8c4c0873d03ce 0x14a44ba488983ca)))))) (q (q (q (q (q (w 0x78c32c83dd1112 0x211426a88bd162a 0x19cc3cd874f117e 0x260439e81e70eba) (w 0x25d2444c1e51746 0x25ec584868915f2 0x292c42284d51112 0x7840f2874f117e)) (q (w 0x1e6c39e82e903ce 0x19cc3ae8ba31302 0x20fc26b89749113 0x294c356869312e6) (w 0x1a7c4bc86310762 0x135452582e903c2 0x1e6c3a788bf108a 0x1cf40f3875d0ce6))) (q (q (w 0x2be60f28ba31302 0xec41db8a5312e5 0x386e0f381e10c62 0x387643a863b14a5) (w 0xc7411285d30805 0x2c2441f85270a52 0x38744b984d712ea 0x2be44b88e1b12f2)) (q (w 0x22fc525884509aa 0x79444489770e9e 0x1cf433982e903ce 0x1d745d189810f36) (w 0x1a8463b82309113 0x334c2d7852d0d12 0xc5463c831d06d2 0x135417484d712ea)))) (q (q (q (w 0x1e6c3a788bf108a 0x1cf40f3875d0ce6 0x2be60f28ba31302 0xd24287857915e5) (w 0x21d4187863b1613 0x1ce457c89730252 0x22fc42284d505d2 0x1d74339879b0e9e)) (q (w 0x2e8c4c0873d03ce 0x2c24187463b83ca 0x25c257cc73b0252 0x135c1db89750a7e) (w 0x18c41d88af912e6 0x211426a863b12f2 0x22243a788bf1496 0xba40f381e103ca))) (q (q (w 0x26043cd873d0ce6 0x25a231dc75d1746 0x25a2444c3290d42 0xedc4b886ad0652) (w 0x292c44489790c62 0x79c0f0874f117e 0x26043cd873d0ce6 0x1cec09889b89613)) (q (w 0x31e419f830e9373 0xcfe39d82e9023a 0x26e419f8add1091 0x25a434a861f0e5e) (w 0x2224422832909aa 0x25cc39d874f117e 0x1d7431d890d1612 0x79c0f2873d0f36))))) (q (q (q (q (w 0x2e8c4c0867305d2 0x18ee1db8630867f 0x3772444c1e703c2 0x2f44185433f867e) (w 0x332a584cc7912fe 0x31e44bf8b0903f2 0x4944244b09862a 0x8945848ccb822a)) (q (w 0x2eea584c2e9063a 0x7e4100827b0c3e 0x25c2184c97f0612 0x25dc29b8aa7172a) (w 0x16fc4ba88bf0a4e 0x334c5d8874f0b5e 0x2bd44a589830f36 0x25e433a859306fa))) (q (q (w 0x24b439f83690e72 0xc3230fcba31302 0x25cc184861f17a2 0x25fc08e80f30232) (w 0x31e407b8b09121a 0xc74113897b062a 0x1c7c30f430985d2 0xdd413d828917b2)) (q (w 0x4ac016897304be 0xc2442489b903fe 0xc54112822712f6 0xba44bf831d18f2) (w 0x3dc584890d067e 0xc261bd8b068257 0x7e413d83750629 0x4ac4bf8bd10616)))) (q (q (q (w 0x1bf2095c2e91b56 0x20c4453433f8996 0xc741178cca8c3f 0xca44868bd115ee) (w 0x1a0c4bd89790e72 0x2604174897f0cfa 0x31e409589691746 0x2c262df8cd2914f)) (q (w 0xc541b4837d1296 0x2b44bb8af51306 0x4ac4b48ba31302 0x2adc28c412b914e) (w 0x2ade4bf8c66914f 0x26025d1ce2302cd 0x14c470f4bb18eb2 0x118c2074bbb89c6))) (q (q (w 0x377635587529997 0x1d5a70dc47107a9 0xf745e94e1d8d56 0x1d742dc878497a7) (w 0x14462c385109c43 0x1d3a712c53b02c5 0xedc3408bc5117e 0x35f60948d7c978b)) (q (w 0xbaa71bc6e11769 0x17fa175c73906b2 0xd4c4964e398812 0x79407b81230606) (w 0x3906095896b03c2 0x19cc3418a911301 0x19cc3a68bb09c97 0x152c72088b89763)))))))) (q (q (q (q (q (q (q (w 0x392c66c4e579026 0x25a419289811b7e 0x152c70f89791cae 0x25ac0f381e112e2) (w 0x204c7208a4b0256 0x1a744bc4cd992e6 0x1dec5d887590c62 0x36fc28583b10af2)) (q (w 0x79c0f087330a9a 0x204c7208a551496 0x204c72081629763 0x392e1bf8b269c83) (w 0x1c272bc79b1306 0x105c303814703aa 0x29445c9887f0a2e 0x143a788bd118e))) (q (q (w 0x1b22004c00d0012 0x16dc1ef80090d02 0x201c44f87bd0952 0x4443e487cd0fa2) (w 0x39042a389770b1a 0x395c3bc877b08ca 0x2ec44c0832512d2 0x78400680050606)) (q (w 0x25cc4be896d04c2 0x52426e8a551026 0x25ac42284d519b2 0x160f281e70256) (w 0x26335849b0801 0x379a006c07702bd 0x2ada038c67b118a 0x25a2002c0050692)))) (q (q (q (w 0x4ac4b583231bba 0x2aba130c7330223 0xc9c4c044658012 0x25ac4b982610f7b) (w 0x16002890d0256 0x399a130c1d31cdd 0xc8c48647cd8dce 0x4ac4b588350fa3)) (q (w 0x1ccc3a986ab12d2 0x23160fd825e913f 0x1f54424827b0106 0xbc41778225043e) (w 0xdfc4bf831b063e 0xc9c4b4890d1093 0x260c095896b064a 0x1444f89810eba))) (q (q (w 0x1ab44b8400592e6 0x1a5472b897b00e2 0x4ac4b5832512d2 0x144b9889f1302) (w 0x260c11e894a800b 0x1c61b4837f06fa 0x25ac1928b2712d1 0x237c3a680710256)) (q (w 0x395c3a7489f800a 0x4ac4b5832512d2 0x227e44f8005117e 0x25c46f38c4b12f5) (w 0x1ccc0028893169a 0x164b9889f1302 0x25b6095832312d5 0x25cc4bec7330ea5))))) (q (q (q (q (w 0x14339889f1302 0x25ec5b08982800b 0x2c544598a6f0eba 0x25e44b88ba510aa) (w 0x1d6438e87310aaa 0x79c0f281e30ea6 0x227e002858709ae 0x25ec5378b171111)) (q (w 0x1a74348897112f2 0x78e33981e30d52 0x22fc3a786731091 0x25ac19289691cae) (w 0x32dc49648498256 0x25fc4248aa7173e 0x4ac4b5800509ae 0x87c6308ab89093))) (q (q (w 0x2e7c496831f12fe 0x22cc46f885500e2 0x21244c1875d108a 0x1426b81e703ca) (w 0x25ac19289691cae 0x164c60948498256 0x7840f283530216 0x25da444c12b12d6)) (q (w 0x21244c08ba1113e 0x21244c0800503c6 0x1cc4088890c83c7 0x1dd4319411183c6) (w 0x1ee44598ca70606 0x13ec42f885510b6 0x25ac0f381e103ca 0x1c418d46338256)))) (q (q (q (w 0x79453488b30ee2 0x1c8400284d703ce 0x79e2a7875880e3 0x1ee418180710ea5) (w 0x161c27c885f10aa 0xedc4b881e712ee 0x25b44b486ab0c66 0x7840f2811112f2)) (q (w 0x4ac4b5810709ae 0x1ef400281e3121a 0x4ac4b581e3121a 0x1c62a88ad0800b) (w 0x155a088c5511171 0x78e0b1815f011e 0x260c3a38e3f12f5 0x143a089810e8a))) (q (q (w 0x79e3488b60800b 0xc0c319c3490739 0x41c195885f0f72 0x25dc48689710b0e) (w 0x14e42a0853d12f2 0x1d4c3ac89730e62 0x79416d86ab0ea2 0x25d4095896b03c2)) (q (w 0x15043e84771800a 0x25a400289750eb2 0x1dd6095896b0ee2 0x36cc38f8721107d) (w 0x25b448687bd8a82 0x144ba87750d22 0x1bba3b8c77112d2 0x1bec3818775892e)))))) (q (q (q (q (q (w 0x212601e83d48fa3 0x273244fc53f1561 0x3a0412f496d89d6 0x14d44bb883904b2) (w 0x2c7c14b828f09c6 0x22244a5836712e6 0xe6c496837d0672 0x243416d8c67190a)) (q (w 0xc94193867312d2 0x144ba897f0e9e 0x1cf43cd812b12d6 0x25da444c7711302) (w 0xc0c59b80f71c4a 0x319c6428349125a 0xc9c4b4890d05b6 0x7844bf81e5064a))) (q (q (w 0x4ac4b5800512ea 0x1ee43b889810f36 0x222445f8a551192 0x260c4bf8dfe800b) (w 0x2c4894005800a 0x4ae1d3861a8017 0x35ea0f0c46f0a09 0x4a427641e58e66)) (q (w 0xde62988378874f 0x371a237c54b1ca9 0x150c46544ed8a7e 0x186e39d8d3c8a0b) (w 0x34d23b8c6751a11 0x19d469348898cea 0x243616f80a29197 0x54a489c3270015)))) (q (q (q (w 0x1cdc41141538e72 0x88e34a82229047 0x35aa496c5311cd1 0x163c521494b8e76) (w 0x25ae3ce8b1e92d3 0x30b24b8c79d1c41 0x116c22c49738d0a 0x25d63a08dc088b3)) (q (w 0x229a4bbc79d19d5 0x113c2f848a78e8a 0x139c4a545ed8bda 0x252e3ce8b368be3) (w 0x345a4b8c74512e1 0xe3437649798b1e 0x25ee2c78d488ddb 0x35ba4bfc7a11b61))) (q (q (w 0x1ec57d49818f42 0x18645bb49839336 0x290e6608df0939b 0x13d217cc2f909f5) (w 0x135c1db8ab796ea 0x2a6654c8a6e962f 0x2f7465382370c61 0x2e9442a885b162a)) (q (w 0x2e1a11bc61909ae 0x4ec28d4b1f8da6 0x2cde3a383e109be 0xbc46680770759) (w 0x1d1c51448cd8e5a 0xf8432a4b618e82 0x2db25c3c61916ef 0x294428a840f09aa))))) (q (q (q (q (w 0x2db64638b93117a 0x2c425d8ca1f1a65 0x1462383c7130e0e 0x89412d4b118276) (w 0x1a0c4ce4c1380ee 0x1d3c2d68608985b 0x16bc71c86588b5b 0x101c2ab852d0e0e)) (q (w 0x21fc45e8b150e92 0x22fc55384ff118e 0x4c09b4cc18e9e 0xf8428d4cd98032) (w 0x13a42964ceb8e8e 0x163c56a84f49a13 0x43a56aca55154e 0x1e8e00287a30f92))) (q (q (w 0x4a439d8df910e9 0x21d617489b88f93 0x35d24dcc54702d1 0x12cc2d64d178b1a) (w 0x34ce2c68af29a4f 0x114c1d485a90a1d 0xf5c2874d35888e 0x16fc2dd8a0c9a7b)) (q (w 0x25642dc89669a93 0x3469a4d499a92 0x804188872d1ad7 0x21d4094873b11ba) (w 0xbb46b548dd86c2 0x4a439d83110e5a 0x57a6b5c36110ea 0x16a428784e7119a)))) (q (q (q (w 0x1cec225845507ae 0x35be1b0854b0252 0x604224856d1a79 0x57a0c0c4e70f62) (w 0x1cec0c047b18252 0x1cec4668d348303 0xc1c0c048cd8252 0x1f543d88077119a)) (q (w 0xd8446e8d6b1ade 0x21d4094835f06b2 0x4a439d8af70a96 0x88611082568303) (w 0x604094807702c9 0x97472288cc8f63 0x2336100836110ea 0x17c246ec25102d1))) (q (q (w 0x80412e88cd011e 0x2336094818111ba 0x1dc3ea822104f5 0xbb46a28d3508aa) (w 0xd7c1ac83610e5a 0x4a439d830b0622 0x34d2110c18110ea 0x9240b24359875a)) (q (w 0x23760c081290442 0xea41eb80771665 0x1cb41768e2f0a1a 0x21d4094873b061e) (w 0x237411082010302 0xd6459985f09a6b 0xd8446682530f62 0x88410088dd1a6a))))))) (q (q (q (q (q (q (w 0x4a439d88750302 0x23b40ed892a8303 0x7440ea88ea8443 0x1c845fb42218442) (w 0x5c00e88aa84a7 0x33421acc9030036 0xa545a545f1844e 0x70c0cf81a1056e)) (q (w 0x15c29541a1838a 0x1d8c2e087848f63 0x4fc2e488a6919b 0x4fc2e1851891bb) (w 0x2b442c80bc8b87 0x171c56d4b4b8aa2 0x180a69ac0050b82 0x311269ec60708b6))) (q (q (w 0x1459f4c45800a 0x206e002881a967f 0x2d6a008c0050021 0x143d74b5b800a) (w 0x1ea600287a88f5f 0x200a3d6c0050f59 0x144024803800a 0x20060028800900b)) (q (w 0x9b23d3c0050f4d 0x144c4426d800a 0x160028ada9313 0x1c0a56dc5670bd5) (w 0x1c2c5ef4d45894e 0x249c29a8a0a97bf 0x14cc2a6891a9ad7 0x150448c4d6b9ad6)))) (q (q (q (w 0x1aac05e4d6f93e2 0x44c08f8afa9af7 0x3706530831c9b63 0x6e26e3c7ad1005) (w 0x35ba0dcc0e701d2 0x38726b7c7491ad6 0x275418e4de78e66 0x89c347866a93ab)) (q (w 0x7bc4c74df18c3a 0x2344744df99406 0x102432c4dff922e 0x292c33b86190c62) (w 0x1026470852311be 0x1bf270ec6ef0df9 0x3772710c293050e 0x1abc2454e258e62))) (q (q (w 0xbfe17f88928917 0x7400b801b1109 0xbdc3d14e39942a 0x188c073804f108a) (w 0x14545208029031a 0x13e427a877b0eee 0x23845538a5516a2 0x1d74544897111be)) (q (w 0x1d142dc84d70016 0x39163d784429c83 0xef4073804f08fe 0x145452085ff0052) (w 0x2d4443f84f909ea 0x237c47088e5154e 0x39563a285b909ae 0x395e25483df081d))))) (q (q (q (q (w 0xc3433282ed1101 0x3986630839c85db 0x189618186251885 0x217c42a87b91166) (w 0x1c5431244fd89fa 0x1c5627585268c4b 0x28ec12e80871101 0xbc12c4a3b8d36)) (q (w 0x20f405e4c4384ba 0x1cf439f8a2a9ccf 0x39ae29d86169cd3 0x18b2736cbc10cdd) (w 0x21cc2ca4bd597aa 0x100c2954595900e 0xf7c28a48738d16 0x1f4a737c73d0b8e))) (q (q (w 0xffc33640118022 0x14fc59c42298452 0x2ce607387a28fa7 0x39ce2db85b1108d) (w 0xc6c5bfc21f16fd 0x2dfc4794e75863e 0x29143cc4b7f863e 0x39e61d98e449cef)) (q (w 0x1422671cce307a9 0x3a061e581270a96 0x1d142e4813f0a31 0xdfc1be8a3312c6) (w 0x287a742c85514a2 0x13ec1d883b71c0a 0x27ac5a181071d0a 0x1144225854f0aa6)))) (q (q (q (w 0x381626b86b908aa 0x1af435d86911815 0x14e47028a089d0b 0x312a702ce85142a) (w 0x38144fd8e858e66 0x313e6238c4f1362 0x2662702c2270ce1 0x3a261928e8785b6)) (q (w 0x3a3e6278e8d945e 0x3a1a748c3251331 0x132c37c4e938d06 0x18fa74ac6b90d76) (w 0x1ae4225863d1092 0xdfc51948498d7a 0x28cc6a48e069d2f 0x144c1b4837f06fa))) (q (q (w 0x1d043a788bd14d2 0x3a6e02b84009d33 0x19aa74ec23d12c5 0x377c4924e9f8d12) (w 0x266439d8a2f0652 0xe4474789b105b6 0x1743344ddf989e 0x3a8635e86bb0cd6)) (q (w 0x1aec1178c770ce1 0x384c2074ea38d7a 0x15e42c38b93142a 0x1e6c3a78bc5118e) (w 0x1cbc39c8bb1076e 0x1004290851f1b0a 0x112c35f842713d6 0x19cc35e845508a2)))))) (q (q (q (q (q (w 0x3cc417442787ba 0x2f64187872f0a3f 0x19c2709c6bd0d7e 0x1af435d866b084e) (w 0x3a960568a14884f 0x89c2df8ea79332 0x109e39e842719a6 0x16bc2e485271aa1)) (q (w 0x334c22a84510896 0xdf45198963084e 0x1ce45d88e9306fe 0x112c7518e130e3e) (w 0xe441b4845508a2 0x3a3c4d88c4f145e 0xfb2213cddf13f6 0x2512627c8471062))) (q (q (w 0x377e07b81211a02 0x109e2138e8f177d 0x384e332812502bd 0x1b41228215185d) (w 0x7a44cc82df06b2 0x1fec39c86450402 0x1d3c5e288c9143e 0x114422582bd0f42)) (q (w 0x1cfc35e86b908aa 0x28bc4f5867b0b0e 0x38e41ea8427144e 0x14d429d853f13f6) (w 0x1154228844b0a82 0x25d2747c3911c26 0x2afc4cc4e938f42 0x9e413b867d0cea)))) (q (q (q (w 0x9e431f8a1e84f3 0x19cc3a98a2f0cea 0x3a9a55fc6bd0d72 0x27ec6ef87a105b6) (w 0x28bc57b8ddf8252 0xe447478abf1412 0x17aa55fc427144e 0x28cc6c2cd85070a)) (q (w 0x28fa751c45508a2 0x2df44728ea78f3a 0xf8475185b917da 0x154c4fd89eb1c72) (w 0x112c55f854d0aaa 0x1d1c1b4845508a2 0x109c5138e8f1412 0x83c128815e957f))) (q (q (w 0x28bc33a8ddf0616 0x2afc39c87351762 0x112c1398e8f1412 0x289c709845508a2) (w 0x83a55fc391084e 0x377c185816904a2 0x112c1398bb10cea 0x289c709845508a2)) (q (w 0x83e1c88abf084e 0x377c33982790c7d 0x1ae4107873902c6 0x109c5138abf0d7a) (w 0x94655f8c34841f 0x35446f98ba3105d 0x2afc1288a2f041e 0x1154228844b1c26))))) (q (q (q (q (w 0x3a244d8420f8722 0x9541184251841e 0x1c840b3831d00aa 0x94451787590eaa) (w 0x28ba128c42704ee 0x1e8474c4255864a 0x14d42a38a091c72 0x9e622a84510896)) (q (w 0x112c2288e991c71 0x1e7c7514abf88aa 0x11442258e39157e 0x258a55fc51308aa) (w 0x294428a85c906fa 0x28cc3cd874f117a 0x15444f583e106fe 0x27ec39f84d7157e))) (q (q (w 0xb7c5d7427984f2 0x1ae4228844b0d76 0x354429d853f157f 0x1154228844b04f2) (w 0x9e61288427144e 0x9442aa8553157d 0x30d633e8e86975f 0x289c5d78a2f04f2)) (q (w 0x12cc58b4279884e 0x28240368bb10b0e 0x316c34e89fb1c72 0x28bc2a685530a82) (w 0xb6c1ac89991d22 0x1154228844b05be 0x19cc128820f1362 0xca45a1420f84f2)))) (q (q (q (w 0x9e6194899884a3 0x114422a820f1686 0x26c2213c2db0896 0x1cdc31e454d864e) (w 0x2c5e35e86b90792 0x9cc6b883231361 0x2d0c16d89990c42 0x112c2288455041e)) (q (w 0x83e1c88427145e 0x134c424c5451091 0x1be43ac87ab085a 0x287c39882df0d3a) (w 0x1aec2138a2f041e 0x1af435c84510896 0x10b44248abe841f 0x1a743d586f90eb2))) (q (q (w 0x1af435c86bb0e62 0x21260568abe884f 0x162455fc7a10b59 0x114471c894503b6) (w 0x2ebe4fd84550896 0x1e842c381dd0b59 0x27ec5d78b2b1686 0x2c5c216842f1c72)) (q (w 0x26fc25388491d2a 0x9cc31e863f0df2 0x266435e86b90d76 0x115422882df06b2) (w 0x10b62138a2f0896 0xd84217c3251361 0x12cc39f8baf072e 0x115422584511c72))))))))) (q (q (q (q (q (q (q (q (w 0x16340ed85ac8df3 0x26c46af89450f42 0x1be451784b3064a 0x1154228844b1c72) (w 0x27ac0568a2f0e7e 0x2664107842d0d3e 0x115422882df06b2 0x28bc61a873f0896)) (q (w 0x1ce4217442d884e 0x26642138a2f085a 0x10b63988490884f 0x1e4a213c427143d) (w 0x124635f86bb041e 0x8c237cc11702c5 0x192413b831f1c46 0x26c2424c20f02ce))) (q (q (w 0xedc5c589bf862a 0x14d429f89fb13d6 0x1d3c45f8a4b1092 0x266433c8619041e) (w 0x28cc3cf84270e86 0x35444cc82510922 0x3a94225845108aa 0x90418f42519332)) (q (w 0xc8c49285411912 0x28bc4df899904ee 0x11442258d5104a2 0x906324820f08aa) (w 0x26c2128c20f0629 0x212612884919d22 0x31724dcc1271371 0x29bc1ac889b00da)))) (q (q (q (w 0x112c15e8c5b05be 0x109c33c845508a2 0x8543a982411332 0x28bc18d8721063e) (w 0x26c40f7820f1092 0x906213899904a2 0x1af435f84e30e5d 0x9021acc73b05d2)) (q (w 0x1a5c3ac424185b6 0xc62213c241144e 0x1a445134849977e 0x31fc50a4b178482) (w 0x19a47508c0b0802 0x1af422886bb162e 0x109a595c241144e 0x1a5c6058a150a9e))) (q (q (w 0x289c35e86bb1656 0x89c13c44278482 0x1af42138a2f0cd6 0x2d0c1208a270d76) (w 0x1a5e225845108aa 0x2cae3ae879b0eed 0x9e2457c805115d 0x9362138a2f049a)) (q (w 0x1a5c12683271091 0x2d0c2138a2f041e 0x83e225845108aa 0x9365d08c0b1c71) (w 0x109e4cc8325137d 0x3a3234bc2f1105d 0x904513820f049a 0x112c22884550d7a))))) (q (q (q (q (w 0x47c0af420f8d76 0x936578882e8483 0x83c4cc8b1704a9 0x9444d8420f85b6) (w 0x2b405e420f841e 0x95617487c884a3 0x112e35e86bb13b9 0x38123e4cb190a4d)) (q (w 0x18ba424c6bd0d76 0x27324dfc2810506 0xf8464049cd876e 0x2c5e089882e93bb) (w 0x92e02a824b0461 0x14a258cc05d0a51 0x2c544ee4b8b8806 0x17420149dd94a2))) (q (q (w 0x8de33f8236975f 0x1bea5d8c75d0ef1 0x2efe10786b90d76 0x1fc261ac1e904bd) (w 0x1a445df4c5d8f5a 0x30945f68a3298ff 0x2e9442a8a51162a 0x27ac1f0858709ae)) (q (w 0x20d42aa8a0913f6 0x2efc33986bf1b66 0x2512612c7550c32 0x83c1cd4c8186c2) (w 0x3206640839c9bbf 0x2dda6f9c20f03b2 0x2d442918a370e26 0x1d0c2dc897111c2)))) (q (q (q (w 0x3a1e2c689449c27 0x1dea744c20f1bb1 0x26c42c389cd18aa 0x309441a873513f6) (w 0x316c63f8a270ce6 0xd2434e8a1f1332 0x1e743ae820f073a 0x94450a8e891466)) (q (w 0x25124e6cbbf0d56 0xd8451989631a2e 0x35c41bf837d0692 0xc8c4d88df3062a) (w 0x94450a89cd124a 0x9cc355869d1332 0xedc0614273977e 0x27362dc85fe8187))) (q (q (w 0x2e92612c12302c5 0x32aa5d5c7771756 0x13e262dc0f70762 0x16c2014c7f89aa) (w 0x9cc1938a2e9957 0x16b42c68c809d1b 0x83c50a87a11be6 0x32061398a2f094e)) (q (w 0x28bc492869504f1 0x1ae435d86fb04e6 0x3a344d84279841e 0x1cf437d86731902) (w 0x3a245198273145e 0x83c35c86bb0dfe 0x287c35082509903 0x28241ac89fb076e)))))) (q (q (q (q (q (w 0x2e4c20b841907c2 0x1cf43cd874f118e 0x1bec3398e891466 0x1ac1398a2f094e) (w 0x132c4f584d11206 0x83c35c86bb0dfe 0x9e45138c810a9a 0x9e61398a2f124a)) (q (w 0x30d21acc5b91301 0x153620c863100be 0xd241b08e8715e5 0x1e12492c273145e) (w 0x35624c0c5bd0daa 0x227261ac3b70b02 0x214425b4c818f4e 0x86c1f48770896f))) (q (q (w 0x141a785948437 0x214626f87a88b2b 0x158e3af85630eed 0x52e64a814b12e9) (w 0x4ee09d81410f5d 0x35663b0834d0ef1 0x100a6f9c227063d 0x1afc3c94e8797ee)) (q (w 0x36143c94e8d8d76 0x115422886bb0d7e 0x16143044d859466 0x3a3e1be839a8b0b) (w 0x1afe35d86bf19ad 0x3a7256ac4d715a9 0x28bc3cd836906fa 0x2fba66bcddf04e6)))) (q (q (q (w 0x32a40b18e230a3e 0x147e13c853b02ce 0x3002748c0310a11 0x29a466b4c01825a) (w 0x85432d4cd7917a 0x1e6c66b874e9d2b 0x335e1398a2f0e7a 0x147c711869717ed)) (q (w 0x14ec5a58ca902ce 0x9e41288cd71412 0x129c55b451f942a 0x2ade7448a328d2f) (w 0x134437f451f8a3e 0x19ec19f89ea99af 0x28bc10786b90d76 0x147c3398a1504e6))) (q (q (w 0xcfc2258a26867f 0x147c3398ea51332 0x334c4928c14867f 0xcfc1398a2f041e) (w 0x147e03684168897 0x28dc4f586ad0df5 0x2dcc1ee8849144e 0x16e42254849948e)) (q (w 0x2122225ca33067e 0x29445348ddf06d2 0xc943a78999117a 0x1ae435d844b1362) (w 0x28bc3cf8741041e 0xcfc51985b904e6 0x1aee04182408897 0xcfc28985f51b09))))) (q (q (q (q (w 0x195a225c44b0f02 0x592151c2a3054e 0xc41ea4849824e 0x28bc3cf8ab6924b) (w 0x251250ac33f04e6 0x20bc55bc963181a 0x2140ea81db018a 0x1f4c0b0890300f2)) (q (w 0x9e422882770a7e 0x3a3451947d3867e 0xcfc1398a2f0f3e 0x9cc2138a2e981b) (w 0x367455b442786d2 0x240c062882f0216 0x20c044807713f6 0x58c0af89eb0a6a))) (q (q (w 0x9e422882770fa6 0x22e213bc0f7067e 0x38b448147d38a7e 0x1f4c4f584b31173) (w 0x303419f82770c0e 0x1dc213bc0f704f2 0x1a9c2948a1f07ba 0x9e41398a2f0a7e)) (q (w 0x27ec2c38cc0956f 0x27ac5d785290a6a 0xc0c0f4825f156e 0x1ee458a887f04ee) (w 0x1d3c46488bd118e 0xcfc2fa820f08a2 0xb8410a8c89181a 0x89412680830636)))) (q (q (q (w 0xc7c1138a270e7e 0x9e41b4844b1412 0x28bc2138be51362 0x334c519442784e6) (w 0x9cc5178c0d86fe 0x124460ac315084e 0xc6a248c273145e 0x33061708bdf1d2e)) (q (w 0x22e64b18d9d1171 0x9dc3e9837d13d6 0x9de13c833f01ee 0x287c2c4832b13d5) (w 0x19144a289fb156e 0xec08f812704be 0x1c841268a270106 0x322410a8225044e))) (q (q (w 0x1af435c831f0636 0x2a9c13c833f041e 0x1ae645e8b15117e 0x9e435ec53f10b1) (w 0x14b4019896c943f 0x89c3238baf01b6 0x3674481808904ae 0x17bc4b18a1f13d6)) (q (w 0x114435c837f06fa 0xcfc2fa820f08aa 0x1156463887f04f2 0x894126808302bd) (w 0x22e2126c279063e 0x1f4c4f5824d06fa 0x9dc18181e908aa 0x23243dc8279067e))))))) (q (q (q (q (q (q (w 0x29a466088c710fe 0x109c2258a09117a 0x9362488c151362 0x1cfc5198e59144d) (w 0x1d3c1398a2f0e7a 0x93413bc273145e 0x3032126ca150922 0xd24107839306d2)) (q (w 0x83e1398a2f049a 0x2a8a126c5bf1465 0x47c58b4427876e 0x9344b1445584f2) (w 0xcfc6148af5049b 0x28bc2178491841e 0x932139c99904e6 0x16bc19f86bf15da))) (q (q (w 0x10be1078455049b 0x13ac1788e870a59 0x57c0418077105e 0x282422886bd085e) (w 0x9e410785af0896 0x1af4201442f84e6 0xdf418f852d044e 0x16fc5c0896309aa)) (q (w 0x1afc45f8a33154e 0x28242288a1504ee 0xcfc10785af0896 0x10bc4a2827304f2) (w 0x83c12684911362 0x14d4432424d84e6 0x9e412689fb04e7 0x83c2d7844b1412)))) (q (q (q (w 0x93608687a8841f 0x83e1078673177d 0x22ca13bc04f1671 0x9e635b826b0ffa) (w 0x171c28a84891b41 0x9e635a8278867f 0x1ffa217c6c50ef1 0x1e6c6d0444b8666)) (q (w 0x133426083c088a3 0x714309879702f2 0xf0610785d915de 0x1de222ac3290179) (w 0xf044da44918ec2 0x12241ef84511346 0x1d042bc85810886 0xdba1e0c9af0746))) (q (q (w 0x1144669832f054e 0x1eb43ff44c195e6 0x1d7456a8442899b 0x90a2ecc5c10b8e) (w 0xd84121436586ca 0xf7c72246478242 0x86400246b98772 0x164c49e46bd87ce)) (q (w 0x24742bc86470d7f 0x1e6c50c47ad88aa 0x1ffe4ba8af50ffb 0x1afa3d6c6210f5a) (w 0x1ffc174873913b2 0x26a448e87ad141e 0x2b42c386bf88aa 0x1afe05686bf1d26))))) (q (q (q (q (w 0xc6a3d6c22f0cd9 0x3423ffc75b1a7e 0x346107831b06ea 0x4242c185911c89) (w 0x16463498d388b07 0x2002417c3b30885 0x1ac459548b9857e 0x25165f28cd29207)) (q (w 0x10d24b1c76518e9 0x25b62a884cb0d3e 0xe5a4ccc20f18cd 0xc944d449b186fa) (w 0x424f5c945015a 0x2c5f1810903a2 0x122440849fb81ce 0x1c445ef87850896))) (q (q (w 0xcbc3c4444b9a42 0x161c27a47658eca 0x27ec07387a30052 0x145402783250d7e) (w 0x231c5538a5110fe 0x1d3c64a88bf117a 0x135c3a089eb0f3e 0x33524f5c4550016)) (q (w 0x4aa504c6890dc2 0x28561ef83e11022 0x211a50fc20f1489 0x22e2513c58f0b02) (w 0x2bd44d442c18582 0x27ac19280ad1432 0x20be41784f49173 0x13d428a802904ed)))) (q (q (q (w 0x22fc45e8aa714a2 0x135c3a0874f192a 0x13c4fd42778016 0x231c528887f0a2a) (w 0x1d043a78c95117a 0x2e0c4a449eb89ae 0x27ac13b49fb841e 0x1afc2c387a104ef)) (q (w 0x1afe22a88b9064a 0x1ae61d983e30d71 0x191245cc5511329 0x1b8474f46458d9a) (w 0xdfc3ca49958c3a 0x160e07d858293d7 0x28be30e86890c79 0x2c6a13dc20f04f5))) (q (q (w 0x83c1bb4a33841e 0x22d610788b486ef 0x2e5a522c20f1779 0x83c5da4aa3841e) (w 0xd76107835c956f 0x3182577c20f17a1 0x83c6424b17841e 0x2e5e1078ca09637)) (q (w 0x21825dac20f19d1 0x83c1834861841e 0x23ce10788f2860f 0x5a1c3c20f070d) (w 0x83c61c4017841e 0x2efe1078c08977b 0x7200dc20f0035 0x83c280401d841e)))))) (q (q (q (q (q (w 0x8e610782388a03 0x375a5e8c20f1b05 0x83c5c14be3841e 0x30261078d469707) (w 0x1a8a313c20f0c4d 0x83c15746a3841e 0x2e361078b8c855f 0x1f52606c20f196d)) (q (w 0x83c0d047d5841e 0x30561078e468343 0x39d261cc20f1c6d 0x83c7304c61841e) (w 0x31d61078e7698cf 0x2f02642c20f1cd9 0x83c5bf4bc1841e 0x2dfe3d08cda841f))) (q (q (w 0xe5a650c15f1251 0xd242dc85bb06e2 0x8cc35f84630efe 0x1d3c45f8a5509e6) (w 0x244265bc7410f42 0xdc418a4cc182c6 0x101c2ab8cc119b7 0x29545bf8cb70476)) (q (w 0xa43d0874f117e 0x1d2428984f109e6 0x115400583250e82 0x16dc2dd85f501ee) (w 0x8cc35f85b10b72 0x161c3d08b208477 0x1d0426b823b09e7 0x2c865ed80d08477)))) (q (q (q (w 0x283c4d482e90e72 0x39c0084bdb815a 0x2bbc18540118016 0x3dc1928bda996f) (w 0x2bd450c423b8476 0x25241b08af697b7 0x33a62c38e929983 0x34564d48d151431)) (q (w 0x8cc35f85af064a 0x8cc128823b19d2 0x34fe00b88a89a73 0x22a41c9828b1b85) (w 0x5d402c8b1704f6 0x7140e482b302ee 0x24c44a7837d063e 0xa2e2bc8bb51222))) (q (q (w 0xa2a4ecc73913b1 0x11543cd89751a02 0x172411d85af064a 0x8ee11986bf1a72) (w 0x23c2145c2bf0969 0xc2c69cc9111b5a 0x33612280cd03d2 0x1f1c3fd80470082)) (q (w 0x11402580cc9a8f 0x85c1458d470a36 0x6340c780050c12 0x2c289834906aa) (w 0x17d43e387fb01ee 0xafc66d8d38819b 0x99c2fa80470552 0x22b436d8443105a))))) (q (q (q (q (w 0x11e10b800b1022 0x63e1b88aef0725 0x63c133c9eb1369 0x146c0228245057a) (w 0x1414e8217008e 0x1dfc3ad862b0d8a 0x2c28980cd0ef6 0x86c67887fb01ee)) (q (w 0x16dc2d88e730f52 0x16bc00587490b76 0x22f458a8a511192 0x22fc52a88c710fe) (w 0x3452022c7410e9e 0x13c40228047815a 0x1afc2d78455064a 0x25e408480fb0466))) (q (q (w 0x2a9c27a823b174a 0x1d043a788bf09ae 0x2cac1738c58808b 0x33c4022875d0bb2) (w 0x22f45538a5509ea 0x1d0426b874f117e 0x115400583250d7e 0x11607d823b0466)) (q (w 0x3363cd82511a29 0x16bc19280450f42 0xd5a022c2330d7e 0x1e5c650418f937e) (w 0x91402f85af06e2 0x1467f829f0da6 0x1dfc31586c50d7a 0x18644598761031e)))) (q (q (q (w 0x39c075851b189e 0x1f2c412810f000e 0x292c52a8a51162a 0x22f473984430ff6) (w 0xedc1de88c9117e 0x1e84279874f077e 0x16ec2db85b90b62 0x2c192874109ae)) (q (w 0x8ec11986bf08aa 0x11a0c7c04501ee 0x8cc35f85af064a 0x3ac4594047831e) (w 0x2cac3e78623021e 0xefc023875d0bb2 0x22f45538a5509ea 0x1d0426b874f117e))) (q (q (w 0x115400583250d7e 0x334022823b0466 0x1afc2d78325031e 0x3344ba40458466) (w 0x16bc192804519d2 0x24f2022c2330d7e 0x11e48e89a90c8e 0x3312066c77318b1)) (q (w 0x94402340eb8f4e 0x1142bc85870b26 0x18841198455064a 0x2fac51840458476) (w 0x11e2dd85b912c2 0x26bc02382511425 0x8cc35f8325008a 0x11422a890e808b)))))))) (q (q (q (q (q (q (w 0x43e16d8e8e808f 0x7e41af871b1771 0x63e174862713d6 0x2c9a10bc361159d) (w 0xc9c494421b86e2 0x2a9c5cf423b936a 0x319c67f89091126 0x297c3ea8921042a)) (q (w 0x1da436985f119a2 0xdfc4f587970e4e 0x135c3a080471222 0xa7e1638b168517) (w 0xaa61bf839b072e 0x85467f42bd974e 0x1b843698cd1135a 0xdfc4f587970e4e))) (q (q (w 0x13e442a8b15064e 0x2ed411d828b057a 0x16bc3a084d7008e 0xaf65538ba48517) (w 0x86e022821b0179 0xafe16d8887060d 0x2f2173c10b13f5 0x2a046754357808a)) (q (w 0x18c417a84fc89e7 0xbd66e786250ede 0x13f63b482cf06cd 0xbd22ecce4b06ad) (w 0x22e41ce89a10692 0x1ee465388d705b6 0x25d442f885b1616 0x2ed44da82e709f2)))) (q (q (q (w 0x135c2ec899d1432 0x18842d780450e82 0x86e10d85bb0516 0x2ee4145c21f15dd) (w 0x1ce435087d504b2 0x288c17ac2eb0402 0x11c10d85af031e 0x7400d8d3e8be3)) (q (w 0x1c8c147841a8c47 0x27ac1ca82390e36 0x18ae16d86a106fe 0x106a323c047123e) (w 0x1af6350841b83fa 0x191c193862b1355 0x16bc02385f10476 0x7f4745423b8436))) (q (q (w 0x319457745f18d42 0xb9c4da462b8402 0xb6c350839d0c56 0x10420b42e79446) (w 0x86c2ec82e68083 0x17c34b42e786ae 0x17c412f87030762 0x2e0c1b381fd0d9a)) (q (w 0xe6c4f7862b0672 0xb6c50c88b9073a 0x392c5118ce90d42 0x135c11d835705ce) (w 0x97a10dc21b0b5e 0xe4a11dc3d50106 0x272a173c3770faa 0x41c4d446479a32))))) (q (q (q (q (w 0x18643184697923a 0x1b6e2538c0e8d7f 0x2e9c484810b1221 0x1dbe35688388ec3) (w 0xd923d3c1e31321 0x24bc090862702a6 0x11e1748045008e 0x11a0a9ca1f041d)) (q (w 0x86c2bc8593031e 0x303449840478b5e 0x11e023821b0b26 0x22120c7c3271239) (w 0x27aa107c113023e 0x303449743658e4e 0x1f2e02282a90c4f 0x2b3c4f584fd0735))) (q (q (w 0x11c17987cb06fe 0x164c02286270b5e 0x8045dc40478436 0x2ed44da44fd8e72) (w 0x1f2e1748bf68c4f 0x1f3e55d885913dd 0x11c10d859313f5 0x1e8467e8d7e808f)) (q (w 0x52c13b421b8e82 0x161c3d08ce90436 0x86e08680108297 0x13c44ba80f703c5) (w 0x1e842fa87490a26 0x1fee16d8d8084ef 0x20963b08c311261 0x207a0d0c1750341)))) (q (q (q (w 0x129c20c481f8ebe 0xe1e0478386905b 0x21664aa8ba512b9 0x221e26586ad0e01) (w 0x22e609f83710635 0x2f24bcc2f117ed 0xb4437d49cb9c96 0x9ea540c6950dc2)) (q (w 0x30cc4a44abb86ea 0x29044318aa7042e 0x1144ce89290e82 0x4fc66d4ba7936a) (w 0xc9c49489b5174e 0x2e9e2ec80471252 0x2e9c50c858704ed 0x9de2ec8045133a))) (q (q (w 0x27ea313c5d90c4d 0x1a545574beb973e 0x28ac606cbf70e56 0x1144ce83dd07c2) (w 0x218c5538bea981f 0x1d0426b8c0f0a2a 0x17d402386270f9e 0x1144ce8ba704ee)) (q (w 0x1cac55740478bb2 0x52a13bc69b17ee 0x1e920a5c0470b72 0x5dc17345d985b6) (w 0xd8c163830685cf 0xb9c0e24307962e 0xdf41838393059e 0x24444a78c331262)))))) (q (q (q (q (q (w 0x17242d78357176a 0x1e6c3a788bf154e 0x342173c741008e 0x189e18581f905d2) (w 0xb6c35682c9110d 0x2e9e4a280468f9f 0x2e9a5f5c07b1665 0x19440954c0f85ce)) (q (w 0x124419980cd1166 0x1d7453487850eca 0x22cc3288c4e819b 0xdbc0a1844b0d72) (w 0x204441582a7009e 0x29a43c284890742 0x135c3a08a510a2a 0xe842448811019a))) (q (q (w 0x29a427d85150f0a 0x16045538a5514a2 0x325445f88bd0b1e 0x1d74669874f12ea) (w 0x11c3a084d70f36 0x4ae3ea825c819b 0x145441483c10981 0x294453487a9129e)) (q (w 0x50409f813b15aa 0x32541b488bf117a 0x1e6c3ae8cd30e9e 0x4144cf874109ae) (w 0x334488876101f2 0x52c1738c0f1352 0x85c495413b808e 0x44415f88590b26)))) (q (q (q (w 0x144c2788dc90f4e 0x2a9c022874909ae 0x52e3a0874f117e 0xd8466382bf1255) (w 0x17243cd814b0692 0x20ba0a5c0470b72 0x52a173c5830f5e 0x2854459433381ee)) (q (w 0x7c576892a8783 0x52c0908115024a 0x11c2e4879b1a02 0x1f5412f414b8666) (w 0xcce10082eb0d4e 0x52e09d814b06ad 0x3ee08480fb05cd 0x57c10f82270495))) (q (q (w 0x4261be831f0726 0xd2466383071261 0xd5c2e4894f0212 0x92e0a580470276) (w 0x47c0898aed1151 0x92c07b8d011262 0x17240a5894f0f36 0x52e09d8357008e)) (q (w 0x2aea125c2251665 0x3dc06642e786f6 0xc1e0a58ba6819b 0x78a225c6c117a9) (w 0x12463a4851309e2 0x2b541538581169d 0x1d74669845115e6 0x22fc09d81490016))))) (q (q (q (q (w 0xf840238e6f14d2 0x1d3c45e8a510a2a 0xd240a584d70e82 0x124408889a3159e) (w 0x1e6c18383570276 0x3360a580cd008e 0xc7a088c3b91cf1 0xa9c36e413b86ee)) (q (w 0x1d742c083c08297 0xc1e1d1874109ae 0x2fdc21482ef0255 0xd5e356822704ee) (w 0x164c1e0cb831255 0x124608780470b92 0x11c57983530781 0x1724248810f019a))) (q (q (w 0xb9418343c1808e 0xb961db83a10d72 0x2202183c2db1545 0xf0405e4491864e) (w 0x1ea451343c1808a 0x13ec27a80fd021a 0xfb43288cac8983 0x160451382e51062)) (q (w 0x13043ae8ad506d2 0x13c53484510912 0x244c5538a510a2a 0xb9626b87410f36) (w 0x1d9407e810d1b8d 0xb9457984f919e6 0x1454228804f054e 0x2a9c52a8a5114d2)))) (q (q (w 0x244c64a88bf117a 0x1e6c3ae8cd30e9e 0x334023874109ae 0x30f413d40478782) (w 0xe6c1ba8366819b 0x222449042e58be2 0x9da1e0c215044e 0x1fb44234277960a)) (q (w 0x116e22d840e87db 0x3752260cbd10731 0x2ddc3c38a2506d2 0x1d3c45e8b1514d2) (w 0x1ad435986b70e82 0x11c4cb82e90f36 0x583808a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,262470492037476332793191841836),(4,574474002033391393989526339718),(5,548888),(6,92919001415815),(7,17114579103),(8,1106912743459423043588),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(32,99135754491495030974504967),(34,544992735355641897),(35,544993836008136789),(40,12027664488512367419431),(56,123709823721625),(64,7674750854955835465861),(81,140200350449823),(86,1843241),(89,139654620700759),(94,1376296),(97,2393581855287655530707271991631892),(102,12752109740),(104,1458348),(106,35666780080896418227863572),(110,316949223900460359985526341663),(117,32038784983802034472189980),(119,8080619758073603588243),(125,462801633109047799366691617327194348625926),(132,846769649349763220),(135,1384607),(136,2150158272886700121074969509773318),(149,1044937379474096264),(157,11544084639),(165,1648378493358686271),(167,479172073568914488222725150584550262513687),(169,17114169513),(192,1008923426667438233),(199,1008889887535661109),(200,562209947727090106860807830451635083665478),(208,8191345248066774139027),(215,9003056068993060610221),(218,9187523506980571906200),(220,86441664369572614550757395),(240,125359158239381),(241,74961665921338910543388820),(242,1121517267924459668),(243,140204444541154),(245,302088805383626473667295518749),(251,10773132750418941878276),(263,8264848494286016135264),(267,12148088989),(269,25691629156803867679301638),(270,1324083581899038726),(272,711654512695975969),(273,127005338443912),(276,8560329705974398263431),(277,986386185466314899),(283,255046176864326375480163336233),(284,17114579116),(285,4706043976286440924873786215661721),(286,14093889002891228200991),(287,255046176606008890459112636445),(288,86321931550853),(289,68916889132202542184505492),(293,110512261103751),(294,119989023840511190087385094),(296,1843368),(297,16443564201),(298,8412674663849263308932),(304,106390194929469984247898137),(307,1126021964713934900),(310,1769972931565568044),(313,122060220833945),(315,127007083274372),(316,124836348801953015334862866),(317,12483674284),(325,103915996913831),(335,103915728478365),(336,3088741),(337,108203214755541699262930991),(340,17114144925),(343,140202632011933),(350,15385039471619370270793),(351,12148088991),(352,14610298719827592028177),(353,2393596711475411674350242536931350),(356,591805464962424588981524570308),(361,292182262422703458124738830358),(370,69218235147893711828230300),(371,1564844),(373,125906632220841),(374,604171565363247490315808981016),(378,15369412777),(380,69292905601647017956311193218529533989),(383,888872384004896720123672952885),(387,11342700701),(388,1433769),(389,103366241058964),(394,1556661),(405,12544240884268099248148),(409,1031434827734524040),(411,124826092160020613624643610),(415,945889557894546085716714733647),(418,1099002567986733211),(419,38387158345452511361024053),(427,127008157278377),(428,4686017986908497043529),(430,103915996954781),(434,17114579123),(440,12818825246),(441,2596462895357311828773586547769364),(443,12819202207),(444,1031445275377049801),(448,108203214782563847118823494),(451,1148544912062750873),(452,1121523314164293729),(453,14899601567),(463,80273342496835),(467,815235655193903188),(468,108311694327940),(469,109411205955716),(470,116008275722372),(471,124804368744580),(474,13134550210374361784393),(480,886416151406108129200591118360),(490,954875284611965060),(491,1026932878649892996),(492,108205022599515166208704582),(493,1026937276964839556),(501,12027664488512367419398),(502,10884056434532395089986),(512,963883583378350214),(513,1035941177416278150),(514,1035945575865442438),(516,948297737204764109415035224100),(521,12654934852911363571720),(525,9003056068993060544681),(526,1035953272983052388),(531,107598235323379625314820132),(534,136904567349449),(535,14020102023848550432813),(536,981901280825409620),(544,1532070),(545,15053020595190753755202),(547,112709740839044),(549,586815014419263926450411569160),(550,113809252466820),(552,14093884495995146715230),(553,120406322233476),(554,11275280409),(555,136901815607429),(556,38690127701652011882258509),(557,99135754550044025355288644),(562,574474002033391393987513073798),(567,1031441426146336915),(572,1067447680156934276),(573,38386863175029333870952468),(581,1121530462063894697),(582,1148545463832297670),(584,5608467797629438206005),(594,1040449725315408017),(600,2089211),(602,262470492148165809933201719312),(603,262472305868950137102397882384),(608,12752224442),(614,19949416080169151068422148),(624,14757800630218742456338),(630,1040449724912705683),(631,11946500231),(633,12581143376865792696342),(635,292182262422703458125880000532),(638,125906699329705),(640,17114710193),(642,1031448024021803144),(644,990910679573102740),(648,1531277205459083284),(651,1540282755446259734),(654,108313439240333),(655,99135754491495030974652433),(657,3449191),(678,484616593549198387544603745687694238883908),(689,1711438234393501787),(690,126941712488478997090025498),(699,9224371956933029240979),(701,106390195064580722116960288),(703,106390195064580722116526109),(705,54708579355549427737206857),(706,106390194929466135487815712),(712,1148544912062988454),(714,144295676196914275235942643404940314525740),(723,123160135106716),(726,316949224417000721995899994144),(737,103367511418527590241263641),(738,16711876713),(742,2555846082063747991168796903096350),(748,12617851039),(751,1071984268556165296),(755,140201625632927),(756,9371954918370892693659),(758,1144037465621446814),(760,125907236135081),(770,125906229428372),(773,1062976519612530855),(774,31133566489239492302766102),(781,8117535783463230546077),(783,3006791),(785,981897982156111924),(786,6247232251736958756606273399463956),(787,103366241099924),(789,1044961020316393641),(793,1441853),(795,1121530463137751241),(797,107598235323386772274618404),(800,1062977070777794724),(802,9003042556542897725604),(803,7261830582517546880698291272876055),(815,2941257),(816,38689980096168726517514262),(818,103366240837765),(837,1040453574210543748),(843,8264952076524132671509),(849,104466222629009),(861,92919269892229),(862,1099004218327802025),(863,13134550211474074664996),(868,1639370194458083372),(872,130307430383788),(877,12102005439999112716358),(878,1648378493358686254),(879,1648386740299874350),(886,17114652847),(887,1144045712428351662),(892,118761551241363),(899,38690090808162764548907028),(906,122060287959187),(908,15532708014095745040434),(936,136904768676053),(944,810733705034899477),(946,115457138711701986000478267),(949,9003029041897000100018),(950,139654822838458),(951,1062973220607885481),(952,13208413748962578186278),(954,1144045712428376238),(965,14093889002892771967038),(966,13023977846617617973310),(977,163423802254450952530827460612),(978,12617908383),(980,1787965337157812228),(981,9187541525778134745284),(982,1044962122311188615),(983,1842008532686258180),(984,999917878961578119),(985,1878051627853185044),(986,99135643779503741924089881),(987,11400664348888045944852),(988,3547445),(989,8412616116498780954676),(990,1121522765482229913),(991,14315015698960621871108),(992,3350797),(993,3318031),(994,73752444949314401467441285),(995,3547409),(996,122060287959206),(997,15503630505),(998,1148545462221480112),(999,569520428118585573870157725865),(1000,9372008966515296960686),(1001,968384432145899668),(1002,12483698857),(1003,3350807),(1006,3547417),(1007,3350811),(1008,1360031),(1009,3547421),(1010,136904567431321),(1011,3547423),(1013,3285285),(1014,3252519),(1015,3285287),(1017,3350823),(1019,30528513261097222461005853),(1020,113260906021007),(1021,104465752727709),(1022,1144037459312451680),(1023,115461676840433199319269470),(1024,1783483730447679532),(1025,1819512527466643500),(1026,1842030525603495980),(1027,14352044320389790793794),(1029,9371761233342493351976),(1030,14499618272979467206722),(1031,14794766178158820032578),(1032,14942340130748496445506),(1033,3416373),(1034,106390194929471084095447113),(1035,123709488226505),(1036,316951037953367152971569676348),(1037,2150190453584585897409895756611588),(1038,21269757543345609791706733917619093529),(1039,15385007946422381330458),(1040,8597155634079757385896),(1041,8449622216635707965641),(1042,102765336197755125881282612),(1043,15200585535083281694728),(1046,12102005421855090442248),(1048,3252551),(1049,1144045712428294318),(1050,16711852185),(1051,136904567431369),(1052,1062977070509400240),(1054,136351522684969),(1055,8486475169637500076200),(1056,136349642825769),(1057,129661795582611912733114394),(1058,15385134061506068627506),(1059,14610298737421724516418),(1060,972894627769155717),(1061,80273342496875),(1062,756685010740740136),(1063,1026900988382969956),(1064,14647106653327127003140),(1065,900800198816596040),(1067,136901815607460),(1070,118210990121096),(1072,105015844151461),(1074,122060287959253),(1076,136902687924377),(1078,954843394345042004),(1079,1143994578694602878),(1080,963850593599782998),(1081,67103352950438944727679108),(1082,117110136447109),(1083,1035908187637710950),(1087,3514721),(1088,684627416702812184),(1090,1008886589873487968),(1091,1071980419862626473),(1092,13208413752811003355174),(1093,3449189),(1094,1044962122310688903),(1096,1535794550391144508),(1098,175),(1099,3481959),(1103,1040449725517078681),(1107,945889557894546081319138025494),(1108,810728206269186100),(1109,657604719426961424),(1111,33551602663459632861003820),(1112,1035941177416278153),(1114,15503704236),(1115,38690090803656415806824470),(1116,801710008743174167),(1117,1026930674324283433),(1120,3121529),(1121,8449581680390435315848),(1122,8560081978854747472005),(1125,13208413748962577801223),(1126,115457138711701987074465879),(1128,968391031027835033),(1129,1117012568181407864),(1133,3137893),(1134,945889557894546081318667804697),(1145,17114218668),(1153,1711437685510201436),(1158,140200350310545),(1162,115154907121677145612091424),(1170,954875284611965065),(1174,1031442526463713481),(1177,123708548391065),(1178,8486403092793753395252),(1186,815221359663448158),(1189,1711437683899146269),(1193,711649014467035166),(1201,115457138711701986000461855),(1204,1878071420136366157),(1205,572010482547023901),(1206,8449622206189340754073),(1207,1148547662855143593),(1208,1720444884026662999),(1209,99135643833552435346219033),(1210,38690090808158915922665492),(1211,38387748641266716813729821),(1212,15503532179),(1213,14021056790267014291533),(1214,16712007893),(1215,36573843403010711197548576),(1216,945824880326280696911385862223),(1217,74960817064825511073480744),(1219,4685959436814605000736),(1220,8052963399303364416785811996065796),(1226,140203236565158),(1228,188),(1232,9371972920119111884869),(1240,1540255),(1244,1013427024415490181),(1246,9371972920119112179817),(1247,13134550210374361653293),(1248,8412616104406569263134),(1250,8412670170691841892436),(1252,12618117933655130808342),(1253,2089000),(1254,106390195064580722184085584),(1256,127008962560169),(1257,8412616116501197168692),(1258,130857387237542),(1260,1031423832416821401),(1262,1022574139598789428403421913126),(1269,17114808542),(1277,17046683676),(1284,140203236565190),(1295,17114325164),(1303,1099008066954502340),(1305,1013428677374435525),(1307,12618036868861838114889),(1308,12618036870511105556559),(1309,571989053166296435671879008280),(1310,846776247090651269),(1311,14093889002893308837950),(1312,12618104422856248696854),(1313,1035937876733272169),(1314,9003051563743091982503),(1315,14093889002891698135102),(1316,8560320698775009566884),(1317,3416421),(1318,12618009843414641926169),(1319,8560320698775009263749),(1320,3383639),(1321,7969952822025031950489),(1322,3416445),(1323,2596440612436604691929739217338390),(1324,38690127719664211100139600),(1325,38690127719664211100139552),(1326,38690127688139013708423200),(1327,16040476847),(1328,1071984270166614182),(1329,66498963570875804693971084),(1330,1540282755446104086),(1331,1035945576267300947),(1332,3383679),(1333,3137917),(1334,66797874472196117140832287),(1335,13208332683068834390054),(1336,7969952822025367494789),(1337,1121515614495211592),(1338,977365239832674376),(1339,977347095474798616),(1340,977365239832772680),(1341,977347096280104984),(1342,8006697660041149349940),(1343,1724949034148216936),(1344,1148547662855119017),(1345,15200585535083281694788),(1346,140198404112526),(1347,15975150612950527803412),(1348,316951037805757165537560535072),(1349,3137889),(1350,14130782474546442797088),(1351,36573474423088291454156820),(1352,136904768659609),(1353,977365238222061640),(1354,65288635654557348558962718),(1355,977365238222078024),(1356,12581143384562709635110),(1357,31133566520765789206003734),(1358,140204511649982),(1359,17114120351),(1360,136903694819497),(1361,11812462749),(1362,17114218655),(1363,3416405),(1364,2892117),(1365,73753182891143743537709225),(1366,2596440612436604691929739217649696),(1367,1044962122311188649),(1368,1040450275608510665),(1369,3449173),(1370,1013428127752511641),(1371,1071984269965263020),(1372,12752224425),(1374,999917878962102407),(1375,36574359943371621724192800),(1376,8412724170455587283040),(1377,3121511),(1378,16711876809),(1379,15385161068809309159484),(1380,689132662241525788),(1381,15385161071558088228924),(1382,7969952819276588228756),(1383,1540265),(1384,123709823844553),(1385,1121530462131003561),(1387,9371635122109512581172),(1388,103367843513964111937658905),(1389,8265145769249180598430),(1390,11946762375),(1391,1103491867922202676),(1392,1098995419684708499),(1393,968384434159108228),(1394,1458239),(1395,17114202271),(1396,2089138),(1397,12752068743),(1398,11342700679),(1399,12685058222),(1400,1556627),(1401,572023680109609020),(1402,2089141),(1403,134153036538004),(1404,4320673239638349344212589409673320),(1405,1116972980930379896),(1406,108203546823956623799140390),(1407,977365239832690760),(1408,2924885),(1409,316941969902766764647575191572),(1411,12752117929),(1412,4686017987458252652575),(1413,3514709),(1414,127554691563656),(1415,3449209),(1416,103367511432038389123325971),(1417,1071967223843987592),(1418,3383655),(1419,12685000861),(1420,972895731106242695),(1421,1441949),(1422,8781695134059420057773),(1423,127555160891473),(1424,134152566751380),(1425,1044930232648499336),(1426,1044934630963486856),(1427,1556649),(1428,134705074340055),(1429,1711437685510209628),(1430,1071984266475577509),(1431,140203236565161),(1432,127554691580040),(1433,110512261349512),(1434,4722911475605336383548),(1435,12618036865012607426579),(1436,163423802254450953630540414980),(1437,118760745934993),(1438,12581255985549651181628),(1439,314470321470415540720478142508),(1440,12617900199),(1441,981897982155882520),(1442,972888030967963781),(1443,5050926629080976591855696627310614),(1444,17114202287),(1445,15101141145),(1446,16711852233),(1447,274854729019115366590001463342),(1448,3449175),(1449,3137879),(1450,3449161),(1451,12138394501347961077792),(1452,2596405950115504647231149126713352),(1453,262468981064678267941168398340),(1454,1099004215777730733),(1455,74962182484208473156288614),(1456,136354877857879),(1457,9002984003701568995476),(1458,140203706269855),(1459,1878071421545709628),(1460,1589841045393997884),(1461,38690127670121865480208416),(1462,4204022622071227701916506236163410933364367430),(1463,126035239547753902247739428),(1464,1711471770840547420),(1465,12618144956902162448454),(1466,12581147876616525348872),(1467,886400735498763035597200875593),(1468,2596462902913983667603504900849696),(1469,126034501659974905484714052),(1470,3514711),(1471,1711434386035712092),(1472,12544222866021097578525),(1473,157),(1474,16712007861),(1475,886400735498763035597402202185),(1476,38689611161287801612763168),(1477,69521204589670402503540870),(1478,1098983325056802993),(1479,9003056068993060806852),(1480,140204578291884),(1481,3514697),(1482,102762421323924269040902169),(1483,102266259611793),(1484,38690127670122965797142560),(1485,130857454665901),(1486,316951037030912844150103130144),(1487,1531270608053510173),(1488,136904768757913),(1489,118761685459079),(1490,12544240884268099321929),(1492,972895731307847815),(1493,316949526279507230630871711817),(1494,136904768684213),(1495,1035941177416278183),(1496,1711438235668676668),(1497,130857723297873),(1498,181),(1499,113262449524879),(1500,134153036538020),(1501,1031442526463664276),(1502,17114300561),(1503,12483698833),(1504,1040433780048076967),(1505,115461234177122225445879926),(1506,448172984312178873772326690889),(1507,9003056068993060470853),(1508,38690127647600019186876436),(1509,38690127719661461717008404),(1510,4722902470605104914452),(1511,15200693636868776566804),(1512,1523889),(1513,118211593625671),(1514,267426484283635815526437519368),(1515,7379400237759766667285),(1516,1098981675319574661),(1517,123157450047584),(1518,3481929),(1519,14093889002891697963059),(1520,103915929854108),(1521,17114652849),(1522,1482815),(1523,227806659927586938473215590408),(1524,12987512200983682449440),(1525,110512261349511),(1526,12618144956902162473030),(1527,69521536635570077950345353),(1528,15200693630821596889120),(1529,16711868629),(1530,1148555359906676895),(1531,15503605929),(1532,8117414156583860076691),(1533,7674638263315883761806),(1534,140203706007718),(1535,316941969976562748141802356758),(1536,8449599696438547423365),(1537,267426484283635822124312592404),(1538,1126034062429560979),(1539,117108659953811),(1540,8043748802220925706372),(1541,9187550532977523703905),(1542,15503769769),(1544,2007199),(1545,1044928033289609351),(1546,103365905580191),(1547,316949525873647335810191826961),(1548,1535797849865551932),(1549,4722915969858644910109),(1550,130857454641328),(1551,927833343063613574),(1552,8117414171977157157012),(1553,16711950537),(1554,118761551274137),(1555,1458335),(1556,1482911),(1557,1035946673497768089),(1558,9371702663459204046949),(1559,1482918),(1560,1531271707766267924),(1561,1531271707766267929),(1562,1531279404750774345),(1563,2040037),(1564,9408884439714316550316),(1565,136905574064343),(1567,12752167078),(1568,1531270608053313556),(1569,1044931881915957381),(1570,3166850113202627131669033295454382120826470417),(1571,16711999704),(1572,16711950549),(1573,16712106215),(1574,1044962122512515238),(1575,2150187984958800258232302042628102),(1576,16443228326),(1577,1556653),(1578,3121509),(1579,1607855443903610940),(1581,972894623742074901),(1582,1328598175166021636),(1583,1144034165945630846),(1584,12752093353),(1585,140204511600855),(1587,11812585629),(1588,9224471042172816867506),(1589,118761685827731),(1590,881516070503235676836121051156),(1591,1121530463003541705),(1592,792726454290980997),(1593,136351589580920),(1594,1148555359906676908),(1595,13356122247),(1596,1482927),(1597,12581165904211053658180),(1598,3137817),(1599,1531339877957410836),(1600,1643872141999194156),(1601,8560302678878136598664),(1602,71939646596761015184359593),(1603,703177750965524787600768081940),(1604,1728702),(1605,841868142126996347231526092820),(1606,123709555400911),(1607,1013430327178879133),(1608,16040927422),(1609,1040455769877504071),(1611,13872528070710259408969),(1612,16711876821),(1613,255046176938135870873455444041),(1614,9003002018649834406021),(1615,1148555359571206322),(1617,1458215),(1618,115758115495227372037423126),(1619,3481957),(1620,14496768133),(1621,1035941177416278159),(1623,136904701681880),(1624,959370086871089300),(1625,136904701649049),(1626,12987084341975846617120),(1627,99517480599700),(1628,9187469459386929922181),(1629,792726454291046533),(1630,792725353370058887),(1631,127006345150639),(1632,9372044967269266079772),(1633,208915800088636),(1635,4686017987457447329821),(1636,140204511650014),(1637,99135939067026007887781958),(1638,1148538315999994054),(1639,123709958054101),(1640,17114218662),(1641,572023680109625406),(1642,1071984270167023814),(1643,1071986468787191953),(1644,954862087519248519),(1646,140204511314095),(1647,12027736547755672788998),(1648,1071982620496699568),(1649,7969948315127138263193),(1650,127008962560166),(1651,99135754491495030840434705),(1653,12618036865013211799574),(1654,9187528000683587739782),(1655,15503605895),(1656,1711438233319464989),(1657,14020102023847946395693),(1658,14020102023847476690973),(1659,7822131125819338842196),(1660,1031423832416747653),(1661,140204511314031),(1662,1589841045327102056),(1663,108203214782563847118823462),(1665,1148555359436939483),(1666,140202833805527),(1667,12544222866020157857817),(1668,122060489285830),(1669,2056382),(1670,1040453574143418569),(1671,122060220833993),(1672,4686017987457581563935),(1673,1603340298196131876),(1675,4685909876873577619485),(1677,1148545463832150192),(1678,13134568226422474448964),(1679,17114300592),(1680,14093889002893308944478),(1681,140203236507838),(1682,108203214755541699463929863),(1683,2596448046424069914590412282265617),(1684,9003002018100078477460),(1685,8560194582591139094664),(1686,7748752017072907259828267026866208),(1687,108312969494662),(1688,99135754568056224505602065),(1689,4686017987458252636189),(1690,2576128491667288936085707345477676),(1691,13909313446075121041416),(1693,1004372544013008958),(1694,12987084341976450572320),(1696,139649856028688),(1697,1603340298196131908),(1698,129757942775889),(1700,1144031963700273247),(1701,269902968788186869195566759980),(1702,8560262138234951237713),(1703,127558852821167),(1704,981902380337037398),(1705,1071984270166704294),(1706,2596405950115504701278193147478024),(1707,972895731106521223),(1708,1711438234393206837),(1709,99135754586070623149162501),(1710,8117540287063193264261),(1711,14295670941),(1712,11811676221),(1713,8523368657784785150088),(1714,1117012568382709880),(1715,136904097587413),(1716,604183655912936430039030988932),(1717,977398225181523992),(1718,7708157487304476525842498000166994),(1719,1121515609998917656),(1720,9187505472788638302376),(1721,38690312137563702892658720),(1722,4685909894467642720287),(1723,122408425186410819356295234),(1724,119688342092277903713206338),(1725,16712015912),(1726,959377233696596121),(1727,12987084341976450637856),(1731,122060220809287),(1732,1040450275608510599),(1733,959366236432547868),(1734,1540241),(1735,130307430383781),(1736,70125667467949770584162437),(1737,8560262142083443769477),(1738,73752444949314404689027219),(1739,316941969976585268889523585044),(1740,124826313813717562738720830),(1741,8781695141208057831625),(1742,106390194929471082820001809),(1743,2596462902913983726151949458571296),(1744,14093889002893308969054),(1745,69823399128548118870745222),(1746,108203214755541699263078479),(1747,1765480330611507246),(1748,936845489248256133),(1749,11946811561),(1750,74961665921338909469606033),(1751,1148544913740734662),(1752,9150292209824074612856),(1753,136905573982361),(1754,316949224417000721996034310176),(1755,106390194929471082819952657),(1756,1556519),(1757,8191282197671789592710),(1758,1035950524204638342),(1759,9187451443338951557268),(1760,130857454854310),(1762,14496768021),(1763,262463237744553761983627837444),(1765,118759403790489),(1766,136905574064281),(1767,7707583075871918369900481097465876),(1768,131404995559591),(1769,118761685827750),(1770,127006345150633),(1772,2089136),(1773,7785431306752970793092),(1774,16712106153),(1776,1035950523265114246),(1777,69521204589670402100879494),(1778,118760611717255),(1779,136903694917801),(1780,2596440612436604691929737740943382),(1781,2596448046424069914591512599199773),(1782,13023977843318948954204),(1783,2089182),(1784,130857387729065),(1785,15503704233),(1786,12752126013),(1787,110511187460231),(1788,8412679160296561352741),(1789,73752887527039391577047172),(1790,7010555451371156209756),(1791,6235684119378567299088),(1792,1855553423341961320),(1793,86321931624581),(1794,1071983720075411625),(1795,14093889002891698167870),(1796,118761685950662),(1797,12618036868861838139414),(1798,130853695758417),(1799,1067452079008948356),(1800,12618036868861838041110),(1801,38387453524891685003911241),(1802,2089205),(1803,17114800360),(1804,118211795427476),(1805,1067469673342738564),(1806,628944875140655635248625090734),(1807,8449581680390569533588),(1808,1071984268623061157),(1809,118761685328007),(1810,16711983273),(1811,9371954918370355814558),(1812,118761685926095),(1813,136904298406036),(1814,92919001415825),(1815,9002984002601856114836),(1816,140202632405182),(1817,8560262140434175819909),(1818,1441855),(1820,1008926177124515936),(1821,123709823844557),(1822,2089126),(1823,17114800359),(1824,2596462899286579019460011404992536),(1825,1121530461124108441),(1826,262470492037476332790507159556),(1828,8560262141533687939208),(1829,2089129),(1830,106390194929471084095070233),(1831,70126220906298579530875015),(1832,8449599694788474871961),(1833,9003002018649833898131),(1834,521333856346938778160903031958348807970882),(1835,99135754568063921825587268),(1836,17114652841),(1837,140201759989950),(1838,16711876777),(1839,122060489294039),(1841,316951037510550711912844738592),(1842,923334691171475592),(1843,136351522816152),(1844,139653412757623),(1845,1013430876867526809),(1848,106390194929469984247898141),(1849,119687567288493311217205314),(1853,118760745934983),(1854,1360019),(1855,1859750),(1856,990909029500002437),(1857,70126147096801536703266948),(1858,16711999701),(1863,1441951),(1864,8117540287059636330629),(1866,108205022599515166275854406),(1869,963883583378350217),(1875,14093884494344469856318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39431683bf0999 0x28f427e884b143a 0x164c3bc89430692 0x1ad413586b70d62) (w 0x2892135c9af139e 0x1fbc10e86570f96 0x1ad4359826904f2 0x9a658a89af132e)) (q (w 0xfa450e89d11449 0x7dc28d8d1307ba 0x9a43f580010282 0x29444cb826504f2) (w 0x3e413589748003 0x24cc4918001000e 0x16e41b48a1315d6 0x211453487850f0e))) (q (q (w 0x22fc45e8a4b14aa 0x1adc3a084d70e9e 0x1144cb86b50d66 0x11c4d7858313d2) (w 0x195c51240018f36 0x1ad43598215044e 0x7de57a89ae81f3 0x602380011462)) (q (w 0x211407c82e10639 0x1ad426b86b7117e 0x265c3a788bd162a 0x3e63a08047008a) (w 0x2c6a132c3271245 0x9ae5678269853e 0x2e7c2c983531121 0x1ac4154894304f3)))) (q (q (q (w 0x135c3cd8a310d6e 0x1144cb800101f2 0x243364001808e 0x2f1c20a40098d32) (w 0x251c0808926808b 0x2463b866c808f 0x4062a78aa081f3 0x32da14fce3f1359)) (q (w 0xba40688c7903f2 0xba4590451b81ee 0x3aa328c7350b07 0x1ae615380eb8506) (w 0x1e9e2dc8e2b1351 0x39540e8887f0afd 0xdf4703894f11ca 0x1cc418d89ab06d2))) (q (q (w 0x15fe2c4899f0e42 0x4244788349182d 0x207c07d41099c5a 0x62c02783df154e) (w 0x2e645568a5710f6 0x4244a781d10c06 0x16244cf80f70eba 0x390c4d184d70e8a)) (q (w 0x1e9c71589a90afe 0x26cc13589310ec2 0x2bba07dc0f70a36 0x31cc39a830f1b56) (w 0x3772084c0f705d2 0x26d40c5cae90e42 0x3ec08489b30a37 0x2b7457d40fb8002))))) (q (q (q (q (w 0xc641b4823c8213 0x1e9e0fc82e68aff 0x28f431381190211 0x426174800106c2) (w 0x31e41ae87a710ad 0x2c1a084c109062a 0x4661af8aef05ce 0x21544b28a690479)) (q (w 0xc54620836906fa 0x251c57a8a3509ae 0x7e442b435d8002 0x4241ae811901a2) (w 0x352084c0fb05d2 0x3a6c12e435d8b0e 0x9ec16883570c4f 0x2abc3ab82b90936))) (q (q (w 0x1cac18f869914c2 0x322a1abc31d05de 0x1bea3d3c9ab1532 0x1aac3f5c3951786) (w 0x1b043bd834905b6 0x2c2c5e58a6911ae 0x164c620875d10aa 0x44d984d70e8a)) (q (w 0x268c6dc87a68fdf 0x1a6435286af135a 0x26d41bf8e150ea6 0x26cc13589310fde) (w 0x3ee00080fb0212 0x10e2084c6990ea5 0x1b9433547a7880a 0x135c2798ba48fdf)))) (q (q (q (w 0x20a62a98e5c89e7 0x2e92417c07710dd 0x1b4c5d948599552 0x22461f08b87081e) (w 0x190c31f803b1c35 0x244e0e98a569167 0x25d648e8c23122d 0xa1c00480130425)) (q (w 0x273e38e825b04ba 0x1e5250acc7b09e9 0x244a513c94f070a 0x1cd46ee49138b76) (w 0x2aee13589469533 0x249c50b893313d9 0x22443608a1495ab 0x215458a83b70c32))) (q (q (w 0x135c5d2885b17ba 0x1b2c1e28640942b 0x26b411380f8960b 0x24c44d58593142a) (w 0x9ac38e87210e62 0x268c35585131bba 0x26a400089b30202 0x2ada07cc7450f3a)) (q (w 0x2c8658b83630dd2 0x289e2d785bb144d 0x26cc07d80f90a35 0xbe207cc001176a) (w 0x33ac3068863154e 0x3ee30c83b709ae 0x298424d87d50c4d 0x89c5fb8c0d05de)))))) (q (q (q (q (q (w 0x10fc249840485f3 0x89c1ab449b8876 0xf34320435784a6 0x2228dc6a70406) (w 0xddc6304009844e 0x189e3828b988c1b 0x326a5d3cc770755 0x89c6a94bb389ae)) (q (w 0x2f1e64086c89787 0x3ec27987730c59 0x218c5258619076e 0x28a207dc4d719d6) (w 0x14541ee83e1181a 0x251c5cf885514a2 0x25942e484d71706 0x40598a35021e))) (q (q (w 0x25ac55d44f39c96 0x1dce74789650c5b 0xdfc1ca828f02a5 0x2b543b98a3505b6) (w 0x27b404786ad04be 0x449382db09e6 0x13e455485fe8ee7 0x1dce3b980f89553)) (q (w 0x1ddc2ff86d31c19 0x1e743ae85b912e2 0x13ce27980f895ab 0x2df44728e350f1d) (w 0x259409f85c91482 0x2cc51a875d021e 0x221c3698e4b05b6 0x130c3814bcb85b6)))) (q (q (q (w 0xf7402f8d4c981f 0x74c5268be70c02 0x43c4b2813f0b76 0x21545538a5110f6) (w 0x285c2ad858709f2 0x13cc4f686ad1796 0x426b851309e2 0x3e43b981070292)) (q (w 0x22443608c0289e7 0x1a643ac455b8c32 0x2444689ce8ee7 0x1a64084871d044e) (w 0xed41f640099c4a 0xfb62db85b10c8e 0x224650888291241 0x273e2c986ab1429))) (q (q (w 0x2856414826b1212 0x28544e7826b1279 0x285653d8e5c939f 0x101c4e780091121) (w 0xbcc0008513142a 0x1d642038a7a939f 0x1d1c44886990012 0xbcc0008513139e)) (q (w 0x273e15c8ab69123 0x2246279889101f1 0x2b543908ae91455 0x144c00482db1bba) (w 0x29ee3608d44942b 0x235c50a454d8a9a 0x29a4553887b1616 0x161c2038ba510aa))))) (q (q (q (q (w 0x13cc07c84d705e6 0xfb45d94a159122 0x1d1c30c83e101f6 0x215458a80f90466) (w 0x135c5d2885b194e 0x22440058a150b0e 0x161c3ce8e4081f7 0x25ac5c1893687db)) (q (w 0x285457489ee942b 0x1d4c747872112aa 0x285635582db10d2 0x1c0455b84331625) (w 0xfb40c589289627 0x188416d8b130da6 0x285448b8aa10d5e 0x13cc07d80f91122))) (q (q (w 0x9e4312854c81f7 0x217c3dc859306a6 0x13ec42d8ca717ba 0x9ac4a0418b876e) (w 0x9bc4e743ed8012 0xfb22a6cc670736 0x135c179875d0316 0x144c35582db020e)) (q (w 0x16bc5204625880e 0x62c45c89eb0e0a 0xbcc00483ed1456 0xedc27d885514a2) (w 0x1c6c16d810709ae 0x144c3558ddd0e42 0x156a0c5c625080e 0x2c54355818b0e8e)))) (q (q (q (w 0x13ec42d8bdd10aa 0x13cc08384d7076e 0x1bba0c5c0f901f6 0x1c0c52f83ed897a) (w 0x9e436084fb8df6 0x382a2adc7810eba 0x27bc45c89eb0b5e 0x279c38d87210ab6)) (q (w 0x215452880090ea6 0x278c2a68937173e 0xb6c17984d70a26 0x10a412e454d8d56) (w 0x1c74312c227155e 0x1aac16d87590212 0x1b4414b89988e0b 0x1bbc22284bb0e06))) (q (q (w 0x224616d86210f02 0x297c4488ae91431 0x2c4c38287530e42 0x188416d86ab0eb2) (w 0x1884279854d0202 0x62e0c580f901f6 0x8543818d8f04b1 0x186432b84450976)) (q (w 0x18845748a2b0dde 0x153652f86d305b6 0x15343a38e4b1455 0x13e442a8b150c4a) (w 0xb6c58984d7020e 0x156438e87210c42 0xb6c56a87590ea6 0x13cc28984f10d56))))))) (q (q (q (q (q (q (w 0x215453485f50292 0x2c2c46b8aa710f6 0x41c0c5858709f2 0x3ee07c84d701f6) (w 0x38945078829123d 0x2e7c135893e8317 0x16ec51b8863154e 0x2794004895d1436)) (q (w 0x389448f88691d1e 0x62c17984d70a26 0x3ec27980f905b6 0x3774390855a8317) (w 0x9ac49f86ab05b6 0xbcc26b85130012 0x13cc7128407141e 0x27922a6c0f901f6))) (q (q (w 0x156e7128a0f0202 0x153607d84f30a9a 0x145445c85af06c9 0x107450d83e119d6) (w 0x2e7c42a8a510012 0x144c51182a9127e 0x389420382f309ae 0x13cc07c854d0ab6)) (q (w 0x2b521b2c18b01f6 0x21ec42a8a6905b6 0x13e458588d7154e 0x107626b81070b0e) (w 0x1c843988ae91445 0x39742ac86af0ea6 0x5241b285f5083a 0x144c27880fb0316)))) (q (q (q (w 0x391207dc4f301f2 0x10520c5c3e907ce 0x1a5417c40238046 0x107622087d486cb) (w 0x2522220c5530c29 0x155456244f38216 0x156e5858b808a9b 0x339a312c8590bfd)) (q (w 0x1bcc28047058966 0x1bce34889ac8a03 0xc7242cc3230179 0xe8408848698462) (w 0xe8615a831e8223 0x2162448c74716ed 0xb9c45a49cf8466 0x297e10380d0942b))) (q (q (w 0x190a56ac08f1649 0x28ea1e6c3cd0416 0x1a0c5074a3b92f2 0xc9405e4b139322) (w 0x97404782f896ef 0x30b451142f9844e 0x2f9e341891e9797 0x300e4d586831309)) (q (w 0x23c60bc2271665 0x66404f8c44985b 0x1e9409f8964987b 0x31661738318988b) (w 0x7400b801b10a5 0x2c8e0fe8b2298c3 0x317e37086e318bd 0x3196348869313d9))))) (q (q (q (q (w 0x188a639c6e31b35 0x353c13d4c7b8976 0x322e1bb88b49903 0x33264aca691a41) (w 0x15cc0c240cd86ee 0x32862ed8d089937 0x2332582c69f1609 0x1cf422848cd8e8a)) (q (w 0xf3639c83cc88a3 0x2d6a639c69318e5 0xe445c64b5b874a 0x170e26e85c28723) (w 0x2e1a3d1c00b0f45 0x2c59c4b878e8e 0x2e363a085149673 0x86a4c0c7431301))) (q (q (w 0x1d1c4ee421b820e 0x313e1d18c4e93bb 0x2a220c5c3a30315 0x1d1c1614a898f3a) (w 0x1ffe39387fe8587 0x8da5c3c677170d 0x44c0d04237876e 0x22e63c088b88343)) (q (w 0x21a2489c13f1225 0x35c409a826f0032 0x115e1748457061e 0x24723d9c7b31125) (w 0x1c9c1904869815a 0x5a40f08436995b 0x2f5e5eb891683c3 0x32de49b810b1345)))) (q (q (q (w 0x28a4203851306c9 0x336e45d898a998b 0x339e4a6868312b9 0x33a6487867d1241) (w 0x264a5f3cbe7121d 0x22ee45d8cdb0d02 0x264e4ce867d1455 0xeaa66dc72b0635)) (q (w 0x19d45154d0187f2 0x19d44d64d099446 0x2b045084d159356 0xc841b4878a9583) (w 0x19b4337872b0da6 0x29445348b7307ba 0x2c8c0a94b738b72 0x145268cc08f1647))) (q (q (w 0x19d44904d398c96 0x19d44f34d3f923e 0x19ec50d4d458d02 0x32126a3cd4513ca) (w 0x9d437282231d36 0x321603789848447 0x14223e1c7c30fe1 0x35361e98a4f0072)) (q (w 0x7226b8cbbf01bd 0x1a345244d818182 0xa4c1094d838c3a 0x9ea6c2c2591886) (w 0x89c23242ad855a 0x18741018a4e88cb 0xda43698d529b1f 0x2dcc3878a470f0a)))))) (q (q (q (q (q (w 0x2aba5b9ca690b72 0x9ea557c3af0756 0x1d8c2b24d53851e 0x22a23b1c5c109ba) (w 0x46c5fc4d9b8236 0x6c00e83a897f3 0x2dca6d5c3d3079e 0x253a6dcc745044e)) (q (w 0x15dc00e4dc383a6 0x111422485ea8aef 0x170426e85188893 0x1ea40a289888bd7) (w 0x1e2c64985149b93 0x49c4424c93948e 0xb6c17c4dd7822e 0xbcc73342f98d2a))) (q (q (w 0x7042f481c89bbf 0x382e0fc830c8bd3 0x3836482806b13d9 0x18c270dcb771369) (w 0x29ba0f8c1f10776 0x179a715cb151946 0xc9c48c45e7870a 0x24240ed88e89c6f)) (q (w 0xe8c1d285149c83 0xf242a585068747 0x390e2a58e1e874b 0x3722723c1290b05) (w 0x1a8a6e4c9890286 0x1cc0af46a384e2 0x39866908a309cab 0x22d20a5c14b0f09)))) (q (q (q (w 0x28da351c37d0d46 0xdb43c54e6d948e 0x39d608b886e9cdf 0x39b2716ce2d11e9) (w 0x2892736ca5114d2 0x369a73bc6b3170e 0x2e1c537880d054a 0xf2421c4da79cee)) (q (w 0x340421d4e798d4e 0x152c047846f0792 0x34e44664d019b1e 0x19ec4f748cd89ba) (w 0x19ec4d14e879456 0x19ec48b4e89935a 0x49c7414e8b9242 0x10fc02b84349d1b))) (q (q (w 0x2b5e56b89289d27 0x20ba098c1311101 0x20be6548167022e 0x3a5e25d84c3002d) (w 0x145a6adc0671ab5 0x2c420a0c14107d2 0x89c61f4b1189be 0x183c2b685a4987f)) (q (w 0x38c0d3819d08d6 0x19a458e827a9d33 0x1c8c3b387691a9e 0xdfc3708be30f26) (w 0x7dc72c8b768ed3 0x28c258eca31144a 0x2c745168a251c7e 0x2ba43908754963b))))) (q (q (q (q (w 0x212604288489d37 0x26ba74ec6a90805 0x342c6314e9f864e 0x2bd474f4c6386fe) (w 0x2c0468e4d0b9462 0x389450e83b70656 0x2c0608386b10b0e 0x19dc3a987311439)) (q (w 0x19cc74d853d13d2 0x14f458089e89d43 0x21645f989f91d36 0x1d52580ca311d42) (w 0x3a8629c85d51652 0x3a845098b0103ed 0x28c45038d0b145a 0x7442541f7963a))) (q (q (w 0x248a580c01b002e 0x14ec68241f783ee 0x19745618b7e9a0b 0x27e41ee82150b0e) (w 0x1acc139852b0f92 0x212a561c73f0d6a 0x32241788b191952 0x342e1bf8ae9063e)) (q (w 0x1e843a788c116fd 0x28b433d85870e7e 0x14d42a089e913f2 0x34145098d0b0a7e) (w 0x281c5188b1d03ee 0x2b0c29f89e883ef 0x34843a785af0cf6 0x233c46a8a69161e)))) (q (q (q (w 0x3092460c79b0e7a 0x16344fc89430a6a 0x2304561c9030b0e 0x26bc1138b769183) (w 0x1e1c1b48315063e 0x1acc35b88cf14d2 0x28945618b1d8e7a 0x212a460c79b1182)) (q (w 0x32a40b381131c46 0x14ec1a9894302c6 0x26bc3e582509587 0x1e6c58e8cc31586) (w 0x287258ec8c11426 0x94429184fd1112 0xda410a878711c2 0x26bc1748315063a))) (q (q (w 0x1adc66183491586 0x284c39e879b0d66 0x2b0e58e8a251182 0xda458ecc890a4d) (w 0x29a469087870b5e 0x284c29d8ac3119e 0x1acc35b879b1182 0x198c74e48c18e7a)) (q (w 0x149c2948b190932 0xc6c390872d0eae 0x12646764ac38a82 0x208429385291632) (w 0xc5c6d987590e3e 0x36ca18bc5411586 0xc5e18b831d0e42 0x28b2410c4eb17dd)))))))) (q (q (q (q (q (q (q (w 0x942460c3171182 0x2dfe29c8ac39cba 0x28b2676c79d1426 0x942676cced0f36) (w 0x364c4254d058d5a 0x14dc55e83ef0e2a 0xfec37186709a17 0x289450e82270c3a)) (q (w 0x1a1c33d8681132e 0x12f43398d0b13d2 0x342e1db8d428ce3 0x184a66ac6e319a9) (w 0x22fc52a89030af2 0x19c425e873d0e9e 0x19c629c86148c27 0x1d54249871f0a49))) (q (q (w 0x184c51685390ce2 0x184e50381f719da 0x222c68586730ead 0x1d0c33c86548ce3) (w 0x122c1fa8997144a 0x1ad4359867113d2 0x233c58a88d507ba 0x19e455089968ce3)) (q (w 0xfd451287430caa 0xf7429c86b50d66 0x222c19589e89117 0x19c439a89af020e) (w 0x233c46a8b151566 0x14e435b86b10eee 0x19c42bc86108ce3 0x19c629c852b0a72)))) (q (q (q (w 0x20dc3e48caf175d 0x19c450e85390a56 0x2892338cccf13f2 0x2c3c1fa874f0cea) (w 0x2cac5e288d513d2 0x27e438f85930a4a 0x28f443a8bd91286 0x13f456e8a1d1096)) (q (w 0x9444d782e90232 0x1cf43588715064e 0x26ba3e4c671145a 0x1e1c1b48327062a) (w 0x1acc35b88cf14d2 0xa8468548378e7a 0x13f450e86810e9e 0xc9c12889af0232))) (q (q (w 0x14bc29b89f913d2 0x19c4516873d0f92 0x7dc4608ced1246 0xea2150c613140e) (w 0x10d463586139b26 0x27a451283f50986 0x1d3c33986810cea 0x94427e8add143a)) (q (w 0x1de41a48e9f05d2 0x237c4708a55161e 0x2b0c516873d08a2 0x248c35986b70d62) (w 0x2b3a338cb0119da 0x20dc1288cc30692 0x173c3388539145a 0x248c15085af0ba6))))) (q (q (q (q (w 0x281c0fb88c119da 0x19d45fb8a248543 0x34844708b0f0e9e 0x258427e85bf143a) (w 0xca44cb8c290232 0x1d4a338c2e90e7a 0x28723e4c7350ce6 0x292c3e48d1314be)) (q (w 0xc541b4878711be 0x1acc35b885703d2 0x1f263388a2d05d2 0x330c2df8c95119d) (w 0x20de1a48c2912c2 0x1e1a42bc58913f1 0x20dc3e4487595ca 0xd8468b89428f93))) (q (q (w 0x292c68948378692 0x1e2c50e88df0d0a 0xc540688369040e 0x16fc41b8bb903d2) (w 0x265c614896103a6 0x289431b89e90f96 0xba435987c90e86 0x281c3388a2d0e6a)) (q (w 0x1acc35b88748c6f 0x33b431b89228ce3 0x26ba31bca13140e 0x2304150863704ca) (w 0x26ba132c1f7140e 0x215c6cf478b90b2 0x14a43a185af0a66 0x1cb40ec8a250a5a)))) (q (q (q (w 0x1f846138943044e 0xc1e35986b7060e 0x1aac3a8898713f1 0xc1c4b081d30b7e) (w 0xc1e51686b10f16 0x8541c4865d1449 0x2f3c58a837d063e 0x1acc3588587179a)) (q (w 0x27e408383dd0d6a 0x16bc2df89611ace 0x19cc3a8478b935e 0x348447085230caa) (w 0xea41ff8a250e86 0x79465c85070236 0x27e44a184e30a66 0x296c4c3858d0af2))) (q (q (w 0x1acc35b86b10e62 0x34723e4c3dd0d6a 0x1d0c33b8d2111b6 0xec41d483ff144a) (w 0x79465c85070236 0x250c27187330a66 0x261c2c6857913f2 0x287435b86b114b6)) (q (w 0x1e2e4f4878b0f92 0x2efc24e84931b51 0xe2402e8baf1096 0x309c18f82f105de) (w 0x7744b0890106fa 0x28b4183878b03a6 0x2efc2118080860f 0x2c643ab85291096)))))) (q (q (q (q (q (w 0x1c8439682f105de 0x250c1be8c27063e 0x7740ec89611202 0x27e21c4c53d03a6) (w 0x15e42c3872d1972 0x295447187770ce2 0x1adc3588893112e 0x108c2e283808847)) (q (w 0x10b450e87430d66 0xfd451283dd0a7a 0x148c651865c8847 0x1c542d78d2111c2) (w 0x1d0c211884b05e2 0xf741fa83f7144a 0x108e29e86b50d66 0x14944fc85af130d))) (q (q (w 0x10b6358871f0e66 0xe24216848b10b1 0x28b4183853d0846 0x284c31b89af04ca) (w 0x23044918ced0542 0x1ea20fbca0703ee 0x32c423815b0206 0x2c4430384850096)) (q (w 0x2d4443f81bd149a 0x239447b87dd0fce 0x19845cb88e711c2 0x1d7452e89390f12) (w 0x74c4b587450f3a 0x255c6a489ff027e 0xda41bf837b06ea 0x26ec4fc831b184e)))) (q (q (q (w 0xd4c5cc40cb93e2 0x130c3778e2084cb 0x141a150c26f088a 0x282183c5091d1a) (w 0x1c4c28a438988ce 0x100a211cda50902 0x10b629385290bc6 0x282c233c82904a1)) (q (w 0x171662182508917 0x18de48d83271415 0x14922e8c5d113d5 0xedc68e465d87de) (w 0x1ad639e8a0c8ce3 0x19762e985370cb9 0x2af438a8d930759 0x14dc25c83ef0cba))) (q (q (w 0x6c20144b98ba6 0x1314311465d8926 0x1e2e2628e6a8d6f 0x14ac294856f0bdd) (w 0xf2435386408adf 0x1bac1fd86688bdf 0x133c16b80e28dd7 0x1f263a78a7685af)) (q (w 0x20de478808b1345 0x215e504805d1329 0x21d66d5859d0a0d 0x222e390872d1c5d) (w 0x225e27582f101e9 0x236e1d583ad0a49 0x1634436861b003d 0x27fa30dc5790b0e))))) (q (q (q (q (w 0x1c2c54348e39c7e 0x2e4419d8c9e9203 0xe6c1cb828904f6 0x2232481c37f0dda) (w 0xae46e0488d9cfe 0x22d6137822d116a 0xc6c49c836912ed 0x1d4c16a872118ce)) (q (w 0x2ed44d288b5142a 0x35bc2dc87450d22 0x27cc4718149188e 0xbbc5e848e39966) (w 0xdfc4cac31b0736 0x281e2598b58932f 0x22541be8c530199 0x25ac4cb89fe819b))) (q (q (w 0x2ed44d28b831272 0x30aa50ec0cd12ae 0x154c41487550e42 0x289450e89f2944b) (w 0x2c5c1cb48e391c6 0x1a645c28008943b 0x17d42ac87548d33 0x28964718513080e)) (q (w 0x1c8439a80cb1349 0x246428989f5144a 0x170451b40cb91c6 0x2b44f94a2589ba) (w 0x2a644c640cb8196 0x361437d4a5f8196 0x2b0e10a86d305b6 0x255a580c5130d31)))) (q (q (q (w 0x22645be8ad9021e 0x29bc5618b869133 0x2c044fb86ab1132 0x27fc065898d14be) (w 0x101c4718919132e 0x14e472e40cb93ea 0x11142348e1c9133 0x304c0418aae94bf)) (q (w 0x2b0e4bc822704b6 0xf246808e7b0935 0x2c32580c08f0d4e 0x382c1734b0d8d56) (w 0x2e5e18a82e90232 0x17862f085db0c45 0x14fc21a8b190c25 0x1eaa309c3f509da))) (q (q (w 0x1a7439886431c1e 0x2c666d583d68f57 0x369a22dc46108b5 0x1186324875d0ebe) (w 0x138c1398de10a51 0x121c0024bbf8a6a 0x93607e824c979b 0x1b9c5e7c4030a59)) (q (w 0x1c963ca87970e4a 0x13e25ecc4930805 0x14432a4c13966a 0x167c28440518cae) (w 0x173c2cb86108b3f 0x314e2f2852c9857 0x32561d683ab0a59 0x2c5a64fc5331b7d))))))) (q (q (q (q (q (q (w 0x14bc28340bf817e 0x32ce39d8506995f 0xc9c42682f51151 0x158c28a4cb98652) (w 0x151c2cf456389ba 0x330e093850c8b3f 0x21c2676c5350a4d 0x32c208ac115024a)) (q (w 0x92418e4cb18252 0x342e2c98bc49a03 0xc0c38887171791 0x1a0c3a747118f6e) (w 0x292c21384f48d07 0x20d44ff4427954e 0x8743e180b88f6f 0x317205cc06300d6))) (q (q (w 0x56c6ad821d0372 0x2e43ee8bdd0092 0xa943f381bd091e 0xb0c435886706d2) (w 0x4fc526831b1536 0x18344b38d4903a6 0x186433b83e105d2 0x26d4119892913b6)) (q (w 0x28642a489ef1446 0x27fc2998a0d0a8a 0x28ac29983568093 0x8040fc8de70092) (w 0x28d43db89b513fe 0x1ccc18285828093 0x1f640ad40b9946a 0x259c6a4813f13ba)))) (q (q (q (w 0xc7410a837d141a 0x4bc4a4831503b2 0x19fc174830f01ee 0x14cc2a28a190e66) (w 0x26742a489ef00de 0x6e47428a2a8373 0xfec66a41b99252 0xa1c14987d0843b)) (q (w 0x6e464c42c384de 0x26d43db80490172 0x24a2024c9ff146a 0xf2474140b990b2) (w 0xb2e1658b168373 0x397a0dcc1b91c3d 0x3a5c21f448f8bba 0x28d441a80b88c1b))) (q (q (w 0x1f0e3998ddc8f6f 0x1f462db84a917fd 0x1ede51a87c30f6d 0x1225e4c4e3193d) (w 0x9ea024c9ff0f6e 0xc823dbc0d105de 0x3014113827b0686 0x267262ecd4f05e2)) (q (w 0xc9c19489b50402 0x33560248c9f9252 0x21bc29a8de51c11 0x27fc01c8cd5022e) (w 0x36aa66ac9ff1c32 0x1a2c29485670932 0x335464f4d1389c6 0x9544944c9f8092))))) (q (q (q (q (w 0x327c4ce82110652 0x24a212ac9ff0092 0xf470d832911a2 0x27fc024899d04aa) (w 0x95639d8d94807b 0x58a64fc59d1c75 0x335629a882f905e 0x26d45cbc73b172d)) (q (w 0xf466a8929064e 0x21ba01ec04913fe 0x46418c8ae1044a 0x25fa570c2e90e76) (w 0xb9c570497f9a92 0x26744da81f903fe 0x6120ffc329064e 0x7fc4ff4ae18ada))) (q (q (w 0x81c50a41ff8092 0x95266ac9931796 0x1634693425589ce 0x241c04480e29a2f) (w 0x21fc2ff8d9d094e 0xa1c148874f118e 0xa1e4f78213137a 0x8543a789dd1179)) (q (w 0x285418f8a2b1d0e 0x1d0414381fd05ce 0x241a143c9ef0b76 0x36746a084a701c6) (w 0x1d3c463887f0bfe 0xbc01a8203137a 0x16ec3d08741050e 0x9ac4a4403593de)))) (q (q (q (w 0x6042a580350b1a 0x39d201ac82f1432 0xc7c124815f0072 0xd44b3837115da) (w 0xd42a3882e806b 0xf4506804913fe 0x25fa01ac1ff1252 0x33041a4858d03a2)) (q (w 0x26d439d8af719aa 0x27fc01a896716ee 0x345a01ec03d0092 0x26d2143c7a103b6) (w 0xd401e8b771852 0x2b5a01ec0491432 0x26740ff8049064a 0xd4128803d006a))) (q (q (w 0xf62e78e5e806b 0x330a024c2db04b1 0x166c28541ff8796 0x167e091859e905f) (w 0x25fe01c80f10755 0x1c0a56bc6cf181d 0x22a2607c6cb0d42 0x113c2d44cc180f2)) (q (w 0x6243bd4cc3888a 0x180c26e875f0aca 0x15962c68e73108e 0x253c1a486a31359) (w 0x145c6e48b351196 0x16343d0899f171a 0xf8c3a0828711e2 0x232e1a4890c87c7)))))) (q (q (q (q (q (w 0x6543bf82850141 0x1f7c3e081731196 0x17f4221894f136a 0xf8c2d885bb0b72) (w 0x1f8c14388f10f52 0x22f458a8a511192 0x12a42b2858d19e2 0x22fc52a88c710fe)) (q (w 0x1e843a0874f161e 0x65a050c99f135e 0x9c01287df02e6 0xeec72b86310886) (w 0x118466489ac804b 0x267c2ff85af0b6e 0x2820b9c75b0b1a 0x964d7899f004a))) (q (q (w 0x2860cc80e90329 0x3b40cb81d10021 0x2842fe81d91312 0xe00180070712) (w 0x1f040018e710049 0x5cc25485650886 0x1c343af86c30d8a 0x21fc678877b0efe)) (q (w 0x29545288b151726 0x231c58787e31496 0x1d3c46488bf117a 0x2bcc3d08287136a) (w 0x26bc4cf874113a6 0xe2c684071356 0x1e3ce85b91ae5 0x4660483ef002d)))) (q (q (q (w 0x159c24a846b0c45 0x2862cb8622804b 0x9ea074c2bb018d 0x2d344d140ed8572) (w 0x4c0994173934a 0x65e2df894e832b 0x19fc32c865f0f69 0x12f435b42858c32)) (q (w 0xe2605689a88573 0x184430b85cf0571 0x3e433b89a287c7 0x1ccc4d289af0202) (w 0x26b412887311356 0x942080cb7f134e 0x4043a943ef8d56 0x1ac488410187de))) (q (q (w 0x2e4c30884170a8e 0x1d3c66988c70b5e 0x268c49a88f10b2e 0x129c26584d10572) (w 0x11863cd89ad0e86 0x1c0c380829701d9 0x11844d240ed8672 0x3b42658e8901f2)) (q (w 0xb6c1cd839d06d2 0x94408089b3135e 0x323464f80a088c3 0x402050c52f07c6) (w 0x2408043e38ee6 0x101c12883e30a72 0x2acc38484f48013 0x1dec46f88d50f0e))))) (q (q (q (q (w 0xe6c1a48369158e 0x1b4c080c75d073a 0x302c4d283b707c7 0x30dc38e87331356) (w 0x1aac16d879d0212 0x1b0433841098b1a 0x216c2538ca70e06 0x244468381d9103a)) (q (w 0xedc07c89a70a82 0x1ccc4d589a50cee 0x1aac3ac89af0e62 0x26b43a985658b1a) (w 0x244d4879d0212 0x2a22084c6ab05b6 0x24440e9881d163e 0x19dc5d989a70a82))) (q (q (w 0x16fc3ac879d0e86 0x302a32fc587076e 0x161c32f89ad07c6 0x1ccc4d589a5076e) (w 0x253c3a9871d0e62 0xb6c08489311546 0x244d4879d0d56 0x12cc40e41099366)) (q (w 0x253c6c681d311e2 0x15944988aa31642 0x26a42c382db0d56 0x244420387bb0012) (w 0x269407c89a70a82 0x19dc4d78ddd0e66 0x38944d58e3f135a 0x1c245d243e39cba)))) (q (q (q (w 0x223c4498b0b0cae 0x36143388b7b042a 0x1c0438186d30d82 0x18022b2c6190cee) (w 0x20ec43d841902b2 0x5545ab841882b3 0x564553832b02ae 0x15044888565094e)) (q (w 0x161c07c87bb134e 0x1ccc4d689a50cee 0xb6c72e8ddd1c7e 0x26a420389af0d56) (w 0x56671289ab0012 0xb6c2b2cb211a3d 0x2a9c5ca89310d56 0x197e71285871356))) (q (q (w 0x2c3465381e90c75 0x17c0ab832b10b6 0x19dc32f883b0832 0x26a42c389ab0c32) (w 0x101c71287bb0012 0x15045948db282af 0x3e44d381571222 0x19dc0ac85af135e)) (q (w 0x269414f8e251356 0x17ec1f141578f86 0x4244da815902ae 0x4264d980091352) (w 0x55e1bf82df0735 0x1e7417382d50201 0x2e0c49841018b0e 0xc6a14fc1d102b3))))))))) (q (q (q (q (q (q (q (q (w 0x26ac4d283b70202 0x26a439087310e66 0x1b4c4cb89b50012 0x1eec0808c9087c7) (w 0x40631086d3080e 0x14cc4d38e130de5 0x244d48101134a 0x26aa080c6730da6)) (q (w 0x1d4c3aa8101186e 0x4064cb89b507c6 0x1b0447882df0dfd 0x35544c384a70966) (w 0x161c3ce85bf03a6 0x3344a743e3934a 0x1ef4488806f07c6 0x26a420381010f76))) (q (q (w 0x26d45f989a50012 0x26144d6867f132e 0x1c7460540cd986e 0x3341f1c6910ea6) (w 0x33608080091352 0x2fc22fdc5871765 0x197e54d89dd02a2 0x23c44a782df1d1d)) (q (w 0x206a35bcdb704c2 0x1dec3628b370eca 0x2dbc5288a6903e2 0x21ec43c8a4b14aa) (w 0x267c32f82350d6e 0x16e43ce875d135e 0x7c630c867f0e8a 0x7c40acc58d02b1)))) (q (q (q (w 0x17ec4d288351222 0x26d42dc8c371356 0x26b406689a7132e 0x244d4810107c6) (w 0x264d98109130a 0x268a066c5b908f5 0x2d344d241018a9a 0x26cc00481728213)) (q (w 0x3340aa8a5682e7 0x1e740b9858709ae 0x26a408089110e8a 0x26cc00489a31846) (w 0x161c26b8d96819b 0x5440a6810902ab 0x404488879d019a 0x244d18c231352))) (q (q (w 0x14f456240cd9366 0x268c0668101934e 0x402066c9b30012 0x308c4d480cd0b72) (w 0x3364d980091346 0x2c82080c37f072d 0x2d1c0808b17059a 0x269c51387471172)) (q (w 0x26b429e871b0e42 0x38fc56289110ea6 0x26d42a686a9186e 0x268c61189a9019a) (w 0x17fa004c9b30012 0x2c5c1cc40cd96d2 0x5ce2f282ae8213 0x365a0f8cb4918cd))))) (q (q (q (q (w 0x2c7211aca5b0e1e 0x16fc4a783e386fa 0xb3458b447b8b5e 0x36822fdcaa31362) (w 0xb2c6c6465f8da6 0x15d43b642cb9636 0x26d21a2c3450e5e 0x12b42ff4575932e)) (q (w 0x227445088071aee 0x21d431144ad8d92 0x15c439746b78e6e 0x14322b8c0f10a4e) (w 0x138c2b8850b1a26 0x28ba2b8c61d0e6e 0x1c266d586f38d96 0x22a42b8821d0c46))) (q (q (w 0x18744c282291b1e 0x19cc4d18e890d0e 0x9421a476d8e6e 0x14aa3b9cd0d07ea) (w 0x97a3dec435004a 0x114c101851b0dee 0x130c21286230e2a 0xde43de83f7125a)) (q (w 0x1c54454451b8792 0xfdc28d843f010e 0x146e1e483790f7a 0x2c14124897f0639) (w 0x159c0128623087e 0x26143de83f70a36 0x1dcc4d6867d125a 0x1db41e48bbb06f2)))) (q (q (q (w 0x2ac468a43798ce6 0xde6271837913a6 0x363c454841b18b9 0x261439b86730452) (w 0x3a2430e89a30d0e 0x8a61bc853113a6 0x143a1bcc0150ae1 0x2cac10685790072)) (q (w 0x28bc32186c10d9a 0xe6344861d0e6e 0x3a22074c4a301d1 0x44d2420d8996) (w 0x106e29d8547134e 0x1a2c295842517b1 0x16a2212c019002a 0x22a40e1817f02ea))) (q (q (w 0x9406c807d00e6 0x5ec44b40d988d6 0x57429a85a70b4a 0x1a1c06e89a7084a) (w 0x22a44a780090f42 0x1f403980d9130a 0x942bc84a70112 0x3664d489a308d6)) (q (w 0x5ee27185350a49 0x774488853f0a55 0x109629f852682ff 0x397c29684210abd) (w 0x13e426b89a70843 0x16942b48749004a 0x182443d8aa708d6 0x1e844d284a70af2)))))) (q (q (q (q (q (w 0x94210451b9352 0x1d2423585a50ad2 0x15c615789b48843 0x290448985b9129e) (w 0x53421089a709ae 0x182443c8a510a36 0x169c0128579094e 0x24444d289a90f42)) (q (w 0xe4c05f81c6829b 0x1d2473382d906fa 0x23c40e9894f017f 0x15b40a6891103ba) (w 0x942d3846b0b4a 0x26120a6c74b1352 0x71e4e98687165e 0x26b44d3889f1346))) (q (q (w 0x1cf439f8741136a 0x268c0e38e888843 0x34541c38c02838f 0x146e3398768870f) (w 0x26b433e8d191309 0x19cc0e383870a36 0xa40278b38838f 0x13e427a85151482)) (q (w 0x21ec43c8aa714a2 0xa626b85b90bfe 0x261435d8979155d 0x268c74483ff0d0e) (w 0xa44d384250a5a 0x15e425381c7136a 0x26a43d08673004a 0xa62108149030e)))) (q (q (q (w 0x71e50488570801 0x5321c3ce8913a6 0x16942d385690052 0x132c014c9a508d6) (w 0x1a1c1b28984829b 0xa4106814d1346 0xe7467182e4829b 0xae2172c98505b6)) (q (w 0xa4307814d1cbe 0x165c15c4029804a 0x37c2210c029029b 0x26142358623092e) (w 0x274c74489a30d0e 0x17fc6dc8878892f 0x113c1c389b50b72 0x3a243438985092e))) (q (q (w 0x19cc2bc84a71346 0x269c21089a90f42 0x26d21c3c0290452 0x21e43398db90ed2) (w 0x133c47881db0c12 0x15e42cd8931070e 0x10844d487a1094e 0x125e0148229134e)) (q (w 0xf243b480391369 0x21ec52a84971806 0x133c47881db0c12 0x1e843398579094e) (w 0x13941c384211352 0xe6014859b1262 0x2cac3608cdb0c79 0x19cc1738239136a))))) (q (q (q (q (w 0x295433e89850be2 0xf243d0860910f6 0x23c40ed89a90e6e 0xe44d68d15099e) (w 0x15e4253859b1262 0xa421089a9004a 0x11ac1c38c7b070e 0x1eec17289108053)) (q (w 0x105c207806b00da 0x1d3c1ee88c71726 0x269c39e879b0a4a 0x26946648001136a) (w 0x165c2b585990ad2 0x134415c89a311e2 0x94253860f0996 0x114a01cc02908d6))) (q (q (w 0x35c0ce8113023e 0x253c29681c307fe 0x231c43f85ff0b7e 0x1cf4579874f0692) (w 0x149c2af856d0f42 0x9401489a90ad2 0x134c3a484a70af2 0x169c23585a5089e)) (q (w 0x33244da42e58072 0x15ac01282e5070f 0xb9623580390b4a 0x5fc2d6873d070d) (w 0xb9426783f511e2 0x15e425385a50ad6 0x1e84014846b004a 0x24420bfc0391352)))) (q (q (q (w 0x166c49881d919da 0x77448842e589c6 0x124c252817b11e2 0x16fc4a782e50c46) (w 0x16b4463887f0bfe 0x15e4253873d0e9e 0x1e84014846b004a 0xb960bf80391352)) (q (w 0x33243918e051ccd 0x1d24012849302f6 0xb944da86e102fe 0xe1e2b58cc882ff) (w 0xb944da817f0c46 0x16a20bfc46b004a 0x16e44da8387055e 0x253c463887f0bfe))) (q (q (w 0x269c3a080dd0e9e 0x942bc84a702fe 0x26a43d0802908d6 0x5344d440398072) (w 0x442b4842482ff 0x14fc295846b004a 0x77455f42af804a 0x133c26588f11352)) (q (w 0x15e425382af1222 0xe44d6873f0052 0x2f6405d81c2855f 0x188c2b680be85cb) (w 0x24c4478894f097e 0x5240ec81dd03a6 0x1cfc2d6846b004a 0x129c0148039135a))))))) (q (q (q (q (q (q (w 0xecc27f40bf8af2 0x2c5c74c880d01ee 0x26d415b80d70b7a 0x32840e181c50a56) (w 0x253c0ef82e50fd2 0x942bc89af133e 0x36406489a30072 0x158415789110bea)) (q (w 0x166c4d281870ada 0x16fc0f889b481af 0x11ac25f862301ae 0xb9429540d785be) (w 0x169c0e88535129e 0xabc01c80251262 0x188c2b680d70bea 0x22fc553846b097e))) (q (q (w 0x1d3c463887f0bfe 0xe44d6873f0b5a 0x24442bc84a70052 0x5ec2d240d7817e) (w 0x35c269844f0926 0x942fa80bf1222 0x149a05fc2af08d6 0x9430782b90ad2)) (q (w 0x2fe05f80d79352 0x2fe05f87a101ad 0xe143cb86f50735 0x26a43d080dd129e) (w 0x942bc84a7029a 0x2fc4d38001134a 0x27340bf40258052 0x1e6c3a788c710fe)))) (q (q (q (w 0x44d28025136a 0x26b439f80bf134e 0x15e425380290072 0xa63668a2e804b) (w 0x304a012c0250011 0x5e44984039967a 0x17742f18622817f 0x16fc0e9860681af)) (q (w 0x3760428dda81b3 0x8720a6c4451c4d 0x52c3c441798d12 0x1e14244840e8297) (w 0x17fa0bdc5bd0952 0x11420bfc5bd0952 0x295453487770d72 0x2bcc45f88bd065e))) (q (q (w 0x1cf43ae874f19a6 0x1b4c1b48bc283bf 0x21e45348451147e 0xb6c633421d8e7a) (w 0xda4584894e855f 0x4ac1cd8aa30ce6 0xabc4da8275058e 0x89403b80090552)) (q (w 0x38f44da412b9262 0x59a157c73d04eb 0x19cc59842b78836 0x4ac4d482b70573) (w 0x4ae11280770012 0xb9611280770571 0xe164d38741050d 0x244d386330005))))) (q (q (q (q (w 0x23c416c825d0d42 0x4ac1128077070a 0x59a001c00905ca 0x269c07c800314fa) (w 0xe1728077135e 0x57c0b38535026d 0x26a207cc0130032 0xb9407c8003056e)) (q (w 0x4ac0c380770012 0x3e615780088007 0x15c7448ce513a5 0x2d6c27a412b80f6) (w 0x4ac15c4105820a 0x2fac2ae412b8012 0x17d400180090e92 0xddc1488256855f))) (q (q (w 0x16bc05d81c901b6 0x9d203ac2db00ea 0x1d603a894f0b7e 0x26d413ac36919a5) (w 0xade0048e3d063e 0x269203ac12b00ea 0x36dc6bf89a30a62 0x2e4c6c384168573)) (q (w 0x14c44d184b300d6 0x1e843a788c709c6 0x2fac15c855f0b5e 0x23c43a788c710fe) (w 0x243a487a100ea 0x4ac2fa80031222 0x70a001c2af01f2 0x188c06b81d9017e)))) (q (q (q (w 0x38425384c90c0e 0x253a03acdb711e2 0x24c205fc5bf15da 0x129c070412b8b1a) (w 0x23c44a781d30c0e 0xb6c05f8db700ea 0x15c02d83fd0f3e 0x1d63a481491cce)) (q (w 0x22a403f8c7101c5 0x9d41c9407f9cfa 0x87c2c68931162e 0x1d240a48e6700fe) (w 0x3614381407f85be 0x1ec1f98e78817f 0x161c26b89128387 0xabe16f8cd684eb))) (q (q (w 0x1b5451b8851108d 0x15cc00842b98b72 0xf0c2948d0f01ea 0x14c428587210a12) (w 0x14c45d442e589c6 0x49c3e243779346 0xe1e0938e90870b 0x35a45f7825304a1)) (q (w 0x16741c388a9022e 0x174c2e786b70c46 0xff629a84e304e6 0xff4210c07704a1) (w 0x138c06b852687fb 0x6fc6b844978a6a 0x45c44580f502fa 0x1cc03e88731152)))))) (q (q (q (q (q (w 0x11dc498828711e2 0x101c24b84450b46 0x253c012822909c6 0xbc441f40258a6a) (w 0x23c042889f1152 0x14d427189a306ee 0x14d437c88a882fb 0x14d402b8e08837f)) (q (w 0x16bc3d08b5888ef 0x754294852707ba 0x6fc03e88f10966 0x14d4271817d08ee) (w 0x420dfc22900be 0xb946158c6b0b3a 0x1e404288a9022e 0x14d40df89a907fa))) (q (q (w 0x253c2718ab4837f 0xf7469b42e5837e 0x14241d885290e9e 0x15c29443fd89c6) (w 0xe1c1fe81171152 0x26a40be879f004a 0x6fc54a873d05ca 0x138c27885130452)) (q (w 0x2c62012c05f0a6a 0x2f247178567083e 0x15c454811703ca 0x359c1c285291c52) (w 0x138c01289b30e66 0xb7c07140258a6a 0x14d4012816682fb 0x5865648160804b)))) (q (q (q (w 0x366a0dfc7490011 0x7646da41e5825a 0xb962bc85a31262 0x36d21c2c6a10df9) (w 0xb9406b894f03a6 0x8a401289110f3e 0x16bc0df89b30e7a 0x167431142e58af2)) (q (w 0x159c17289a90ba6 0x2ebc1138c8485cb 0xda4294832107fa 0x188c1e189a319a6) (w 0x9448885cf0ba6 0x14242d7873d0452 0xb94285879b0e42 0xe1e0df89b309c6))) (q (q (w 0x1bc07182dd1309 0x34c447883fd00be 0x11a423983c31346 0x231c5c985090762) (w 0x9448889a90e9e 0xa0431a406f8452 0x15f400286c50ef2 0xdac3018a5d1a5a)) (q (w 0x1bc06b894f03a6 0x29a443f8da1054e 0x22f44638a4b14aa 0x26a43a78cd3117e) (w 0x26ac3cd875d070e 0x142c28487370762 0x26bc4cf85af05ca 0x8a4012891109c6))))) (q (q (q (q (w 0x21940df89b30e7a 0xa060ec81de80df 0x180a16ec5bf1c99 0x1d3c463887f0502) (w 0xdba140c79f0e7a 0x1e246d082a70eca 0xb96408882b0eba 0x24c40f2807506ed)) (q (w 0x14a42d782810b1a 0x1bc27189af0a4e 0x24443a788c710fe 0x26a43cf873d004a) (w 0x327c0df89b30452 0xdbe2c6828080eb 0x26cc23d8229135e 0xe1e0128911037e))) (q (q (w 0x24c40f28225056d 0x8a4733847b070e 0x6fc4d9802500de 0x65600c819480df) (w 0x333c2e785d30c45 0x1be03a806f1352 0x38402b807f0501 0x1d616c84a7135e)) (q (w 0x8a403a8cfd01b1 0x26a42df879f0e7a 0x14cc4d98e670a5e 0x1d6012891100de) (w 0x16c24e8309018d 0x399c271852d00ea 0x253c012806f0a66 0x12cc6c38b5880eb)))) (q (q (q (w 0x74c03a88f100d6 0x268c271894f0b7e 0x26a43cf82290a62 0x1bc29989b30a5e) (w 0x72203ac0251222 0x2bb41138403093a 0x14b403fc7e106fa 0x942718e6700ea)) (q (w 0x1d603785330a62 0x1e7c39e822919f9 0x14cc4d9852f1352 0x2c1c08442b780de) (w 0xdbc669893106d2 0x23c473382d9135e 0x26cc3cf89111b6e 0x8a403a85af056e))) (q (q (w 0x268c29789a91366 0x9403785330a62 0x1bc0b989b480df 0x2844d481d3129e) (w 0x76449880251222 0x9448880a11352 0x1cdc1e98d2880eb 0x99e0378266856f)) (q (w 0x1d9c311837f1c61 0x99e133806f136a 0x14b402e80031ccd 0x943a484e30a4e) (w 0x1d2441e40038012 0x2a021c3c009004a 0xe1c4c282390d9e 0x3e21c3c06f136a)))))))) (q (q (q (q (q (q (w 0xe1c20140f9844e 0x99c001852d088a 0x26a403a84e31a1e 0x5453140038142) (w 0x38c02981e5012e 0x29c16f8e4b01be 0x181c6db84a711e2 0x24443a788c710fe)) (q (w 0x25e20380090f42 0x26b43a480f91ccd 0x17842ed80970e7e 0x2844d485af0bca) (w 0x1bc4da822900ea 0x142204bc009004a 0xddc29883c303ca 0xc2f080971346))) (q (q (w 0x26d405089a90256 0x1052001c57900de 0x1e7413240979b0e 0x1e62050c75d0b1a) (w 0x11cc1ea40a78a42 0x11fc2114037806e 0xce414482ac81f3 0x14a421588b08257)) (q (w 0x2cc35a41e59c52 0x2ec42b1859484cb 0x22fc52a87411656 0x99e3cd88bd14a2) (w 0xae2156c6491b4d 0x145c1dd84dd1a4a 0x148c1da8631146e 0x237c4708a4b16a2)))) (q (q (q (w 0xf8430c85b90e86 0x8a1bbc6771c26 0x13426e82b90776 0x28dc5c38517076a) (w 0xf841bb867714de 0x2d4446f8a4b0b72 0x1864470852316aa 0x19345f687c88047)) (q (w 0x2d4458787450ca6 0x39c19884cc8573 0x1c643bd8301004e 0x29042c383e909f2) (w 0x2c3e4865509ae 0x2a9c3a285b90eba 0x2d4458788df14aa 0x1e7447082b90a46))) (q (q (w 0x193c5f68a76804f 0xbdc26643778cea 0x1dec1df80e70662 0xfa431884f90e32) (w 0x9c26b8a410b0e 0xae41bb87c90caa 0x16e43ce875d0016 0x29545258aa70e8a)) (q (w 0x148c5a88b0f11be 0x1e8a013c61911c2 0x39c17b83bf031a 0x13e438c84f50ef6) (w 0x35fc520858707d2 0x2a9c3e4865909ae 0x2d4458788df14aa 0x239443f88e10a46))))) (q (q (q (q (w 0x161c6b640e78c32 0x39c33a8a7709ae 0x16e43ce875d004e 0x237c52a8aa70e8a) (w 0x9c73b8022804f 0x2384291800b0c92 0x9e340874e8047 0x145c28a87130c8d)) (q (w 0x1ea2073cb1514a2 0x1eb209cc139027a 0xce4187418d87f2 0x1ce4079831505d2) (w 0x1cbc1a183148573 0x1ce4174861d0572 0x8b40d7827a8573 0x30bc15c87390c3a))) (q (q (w 0x18fc14b83128573 0x33e217bc739040e 0x1ce410583cd1166 0xeb41038a44861f) (w 0x19b4577822f1772 0xae439c8ba71a9e 0xc3e30e82e9061e 0xec459818d0751)) (q (w 0x187410382f70c86 0xee15c873905d2 0x6a0d7c739035d 0x1cbc2728dab171e) (w 0x199c20083210686 0x6bc13d873905d2 0x1b8c187861d1a9e 0x190c52783a8840f)))) (q (q (q (w 0xc4e194888085ef 0x2e1457d868715f2 0x1b8427880351a5e 0xeb44e8884d10a6) (w 0x19b411782f70416 0x1ce417482b9040e 0xbda103c30f0c3a 0x19a411783ab0416)) (q (w 0xae439c861d0cd6 0x152c1894331861e 0x1bc45c2843515f6 0x2abc1d5863d109a) (w 0x81c0c683cd0792 0x1ce430e830f0662 0xca457d42078572 0x21344688881170a))) (q (q (w 0xbdc100820b1a5e 0x1ce430e82070572 0xc3e1ff87ac85ef 0xea41e886e3002d) (w 0x161c12888848663 0x1d3c45f8a551656 0x1e6c39e884d0d0e 0x214c44f83128687)) (q (w 0x317c5c28afb0686 0x21b422383ad109a 0x190c31e820b0d82 0xec13d876b0662) (w 0x19b44e88669045a 0xbdc15c873905d2 0xc4e30e8207061e 0xf4400b876b1901)))))) (q (q (q (q (w 0xec1d5820b0c86 0xbdc15c873905d2 0xc4c1fd861d061e 0x2d7201dc689040e) (w 0x81e39c82e715de 0x269a105c41b1365 0xae64d289b30002 0x65217bc8251349)) (q (w 0x139428685070b36 0x13642c0881e8627 0xd0e17788608663 0x391a08ec11d0261) (w 0x152c42441318e76 0x45c0938afa86ef 0x1cdc1e48028870f 0x3ae19780ea8053))) (q (q (w 0x257a1dfc73718d1 0x2fdc5c543d18076 0x41427f43d595ba 0x1b241dd840e820b) (w 0xeee35988110906 0x116c595845d1995 0x231c5c988bf14aa 0xfa63cd873d0e9e)) (q (w 0xeec24180410f51 0x145426e84df000a 0x34d44518da10a2e 0x294440188051002) (w 0xa9c6d0404194d2 0x167446943bb9c0e 0x1d2413243fd8b2e 0x476094811c84cb)))) (q (q (q (w 0xe92200c35f1c15 0x1d9c2e843a58e6e 0x106e3cd8bb0882b 0x82a103c37b040d) (w 0x4ac076420b88ce 0x3ae35880ea81db 0x297a095c6b3115d 0x1d1c07c441f88e2)) (q (w 0x108e1ef87d081f3 0x2622213c3b7084d 0x9bc111442b8746 0xe8e1d18dc88447) (w 0x2c02183c737060d 0x16bc64a445b8a96 0x115e39a845688e7 0x233223bc74516e5))) (q (q (w 0x73c61e447f8e8e 0x125e3508b22839f 0x2572172cd2105c9 0x26d2252c95f0cea) (w 0x29ac2284497892e 0x221c36086d31656 0x245c2c985c90ede 0xafc34089091216)) (q (w 0x448f821705b6 0x19ec6708916842f 0x2bbc5e082b51242 0xad617587d506be) (w 0x97c15a805505d9 0x1ce410087d504b2 0x4339821705d6 0x21784a2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,968391029953372212),(2,262470492037476332793191841836),(3,4685909894469454888992),(4,12080578612),(5,548888),(6,92919001415815),(7,17114579103),(8,981902929958609095),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(17,948327659004252305221149712408),(18,968391029953863732),(19,13872528070710259392585),(20,1040457422299799725),(26,139649050722388),(27,116561655931021),(28,38690090808158915788242964),(29,15504023733),(30,123709756735703),(32,20741554863659782579152329534552506683836718530273641712959532),(34,54503297309598239366895886509363740680),(35,9150287705672744869909),(36,127554691580068),(40,59489565169092874325779411905010057288),(55,968391029953650740),(56,123709823721625),(58,968391029953036321),(63,999909081795076255),(64,7674750854955835465861),(75,812155769087243837049380831240),(80,4685909895566684586013),(81,140200350449823),(83,77078245444445487419154622),(86,1843241),(89,139654620700759),(92,1144006674530418741),(94,1376296),(95,70126110189793794040602790),(97,2393581855287655530707271991631892),(101,9187505485976468881481),(102,38690127670122965797306428),(104,1458348),(106,35666780080896418227863572),(107,8228216242956611608628),(108,106390195064580721378320409),(110,950370032562618505),(115,8377363110718388754013192211447848),(116,131402243891334),(117,4021673968383801278492),(118,127557309030589),(119,8080619758073603588243),(124,108211478896886720404004943),(125,761166618121920597),(128,2089148),(130,6896281736338326593711902633959430),(132,104465417224349),(135,1384607),(136,262470492295739760873408970758),(138,7896021699202881994838),(140,12685058217),(142,959366236432547864),(149,4095636594410358423596),(152,14295670937),(156,14647012049144898576388),(157,11544084639),(160,12618036868861837647879),(165,7748786679394007250475964538011726),(166,1144037465621373086),(167,479172073568914488222725150584550262513687),(169,17114169513),(170,38689205319404632676761620),(171,2089105),(172,98962556821556),(176,7969682565357942243356),(185,140202162249885),(188,127008962699471),(189,520005957599484056636809155375564008792132),(190,114358941221000),(191,106390195064580722184020041),(192,1008923426667438233),(197,262474421489161483201370275844),(198,1044962122311213191),(199,1008889887535661109),(200,562209947727090106860807830451635083665478),(202,810733705035423879),(203,6641539505102061822004),(208,8191345248066774179987),(215,1044961022799421613),(218,9187523506980571906200),(220,4706086069875033720009534223843460),(223,16711581748),(225,69218862422775455957721223),(227,9408879935014238273736),(231,386578382959305066761281567924922548912145),(239,2596462902611309522367275969445916),(240,564567459035597412695129923720),(241,74961665921338910543388820),(242,8597218685024632193161),(243,140204444541154),(245,302088805383626473667295518749),(248,17114202269),(251,876630),(255,73752444949314405024342149),(259,15369494709),(261,8302012213254752632884),(262,69521536604025633131798580),(263,8264848494286016135264),(267,557127727180140907761433747480),(269,3136185199805092503558),(270,874055793956173063339021115486),(272,711654512695975969),(273,70126220897294129323958441),(276,7933059317379904643124),(277,986386185466314899),(282,316945294633278684609758101524),(283,31133566511758590756855849),(284,17114579116),(285,4706043976286440924873786215661721),(286,14093889002891228200991),(287,255046176606008890459112636445),(288,86321931550853),(289,68916889132202542184505492),(293,110512261103751),(294,14647097636781151133702),(296,1843368),(297,16443564201),(298,972894630655205523),(304,106390194929469984247898137),(306,139652339015799),(307,282116494062748623033092119276757664646776724780335148),(308,12684959901),(309,1384605),(310,1769972931565568044),(313,122060220833945),(314,38689980096166527360032793),(315,127007083274372),(316,4501491989479634149405),(317,12483674284),(320,2576165633193640785323678293721113),(322,2393579379407060383555913190260761),(323,36574359943371620448706577),(325,103915996913831),(335,810701262730567711),(336,76775349870719781553152165),(337,108203214755541699262930991),(340,17114144925),(342,59485508650031222213458178638443257922),(343,130857723240593),(347,8449599695888791535749),(348,9150548947440507879476),(350,15385039471619370270793),(351,12148088991),(352,14610298719827592028177),(353,1144041864137384101),(356,591805464962424588981524570308),(357,1286289),(361,292182262422703458124738830358),(363,905318642589204616),(366,106390195064580722183626777),(370,519972726879284732752113880854493550583838),(371,1564844),(373,125906632220841),(378,15369412777),(379,102766516897464437734826036),(380,127007955689625),(383,888872384004896720123672952885),(387,4706086071084070274140598082797721),(388,1433769),(389,103366241058964),(391,1044962122311327879),(393,604180935829842289425464361095),(394,1556661),(395,16711868569),(405,12544240884268099248148),(408,1878052727767605274),(409,1031434827734524040),(411,124826092160020613624643610),(415,945889557894546085716714733647),(417,105015374389413),(418,9372044992012438880411),(419,38387158345452511361024053),(427,136904701558953),(428,4686017986908497043529),(430,35666890770368059739914260),(434,127007955943593),(439,2576165633193640785323675609178137),(440,12818825246),(441,2596462895357311828773586547769364),(443,117111478493317),(444,69823915677937673894011027),(448,108203214782563847118823494),(450,8781713154505847472297),(451,9150544411403207360632),(452,98962489376809),(453,14899601567),(456,134153237864625),(463,80273342496835),(464,16040575151),(465,983027758704023976658424029188),(466,8449599694789079015577),(467,815235655193903188),(468,108311694327940),(469,109411205955716),(470,116008275722372),(471,124804368744580),(474,13134550210374361784393),(477,115457138711701986000691247),(479,9224412494277075681458),(480,886416151406108129200591118360),(486,8560320698774204096645),(488,1031423831074193438),(490,65289927305010855410024617),(491,1026932878649892996),(492,108205022599515166208704582),(493,1026937276964839556),(497,122060287959199),(500,4686017987456910565446),(501,12027664488512367419398),(502,9372022476214332170414),(503,16712016097),(510,9150598491986426708088),(512,1098977826827509929),(513,1035941177416278150),(514,1035945575865442438),(516,948297737204764109415035224100),(521,12654934852911363571720),(522,17114603739),(525,1711437685510209596),(526,11879653542),(527,76775349870719781284741294),(528,123705326903431),(529,38689205287875036433350678),(530,999917328870744217),(531,126034354072506568654004260),(533,983027758704023976658423955460),(534,69521204589670402100551814),(535,14020102023848550432813),(536,981901280825409620),(544,1121520017173250201),(545,15053020595190753755202),(547,112709740839044),(548,1008928926440464542),(549,586815014419263926450411569160),(550,113809252466820),(552,1720444884764967006),(553,120406322233476),(554,11275280409),(555,5050889512643931194786681999032472),(556,38690127701652011882258509),(557,8449572673190710550681),(560,70126184053331279255101492),(562,70126220951341722898866310),(563,16711950489),(567,1031441426146336915),(569,968354193227153503),(571,1022608598670405185528033714263),(572,1067447680156934276),(573,65289927169859428966719540),(575,7748727258272121475653328840646743),(581,1013427574171172950),(582,1148545463832297670),(583,120411020517535),(584,5608467797629438206005),(587,8449419526609761714228),(589,574473699433001609407595872390),(594,8486529181490973843486),(598,32154463441854125437824468838670163797562309836817),(600,2089211),(602,262470492148165809933201719312),(603,262472305868950137102397882384),(604,1044958823038181577),(608,12752224442),(624,14757800630218742456338),(630,1040449724912705683),(631,11946500231),(633,9371648620261259255829),(635,292182262422703458125880000532),(637,76775497453693315990306992),(638,125906699329705),(640,17114669233),(642,1031448024021803144),(644,990910679573102740),(648,1531277205459083284),(651,1540282755446259734),(654,108313439240333),(655,99135754491495030974652433),(657,3449191),(678,16711753881),(685,15827743311141397766173),(690,1148545463630561437),(695,76775054659769705311027358),(696,8191165104081679138868),(698,12080627764),(699,75566055071188231870718099),(701,106390195064580722116960288),(703,115458983561755242196033567),(705,16376045716),(706,106390194929466135487815712),(712,1148544912062988454),(719,1013427027301343385),(726,316949224417000721995899994144),(737,12618104421206980812825),(738,1044958820420599941),(742,2555846082063747991168796903096350),(748,12617851039),(751,1071984268556165296),(755,17114456223),(756,76775054650757557179900046),(757,12618144968447303016470),(758,1144037465621446814),(759,8707894644217054830756),(760,125907236135081),(765,1302685),(770,125906229428372),(773,1062976519612530855),(774,70125741290952663082532997),(777,574474001627545014367587459225),(781,532373460936253588940776022109),(783,3006791),(785,981897982156111924),(786,2596398522475268988999293135880265),(787,38690016989658523539832864),(789,1044961020316393641),(790,74959636387627052543942687),(795,1117010365533306933),(797,107598235323386772274618404),(800,1062977070777794724),(802,9003042556542897725604),(808,16711590036),(814,8486484173537817460935),(815,14094388903002306953310),(816,38689980096168726517514262),(818,103366240837765),(824,107598382910852910686052425),(833,13872528070710259392553),(843,8264952076524132671509),(844,1121523315171197097),(849,127006210777233),(862,1099004218327802025),(863,13134550211474074664996),(872,130307430383788),(877,12102005439999112716358),(878,1648378493358686254),(879,1648386740299874350),(885,9408884439714182652111),(886,17114652847),(887,1144045712428351662),(889,1099005318041018564),(892,118761551241363),(898,99135754568056224505733137),(899,38690090808162764548907028),(900,73752998423698609201070285),(904,38689020811416653380485140),(906,122060287959187),(914,77077507502623844480827526),(936,136904768676053),(944,810733705034899477),(945,15495837029652341907482),(946,115457138711701986000478267),(948,17114661095),(951,1062973220607885481),(952,13208413748962578186278),(954,1144045712428376238),(965,1013430876867502233),(966,13023977846617617973310),(978,12617908383),(979,4706088545150464936051577227116678),(980,1787965337157812228),(981,75264081897717705106325636),(983,1842008532686258180),(984,999917878961578119),(985,1616842849465696276),(986,99135643779503741924089881),(987,1425580),(988,3547445),(989,8412616116498780954676),(991,14315015698960621871108),(995,3547409),(997,15503630505),(998,1148545462221480112),(999,569520428118585573870157725865),(1001,968384432145899668),(1002,12483698857),(1003,3350807),(1006,3547417),(1008,1360031),(1009,3547421),(1010,136904567431321),(1011,3547423),(1013,7748464846418115107561720987467894),(1014,3252519),(1015,1044962122311000230),(1017,3350823),(1019,30528513261097222461005853),(1020,113260906021007),(1021,104465752727709),(1022,1144037459312451680),(1023,14094442946197835399262),(1024,1783483730447679532),(1027,14352044320389790793794),(1029,9371761233342493351976),(1030,14499618272979467206722),(1031,14794766178158820032578),(1032,14942340130748496445506),(1033,3416373),(1034,106390194929471084095447113),(1035,123709488226505),(1036,316951037953367152971569676348),(1039,15385007946422381330458),(1040,69521536635570077278822537),(1041,8449622216635707965641),(1043,15200585535083281694728),(1044,136904298537113),(1046,12102005421855090442248),(1047,73752555643291296035217556),(1048,3252551),(1049,1144045712428294318),(1050,16711852185),(1051,6641516992599805034512),(1052,1062977070509400240),(1056,136349642825769),(1057,129661795582611912733114394),(1058,15385134061506068627506),(1059,14610298737421724516418),(1061,80273342496875),(1063,1026900988382969956),(1065,900800198816596040),(1068,11274723353),(1070,118210990121096),(1076,83569326497816),(1078,954843394345042004),(1079,1143994578694602878),(1080,963850593599782998),(1083,1035908187637710950),(1087,3514721),(1088,684627416702812184),(1090,1008886589873487968),(1091,1071980419862626473),(1092,13208413752811003355174),(1093,972894631259168916),(1094,1044962118284157063),(1096,108202919607636519910301769),(1098,175),(1099,118207835963539),(1100,136904298913961),(1103,1040449725517078681),(1107,945889557894546081319138025494),(1108,810728206269186100),(1109,657604719426961424),(1114,15571148975),(1115,38690090803656415806824470),(1117,1026930677478531177),(1120,118207768682603),(1121,8449581680390435315848),(1122,8560081978854747472005),(1129,1117012568181407864),(1133,8191327264453851922564),(1134,945889557894546081318667804697),(1137,136903425990740),(1145,17114218668),(1152,15975416329177034686484),(1153,17114669287),(1162,115154907121677145612091424),(1170,954875284611965065),(1177,123708548391065),(1178,8486403092793753395252),(1186,815221359663448158),(1189,1711437683899146269),(1193,711649014467035166),(1201,115457138711701986000461855),(1204,1878071420136366157),(1205,572010482547023901),(1206,8449622206189340754073),(1207,1148547662855143593),(1208,1720444884026662999),(1209,99135643833552435346219033),(1210,1121479876542005272),(1211,38387748641266716813729821),(1212,15503532179),(1213,14021056790267014291533),(1214,16712007893),(1215,896314743211597958),(1216,115457138711704185628008527),(1217,74960817064825511073480744),(1225,9371981909726180876393),(1226,190),(1227,255),(1228,188),(1232,9371972920119111884869),(1240,1540255),(1244,1013427024415490181),(1246,9371972920119112179817),(1247,13134550210374361653293),(1248,8412616104406569263134),(1250,8412670170691841892436),(1252,12618117933655130808342),(1253,2089000),(1254,106390195064580722184085584),(1255,3557105689),(1257,8412616116501197168692),(1258,130857387237542),(1260,1031423832416821401),(1262,124825428261900238379884582),(1269,17114808542),(1277,17046683676),(1283,2596405950115504615704299917418504),(1284,140203236565190),(1290,1892524),(1294,12752109725),(1295,17114325164),(1298,12618144960200965808201),(1305,1013428677374435525),(1307,12618036868861838114889),(1308,12618036870511105556559),(1309,69822882466588920370102296),(1310,846776247090651269),(1311,14093889002893308837950),(1312,12618104422856248696854),(1313,1035937876733272169),(1315,14093889002891698135102),(1316,8560320698775009566884),(1317,3416421),(1318,12618009843414641926169),(1320,3383639),(1321,7969952822025031950489),(1322,3416445),(1323,2596440612436604691929739217338390),(1324,38690127719664211100139600),(1325,38690127719664211100139552),(1326,38690127688139013708423200),(1328,1071984270166614182),(1330,1540282755446104086),(1331,1035945576267300947),(1332,3383679),(1334,66797874472196117140832287),(1335,13208332683068834390054),(1336,7969952822025367494789),(1337,1121515614495211592),(1338,977365239832674376),(1339,977347095474798616),(1340,977365239832772680),(1341,127555160875089),(1343,1724949034148216936),(1345,15200585535083281694788),(1346,140198404112526),(1347,15975150612950527803412),(1348,38387748699815163384733728),(1349,3137889),(1350,14130782474546442797088),(1351,36573474423088291454156820),(1352,136904768659609),(1353,977365238222061640),(1355,977365238222078024),(1356,16711590057),(1358,140204511649982),(1359,17114120351),(1360,136903694819497),(1362,17114218655),(1363,3416405),(1364,316941969976585268889523978260),(1365,73753182891143743537709225),(1366,2596440612436604691929739217649696),(1368,1040450275608510665),(1369,3449173),(1371,1071984269965263020),(1372,12752224425),(1373,136350784225308),(1374,999917878962102407),(1375,36574359943371621724192800),(1376,8486529217774857560160),(1377,1044962118485704857),(1378,16711876809),(1380,689132662241525788),(1381,15385161071558088228924),(1382,7969952819276588228756),(1383,1540265),(1384,123709823844553),(1385,1121530462131003561),(1386,8560194573243746951321),(1387,1044947826982125741),(1388,103367843513964111937658905),(1389,8265145769249180598430),(1390,11946762375),(1391,1103491867922202676),(1392,995397782834733202),(1393,968384434159108228),(1394,1458239),(1395,17114202271),(1396,2089138),(1397,12752068743),(1398,11342700679),(1399,12685058222),(1400,1556627),(1401,572023680109609020),(1402,2089141),(1403,134153036538004),(1405,1116972980930379896),(1406,108203546823956623799140390),(1407,977365239832690760),(1409,316941969902766764647575191572),(1410,125907840344228),(1411,12752117929),(1412,4686017987458252652575),(1413,3514709),(1414,136900540399752),(1415,3449209),(1416,12618104422856248205331),(1417,8412724196295184293984),(1418,3383655),(1419,12685000861),(1421,1441949),(1424,9408884438062431862941),(1426,1044934630963486856),(1427,1556649),(1429,1711437685510209628),(1430,1071984266475577509),(1432,127554691580040),(1433,110512261349512),(1434,4722911475605336383548),(1437,118760745934993),(1439,314470321470415540720478142508),(1440,12617900199),(1441,981897982155882520),(1442,972888030967963781),(1445,15101141145),(1446,16711852233),(1447,274854729019115366590001463342),(1448,3449175),(1449,3137879),(1452,2596405950115504647231149126713352),(1455,74962182484208473156288614),(1456,136354877857879),(1457,9002984003701568995476),(1458,140203706269855),(1459,1878071421545709628),(1461,38690127670121865480208416),(1462,4204022622071227701916506236163410933364367430),(1464,1711471770840547420),(1466,12581147876616525348872),(1467,11275280437),(1468,2596462902913983667603504900849696),(1470,3514711),(1471,16711950551),(1472,12544222866021097578525),(1473,157),(1474,16712007861),(1475,13208364209366677250121),(1476,38689611161287801612763168),(1480,140204578291884),(1481,3514697),(1482,102762421323924269040902169),(1483,14295670953),(1484,38690127670122965797142560),(1485,130857454665901),(1486,316951037030912844150103130144),(1487,1531270608053510173),(1488,136904768757913),(1489,118761685459079),(1490,12544240884268099321929),(1491,109413353537668),(1493,316949526279507230630871711817),(1494,136904768684213),(1495,1035941177416278183),(1497,31133566520768538924982345),(1498,181),(1499,113262449524879),(1500,134153036538020),(1502,17114300561),(1503,8486470664937689784454),(1506,448172984312178873772326690889),(1507,32947139744644019507281964),(1509,9371972902526926135401),(1510,2150170653798176453410861072367660),(1511,69521425950599287018160262),(1512,1523889),(1513,118211593625671),(1514,267426484283635815526437519368),(1515,7379400274594278998037),(1517,123157450047584),(1518,3481929),(1519,14093889002891697963059),(1520,103915929854108),(1521,17114652849),(1522,1482815),(1523,8412471985919958523928),(1524,12987512200983682449440),(1526,12618144956902162473030),(1527,69521536635570077950345353),(1529,16711868629),(1530,1148555359906676895),(1531,15503605929),(1532,8117526762517597233299),(1533,7674638263315883761806),(1534,140203706007718),(1535,316941969976562748141802356758),(1536,8449599696438547423365),(1537,8412526037911579992116),(1538,1126034062429560979),(1539,117108659953811),(1541,9187550532977523703905),(1542,15503769769),(1543,1031438677635891369),(1544,2007199),(1546,103365905580191),(1547,127007083274376),(1548,1535797849865551932),(1549,4722915969858644910109),(1550,130857454641328),(1551,927833343063613574),(1552,8117414171977157157012),(1553,16711950537),(1554,118761551274137),(1555,1458335),(1556,1482911),(1557,1013430327178879189),(1558,127007083274393),(1559,1482918),(1560,1531271707766267924),(1561,1531271707766267929),(1562,1531279404750774345),(1563,2040037),(1564,9408884439714316550316),(1565,136905574064343),(1567,127006345175209),(1568,1531270608053313556),(1569,1044931881915957381),(1570,74960337584578234576740375),(1571,16711999704),(1572,16711950549),(1573,16712106215),(1574,1044962122512515238),(1575,262474119257666047147497807878),(1576,16443228326),(1577,1148536116573946015),(1578,3121509),(1579,1607855443903610940),(1580,11946786982),(1581,972894623742074901),(1584,981897982156275784),(1585,17114603735),(1586,128108607766600),(1587,11812585629),(1589,118761685827731),(1590,881516070503235676836121051156),(1591,1121530463003541705),(1593,127008761307337),(1594,1148555359906676908),(1595,13356122247),(1596,1482927),(1598,3137817),(1599,1531339877957410836),(1601,8560302678878136598664),(1603,703177750965524787600768081940),(1604,1728702),(1605,15503556767),(1606,123709555400911),(1607,1013430327178879133),(1609,520008285837809994842040350235648829612094),(1611,13872528070710259408969),(1612,16711876821),(1613,1004404982089474194),(1614,9003002018649834406021),(1615,123709555384525),(1617,1458215),(1618,115758115495227372037423126),(1619,3481957),(1620,14496768133),(1621,1035941177416278159),(1622,16845881510),(1623,73752777022235678772707524),(1624,959370086871089305),(1625,8117540287063797563573),(1626,12987084341975846617120),(1627,7379508363184359145493),(1628,8449266384980709154841),(1629,792726454291046533),(1630,792725353370058887),(1631,127006345150639),(1632,60755163952632667999076404),(1633,123160135065756),(1634,9150346234874506698825),(1635,4686017987457447329821),(1636,140204511650014),(1638,1148538315999994054),(1639,123709958054101),(1640,17114218662),(1641,572023680109625406),(1644,954862087519248519),(1645,1859774),(1646,140204511314095),(1647,12027736547755672788998),(1651,8412471989218493407262),(1652,8486258962214796730392),(1653,12618036865013211799574),(1655,15503605895),(1656,1711438233319464989),(1657,14020102023847946395693),(1658,14020102023847476690973),(1659,7822131125819338842196),(1661,140204511314031),(1663,108203214782563847118823462),(1664,97867877621897),(1665,1148555359436939483),(1666,15638208713),(1668,9371981942711529709673),(1669,448172984312178873771856830493),(1671,122060220833993),(1672,4686017987457581563935),(1674,8486529193585601749044),(1677,1148545463832150192),(1678,13134568226422474448964),(1679,17114300592),(1681,140203236507838),(1684,9003002018100078477460),(1685,8560194582591139094664),(1686,7748752017072907259828267026866208),(1689,4686017987458252636189),(1692,846786654278528858547206938706),(1693,1004372544013008958),(1694,12987084341976450572320),(1695,8486529178192438960152),(1698,1035937873579024485),(1699,1035953272043544681),(1700,1144031963700273247),(1701,269902968788186869195566759980),(1702,70126147164368727669645445),(1703,127558852821167),(1704,981902380337037398),(1705,103916332499109),(1707,972895731106521223),(1708,1711438234393206837),(1710,8117540287063193264261),(1711,14295670941),(1712,11811676221),(1713,8523368657784785150088),(1714,1117012568382709880),(1715,136904097587413),(1717,977398225181523992),(1719,1121515609998917656),(1720,936850986806395020),(1722,4685909894467642720287),(1724,119688342092277903713206338),(1725,16712015912),(1726,959377233696596121),(1727,12987084341976450637856),(1728,999912929481711761),(1729,1040457422299799716),(1730,71637415128336662732808358),(1732,1040450275608510599),(1733,959366236432547868),(1734,1540241),(1736,70125667467949770584162437),(1739,316941969976585268889523585044),(1740,124826313813717562738720830),(1742,106390194929471082820001809),(1743,2596462902913983726151949458571296),(1744,14093889002893308969054),(1745,69823399128548118870745222),(1750,74961665921338909469606033),(1751,1148544913740734662),(1752,9150292209824074612856),(1755,106390194929471082819952657),(1757,8191282197671789592710),(1758,1035950524204638342),(1760,130857454854310),(1761,6641539488606366998553),(1762,14496768021),(1763,262463237744553761983627837444),(1765,118759403790489),(1766,136905574064281),(1767,7707583075871918369900481097465876),(1768,131404995559591),(1769,118761685827750),(1770,127006345150633),(1771,8265100695865148883040),(1772,2089136),(1774,16712106153),(1775,136350717378613),(1777,69521204589670402100879494),(1780,2596440612436604691929737740943382),(1781,2596448046424069914591512599199773),(1782,13023977843318948954204),(1783,2089182),(1784,130857387729065),(1785,15503704233),(1786,12752126013),(1787,110511187460231),(1788,8412679160296561352741),(1789,73752887527039391577047172),(1790,7010555451371156209756),(1791,6235684119378567299088),(1792,1855553423341961320),(1793,86321931624581),(1795,14093889002891698167870),(1796,118761685950662),(1798,9150485859658302169097),(1800,12618036868861838041110),(1801,38387453524891685003911241),(1802,2089205),(1803,17114800360),(1807,8449581680390569533588),(1809,118761685328007),(1812,118761685926095),(1813,15237812302249389121609),(1814,7379458821943418486800),(1817,8560262140434175819909),(1818,1441855),(1819,954846692007116853),(1820,1008926177124515936),(1822,2089126),(1824,5756068777312087449624),(1825,8449568167941815607444),(1826,262470492037476332790507159556),(1828,8560262141533687939208),(1829,2089129),(1831,70126220906298579530875015),(1832,8449599694788474871961),(1833,9003002018649833898131),(1834,84122572824711),(1836,17114652841),(1837,140201759989950),(1838,16711876777),(1839,122060489294039),(1840,14094456456996113440862),(1841,316951037510550711912844738592),(1842,923334691171475592),(1843,136351522816152),(1844,139653412757623),(1846,1022577162761888692366998052926),(1847,115457138711697587953852447),(1853,118760745934983),(1854,1360019),(1856,990909029500002437),(1857,70126147096801536703266948),(1859,9371981927318366920809),(1860,8486403092796035375156),(1861,8486403077402872586264),(1863,1441951),(1865,8560262142083443753095),(1866,108205022599515166275854406),(1869,17114800344),(1875,14093884494344469856318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3433280f11971 0x15414587390616 0xbac3ea825904be 0xa2e12882010ce6) (w 0xad62c98c191865 0xad2145c28b0001 0x7e402442b58eba 0x7e61138c3f05ce)) (q (w 0x4fc11e8b531391 0x2ae425283690b92 0x19cc08c81f9057e 0xa2c000874d04a2) (w 0x81c6844217842e 0xa2e33981f906fe 0x85e1288001042e 0x94410b81191571))) (q (q (w 0x336c39086bc842f 0x18a448f81530636 0x2c2c38888d70efe 0xdfc620859306a6) (w 0x244415487611212 0x85c3a684d71252 0x188a154c2510002 0x83416d87cd181e)) (q (w 0x396468a86731d12 0xaa419389b5082a 0x83610b82510002 0x24243b786c104f1) (w 0x19ec16d8b83122e 0x118419389210eba 0x4339821709ae 0x3062154c20d04a2)))) (q (q (q (w 0x1d745cf859306a6 0x253a15fc3271212 0x294453485d911ba 0xbdc15a88550692) (w 0x9ac15f89111262 0x85c3a684d709e2 0xad610682510002 0xad2175c2f11ba9)) (q (w 0x9441548df10da6 0x132c16d80be856b 0x2fe128867313a6 0x89c05f8b83057d) (w 0x135c10682a9056a 0x85c000874d04a2 0x9ec1478ac2841b 0x3b419c84bd0446))) (q (q (w 0x351c16d839b073a 0x85e12886731696 0x88e0fe823b0be1 0xe7407684c505ce) (w 0x94433982db0736 0x9441068933042e 0x83600084f10a26 0x1bca10bc2e71ba9)) (q (w 0x1d9c681423b878a 0x8ae178822a8553 0x11fa15acd391b41 0x11142d542bf8b82) (w 0x1b34168883885db 0xbde5f18d1a85a3 0x1c8c5c882ab0cd5 0x24dc33d89408557))))) (q (q (q (q (w 0x105601d89a2861b 0x1054343803b1309 0xeac1d68528882b 0x12fe257858488ff) (w 0x2cfc37d869513cd 0xb6c1b487870da6 0x2cac36082511572 0x22fc45e8a5514d2)) (q (w 0x1d3c1a4834f06aa 0x13644db875d15e6 0x2f5c27f83bd1882 0x61c3cd873d178a) (w 0x351c0fc88ba877b 0xef639c83bd0ce6 0x262c33981f91a8d 0x2a9c45f86830e9e))) (q (q (w 0x1cf439c8bc5077a 0x120c09543bd8f36 0x11442ff8b3f054e 0xc2a264c7a119a6) (w 0x2940d1430b824a 0x133608d8e528347 0x121e243848908a1 0x1206241848108a1)) (q (w 0x2c1c241c6bd04f5 0xbbc24144d399b6 0xcbc09544838e56 0xa9c244828309eb) (w 0x2a2452d8d7516f2 0x161c3ae85b90e8a 0x14366088dcc8a17 0x185c2b382ed0be5)))) (q (q (q (w 0x31b2176c5530882 0x320a28dcaa71496 0x165c41145299466 0x21c462456389ca) (w 0x15b6101825e8ad3 0xc7a2b9cbe11681 0x14fc048458580aa 0x2c1421c8435005e)) (q (w 0x1d3a2cac3c50986 0x4422ccc73d0f3e 0x13fc27c84d909b6 0x16042c784b68223) (w 0x78634f81e0896f 0x29a2c0c2271661 0x48c0b440a79ba2 0x1b144df841a82d3))) (q (q (w 0x77a2c7ca551496 0x1d8c3018af30312 0x231c43f8b0f0afa 0x16e41dd45a78b72) (w 0x26b416d896e8b57 0x1b043a7873f1cce 0x1d2443e8ded161e 0x370c30145c18012)) (q (w 0x1dea2e8c5af0bca 0x1d3c45f8a551bea 0x1e544d6875b0e7e 0x243d0837f1a46) (w 0x8a425988f105be 0x244403789b50ba2 0x1e8403a8609004a 0x268a03ac0090006)))))) (q (q (q (q (q (w 0xc2e880751a1e 0x1bc4da80251222 0x1e842e080090f42 0x241148003004a) (w 0x2172001c06f136a 0x268c0e98911106e 0x2db42c68ac88013 0x1d6463887f0bfe)) (q (w 0x204445683590dbd 0xa9403a80f9095e 0x277438984dd1122 0x26944cf89af146e) (w 0x22f458a8a5107c2 0x1d63a387a1192e 0x118c3bb875b17e9 0x20342c584af081e))) (q (q (w 0x16bc4cf89af114a 0x16ec4a785b10b6e 0x2d92114c5b9136a 0x26d42dd894f0b5e) (w 0x1cdc24145c18b72 0x8644d58321130a 0x1b4c32d8b87042a 0xf8439f829d0b82)) (q (w 0x19ec3a485130572 0x196c10a8a9e8433 0x253c58a867b0da6 0x22f452883e1149a) (w 0x244439f87a1192e 0x32b22e0c5b9136a 0x8a45fa86df1d2a 0x19ec1c782190b82)))) (q (q (q (w 0x2e4c58a88bf14aa 0x2944526894f118e 0x1cfc3d08c97117a 0x16dc2d7891107c2) (w 0x39a10cc5b9136a 0x12bc42387ed0652 0x145c26e814f01f2 0x2e4c43f8219146e)) (q (w 0x22f44638a51162a 0x267c4d787a1192e 0xf84488867b0e7e 0x8663a2833e829f) (w 0x22a2114c0871b21 0x3741fb80111c66 0x149c2958e5f09d6 0x111422785a4867f))) (q (q (w 0x3a0c0178a48889f 0x137455645a58e52 0x1cf40a545c18b62 0x17462dc879b0eba) (w 0x1cac23280871151 0x19cc6ea8aeb0b02 0x26cc289874f1cce 0x22b42e84465837e)) (q (w 0x29a443f8d2d1022 0x301c23288bd118e 0x19244cf89af129e 0x26cc3cd875d0e7a) (w 0x24c42c5857d037e 0x17462c389a50b1a 0x6fc1b48df31ccd 0x102c62745d98292))))) (q (q (q (q (w 0x6f452684850096 0xdf42e8404b827e 0x21fc303804b129e 0x238447287e716a2) (w 0x17643c48cd311ce 0x1cf4324857d0b16 0x5242dc879b0eba 0x12e4d781bf1366)) (q (w 0x180c339821d1ccd 0x1e6c4d7804b0502 0x16e40df89b30292 0x11941758e668097) (w 0x1dea0dec37d037e 0x1e6c3ae8b2b01d6 0x121c0a88516843b 0x8742be858b169e))) (q (q (w 0x29a44b885ab1c0e 0x22fc45e8a5514a2 0x7640e9894f037a 0x267c4d785b90096) (w 0x5243cd873d0c92 0x12e4da81bf1366 0x187410b87ef0905 0x12405f81fd0e6e)) (q (w 0x26cc3cd873d0e9e 0x2fe1138695037e 0x1b4c46e810f129d 0x89c34a879b14c2) (w 0x2fc45e8a6914a2 0x6fc4d9820d134a 0x43c2bf894e82a3 0x2fc45e8a6902a2)))) (q (q (q (w 0x8344d2879b044e 0x26a412881bf1366 0x3032025c9b50096 0x39f462188a907fe) (w 0x2fe34a822705b6 0x269a0a8c7210905 0x524733804b017e 0x65c0a5404b837e)) (q (w 0x203447888a50d46 0x1eec61a817f0e0a 0x19244cf89af1346 0x22fc55389690eba) (w 0x21fc5c988bd14d2 0x1cf44d58683118e 0x161c57983490f3e 0x300c4da8389134a))) (q (q (w 0x2fe11981bf1366 0x23c40ef81db0c05 0x2fc29f8b3b08f6 0xae4463858710fe) (w 0x26bc4d58c030d06 0x26d43cf82330e7a 0x6fc4d989a50712 0x15ba05fc04b1222)) (q (w 0x2cec19f859501ae 0x17d4119853f07ea 0x63402589110712 0x2fc30e8c730d1a) (w 0x7542858b9c81af 0x17a20cbc4d70b0e 0x3140cb894f06fa 0x26d43cf85f511e2))))))) (q (q (q (q (q (q (w 0x65e4d381bf1366 0x31c64582950d45 0xb7c045817d01c2 0x353c06b8197099e) (w 0x26941c4864918e6 0x18740c6804b1222 0x17fa06bc0bf0d1a 0x6fc4d9879f0b0e)) (q (w 0x82414b863e831b 0x368c23986630d46 0x1c84178852d045e 0x309c644831f0392) (w 0x16bc2df894f06fa 0x2854137861d136a 0xb5432f86fc832f 0x63425386890d9a))) (q (q (w 0x29a443f8a15032e 0x1d3c15c88bd118e 0x269405f80d7082a 0xe243cf82330e7a) (w 0x2fe4da81bf1366 0x22a41e982090c89 0xda4602831f045e 0x1e7c39e8e070ffe)) (q (w 0x26d41c489a70b72 0x26cc0258911004a 0x2fc39b861d037e 0x26cc014841481af) (w 0x29a406b4029837e 0x1cf4014874f117a 0xe244da879f0466 0xa60df89b3017e)))) (q (q (q (w 0x5fc57987650255 0x5ea06bc79f0e7a 0x162c2878b4f0762 0x49c4d180d70af2) (w 0xbc411788a906ee 0x25c42d587210e5a 0x2e4c43f831b063e 0x22f4463836914d2)) (q (w 0x300c34185a719a6 0x285413e80291356 0x1cf4324899f135e 0x269c2dc879f0466) (w 0x2fc012875d0712 0x24444da81bf1366 0x1b4c4ea40258096 0x29a418f83690f0e))) (q (q (w 0x1cf43ae874f117a 0x1e7c0128985044e 0xa60df89b3136a 0x22a40418cbb02c9) (w 0x25e46e9841d07fe 0x82c0128985044e 0x12c48880291352 0x12c17c89108053)) (q (w 0xa60148025130a 0x2fdc45a848313a5 0xa43398c2d04a6 0x12c4888025130a) (w 0x240c012c1bf1366 0x26a2012c0250ed2 0x199c3cc40298f42 0x1cfc64b404b8a5a))))) (q (q (q (q (w 0x35e259851e817f 0x3302095c6cd0709 0x26942a58161168a 0x26944988c071262) (w 0x13426f814682c3 0x110c4ee8a370fae 0x13652884af0bfa 0x162c2ff845d0eed)) (q (w 0x5ee2a58c24828f 0xd6403a8e151369 0x24c40bd89a31d12 0x15e42c3858d134a) (w 0x6fc4d98025135a 0x5ee14f860280eb 0x134a0c6c5bb00ea 0x564130419786b6))) (q (q (w 0x125a0acc18d1222 0x23c4d284d7056a 0x3454289873f08b6 0x944d6867d130a) (w 0x26d20c6c1bf1366 0x192c4b881bd9c96 0x26140c68911149a 0x325c3a789a30cfa)) (q (w 0x21f45288a69161e 0x1cfc2dd815910f2 0x6fc4d98025135a 0x35d46b08b7882b3) (w 0x161c4da875d0b7e 0x19f44c282db1c96 0x269401289ad0e7e 0x26cc0ac89a70006)))) (q (q (q (w 0x16fc2ba418d837e 0x21fc2c381d50c06 0x7540c6874f118e 0x269401289ad0e7e) (w 0x26cc0ac89a70006 0x16fc0de4209837e 0x149c39380a68417 0x32245748e3d0a5a)) (q (w 0x16fc4da820b06fe 0x29e0ac89a70b5e 0xc4d2858702f5 0x29e0538159134e) (w 0x325c3a780090319 0x269c01289ad0e7e 0x8240df89b302b2 0x231c43f80a68013))) (q (q (w 0x161c4d240098012 0x16e42b840a78006 0x1d40a741598b5e 0x26b44d3815900eb) (w 0x253c0df89b3004a 0x163449880a70012 0x16e400789b482f7 0x3224296418d8b5e)) (q (w 0x72406080bb0806 0x12cc478818d134e 0x5ec30186090b5e 0x244a7837d004a) (w 0x5ee20388c710fe 0x14b402c807f0461 0x724644831f0716 0x37f203fc02506fa)))))) (q (q (q (q (q (w 0x26d425988f105be 0x1fc2d785e50bfe 0x21fc004894f06fa 0x26cc33d8407118e) (w 0x1fe01289ad037e 0x13740268149029d 0x17fc51b88b701f2 0x2944004899f135e)) (q (w 0x231c43f88bd162a 0x5ec01289ad0cf6 0x6fc4d9807f134e 0x253c03f89a7031a) (w 0x1d44d3404d8012 0x5ec02685f9014e 0x944d681bf1366 0x22a45768e66809b))) (q (q (w 0x24c460381bf0042 0x16342c38161134a 0x392c73340759346 0x14543878981136a) (w 0x1d43d7818b0886 0x267c4d781411622 0x26cc01289ad0e7e 0x22f45348a51037e)) (q (w 0x584488857d0b16 0x1634004894f0b0e 0x24c40ac804d1346 0x1d6004894f0b1a) (w 0xb543ad8b710145 0x16e44da823913d6 0x2954004894f0b5e 0x169a03fc075117e)))) (q (q (q (w 0x51c3bd82e5057e 0x267c4d784810eba 0x2401289ad0e7e 0x29a452888bf14aa) (w 0x231c43f85ff117a 0x1fc2ba81bf1366 0x1794007407580ea 0x62426c881e80ff)) (q (w 0x1dec36b82e501d6 0x1d742288a3f1656 0x25ec03f89b50902 0x1cfc4cf86030bfe) (w 0x244a78025135a 0x29a445f8a55154e 0x26cc463887f117a 0xc4d28587037e))) (q (q (w 0x109203fc075134e 0x20445440a39912 0x5d416f84cf0176 0x7640ee893111e2) (w 0x2cfc19684c08103 0x20c433a861900a2 0xa0c25a8d79095a 0x1d74595877b0692)) (q (w 0x161c39f85b30b7a 0x29545538cb512f6 0x28c48880810aea 0x1fc2d781c50392) (w 0x1d44d38003134a 0x944d6899f135e 0x253c1be81bf1366 0x22f458a88bf0012))))) (q (q (q (q (w 0x1344d188c710fe 0xc240a8831a8007 0x146043856c809b 0xb6c0288af11151) (w 0x19cc64b89a306fa 0x19f44c28aed1a2a 0x26b4001873f0e9e 0x253c0df89b3004a)) (q (w 0xb9c02640038012 0x19cc74482d10013 0x26b433e89851a2a 0x1360df89b3004a) (w 0x1b541b5804104cd 0x2e4c534823d0b1e 0x22fc52583b5118e 0x29bc30c8891054a))) (q (q (w 0x1cfc64b88bd162a 0x1d61bf8bfc8083 0x1b4c10a8041136a 0x22f458a889114de) (w 0x24d44d58c970c32 0x26bc35686a11346 0x944d6873f133e 0x6fc4d9820d009a)) (q (w 0xc4d4810f129e 0x10423081bc8083 0x94400189a9004a 0x792020c0031352) (w 0x59c65488a901e6 0x9429d8ba302c6 0x1b043f5407f9352 0x164c3bd87770692)))) (q (q (q (w 0x94416d826b1262 0x26cc01289ad0e7e 0xc4d4875d037e 0x1044d3806f134a) (w 0x22f453488bf14aa 0x24445ca89aa8103 0x204553807f0d42 0x26b439f8c97117e)) (q (w 0x9440df89b3004a 0x26a45c189310b26 0x269c03789a50006 0x2043a740418082) (w 0x94402089a30d5a 0x26cc01289ad0e7e 0xc4d4804d037e 0x4fc28b40038aea))) (q (q (w 0x1067258250804b 0x6fc4d9879b136a 0x26cc00180290006 0x11a46074003837e) (w 0xa616d85f10446 0x32aa026c29908f1 0x2bd4001406f893a 0x206577800280ff)) (q (w 0x2802051c3270005 0x2832020c0410f42 0xbda020c0410f36 0x1f3a053c4cb0d26) (w 0x12f46a840bb8996 0x327c30886150b2e 0x3e62978c2a81e7 0x2daa0a0c7410e9d)))))))) (q (q (q (q (q (q (q (w 0x2a9c1a98b810e1e 0x53e2c3860910f6 0x25520a8c54d13dd 0x194465b41598a9a) (w 0x15545c18a7301ee 0x37740f780bc82c3 0x2ba417087210606 0xc1a9894b02a2)) (q (w 0x2c2c3dc88d7176a 0x27940b084f910be 0x135c5c18c37126e 0x29e457f85870aaa) (w 0x278a0b0ca730e92 0x309c0ac896b015a 0x54449b872115be 0x1d2474d8b830eaa))) (q (q (w 0x5843ac86ab1316 0x2ed400141518a9a 0x2a9c43d82dc82b3 0x2c341588d5282c3) (w 0xce407684331666 0xb6c550839b073a 0x1e7440c417b8d52 0x5ec42c41898eba)) (q (w 0x27ba0dec159031b 0xdf41bf895512d6 0x6f45c18937132a 0x30dc48f41bd82b2) (w 0x2b120dfc151037a 0x77648b874914ee 0x1c420f2c9971251 0x2e0c4cc87610692)))) (q (q (q (w 0x7742c381e50f3a 0x5ec48781bf03de 0xbcc0a881bd122e 0x265c4f7417b82b2) (w 0x265c6118a18837b 0x25d20dec17b037a 0x5440ac817b031a 0x6fe72e8858831b)) (q (w 0x77638183ed0df5 0x216416d86ab0d32 0x278426b82790d82 0x277c3ae81bf0a72) (w 0x2664624893717c2 0x1e040c689e31706 0xbcc0bd8975037a 0x5520bdc15102b2))) (q (q (w 0x347a0aac79d0b72 0x13c6e3418d851e 0x2de41a8834d054e 0x2a2452b80fd021a) (w 0x1d145ce875d000e 0x135c3ce85b902aa 0xfcc21a40fd8b0e 0x5560478332821b)) (q (w 0x6f60e284a10381 0x71602e8055086d 0x14411485690da1 0x94416d86ad1072) (w 0x15cc3db41e58996 0x8261738315063e 0x82e4948a550835 0x281210bc53703c9))))) (q (q (q (q (w 0x2b5a10ec7410e7e 0x305c3d3422985aa 0x111400986ad010e 0x83448d4261878e) (w 0x98412842679232 0x185a10bc2170996 0x27fa130c6150ace 0x1b4214cca0d041a)) (q (w 0x1ab43b7856900a2 0x14610b825105b6 0x85e49d820d1271 0xa7e6a8820d0861) (w 0xa96174873b1bf5 0x7e436883c90175 0x1ab4174873b0802 0x2ee2a182db0ede))) (q (q (w 0x10d416483f11685 0xae62a183c90ac6 0xf0468f820b1125 0x1b446c2891f052e) (w 0xc9c48483530572 0x24cc26580bb0006 0x221c36986ad04d6 0x94416d876f0d82)) (q (w 0x99c19381588177 0x2ee12889330176 0x6c00e83a90869 0x14dc25c803d0022) (w 0x31ac01e80108417 0x341410540118a6e 0x2ee02880bb0996 0x1a4c37f8c630ddd)))) (q (q (q (w 0x9bc16a8ad70d9e 0x11142658b830412 0x281410689f68417 0x8a40a986ee84cf) (w 0x1ab413b8309110e 0x2ec128844505b6 0xc9c48b405180a2 0x43e08782508177)) (q (w 0x28a0a9c36504a1 0x8a648b8251172e 0xe6c024828f05cd 0xb6c34a8acf044e) (w 0x8a602882288093 0x58c08b842110a5 0x13c45498ca902ce 0x8a602882290bea))) (q (q (w 0x164c17483bd0801 0x347c1ca89ef05ce 0x28c17a811913ca 0x2e0c49b825105b6) (w 0x14411489df122e 0x13143058bee8147 0xb5414b84eb1cfa 0xf4104847f18c2)) (q (w 0x32344cc8ca902ce 0x28c5c1853b1746 0x8a44ef820d13c2 0x1a5456140a380a2) (w 0xd7c147800316ee 0x17c4234822284ef 0xe43398d470e06 0xc65b87a116ee)))))) (q (q (q (q (q (w 0xd241af829704ee 0x162427882d5073a 0x2c9c5bb4223926e 0x2ed411182e70006) (w 0x9de1a980388447 0x51c26481ab0661 0x16fc66987650c06 0x21fc45e8a690eba)) (q (w 0x29545958283118e 0x161c39e874f117e 0x278c5c182228357 0x1245bb42238146) (w 0x12409880028093 0x1da2024c22313be 0xd2469941319206 0x32c452189ef126e))) (q (q (w 0xba40c08af51abe 0x6064ef89e30006 0x28c111804916ee 0x163413489368507) (w 0x9a61a489ef15e6 0x1cdc2c68197126d 0x5f409380b0832f 0x76c5db8e2d0112)) (q (w 0xcf449b81bd0382 0xc242698955162e 0x1bf409581ad0d96 0x1b4c32584a70a2e) (w 0x21fc4b88e07139a 0x233c46b8a5114d2 0x1cdc0cb877b000e 0x16e413486731a8e)))) (q (q (q (w 0x2bac1a48bbf13c2 0xb6c3d089e70726 0x2c672589ef0eba 0x2d46a58d590009) (w 0x6ec23e857d016b 0x7540b585770c06 0x309447a80f50a06 0xc420f80a510a6)) (q (w 0x1c8c394829b04be 0x1af40fe85f10d9a 0x35142f687370906 0x1d3c5df86731a8e) (w 0x2c3c43f800d028e 0x48c1b187e714aa 0x239c46f88e111ca 0x16fc4bb8789126e))) (q (q (w 0xdf41bd827d12aa 0x1d74058836905ce 0xa0c16d8e4b13de 0x279c39f87a10302) (w 0x26dc11189df0092 0xc605189e313d2 0xc9c024cd5f0005 0x161c2c689df126e)) (q (w 0x74c1b4875d16f2 0x1cf41be89550b7e 0x2c61bf89ef0f3e 0x34a2095cc7f0a4d) (w 0xbc407741818e6e 0x2f4458b8c2081df 0xc405d4197859a 0x1fec194898a8177))))) (q (q (q (q (w 0xdba111c9e30162 0xbd44aa8d470b7e 0xca44c58c3f1852 0x88c49b8af513de) (w 0x245c05880bb0006 0x28c4f489e30062 0xca455c80bc8063 0x2e645bc834906d2)) (q (w 0x7643ae879f0e7a 0x2ee31584fc8163 0x22f41b48b3f1b31 0xc5422c8355069e) (w 0x16b4579874f0c32 0x12944a8895f12ba 0x1ab40fc80bb1852 0x7643ae879f0e7a))) (q (q (w 0x202a111c5b30b7e 0x2c411182698652 0x2c63c080030062 0x14b2111c78104d1) (w 0x13ac59282698852 0xc544a982e70e2a 0x24ac56e8361147a 0x30a42d782e91a92)) (q (w 0xc42df82230d5a 0xd843d242238f02 0x24fc33a82808507 0x3aa15cc9411286) (w 0x367c52d8b79054e 0x3ae3ae81d31aea 0xa0c252896103bd 0x1ab40fc80bb0572)))) (q (q (q (w 0x1e7c075800305b6 0x19f41e842838e7a 0x25344b0828119ce 0x30a400142818006) (w 0x1cf407582810573 0x2c411182830f3e 0x2632058c0030062 0x2512075c4fd0652)) (q (w 0x1ab40fc89f70cea 0x357c19489f5131a 0xd844ab85bf01d6 0x1cec2c140eb9abe) (w 0x92a111c58d1b16 0x88c194892f00f6 0x163415c80eb1272 0xc01880b10b0e))) (q (q (w 0x2f9c0fc8d3e8163 0x30a448540eb8ce6 0x1e7c0ef82238b7e 0x357c48c85871246) (w 0x33a20efc0031212 0x77c075803b09fa 0x77e001890906c2 0x29a443f81470991)) (q (w 0x22f446385a714aa 0x1d3c1aa834f117e 0x1d743cf873d15e6 0x81c18a424b8b1a) (w 0x160a141c0030503 0x138c2988d57023a 0x7446f589190e76 0x92c48d8c291216))))))) (q (q (q (q (q (q (w 0x77c111828301d6 0x1e7c39e80031246 0x13b411840eb8016 0xe9c23f87d3023b) (w 0x5341ed41df8a7e 0x14fc0ef8abd038a 0x88e174831d18f2 0x15ba102c2050615)) (q (w 0x77c11183f70976 0xba418e8c790a7e 0x88e6e5822083bf 0x16bc38a8abd11b5) (w 0x77c2c3822316f2 0xda41038cb1040a 0x31e418a87b715de 0xba429f8c291676))) (q (q (w 0x1d743cf873d0f02 0xc5f28b788497 0xae63ae879f0e7a 0x161c2c68ac902c5) (w 0x352459d82230572 0x1e0400180eb0496 0xd840f18242857f 0x1634564893913b2)) (q (w 0x90e00185790b0e 0x75447e868311dd 0x334c4708ce7161e 0x276418a83690f12) (w 0xba40f18dad0442 0x35243ae879f0e7a 0x358457941e38f02 0x33bc37742d199a6)))) (q (q (q (w 0x1bf415d80e90946 0x38402682d10ce6 0x88416f84cf02fa 0x78c092812102ba) (w 0xafc2a582430572 0x92c3c082e91a92 0xc614800301d6 0x1360bd80a30062)) (q (w 0x3ae2c3858d1271 0xa92026c0b10099 0x44f9812906ee 0x2058c2811626) (w 0x7e40aa89f31582 0x2c605886ad1afa 0x11fa090c6ad15a9 0xf6c0e2411d823a))) (q (q (w 0x2af42b7814d0976 0x32c4090811d07ee 0x1edc1038aef040a 0x30a418a8c2f18f2) (w 0xba40588a01152e 0x49619489908163 0x19cc58981f91581 0x1ce439d89f30002)) (q (w 0x16bc13485268253 0x1c7c0948a0119a6 0x7e42008b251582 0xda417480d10d5a) (w 0x24740928315040e 0x28c3c0804d0162 0x9b2026c0030062 0x1b7c452880d0d8e))))) (q (q (q (q (w 0x1d7c32b86590912 0x1dfc3bd8cf10e1a 0x22fc45e8a55162a 0x39a43d0874f0b1a) (w 0x276c4c989491456 0x32fc10f8af51462 0x85457782e7053a 0xd841a48bdb05d2)) (q (w 0xba41af8c5906be 0x81c1458bca8163 0x81429f811c824b 0x33bc4ce83291252) (w 0xba473482650f96 0x2af2094c37b05ce 0x4742c3822317d2 0x32c429f81df1676))) (q (q (w 0xba44ce83291252 0x21fc103837b06fa 0x494094874f118e 0x2f4c6bf411d8f42) (w 0x24a43b889ff03a6 0x484515871f0e76 0xba435681f90802 0x81449441218f42)) (q (w 0x4844ce811d0652 0x288c1b882e7042a 0x21fc45e8b15040e 0x494094874f118e) (w 0x1cec5dc411d8f42 0x264a090c9ff006a 0x4a63398d090176 0x4a461f803b1795)))) (q (q (q (w 0x47418a4125824a 0x4840928001141a 0xc40588bdb185e 0xc0268af50146) (w 0x13647189188063 0x277a058c1070a21 0xdec65f40cb8196 0x4860ed80a0823b)) (q (w 0x1fda092cae10339 0x24f4500812989ae 0x273c48e8b830a82 0x5ec625873313e6) (w 0x55661b8a0f188e 0x26440e2c2531bb9 0x2e14001415582aa 0x556348815503bf))) (q (q (w 0x218a065c0cb13e1 0x132c29441e396ce 0x14e41ab825083f3 0x18920aac155188e) (w 0x2ada102c4d70b72 0x101c0bd4223965a 0x5542fa81b50487 0xaf446f424b8d22)) (q (w 0x306c4b884d7127e 0x94e3ae879d0b0e 0x94c4ac896b1275 0x2834094899c84a7) (w 0x2e0c1298a2313f6 0x92c471817b184e 0x7145c28003186e 0x302c36981e70e42)))))) (q (q (q (q (q (w 0x1ccc34881550e3a 0x92e5c189088253 0x309c42c890b12d6 0x5543ac85410172) (w 0x7143488b850006 0x4a438e81e70e42 0x13d43bd40b99896 0x235c70389710776)) (q (w 0x1b1442a8b0b14d2 0x135c2548bab174a 0x1d742dc8745040a 0x13c10d41298b0e) (w 0x71614b86d082ab 0x79e2be875f0199 0x81648d8ba11401 0x86e38284271075))) (q (q (w 0x19ba129c4e5105d 0x5c1d6426580aa 0x1e3430142698036 0x294453482b48503) (w 0xf2c24d428b8e86 0xa961b08002853b 0x2bca15ac70f1b3d 0x6ae3cf85870356)) (q (w 0xae62a583c9060d 0xcda097c12f0005 0x15f42e042bb82de 0xafe39b8708857b) (w 0xa172c3110005 0xbcc09942eb86be 0x4de17981368267 0xa17ac7350005)))) (q (q (q (w 0xba400142f78e72 0xbe6179836685d3 0x842100c2010005 0xbcc109421185e6) (w 0xc1618280028427 0xa183cbb90005 0x294c0014309975a 0xc4663c80028617)) (q (w 0xa18ac2f317c1 0x29c4001432d95ee 0xcce72880028663 0x3a0a19bc3910005) (w 0x1814001433f85e6 0xd561798cd8869f 0x1a5a1abcc2f0005 0x464001435b85e6))) (q (q (w 0xd7e17987608233 0xa1b0c4570005 0x186c0014367879a 0xdc617987aa86df) (w 0xa1c2ccb30005 0xec001425584aa 0x81e10380028077 0xa1c4ca990005)) (q (w 0xbcc18941af835e 0x65617981948627 0xa1c5c2f30b49 0x2ec00143919a16) (w 0xe08a80028177 0xae208ac2f30371 0x2e44fb41b985e6 0x78421e42b993fa))))) (q (q (q (q (w 0xe2038c4cb00e2 0x85c1a485930216 0x27c40208b831332 0xe434080a28073) (w 0x2c9c01482e68073 0x9da014c2511266 0x1a8401440418b26 0x18dc12880391406)) (q (w 0x2872014c74902b2 0x34ec5064039912a 0xe6c72580f306d2 0x94431b82db0a8e) (w 0x263a079c0290e92 0x19ec3438a0506ca 0xa411480f3080e 0x812079ca0102b2))) (q (q (w 0x5240798a0b07de 0x29fc6d040f39402 0x234a0f0c79b0e7a 0x24544a5420588d6) (w 0x373a10bc79d0b1a 0x2bea13bcd1d18aa 0x138c6ab805103ca 0x42028cc490a6e)) (q (w 0x33d2008c0510416 0x3dc172405186a6 0x10342058a8e83cb 0x1e8400084d71552) (w 0xd94490420b8b0e 0x144c2ab8163121e 0x9d42dd820b01ee 0x13c410687410f42)))) (q (q (q (w 0x433d8687080e 0x26441b28a108417 0x83428984070416 0x82e000867b0d0e) (w 0x2a9c05d8b9f1575 0x28dc5d988631442 0x3ec339858709ae 0x58a05dccc5145a)) (q (w 0x249c626822f1b62 0x25ac13a83dd128e 0x2cc51a879d068e 0x28a4344803b0ed2) (w 0x4a40988a348077 0x2041ca40fb9452 0x251c1bf86ed0fee 0x3ec3ce8b1b146a))) (q (q (w 0x1c1448282df1452 0x135c5d2885b17ba 0x266c34283b70b0e 0x155c01d8a210176) (w 0x101c27885130bea 0xbdc196403b8b76 0x249c02380b1054a 0x144407b816301ee)) (q (w 0x28dc5108863154e 0x2ec4cd803b046e 0x17d42dd85870aae 0x135c289840709e2) (w 0x28a428981528077 0x21545288407146e 0xec50b84d7173e 0x28d201dcb83128e))))))))) (q (q (q (q (q (q (q (q (w 0xec2d785c91bde 0x251a01dc20b02b2 0x2a46b840bb9706 0xf544698095098e) (w 0xf40b38e29018e 0x9c413784eb0a76 0x2a657d82f101a2 0x36c407dc96b128d)) (q (w 0x6a40548a1702c6 0x2bec1788ae9146a 0x31c1028bfa8253 0x12845fd40c784de) (w 0x31c1fd852d092a 0x25407780a5034e 0x31e57d84eb02ba 0x31c077cdb102bd))) (q (q (w 0x28d44b5894706c6 0x6a40548a1715d2 0x9bc73e82310252 0xb5457d82f101a2) (w 0x2bec178840701a2 0x6a40548a170c5a 0xbc45748a35080e 0xd2c15d40a995f6)) (q (w 0x1ea406982c106d6 0x1c3c26d83b9016e 0x2e0427f81110e2e 0x21ec43c87c7154e) (w 0x12cc2df86011106 0x31e03685890216 0x28d2069c96b1469 0x1cc71e8905018e)))) (q (q (q (w 0x340af899b00aa 0x13c40c381d1026e 0x2ec01f801913ae 0x2a45d1853b142e) (w 0xd8c09281a6801b 0xb9c01c405584e2 0x36c40af802b00aa 0xe600980150352)) (q (w 0x1edc18f83151681 0x376451a405585ce 0xa24063c96b0153 0x49408080d2824b) (w 0x285c01c894700aa 0x282c0068ca90a76 0x18f2006ca2d0076 0xe61e286cb0d3e))) (q (q (w 0x13c42c380291401 0x15634f860c8077 0xcb41748add0005 0x282a001c2f50232) (w 0x329c35f40d39bba 0x4965c1893a8233 0x35241b4874312ee 0x2814574831b141a)) (q (w 0xc2458a010172 0x34c5058721184e 0xcac0f481e48007 0xe72069caa7084e) (w 0x282c17a8397066e 0x4a418880808253 0x5246b787548253 0x54e50589f10e66))))) (q (q (q (q (w 0x30dc5018df9047d 0x5ec4c780b9140a 0x282c001812902a6 0x48c7214003824a) (w 0x3742a588c2824b 0x1a7c0dc412988de 0x11ac25d826882a7 0x11bc272812902bb)) (q (w 0x124c134415382a6 0x1a9c555843b08da 0x1ca42a583c90e6e 0x4a423780dd09ca) (w 0x574199415382a6 0x11bc272812902a6 0x54e3468e4e8253 0x10fc21a80790755))) (q (q (w 0x10ec047837082bb 0x11bc1d58afb075e 0x4a40ff83c90616 0x39ec34f87370a96) (w 0xfdc22d41878a96 0x152c03c869f0876 0xc2c0c38b770792 0x61e1e4854b0252)) (q (w 0x132c0c384530b51 0x7fc34f815d08d6 0x152c0948125074a 0x4961e4873708de) (w 0xc9c1a98e411711 0x4a419389088253 0x24142dc81208253 0x1e445a68a35128e)))) (q (q (q (w 0x17ba0aec4cf0de2 0x5760ae81879a02 0x6a639b87571415 0x6a40ae8ad3142d) (w 0x576265869f0e6e 0x1e8409486c1030d 0x14ac0ae818f024a 0xb4099809101e2)) (q (w 0x13942b3856b1c3e 0x11ac26584cf0b52 0xf2421d8435094e 0x2462bc869f024a) (w 0x15ac70f897f077d 0x17c4004412989ca 0x4941e48ddf0013 0xf24004415d8e92))) (q (q (w 0x132c6de86148013 0xb41c58e1e830f 0x3420d4c3c9010e 0x2c1434f87810542) (w 0x21642f888f28373 0x1cac27881b9006a 0x16a458287370072 0x249c1e480110ace)) (q (w 0x1cdc1fa8d0f18de 0x6e60ae8091024a 0x796222823b0809 0x61e20281871985) (w 0x16a20ffc1b90122 0x7fc1f883fd0252 0x57439b809103ca 0x360c0c341298372)))))) (q (q (q (q (q (w 0x2d340dc80910252 0xe428285a88123 0x387c08a872900f6 0x24400981950626) (w 0x1a7c09283c90e6e 0x139c6a681328123 0x24428385090e52 0x1a7c09283c90e6e)) (q (w 0x1ec724801a8123 0x139419f83ad0072 0x141c60084cd0e52 0x24434f83c90e6e) (w 0xeb425d81c28073 0xf242738269067e 0x12ec08641158d3e 0xc9c57d410d8036))) (q (q (w 0x46c4408b4d0253 0x43409281151c3e 0x24401c85a30b36 0x15208ac3c90d3e) (w 0xe42cd81150352 0xe634f83c90122 0x9a408683670899 0x2b3470f82530e52)) (q (w 0x95434f8737025e 0x16a202ac3c90072 0xeb421a83850996 0x95434f83ab088e) (w 0x24602a83c90072 0x43608684c31d25 0x4561b387290661 0x4541e4810d0121)))) (q (q (q (w 0x2e9a048c69f0072 0x95434f81150e56 0x2afa086c3c90072 0x87448e8ce91c82) (w 0x5763d087fc825f 0x10ea097c455025d 0x114c395810d09de 0xe412a81150122)) (q (w 0x1e5a086c3c90d3e 0x61e3ce8035143e 0x220c3ee8c4502b5 0x249c03481870c12) (w 0xfdc3d8843a80d3 0x282c0ec8068830f 0x249c50b89051336 0x9940a94069928e))) (q (q (w 0x61c034812f07f2 0xc1437b86f1169a 0x292431e81af0402 0x3a4c25384cf021a) (w 0xe1407b85790ace 0x158c27284531c3e 0x95402a81150122 0xf2439b84f10072)) (q (w 0x1e4a01cc69f024a 0x4946ef4055943e 0x2401c85490506 0x29442dc88a68013) (w 0x16fc4b1403994d2 0x24629d852680d3 0x4361d984af081d 0x44208ac4eb0a59))))) (q (q (q (q (w 0x3844505412f849a 0x173c469415393da 0x19dc08c885a830f 0x64208cc32b076e) (w 0x294424086d50b8e 0x3274099419194d2 0x1c8417482f11116 0x1674128826b07aa)) (q (w 0x138c01e8e291686 0x8a2008c52f0022 0x8f44708b0f004e 0x242c1b480111236) (w 0x1e6c39e891f06fa 0x245a008c37f1252 0x34fc34082271476 0xdd43ea8cd3123e))) (q (q (w 0x242c008891d0b7e 0xdfc494836906fa 0xf434180bc807b 0x16fc51f88e1161e) (w 0x1cf43cd8011123a 0xdfc4948369124e 0x4648f837d1216 0x1d0c01185c91d4d)) (q (w 0x3124490891b123a 0x2e43998bf30eaa 0xdfc49483690022 0x4648f837d1216) (w 0x245c05e86871611 0x187439b80090d7a 0xf649480b9124e 0xf448e86bd04a1)))) (q (q (q (w 0x77201ec7370c3a 0x2f4436682510d42 0xdf44858011007a 0xda41bd837505ce) (w 0x19ec584419586fe 0x30dc0048927122e 0xf44908195123a 0x24a417383690022)) (q (w 0x461be890b06fe 0x29545c180511211 0x1cf43ae878711be 0x1a845bb403d8f36) (w 0x1b3401e86d30df6 0xdfc494820717a2 0x24641b4837505ce 0x30dc493403d8022))) (q (q (w 0xf8427b403d807a 0x1d0c44c891b0b92 0xd7c12880b91242 0x6564848593076e) (w 0x654040838906c1 0x246405c817b1706 0x1441c84195923e 0x22fc52a8b831212)) (q (w 0x246405186810e9e 0x654493873d0f36 0x92a0cac91f0eba 0x24843a18b7903a2) (w 0x16020d4c5bf0172 0x34fc34081d51bfe 0x6ac5bc867317ce 0x161c0d489270e7a))))))) (q (q (q (q (q (q (w 0x65448e85bf0f3a 0x4448c803d123e 0xdf4494890b0eba 0xda4005837f06f6) (w 0xf633b86708023 0x53a0cac1db1711 0x1fe40e0414f83b6 0xad46cb41a9837a)) (q (w 0x172c05b81ba835f 0x6e66528788816f 0x2f20dec9971419 0xb6c05e41c184be) (w 0x77610080bc8387 0x27bc48382871291 0x7fe03f886e83cb 0x80634283b70435))) (q (q (w 0x81625f85cd0c05 0x2de2103c5b919a5 0x2db2105c75d0f3a 0x22f453485c70902) (w 0x28d474380008437 0x1de03b80bc8453 0x30dc50d87f71395 0x8be0ac84d70172)) (q (w 0x1f9450d87f71af5 0x2e8211dca111742 0x2e0c4a0423f8a02 0x8be0a880b9045e) (w 0x37ba125cb83127d 0x92c5d9824d8b5e 0x93451b424b986e 0x42c620885514a2)))) (q (q (q (w 0x5642c3824b049b 0x92e0a8822f09ae 0x8bc26b824d02b1 0x20a405e422f82a2) (w 0x9465c1893c849b 0x8bc128823f1bb1 0x38ac541422f8496 0x1cc4253893f076e)) (q (w 0x14346e682ed0e42 0x2e44a0893707c2 0x2e84339851309e2 0x9442a6822f1706) (w 0x2ecc61b893e847f 0x250449b89490b72 0x161c1178b830172 0x286211fc54d047e))) (q (q (w 0x1b6c0b3424b88ce 0x2e842a984410ce6 0x94461b8a0e84a3 0x28dc2d78783170e) (w 0x306c11d84d707c2 0x2c545ee824b0eba 0x30c442a885b14a2 0x8bc26b80b902a2)) (q (w 0x8ee11f81590216 0x19dc15686c30ce1 0x28dc61b85b11446 0x2c540a4800b02a2) (w 0x28ac51c885b194e 0x2e458588d71296 0x2e0442a8a51045e 0x8ec26b8159047e))))) (q (q (q (q (w 0x8060f7820082a3 0xa117c5a10f15 0x238c3a48151062e 0x96c05e4151906a) (w 0x8fe59380bc8477 0x1b840e38be30bbd 0x2020e3c6891412 0x1c9c5bb8395023a)) (q (w 0x38e208ecbe30f26 0x2f8c60e8d1b1cb6 0x1b841bf87930ece 0x1b841bf811c8497) (w 0x92c34a80b9142e 0x92e16a829a823b 0x2f2128c53f08fd 0x111415f42538d5a))) (q (q (w 0x96e1c18cdc84ab 0x316212fc7450775 0x1ac45e3426585d2 0x9ae1d4836e84d3) (w 0x352a13ac6b3169d 0x161c25b42878d62 0x6461f381908513 0x156a073c74701cd)) (q (w 0x1e7402888d709ae 0xb3c05e42a18eba 0x7ee0fd80bc856b 0x2f215dc2c70179) (w 0x1a9405e42bf85b2 0xb1e35780bc8583 0x2f2167c6a10179 0x1a9c05e42d98d1e)))) (q (q (q (w 0xbb634a80bc85b7 0x2f2179c69b0179 0x22405e4247848e 0x23604680bc8113) (w 0x2f2047c08f0179 0x1ec05e40838106 0x93e12780bc80f7 0x2f210fc21f0179)) (q (w 0x7f405e4227844e 0x80e10180bc83fb 0x2f2043c0870179 0x89405e42498492) (w 0x96612c80bc844b 0x2f212bc2570179 0x8cc11840bd84ba 0x84611982108463))) (q (q (w 0x86a04ac2330129 0x14ec23f421b8e82 0xb3c19282828467 0x190a12ec69d15f6) (w 0x2f2141c2f703ba 0x32e444042f78386 0xc4661b8afa860b 0x38f2189c2270cd9)) (q (w 0x2240708c53183e 0x12cc16888ab10de 0x231c43f85ff094e 0xc4c43b867b017e) (w 0x38e42d785870f42 0x70c296885310da 0x11fc29f85350a76 0x111c1d683ab075e)))))) (q (q (q (q (q (w 0xc1412e844d08a6 0xc940ac425d8622 0x976188825d060b 0xc5e29f808f0875) (w 0x21da018c3270061 0x23469543138626 0xc4440408d84a6 0xea44298253062e)) (q (w 0x2fc18940318756 0x94c21d4317875e 0x1cdc321432d811e 0xb9c0844331859e) (w 0x53c00f821f0667 0x221445581fd0f42 0x2340e080bd094e 0xa0c047843912da))) (q (q (w 0x19d433d884f10a6 0xeac1d783a90ce6 0xa3c1ce408d90da 0x84c0ac414f848e) (w 0xe6a0a7c1fd029e 0x53e123814f05ce 0x2bec123cd7b12f9 0xc2c108832c8507)) (q (w 0x21c219bc1250a96 0x84433a80310002 0x70c0464211909e 0x97443880010cfa) (w 0xcdc43684070422 0x5641d483ad0756 0xebc1d58daf10ee 0x1b3437880548423)))) (q (q (q (w 0x190c32084390e36 0x19d433e884f011e 0x36bc43b83a90ce6 0x15610883af0756) (w 0x154000825110e1 0xc2c192832c80ab 0xea402a886d0a96 0x1d202ac3ab075a)) (q (w 0x2e1c53786d3042a 0x2c543248bbf10e2 0x1cfc33d874f117a 0x221402a88530f42) (w 0xe6c19c82f880ab 0x65203ac59f073a 0x254a0cac3530b1a 0x1e845c481d50276))) (q (q (w 0x6741a081848277 0x4ec1a48c150726 0x7c091850f0af2 0x22143d084b3032a) (w 0x22445580af00ea 0xeb422981c3017a 0x53c0fe86c10d96 0xb3c19888530c7a)) (q (w 0xebc1d480090e6e 0x154246887680eb 0x21c2057c3ab075e 0x1b4c4b8878508e6) (w 0x1d741d583af0cd2 0xd645df88708277 0x17d443b805510de 0x15603a884f080e))))) (q (q (q (q (w 0x9c45e8a690275 0xbb4057886f0e7a 0x17d403a884f00aa 0x152c19640278f42) (w 0x2be23f887080ab 0xda41bf8d1110dd 0x4ec1be89528277 0x151c0e1839b015e)) (q (w 0x214c3408027110a 0x1d442783ab00aa 0x9e0ac83250752 0x1564428233053d) (w 0x109c56583010655 0x1d61db8587154e 0xc5c05f82ed10ed 0x213c3408075117e))) (q (q (w 0x1e841d5803104ba 0x70c04683128063 0xc443880010ce6 0x564013886d075e) (w 0x113402a83050756 0x9e013844708a6 0x2bea018c10d0559 0x2202013c02702a2)) (q (w 0x124202ac0270646 0x20b4381408d804e 0x2f7402f80af8d82 0xbec42d81c104ee) (w 0x161c08c832b03d2 0x14e433b83b7110a 0x41c3ac81c302f6 0x97442780271102)))) (q (q (q (w 0x2e443b80551af6 0xf202ac08d15f6 0x704653805f015e 0xc8c6bd8750815f) (w 0x15443680271102 0xe4c10f8b1680ab 0x4361be80bf863e 0x9c44080550251)) (q (w 0xc9c191828280ab 0x30a094c0271102 0x41c61b884f0cee 0x9c440812910da) (w 0x21dc0bd83e10e8e 0x2bec02a88710172 0x328c142408d811a 0xba461b884f076e))) (q (q (w 0x9c4408747011a 0x21dc611885307c2 0x35ec0ef40c38172 0x30e04680c30253) (w 0x15640468d7b0611 0x13c42898027080e 0x1a74184413b8186 0x156409d8237109e)) (q (w 0x21dc0468027080e 0x161c27885130172 0x30e0bd80c3110a 0x2cfa09dcd7b0eb1) (w 0xaf452e820b065e 0x1e742dc8e13000e 0x7ac0ff83e10e8e 0x7642c6872f0eb6)))))))) (q (q (q (q (q (q (w 0x1864024801f075a 0x19cc6bd8853109e 0xe7c0ef8b4d186e 0x2e443b82f5075e) (w 0x234624888505d2 0x9c44080c310da 0x234094401f95f6 0xa9409a404995f6)) (q (w 0x18ec0f482e5060e 0xf94082885b194e 0x25cc3da84a9095e 0x21b41db80d31076) (w 0x213c30c86791096 0x9ac17480b910ee 0x21c461d888502f6 0x234013888105ea))) (q (q (w 0x2bec1888049003e 0x7c4388afb17e6 0x1260468158803f 0x122061c3e101cd) (w 0x39e01780d39cfa 0xb9a069c08301a5 0x41611d831903f6 0x1bf2094c2250091)) (q (w 0x11c6434135859e 0x5444904047928e 0x152c14e414f8172 0xedc13b41858026) (w 0xf8401241958b26 0x61a012c9ed1416 0x138c65741878ba6 0x70c1678702833b)))) (q (q (q (w 0x37a0efc4c50d96 0x26e2029c0e300a6 0x1cac64941eb8106 0x89c18f831d06d2) (w 0x1cf47008a6914a2 0x59c03b804883ff 0x2e8c08980488423 0x59a119c1631952)) (q (w 0x89418f423780ee 0x97664c8a1684a3 0x8543938cfb1111 0x9ae1bf8e3d15d2) (w 0x1b8413bc2271b81 0xa1615f81c08507 0x84a14ec2251c79 0x378c704418d831a))) (q (q (w 0xa961e98b62853f 0x84c13d82ef0209 0x2f411d82b50576 0x592082c2f3044e) (w 0x94c17b82251bae 0xaf624c8bae8477 0x34a14fc4e3053d 0xac411842e5844e)) (q (w 0xac61788e7d0636 0x2f2174c36915e1 0xbce18f831d0686 0xbbc18f821f04f5) (w 0x11217ac8f3143e 0x1cdc02f824f0492 0x1dc46eb8a0f02be 0x336c18f8215044a))))) (q (q (q (q (w 0x30c2e4895b06fa 0x28941f484430fe6 0x27cc50989c307c2 0x64458a8a510002) (w 0x1d3c4638b93117a 0x54450b87410f36 0x2a4c047823a808b 0x44f9804513c6)) (q (w 0x5641928151142e 0x562022c151142e 0x30c458588d700a2 0x54450b875d0f36) (w 0x42c0ee834e80a3 0x4944f9805101ee 0x1924560867b13c6 0x54450b80450cfa))) (q (q (w 0x49611282f680a3 0x14449e815f041e 0x19ec33e89e3011e 0x54450b80450ce6) (w 0x1461138356808b 0x2f42e4867303fd 0x28541be82b512b6 0x2844113879b063e)) (q (w 0x7760a88a17008a 0x89c0ee807701a5 0x285c18280451422 0x2240af404582a2) (w 0x89c17680bc83bb 0x83e19289ca83ff 0x11450c8151142e 0xbc4574404582b2)))) (q (q (q (w 0x92617682828477 0x93e112807b05ed 0xe046d082a31799 0x1d0c30c8b3f0f0e) (w 0x7cc31742838eba 0xd443628c570d8a 0x164c1db87b283e7 0x283c4f9826b0216)) (q (w 0x94c16789e3177e 0xa7444280830382 0x2c5c147893d064a 0xbbc12d8bd104f6) (w 0x56411d8ae90e4e 0x63c08ec11d1422 0x994194821e831f 0x24740c782eb0102))) (q (q (w 0x99208ec101023a 0xc9c1758081043e 0x28040808045123a 0x2474194815d023a) (w 0x57408e8a01008a 0x1ec12981248103 0x1e4c370823080f7 0xc7c574872704b6)) (q (w 0x87c5fe411d86fe 0x1e8404041258dd2 0x31ac15e87148103 0x346c5cd82aa82bb) (w 0x5c024418f8dc2 0x222a00bc01d0036 0x1fa00dc2f10266 0x1e6c14c401d841e)))))) (q (q (w 0x4ce040853b00ff 0x24a203fc07f0101 0x327c00b420f8f36 0x996193820e84b7) (w 0x32a42018c6b026d 0x4cc5d18c8d02c6 0x2045c1801d00fe 0x842132c01d04ca)) (q (w 0x7ae2a386f903d6 0x3e412d4211815a 0x24a207cc52f191a 0x1e6c13280810422) (w 0x96e0ac8327003a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,117658012811350),(2,262470492037476332793191841836),(3,4685909894469454888992),(4,15369674953),(5,548888),(6,74959046060272253382598687),(7,17114579103),(8,12819038232),(11,14631420108),(13,534854479835150058086298845237),(14,2089081),(15,80273342496888),(17,948327659004252305221149712408),(18,6937198167393267421107041014636569),(19,84122438516868),(20,1013427578130604118),(24,267917366304858986892813368242517855957049888458981442),(26,139649050722388),(27,116561655931021),(28,124826313813710964259479574),(29,963836846952595541),(30,13134568225872584286281),(32,38690090808155065349808148),(34,123155570753623),(35,386601978054487695099226113023435073650719),(36,9798992004),(37,631424986422665533904655990951),(38,136903425425432),(40,15502573608),(41,936845489248239751),(42,968354193227153461),(52,115457138711701986201788447),(55,126457260597391),(56,8302007721203017654408),(58,1032480682227612501625430155317),(59,84121834545192),(61,13489987624),(63,1144031967324414073),(64,15033442425),(65,84121834528808),(67,110510113595432),(68,84122371432488),(70,80273342496821),(71,110511187370024),(72,1013431976379170969),(74,7379346223155702169641),(75,812155769087243837049380831240),(80,4685909895566684586013),(81,15100485704),(83,140203236532425),(84,136351254036600),(86,1843241),(87,4739354843704339676768975846026646770401443880),(88,12544222867120810532889),(89,139654620700759),(90,34712091278597991017253798966667941440080452919311),(91,708140088780875086135868735505),(92,2040039),(93,16643981340),(94,1044931881714384936),(95,104465417084968),(97,1022627332334852472087108984872),(99,74959894610506239749382173),(101,9187505487084370067540),(102,38690127670122965797306428),(104,1458348),(105,747681659978039336),(106,35666780080896418227863572),(107,99135754568056224639950865),(108,106390195064580721378320409),(110,950370032562618505),(115,91270539190406),(116,131402243891334),(117,116558702321757),(118,127557309030589),(119,9150292209823202197624),(121,117658012614742),(124,15101255893),(125,74959156772281136095600671),(126,314468810091766587698415312928),(128,2089148),(130,8523422693278899150888),(132,104465417224349),(134,96767694839848),(135,1843359),(136,841831266642862133021270769670),(138,122060220711059),(140,31133566511757490439618580),(142,17113858089),(144,4685909895566684561425),(146,140200484659240),(148,91819019894824),(149,102766885994507930077667348),(151,65969835572562788519445135619644628998),(152,2089191),(153,9371923387122092875897),(154,8781713154505847472168),(155,7822122130718134927413),(156,14647012049144898576388),(157,16711876648),(160,1693423836756508759),(163,114860939947745492144472141),(165,7748786679394007250475964538011726),(166,1144037465621373086),(167,16710942744),(168,2039961),(169,846825948168123464490605592598),(170,3136266277243238670357),(171,2089105),(172,52),(174,8486475169636828897427),(176,103065649060640491953184793),(180,972894628037730440),(185,140202162249885),(188,127008962699471),(189,2039880),(190,114358941221000),(191,106390195064580722184020041),(192,8449599695888791928980),(194,574473699359210129510244614277),(195,9150598493086072537208),(196,38387748690807964129804348),(197,262474421489161483201370275844),(198,9408866395075009085493),(199,1148555909259911376),(200,124826313813717011976085583),(202,2190757759856118245109177262514196),(203,990889235472162964),(206,9003024538847128756420),(208,8191345248066774179987),(209,8117414164280441520273),(212,855775749092884624),(213,38387859353258007273685023),(215,21270224090765416039085640691761807380),(218,9187523506980571906200),(220,21270224100671354094183299529998286870),(222,14362329174),(223,136903693606937),(224,1044931881580167208),(225,1450024),(226,130307430383805),(227,1148544913942167752),(231,386578382959305066761281567924922548912145),(238,84122572824616),(239,125909182554152),(240,572023680512360542),(241,1544805049120292924),(242,5152227262496658634576409062604897),(243,4722803383716654219324),(245,123709353566248),(248,17114202269),(249,38690127701652011882029101),(251,876630),(252,8560302678878136623240),(253,95118829854760),(254,125905692565544),(255,127005405282344),(256,250093207781356225953725227025),(257,125905155432488),(258,263409364504514538103445914026222868634667078962642974),(259,4686017987458252857406),(260,1409180),(261,38387748641266718827069472),(262,123703179010133),(263,1143997876893851672),(264,15101239449),(265,1026915284114505781),(267,38386973864497124944904221),(268,115465033922674080648675407),(269,4204022622071227701919226946491878351338807366),(270,126458199482487),(271,11745419304),(272,711654512695975969),(273,1071984269965263013),(274,11208286248),(275,15503515688),(276,76775940166527386445865045),(277,120407060545683),(279,1013428127416950937),(280,1035923583015108649),(281,118761685491865),(282,316945294633278684609758101524),(283,118757524561960),(284,17114579116),(285,2089107),(286,14093889002891228200991),(287,1556520),(288,86321931550853),(289,2040009),(291,16711852072),(292,17114652712),(293,1062952877763625100),(294,136904298405928),(295,127556838809640),(296,12751790120),(297,15638011944),(298,1040457422635442381),(299,792724804889280552),(300,1044931881714614312),(301,126457260023929),(302,1008925078081962080),(303,14093889002891698167855),(304,123709756735696),(307,8486515701484524347494),(308,4021840609816753848364),(310,1769972931565568044),(313,122060220833945),(314,33551455035463848864268334),(315,130857454854184),(316,4501491989479634149405),(317,12483674284),(320,316951037510550711913650044960),(321,34897343598911519661801829756217134874072801820716),(322,1044925283235332136),(323,32946918338680239438708780),(324,32039965697035886888763408),(325,1022577162761897704514524995666),(332,9371959417022582866041),(334,17113866280),(335,8486475169637701582982),(336,4685909891720541544477),(338,73752924578173869939130501),(340,140203236532443),(342,59485508650031222213458178638443257922),(343,130857723240593),(344,126453703295017),(346,11879686184),(347,8449599695888791535749),(348,116556286443604),(349,11879702568),(351,11879456808),(352,136904835899432),(353,1144041864137384101),(355,136904835670056),(356,591805464962424588981524570308),(357,1286289),(359,15638241320),(360,6493825937625871794268),(361,292182262422703458124738830358),(363,905318642589204616),(364,128108608659496),(365,128108474212392),(366,106390195064580722183626777),(370,1040415635757121576),(371,1564844),(372,1204287),(374,15638257704),(377,1044926384089137192),(378,17114169384),(379,127554490007592),(380,851282595698409525),(383,888872384004896720123672952885),(390,8486403079601895841820),(391,1044962122311327879),(394,103915594154037),(405,12544240884268099248148),(409,96768701595805),(418,9372044992012438880411),(419,38387158345452511361024053),(426,954848892909838389),(428,4686017986908497043529),(429,8264825944947502260245),(430,35666890770368059739914260),(431,702645110458195989),(441,2596462895357311828773586547769364),(443,117111478493317),(444,69823915677937673894011027),(451,9150544411403207360632),(464,16040575151),(465,983027758704023976658424029188),(491,1026932878649892996),(492,108205022599515166208704582),(497,122060287959199),(500,4686017987456910565446),(501,12027664488512367419398),(513,1035941177416278150),(516,948297737204764109415035224100),(521,12654934852911363571720),(527,76775349870719781284741294),(529,38689205287875036433350678),(533,983027758704023976658423955460),(534,69521204589670402100551814),(535,14020102023848550432813),(545,15053020595190753755202),(548,1008928926440464542),(549,586815014419263926450411569160),(551,123160135106767),(563,16711950489),(571,1022608598670405185528033714263),(583,120411020517535),(600,2089211),(602,262470492148165809933201719312),(607,106390194929466135286456352),(624,14757800630218742456338),(630,1040449724912705683),(633,9371648620261259255829),(637,76775497453693315990306992),(640,17114669233),(648,1531277205459083284),(651,1540282755446259734),(653,126034354072502719557697556),(654,108313439240333),(657,3449191),(690,1148545463630561437),(695,76775054659769705311027358),(701,106390195064580722116960288),(706,12751806599),(712,1148544912062988454),(716,1693423287000694881),(726,316949224417000721995899994144),(737,12618104421206980812825),(738,1044958820420599941),(755,17114456223),(757,12618144968447303016470),(765,1302685),(777,574474001627545014367587459225),(783,3006791),(787,38690016989658523539832864),(800,1062977070777794724),(814,8486484173537817460935),(816,38689980096168726517514262),(863,13134550211474074664996),(872,130307430383788),(878,1648378493358686254),(885,9408884439714182652111),(892,118761551241363),(899,38690090808162764548907028),(904,38689020811416653380485140),(914,77077507502623844480827526),(936,136904768676053),(948,17114661095),(954,1144045712428376238),(980,1787965337157812228),(983,1842008532686258180),(987,1425580),(988,3547445),(991,14315015698960621871108),(995,3547409),(1006,3547417),(1008,1360031),(1009,3547421),(1011,3547423),(1024,1783483730447679532),(1027,14352044320389790793794),(1031,14794766178158820032578),(1032,14942340130748496445506),(1033,3416373),(1034,106390194929471084095447113),(1035,123709488226505),(1040,69521536635570077278822537),(1043,15200585535083281694728),(1048,3252551),(1049,1144045712428294318),(1050,16711852185),(1052,1062977070509400240),(1056,136349642825769),(1057,129661795582611912733114394),(1058,15385134061506068627506),(1059,14610298737421724516418),(1076,83569326497816),(1079,1143994578694602878),(1087,3514721),(1094,1044962118284157063),(1099,118207835963539),(1103,1040449725517078681),(1120,118207768682603),(1129,1117012568181407864),(1145,17114218668),(1152,15975416329177034686484),(1170,954875284611965065),(1189,1711437683899146269),(1201,115457138711701986000461855),(1205,572010482547023901),(1208,1720444884026662999),(1211,38387748641266716813729821),(1216,115457138711704185628008527),(1217,74960817064825511073480744),(1227,255),(1232,9371972920119111884869),(1240,1540255),(1246,9371972920119112179817),(1248,8412616104406569263134),(1250,8412670170691841892436),(1253,2089000),(1254,106390195064580722184085584),(1255,3557105689),(1262,124825428261900238379884582),(1269,17114808542),(1283,2596405950115504615704299917418504),(1290,1892524),(1294,12752109725),(1295,17114325164),(1298,12618144960200965808201),(1307,12618036868861838114889),(1311,14093889002893308837950),(1312,12618104422856248696854),(1315,14093889002891698135102),(1317,3416421),(1318,12618009843414641926169),(1320,3383639),(1322,3416445),(1324,38690127719664211100139600),(1325,38690127719664211100139552),(1326,38690127688139013708423200),(1330,1540282755446104086),(1331,1035945576267300947),(1332,3383679),(1334,66797874472196117140832287),(1335,13208332683068834390054),(1338,977365239832674376),(1341,127555160875089),(1346,140198404112526),(1347,15975150612950527803412),(1349,3137889),(1350,14130782474546442797088),(1352,136904768659609),(1358,140204511649982),(1359,17114120351),(1362,17114218655),(1363,3416405),(1368,1040450275608510665),(1369,3449173),(1384,123709823844553),(1388,103367843513964111937658905),(1389,8265145769249180598430),(1393,968384434159108228),(1394,1458239),(1395,17114202271),(1396,2089138),(1401,572023680109609020),(1405,1116972980930379896),(1406,108203546823956623799140390),(1409,316941969902766764647575191572),(1412,4686017987458252652575),(1413,3514709),(1416,12618104422856248205331),(1418,3383655),(1419,12685000861),(1421,1441949),(1424,9408884438062431862941),(1429,1711437685510209628),(1434,4722911475605336383548),(1437,118760745934993),(1439,314470321470415540720478142508),(1445,15101141145),(1449,3137879),(1452,2596405950115504647231149126713352),(1455,74962182484208473156288614),(1456,136354877857879),(1461,38690127670121865480208416),(1466,12581147876616525348872),(1470,3514711),(1471,16711950551),(1472,12544222866021097578525),(1473,157),(1481,3514697),(1482,102762421323924269040902169),(1489,118761685459079),(1490,12544240884268099321929),(1497,31133566520768538924982345),(1502,17114300561),(1503,8486470664937689784454),(1511,69521425950599287018160262),(1512,1523889),(1514,267426484283635815526437519368),(1518,3481929),(1519,14093889002891697963059),(1521,17114652849),(1526,12618144956902162473030),(1529,16711868629),(1532,8117526762517597233299),(1535,316941969976562748141802356758),(1539,117108659953811),(1554,118761551274137),(1555,1458335),(1563,2040037),(1564,9408884439714316550316),(1576,16443228326),(1581,972894623742074901),(1586,128108607766600),(1587,11812585629),(1593,127008761307337),(1594,1148555359906676908),(1595,13356122247),(1598,3137817),(1604,1728702),(1606,123709555400911),(1607,1013430327178879133),(1613,1004404982089474194),(1619,3481957),(1620,14496768133),(1626,12987084341975846617120),(1630,792725353370058887),(1635,4686017987457447329821),(1636,140204511650014),(1638,1148538315999994054),(1639,123709958054101),(1640,17114218662),(1647,12027736547755672788998),(1653,12618036865013211799574),(1657,14020102023847946395693),(1659,7822131125819338842196),(1663,108203214782563847118823462),(1668,9371981942711529709673),(1681,140203236507838),(1694,12987084341976450572320),(1698,1035937873579024485),(1699,1035953272043544681),(1700,1144031963700273247),(1707,972895731106521223),(1708,1711438234393206837),(1710,8117540287063193264261),(1712,11811676221),(1713,8523368657784785150088),(1714,1117012568382709880),(1715,136904097587413),(1717,977398225181523992),(1719,1121515609998917656),(1722,4685909894467642720287),(1724,119688342092277903713206338),(1725,16712015912),(1727,12987084341976450637856),(1728,999912929481711761),(1732,1040450275608510599),(1734,1540241),(1742,106390194929471082820001809),(1743,2596462902913983726151949458571296),(1744,14093889002893308969054),(1751,1148544913740734662),(1755,106390194929471082819952657),(1757,8191282197671789592710),(1762,14496768021),(1780,2596440612436604691929737740943382),(1787,110511187460231),(1793,86321931624581),(1795,14093889002891698167870),(1796,118761685950662),(1798,9150485859658302169097),(1801,38387453524891685003911241),(1803,17114800360),(1809,118761685328007),(1818,1441855),(1819,954846692007116853),(1822,2089126),(1826,262470492037476332790507159556),(1834,84122572824711),(1840,14094456456996113440862),(1841,316951037510550711912844738592),(1842,923334691171475592),(1844,139653412757623),(1846,1022577162761888692366998052926),(1847,115457138711697587953852447),(1853,118760745934983),(1854,1360019),(1856,990909029500002437),(1859,9371981927318366920809),(1861,8486403077402872586264),(1863,1441951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2507515 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c2e784e90121 0xe741cd80ed098a 0x96c04082ed0386 0x3234192801d00fe) (w 0x323c11780168123 0x4cc04840ed991a 0x20400e820f00fe 0x74040820f0422)) (q (w 0x14412d401d864e 0x7604080ad003a 0x7420380a30101 0x185c23a8016803b) (w 0x14629b881704c2 0x1de03b80830119 0x1fe14682930381 0x20617981fb0251))) (q (q (w 0x2802041c2f100ed 0x1dc120408d808a 0x42c020405580aa 0x2040e04041803a) (w 0x49458b409185ea 0x278a080c37f0202 0xbf428841258cf6 0x4ce15f83988253)) (q (w 0x2872107c0411211 0x242108c39b0576 0x1c2048c08f0476 0x94c047855103f2) (w 0x7e6046891c80e3 0xc3c11382e505ed 0x9da117c2d90c3a 0x131400b424185da)))) (q (q (q (w 0x3324391818f0dd6 0x31d20c7c2a90baa 0x96e137838d0742 0x12a130c2b30461) (w 0x2a943938a9f0e5a 0x99613782308097 0x355a02cc05904c1 0x9861bf811d1912)) (q (w 0x60a101c2030381 0x1bc20181cb0032 0x4b609682b68307 0x72e13182871ab1) (w 0xa920c7c2ed031d 0x5cc0c142638e6e 0x1d9c11c82710a5a 0x1e5c3738d2313d6))) (q (q (w 0x12c118417386fe 0x2a7c393805d04b6 0x12e1c7852d154a 0xa1a013c127004d) (w 0x1f8202ecb2b19e6 0x47c4374183844e 0xf7408a411f8226 0x45602f8077082e)) (q (w 0x16b211cc37d04a1 0x1da12dc01d0b0e 0x89c17b826b9cfa 0x265c734827785da) (w 0x57a151c25b051b 0x211c097803f023e 0x5a08fca310b6a 0x259c10280c10ac2))))) (q (q (q (q (w 0xafc73280e1023e 0x12a42fb89070112 0x144c15184a70966 0x22fc55389971462) (w 0x1d3c463887f097e 0xa2200bc01d051a 0x181c30184b30952 0x231c43f80170183)) (q (w 0x27fc494828d0e9e 0x2c4cb801d1462 0x38639e825a802f 0xcac27c870f00b9) (w 0x22fc52a8aa70016 0x16f400e873d0e9e 0x5d42278dba823f 0x22403b88ed0342))) (q (q (w 0xfc08f80f702be 0x2c2fa8d79025e 0x12fc2bd88bf154e 0x1cf43a788c710fe) (w 0x17dc2de85af003a 0x23042df80e10966 0x3860e1810c807f 0x5c2df803f1216)) (q (w 0x30673080c0807f 0x29a40058997007e 0x1d3c463887f117a 0xfe00e80170e7a) (w 0x47e2df80e112ad 0xda4099819b02bd 0x22415f80e3147e 0x181c25384b311ee)))) (q (q (q (w 0x21fc01f8919023e 0x1d3c45e88c714d2 0xc9c00e80170e7a 0x16fc0708954802f) (w 0x21fc6bf899713de 0x7439e874f118e 0x5c4ef899713de 0x265c0208948802f)) (q (w 0x21fc0758608807f 0x47e00e8599118e 0x172097c94b1255 0x295400e875d00ea) (w 0x16cc2de8599117e 0x12fc005811f0bee 0x742cc88c710fe 0x21fc0608017007e))) (q (q (w 0x166445e88c714d2 0x74005803f0e7a 0x1761938017132e 0x1d3c45f8a551295) (w 0x27fc00e80758e7a 0x5c02e8939132e 0x277c020893680bb 0x15200bc01700ba)) (q (w 0x156128831b05e2 0x70202ec11502bd 0x295409740c183fa 0x7439e874f117e) (w 0x23fc6c08402822b 0x10c32c818306fa 0x14b41ee841700c2 0x1c1c27c811109aa)))))) (q (q (q (q (q (w 0x2a9c02e80f706aa 0x2e4c45e8b15117e 0x10e00e874f118e 0x10c2af835f0255) (w 0x2a9c2fa8749022a 0x7439e874f117e 0x17f42df85bd0b5e 0x7dc00b803f0bf2)) (q (w 0x2f3a021cb830a26 0x8e447a84d51b02 0x76c5c0818306fa 0x16fc021893712aa) (w 0x1d3c45f8aa70b5e 0x2e0c00e803f0e7a 0xba45234043802e 0x3dc01984f9026e))) (q (q (w 0x83c044815f01c6 0x22fc5538221057e 0x17fc25388bd14d2 0x1cf43a788c710fe) (w 0xad41684033803a 0xc7c177821f04f6 0x3ac019837d184e 0x5c5c1803f0086)) (q (w 0x1cb4113842c8067 0xdf46138239063e 0x74c0ec855f1256 0x17d43a480330292) (w 0x24e200bcb83002e 0x2e0c00b89ff00ea 0x26f200bc997003a 0x265c7438929045e)))) (q (q (q (w 0x2704117895e8067 0x2c6a01fc9550cf6 0x154021c2e7056a 0x92c01b864080ab) (w 0x96201bc6cd03fa 0x70c11381ff01ce 0x1760088e8b04a2 0xc9c00b867300aa)) (q (w 0x309c04181c080ab 0xd4c388803f03d2 0xc342c4810b12d6 0xfe0e18673003a) (w 0x186113826b03fd 0xcc02e81c3007e 0xc9c00b80550ce6 0xfe0bb81a88067))) (q (q (w 0x19ec4fb822f1c6d 0x5c01989df138a 0xce4e788e8802f 0x15659f8e6f0009) (w 0x17639882c10ea5 0x234a025c5e50095 0x248203ac17904aa 0x2472041c9410246)) (q (w 0x6fc48c40e3939e 0x38a088cbf301cf 0x44409d81158b0e 0x47e1918d6e8223) (w 0x44407185870a26 0x5464d81a48257 0x704049802d0056 0x9c41b182c3044a))))) (q (q (q (q (w 0x5616580d1063a 0x2e42bc80eb0bf6 0x1d4c39081c30f02 0x70c00a402b9af6) (w 0x27cc2c9893d0bf6 0x35ec3a987210056 0x444299853d0256 0x563c080b90af2)) (q (w 0x45400a8d6701cd 0x45408f402b8276 0x29a40348282805b 0x23dc6db8879162a) (w 0x17ec4ab85bf0596 0x1e742be861903e6 0x1d0c33b80eb0b16 0x26ec4f989f50eba))) (q (q (w 0x144c6b782b913f2 0x25a073cc3702f6 0x87c3ba40979076 0x1b0412c86fb0e06) (w 0x146c01ec03d03d2 0x23ec03580971496 0x1d4c38f81c30596 0x2e450886771af6)) (q (w 0x5ec61b8a0f076e 0x24741ad8593127a 0xac01680e70b0e 0x1e0428980151ace) (w 0xae2c389f6802b 0x27fa016c5871231 0x30dc2b240978b0e 0x3ac073cd7b0386)))) (q (q (q (w 0xb1c3ac40eb812e 0xc8c5f980ea8223 0x3ac5f9802c81d7 0x14cc12e402d802a) (w 0x24f407180e681d7 0x286407589f30b26 0x260a00ac015005a 0x414016ce7d010e)) (q (w 0x4344b240e3844e 0x39e2c689470b7e 0x3ae2548a8d1301 0x416112805705ed) (w 0xf3c419865d0269 0x87c31c822b044e 0x39f444b8181068a 0x41400f811b05e2))) (q (q (w 0xb3c39b81c309c6 0x7f41734115825a 0x47e112825104b2 0x18e424f84950269) (w 0x8ac0c0834511a6 0x7c08d82f1112e 0x454296814d023e 0x1cdc00482cf025a)) (q (w 0x4560e1810d09c6 0x27b44828e0d140d 0x258c0f98282823f 0x1d743a186190cee) (w 0x962095ca69162a 0xbb411381ff005e 0x36dc43c812b1452 0x275c51682cb120a))))))) (q (q (q (q (q (q (w 0x47a096c1c30f3a 0xb9c339829101b6 0x16c02b810504ae 0x14b4112825107ba) (w 0x138c4f6812d0092 0x4344b281d30f3a 0x2b8c29240578386 0x138c02b85311aba)) (q (w 0x16e1b181a280af 0x21e4369812b16bd 0x24142598db71cc6 0x326c283852100b6) (w 0xb9c1ba87210e56 0x894128831d06d2 0x27b4096804907ae 0x1e7427189d7145a))) (q (q (w 0x70c086896503a6 0x12202dca2100ae 0x16c2988d5d00f6 0x4343c08057029a) (w 0x15e51081c3142e 0xb8c1f58b3f15f9 0x20c40fa88450812 0x203c42387af09c2)) (q (w 0x6ec06c84850886 0x4f43f3852310fe 0x239c46f88e111ca 0x1d0c30c8a3f0372) (w 0x5ac13e83691452 0x34418d8215044e 0x46c1788e7d112e 0x454510805701ca)))) (q (q (q (w 0x144c086896503a6 0x1e044fe89d7145a 0x70c50b879d0eba 0x162c2bc81c301ce) (w 0x161c2c689470afa 0x544938841142e 0x1634080894680af 0x5402b8a35142e)) (q (w 0x27f200ac0151082 0x544a38593199e 0x6c63b40579706 0x61c14f8e090026) (w 0x164c4fe852f00ae 0x6e2038015128e 0x67411382e718a1 0xbb438186cf08e2))) (q (q (w 0x251c2c989fd0036 0x61c26281c30af2 0x6e5c1801500ae 0x15e2bc853715a1) (w 0x15c4f688410035 0x5600a8b7f002a 0x27f44a38d6b0465 0x144c50b85870b1a)) (q (w 0x27f200dc0150292 0x15e00d859301f2 0x251c02dc53b01d9 0x54400a801b00ae) (w 0x21c0e04015802a 0x201c3df81988037 0x16f43f184af0966 0x28446c8b6b0b66))))) (q (q (q (q (w 0xd4c3ce894b0eba 0x28d42f2817280af 0x28b400a89ed00ae 0x94c00d405793ae) (w 0x840fd827d00ae 0xbbc10f801f04f6 0x309c18f872d05e2 0x6e0e1823906fa)) (q (w 0x70c00d80c712c9 0x251c07f8a1703b2 0x73c25a401b924e 0x6644c0817108be) (w 0x1f8c534836d0326 0x2364467821712ee 0x252c3ae87430b7e 0xa6a02bc3530f3a))) (q (q (w 0x1edc02480ab03f6 0xc7c18d821f05e2 0x904514408784a2 0x398c055c7430da6) (w 0x1b0404383690416 0x1d746ba8a590692 0x74c0e185bf0f3a 0x241425980e112ca)) (q (w 0x31e4f68101146a 0xda410580ab0501 0x3844b285bf0266 0x2ae0808a350f3a) (w 0x1b4c2b08d650df9 0x1d0c4c08d9f00aa 0x28840718a5d1452 0xd340e189d7145a)))) (q (q (q (w 0x296c3608d7506a2 0x16fc00a875d0f3a 0xda4043405584a6 0x15400489fd06e6) (w 0x21e453481c3018e 0x296c36080ab05ba 0xd242df875d0f3a 0x74c0808a351aea)) (q (w 0xbf400a80e112ca 0x25940e980151aea 0x6c0808a3501c2 0xa1a00dca17124e) (w 0x13fc3bb84d90766 0x1565538a5509f2 0xc8200dc8410035 0x1bc296872d00b2))) (q (q (w 0x1be2eb83e280b3 0x21e17682270b89 0xaba055c0f90035 0xa5c02980df01d2) (w 0xe6c1be82e7052a 0x702029c4d11b1a 0x1b341478641124a 0x77c1678209006e)) (q (w 0xc0a01bcb830386 0x1e3c20c870b0c52 0x200442386d90956 0x26404e809f0272) (w 0x1df40b781b10366 0x56c0c98199008e 0x1f8c5348bdd11ae 0x216c58587dd0f72)))))) (q (q (q (q (q (w 0x2e541db885f10aa 0x2ac4fe80371442 0x543ae810f12ca 0x3fc4f689d7145a) (w 0x24140eb8e0d06a6 0x2e0c4a381c300a6 0x1c9201bc9270036 0x17540c7829d06fe)) (q (w 0xde00d8037146a 0x132c12980511071 0x210400d81c3006e 0x7e1bc801e8037) (w 0x1da01bc0590391 0x49c1314047822e 0x39ec654804880a3 0xb6c06040598a7e))) (q (q (w 0x1d4028801e8133 0x144c0a48d6b1b12 0x2e8c5df401f89c6 0x1460a485131ad6) (w 0x344b2837d047d 0x32f204ec01b00eb 0xbe44828231052a 0x28d41c98121062a)) (q (w 0xdc0258bd10b5e 0x322418f82ef013a 0x344b2837d184e 0x27b44a3805113fa) (w 0x2b945ef40378036 0x3714181404b85c2 0x233c3dc8a690096 0x28d43ce894b11b2)))) (q (q (q (w 0x144c0a48d6b142e 0xd4c00d82730b5e 0x7c51081ef023a 0x5242898d6b1746) (w 0x285c01b8277128e 0x3a3c4b2401f8036 0xb5400f89fd001a 0x6c50b8037142a)) (q (w 0x344b2401f93da 0x6c29d806f006f 0x27b400f80f913fa 0x87c16187b6803f) (w 0x94c0e180bd0382 0x6c00f804b811e 0x7c12981c30122 0xac457d40518036))) (q (q (w 0x1be29f8ba306ee 0x309c02c80f102c5 0x27f4085805712ca 0x2cec48281db00de) (w 0x28b44eb8015146a 0x7c29f8407128e 0x285c0288a290036 0x7c29f805104c2)) (q (w 0x3746b140518036 0x14fc2478ab11aca 0x1ca4639405789da 0xfd429f889f0ade) (w 0x6c00f805100ae 0x1ca46b2861280af 0x15c6d78591199a 0x14fc028869307ea))))) (q (q (q (q (w 0x6a028c01b003e 0x7e00f80511696 0x59c0b1811300ed 0x2604545817e80a3) (w 0xdc2fd801e80af 0x6c4f6853513fa 0xde00f801b0466 0x16672a8e0315f5)) (q (w 0xdc29f8233003d 0x344fe401b8036 0x16fc0e981ae803f 0xedc1a88054806f) (w 0x32d45818b6b10f6 0x1be5ba84fe80ab 0x2464f9835b0655 0xc72021c0430421))) (q (q (w 0x249204ec0d104ca 0x7f40e08641083e 0x2ae13782b50d9a 0xd4436b84af04d1) (w 0x29ec30040bd869a 0xcac0b0895e8183 0x27dc3908107184e 0x286c3ce87510ea6)) (q (w 0x2e40a789e71456 0x2f411a40c79af6 0xdc02b80551aea 0x1e7408381d30b7e) (w 0x27d44ae87430eba 0xde48f89c71446 0x16fc6ba8d610415 0x2c6c097405583a6)))) (q (q (q (w 0x41c1958b0b11ae 0xe6a02ac05512ae 0x1563a180550022 0x216c0f48bdd015d) (w 0x41c1db832b0232 0x19dc02a892913fe 0x1d4c3908c27006e 0x35ec0e1817b0ea2)) (q (w 0x5400d8c37018e 0x329c01e86be806f 0x24433b83b710b6 0x14e45078a1113e6) (w 0x70c09d817b0ea2 0x30dc01b8d7b0172 0x385a01bc01b002a 0xde00d80371af6))) (q (q (w 0x6a01ec9cf029d 0xc8c48f405597e6 0xcc165835e80af 0xc8c48c82010232) (w 0xce01e805703de 0xdc00a869d00aa 0xca01ec01b02f6 0x5401e8751186e)) (q (w 0x5600d817b006e 0xdc00a832310d1 0x6c0a8801b0486 0x38340eb815a802b) (w 0x27c0c5401b920a 0xdf4191823e8067 0x12a47224037924e 0x18040b8816d08be)))))))) (q (q (q (q (q (q (q (w 0xd4c2c681930332 0x3fc0ad806300ce 0x74c09f8a2d13ae 0xdc4b285bb124e) (w 0x104201ec0151416 0x12cc0ad860118b6 0x1564f689051c1a 0x15401e82cb128d)) (q (w 0x2f7443c80b113fa 0x29443ee87e3154e 0x94435886310ce 0x74c09f8a2907c2) (w 0xdc4b285bb124e 0x17d42ae89ed1416 0x2d4c0a54025802a 0x211c08188ad0856))) (q (q (w 0x21e40a3815b1022 0x108c33088cf0fb2 0x17c3ae879d08ee 0x9240ff8a350166) (w 0x275c0e182ed044e 0x249c0e9813f145a 0x27b401b89650b76 0x5450580250c92)) (q (w 0xdfc51a40259082 0x1563ce803d872a 0xd4c2c680c10ef9 0x25c41a4803c80af) (w 0x1c040fa86d30606 0x181c69e84a70316 0xf600a8a0b145a 0x1e7402a8b211469)))) (q (q (q (w 0x282c2dd803c80ab 0x34f40c58103002a 0x1c3c02b894700aa 0x29942e18b110a32) (w 0x29445348883149a 0x1f643ee881314aa 0x74c09f8a2d0fb6 0x94c4b285bb124e)) (q (w 0x282c5b08a290386 0x288400a8037004a 0x251c05080a8807b 0x25942dd892703a6) (w 0x5401b81c31416 0x84c14882d680af 0x17c03281c1120a 0x62c010810302b6))) (q (q (w 0x1c3c02b805514ba 0x29342e18b110a32 0x249c0e9813f145a 0x70c12989650b76) (w 0xdc5058b611452 0x2401e8a21002a 0xd44217403d804a 0x1d744b88069167e)) (q (w 0x18c2b28a3480c7 0x15c02a86611a7a 0x2df452a887911ca 0x288401e886314a2) (w 0x74c09f89d70012 0x94c4b285bb124e 0x282c5b08a290386 0xf600a8037004a))))) (q (q (q (q (w 0xf44fe810706b9 0x16ec493813f16c2 0x54505803712ca 0x89c01681fe807b) (w 0x210401281c3007a 0x1b4c1ec8cd0804b 0xdfc4f587970e4e 0x54c51a87130b5e)) (q (w 0x294458a8ad919d6 0x251c07f801b0fb2 0x2d841f08b8300a6 0xdc4b2813f1452) (w 0x285c49380151416 0x6e0e189ed004a 0x964017888d0125 0xbb411381ff00a6))) (q (q (w 0x9450b81c30036 0x135c13c401b9082 0x56c63e878e805b 0x1fc1ca805f06d2) (w 0xb241e186d1038a 0xb44fe80090a86 0x2d8409f875d0b92 0x20e436080151416)) (q (w 0x132c12987010da6 0x73407f81c30036 0x9450b8b83128e 0x2a4493803712ca) (w 0x84a017c8410386 0x21c00482590526 0x1d7401689fd044e 0x5450580a7146a)))) (q (q (q (w 0x31940e188390d82 0x285c00d8407005e 0x319c4a34037804a 0x70c38086e5006e) (w 0xbc2038c650996 0x210400d8025142e 0x965458d9c8037 0x97c244881504e9)) (q (w 0x21fc0a985170bd6 0x235c5288a690072 0x275c2c6894b119e 0x1e742dc80b313da) (w 0xbe00a8a0b146a 0x251c01bc12302bd 0x6c0e18ae7005e 0x67c1b1851c807b))) (q (q (w 0x5d42738bf90a1e 0x1542bc80cc80ab 0x241407a84b30e42 0x1dc04484e702ea) (w 0x16e44f68123007a 0x1d7400a8a0b0f3a 0x2b9c0178947146a 0x14201ec01b0386)) (q (w 0xbc4a3803d0aae 0x17d400d801515ce 0x88c0e0403d8386 0x70c17686e1038e) (w 0xe6c14a8a1e80af 0x12cc4828bbd02fa 0x294443c8601094e 0x70c02b8a2902a6)))))) (q (q (q (q (q (w 0x8ec03b405793da 0x16340e8802f00ae 0xf44b285bb0036 0x9d202bc0151416) (w 0xf84534803904be 0x108c5ff88790b16 0x7546ce81e716d6 0xe63ae85bb0966)) (q (w 0x24140448037003d 0x40451a879d0072 0xf44b28057128e 0x5450589d713da) (w 0x29d40b3401f8036 0x15e0f18a40807b 0x1d7401e80638b0e 0x28d405985b90f3a))) (q (q (w 0x3ec51a406595ce 0x1a62a5816880cf 0x19c034806313f9 0x28d4059879d0eba) (w 0x23c03289650b76 0x6c0e1801f080e 0x37a2031c0151416 0x1fc37d40698c4e)) (q (w 0x1fe0e186e11872 0x2403f81850319 0x70c04781c1002a 0x35203fc01b04a6) (w 0x2e04085885f1202 0x163403f89fd09ae 0x16ec0318101128e 0x7040f4806512ca)))) (q (q (q (w 0x7c203808f04a6 0x6c00a8a0b0386 0x16e43ae8056803f 0x15e2c38a350166) (w 0x27f453a8c25128d 0x15c2dc812100c7 0x6c00a8a0b146a 0x16e40078a3480cb)) (q (w 0x3e00a8a0b0b5e 0x15c4a3803713f9 0x54505801b005e 0x16340ed8068806f) (w 0x17ec16f8947120a 0x3c01b807f95ce 0x54a043c0151416 0x12cc1f0867f0826))) (q (q (w 0x2f8c4828a2900da 0x1e7451a8ae705be 0x282c4f6800f010e 0x55c4824087802a) (w 0x54c52888791b3a 0x5450585bb13da 0x16340e880688123 0x28a45f181f1128e)) (q (w 0x25942dd80370122 0xde00a8a0b010e 0x2f740ab80d71209 0xf8433f815310ce) (w 0x24e00a8a0b13da 0x24c04fc1311451 0xdc3ce8a350143 0x282c04389650b76))))) (q (q (q (q (w 0x27744134037802a 0x28a4043c3e10cfe 0x12cc5e88109045a 0x8540d4890502ee) (w 0xdf4603831f00b2 0x15c4a389fd0246 0xdc02f801b005e 0x27b400a8a0b001e)) (q (w 0x24c5f18a28814f 0x24e00780a715ce 0x2941b48a6d034d 0x27450a831b06c6) (w 0x1cc03e8afb05e2 0x251c4fe89050246 0x28d401780570072 0x282c4f6801b13ae))) (q (q (w 0x24404f402f802a 0xdc0498965005e 0x16ec0078964805f 0x284007c0151416) (w 0xbe017879d146a 0xf404580651209 0x6c00a8a0b00ae 0x54505807f080e)) (q (w 0x18a01bc00f005e 0x282c51a805712d6 0xe6203801b002a 0x754034858d0175) (w 0x259401c8157120a 0xbc00a8a0b006e 0xcec4794037801e 0x26c45738bd105aa)))) (q (q (q (w 0xe601b879d146a 0x33fc07b8a871135 0x1e4170821502ca 0x3a0457d8ae91c7a) (w 0x1e5436986e715b6 0x12c40f786790f26 0x27f453a80091442 0x282c5b08a29080e)) (q (w 0x6c11d837f002a 0x251c2c682d30013 0xdc3ce8a350bea 0xe400a8a0b16c2) (w 0x3e5c1802f001e 0x28d40078c650ed1 0xbc20380370f3a 0x21437c8afa801f))) (q (q (w 0x7a017c1671cf6 0xe1c0af400f801e 0xde03b815e803f 0x5d407a872100a9) (w 0x57c03b808909ce 0x16344fe89470246 0xe600d85790b0e 0x27f44828089003d)) (q (w 0x251c2dc82a10242 0x70c5738109146a 0xdf418f8225043e 0x7e00a8a0b0036) (w 0x6dc002809b019d 0x39b40e583a304be 0x1f1c52a8a5114d2 0x21e42c588470cee))))))) (q (q (q (q (q (q (w 0x3ac5ac888310f6 0x7546ce81e7000e 0x17c04489050966 0x25ac4a3812302be) (w 0x28b44eb879d0eba 0x6c00689fd0b76 0x282c51483e116c2 0x1840e180a9002a)) (q (w 0x27b400f89650386 0x1c42002c01b001e 0x57c51a80f70f3a 0x6c01e803915ce) (w 0x20417a40078386 0x1ec07780670476 0x7040f4800712ca 0x101c04781c304a6))) (q (q (w 0x2d62002c01b000a 0x21a003c3e10cfe 0x2414514800d8966 0x42402c8215045a) (w 0xdf46038197063e 0x7e091815f00be 0x1de4122827f0589 0x277406488cf0fea)) (q (w 0xc7c2c28215012a 0xa1a01cc67f00be 0x381c0c4827d0046 0x7b401c836905ce) (w 0x201c3d488090042 0x384c36a86d7108e 0x863ae85b90cfe 0x29470380251209)))) (q (q (q (w 0xd8c1c981a706d2 0x845148a1505aa 0x7c4b28143028a 0x251c0918c2502be) (w 0x162c2c3858d13fa 0x28b44eb85790afa 0x1e742dc80b30292 0x3c00289ed146a)) (q (w 0x7e00a8a0b0036 0x9b2010c67f13b9 0x210c452827d066a 0x9d436e8a1509ba) (w 0xc7c10a80211452 0x27340bf8369095e 0x21fc7038da104be 0x1dec46788d714d2))) (q (q (w 0x16e43ce875d003e 0x28b44eb8a350166 0x1400a8a0b13da 0x28a4036800c803f) (w 0x1e5454e89050b5e 0xdfc0ab8727042a 0x27b400f8ae91c7a 0x3600280151416)) (q (w 0x7e2c3858d00c5 0x8600d854b005d 0x14445f681ad02a9 0x381c01089fd01fa) (w 0x23545288a691566 0x1d7400f877b119e 0x275c51a85b90f3a 0x6c00a8a0b145a))))) (q (q (q (q (w 0x860068407001e 0x39ec6fb854b026d 0x2a1406280190026 0xb7c5e882cd067a) (w 0x2b9c2f385fb1362 0x14540f680328027 0x1f8c52883030332 0x42c42f88550f72)) (q (w 0x242b084d71702 0x7540f888d3128e 0x11243738a2916c2 0x1e4c54e890517a2) (w 0xb8439382ef0f2a 0x50c574837f02ae 0x7c00989650b76 0x1400684070042))) (q (q (w 0x545058a2d001e 0x2f42002c5f50036 0xc7c1c982df007e 0xd4c05d400986fa) (w 0x45c0134005800a 0x48c6038036801b 0x1b42598006801f 0x594127800c800f)) (q (w 0x4e2a5808f04a6 0x27f200cc04702cd 0x285c00d81eb00ea 0x6a00fc9ed000a) (w 0x7c0028a1700e2 0x160028a17015a 0x247a00dc1511251 0xc48d401f82a2)))) (q (q (q (w 0x862a781108007 0xb2c47481d5000d 0x242a003c0b91242 0x91c002402382a2) (w 0x96191801513e2 0x164c0358a7b00dd 0xedc33b8353032a 0x14c501893b11f2)) (q (w 0x101c2ac8c370086 0x5240bd813b0386 0x13c400a80b9140a 0x146bd8025020e) (w 0x101c0da40258646 0x146bd8149002a 0x32a013c00502f6 0x4ec0108545186e))) (q (q (w 0x860138005002a 0xedc33b806b17a9 0x24fc47583e10c32 0x13ec360802d1282) (w 0x30dc02987530e42 0x2e43c0875d0086 0x15640e180251af6 0x5427881490276)) (q (w 0x9e002817b080e 0x186433b806b0895 0x268448384fb07c2 0x1c844e58a2b1446) (w 0x9c61b80530ea6 0x4ec0e184070ab2 0x52405c801502f6 0x9427880051af6)))))) (q (q (q (q (q (w 0x25da010c3230042 0x2a440da40259c6a 0x540028d7b0bea 0x142038021009a) (w 0xbbc5e88024804f 0x17ec00889090636 0x16e4002814f0e8e 0x54400a80210006)) (q (w 0x9601080050036 0x1e744b580071211 0x8c00a80030b72 0x940a880050042) (w 0x9c01080050036 0x1d4c280839a800f 0x8400287330022 0x1c010804d106a))) (q (q (w 0x16dc1564007800a 0x1c0bd401b8b62 0x151409d4007800a 0x1400a802103f2) (w 0x8400381f9015a 0x119c48c4023802a 0x7e401180050042 0x1e00a8021000e)) (q (w 0x16dc58a8bdd0061 0x2ecc42a885b0b62 0x7c1f08677174a 0x161c26b800b029e) (w 0x1461b801e8047 0x16e4011401f8042 0x53c00f86211766 0x840018587000a)))) (q (q (q (w 0x1200fc007002a 0xbfc537402380ba 0x1d4c390831d042a 0x247c1db86190cee) (w 0x9346bd89210046 0xc00384d70172 0x54010801f03f2 0x7c0fc80ad000a)) (q (w 0x140bd80150042 0x284400b8a048007 0x5c4f840058006 0x28aa003c00313e6) (w 0xc9c0014015932e 0x7c008823e803f 0x103c231877e8023 0x4200fc4af0b16))) (q (q (w 0x9dc008c003064a 0x28440388d468043 0x8e00880030042 0x7ac03880ab0411) (w 0x8c0108a1100b6 0x4433980f3132e 0x9607980108047 0x3e41a98cc713ed)) (q (w 0x8400a805b1282 0x9401180110006 0x5413b8a10802b 0x640b140158022) (w 0x7ac13340198022 0x5428980450042 0xa1200ac0110006 0x4a43bd40238112))))) (q (q (q (q (w 0x9e4678855004b 0x745538a550049 0x42012c5870006 0x774483402d80a2) (w 0x3c4b38d491b3a 0x234001801d0246 0x288a017c01103d6 0x2cd41678a370036)) (q (w 0x16341a98023003e 0x524005894903ca 0x294445f8a550022 0x231c5c988bd162a) (w 0xf84001801d0e9e 0xbc0108a2b13de 0x13c44e5803513de 0x1d3c463887f011a))) (q (q (w 0x440f58021043a 0x12200dc003003a 0xa7411d80770406 0x19cc6a38e870386) (w 0x4401080030036 0x6e0de80110026 0x87c1ef8c510435 0x15e42be8b1704ea)) (q (w 0x25040e182d10726 0x21fc4a581470106 0x22fc46382a714aa 0x81c3a781e106d2) (w 0x440a4800b003a 0x279c2dc80030eba 0x77447f401f8042 0x25041128121001a)))) (q (q (q (w 0x44010800f0fc2 0x8f41b480be8047 0x23fc6ce887914d2 0x44010801d0112) (w 0x20c0af85b90006 0x8c4af896b061a 0x5244f3801f0386 0x16e400180110042)) (q (w 0x252c05f8936803f 0x1d3c1b488bf14aa 0xd640e1801d040e 0x23d2011c003003e) (w 0x894090800d03ba 0x4400787e1126e 0x6ec05b80b4801b 0x162c2be87e714aa))) (q (q (w 0x82c13e88e711be 0x2fc1b482e7047a 0x3d447a816b03aa 0x1dc04484e705e2) (w 0x27a40a4800b003a 0x840118d450386 0x25544b589370246 0x7c1ac85b9001a)) (q (w 0x48c0af80110006 0x344aa896b126e 0xc008801f06b2 0x7ac04680130b72) (w 0x6c0018021043a 0xafc05f400d8022 0x367458488f906d2 0x24ec00789591a92))))))))) (q (q (q (q (q (w 0x231c52a887f1296 0x278433d874f117e 0x1e04001821d003a 0x3cc0108a050036) (w 0x62006c00d0022 0x36008800d0a96 0x9a007c22913fd 0xd4c38840138516)) (q (w 0x7a427989490033 0x87c04c81c10666 0x342404b82f70386 0x4046808f0ce6) (w 0x1d244ff8299001e 0x840068997003a 0x52a007c0110006 0x13c2058cdf0c3e))) (q (q (w 0x237c52089cd0432 0x4012886310f6 0x299c01583470b72 0x87400e801513ee) (w 0x1d7400680030042 0x2fc49c4015801e 0xda445f8a551296 0x87400e82070e9e)) (q (w 0xc0e1800d0042 0x2643db401b801e 0x87c00d867513ea 0x277c047825305ee) (w 0x441ac81c3001a 0x6e00a800f0006 0x135c00085870025 0xc00e85b90036)))) (q (q (q (w 0x600a800f0eba 0xe6c061837d19ed 0x289440881c30fe2 0xfa445e8a510322) (w 0x7433d83e10282 0x5400781490016 0x4046820d13f2 0x28c00680030022)) (q (w 0xc0088001011a 0xb4020893a8003 0x1d244f085570cf6 0xa40108a0513e2) (w 0x3e001800d0002 0x256449d83490011 0x2c0d5804115e6 0x440468a0d0292))) (q (q (w 0x62004c0030076 0x7a4199893b0216 0xbdc0e08099043e 0x19cc33a8a030386) (w 0xec007808f0012 0x265c00e80110052 0x281400689f10006 0x1da000c0210002)) (q (w 0x400880211042 0x844cb804a8013 0x8dc5df400b8022 0x3e0b38010801b) (w 0x388c03b815d01a5 0x844cb804b001e 0x22007c0010022 0x260088167011e))))) (q (q (w 0x70c0208b1b1279 0x14ec29f8007002e 0x3c28980110a6a 0x32003c0030002) (w 0x5c092400d8a6a 0xc005800d000a 0x428980210022 0x14ec0044005800e)) (w 0xc940088001000a 0x1590006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h62 h75 h80 h81 h91 h96 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z4124,Z924,Z924⟩,Z1813,(R Z2457 u44 44)⟩,⟨⟨Z180,Z3763,Z180,Z180⟩,(R u21 Z1081 21),(R u37 Z1960 37),Z2661⟩,⟨⟨Z472,Z3912,Z472,Z472⟩,Z1305,Z2152,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z668 u69 69),Z4011,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1587 96),(R u62 Z2335 62),Z3211⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨Z968,Z4145,Z968,Z968⟩,Z1849,Z2541⟩,⟨⟨(R Z270 u5 5),Z3816,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u120 Z2686 120)⟩,⟨⟨Z497,Z3933,Z497,Z497⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2201,(R u121 Z2934 121)⟩,⟨⟨(R Z720 u80 80),Z4037,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u37 (R u1 Z1666 1) 37),Z2370,(R u62 Z3276 62)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3658,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u28 Z1006 28),(R u37 Z1878 37),Z2590⟩,⟨⟨Z335,Z3860,Z335,Z335⟩,Z1194,Z2048,Z2753⟩,⟨⟨Z521,Z3954,Z521,Z521⟩,(R u85 Z1487 85),Z2259,(R u57 Z3002 57)⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4084,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,Z1735,Z2394,Z3380⟩⟩,⟨⟨⟨Z148,Z3716,Z148,Z148⟩,(R u21 Z1045 21),(R u37 Z1910 37),Z2627⟩,⟨⟨(R Z404 u80 80),Z3883,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1235,Z2086,(R u120 Z2837 120)⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z3975,(R (R Z613 u75 75) u80 80),(R (R Z613 u75 75) u80 80)⟩,(R u96 Z1538 96),Z2276,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4104,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1773,Z2425,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3545,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z928,Z4128,Z928,Z928⟩,Z1819,(R Z2461 u44 44)⟩,⟨⟨Z184,Z3776,Z184,Z184⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u120 Z2674 120)⟩,⟨⟨Z477,Z3918,Z477,Z477⟩,Z1334,Z2165,(R u57 Z2921 57)⟩,⟨⟨Z674,Z4021,Z674,Z674⟩,Z1595,Z2342,Z3234⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,Z4151,Z972,Z972⟩,Z1853,Z2554⟩,⟨⟨Z289,Z3822,Z289,Z289⟩,Z1154,Z2016,(R u120 Z2690 120)⟩,⟨⟨Z501,Z3939,Z501,Z501⟩,(R u28 Z1414 28),(R (R Z2220 u75 75) u123 123),(R u121 Z2942 121)⟩,⟨⟨Z724,Z4041,Z724,Z724⟩,(R u101 (R u65 Z1692 65) 101),(R Z2379 u126 126),Z3321⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1018,(R u101 Z1891 101),Z2594⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,(R u120 Z1215 120),(R u120 Z2053 120),(R Z2776 u56 56)⟩,⟨⟨Z565,Z3960,Z565,Z565⟩,Z1500,Z2263,Z3052⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z4088,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,Z1752,Z2401,Z3412⟩⟩,⟨⟨⟨Z158,Z3722,Z158,Z158⟩,(R u21 Z1052 21),(R u101 Z1932 101),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z411 1),Z3895,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2102 121),(R u120 Z2841 120)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3981,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1553,(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨⟨Z883,Z4108,Z883,Z883⟩,Z1785,Z2429,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3561,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z933 u81 81),Z4134,(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1840 u44 44),(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z188,Z3784,Z188,Z188⟩,(R u85 Z1108 85),Z1983,(R u120 Z2678 120)⟩,⟨⟨Z481,Z3923,Z481,Z481⟩,(R Z1338 u92 92),Z2169,(R u57 Z2925 57)⟩,⟨⟨Z693,Z4025,Z693,Z693⟩,(R u96 Z1634 96),Z2347,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z985 u81 81),Z4160,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1859,(R Z2565 u58 58)⟩,⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),Z2026,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z505,Z3944,Z505,Z505⟩,(R u21 Z1452 21),Z2251,(R u121 Z2974 121)⟩,⟨⟨Z736,Z4045,Z736,Z736⟩,Z1712,Z2383,Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u101 Z1896 101),Z2606⟩,⟨⟨Z377,Z3874,Z377,Z377⟩,(R u120 Z1221 120),(R u120 Z2057 120),(R Z2804 u126 126)⟩,⟨⟨(R u28 Z571 28),Z3967,(R u28 Z571 28),(R u28 Z571 28)⟩,(R u62 Z1518 62),Z2267,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z781,Z4092,Z781,Z781⟩,Z1757,Z2411,Z3422⟩⟩,⟨⟨⟨Z162,Z3739,Z162,Z162⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z440 65),Z3901,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2117,(R u120 Z2888 120)⟩,⟨⟨Z622,Z3993,Z622,Z622⟩,(R (R Z1576 u27 27) u32 32),(R u101 Z2316 101),(R u62 Z3162 62)⟩,⟨⟨Z899,Z4114,Z899,Z899⟩,Z1797,Z2433,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,Z4140,Z943,Z943⟩,(R Z1844 u44 44),(R u57 Z2490 57)⟩,⟨⟨Z258,Z3791,Z258,Z258⟩,(R u85 Z1112 85),(R u101 Z1995 101),Z2682⟩,⟨⟨Z491,Z3929,Z491,Z491⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2193 u44 44),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z697,Z4029,Z697,Z697⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2359,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z994 28),Z1867,Z2573⟩,⟨⟨(R Z323 u5 5),Z3840,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),Z2042,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z513,Z3950,Z513,Z513⟩,(R u85 Z1475 85),Z2255,(R u121 Z2981 121)⟩,⟨⟨Z747,Z4080,Z747,Z747⟩,Z1727,Z2388,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u92 92),(R u37 Z1906 37),Z2618⟩,⟨⟨Z386,Z3879,Z386,Z386⟩,(R u96 Z1225 96),(R u57 Z2070 57),Z2826⟩,⟨⟨(R u28 Z582 28),Z3971,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u96 Z1527 96),Z2271,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z790,Z4098,Z790,Z790⟩,Z1762,Z2418,Z3432⟩⟩,⟨⟨⟨Z176,Z3758,Z176,Z176⟩,(R u85 Z1073 85),(R u101 Z1941 101),Z2651⟩,⟨⟨Z463,Z3908,Z463,Z463⟩,Z1296,(R (R Z2140 u44 44) u58 58),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z648,Z4001,Z648,Z648⟩,(R u96 Z1583 96),Z2329,(R u62 (R Z3180 u58 58) 62)⟩,⟨⟨Z920,Z4118,Z920,Z920⟩,Z1801,Z2439,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,Z4125,Z925,Z925⟩,Z1814,(R Z2458 u44 44)⟩,⟨⟨Z181,Z3764,Z181,Z181⟩,(R u21 Z1085 21),(R u37 Z1961 37),Z2662⟩,⟨⟨Z473,Z3913,Z473,Z473⟩,(R Z1313 u58 58),Z2154,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4015,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1588 96),Z2336,Z3219⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3598,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z4147,Z969,Z969⟩,Z1850,Z2547⟩,⟨⟨Z284,Z3817,Z284,Z284⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z2687⟩,⟨⟨Z498,Z3934,Z498,Z498⟩,(R u28 Z1408 28),Z2207,(R u121 Z2939 121)⟩,⟨⟨(R Z721 u80 80),Z4038,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2373,Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u28 Z1007 28),(R u37 (R Z1888 u5 5) 37),Z2591⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,(R (R Z1204 u32 32) u56 56),(R u120 Z2049 120),(R u62 Z2770 62)⟩,⟨⟨Z525,Z3955,Z525,Z525⟩,(R u85 Z1488 85),Z2260,(R u57 Z3010 57)⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z4085,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,Z1749,Z2395,Z3388⟩⟩,⟨⟨⟨Z150,Z3718,Z150,Z150⟩,(R u21 Z1046 21),(R u37 Z1911 37),Z2630⟩,⟨⟨(R Z405 u80 80),Z3884,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1242 57),(R u121 Z2093 121),(R u120 Z2838 120)⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z3976,(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,(R u96 Z1540 96),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4105,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1774,Z2426,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z929,Z4130,Z929,Z929⟩,Z1824,Z2462⟩,⟨⟨Z185,Z3778,Z185,Z185⟩,(R u85 Z1105 85),(R u37 Z1971 37),Z2675⟩,⟨⟨Z478,Z3919,Z478,Z478⟩,(R Z1335 u92 92),Z2166,(R u57 Z2922 57)⟩,⟨⟨Z677,Z4022,Z677,Z677⟩,(R u91 Z1596 91),(R u62 Z2343 62),Z3235⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3611,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),Z4153,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1854,Z2560⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,(R u85 Z1156 85),Z2018,(R u120 Z2691 120)⟩,⟨⟨Z502,Z3940,Z502,Z502⟩,(R (R u28 (R Z1416 u27 27) 28) u32 32),(R (R Z2221 u75 75) u123 123),(R u121 Z2943 121)⟩,⟨⟨Z727,Z4042,Z727,Z727⟩,(R u101 (R u65 Z1698 65) 101),(R Z2380 u126 126),Z3322⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,(R u101 Z1892 101),Z2600⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,(R u96 Z1216 96),(R u120 Z2054 120),(R u120 Z2791 120)⟩,⟨⟨Z566,Z3961,Z566,Z566⟩,Z1506,Z2264,(R u28 Z3061 28)⟩,⟨⟨(R Z776 u75 75),Z4089,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1753,Z2402,Z3415⟩⟩,⟨⟨⟨Z159,Z3724,Z159,Z159⟩,(R u21 Z1057 21),(R u101 Z1933 101),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z414 1),Z3896,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1268 121),(R u121 Z2106 121),Z2849⟩,⟨⟨Z618,Z3983,Z618,Z618⟩,Z1569,(R u101 Z2310 101),(R u121 Z3150 121)⟩,⟨⟨Z896,Z4109,Z896,Z896⟩,Z1787,Z2430,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),Z4135,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1841,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨Z189,Z3786,Z189,Z189⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u120 Z2679 120)⟩,⟨⟨Z486,Z3926,Z486,Z486⟩,Z1339,Z2170,(R u57 Z2926 57)⟩,⟨⟨Z694,Z4026,Z694,Z694⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u62 Z2348 62),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z4161,Z989,Z989⟩,Z1862,(R Z2566 u58 58)⟩,⟨⟨Z305,Z3833,Z305,Z305⟩,(R u85 Z1167 85),Z2029,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z506,Z3947,Z506,Z506⟩,(R u21 Z1458 21),Z2252,(R u121 Z2975 121)⟩,⟨⟨Z737,Z4047,Z737,Z737⟩,Z1723,Z2385,Z3331⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1031,(R u101 Z1898 101),Z2613⟩,⟨⟨Z378,Z3875,Z378,Z378⟩,(R u96 Z1222 96),Z2059,Z2806⟩,⟨⟨(R u28 Z573 28),Z3968,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u62 Z1519 62),Z2268,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨Z784,Z4093,Z784,Z784⟩,Z1758,Z2413,Z3424⟩⟩,⟨⟨⟨Z172,Z3742,Z172,Z172⟩,(R u85 Z1064 85),(R u101 Z1938 101),Z2647⟩,⟨⟨(R u65 Z441 65),Z3905,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,Z2135,(R u120 Z2892 120)⟩,⟨⟨(R Z644 u5 5),Z3995,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1578 u27 27) u32 32),(R u101 Z2317 101),(R u62 Z3166 62)⟩,⟨⟨Z901,Z4115,Z901,Z901⟩,Z1798,Z2434,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z946,Z4141,Z946,Z946⟩,Z1846,Z2511⟩,⟨⟨Z259,Z3792,Z259,Z259⟩,Z1128,(R u101 Z1996 101),Z2683⟩,⟨⟨Z492,Z3930,Z492,Z492⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R Z2194 u44 44),(R u121 Z2931 121)⟩,⟨⟨Z714,Z4031,Z714,Z714⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2362,(R u62 Z3265 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z997 28),Z1868,Z2583⟩,⟨⟨Z331,Z3854,Z331,Z331⟩,(R u85 Z1171 85),(R u120 Z2043 120),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z516,Z3951,Z516,Z516⟩,(R u85 Z1478 85),Z2256,(R u121 Z2982 121)⟩,⟨⟨Z748,Z4081,Z748,Z748⟩,Z1728,Z2389,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1039 u92 92),(R u37 Z1907 37),Z2619⟩,⟨⟨(R Z400 u80 80),Z3880,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u120 (R u96 Z1226 96) 120),(R u57 Z2074 57),(R Z2827 u56 56)⟩,⟨⟨(R Z587 u44 44),Z3972,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u96 Z1529 96),Z2272,Z3105⟩,⟨⟨Z792,Z4101,Z792,Z792⟩,Z1763,Z2420,Z3433⟩⟩,⟨⟨⟨Z177,Z3759,Z177,Z177⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1957,Z2655⟩,⟨⟨Z466,Z3909,Z466,Z466⟩,(R u28 Z1299 28),(R (R Z2141 u44 44) u58 58),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z651,Z4003,Z651,Z651⟩,(R u96 (R u91 Z1584 91) 96),Z2330,(R u62 (R Z3181 u58 58) 62)⟩,⟨⟨Z921,Z4119,Z921,Z921⟩,Z1808,Z2443,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,Z4126,Z926,Z926⟩,Z1817,Z2459⟩,⟨⟨Z182,Z3773,Z182,Z182⟩,(R u21 Z1086 21),(R u37 Z1962 37),Z2663⟩,⟨⟨Z474,Z3915,Z474,Z474⟩,Z1331,Z2161,(R u57 Z2919 57)⟩,⟨⟨(R Z670 u69 69),Z4017,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1589 96),Z2340,Z3232⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3604,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z4148,(R u91 Z970 91),(R u91 Z970 91)⟩,Z1851,Z2548⟩,⟨⟨Z287,Z3820,Z287,Z287⟩,(R u21 Z1142 21),Z2009,Z2688⟩,⟨⟨Z499,Z3935,Z499,Z499⟩,(R u28 Z1409 28),(R Z2217 u123 123),(R u121 Z2940 121)⟩,⟨⟨Z722,Z4039,Z722,Z722⟩,(R u37 (R u1 Z1677 1) 37),(R Z2376 u126 126),Z3318⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1012,(R u101 Z1889 101),Z2592⟩,⟨⟨(R Z349 u69 69),Z3862,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1206 u32 32) u56 56),(R u120 Z2051 120),(R u62 Z2771 62)⟩,⟨⟨Z530,Z3956,Z530,Z530⟩,(R u85 Z1490 85),Z2261,(R u57 Z3011 57)⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4086,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,Z1750,Z2398,Z3394⟩⟩,⟨⟨⟨Z152,Z3719,Z152,Z152⟩,(R u21 Z1048 21),(R u37 Z1913 37),Z2636⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,(R u57 Z1245 57),(R u121 Z2096 121),(R u120 Z2839 120)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z3978,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1543,Z2299,(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4106,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1775,Z2427,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3559,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z930 u81 81),Z4132,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1830,Z2466⟩,⟨⟨Z186,Z3780,Z186,Z186⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2676⟩,⟨⟨Z479,Z3920,Z479,Z479⟩,(R Z1336 u92 92),Z2167,(R u57 Z2923 57)⟩,⟨⟨Z683,Z4023,Z683,Z683⟩,(R u91 Z1597 91),(R u62 Z2345 62),Z3236⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3612,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z4156,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1855,(R Z2562 u58 58)⟩,⟨⟨Z293,Z3824,Z293,Z293⟩,(R u85 Z1157 85),Z2020,(R u120 Z2692 120)⟩,⟨⟨Z503,Z3941,Z503,Z503⟩,Z1447,(R (R Z2222 u75 75) u123 123),(R u121 Z2944 121)⟩,⟨⟨Z730,Z4043,Z730,Z730⟩,(R u101 (R u65 Z1703 65) 101),(R Z2381 u126 126),Z3325⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1022,(R u101 Z1894 101),Z2601⟩,⟨⟨Z374,Z3868,Z374,Z374⟩,(R u120 (R u96 Z1217 96) 120),Z2055,(R u120 Z2792 120)⟩,⟨⟨(R u28 Z568 28),Z3963,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u62 Z1507 62),Z2265,(R u28 Z3070 28)⟩,⟨⟨Z778,Z4090,Z778,Z778⟩,Z1754,Z2408,Z3417⟩⟩,⟨⟨⟨Z160,Z3735,Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z417 1),Z3897,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),(R u121 Z2109 121),Z2850⟩,⟨⟨Z619,Z3989,Z619,Z619⟩,Z1573,(R u101 Z2311 101),(R Z3155 u126 126)⟩,⟨⟨Z897,Z4111,Z897,Z897⟩,Z1788,Z2431,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4136,Z936,Z936⟩,(R Z1842 u44 44),(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z190,Z3787,Z190,Z190⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R u120 Z2680 120)⟩,⟨⟨Z488,Z3927,Z488,Z488⟩,(R Z1340 u92 92),(R Z2191 u44 44),(R u57 Z2927 57)⟩,⟨⟨Z695,Z4027,Z695,Z695⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2351,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z991 28),Z4166,(R u28 Z991 28),(R u28 Z991 28)⟩,Z1865,(R Z2567 u58 58)⟩,⟨⟨Z308,Z3835,Z308,Z308⟩,(R u85 Z1168 85),(R Z2034 u56 56),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z507,Z3948,Z507,Z507⟩,(R u21 Z1461 21),Z2253,(R u121 Z2976 121)⟩,⟨⟨Z738,Z4049,Z738,Z738⟩,Z1724,Z2386,Z3333⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1034,(R u101 Z1901 101),Z2615⟩,⟨⟨Z379,Z3876,Z379,Z379⟩,(R u120 (R u96 Z1223 96) 120),Z2064,Z2823⟩,⟨⟨(R u28 Z577 28),Z3969,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u62 Z1520 62),Z2269,(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨Z786,Z4094,Z786,Z786⟩,Z1760,Z2414,Z3427⟩⟩,⟨⟨⟨Z173,Z3752,Z173,Z173⟩,(R u85 Z1066 85),(R u101 Z1939 101),Z2649⟩,⟨⟨(R Z455 u75 75),Z3906,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u28 Z1290 28),(R (R Z2138 u44 44) u58 58),(R u120 Z2895 120)⟩,⟨⟨Z645,Z3997,Z645,Z645⟩,(R u96 (R u91 Z1580 91) 96),(R u101 Z2322 101),(R u62 Z3167 62)⟩,⟨⟨Z903,Z4116,Z903,Z903⟩,Z1799,Z2435,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u27 27),Z4142,(R Z957 u27 27),(R Z957 u27 27)⟩,Z1847,(R u121 Z2516 121)⟩,⟨⟨Z261,Z3810,Z261,Z261⟩,Z1129,(R u101 Z1997 101),(R u120 Z2684 120)⟩,⟨⟨Z495,Z3931,Z495,Z495⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R Z2195 u44 44),(R u121 Z2932 121)⟩,⟨⟨(R Z718 u80 80),Z4033,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2366,(R u62 Z3267 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1000 28),Z1869,Z2588⟩,⟨⟨Z332,Z3858,Z332,Z332⟩,Z1182,(R u120 Z2045 120),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z517,Z3952,Z517,Z517⟩,(R u85 Z1481 85),Z2257,(R u57 Z3000 57)⟩,⟨⟨Z749,Z4082,Z749,Z749⟩,Z1729,Z2390,Z3355⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1040 u92 92),(R u37 Z1908 37),Z2620⟩,⟨⟨(R Z401 u80 80),Z3881,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u120 Z1227 120),(R u57 Z2076 57),(R Z2829 u56 56)⟩,⟨⟨Z606,Z3973,Z606,Z606⟩,Z1532,Z2274,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z795,Z4102,Z795,Z795⟩,Z1765,Z2421,Z3439⟩⟩,⟨⟨⟨Z178,Z3760,Z178,Z178⟩,Z1076,Z1958,Z2656⟩,⟨⟨Z469,Z3910,Z469,Z469⟩,(R u28 Z1300 28),(R Z2142 u58 58),(R u120 Z2908 120)⟩,⟨⟨Z656,Z4005,Z656,Z656⟩,(R u96 (R u91 Z1585 91) 96),(R u62 Z2332 62),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z922,Z4121,Z922,Z922⟩,Z1809,Z2444,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,Z4127,Z927,Z927⟩,Z1818,(R Z2460 u44 44)⟩,⟨⟨Z183,Z3775,Z183,Z183⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2667⟩,⟨⟨Z475,Z3917,Z475,Z475⟩,Z1333,Z2164,(R u57 Z2920 57)⟩,⟨⟨Z671,Z4020,Z671,Z671⟩,(R u91 Z1592 91),(R u62 Z2341 62),Z3233⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z4149,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1852,Z2553⟩,⟨⟨Z288,Z3821,Z288,Z288⟩,(R u21 Z1144 21),Z2011,Z2689⟩,⟨⟨Z500,Z3937,Z500,Z500⟩,(R u28 Z1410 28),(R (R Z2219 u75 75) u123 123),(R u121 Z2941 121)⟩,⟨⟨(R Z723 u80 80),Z4040,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2378 u126 126),Z3319⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1016,(R u101 Z1890 101),Z2593⟩,⟨⟨(R Z352 u69 69),Z3863,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1213 96),Z2052,(R u62 Z2773 62)⟩,⟨⟨(R Z533 u27 27),Z3958,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u85 Z1493 85),Z2262,(R u57 Z3013 57)⟩,⟨⟨(R Z774 u80 80),Z4087,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1751,Z2399,Z3399⟩⟩,⟨⟨⟨Z156,Z3721,Z156,Z156⟩,(R u21 Z1050 21),(R u37 Z1915 37),Z2639⟩,⟨⟨(R u1 Z408 1),Z3886,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1256 u27 27),(R u121 Z2100 121),(R u120 Z2840 120)⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z3980,(R (R (R Z616 u75 75) u80 80) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,(R Z1551 u126 126),(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4107,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1782,Z2428,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3560,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z932 u81 81),Z4133,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1839 u44 44),Z2472⟩,⟨⟨Z187,Z3782,Z187,Z187⟩,(R u85 Z1107 85),(R u37 Z1974 37),Z2677⟩,⟨⟨Z480,Z3922,Z480,Z480⟩,(R Z1337 u92 92),Z2168,(R u57 Z2924 57)⟩,⟨⟨Z688,Z4024,Z688,Z688⟩,(R u91 Z1598 91),(R u62 Z2346 62),Z3237⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z982 91),Z4157,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1857,(R Z2563 u58 58)⟩,⟨⟨(R Z296 u69 69),Z3825,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),Z2022,Z2693⟩,⟨⟨Z504,Z3943,Z504,Z504⟩,(R u21 Z1449 21),Z2250,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z735,Z4044,Z735,Z735⟩,(R u101 (R u65 Z1704 65) 101),Z2382,Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R u101 Z1895 101),Z2604⟩,⟨⟨Z375,Z3873,Z375,Z375⟩,(R u96 Z1219 96),(R u120 Z2056 120),(R u120 Z2795 120)⟩,⟨⟨Z570,Z3964,Z570,Z570⟩,(R u62 Z1510 62),Z2266,(R (R Z3073 u44 44) u58 58)⟩,⟨⟨Z779,Z4091,Z779,Z779⟩,Z1755,Z2409,Z3420⟩⟩,⟨⟨⟨Z161,Z3737,Z161,Z161⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z437 65),Z3900,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2112,Z2858⟩,⟨⟨Z621,Z3990,Z621,Z621⟩,(R (R Z1574 u27 27) u32 32),(R u101 Z2313 101),(R u62 Z3160 62)⟩,⟨⟨Z898,Z4113,Z898,Z898⟩,Z1796,Z2432,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z4138,Z942,Z942⟩,(R Z1843 u44 44),(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z191,Z3789,Z191,Z191⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2681⟩,⟨⟨Z489,Z3928,Z489,Z489⟩,(R u91 Z1378 91),(R Z2192 u44 44),(R u57 Z2928 57)⟩,⟨⟨Z696,Z4028,Z696,Z696⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2356,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,Z992,Z1866,Z2571⟩,⟨⟨Z309,Z3837,Z309,Z309⟩,(R u85 Z1169 85),(R Z2035 u56 56),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z510,Z3949,Z510,Z510⟩,Z1470,Z2254,(R u121 Z2980 121)⟩,⟨⟨Z741,Z4079,Z741,Z741⟩,Z1726,Z2387,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),Z2616⟩,⟨⟨Z383,Z3878,Z383,Z383⟩,(R u120 Z1224 120),(R u57 Z2067 57),Z2824⟩,⟨⟨(R u28 Z579 28),Z3970,(R u28 Z579 28),(R u28 Z579 28)⟩,(R Z1521 u32 32),Z2270,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z788,Z4097,Z788,Z788⟩,Z1761,Z2415,Z3430⟩⟩,⟨⟨⟨Z175,Z3756,Z175,Z175⟩,(R u85 Z1068 85),(R u101 Z1940 101),Z2650⟩,⟨⟨Z459,Z3907,Z459,Z459⟩,Z1294,(R Z2139 u44 44),(R u120 Z2901 120)⟩,⟨⟨Z647,Z3999,Z647,Z647⟩,(R u96 Z1582 96),Z2325,(R u62 (R Z3179 u58 58) 62)⟩,⟨⟨Z904,Z4117,Z904,Z904⟩,Z1800,Z2437,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3589,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u91 Z967 91),Z4143,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1848,(R Z2537 u81 81)⟩,⟨⟨Z262,Z3814,Z262,Z262⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R u120 Z2685 120)⟩,⟨⟨Z496,Z3932,Z496,Z496⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2198,(R u121 Z2933 121)⟩,⟨⟨(R Z719 u80 80),Z4036,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1659,Z2368,Z3270⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,(R u28 Z1003 28),Z1870,Z2589⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,Z1188,(R u120 Z2047 120),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z519,Z3953,Z519,Z519⟩,(R u85 Z1482 85),Z2258,(R u57 Z3001 57)⟩,⟨⟨Z765,Z4083,Z765,Z765⟩,Z1732,Z2392,Z3372⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,(R Z1041 u92 92),(R u37 Z1909 37),Z2624⟩,⟨⟨(R Z403 u80 80),Z3882,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u120 (R u96 Z1228 96) 120),(R u57 Z2080 57),(R Z2830 u56 56)⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z3974,(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,(R u96 Z1537 96),Z2275,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R Z798 u32 32),Z4103,(R Z798 u32 32),(R Z798 u32 32)⟩,Z1770,Z2424,Z3449⟩⟩,⟨⟨⟨Z179,Z3762,Z179,Z179⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z2657⟩,⟨⟨Z471,Z3911,Z471,Z471⟩,(R u28 Z1302 28),(R (R Z2143 u44 44) u58 58),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z657,Z4006,Z657,Z657⟩,(R u96 (R u91 Z1586 91) 96),Z2333,(R u62 (R Z3184 u58 58) 62)⟩,⟨⟨Z923,Z4123,Z923,Z923⟩,Z1811,(R Z2456 u44 44),Z3519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
