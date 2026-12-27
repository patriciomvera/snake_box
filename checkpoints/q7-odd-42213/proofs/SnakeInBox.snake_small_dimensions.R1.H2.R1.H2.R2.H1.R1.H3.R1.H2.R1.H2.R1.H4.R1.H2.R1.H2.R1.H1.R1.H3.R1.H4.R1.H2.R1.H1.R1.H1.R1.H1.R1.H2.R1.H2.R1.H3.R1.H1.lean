import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2695529 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1417261) (lf 188022797295638) (lf 3244303)) (node (lf 927837190414786694) (lf 12550824083) (lf 15101304993) (lf 3539287)) (node (lf 6715326495144419672198) (lf 1564735) (lf 1941613) (lf 117658213859356)) (node (lf 123708011454609) (lf 1477237857080344584) (lf 991285) (lf 123708011454609))) (node (node (lf 11074183301) (lf 4228259887) (lf 16644751512) (lf 3375401)) (node (lf 10403111059) (lf 1396149973036613654) (lf 1612349146718330950) (lf 3506535)) (node (lf 50029859676187) (lf 106115691372703) (lf 1135039063399170220) (lf 105564391079976)) (node (lf 810742502202318980) (lf 14027432077) (lf 16846119099) (lf 810742502202318980))) (node (node (lf 13356032135) (lf 26941189333009) (lf 139103322218701) (lf 3473719)) (node (lf 99516071190661) (lf 16845889723) (lf 9076870067985174806694) (lf 3449251)) (node (lf 8117414157133615939724) (lf 141300197744829) (lf 131407076245678) (lf 1572928)) (node (lf 100616656707719) (lf 14966989007) (lf 25636356158) (lf 100616656707719))) (node (node (lf 92919001325701) (lf 132503030849681) (lf 123710025162911) (lf 3375433)) (node (lf 84023517546408279781031942) (lf 106115557187741) (lf 8121098345) (lf 100065222246416)) (node (lf 8191210140077751713934) (lf 15302492357) (lf 9445818464107209818288) (lf 131955757547606)) (node (lf 10920940892388331929608) (lf 7583965201) (lf 3162371) (lf 10920940892388331929608)))) (node (node (node (lf 9798992004) (lf 7315365933) (lf 14430134471) (lf 3408153)) (node (lf 97316510998665) (lf 1387141674136010772) (lf 15504023779) (lf 3318163)) (node (lf 1261021641035644936) (lf 35738356211743) (lf 13429788193594314162220) (lf 100066161770526)) (node (lf 55528894308389) (lf 1695949) (lf 16712130791) (lf 55528894308389))) (node (node (lf 2617319431) (lf 12819243183) (lf 14832853147) (lf 3522857)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 1612349146650951718) (lf 3211631)) (node (lf 120407194837147) (lf 864796144299327662) (lf 62129856897071) (lf 105565196386356)) (node (lf 30239724216359) (lf 15906611405) (lf 139105067180253) (lf 30239724216359))) (node (node (lf 1677795335) (lf 62125695672361) (lf 1826911) (lf 3350935)) (node (lf 17044108140563) (lf 1548349) (lf 7047274597) (lf 3187075)) (node (lf 10551960982613777399830) (lf 869299194305052832) (lf 111225344864161882050265136) (lf 131954281152576)) (node (lf 127005875364007) (lf 13893165199) (lf 141304224751809) (lf 127005875364007))) (node (node (lf 86321394720901) (lf 106114751766673) (lf 1008928926708908190) (lf 3490121)) (node (lf 100615985504407) (lf 139100906021021) (lf 132506789404901) (lf 126453501706256)) (node (lf 88521357598865) (lf 6912860231) (lf 2023651) (lf 126458870415456)) (node (lf 792726454291169416) (lf 132505178595473) (lf 3227907) (lf 792726454291169416)))) (node (node (node (lf 4630683653) (lf 12684992677) (lf 14430036119) (lf 3522841)) (node (lf 7674638247921714299016) (lf 99517749035156) (lf 130307497681061) (lf 3490145)) (node (lf 153933305790472) (lf 4228341815) (lf 132507057823917) (lf 123155906297886)) (node (lf 95119098552453) (lf 5436448837) (lf 16577781943) (lf 95119098552453))) (node (node (lf 4764917767) (lf 11745419407) (lf 53332555816989) (lf 3260715)) (node (lf 15944596496389) (lf 1107989974220062870) (lf 131407143526567) (lf 3441009)) (node (lf 981886983952621714) (lf 860289795624386718) (lf 7449927727) (lf 1490998)) (node (lf 56627600613383) (lf 5436465223) (lf 1153060609606910172) (lf 56627600613383))) (node (node (lf 1677860873) (lf 62125695639569) (lf 53332690001951) (lf 3506497)) (node (lf 30238650343447) (lf 35738221977645) (lf 62129454243881) (lf 3383707)) (node (lf 122608365609119) (lf 1153027620231053472) (lf 141303419363565) (lf 1835104)) (node (lf 1035923583082487942) (lf 1712209) (lf 141303956250849) (lf 1035923583082487942))) (node (node (lf 9961593105863934074886) (lf 8855301943827497320616) (lf 1585320401457348688) (lf 3260747)) (node (lf 118209782161559) (lf 106115557073053) (lf 132506789404841) (lf 117657945423896)) (node (lf 123705863954577) (lf 12027736550504854511622) (lf 2056403) (lf 126459138850916)) (node (lf 1044931881915957384) (lf 1080987069898670284) (lf 3326211) (lf 1044931881915957384)))) (node (node (node (lf 11074084997) (lf 15906218125) (lf 16711868569) (lf 3178789)) (node (lf 1812127763) (lf 34638307581975) (lf 1062975421309026468) (lf 3539301)) (node (lf 10268893321) (lf 4228243487) (lf 139104127590573) (lf 136350046027806)) (node (lf 125905424130181) (lf 7315497029) (lf 17249018089) (lf 125905424130181))) (node (node (lf 11208351879) (lf 16040452239) (lf 12839492372788972978204) (lf 3391797)) (node (lf 99516071190675) (lf 12685107355) (lf 9076870068535266394278) (lf 3539313)) (node (lf 103914386137229) (lf 1441187619047702576) (lf 132507191861423) (lf 126456051843126)) (node (lf 10847144912193109417990) (lf 5302181903) (lf 1153060608667254972) (lf 10847144912193109417990))) (node (node (lf 92918464454791) (lf 97318524493969) (lf 6376054863) (lf 3227973)) (node (lf 47832447000599) (lf 68723839311917) (lf 7584161893) (lf 3539327)) (node (lf 8191075032088930599054) (lf 5167947781) (lf 141303419347121) (lf 2031736)) (node (lf 26940786647049) (lf 7583965261) (lf 1157563659344281824) (lf 26940786647049))) (node (node (lf 113810124972175) (lf 12550840499) (lf 193520556802128) (lf 3359063)) (node (lf 100615985488007) (lf 139100905971885) (lf 136904835899561) (lf 136349643374616)) (node (lf 123705863938193) (lf 127008023044231) (lf 1728691) (lf 138554572243056)) (node (lf 1433773) (lf 14698569875) (lf 3514795) (lf 1433773))))) (node (node (node (node (lf 1106053) (lf 3288703013) (lf 188022327394326) (lf 3277077)) (node (lf 927837191354310790) (lf 837769598330101906) (lf 17248821457) (lf 3178845)) (node (lf 7895918115861830975622) (lf 35738356244535) (lf 62129722662989) (lf 125354795368476)) (node (lf 1351717) (lf 1477237857751449608) (lf 1024101) (lf 1351717))) (node (node (lf 13221666949) (lf 3288719375) (lf 16644833432) (lf 3424553)) (node (lf 12013723795) (lf 105015642841255) (lf 1612349146718330918) (lf 3539303)) (node (lf 10404369013426366930962) (lf 106115691307167) (lf 1135037413527748780) (lf 1376296)) (node (lf 1026915284316102788) (lf 14832738501) (lf 138555311210682) (lf 1026915284316102788))) (node (node (lf 7305658333200028598407) (lf 62125695688745) (lf 139103322218653) (lf 3506487)) (node (lf 99516339626117) (lf 12550824091) (lf 1908841) (lf 3473785)) (node (lf 8117414155484147122316) (lf 141300197744817) (lf 1974385) (lf 117660629778496)) (node (lf 127005875314855) (lf 16040730831) (lf 210014103650366) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 106114751766697) (lf 123710025097375) (lf 3408201)) (node (lf 87421443301523) (lf 139101174472891) (lf 66528037642281) (lf 105562780467216)) (node (lf 88521357631633) (lf 13691822212) (lf 9445818464106941382832) (lf 136353804124246)) (node (lf 10920940892388331913224) (lf 62128917192721) (lf 3187075) (lf 10920940892388331913224)))) (node (node (node (lf 1089541) (lf 11879686309) (lf 14430134423) (lf 3424537)) (node (lf 97317584773257) (lf 99517816152213) (lf 1876069) (lf 3375457)) (node (lf 1261021641035644936) (lf 4362592311) (lf 13429788191944442740780) (lf 105563719991326)) (node (lf 55528088969221) (lf 1794253) (lf 16712130775) (lf 55528088969221))) (node (node (lf 4764803079) (lf 11879702671) (lf 9224371956933029675162) (lf 3162411)) (node (lf 1220629) (lf 1107989974220161190) (lf 131407277777063) (lf 3285391)) (node (lf 120407060603027) (lf 864796144299327646) (lf 7584211023) (lf 1474612)) (node (lf 56628003282983) (lf 14832738445) (lf 141304224653501) (lf 56628003282983))) (node (node (lf 22541666164741) (lf 62126769446957) (lf 53332690034775) (lf 3375425)) (node (lf 30238247673875) (lf 35738222026805) (lf 57731273498665) (lf 3219847)) (node (lf 10551960982613777399822) (lf 1153027620231151792) (lf 13577312605488510795824) (lf 136352327729216)) (node (lf 127005338427527) (lf 16040845519) (lf 141304224686305) (lf 127005338427527))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 1843297) (lf 3539273)) (node (lf 118208171548823) (lf 106115557138605) (lf 136904835916005) (lf 98966247473176)) (node (lf 106113677910169) (lf 6912925767) (lf 2023635) (lf 131956428636256)) (node (lf 1044931881915957412) (lf 132506252353741) (lf 3252619) (lf 1044931881915957412)))) (node (node (node (lf 4630814725) (lf 11611185293) (lf 9076798001593970114710) (lf 3326235)) (node (lf 7674638256168252850316) (lf 846776247694688404) (lf 1062977070778040516) (lf 3514795)) (node (lf 153933305774088) (lf 4228341791) (lf 139104396091597) (lf 125354929586206)) (node (lf 125905692598437) (lf 6241787981) (lf 16577650871) (lf 125905692598437))) (node (node (lf 10134560903) (lf 16040452263) (lf 68725987057741) (lf 3309867)) (node (lf 29139004497941) (lf 9076653868811560468630) (lf 127008828350631) (lf 3457393)) (node (lf 1286173) (lf 1581121) (lf 13503521126143398363182) (lf 117659958689846)) (node (lf 56628540203047) (lf 7449747535) (lf 1153060609606910140) (lf 56628540203047))) (node (node (lf 2751602697) (lf 62126769446929) (lf 6510338127) (lf 3522881)) (node (lf 47830836387863) (lf 35738221977629) (lf 8121032807) (lf 3441023)) (node (lf 105014032031895) (lf 1153027620096835744) (lf 132507192107185) (lf 1867876)) (node (lf 1035927981531652230) (lf 6510223439) (lf 141303956250817) (lf 1035927981531652230))) (node (node (lf 87420906365063) (lf 8855234388183685070992) (lf 193520556818524) (lf 3293515)) (node (lf 100615985488019) (lf 139101174472877) (lf 136904835915945) (lf 125354526933016)) (node (lf 123708011454623) (lf 127008023109831) (lf 2056371) (lf 131956697071716)) (node (lf 1044931881915941000) (lf 1080978823360118928) (lf 3350935) (lf 1044931881915941000)))) (node (node (node (lf 13221568645) (lf 8707709976289488437388) (lf 16711950489) (lf 3326245)) (node (lf 10134659219) (lf 170428463505446) (lf 1062977070777794724) (lf 3359079)) (node (lf 10805780629) (lf 106115691405495) (lf 130307497500845) (lf 138549069316126)) (node (lf 99517413499013) (lf 7315628109) (lf 140754200477928) (lf 99517413499013))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 139103322218715) (lf 3522869)) (node (lf 99516339626131) (lf 16845873339) (lf 8781695141208057757862) (lf 3252619)) (node (lf 6936696433977169445004) (lf 175926223028272) (lf 131407143362735) (lf 131953610063926)) (node (lf 100617059377319) (lf 7449862223) (lf 7449862207) (lf 100617059377319))) (node (node (lf 92919001325703) (lf 132503030849705) (lf 6376054815) (lf 3293509)) (node (lf 47830836371475) (lf 68723839311901) (lf 62129454227497) (lf 83572547584016)) (node (lf 8191210140627843104918) (lf 6778560517) (lf 9445818464107210014928) (lf 2064508)) (node (lf 10920940892388331929636) (lf 62128917192781) (lf 1157563659344281792) (lf 10920940892388331929636))) (node (node (lf 96217938911367) (lf 12148170899) (lf 15101321425) (lf 3424599)) (node (lf 118208171532423) (lf 139100905971869) (lf 136905372803241) (lf 100066027552796)) (node (lf 123708011454621) (lf 117661570228358) (lf 1126035161941164210) (lf 138555109113976)) (node (lf 1532077) (lf 119861130453138) (lf 3547567) (lf 1532077))))) (node (node (node (node (lf 1204357) (lf 4094042157) (lf 1540282755446259734) (lf 3277079)) (node (lf 1187857) (lf 1482805) (lf 17248821409) (lf 3277149)) (node (lf 1253401) (lf 4362592315) (lf 68727060930637) (lf 131951865233436)) (node (lf 29140078370853) (lf 1477237857751433224) (lf 1024053) (lf 29140078370853))) (node (node (lf 13221798021) (lf 7449485359) (lf 1794139) (lf 3457321)) (node (lf 14161207443) (lf 100617327796375) (lf 1612345848116068390) (lf 3309933)) (node (lf 87421711769747) (lf 105015911309471) (lf 1957999) (lf 117659019165736)) (node (lf 1026919682631049348) (lf 15906480325) (lf 2072701) (lf 1026919682631049348))) (node (node (lf 1122313) (lf 62126769446959) (lf 139103053652125) (lf 3522871)) (node (lf 702645114753925252) (lf 16845856923) (lf 62129454243941) (lf 3506553)) (node (lf 8117414157133615890572) (lf 141300197744801) (lf 13577312605488510992464) (lf 123158187999296)) (node (lf 127004935774343) (lf 14966972615) (lf 141304224751857) (lf 127004935774343))) (node (node (lf 684626317392527492) (lf 97318390276241) (lf 122610245099679) (lf 3424585)) (node (lf 100615582834835) (lf 103916399665309) (lf 7584161833) (lf 1179664)) (node (lf 106113677910173) (lf 1630279) (lf 9445818463007429755056) (lf 138552827412566)) (node (lf 128104984289447) (lf 132506252353743) (lf 3195139) (lf 128104984289447)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 14967038151) (lf 3473689)) (node (lf 6493974569610265067656) (lf 103366241173668) (lf 59930162274341) (lf 3440993)) (node (lf 153933305790484) (lf 4362592303) (lf 139104396091621) (lf 1294366)) (node (lf 10773348927599370608644) (lf 1794255) (lf 16712130743) (lf 10773348927599370608644))) (node (node (lf 1543626759) (lf 16040468655) (lf 1810525) (lf 3195179)) (node (lf 15944596496403) (lf 1107989974220161174) (lf 128108608413863) (lf 3309935)) (node (lf 102815008776339) (lf 864796144299262110) (lf 7584210991) (lf 117659824472116)) (node (lf 30239321546759) (lf 15906480269) (lf 141304224522429) (lf 30239321546759))) (node (node (lf 1677795333) (lf 35737416572945) (lf 6510338139) (lf 3440961)) (node (lf 47830433718291) (lf 35738222026781) (lf 66528037642343) (lf 3416479)) (node (lf 10551960982613777367054) (lf 1153027620231151776) (lf 13577312605488242360368) (lf 138551351017536)) (node (lf 127005875298439) (lf 16040714383) (lf 141304224686273) (lf 127005875298439))) (node (node (lf 112710479126669) (lf 132504104607913) (lf 53332690051153) (lf 3162443)) (node (lf 100615582834823) (lf 106115557138589) (lf 128108608659625) (lf 105563317338136)) (node (lf 123705863954585) (lf 6912794631) (lf 2023603) (lf 136354475212896)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 3260675) (lf 8560081976655523119240)))) (node (node (node (lf 9463472261) (lf 15906218149) (lf 16711950551) (lf 3522845)) (node (lf 7674638256168252850312) (lf 103366241058964) (lf 1062977070778040484) (lf 3539297)) (node (lf 10268893333) (lf 4228309039) (lf 139104396091565) (lf 126454441230366)) (node (lf 99517145063557) (lf 7315529805) (lf 2039929) (lf 99517145063557))) (node (node (lf 11208302727) (lf 12819226767) (lf 53332555702301) (lf 3326251)) (node (lf 29138736029701) (lf 1531963) (lf 131407143297191) (lf 3482023)) (node (lf 51131384569877) (lf 1441187619047702576) (lf 132507192058063) (lf 123157516910646)) (node (lf 56628540137479) (lf 6375989319) (lf 1153060609606779068) (lf 56628540137479))) (node (node (lf 2751668233) (lf 91880723694654925561987088) (lf 6510338079) (lf 3547567)) (node (lf 30238247673863) (lf 68723839311925) (lf 66527500754985) (lf 3473791)) (node (lf 105014032031887) (lf 1613893) (lf 141303419363537) (lf 1884262)) (node (lf 1384489) (lf 7583965263) (lf 141303956119745) (lf 1384489))) (node (node (lf 96216999387271) (lf 8855301943827497320592) (lf 1585320401457348688) (lf 3342667)) (node (lf 118208171532435) (lf 139101174472861) (lf 136905372803301) (lf 126454038577176)) (node (lf 88521223381137) (lf 118211393151111) (lf 1859795) (lf 131956831289446)) (node (lf 385069) (lf 14698602707) (lf 3449251) (lf 385069)))) (node (node (node (lf 11074117765) (lf 1433647) (lf 16644833494) (lf 3211559)) (node (lf 10403094675) (lf 170428463505430) (lf 1892455) (lf 3424615)) (node (lf 720660063086346376) (lf 106115691405471) (lf 139104127393965) (lf 98967321215016)) (node (lf 125906229502117) (lf 14027432133) (lf 16980599003) (lf 125906229502117))) (node (node (lf 11208417415) (lf 1450033) (lf 123709890977949) (lf 3359031)) (node (lf 86321931657349) (lf 12819325107) (lf 9076843046387410583718) (lf 3375481)) (node (lf 8117288054694580748428) (lf 175926223011888) (lf 131957436235950) (lf 136351656640566)) (node (lf 96218610196615) (lf 100949364644900102929432590) (lf 25636487262) (lf 96218610196615))) (node (node (lf 84122371432581) (lf 106114751783057) (lf 123710025195679) (lf 3342661)) (node (lf 47830836371463) (lf 95509714816837451367415836) (lf 8121032805) (lf 85771570872336)) (node (lf 8191210140627843104910) (lf 1459221259950268420) (lf 9445818464107210014896) (lf 125358687682646)) (node (lf 89464347790445215167578120) (lf 7584096337) (lf 1157563658807279808) (lf 89464347790445215167578120))) (node (node (lf 113810124955783) (lf 12550856883) (lf 17248821471) (lf 3473751)) (node (lf 118209782210711) (lf 139100905906333) (lf 1117024664621465828) (lf 105563585773596)) (node (lf 106113677861009) (lf 126457663250566) (lf 1024121) (lf 106113677861009)) (node (lf 1532079) (lf 1761367) (lf 3383707) (lf 1532079))))) (node (node (node (node (lf 1204359) (lf 7315267629) (lf 14967038163) (lf 3375385)) (node (lf 114910844559503) (lf 33538661720085) (lf 9445746397716005126304) (lf 3293533)) (node (lf 13745439023113) (lf 35738356211759) (lf 68727060930605) (lf 136349911810076)) (node (lf 29139809902597) (lf 181425459019852) (lf 827445) (lf 29139809902597))) (node (node (lf 1105927) (lf 11879702695) (lf 6376104027) (lf 3506473)) (node (lf 12013756563) (lf 105015642742935) (lf 13208364209916567142438) (lf 3342701)) (node (lf 102815008792731) (lf 105015642808479) (lf 7584211047) (lf 125355600674856)) (node (lf 1368103) (lf 13758931085) (lf 141304224768237) (lf 1368103))) (node (node (lf 22541666164743) (lf 35737416605737) (lf 1008927827197264028) (lf 3277117)) (node (lf 1237015) (lf 9224227824150620029082) (lf 66527500755045) (lf 3539321)) (node (lf 1302559) (lf 141300197728417) (lf 13577312605488510992432) (lf 125357211287616)) (node (lf 100617059360903) (lf 16040714439) (lf 141304224751841) (lf 100617059360903))) (node (node (lf 9887797121270329483268) (lf 132503030833321) (lf 122609976598687) (lf 3457353)) (node (lf 87421443301511) (lf 139100906021045) (lf 8121032745) (lf 117657408552976)) (node (lf 123705863954589) (lf 5839118407) (lf 2056439) (lf 125359358771296)) (node (lf 97318121808009) (lf 123709085573265) (lf 3219847) (lf 97318121808009)))) (node (node (node (lf 2483200005) (lf 15906250925) (lf 16577716439) (lf 3490073)) (node (lf 7674566190327676371080) (lf 103366241173652) (lf 13134568226422339960868) (lf 3473761)) (node (lf 1261021641035644936) (lf 4362592287) (lf 132507057823949) (lf 117658348077086)) (node (lf 99517413531813) (lf 14631420108) (lf 16577781975) (lf 99517413531813))) (node (node (lf 2617434119) (lf 12819226791) (lf 68725987057755) (lf 3244331)) (node (lf 29138736029715) (lf 1107986125593821334) (lf 131407143526599) (lf 3375473)) (node (lf 981886983818403986) (lf 864796144030826654) (lf 7449927759) (lf 131953475846196)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 139104127525053) (lf 56628540153895))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 6510338135) (lf 3473729)) (node (lf 17044108140551) (lf 68723839311931) (lf 7584161895) (lf 3359103)) (node (lf 105014166282391) (lf 9445602264933595480224) (lf 13577312604388730732592) (lf 1753174)) (node (lf 819750800968704134) (lf 8781650092566125265038) (lf 141304224555201) (lf 819750800968704134))) (node (node (lf 918828892453707908) (lf 132503030800529) (lf 1585320401457348688) (lf 3244363)) (node (lf 118207768879239) (lf 139101174472885) (lf 136905372803303) (lf 1245208)) (node (lf 106113677910161) (lf 56630687883271) (lf 2056419) (lf 138553498501216)) (node (lf 1044928033423917192) (lf 132506252353681) (lf 3293443) (lf 1044928033423917192)))) (node (node (node (lf 10000343173) (lf 15906349229) (lf 15101255833) (lf 3522847)) (node (lf 1543675923) (lf 1499191) (lf 1044961022799544484) (lf 3391845)) (node (lf 10805780631) (lf 4228309023) (lf 139104127590605) (lf 131951999451166)) (node (lf 125906229469349) (lf 6241755205) (lf 25233924200) (lf 125906229469349))) (node (node (lf 13355786375) (lf 16040583343) (lf 68725987057693) (lf 3178801)) (node (lf 10182836931262867980292) (lf 12819341499) (lf 9076870068535266394310) (lf 3506545)) (node (lf 10478020865789331144716) (lf 175926223028284) (lf 132507192058031) (lf 125356540198966)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 1139548160517701820) (lf 10847144907794660253702))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 6376087639) (lf 3178821)) (node (lf 47830433718279) (lf 35738221912093) (lf 7047274537) (lf 3506559)) (node (lf 7010483411371519295630) (lf 6778626117) (lf 141303419363505) (lf 1966192)) (node (lf 26940786663461) (lf 6510223437) (lf 141303419248833) (lf 26940786663461))) (node (node (lf 96217938927759) (lf 12282405043) (lf 193520556818512) (lf 3359055)) (node (lf 118209782145171) (lf 103915996946589) (lf 132506789388457) (lf 131951596797976)) (node (lf 106113677893785) (lf 127007486173319) (lf 1859763) (lf 136354877866086)) (node (lf 163831125229612) (lf 14430134419) (lf 3482023) (lf 163831125229612)))) (node (node (node (lf 13221601413) (lf 3288719399) (lf 15034138776) (lf 3309863)) (node (lf 14161191059) (lf 170427993604118) (lf 61029808136231) (lf 3457383)) (node (lf 32437673631771) (lf 106115691372719) (lf 1080994217999302828) (lf 100066832859176)) (node (lf 125906229436549) (lf 15906513101) (lf 16980598971) (lf 125906229436549))) (node (node (lf 13355901063) (lf 35737416622121) (lf 139103053766813) (lf 3424567)) (node (lf 99516339658901) (lf 12819325083) (lf 9076870068535266164902) (lf 3424633)) (node (lf 8117414157133615939732) (lf 106115691421857) (lf 131957436039342) (lf 138550679928886)) (node (lf 127005338443943) (lf 14027448519) (lf 25636487230) (lf 127005338443943))) (node (node (lf 92918464454789) (lf 132504104607919) (lf 123710025162959) (lf 3227975)) (node (lf 47832447049751) (lf 106115557187765) (lf 7047258153) (lf 92368640737296)) (node (lf 8191210140627843072142) (lf 125907840311429) (lf 8892402629997261095088) (lf 126458199326806)) (node (lf 10920940888539839889416) (lf 6510223377) (lf 1157561459784024256) (lf 10920940888539839889416))) (node (node (lf 113811198828687) (lf 12282388627) (lf 17248821469) (lf 3490135)) (node (lf 118209782145159) (lf 9298023808194401632412) (lf 1117024664621449384) (lf 1277980)) (node (lf 123708011454617) (lf 1477237857751449668) (lf 991333) (lf 123708011454617)) (node (lf 12483674284) (lf 188022797295686) (lf 3293453) (lf 12483674284))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xac23bec36b07fd 0x1a32154c2a90ada 0xa52158c60b0d82 0x1dfe061819b05ee) (w 0xa523c0c2770559 0x17023c1c0c3032a 0xfc1e74785862e 0x8b4098846302be)) (q (w 0x1a5a3c3c1fd0452 0x19e420246978d9a 0x1e2608886070bfa 0xbb4147478b88a2) (w 0x1e3e36886788f1b 0x19f42fb869f0949 0x1e46368863c8bef 0x11543c247938c0e))) (q (q (w 0xe9c1d181428f2b 0x11c02580008287 0xc540d4829a8f2f 0x15b42bb84b88f33) (w 0x1e7606c810c8f37 0x4c23cfc5270b7d 0x1e8609e81450572 0x19ec2fa86d30b81)) (q (w 0x118c22e838e8f47 0x2e406080088f4b 0x1ea636886ce8f4f 0x116c3d5c7a30801) (w 0x1b3c2e147ad81be 0x14343a947af8bfa 0x1d123d8c7570eb6 0x1d323d9c5c90b8e)))) (q (q (q (w 0x1dbe3d9876f0baa 0x7fa3d9c5670b61 0x1a2a3dac31d0646 0x1ee636787b78da2) (w 0x1b3c2e047bb88ee 0x1efe32587bd8bfa 0x15323e0c68b08ed 0x1ad433e47c3899a)) (q (w 0x1edc33c467d8d3e 0x1a423dbc3ff0d3f 0x1f1e32887c58d26 0x1b5a3e4c33908ee) (w 0x1eec2e047cb8bf2 0x1f3e18585c08f9b 0xcea3e8c1c50085 0x1f4e36785fd0c96))) (q (q (w 0xa6c3eac7910c95 0x113c23a47d78676 0x1f6e2b6828e8fb3 0xcea3eec26303fd) (w 0x9b41a947df8616 0x1f8e31e829a8fc3 0x1aba3f2c3010675 0x10d41c347e78da2)) (q (w 0x14342dc47e98862 0x1fb63db84768fd7 0xe1c31986890ce5 0x9ec14747ef83ee) (w 0xee61dc83fe8fe3 0x16d23f9c2ef0b69 0x17cc31a47f58592 0x1fde33a863583ee))))) (q (q (q (q (w 0x7fa3fcc2fb0b69 0x2fc39547fb8b3e 0x170a3ffc6ff0ffb 0x82c0ff48018a4e) (w 0x1a443e587ce9007 0x111428985b88d23 0x70c2c884be900b 0x202617d828e900f)) (q (w 0x2022405c1bb0551 0x1f4c2e1480984ee 0x1f4e3e985c0901b 0x1afa407c26d03e5) (w 0x1a6a35fc64d0d82 0x15e4157469b8da2 0x1674215456b8ad6 0x204e21f838e9023))) (q (q (w 0x1b3a319c63303ed 0x4ac21547e78fce 0x63c0f9412b87f2 0x19e420043f984c6) (w 0x11dc40ac68b0bfa 0x20662c982ae902f 0xcda40bc44f102d 0xc2c19b47d58faa)) (q (w 0xc2c12787d69037 0x157a40ec5c50ec2 0x17f43f145238a46 0x207e18587d68fc7) (w 0x18f4410c30b0535 0x89c1a448238bfa 0x1f5414d4825845e 0x1b0432647d58616)))) (q (q (q (w 0xe9429048278c46 0x16862d0857a9053 0x1bca415c44f07fd 0x19fc1ff482d8b0e) (w 0x113c14d86430bf2 0x1b0433d45f98616 0xffc417c6d30cf7 0x20c6360866487ff)) (q (w 0x20d61c188338d1a 0x1b0431f483788ee 0xa6c41dc6d31073 0x14c36d483d8b82) (w 0x113c1b287ec8db7 0x1f061ee87c0907f 0x148241fc3dd107d 0x21062498497042a))) (q (q (w 0x1484107821503e5 0x211617c81fe9087 0x1ac4311c6c10c45 0x21161738844908f) (w 0xb042d14849851e 0x212e13f857b055a 0x107a426c2770521 0x2146235884f87fa)) (q (w 0x10aa429c7e30cc1 0x1252215c129087e 0x16ec23b48558a2e 0xba417e81fe90af) (w 0x204e222881285d3 0x2428e8023075d 0x49c04e838f03fe 0xba40a281410252)))))) (q (q (q (q (q (w 0x167409543af9026 0x1b4034838f0012 0x86a1d7c813075e 0x2740ff80090042) (w 0x16dc0a281410b3e 0xfc41cf83a1010e 0x20404182e9075e 0x1702040c8130462)) (q (w 0x11543e640838f72 0xafc1944087861e 0x17c21d7c15f02b2 0x156441445f18be6) (w 0x12540f98497041e 0x8440ff4559832e 0x1e04148828f064a 0x2ec00445f384ee))) (q (q (w 0x20a613e857a8f9b 0x17d436985330b7d 0x20f414d84530c7e 0x11ac19985dc8beb) (w 0x2166208815e8c7f 0x115436b87c508dd 0x11ac2ee446f8f2a 0x19fe349867e90b7)) (q (w 0x243f8c0bb0fe1 0x76a3c1c78310bb 0x217e26d81db8312 0x2022430c27d03fd) (w 0x16742bd48638186 0x219e2c4859a90cb 0xf7423b4869895a 0x1f1e3e3833690d7)))) (q (q (q (w 0x1edc239486d88e6 0x21be1ee84788f6f 0x1e2a3f6c3dd0fd9 0x1a4c334478b81a6) (w 0x7841c1862710e3 0x93c27283dd10e7 0x18462fd861090eb 0x161439548778226)) (q (w 0xd4417887b490f3 0x44243dc16506a6 0xf8c23b487d818e 0x17ac2f4800090ff) (w 0x8bc113834a9103 0x8bc113834e9107 0x221e02a8874910b 0x56a444c4df0701))) (q (q (w 0x13c088488b824e 0x113c22a870e911b 0x16861fa85a0911f 0x144428781ff071e) (w 0x222602a88889123 0x724449c8610559 0x22541518890912b 0x212a151c5110392)) (q (w 0x9400483630716 0xa8e1518493092a 0x15ea425c2770519 0x7fc44a827d0582) (w 0x17ec31448918392 0x19162fd86448c53 0x7fa44bc27b0011 0xc042df4899837e))))) (q (q (q (q (w 0xf7427283829137 0x18ea44fc055113b 0x67442545fb8bf6 0x1e0444883410c77) (w 0x22861d283629123 0x156424a84970036 0x20cc23c4559832e 0x18be31781f69147)) (q (w 0x1dca452c0550701 0x19bc1c348a789be 0x22a616f81fe8cdf 0x22ae17b82e503fd) (w 0xa541478195112d 0x1ace35a86b2915b 0x1b3430448af8d1e 0x93c42f46098c72))) (q (q (w 0x1b36010828e8c73 0x166a42fc211051d 0x17242cd48b18b8a 0x20604083ae9167) (w 0x1834333c6b50ccd 0x2060b18080916b 0x1f5a053c0a70505 0x1f5e0f9830b047a)) (q (w 0x1a2a45bc8b50225 0xcea45cc4771046 0x14436f48bb8c9a 0x22dc44e48bd80aa) (w 0x146424a489d80aa 0x230606882a0917f 0x230e15087930221 0x17862f185e10001)))) (q (q (q (w 0x2162151c5890545 0xc5c46045e382de 0xa3c01087cc90b3 0x1f3613b88ab1096) (w 0x1892460c46b083d 0x1ad630686258d6a 0x1f32462c3651055 0x35408847cd8392)) (q (w 0x17a43cb8001118f 0x4a41c745e98bd6 0x182e360860a8bd7 0xcec08687978c9a) (w 0x1bee2fc86fa9193 0x44a465c44f0f6d 0x17e439848cd809a 0x1fa416687f6919f))) (q (q (w 0x91416487830dfe 0xcec19b84790496 0x114c411864b0d16 0x221c1ee87231172) (w 0x1040d383650616 0x17243a085c50eae 0x11ca3f4c6ef10d2 0x221c39147f7826a)) (q (w 0x1fa439888d18386 0x17143ab81a706ca 0x1bbc43485c90e82 0x69c1b288d08fd3) (w 0x17243a085c50eae 0x1c32468c6ef10d2 0x22e40df808108aa 0xf7437f87230dca))))))) (q (q (q (q (q (q (w 0x1044169824f04a6 0x1f5440f8373081a 0x234439885f90e9e 0x1d043ab87e90e56) (w 0x1040d3846b06ca 0x20643485c50b92 0x1fa60ff85a71051 0x1d1a39bc5870e6d)) (q (w 0x1fb439d48298b0e 0x6fc42288ac8fdb 0x73c13b88489173 0x232e21b88ca9093) (w 0x1c92468c5830e4d 0x19e420148d38bf2 0x17740cf85228cf3 0xa3c14a827b0012))) (q (q (w 0x1e5c08845238b36 0x15408848d5867a 0x19e606c867891af 0x1d4a46cc44f08e5) (w 0x102415188db8b06 0x12cc25680410822 0x1cc2151c75b06e6 0x1d5c15188dd8faa)) (q (w 0xd94465874f110e 0x1d6c16d86ef034e 0x70c46e42a38102 0x69c16d82a30e46) (w 0x1e0a151c0810eb6 0x221a3c1c1bf1156 0x1aa42fa488786ca 0xb3c0fb862d0bce)))) (q (q (q (w 0x221c18587d505b2 0x2043ad81a7093a 0x1c8c0e7821d0dde 0x1bfc3e687310f06) (w 0x1b92151c0410546 0x198444f45e7812a 0x1d042e9875706ca 0x6fc39188690546)) (q (w 0x94443945f58dde 0x1b941ee84e500aa 0xd943a7840d0bc6 0x1d042e98757034e) (w 0x6fc391822f0462 0x1b3c3ca870d0dde 0x21a415185f50bfa 0x17f433c81c90e62))) (q (q (w 0xd940e487310bea 0x156446d45e38dde 0x224446d45598eb6 0x10442048559039e) (w 0x162425980410e9e 0x21a41518741095a 0x213c2f180810eb6 0x16143ad42a388d6)) (q (w 0xa8c39580810ab3 0xa8e05a81128103 0x11da2f1c06b0125 0x113c20285f58d3e) (w 0xc3c22a85c08bfb 0x1a7e43b86948cf3 0x17d2354c68b11b1 0x113c3f646cf87ba))))) (q (q (q (q (w 0x207439947838bf2 0x171420c87830e4a 0x20ac22786ce8e4b 0x72439287430e92) (w 0x17142e488b91092 0x1e9c20c8365034e 0x1d32367c0810082 0x20fc3bc85d30bf2)) (q (w 0x1c961b281a70e7e 0x1e042bd80e507f5 0x8440ff82b70576 0x9dc0e4884d051e) (w 0x1e9c36787650e4a 0x10641bd838d0e56 0x20425980410b12 0x1b3e25685890b36))) (q (q (w 0x23a392c4190101 0xfec3f4473f80ba 0x940028495117e 0x15ea1b0c36106c6) (w 0x68413e800507f6 0x125c2d3851903fe 0x161c3a947658926 0x1d6c1b087650ef3)) (q (w 0x1c941bd8389071a 0x70c0e482850082 0x162425684b30d9e 0xd8625685890b36) (w 0x12ce31e86d10c41 0x1cea38fc8d30e3d 0x1e0a3b2c7610bf2 0x2523c1c365034e)))) (q (q (q (w 0x8f412986e700c6 0x5d437347cd8676 0xcec16982530e02 0x1b4432587cd0faa) (w 0x1ccc18588210c7a 0xdec1e483bf0f06 0x69c1b287650082 0x12b42c4859b0b8a)) (q (w 0x1c941b086cf0102 0xb4c18787c88c7b 0x5d40b486fb0e12 0x11402986e1012a) (w 0x113c2fc887507ba 0xd943b2874f049e 0x158a370c3c9077e 0x89c37086e78b8a))) (q (q (w 0x69c31e81cf0e3e 0x20425a84ad06ca 0xdec1df83610d9e 0x1eb21b0c0410e4a) (w 0x17243a0463d862e 0x12b42c483610b36 0x1b3e2c283618eb6 0x1b8616282c30af5)) (q (w 0x57c0ae80e3025d 0x1b3e367872a81c7 0x1c3237dc2eb1151 0x20940b585fd01be) (w 0xa3c13b8731039e 0x1043d38365115a 0x11bc071870c8bfb 0x1bfc0e484370e62)))))) (q (q (q (q (q (w 0xb7c1a3834103fe 0xf742fe82eb05da 0x1d3c3a085d30eae 0xf241e2838d06c2) (w 0x1c9404086cf06f6 0x72446740e38082 0x232c37f4341834e 0xd841b283411156)) (q (w 0x1b3c392874f01c6 0x66c11385228683 0x9ec13b8009039e 0xd044568295051e) (w 0xe241df80e30666 0x2043d3872506f6 0x12d423585a50d9e 0xd842c48041095a))) (q (q (w 0xf242f5408190d2 0x38e3d2815f02b6 0x7820adc3a50929 0xc3c2e0419b908e) (w 0x3a4156434188b6 0x78435a8112868f 0x107a1b0c05509ca 0x1540f043c586e6)) (q (w 0x1bea291c4e508df 0x17f61a8834d04ba 0xa32367c09b0189 0x83c2d985730416) (w 0x1c7e03b80948e13 0x1fba392c5270b79 0x153208fc11f0242 0x1b0436941218fce)))) (q (q (q (w 0x183c3e585c08e67 0x13bc2e8859a8ecb 0x7ec19647838b12 0x122425e47a583f2) (w 0x40a3d6c58909d6 0x212a3e4c0050006 0x1a82366c2770d9a 0xbc40ff47cb8d26)) (q (w 0x19f420142f185c2 0x1f2c33447cd894e 0x9e40d1828c8cd3 0x22d408541fb83f6) (w 0x10415747cb8706 0xf1c29f47e9807e 0x14bc29887ee8fdb 0x20fe24484b8903b))) (q (q (w 0x1532360c6c10d61 0x69c25148478d5e 0x21a622d87849093 0xd441a9831f05e1) (w 0x21d6293854690e7 0x1ed234ec7330d39 0x1cce1a6835304d6 0x21de0d380c7055d)) (q (w 0x1992443c0bf0529 0x89c1a846658d82 0xbac37d87b50d83 0xd4c13487b49123) (w 0x1dc11d48a9869a 0x1bec44887b504ba 0x7fa11dc8a905d6 0xd4c18d831f04d6))))) (q (q (q (q (w 0x7241554891869a 0x22d63c786bc915b 0x173c2da84430189 0x232e18d81fe9173) (w 0x1002467c127058d 0x6414a482f905e 0x15f43ad48d3802e 0x237628685b291b3)) (q (w 0x237e3ab85270ea9 0x12f2401c2291005 0x9e440148e1806e 0x238e1a9828f052a) (w 0xa32472c44902bd 0xf841c248e78aee 0x23ae2bb829091d3 0x12f22f8c5f10001))) (q (q (w 0x23b624484e90b1e 0xaba477c25f0df5 0xc7c37d48f1839a 0x129a479c35306a2) (w 0x18f438c48f586d6 0x23e603b815e91ef 0xbfa47dc2b70659 0x67c14848fd83fa)) (q (w 0x240611982aa91ff 0x9dc3c0822f055d 0x159c2cf81ff1207 0x15343328382920b) (w 0x22b2332c3e10a4e 0x16443c049078b22 0x1e0448188fa9213 0x217e42f829091f7)))) (q (q (q (w 0xce4329c6550ca5 0x8c40af43398db2 0x1292118c3270552 0x20bc1a0490b86d6) (w 0x82c138482f88b6 0x240c2f988fa921b 0x1f32487c277051e 0x1d5a3e6c52706d6)) (q (w 0x232488c6e504a2 0xd42489c0350072 0x31248ac1730f6a 0xaaa48bc0070006) (w 0xb8c0ff4919807a 0x122425b491b85e6 0x185e32a8616923b 0x23ce47988ef1121))) (q (q (w 0x247e175826b06a5 0x24862d8856f0931 0x238e17788e30699 0x68a491c45b0b81) (w 0x1e02492c01d0426 0xb0c05349278b1a 0xb0e2c6859a814f 0xd1a3c6c0bf0f19)) (q (w 0x132448543478b1a 0x1c2617c87089217 0x38a44ac5911129 0x5bc45440e382ce) (w 0xee622c83b89153 0x8ea3e6c4cf0f99 0x8ac3c3423b82de 0x17ce48185f28f0f)))))))) (q (q (q (q (q (q (q (w 0x2332c4cf0cc9 0x179400045ef8bde 0x62f680008bcb 0x7da2f6c62b03ed) (w 0x18c40fb462b8c5a 0x18b6336838683ef 0xe1a318c671070d 0x19d41c3466d8ce6)) (q (w 0x1b4433b83bc870f 0x183e349860e877b 0x17b230ac6550c29 0x1b2431645ed8d92) (w 0x179636585e48c5b 0x1962315c6cb0c55 0x1aec32f46558d76 0x635580008cb3))) (q (q (w 0x18c20fbc6ab03ed 0x1a242ff46318d56 0x196e344865a8bff 0x17ba32fc6890d0d) (w 0x1a2433645ef8d12 0x186e324861a8cdb 0xaa2309c6490c25 0x1c3c34649912a)) (q (w 0x217c00c81a28ce3 0x39400446738522 0x164425e467581da 0xa72343c1c30cef) (w 0x1a4e36c86898c8a 0x125413c851105fd 0x65c47582950522 0x85c2da42ff89ee)))) (q (q (q (w 0x8a413a46ab8a3e 0x1aee35f833684eb 0xa422bfc57f0ea5 0x1d4a35fc277032a) (w 0x1aac2d846c989ba 0x97413488ca8d57 0xd42365c353069a 0x246c12e86d1863e)) (q (w 0x10b423a46cb8d96 0x3fc48982ae8f0f 0x8d404648958b26 0x8414648cb8452) (w 0x7ee0fd82791227 0xd34384822903fe 0x512494c8e306a6 0xe12495c295124a))) (q (q (w 0x228c1c2492d87ba 0xea410a851e9147 0x15b42d985b5051a 0x83c3fd43a98ace) (w 0x151a107c5b90b6a 0x24a23fdc5010a4a 0x8540d1492985de 0x15cc146828f0042)) (q (w 0xa3a497c5b90b6a 0x7fa498c27903f6 0x2202499c26904ba 0xc5c38649358196) (w 0x24e60d784a2926f 0x11342e0493b8a4e 0x24fe2b985b6927b 0xa66088829903c1))))) (q (q (q (q (w 0xcf242bc8570a99 0x15fc3ac4941849e 0x11941fa842a9287 0x184435c442b8b3a) (w 0xfdc07a80a888cb 0x3d605d812504f6 0xa6631486110531 0x215e34a86b910ad)) (q (w 0x38607080010c09 0x181633686a50a15 0x251602580470be1 0xa724a3c7b908e5) (w 0x6b42f889498196 0x25140f181e10316 0xc8415649459292 0x252e2c9827701fa))) (q (q (w 0x78a4a6c44d08e5 0x167c2da494f808a 0xb740fb864692a3 0x6000860283ef) (w 0x252400780b701aa 0xa64089811103c6 0xa6631486110c8a 0x44216ec4311299)) (q (w 0x58c37e460381a2 0x11542e146478dc6 0x18a44a2494d862e 0x2b42f749458c8a) (w 0x1196232854892a7 0xe140f1848d0a9d 0x17022a4c05507ba 0x35449a43138626)))) (q (q (q (w 0x25563d48606926b 0x170a4abc8db0eb5 0xa3a110c221044a 0x8cc422495984ee) (w 0x600080b692b7 0x1282018c0310949 0x44a05bc3b50776 0x17c2000c00100aa)) (q (w 0x62c0898111012e 0xbbc4ac409783b2 0xc6017803083b3 0x4441dac6110d8d) (w 0x257602a81de8777 0x19ba4afc8450525 0xbbc425496187a6 0x1a14056843892c7))) (q (q (w 0x259633786311102 0x16d24b3c3710705 0x17024b4c2930ae6 0xed42cb496b860a) (w 0x25b61648336876b 0x16f24b7c0550705 0x25c622984770766 0x231a4b9c0250011)) (q (w 0x3c0ef48c7808e 0x62c02581e292eb 0x25e62c9878092ef 0x78a4bdc3b50219) (w 0x1b124bec1130d6a 0x3f4159497f90e2 0x14d41b983ce9303 0xfa6233807907d2)))))) (q (q (q (q (q (w 0x260e11f82470c65 0x20ce23b88330709 0x209e19d882703c1 0xcda4c2c1a9060e) (w 0x20d423c49878ca6 0x262616b8632906b 0xcec19e8305061a 0xb343df83369317)) (q (w 0x1fbc34183050872 0xbc4b247bf8c5a 0x444089897703c2 0x262c326860b0c46) (w 0x18b433686830872 0x1fba341c05509be 0x25242f4496592d6 0xd5c32286110cde))) (q (q (w 0x11e4451869506b6 0x1efa2f4c05509be 0x1f3a3dfc247047e 0x1e5c089496b8f52) (w 0x25de2cf85b68f2f 0x192c4c5c7910539 0x19644638370931b 0x19bc308869b1272)) (q (w 0xd5c34a868b0b76 0x20d445184790bd2 0x1134229805509be 0x1d963b281108bd3) (w 0x18ca4c7c1af03bd 0xedc25249918622 0x132e0d784cb1272 0x344088879310b1)))) (q (q (q (w 0x216441d87949273 0xa6c2f789908f2b 0x7840ef82410316 0x16ca120c6450c52) (w 0x251c2e049918b3e 0x1e4e3c98948928f 0x182c366864d12d9 0x3fc07b81110012)) (q (w 0x7ec196496d818e 0x249c481890f11f6 0x1c34187896d03f7 0x68a47dc1d50b16) (w 0x12fa4b6c84b0d9a 0x31c3b249938a6e 0x60c164884a8ecb 0x189432681df066e))) (q (q (w 0x2ac089860d0c16 0xc043a984df0be6 0x9dc15781a7124e 0x44c35a81de932b) (w 0x16ca4cbc0ab0306 0x26660ff88450a2a 0x23ec2c580fd1329 0x23ee4a180550e62)) (q (w 0x265a4cac3550701 0x23ec3a04997834e 0x266e185829c91f7 0x1134336499d8f22) (w 0x25c0ef499f88a6 0x18443148945118e 0x231e11f8984812f 0x2516229844d0cdd))))) (q (q (q (q (w 0xd6c1ab8935107a 0xa6a4c2c30b1186 0x214c1c249a18c8a 0x261418584df07ae) (w 0x142410487d490a7 0x25c0c58699091e 0x25141c386a5126a 0x114c2268853133e)) (q (w 0x261418588c309be 0x44204bc30b107a 0x62e49a88810f26 0x252408987f70001) (w 0x191430887c5066e 0x636c86d70ca6 0x19bc1db83d3106d 0x2514000893d0b86))) (q (q (w 0x137c1ad83570316 0x1ea42df40018616 0x14cc1b888890cc2 0x267c4a286ad0cb2) (w 0x123a1dbc4530616 0x198c14c869703ae 0xe1421a839b0cd6 0x231c1db83d70bd2)) (q (w 0x6b400081af09be 0xb740fb41d7812e 0x1b5c15a87c50fde 0x149429b85c303fe) (w 0x8f42b285630a2a 0xa6619b833b040a 0x24f423987bf0d05 0x192c32887a90f8a)))) (q (q (q (w 0xf441e983d70532 0x13bc00081d71066 0x25c0d781ad0eaa 0x160c3ad85c5118e) (w 0xa143a984df0616 0x1543a085431286 0x1f8c310400191f6 0x75e4118620812f)) (q (w 0xa662e282fb1009 0x44215ac4e5114d 0x123e0f083b78d6a 0x1e04284c1a7018e) (w 0xaba299c2770556 0x19340d3860b10fa 0x15222b1c33b104e 0x193c31188310d66))) (q (q (w 0x93c3a987df0c9a 0x23ec3a082b50eae 0x8dc37d40018002 0x5bc454823b0bfa) (w 0x17a621b84728477 0xbb4346875b0dfe 0x4441a5860b05de 0x1e0429980c7047a)) (q (w 0x25644cb82ae8a67 0xc0419f87651096 0x1c3422a82770a66 0x130c39888f31296) (w 0xcfe2c585d30b36 0x9ae135825f03fd 0x11c219fc055067d 0x62c4a2866f0862))))))) (q (q (q (q (q (q (w 0xe14265835b06ae 0xf7c33586950d46 0x1b9437f82010482 0x5943da80cb01aa) (w 0xc0438688c30476 0x6bc1a583531272 0x1543a9875504d6 0x1d6a0c5c1d51262)) (q (w 0xbbc4ab42418b06 0x130c19f818b08e3 0x42e9859b09de 0x11da0c5c9430b16) (w 0x115419fc1130562 0x252c4ac870d0156 0x104c2ba84bc8997 0x250c2e489568a67))) (q (q (w 0x8ec38646638002 0x4442a480d11222 0x184431488310d66 0x11e434a868d0d1e) (w 0x160c3ad892f085a 0x130c0ea84cb0e62 0x1d4c02a858b0b36 0x11c44a1875707ba)) (q (w 0x60c580010cc6 0x62e34583010f79 0x11c6386823b0dc9 0x12f425b8233039d) (w 0x152630588ba8997 0x2032331c30b0fa5 0xa3a335c30f08aa 0x191441046839226)))) (q (q (q (w 0x1a3e0d7893b0d46 0x16f2331c24f0cc5 0x149c34bc4730f72 0x98403b80928d33) (w 0x1a96082841e84c3 0x251a000c00108d6 0xf0c29f46ad88aa 0xdfc02483708d6b)) (q (w 0x2dc23b4371870a 0x24d40da829e816f 0x1d96319862f0bde 0x2dc1d983b10941) (w 0xec60dd82aa816f 0x11da3c9c7c50d89 0x31c15447b987be 0xcac0fe832e8f7b))) (q (q (w 0xcbe2e788e28657 0x1b423dfc50d0b61 0x2244171891b04d6 0x1f8e2c888f08fab) (w 0x2382332c36b0cc9 0x205423947f7806a 0x8cc25a81d0902b 0x17343ea44b58082)) (q (w 0x209e1ee80868fab 0x1ea418784551001 0x22bc23c48018d16 0x200423c48378a9a) (w 0xa4442f81a29003 0x1c762c0871c8347 0x214e288819d0929 0x21f62c484ef0b35))))) (q (q (q (q (w 0x20625b80810971 0x12521a3c327068d 0x13d42cd48898912 0x2f402e811c9123) (w 0x13ac244849280bb 0x2402453c501017b 0x246449348bb846e 0x2242463c2770b1a)) (q (w 0x24cc43d48e18b8a 0x122404042e185c2 0x1002471c58909d6 0x13ac2cd48fb81b2) (w 0xee41de49018b12 0xd9e3c7852b06ce 0xee628687b311c1 0x1c941dec7e70a89))) (q (q (w 0xb8445447b38a4e 0x1f9e028866485c3 0x100a454c05111d1 0x19841c149138f1e) (w 0x24e634e85be9233 0x18ea365c1810d95 0x30c47f42f785ee 0x261606c84029277)) (q (w 0xcea4cbc4890af5 0xc2c3d143098612 0x1a2434047a3889e 0x1a262e487f28d03) (w 0x268e06f84511029 0x165a4d2c4e10b2d 0x57a45ac985116a 0x65c14a407f80fe)))) (q (q (q (w 0x25fe4bf8380934f 0x1fa4d4c2f50b71 0x263419b407f88c6 0x26b6126833a9357) (w 0x57a4d7c50d0929 0x14408849b181ce 0x17e60d785f89367 0x7c23e7c44f0f9d)) (q (w 0x1ed41a449b580b6 0x26462868990936f 0x266a4dcc489092d 0x85c29049bb81b2) (w 0x26fe127854c937b 0xa524e0c30b0b7d 0x21541b185ab0046 0x16ae0cb8497092a))) (q (q (w 0x1faa42ac7bb0b85 0x14e42ae49c385f6 0x5dc05f813e938b 0x27260e181ee938f) (w 0xaca4e5c5cb0fd5 0x15e415649cd8b26 0x27460e182ae939f 0xa424e9c4ef1161)) (q (w 0x6824eac1970172 0x4b416349d78426 0xb1e0cb884c825b 0x1f461bc80730fa1) (w 0xa324ecc22d0a7d 0x1f724edc19704f2 0x96c0f847dd84ae 0x164415549dd837e)))))) (q (q (q (q (q (w 0xe6c213838693bf 0x278601281a0884f 0x15bc24a84930422 0x171428687eb0b62) (w 0x278e24486868423 0x1dd2097c2bf025d 0x7a24f2c4d309c2 0x5624f3c021002e)) (q (w 0x146c24c412f825e 0x278e27689e28a37 0xd024f4c44f0801 0x19f420249eb8f52) (w 0x23fa33ec36b1216 0x115433e49ed8182 0x27c610689e693df 0x1e2e02a836b0f15))) (q (q (w 0xec241ac3dd1069 0x5c0f743b1863e 0x34c41749f3832a 0x20fe0e4883e93eb) (w 0x44a4fbc44f0b79 0x147c2d949f9809e 0x41442749fb8882 0x16602c87d093fb)) (q (w 0x1f462bd84af0825 0x16fa4ffc3cd0a7d 0x6fc4c9483b9076 0x280606384129327) (w 0x276a4dbc16b136d 0xf1c1bd4a0385be 0x472503c4b9140b 0x9f41554a0980b6)))) (q (q (q (w 0xeb410c851e9417 0x147e22185b48433 0xcda38fc2590e3d 0x164441f4a0d861e) (w 0x215e42b833a907f 0x15742b283c30a81 0x283e01283628abb 0xfae28983eb0ac9)) (q (w 0x202018c4c70061 0x16244cb40818b12 0xee62e283b88a27 0x277202cc0fb00b1) (w 0xbb44e3499789e2 0x264e2788992938f 0x1b2a338c38d0ce1 0x11641b346cb8b9e))) (q (q (w 0x1f462c787d086cf 0x12fa2d5c4f90b55 0x275225dc4bb0ad2 0x13d410844bf84f6) (w 0xd9e1ea83668423 0x5020fdc58d03f5 0x258a4eac3a3074e 0x2c44a949dd831e)) (q (w 0x270e22189c292a7 0x51236dc0550db5 0x1fe210cc5b90432 0x22c221fc59d087e) (w 0x15bc24a47f989f6 0x16e2458c50d11ba 0xe8c5074a11874a 0x124c50ac4951427))))) (q (q (q (q (w 0xb0a50bc50d0772 0x8942514a1989f6 0x12861b584a0844b 0x16e250dc0d9021d) (w 0x7ba50ec51505f2 0x100a50fc05b0382 0x80c0c64a2186d6 0x138426e87729447)) (q (w 0x37c22d8400944b 0x15341038604944f 0x1eec39246058a8a 0xc2c4c683348f77) (w 0x48609085c2866b 0x16c24c6c17102b1 0x442514c6ab0a32 0xe4c2394a2b81a6))) (q (q (w 0x10643774a2d88ee 0x1d5a518c74f145f 0x2862519c75b0b8a 0x18c43424a358b8a) (w 0x524016814a8c63 0x37606e8400805b 0x12e20a4c79b055d 0x1a1624481c309da)) (q (w 0x1b6251bc5410abd 0xc3c33c8987930e 0x28e61ee854c8cf3 0x7aa1d1c3a31421) (w 0x1bfa508c1f10032 0xde425e4a3b8166 0x218251ec58f038a 0x163415482ad0376)))) (q (q (q (w 0x27462c889d090c3 0x1a1251fca0f0929 0x223c2e046858b22 0x290601b837a8b83) (w 0x1e7a521c18903c5 0x141c3f74a458f52 0x291e0d781e08a0f 0x124a524c36b06fd)) (q (w 0x10124f0c49513c2 0x1b1a525c44f0f46 0x10541bd49a19342 0x293e1b58912949b) (w 0x472528c2770555 0xb4431a40eb81d6 0x1e3c3be4a538596 0x19140d7882094ab))) (q (q (w 0xb643f74a578d8e 0x34c3c44a59859e 0x3f42b584128f13 0x296e2b6828c8ad7) (w 0x1ef252ec05503c5 0x295c2cb47bd8602 0x2986020837c94bf 0x21aa143c2870679)) (q (w 0x27dc36b886b8f8a 0x170a531c44f0a4e 0x113c06c830b0d26 0x292c24f883c8d27) (w 0x3641858693089e 0x1b4c33d877c8d27 0x1eea525c44f13ee 0xf743ec4a6588aa))))))))) (q (q (q (q (q (q (q (q (w 0x215e32788568fb3 0x1c92533c7970679 0x21ba1ffc36b07fe 0xce43cf469f8d3e) (w 0x29a649a862e8673 0x29ae229852f0b79 0x11e2536c5ef1305 0xe161eb8385072e)) (q (w 0x17c2537c3050b7d 0x1512538c0cd01ae 0x1c92539c54d040e 0x21ac3624a758f52) (w 0x23ee3c788fa90d7 0x6dc315c62b0c39 0xc341828632836f 0x173c22189a894ef))) (q (q (w 0xaa40d384a69353 0x165c52a86bc94f3 0xece1d987ee94f7 0xd8a35dc6bb0b2d) (w 0x6b42f74a7d8036 0x2a063c789e894ff 0x6e2054c0bb0151 0x2a0e0ef81e3043e)) (q (w 0x7644b180210189 0x2a1e02781e2950b 0x6e24e1c5cb1385 0x288c0f04a8983ea) (w 0xbb44954a2383be 0x2fc404492b817e 0xbbc2e783529013 0x24ae0bb892a9517)))) (q (q (q (w 0x7fa546c1cd0979 0xab4547c31b063e 0x3600689749523 0x25d612482430c5d) (w 0x257e394895f0e99 0x129a4ebc01d13ad 0x19c09b4a93835e 0x4de274849280cf)) (q (w 0xcda54ac5190341 0x122409b4135826a 0x2a5e127854e826f 0x26fa54cc3070c65) (w 0x59436e4a9b8a4e 0x1512323c64702de 0x167c4fd43998732 0x1c243ee820f1406))) (q (q (w 0xbbc54587e104ae 0xd3418d87dc8dbb 0x1f7436847e186a6 0x1b463f082e31236) (w 0x39c03e812f02bd 0x4be27689b880fb 0x26e616582d10c65 0x232097c197025d)) (q (w 0x99c0ff49fb80ee 0x49c0ff4a9d84b6 0xba40a2813f00d6 0x2a860cb884a953f) (w 0xc96193832503fd 0x1532551c27f13a1 0x9dc4e845298a52 0x2a9e0e189de954b))))) (q (q (q (q (w 0x1ed236ec5cf0db9 0x1f7448a4aa984c6 0x212a555c2f305c6 0xf942434aad908a) (w 0x222c0ff4aaf8b96 0xc0453c488b864a 0xdfe1c9837e94f3 0x1f84439825705e1)) (q (w 0x13cc50384bc8727 0x21ce3f684b88fc3 0x17ba503c8af0a99 0x2a444874ab181ae) (w 0x1bea559c27710be 0x27c419243b18762 0x28662e88a1893e3 0x149c3cf869d094d))) (q (q (w 0xec613b83b08d3b 0x2ad627d825b1421 0x7c228fc5c70a3d 0xf1c0ff82671482) (w 0x1e6c34382370fda 0x9f42bb82a909e6 0x219a55bc58d055e 0x2aee2e38ab989e6)) (q (w 0x12e255ec193117d 0x17dc4c24abf8a6e 0x268e4d187188bef 0x1582557c463155d) (w 0x113c40a4ac18a72 0x113c3d184009587 0x2b162e587be8f47 0x7fa443c2fb110d)))) (q (q (q (w 0x22fc0ff4ac78a32 0x2b2e06f882e9593 0x21144ed88e71591 0x276e0f781f3044e) (w 0x125c564c8a10929 0x2fc4558294959b 0x2b4632986b8959f 0x16fc569c5250971)) (q (w 0x276e0cb89da95ab 0x125c24a80231141 0x15a42b682911143 0x9e40c781fe8adb) (w 0x22ac56bc28f052a 0x1a242b3859a95b3 0x141428346898b92 0x141e568833a8a0b))) (q (q (w 0x14412985490221 0x2b46122833a8a93 0xe4a56dc3631081 0x16c004439382f6) (w 0x12fc27b89db00c2 0x269c47388a0897f 0x7fc44c8abe95bb 0x288256fc56f0b3e)) (q (w 0x149425d46818d02 0x2ade0e18ab69443 0x2182570c1c30fc1 0x24e42514861864a) (w 0x24e63f480088947 0x27220e9c22703a5 0x244c48c4ae389da 0xd54453491986d6)))))) (q (q (q (q (q (w 0xf8c23c48a78a8a 0x1f741a18a0a95cb 0x1441298a669417 0x2ba619382b295cf) (w 0x2b8247bc8f70e79 0x1e5c19b4ae18b1a 0x2bae27c82c28f2f 0x28823f0c5890fc1)) (q (w 0xf7c2fa4a2186ca 0x9640ff45f58efa 0xc0c54c426584ca 0x151445784768607) (w 0xd4c554834c8efb 0x83a457c1731556 0xbd428f4a998452 0x14ec44284b89553))) (q (q (w 0xf2c1e683ae910b 0x14c47443af8a76 0x24a4240892e91d3 0x1c243da4aab85de) (w 0x132a545ca8b069a 0x8cc3d64a05940a 0x28e2576c53f06f6 0x26c1574aef8d66)) (q (w 0x1eb2579c1d115e3 0x1ed257ac365034e 0x16ce2d9834b0a2a 0x2a562498a95092d) (w 0x1cd201ec03d0979 0x9f44ef47358c7a 0x2be63ee81f095ef 0x2af43ee889903d5)))) (q (q (q (w 0x2bee2448a03032e 0x1eaa439c8730979 0x2a3a3d5c0d9089e 0xcc0324afd93ba) (w 0x1826304828895ff 0x2b72580c99104d5 0x16440a44add832e 0x14e629c855a8293)) (q (w 0x13d42448a150179 0x28560d38a208ab7 0x283a2fcc36b0bf1 0x15bc24984950746) (w 0x13d428685c511ba 0x222627488889443 0xc1c0d480970c71 0x2b1e2cf8ac6812f))) (q (q (w 0x111628b84450b61 0x2812581c055067d 0xe7c3554b058006 0x16d456385b88d57) (w 0x1aac2d84ac785d2 0x2c0e1ee8b028d57 0x1eb4576803f01c5 0x72457440e38a76)) (q (w 0x724071883e95d3 0x16d451482e9064a 0x38e2758443088a 0xacc29d80f915d9) (w 0x16240e48327107e 0xd8c54a444589d6 0x299a514c003107f 0x14ac4234a6780aa))))) (q (q (q (q (w 0x26e21b3c3d506ce 0x110c5634847848a 0x2a542b98444952b 0x164457440e381c6) (w 0x27b613b89ec888b 0x291a1f5c5cb07d5 0x163c2994a4789aa 0x15ae2c9856a8a67)) (q (w 0x1f2474c4e511d1 0x13d450b407d800e 0x2ba62768afa942f 0x2aaa112c1b30449) (w 0xbec3f84aab8b9e 0x2bee26484a095db 0x22ba03ec38d00f9 0x16244e948af8b9e))) (q (q (w 0x2c1e02a897c93a7 0x285a50dc0551435 0x2bca50bc8e10ad2 0x25b406281f9000e) (w 0x9dc2c686cd051e 0x2c262c488e095e7 0x12e2585c44f1605 0x69c24a86b30ff6)) (q (w 0x44c1b081830c1a 0x16242758489160e 0x1fee12784e500aa 0x1dd627284d70ee9) (w 0x8dc38f847b02bd 0x1eb425c87f7007e 0x16240df80770fc2 0x241238fc1710912)))) (q (q (q (w 0x9dc46e828d033a 0x82610485468fc3 0x222e19288f91115 0x25c31c8a7f1371) (w 0x18e61738930812f 0x24a247cc167090d 0x9f41324a7f82fe 0x18d213ec2ab03e2)) (q (w 0x170a583c24b048a 0x113c41589a1142a 0x268635e87a90f1e 0x170a50ac39d06c5) (w 0x15dc29282b30602 0xd9406384bd0976 0x1e3c3d4882b0802 0x7fa415c44f0b22))) (q (q (w 0x16d24a8c84512a2 0x161c3954b0d8ade 0x1dca588c753161f 0x2c4e22785871606) (w 0x8420dcc0290371 0x26522adc50d0ab6 0x38c37f499586ca 0x1cc43a885c70e1a)) (q (w 0x156c3fd875681c7 0x1bbc39187591622 0x2c562e488668ff7 0x281c23b4b178e82) (w 0x2c5658a8828940f 0x162458a88b30e51 0x2c4c585872e8e53 0x1ca63fd872909de))))))) (q (q (q (q (q (q (w 0x1cbe2d2876f10cd 0x1544be86cb1221 0x1cdc3a987510312 0x130c277872b1052) (w 0x1ca63fd87290e5e 0x1cbc3918b0b0e91 0x13ac2ad88b309d6 0x16243fd87230e52)) (q (w 0x166c275882c8ab7 0x156c37586ed0b92 0x19222adc7fb0b12 0x9741074729951e) (w 0x1404490420f869e 0x25f42a783550306 0x15412883e111d2 0x156c3ac454f89ca))) (q (q (w 0x139c1da81128ab7 0x1c742ad872f80aa 0x1604395471d8ab6 0x1dbe27385968e6f) (w 0x1baa3fdc1c903fd 0x211c19d46eb8b02 0xe3a414ca77066e 0xd4a220c43b0882)) (q (w 0x1baa416c34d1532 0x1a1a2adc55b0e3a 0x1bae2798ae1007e 0x1d6238ec22903fd) (w 0x156e2ad884f1576 0x205a423c5c91571 0x92c53b481787ba 0x248622186fe91d3)))) (q (q (q (w 0x2419281911391 0x156a0c8c0f901e6 0xb344c4455b8e6e 0xcdc474833c92fb) (w 0x23a40fa89b891d3 0x23a62f788299052 0x156a4c4c0d91339 0x266c3a0499d8f3a)) (q (w 0x3644ce86070f22 0x80c19e499d8ab6 0x23ea101c2d10512 0x22bc38c4289889e) (w 0x1e74303878f144e 0x181a47dc5cf1572 0x23ec3b6879d0512 0x156c39b899d108e))) (q (q (w 0x2676275877891f7 0x153e33386b30a9d 0x1c8a54cc7370eb1 0xd944c24ae19436) (w 0x2a642c387530f5a 0x1e4414f81a70f1e 0x2b842ad80d90c0e 0x156e39588fb0ab6)) (q (w 0x1bba462c8c50f59 0x15bc56a455b8ab6 0xa1c0f148fb8ace 0x2d402388e8850f) (w 0x16043ac4047815e 0x20a4558811095ab 0x2d43258607008e 0x35c4744047815e))))) (q (q (q (q (w 0x20b2474c0af016a 0x494004482d82f6 0x49609f814500d2 0x27a2435c86b1349) (w 0x173c41649e981b2 0x8f43f2482d85ea 0x11437281f104fa 0x181c345811110fe)) (q (w 0x20ac063844f0c96 0x70c55b8a330ea2 0x1cc43a082c31576 0x13cc2c485a507fa) (w 0xa1a13eca99108e 0x183430786250ca2 0x194c47447e58222 0x113c1ee84770d2a))) (q (q (w 0x2a0a023c0471502 0x1874311818909be 0x38c2f2864d0ea6 0xff406980d711d2) (w 0x2bc05a80b3093a 0x1f9439180550eae 0x1c8c127805509ca 0x1d5c39180470eae)) (q (w 0x107c490882c808f 0x2a62071c6ff0e82 0xff4071804713a6 0x9f42ad80b31532) (w 0x113c14487c0808f 0x1c7c47d86aa81c7 0x112454f8487037e 0x5e451384010e1a)))) (q (q (q (w 0x1914372867f0db2 0xc2c4cd85490c86 0xff427988470e82 0x9f62e3875701b2) (w 0x13ac31280970ea5 0x93c4338641066a 0x25e39187411336 0x2a5428b8885071d)) (q (w 0x864586859d09d6 0xbd455489a902f6 0x171c490827d012e 0x2a642c480ab0ea2) (w 0x11c06c80af016a 0x1d5c2ad80b30dfe 0x1cac54c89d310a2 0xcdc1828982808f))) (q (q (w 0x4ac1c74097867a 0x194c31482868257 0x37606e88808433 0x258213ec163153d) (w 0xa1e516847705ba 0x1b7a19ac0470ddd 0x2a8a2a4c24f04a6 0x1e9413a455b81ca)) (q (w 0x1796039808e84eb 0x2a6230ec47d02bd 0x190619a87510836 0xa3236fc26d0695) (w 0x1ed42b9871f831e 0xbbc13686df0b66 0x944232888c8b67 0x31c33e446587c6)))))) (q (q (q (q (q (w 0x19f615582ad034e 0x2cc304c6090225 0x9ac56047c185a6 0x242a3f2c2e31236) (w 0x1e3c34d840510ee 0x27140ff482b86d6 0x15bc2cf8abd153a 0x17da416c4f70a1a)) (q (w 0x1f02433c1af06d6 0x180403847c18312 0x18060bf87d480e3 0x1e2243bca1d12a1) (w 0x135c433478988b6 0x11041f287e490cf 0xee628683b91442 0xf5c3f2c43508f1))) (q (q (w 0x8fe11f833a90ff 0x8fa442c2ef125d 0x62c239423f861a 0x22360e689de8317) (w 0xc0a3b4c3ff0ed1 0xc0e19e83370496 0x3721edc3db0fc9 0x10e206dc40101b6)) (q (w 0x12c15140dd8c62 0x10063d489708547 0x91e16b82470679 0x11ca16bc44f14a9) (w 0x170a225c44b0862 0xc1c56843198632 0x19b4183c30312fa 0x18c27689da8c63)))) (q (q (q (w 0xc0e4be83028fcb 0x16ca3c9c7930b2d 0x173436f45b38b9a 0x258a36fc2ef15fa) (w 0xe7424948e9832e 0x2bda1cfc3f1073e 0x229218dcaf90636 0x2ac39748a586d6)) (q (w 0x1a6c29384a091f7 0x2546538865c8943 0xc0a4b0c95312f9 0x2a1a4b8c10d12a6) (w 0x23342f7498384a2 0xf843e548cd92a6 0x70c2c88a508f97 0x26a6127833a9337))) (q (q (w 0x18aa2f6c5ed0c6d 0xcf418281b905a2 0x62419d81e303b6 0x6e6329823f0c52) (w 0x24b454b848d03c5 0x199c31283dd049e 0x1a4423b41db8d66 0xcf629a891c85a3)) (q (w 0x28e2246c0c71565 0x1040e7462b89ca 0x2452020c4b9096e 0x73e48f873311de) (w 0x15fa117c22f0d81 0x27d43a74637958a 0x1a463f987368ccf 0x1b2427087bf0ead))))) (q (q (q (q (w 0x1cce2ca84208d83 0x21144e6844514c1 0x160439585b504ee 0x1cc42c980fd0826) (w 0xc04187870d0616 0x11163fa86c10d76 0x1114348c6910e81 0x16741c6873307ea)) (q (w 0x10ec34844458876 0x1f9439146918b3a 0x16c43558501152e 0x12841f987550c82) (w 0x16741c5838d0a86 0x105c3a7846b0876 0xf4436186b30d7a 0x1aac31b87568d57))) (q (q (w 0x1a442cb816d090e 0x167421d84450d82 0x18dc565870c8c6f 0x1a4422284170e9e) (w 0x16d416486ba8c6f 0x2112355c6c1061e 0x8c607485b50462 0x1cda360c0530dc9)) (q (w 0x1aac386816d0462 0x111434886370e62 0xca2118c43b0b3a 0xbcc2dc443b846e) (w 0x14437242f38a2a 0x244436d8664888b 0x1b2c3ea86e50eae 0x106c37745158eaa)))) (q (q (q (w 0x24a2348c7590c6f 0x1aae2e78b110da2 0x173c36885150e45 0x2a3c1a64515866a) (w 0x1cce4b182ef033a 0x14562e786ab0a2a 0x1b7c4ee83a91521 0x26c555827705de)) (q (w 0x5ec2e781d9150a 0xea63a98b0f0a2a 0x2bac3ac88e90e6d 0x1d5a355c3a90b9e) (w 0xee430684810a9e 0x1cdc05987590212 0x5ec37f85cf0e56 0xea40b9870d01a6))) (q (q (w 0x1b943558723009e 0xee637785150302 0x1d5426886251305 0x42439487570c1a) (w 0x26c0c1819d0fc2 0x2a144b182ef0156 0x1c8c02783b903b2 0x1b9406983a90d56)) (q (w 0x6040bd86ef0e1a 0x13e2e7851502e6 0xaa42b3809b1171 0x2c0413988830556) (w 0x173c0ce8a8f0696 0x258c010827705de 0x8655586cb03b2 0x1cdc069c4150eb1)))))))) (q (q (q (q (q (q (q (w 0x13c010874f0213 0x2a1407b8a908043 0xe4c084827713ba 0x13c010874f0b26) (w 0x1940f840218b9e 0x1fec260404f9422 0x1ccc53f41098912 0x840bf85cf0da2)) (q (w 0x1904332875482f7 0x1c8c48886e500a6 0x1b2c0bd874f0eae 0x5fc30085cf0da2) (w 0x8420b846b0042 0x9ce1f6838e82f7 0xe4e229852b0b85 0x17da1d4c4cf1491))) (q (q (w 0x4b20dac1b506de 0x2b7a096c59f05c6 0x10bc1c342e389e2 0xa401584a486df) (w 0xa6a014c0310222 0x1174118402b843e 0x18d4353850a8063 0x19cc08b85e6843f)) (q (w 0x1ee4114823507a2 0x1a2c19680870f4e 0x7ec4f5867d01da 0x106c31c8751111e) (w 0xccc2c6875507fa 0x51e3a98277028e 0x19cc49288cb1155 0x1ffc0ba8291051e)))) (q (q (q (w 0x1ee42f486e50dfe 0x114433e882b0d16 0x1d4c13b82850b1a 0x8c620d875083f7) (w 0x1d540a3875b03f6 0x7ee0828a30828f 0x2aca11ac8e30ea5 0x23ca1dcc1170236)) (q (w 0x123420244a58ba6 0x1b4c2f4867b0ffe 0xa144f583410d16 0x51a202c36b089e) (w 0x10143ad8a17146a 0x106c3a884a50e82 0x1d542c683b903f6 0x1d6c5198876828f))) (q (q (w 0x1a2c23985e9085a 0xd1c2f987ff14aa 0x1d5c0a3870d01d2 0x9dc142875514c6) (w 0x7ec20d8751089e 0x7343d341478b1a 0x9dc07482af0be6 0x3940058008868f)) (q (w 0x19bc55980db01da 0x11cc2f4842f0ffe 0xf4c1eb867b0f8a 0xd0404386d30dae) (w 0x12944e987410eb6 0x106c3a8844f050a 0xd1c38683b903f6 0x1bea06dc58d028e))))) (q (q (q (q (w 0x21c3a08a8f115a 0x1c3413b885f051e 0xf742c68147068e 0x106c3a880db0eae) (w 0x45447887a6810f 0x163413b8147010e 0x36e2758496810f 0x456043899d0e55)) (q (w 0x51e07488270e19 0x1cac0a38b170ab1 0x5220a3c115010e 0x7e40e48649046e) (w 0xd1e04388788683 0x1a5429281b90469 0xf742728477140e 0xd1c3ad8b17049e))) (q (q (w 0xff42278ab70e46 0x1274043872b052e 0x8c40fd8115028e 0x274c1a3875a822b) (w 0x19e208ac1150eae 0x23843bc414785aa 0x1d6c043872b0b1a 0x19e43864087868e)) (q (w 0x8d653187508373 0x1d54082841b1462 0x21e0438757022a 0x40a08aca630ea9) (w 0x21c42842d58136 0x248c4aa8a2a868f 0x101618083210e1a 0x212c4b6820b0695)))) (q (q (q (w 0x101415581c90df6 0x1d6c2c2872b04ee 0x1bbc2c680210baa 0xaaa202c1d5010e) (w 0x158c18089270a12 0x9dc3c18757049e 0x1542c687c10e56 0x123626f80870dde)) (q (w 0x724455868310b9 0x163413b88c70556 0x1d5c1278562894b 0x9dc25287830602) (w 0x1d0424686ff161e 0x1bbc02a858d080a 0x137c1a38751010e 0x844ab44058ea6))) (q (q (w 0x8604383470ea2 0x3e4079877f0011 0x9dc15582af064a 0x22ac1f78260891b) (w 0x1b94426884b0272 0x93c12681830eae 0x1bbc02a846f03be 0x12340d38167010e)) (q (w 0x242c35186290b1a 0x137c2c6848d034e 0x31c05585f28273 0xcda0b3c1110226) (w 0x20ac3288afb0b76 0x59c303860f0d36 0x9dc09c8af30592 0x1e2438685870e56)))))) (q (q (q (q (q (w 0x1d541b580210e82 0x16340ea8055080a 0x1d4404386ef0ea6 0x21141204021868e) (w 0x27c415541398376 0x1b340ca884d0272 0x212a120c2770b1a 0x2184157818f0272)) (q (w 0x2209cc2770b1a 0x90409c80f901e6 0x1d6c55d87548273 0x1c3422d88db07fe) (w 0x1d4450c87570272 0x1d4c0108723068e 0x4e627989c88043 0x90650882670649))) (q (q (w 0x863a98021161d 0x28da1a3c01b1085 0x221cec389073a 0x70c0f78a1f00c2) (w 0x293c30344058ab6 0x2a3a246c0b3021a 0x25e413b83b10e3e 0x129628688888763)) (q (w 0x12621bfc39706fd 0x1ef448943978a2e 0x28e2284c7a90f3e 0x17b412a45078a0e) (w 0x142e18885be84ab 0x19aa28ac6b30c09 0x20e414e454f8a4e 0x12dc119853e8ac7)))) (q (q (q (w 0xf7453245bb897a 0xd3440183528bcf 0x187c544818c8bd3 0x3342f085ef0c32) (w 0x444017800f01b2 0x15423781e30226 0x22007c24f09ca 0x2334181418d81da)) (q (w 0xedc0f143038196 0xf5c219847883c7 0x11be1b9833c876f 0x7e410582150ab9) (w 0x8562e988908417 0x143c249455d8b1a 0x7e429f450f89ea 0x180602a898e8bdb))) (q (q (w 0xbe024802f0221 0xec201ec03d0995 0x28409d43b18b26 0x10a409840a18136) (w 0x18162738a5c8853 0x36a1aec39106b9 0x9b40f540db8912 0x187e17789bc8723)) (q (w 0x189623b82b111ad 0x192a19cc30b0671 0x1fb40a4466592d6 0x1f9a1a0c4110682) (w 0x12cc42c467384a6 0x125c1d283468967 0x129a1a3c199092a 0x129e26b889f0cd2))))) (q (q (q (q (w 0x19a612f891b1601 0x21aa237c58f08dd 0x164c209467d88aa 0x12444046a781fa) (w 0x1e4c23c46ab809a 0x11d61f184748d97 0x170e22a830f0b85 0x11da334c5cd0cd1)) (q (w 0xa9420946d188aa 0x13a423742a58af2 0x1b7e02b85e488df 0x1c7e24484ed1479) (w 0x57a399c31710a9 0x3dc157477f81f6 0x251a3c9c59304fe 0x1b2a3e0c455062e))) (q (q (w 0x251414343df87be 0x1f5618589ac850f 0x14fa3f0c2bf0e39 0x13b455e47e5846e) (w 0xe9c1b147e78912 0x154c24d47f5803e 0x13dc00b802303e6 0xaaa3fdc195058e)) (q (w 0x154c15b84950ad2 0x2a8413b81eb153a 0x1c32413c4f7032e 0x1e040b085930cce) (w 0xc044c385be9057 0x1d043d386ef1056 0x26c1e583cd0df6 0x6ec0048541013a)))) (q (q (q (w 0x14943fd88270382 0x27655082c9058e 0x279c019809b0011 0x8b40dd880b03d2) (w 0x65c04e853d046e 0x13b4450409d858e 0x65c163809d0912 0x5c0198008813b)) (q (w 0x63455242c78136 0x83438e418d8ab6 0x96c3ab420d856e 0x165c26184cd03d6) (w 0x2a840cb88450376 0x274342875511b2 0x2b8c4a1409d8afe 0x15060ca805f0272))) (q (q (w 0x2a9406383bb0139 0x13cc4f9884c813b 0x2721ddc1950386 0x1d6406086ef088a) (w 0x15062a086bf0776 0x9dc13282b70519 0x11404e875884cb 0x9940f581e909e6)) (q (w 0x63437781c31336 0x99657f81e8813b 0x274132820d1095 0x63455281c31336) (w 0x843a7409d8a82 0x26c00480ff031b 0x65c0ca8aa515ae 0x266c1068229013a))))))) (q (q (q (q (q (q (w 0x27604e81971286 0x1c02132c1a715a5 0x150639686f10166 0x2202342c0fd13a1) (w 0x2b32064c0c9019e 0xaca067c489033a 0xadc4ac46bf846e 0x1c7405289088e3b)) (q (w 0x26c484409f813e 0x15ec15d82c112b2 0x9dc2448591013e 0x1d0416d86fe813f) (w 0x72406781fe814b 0x2bc2067c09f000a 0x1c762c880cf04ee 0x67424a82170525))) (q (q (w 0x1cb62be8758842f 0x1c7410b88bb03fd 0x164404f80cf0972 0x23fa04fc2770912) (w 0x19da067c19f1142 0x12242c881cd0fd2 0x33c04f800904ee 0x1dba04fc2770912)) (q (w 0x33e02a84e712fe 0x85e2c883791519 0xe5a33bc3f510c9 0x1d5a1cbc38f06be) (w 0xe5a38ec09f09d2 0x1e4c0044397833e 0x202e1278a668ff7 0x23623fdc9ed0ff5)))) (q (q (q (w 0x195c3168425072e 0x25bc1ae83d907aa 0x33c2cb86c510e2 0x2400584890916) (w 0x1c8c37787590f26 0xde41b9871d0ff6 0xd9427684eb0986 0x40a005c09f095a)) (q (w 0x277c3f482af0642 0x100a212c2770b22 0x4c1ae865d14e2 0x1e3c438860512de) (w 0x1b1c35e86c50c52 0x4e12780cf0b2e 0xabc547809b10bd 0x4c3a0842513be))) (q (q (w 0xd9413b85910dde 0x19d415740138e9e 0x1c8c3ac801313da 0x130c13b85910916) (w 0x27c25684ed09d6 0x11744c6400b8016 0x2c3ab40138252 0x1afa005c09f09d2)) (q (w 0x16440ff81090392 0x422201c00b04ee 0xb7c37d81099176 0x9dc2c8895910be) (w 0x67428d44258016 0x2a3c37d863a895b 0x181607687e28a37 0x9dc44688bb0a35))))) (q (q (q (q (w 0x12242c881cd0982 0x240c28d462d8016 0x42231dc5911212 0x1a0c16f86fb05d6) (w 0x18b431d809b0012 0x2c13b8591084a 0xb7e07f87e28213 0x9dc4f686050011)) (q (w 0x22316c0b9084b 0x243a31dc0bb0186 0x16444f686750c5a 0x23643ac462d8212) (w 0x1afe04f84eb0caf 0x1d6224cc7f50931 0x2ab238ec09f09d6 0x211414647e98392))) (q (q (w 0xe5c3f484c10a76 0x19dc07f8009033e 0x2c13b84890b22 0x3c3a743978d7e) (w 0x1844142848b0eae 0x1bbc2cb86c70c52 0xe5c007c7410e46 0x13a4261849d084a)) (q (w 0x1c74084809f09da 0x3dc072800e872f 0x13a4261849d072e 0x1c74084809f09da) (w 0xbe41d184ac801f 0x11f422f8403071e 0x15ec20984230b3e 0x18b4210867707ee)))) (q (q (q (w 0x27c275800b001e 0x164424482770d7e 0x12ac44d82b28213 0x1ea42c882770a4a) (w 0x130c00785970d7a 0x22007c71d013e 0x7240e688450d06 0x1afc005800f0982)) (q (w 0x4242c8848904ee 0x3e2c2877a8017 0x27e1d683a70179 0x4263f681fd0b45) (w 0x2a2a159c63d0e19 0xe5e0b982ef0b9e 0x12921d1c0b30225 0xe9e28681371426))) (q (q (w 0xbfc25c81bf1155 0x65c450856d134e 0xa3a17fc4f10912 0xeb614a819f112e) (w 0xcf2096c31d0259 0x164c4c0431d89d2 0x100e18f851a867b 0xb8a139c3e704e5)) (q (w 0x135c45242e38ace 0x117e0b1888a884b 0x73a250c4cf0941 0xe941ce41cf8bae) (w 0x12ae26b8600873b 0x492256c4cf1231 0xc54015412582c6 0x76e26f81da8057)))))) (q (q (q (q (q (w 0xe42014c4c70051 0x214c0cb8a031132 0x2a3c55343158912 0x12e411380408723) (w 0x117447c44c18abe 0x65c564443d887a 0x7ca22ec489025e 0xbfc24a801b0aa6)) (q (w 0x1224097819708ba 0x7e447e412f862a 0xc562e9859a85ff 0x115439944c789f6) (w 0x110c17d81448a37 0x110e0608294828b 0x143c1c783770639 0x50218ec5890912))) (q (q (w 0xc8c3da82f100d6 0xc2c4c389c080d7 0x65c50a84c086ef 0x2224244858f033e) (w 0x14f2260c4e9026e 0xdd40af83cf046e 0x1a40a2453d81f6 0x5e407a80090c76)) (q (w 0xe0c1ae838082f3 0xe06185868086bb 0x290a129c2530fbd 0x1344347438389be) (w 0x157e01e83ae8aa7 0x21222bdc4d110e9 0x194c3ea45918d36 0xe240018ada8c03)))) (q (q (q (w 0x18b624485bb0996 0xc6a347c2771031 0x6bc251431b8386 0x1eb44ca80da8d7f) (w 0x78452e81a70306 0x78602a88310c46 0x4ea311c30f0d59 0x180436c43ab8756)) (q (w 0x78435846018f9e 0x238c29289bf03c3 0x1ab6272824f07ba 0x1c761ee843708f1) (w 0x952399c3d308ed 0x81e2a2854d040e 0x1c2418087b50b81 0x9561778353069a))) (q (q (w 0xe841f883c100f9 0x1cc02b8095011a 0x9ec05c828e80fb 0x2541d0806e8783) (w 0x1be0fc825d1196 0x174c1a688ef06a1 0x19a4498826a84bb 0x24ba135c26d05de)) (q (w 0x8141d943a18fd6 0x24f41898a2d08ee 0x1f1450685c30442 0x1af436286530f52) (w 0x88618787d30d8e 0x1caa1d9c6fb0e55 0xbbc39545c19406 0x19a618586be8b87))))) (q (q (q (q (w 0x1ed437d819d0529 0xff400046bf8646 0x1f141c282868fa7 0xe162cb86c510e2) (w 0x1f5624484e910a5 0x2561f386710129 0x23ca338c7c710dd 0xee62c685d30772)) (q (w 0x68e0d180b90011 0x9ae177826b06a5 0x3fc177c0f70011 0x1fa651d872a8f8f) (w 0x1fee01a80330551 0x1bfa40cc9990e55 0x78451c4827886e 0xb8c1d387be83c3))) (q (q (w 0x67c4f042e38fce 0x21042908363092a 0x7e40e5837b0712 0x122402084b9096e) (w 0x1486275845c8397 0xf7427288a71259 0x13ac24480810a4a 0x8fc4dc80968fcf)) (q (w 0x20ae0058878812f 0x1d6a41cc0870ddd 0x1bac55b482b9056 0x12244ff80808dd7) (w 0xf0c1f8484189d6 0xf0c42080908787 0x11ac27584890102 0x278c1a086ea8787)))) (q (q (q (w 0xfc627584890386 0x152a1a0c4b50681 0xcec32786b307ba 0x102c2a486490602) (w 0x9c41e1c5130786 0x125445f85010b4e 0x14944b9801b003e 0x85c48083330102)) (q (w 0x20fc002846b083e 0x13ac41583f10016 0x24341e1401f8912 0x14642d389d70032) (w 0x7c05e80db0a02 0xe241e5883f054a 0xd0425e85bb0392 0x11ac2c48901083e))) (q (q (w 0x13ac24480810a4a 0x2c1f8882b0666 0x1cc404387310eae 0x66398882b1612) (w 0x1b5441886b30fcd 0x643a0401f8da6 0x24042e485588033 0x64398800b0e56)) (q (w 0x7261af838e8033 0x64138c4150ea1 0xa961e38a4c8033 0x1d3a1a0c82b0e61) (w 0x641a08087066a 0x1baa00cc7310016 0xaa42bb86870822 0x13cc0e185890556)))))))))) (q (q (q (q (q (w 0x1d04335870c8683 0x284411e8a0b0ea2 0x162420a856b0f8e 0xf2c29282c30386) (w 0x1a1c2bb89d10fca 0x13cc1a082370fda 0xb0c2e3855886bf 0x2741e1c72b09e6)) (q (w 0x24a04ec35f083e 0x84e3d28213068a 0x7fc0d282b715ad 0x24079809b0426) (w 0x7ac0f8803300ca 0xb0c0e1809d1422 0x27443f283cd0d6a 0x8dc3f686870aee))) (q (q (w 0x19627980190682 0x2413a801d0e7d 0x464076831b03e2 0x10142ad80e9022e) (w 0x1a1c2bb89d100ca 0x1f943f686b5079a 0xd0427981c3046e 0x74047827480cb)) (q (w 0x46449c831b03e2 0x10142ad80e9022e 0x1504464408f8386 0xf0c2ee83350de2) (w 0x8f41a08301013b 0x70c27982c31416 0x22405087410b12 0x25640d281390116)))) (q (q (q (w 0x40c13a87a50136 0xb0c50580c70f92 0x8342c481c309e6 0x2cc3e540898682) (w 0x1d1c37e86e309b2 0x1cac04e86ed0e92 0x17c00a885f0276 0xc9449c8045002e)) (q (w 0x3cc0a9814f0322 0x8f4505820d0112 0xd9418082c30386 0xefc1e4808f018e) (w 0xd0401f841106f6 0x1d3a00ac58909e6 0xe443a0870d105e 0x13c00480f30426))) (q (q (w 0x23c00a8a1103d6 0xd0416181c30b12 0xdec1e483bf018e 0x1e6c01f84f30822) (w 0x70c03288070292 0x20a200ac4f30032 0x54398404f933e 0x17e16c8634802b)) (q (w 0x1d1a032c8390e61 0x10540c640898b06 0x241a045c7310032 0x76c42b408f863e) (w 0x93c1ee80550432 0x54391409b89b6 0x2764a58b10802b 0xb4064825100e1))))) (q (q (q (w 0x47c08581dd0296 0xd5c30886290c2e 0x1a54296852b06b6 0x60c37f88551066) (w 0x2ac31d84550da2 0x1f8c18081a71096 0x1e0434782eb10be 0x8042c48b0f04ee)) (q (w 0x1c3402a83dd0e52 0x1d5c04e82b50ea6 0x1cc400a8019145e 0x183404d8112805b) (w 0x1d0400081db0e56 0x4395407180aa 0xb403887528137 0x541fe87570032))) (w 0x2d945e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(5,127008962437301),(6,10920940888539839766533),(7,138555109081141),(9,68010157743385838343037070),(10,1121528264113176616),(12,136904701681718),(15,948337334248299449736252170248),(16,136904499978327),(20,108209191577182775023968263),(21,170427993694255),(22,75264487748615768199929910),(23,153934245339143),(24,9445872500154771431545),(30,609136625549358428175966994583),(32,609138438975003871658447847592),(35,9335092931777203462169),(39,96718234970232388093222965),(44,8523364128893101547655),(46,5903665252851260727429),(47,15089999637986056552494),(50,16710549528),(51,47193029724323313617874886896212115460),(53,544751955003740626332433989777),(55,3914977999496187675971710406951044),(62,4868332955212640489415878787604615),(63,68009715161149554038136982),(64,9187550532977523703905),(65,23690199102),(67,16711606425),(68,125357211492416),(69,136904701648950),(71,1040437629077045423),(74,4564054720894298257203219592708231),(75,1819630175680634921),(77,8412152194057900466201),(79,1121523316177870989),(82,105563586273341),(83,100067639189659),(84,63475284052849770200481939),(91,13209454081026391023695),(94,1121526065091354820),(103,544974042382540825),(105,15101255800),(109,1121523316177797284),(110,4575211414528572620828),(112,25993897505195122300600324),(113,508960090045734937),(117,7932820615056929751176),(122,968373436358566035),(132,9298289548613520146631),(138,126451421290583),(144,34156213156235533949059120),(146,66497856770734981748236422),(149,75566055071188231870718099),(150,9334921798841399500947),(151,76171219011327288522743977),(154,11806335077677747380245),(155,1085497268072390852),(161,7564052382712138514580),(162,76472859940697968619978892),(163,563003284097769503),(173,8560320698774472663204),(179,84633883995366555610456072),(188,626465669888670932639407022214),(189,139103321989303),(197,105009870782556),(198,136904500232375),(205,13614165527149926465544),(209,68915450241121648733372548),(218,3837386685925652897799),(219,30829748429675369062522886),(220,86867928686652),(228,1031444175261311109),(229,41875671934270506810973523433720561832),(231,8892344059559182336159),(233,1035927981732978822),(235,163281839251494),(236,1139516820879220884),(240,41376907172434644285859329651140534297),(241,31433842382078812268707848),(251,37478951172067865758367772),(253,16711360598),(257,11807303351597028188180),(259,61146779990769586458193985707245371408),(260,111225344864159680141066285),(261,9445818460808271995045),(262,12819341489),(263,633901772789642017670159401105),(264,76473745654667421699965096),(266,1121531563320582337),(267,8560329705974398378119),(271,37480722248663321169739820),(272,1697910392141389855),(274,13208337187765825708079),(279,1153027619224346784),(280,16711360608),(282,123152886456407),(285,1153027619626934417),(287,175926222905385),(288,596757223680571428802242273413),(291,1441187617906696221),(297,1441214007528054801),(298,945863570601502244022422601825),(302,9187564022333177241760),(304,72845455265533977341075596),(306,9076843046387409870887),(309,9445872508949119803552),(312,16711868512),(313,123709689569425),(318,76472675441731484377055377),(323,1783618972995387421),(324,1860039978256883737),(332,9335174030109158318237),(337,1261037035473543173),(338,1121527713955897478),(340,104465886920854),(344,2892057),(345,10603913271),(353,140754200363191),(355,10134659209),(360,436900846270685239),(362,7895918115861831000198),(363,227056064143447),(366,193520556793885),(367,1040449723704950919),(368,1153027618150523025),(369,9445872508951670333609),(372,139100905914525),(375,968374535333134468),(376,106115557081245),(377,9445872508950931841197),(379,1031424932129906845),(383,1135012671898640540),(385,53174799185879753336284697128371150854),(387,14906410425564845760541),(388,1441187618577842207),(393,210013029621791),(394,1121531563320606913),(396,1720435537103675423),(398,75264524642111616764641415),(402,105015642783903),(405,105565935550622),(407,9335065917328211574932),(412,4169428067158132711472),(414,7932955736241568268447),(415,3579091732646768836616),(416,1121523313560445097),(419,76171182117838041390588037),(430,99143871166988697640960004),(432,4169180355983011160084),(435,508963938336628784),(439,15053106167432971141196),(440,6653437518339196800118881595719705),(443,60477502095415),(447,1477237858623922246),(448,463918594737496086),(449,10920927384338698674184),(450,14610366299113991151624),(451,224306412503116),(457,1720437186572705854),(459,1139534413736353951),(460,111225344864159681416372293),(462,72846340956972236466946222),(463,72544109497576526230200526),(464,77380587593326033307607208),(465,1261037034668236808),(467,1139543212379906269),(468,12101573075742046683204),(469,66800715545543184231907476),(470,1031427680908771462),(471,591805161882311353947127013526),(472,7932969247040651731094),(473,106115557081140),(474,18858582120),(475,193522435891277),(476,9187564022332707479705),(477,9187518980838741319813),(478,14130714927699797540944),(480,103366240968851),(482,1040454673118060696),(493,1585329197751574557),(495,544992736026787857),(500,8892371093253319286929),(501,9335137996365679403184),(508,8560158544446727987336),(511,62129319952471),(512,227072774250575),(513,1031430430359216309),(530,12101528030948404568089),(531,1837528577726980174),(532,995397782834733202),(533,1139531116677685405),(541,1076465876877131958),(542,9445746396065931976861),(543,1153060607526084765),(544,139103322218702),(545,846776246755074181),(546,9663881225),(549,1585320401255981085),(558,8560329707621384003716),(559,67102135271649454511538321),(562,2292184664666116030800542027661329),(567,1085494519158989007),(568,1153027619625877520),(570,12987016787982040137745),(582,3800421121490753363990),(583,31433842382079911780335624),(588,1062975421308764301),(592,227056735281239),(593,495453140528119846),(594,1139543212379906212),(595,279807698139001511263187812377),(597,10920936392636995239961),(598,4169428079254102523912),(601,1337599328449191961),(605,1071984270166769830),(607,9335137994713458876569),(608,596759038729724023150615118005),(611,1121531563320287401),(613,609136625549358428175966994566),(642,37783101318059662709833774),(643,34156213156237182209867824),(644,124828343131201107447701574),(645,210014103363639),(647,9187564042126802657476),(649,9224493560170953719986),(650,70617752574672206731055840743775649868),(653,495449290693861407),(655,9335178538108174434461),(656,9187519006127508758660),(657,10920981424784978264089),(660,111225344837137533896097839),(665,70126220933327874010955926),(668,77380144848956864553672879),(670,39881505377466680951602715807198593159),(679,4169428084750654242847),(681,508963387104223273),(684,2064437),(686,1121528813735911607),(687,2743317007914340737572435157671175497289302175),(689,231451358846998),(694,1112516666678747300),(701,13577312604388663361577),(703,1867897),(712,1860078462707761255),(720,9076816018191838306482),(725,77682819084263437972709545),(729,9335137974922249576607),(733,74357793388417197140459718),(736,1031430430090666036),(737,139101174472756),(752,213856219611140),(753,62870636653085369849487502),(754,62870046294216368882516103),(755,62129319976991),(756,9445602263833949544608),(757,927853684095951003),(758,131957436039341),(759,222652312633348),(760,224851335888900),(761,9076622342513382047892),(762,463924094242054161),(763,31435871731111196889497625),(764,3800466176181140906025),(765,3547445),(766,9445602264933125587089),(767,3318029),(768,3579060199205053472785),(769,1261038134314082312),(770,1040432131183157383),(772,2213847999418284015624),(773,3449113),(775,3514649),(776,3547417),(777,3350811),(778,3547421),(779,3547423),(781,3350821),(782,77681785800844994575253646),(783,8855504620655411175605),(785,53332488495135),(786,3579091732647842619414),(788,3547433),(789,13577312605487772336169),(790,5111776359163658860515330700525736),(791,217707194990636),(792,792315780617812745034083524637),(793,222105241501740),(794,224854020571180),(795,16711950360),(796,1139536062601142440),(797,99516339626118),(798,5838921759),(799,1157563658806239297),(800,1139537711398125655),(802,3547447),(803,725166955476254736),(809,3547457),(810,3252549),(811,2064632),(812,3252551),(813,3318085),(815,3318109),(817,508958439301898281),(818,176477925023799),(819,117652106502169),(820,4058752127206559244329),(822,222657145061452),(823,217709342736460),(824,4169401060404111065148),(825,4169428079253095915537),(826,100615582834820),(827,9335160511064878801074),(828,53330676514847),(829,3449175),(830,66528037576735),(831,3514711),(832,463918594536169494),(833,103366241173637),(834,8523364136590958207135),(836,9335174025162362724533),(839,968374537346662550),(840,15100477464),(841,3800466176181140906009),(843,60479649857628),(844,508963389252026460),(845,3383655),(846,4169432591649152155686),(847,4169401060401426366472),(850,15034138649),(851,8191322758108935544991),(852,226505905635415),(853,218254735982601),(854,616563963479319867582147010585),(857,3481969),(861,544992733879058492),(863,8449478085502565605524),(864,9664012297),(868,15301812329),(869,544992736026787920),(870,103366375415941),(871,702645114888167556),(872,193520556703775),(877,83572547723273),(878,9335065917328211648672),(879,62870046294220767264604295),(880,1108009767241474203),(883,76473745654672370307825840),(893,106115557138606),(900,1153060604975915181),(910,1585335795895246877),(911,1040457422433755271),(914,210014305050718),(918,2031741),(919,66523205148692),(921,193520556818511),(922,1008906378532282399),(923,1474681),(946,6287802010311564353210281994895364),(948,8486511142351774924887),(951,25233924137),(954,131956831232041),(956,1867829),(958,34156213174255431157792848),(959,67103315944335515105476743),(960,1107989974220185750),(961,136905372786913),(962,210013029589023),(963,1585388571379613776),(964,391851652568784904),(965,3800466176179530096665),(966,869294245831483545),(967,3383639),(968,3383607),(969,118209782268051),(970,436879402975092761),(971,2398355985746165399560),(972,170427993677865),(974,1261055728110739476),(975,210014305050686),(976,544759509646406076895413289100),(977,436896996973273110),(979,99516071190662),(980,3383679),(981,436896996771946521),(982,1121523316177813670),(983,227056533880894),(984,130300450308196),(985,4169450606599632306256),(986,106115691282591),(987,436900847076171846),(988,193520556818449),(989,508963389252026448),(990,100616454529047),(991,9445872513900143747292),(992,53332488413215),(993,111225640025578959729721392),(994,3514721),(995,118209782145156),(998,508963388580478998),(999,1720428389808480311),(1000,619042261483807790925434208406),(1001,8412683671043752402969),(1002,1085494519158710445),(1003,70123933275810516003381286),(1004,1585329197751697495),(1005,135802303979668),(1006,106115355779241),(1007,175926222970928),(1008,105015240130715),(1010,131957436039359),(1012,98966515687445),(1013,9445872508951536042172),(1014,131957435981998),(1015,3320765255823988736044),(1016,103366241001619),(1017,9445872513898734166197),(1018,1613965),(1019,9076843046387410083975),(1020,1139547611433148585),(1021,104465886683271),(1022,86321931657268),(1023,84122639171612),(1024,34155954870292205112139807),(1025,105015844151461),(1026,9445872508949925167261),(1028,1139511323186667673),(1029,4169256927622238248980),(1030,495447640419844144),(1031,8892375584755768656008),(1032,9335052421375286984858),(1033,139103053660317),(1034,436900847076171798),(1035,62128917241878),(1036,77380587633869974691758132),(1037,175926223011895),(1038,4095641104608263618604),(1039,35737819283494),(1040,170428664832038),(1041,227053513662502),(1042,869298093920936096),(1043,85770296369245),(1044,1819630178901958709),(1046,77380587638373577205080233),(1048,3449161),(1050,4169432588352093732872),(1051,34156213156237184021954608),(1052,16711606296),(1053,20871757886),(1054,51681207705638),(1055,626467786025566779028117192836),(1058,139100905971886),(1059,1139547610426122409),(1061,103366375415972),(1062,100617461989524),(1063,15033630807),(1066,495449291633590334),(1068,1396146123605008409),(1069,1157563658807017569),(1073,1139511323186667653),(1075,463918594066292761),(1076,210012559826975),(1077,66528037576798),(1078,3579091739246523301948),(1079,193521630584924),(1080,3514697),(1081,74357793388417197140197542),(1084,1474685),(1085,1153027619291390109),(1086,140754200436967),(1087,193520556679197),(1088,218254266122244),(1090,77380587534779238487335080),(1091,1139510222534189209),(1092,1085497268072390820),(1095,117658348167263),(1096,1153058410315260133),(1097,9076653868811292082326),(1098,532369531816794499237045960839),(1100,1040433780048076967),(1102,4169401048307872243732),(1104,1044961022799282325),(1105,3837359667078345818120),(1108,12101573076290526978065),(1109,103915996954781),(1111,1139534413736255647),(1112,77380587593332633128894628),(1113,1139547611433074881),(1114,4464580488032411901977),(1115,180871340654600),(1118,92368640614409),(1120,14362542177),(1121,2287643984011888607240),(1122,103372345096056920938913879),(1123,1121500773102297223),(1124,2398355979149095649300),(1126,14943123723544997019654),(1127,75564874335441879278280861),(1128,125355600879656),(1129,103366240837765),(1130,2398346971949840908296),(1131,153934379556886),(1132,2064505),(1133,1867901),(1134,9445872513900143747260),(1135,16108011631),(1136,1139547611433148645),(1137,1121527164602982497),(1138,7010483411371250794591),(1139,124807187701924),(1141,124806717800596),(1142,8892371100950437871782),(1146,13208364209916567281702),(1147,1116992773750194263),(1149,81921736777753),(1151,1031423832416747653),(1152,140754200355045),(1153,1107986125795221654),(1154,9335183005420965167254),(1159,9076662876011016405140),(1160,131951059410985),(1161,227054990180374),(1162,9445746381770133438623),(1163,85772108734599),(1165,139101174472878),(1168,139103322218524),(1170,125355601207437),(1171,1121500773102297238),(1173,68916889154720540321357977),(1174,12101573076292473487368),(1177,106115355779217),(1178,1787959290313760772),(1179,10603716663),(1181,1031423832416821381),(1182,210013231210558),(1183,1139540462862303411),(1184,1441214007528095785),(1185,2031844),(1186,217709812637772),(1187,53332622934078),(1188,1396149973036507155),(1189,968380035039142047),(1190,1720435537305067551),(1191,10921089541962830520356),(1192,1463717709329129476),(1193,1823973793681547270),(1194,3137817),(1195,2064612),(1196,103366375415956),(1197,1139542110049312935),(1198,10920940888539839889433),(1199,475422778704764485921533329460),(1200,19647295278696244109811718),(1201,1139516820879220900),(1202,945814603091556729632995000364),(1203,6653437518339196800118881595228166),(1204,77380587498732848476881044),(1208,53174799185879753336284697128371142662),(1210,1783487578738401321),(1211,1139540462862303419),(1212,968378385771700374),(1213,544992731194376212),(1214,1819489987679600669),(1218,1540278906014588953),(1219,210560839303228),(1220,1860034479222349849),(1221,227053312335894),(1224,9445872508951535780027),(1225,9076883578782177681577),(1227,1085494515534733448),(1231,222657614962764),(1232,113949818828313847023517751),(1233,74959230527719588823228471),(1234,25233924209),(1236,1441214007528112169),(1237,292768064666525718),(1239,9335137996365948010660),(1240,67102393472023290648313991),(1241,153933305790481),(1242,8560081976655523029127),(1243,7121289985950399848601),(1245,1396163717603188761),(1246,1135039063399170237),(1248,210014103412791),(1249,9335137994716411764893),(1251,8117436686676624883865),(1253,9335137994716412084412),(1255,1108001519562055830),(1257,139104932995303),(1258,7564052382712339865754),(1260,131957436039345),(1264,71335183677961894102401192),(1266,131956831363177),(1268,1540284404713578521),(1270,1031424932129742981),(1271,31133566534276585739247638),(1275,210014103674967),(1276,1261030437329993745),(1277,53199193144132843315757192),(1278,15033098265),(1280,9076798001593970114583),(1282,4990064567963310287404147288637574),(1284,6235720156976914792583),(1287,13691822245),(1288,1044931881915957381),(1291,139104932995301),(1293,10330568524684251570196),(1296,1139547611097505980),(1297,6004316231099598000573751083728900),(1298,131956697145449),(1299,188022327271455),(1300,626467786025566779028117192839),(1302,193520556818509),(1303,16711868440),(1304,16710811672),(1305,141303955292272),(1309,85765463941141),(1310,8560329705974398263431),(1311,8707908163813707972805),(1312,117661570228361),(1314,227056735281214),(1315,89464975227449398050234376),(1317,60480052535383),(1321,1842007985816510510),(1322,227056064118871),(1323,1697913688730034217),(1324,37782252628212986168188974),(1325,135802303979684),(1327,4464580496828169379881),(1329,62129319977047),(1330,508963389251911711),(1331,2398346971950914674708),(1332,17531453733450004876681220),(1333,210013633912911),(1334,19647184611749197334495236),(1335,210014103412795),(1337,13577312605488242360365),(1338,227056735281246),(1339,222105711403052),(1340,886420382019098321365909422143),(1341,544992736429457495),(1342,13691822217),(1352,9076667379610442629270),(1353,108202919607636518030991401),(1354,9445872502354197463197),(1357,111225344837137533896237097),(1360,1031427681043259561),(1365,9335079445720085209256),(1367,76473450434699699634307231),(1369,1107986125795016852),(1370,9187564012436163182725),(1371,9187518997881305768086),(1372,140754200354985),(1375,74357830281905344559308966),(1377,53332488675350),(1378,9335178533710396661980),(1379,9445872502353861918877),(1383,815247201072816281),(1386,2031669),(1387,846776247426293908),(1388,815247201408360596),(1389,76171182117838041390874756),(1390,1044961020249284777),(1394,1585329197751697425),(1395,4169256927621164466193),(1396,9335092958717990576297),(1398,139100368904339),(1399,15680241429891131383856),(1402,1121523316176773159),(1409,4169401061502011777044),(1410,4990064567963310287404147288637573),(1411,1842034374364053553),(1412,1139547611097522405),(1415,1474661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695529,get4 s2695529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0402a824f03c5 0x1d4c26d80c70312 0x28bc3ab87d30e56 0x1c600a8019005a) (w 0x9dc366808f0df5 0xf7422a8624811f 0x3f406385870e26 0x643ab8015145e)) (q (w 0x1f1c038808f0e56 0x107a00ac731005a 0x22c3988015010e 0xb60458750802b) (w 0x10a409d4015802a 0x22e43e801480e3 0x85c2ab8a110011 0xb400a84ef0102))) (q (q (w 0x23e39887930116 0x17143a680190111 0x22600a808b0ba6 0x9dc1dd82df0011) (w 0x27639881c30f26 0x23e3428577011d 0xb400c800110f1 0x1cc441c801911a2)) (q (w 0x1cac04e818c8143 0x2200cc7310032 0x3cc07c83410482 0x542778ab70e1e) (w 0x1c3204ec7310386 0x640a3809d011e 0x224398802d0386 0x22c2e2875b0142)))) (q (q (q (w 0x17143ad4015802a 0xb6460802c8033 0xb4044c0870e61 0x1bfa00ac01507fa) (w 0x13bc18a402d8c76 0xe24514408b8b12 0x12243f6853f0996 0x2762a88494811f)) (q (w 0x13cc24483470a41 0xf7422782d08143 0x4bc05040c9802a 0x3b627985a511b6) (w 0x28c2081c5850e56 0x106c3ab87510192 0x40c377875b13a6 0x131c05088da8193))) (q (q (w 0x40e423875b0b12 0x1d04423875b10f2 0x1ea44e040c98192 0x167c14085128217) (w 0x46631b8750822f 0x1caa08fc6830e55 0x3242168587110a 0x952097c5c91202)) (q (w 0x1ea4513870d02d6 0x543ec868b0f1e 0x2c3c2e484190232 0x24043ab8753025e) (w 0x28c43ad85c913a6 0x4e646d812f8e82 0x27641cf80910d81 0x27c3918757003e))))) (q (q (q (q (w 0x2b6c4fb83c70076 0x281400187f70c5a 0x13ac47182150a4a 0x16240fd81390912) (w 0x11ac0648015052e 0x16943a084190232 0x23a048c6ef025e 0x5414b85890a76)) (q (w 0x69c462408f89d6 0x113c369867b107a 0x160c379830b0f9e 0x24408c80150de2) (w 0x2442d2863e825f 0x1b7a09cc9010232 0x1b94386814782d2 0x2f4300863d0fea))) (q (q (w 0x281409c85510aaa 0x122427588e31202 0xa5c2c487230ea6 0x24408c80c9002a) (w 0x56c06d412f825e 0x526147872a8273 0x10642c1812f1461 0x8442f6412f8dde)) (q (w 0x198c3ab415393c2 0x28c422789d302b7 0x1c8c00a80910232 0x246064812f0eb6) (w 0x276429f82390125 0x46616d83768193 0x1d0a097c2890d51 0x12ea08cc7010232)))) (q (q (q (w 0x4391416986f2 0x1d9c00087268313 0x258449089688323 0x60c0d681a90592) (w 0x2ac0f1848f11aa 0x26ec00a41a981b2 0x286c30387910122 0x236c3ad85c70352)) (q (w 0x2b6a0d4c757049e 0x6b624481cb160a 0x70e0cf81c901b5 0x4242d181fd0081) (w 0x2b6c13d838b0a26 0xa5c31684890012 0xfca020c589002a 0x4f62f5813d00d2))) (q (q (w 0x3220e4c52b10a9 0x12241cf838f013e 0xa8457a89848193 0x1b6436986450cf6) (w 0x24406c830b1382 0x1e0c20f41db802a 0x4e20eec091020a 0x1d0209cc4eb0912)) (q (w 0xa2c3d0811903b6 0x57c08483fb0a26 0xe2c04f8139000e 0xf1c01d85250fca) (w 0x72c0d682a5007e 0x11f43ad80a10c5a 0x24042e3848508fe 0xa5c2c4841f03ba)))))) (q (q (q (q (q (w 0x1cac0488105002a 0x230a003c27109d6 0x12dc0d385751402 0x1e0c3a8403b8976) (w 0x1cac26f80550352 0x24400a87530e9e 0x171c4ab403f8ea2 0xfc39184f30b36)) (q (w 0x1c13887410ea2 0x10543a140078b12 0x26f414a403f8e8a 0x67c4508139092a) (w 0x18b420483790082 0x2ae455589568083 0x1cac00385d51202 0x10420f40078ea2))) (q (q (w 0x41400a82970b12 0x22c003846b0122 0x24042e484eb0912 0x2440ea80010e56) (w 0x106391872b000e 0x10602081030e55 0x102045c4371585 0x11ac0488105109e)) (q (w 0x27f40484041800e 0x16f204fc00708d6 0x58c45e811312aa 0x50c22484690156) (w 0x1494370841313aa 0x11bc1c7831d1156 0x1f540ff82790b42 0xf447185370e56)))) (q (q (q (w 0x244082841f06f2 0x5414b800708d6 0x28624484ef0b12 0x15c446787950e19) (w 0xde43d681a70142 0x107c13c88ab002a 0x7fc2358091020a 0x238c29b872b0faa)) (q (w 0x1b8405440a1800e 0x132c20484110012 0x9e42d081c30142 0x5414b858903fe) (w 0x1cac3ea848909de 0x244082841f08de 0x1c471853708d6 0x244003872b0312))) (q (q (w 0x1ab43ab40a1813e 0x1cac39180a98002 0x242081c0070122 0x238c29284e503c2) (w 0xf142af4109800e 0x94432386e30192 0x2534385842b0212 0x13ac471801f0a4a)) (q (w 0x1d2400080550912 0x162420f81030e42 0x4cc235872b020a 0x10400a82970122) (w 0x1043a0401f800e 0x324054872a8193 0x2843918091000e 0x1ab4048409f813e))))) (q (q (q (q (w 0x104076874c8143 0x27c39585890ff2 0x182c301870c8153 0x1fc416483370c9a) (w 0xdc20f800901ea 0x264c4cb8ab5008a 0x16242358105037e 0x2a418580910e56)) (q (w 0x3b6003809f002a 0x13cc00481c502d1 0x181c22487ae8207 0x11401981130a66) (w 0xce0e2837903e2 0x14942ab80458012 0x30c05d841f0206 0x4140768ad90156))) (q (q (w 0x1cac2c4859b08d6 0x54054830b0122 0x2a6003809f09e6 0x12240cb809d11c5) (w 0x1624395859b000e 0x28f420f409d89e6 0xbec2ee40ed8c76 0xde457680088213)) (q (w 0x12f40f88a410bba 0x6fc116853b1422 0xa3a076c0ed15b2 0x31c02141098212) (w 0x79c4ec88c9079a 0xa341858033047a 0x18ec20f885b05f6 0x12c425781090156)))) (q (q (q (w 0x5429280ed0aee 0x166c020846b020a 0x27c27985890e56 0xce04880070152) (w 0x30c05d8103083d 0x11ac3958091020a 0x15dc0848043800e 0x11ac01981198102)) (q (w 0x1cac2cd8041000e 0x2a404f84f30b12 0x1f42019c0410e82 0x18ec19583cb01f6) (w 0x15bc11b81090a7e 0x40a04fc5750aee 0x23ac0ca841f01ea 0x24408280810086))) (q (q (w 0x1cac279800708d6 0x2ec022841e8087 0x155c56c80ab0186 0xcac02185250a6e) (w 0x1042358105052e 0x1cac2cd80330602 0x1c00a84f30b12 0x27c20f40438122)) (q (w 0x166c021811901da 0x5414b858909e6 0x11ac3958091020a 0x10e0198041000e) (w 0x41420f83fd0311 0x10c003846b0e56 0x1c47180458122 0x36400f862c8103))))))) (q (q (q (q (q (q (w 0x5640b188bd1186 0xf341e5803d034e 0x1f943f68873057e 0x114244832b0876) (w 0xc042c48081046e 0x10404880430066 0x11200fc015052e 0x143a00fc01f09d6)) (q (w 0xfd420f403d8286 0x58c45e8112808b 0x143c01e89d50156 0x12242898045071e) (w 0x244003846b020a 0x7c00a82970656 0x1cac13c80410086 0xcc15f82c1056e))) (q (q (w 0x1162c18190807b 0x270436c8611007a 0x1cac29285350876 0x5414b809108d6) (w 0x1040198043003e 0x11201ec0070192 0x11ac395803d11c6 0x1d6c00380430122)) (q (w 0x119c45e803a807b 0xe3c1e2853507d2 0x171414c843f083e 0x1cac0828589007a) (w 0x244180800708d6 0x5414b832b09de 0x1040198043003e 0x5401983010f56)))) (q (q (q (w 0x24200fc0070122 0xce003846b0d4a 0x1b6432980a5066d 0x543ad830b1382) (w 0x238c2928041003e 0x2c243ab403b800e 0xff400080a10076 0x1c39580910066)) (q (w 0x639180410e82 0x150c04e88db1465 0x427985890b36 0x1d0c07187488067) (w 0x181c09a810c8077 0x364144812f0c96 0x114c318403d8616 0x1a2c1ed847705ba))) (q (q (w 0x1aac45140438c96 0xb3421a83570c5e 0xcdc318824b048a 0x1e444a484d90fbe) (w 0x10c3d4893d0726 0x24d2022c30b07ba 0x2061b8811106b6 0xf6c33786590d56)) (q (w 0x1944418860b0f8a 0xe4c49e80450c9a 0x10c3c887a91292 0x1d743b084d907ba) (w 0xf6185849d007a 0xf438080e30e09 0xf74021403b8076 0x20c43058080807b))))) (q (q (q (q (w 0x136432686590d56 0xf6c3a980450cde 0xe4c3c8894907ba 0xc2c01e87a9127a) (w 0x25f406a88cc8087 0xcdc1228563008b 0x1a3432986110fbe 0x1e444a480430d2a)) (q (w 0x1bfc519830b007a 0x11ac2ee85a5093a 0x166c019803b07fa 0x7c00084f30b12) (w 0x5404880070082 0x16aa00fc0410e82 0x11ac2ee801f0912 0x1cac2cd8041000e))) (q (q (w 0xcc00084f30b12 0x1e00282828003 0x1d3a00fc5870001 0x4140008285008e) (w 0x28fc05e40338122 0x1eb201dc4eb0912 0x20fc20685191132 0xcc1c588110076)) (q (w 0x29c2bc84eb0912 0x41428283000a 0x1d02002c015052e 0x8e420681610372) (w 0x1f942dd85c90592 0x145c2d885b70a7e 0xa0c0518005071e 0xa5c2c48573014e)))) (q (q (q (w 0xcc00a8001050a 0x1647184eb0912 0x181c3d489c10e81 0xb2c01781b6807b) (w 0x1f7c19b8821040a 0x270436c86530c8a 0x87401e87410616 0x54c29f81d5108e)) (q (w 0x1433b838f0a2e 0x24400a8589093a 0x238c2928001050a 0x1601984eb0912) (w 0x1d5c37f82d30ce1 0x5442387410616 0x40028813085a 0x20fc0038512807b))) (q (q (w 0x10244f085170b52 0x162429f85bb03f2 0x41428015052e 0xf427584890066) (w 0x2c243a888e3000a 0x1d42002c033082a 0x7f420a853f11c6 0x160198b09000a)) (q (w 0x66406d801b0fad 0x69c38f83f70012 0x12dc04780150f5a 0x2440828415078a) (w 0xcc27584890b12 0x2c240028001050a 0x12dc04788470e82 0x2440828415078a)))))) (q (q (q (q (q (w 0xcc27584890b12 0x2c240028001050a 0x1fa40b18444800f 0x190c307810d0222) (w 0x31c080829f02ba 0x45c2898413057a 0x1c7c2cf80070dc2 0x23c1e583cd03fe)) (q (w 0x12dc28c81a70466 0xe241e2803b0f5a 0x12242758b09000a 0xa1408282970b12) (w 0x105404880150002 0x7c3a940058066 0x20c3684005800a 0x442003c455062e))) (q (q (w 0x16140004015888a 0x2b92000c0050eb6 0x1caa002c9f90562 0xbac146401f85da) (w 0x149c28d4033833a 0x13405a810e8077 0x10622a8220807b 0x1caa021c10b0d79)) (q (w 0x9ec3954047924e 0x574106808c8103 0x236366872a8107 0x176c35385710b6d) (w 0x1072047c4210652 0x1cdc1fe8595072e 0x1af43c78a270e1a 0x2c2bf40918b2e)))) (q (q (q (w 0xbca04ec0910e62 0x134c45a409f8b9a 0x98417440a186d6 0x10f41c7880500da) (w 0x5c41f785cb155e 0x1aa051c1331242 0x1ed413485e302aa 0x4fc3ff842080d7)) (q (w 0x1d642c0872b05f6 0x4a4215843d0b8e 0x29e0b881331242 0x8a43f0851d011d) (w 0x49c2f28093006e 0x50431d87ff02aa 0x1ac39582fb028a 0x1b40b881331242))) (q (q (w 0x2b5201bc47d0b8e 0x15c04a406b8b8e 0x2fc13e813f024a 0xbec099892102e2) (w 0x13fc299408f80f2 0x1641d781cd0016 0xdd407d853d079e 0x1e4047842102f2)) (q (w 0x1ac3958037071e 0x173c2e3848308fa 0x3ec0af803782e2 0x9cc0bc848700e6) (w 0x24840b884610856 0x108202cc0a30266 0x1ae2e3847d1362 0x1b400081470841))))) (q (q (q (q (w 0x118c1ff838f0eaa 0x9cc3a787570892 0x121c01b806a80db 0x24840b8827300da) (w 0x1cac02c80a30266 0x120c053405980e6 0x1663958059087e 0xbec02c863b0249)) (q (w 0x16609989210e56 0x1ac21e806d090d 0x28c099892102e2 0x11843bf406b80e6) (w 0x1ae039817100d6 0xdc243846100d9 0x24840b8806b014e 0x1d5201bc0a30266))) (q (q (w 0xc0432087310d02 0x5743a780c701f2 0x9cc094842b0026 0x11ac039803708f6) (w 0x4e02c828502e2 0xba400b80770105 0x2428f8069027a 0x1674018812b0eb2)) (q (w 0xf9c23d82730bd6 0x24840b883ed0906 0x4e00980a30266 0x171c3ac858100b1) (w 0x5c40998921090e 0xffc3aa40138026 0x1124230874f0c82 0x11ac02c82850026)))) (q (q (q (w 0x1caa009c0a30eae 0x1e343954017831e 0xde146872a8063 0x1caa02cc2910e55) (w 0xbac39540698f02 0x1b6149872a80d7 0x1caa03bc2950e55 0x2e439540798186)) (q (w 0x23e060872a8107 0x1caa049c1950e55 0x9e4395409584ee 0x29e172872a8147) (w 0x1caa054c2e70e55 0x67439540b9832e 0x2f60cf872a8177 0x69205fc2850341))) (q (q (w 0xbec39540c1850a 0x32617c872a8187 0x1caa06dc3f90e55 0x17cc39540e39096) (w 0x3ee431872a81db 0x1caa080c84d0e55 0x1c24395410391a6 0x42e422872a8213)) (q (w 0x1caa087c90f0e55 0x23fc39541179206 0x4962fe872a8233 0x1caa093c8e70e55) (w 0x3d4395412991d6 0x4ae4bc872a81eb 0x1caa097c1d90e55 0x2564395413592c6)))))))) (q (q (q (q (q (q (q (w 0x4f64a5872a8273 0x1caa09fc95b0e55 0x8ec395414188e2 0x516463872a8287) (w 0x1caa0a3c2f70e55 0x24ec39541538fe6 0x5663d3872a82ab 0x1caa0aec9c70e55)) (q (w 0x270c39541618fb6 0x5a652d872a82c7 0x1caa0bcc9ed0e55 0x20243954189920a) (w 0x646495872a831f 0x1caa0cacab30e55 0x1b7439541979542 0x676197872a8333))) (q (q (w 0x1caa0cfc6890e55 0x15b439541a1959e 0x6a6443872a834b 0x1caa0d6c4bf0e55) (w 0x2b5c39541b795d2 0x70e56e872a8373 0x1caa0e5caed0e55 0xa1432041cd8c72)) (q (w 0x76e2d9872a83b3 0x1caa0b3c1670e55 0x73c39541dd8762 0x78630f872a839f) (w 0x1caa0f1c4030e55 0x117439541e7872e 0x7f631d872a83f7 0x1caa100c3ad0e55)))) (q (q (q (w 0x1304395400b8016 0x84e347872a8423 0x1caa10bc4430e55 0x974395421984d6) (w 0x88635f872a843b 0x1caa0d1c1a30e55 0xe84395402d805a 0x8de1e0872a8467)) (q (w 0x1caa11cc3b90e55 0xcc395423b8faa 0x27604e872a8067 0x9063ac80010ea9) (w 0x1d8a12ac2b30e9d 0x127c1ae425d91ee 0x14602883a284c3 0x29a2134c8b71259))) (q (q (w 0xa6c188829f0f32 0x6162558187030a 0x9ae0d98245103d 0x2d4026835904d1) (w 0x252428587650fde 0x114c26787910f52 0x149c1ee8855089a 0x1514529842684d3)) (q (w 0x1a2c357833710de 0x92c22982690c96 0x133c135850710aa 0x9a61ee830b0a4e) (w 0x9ae05180a700d9 0x17a139c129092d 0x28b44b2405f859e 0xc2c048874084eb))))) (q (q (q (q (w 0x1d5c171872284ef 0x90436484e109ce 0x1d3c04885cf0eaa 0x170c0a442798482) (w 0x1d5c270809c84f7 0x1c3405081db0eaa 0x15f4120409d8c7a 0x37c4f740a18e4a)) (q (w 0x9f6269859683b7 0x482141c2d31355 0x134429383e304a2 0x30c3fe81488243) (w 0xa2606388e4850b 0x14a20b9c173039d 0x14e408541cf8486 0x78c154428b8b5a))) (q (q (w 0xa3e3e3812a851b 0x1e7a148c4550625 0x3bc08e4293930e 0x9142a6429580ae) (w 0xa66229846d0fde 0xaca14dc5810d21 0x1d3c4338723115e 0xa6e12080d30536)) (q (w 0xa6a14fc7a90a15 0x28ec377429b8b02 0x105c0f382548543 0xf8425642558536) (w 0x13ec240819e854b 0xa943ab809d0eb2 0x6640c086e5088a 0x9e406c88670e46)))) (q (q (q (w 0x954377829b0e9e 0x130c0e186c8813b 0x1c8a0cfc4e70e46 0x520e1c6ef11ae) (w 0x1bbc0e181990302 0x1d640cf8255076a 0xa6c2e1809d082a 0x3440f3870c802b)) (q (w 0x95414d86ef002a 0x276040827a802b 0x1d3a0ccc09300ed 0x258419b41c38c7a) (w 0x1b9400986ff0f3a 0x262c32586071366 0x6d40d9830b01b2 0x1c343a7836b0bee))) (q (q (w 0x132400a87410386 0x1d4c31b85950482 0xdac54941b59286 0x159429284e90eaa) (w 0x1b942e583ef0ac2 0x93c12687570f62 0x6d424585a5047a 0x1dbc35e869b09ce)) (q (w 0x1d020e1c0150e82 0xcec0f3c0150616 0x1dbc36386530386 0x1bba0e1c0150e82) (w 0x262405c81fb042e 0x11020ecc2c903b2 0x172c4e588dd105a 0x1d5c2e582e2849b)))))) (q (q (q (q (q (w 0x9e626984e10eaa 0x13b413b81d9066d 0x1b1c32986bd08d6 0x76600a87410b2e) (w 0xb2412684a10ead 0x7643aa81e7066e 0x165c36386bd0ca6 0x1d040e1872304f2)) (q (w 0xe020e1c1b5002a 0x17bc04b41d981b2 0x15f437c40978546 0x65e0cb872283cf) (w 0x32e06580d50bc1 0x1822126c8270eb5 0xa1a025c0b50096 0x43443f804d126a))) (q (q (w 0x9de30787c50226 0x9e61c4838d088d 0x44c24f8aef0c19 0x134402a889d06c2) (w 0xef42df429b849e 0x2407982d48547 0xa72152c145008e 0xc2c14942b59076)) (q (w 0x7ce0f987228527 0x1d4215bc01f00ed 0xa3a15ec74f082e 0x170c46c428f83c6) (w 0xb062bb8148857f 0xada165c0b90e45 0x20402c42b78ffa 0xd0c0af42d18106)))) (q (q (q (w 0x3aa0afc07300fa 0x46c09c40eb82d6 0x173410c42d98b86 0x1cec3e087168433) (w 0x57e0be815e85b7 0x85a04ec0830139 0x12442db4217817a 0x28c16286e1006e)) (q (w 0x24cc0ab8407081e 0x1f4039815f0686 0x170c10b800901de 0x1ce0be8219013a) (w 0x47c49288950345 0x1ba0d1c09501c6 0x15c03e833100ea 0x1c2001c17d0006))) (q (q (w 0x40c00e819101d6 0x5dc3fe80090402 0x474488894e803b 0x18a400e80ef052a) (w 0x28c0c1876f0d8e 0x1ff40bb82850352 0x7604e85c30e46 0x18a44388a4712cd)) (q (w 0x1b1c362865908a6 0xf743b7838510d6 0x1d5422a812080af 0x4ac16f870d0602) (w 0x15c3988095027a 0x9c372891100a6 0x78c0d140278eae 0xe49983490006))))) (q (q (q (q (w 0x57c03984490f0d 0x1f1433e870d0282 0x11ac0e6876f0d8a 0x1d5c1ee80ef0e46) (w 0x5f40014057810a 0x3bc37f802700ae 0x742e1872308d6 0x1d3c15e857d0eb6)) (q (w 0x1dc05e857e8007 0x170c00181590012 0xe2be875b013a 0x10b40be83df0dc9) (w 0xc2e682190466 0x1d6c2e182bd033e 0x6b42bf40038afa 0x76001857d0eb6))) (q (q (w 0x66400480ef1411 0x237a013c09d0b86 0xf7428d857f036e 0x13f202bc7570e1a) (w 0x5c06d81e9038a 0x1cc2037c05b136e 0x5ac16c805780ae 0x1ce2e0857e80e3)) (q (w 0x146409384990435 0x170c4db806f002e 0x1bc03987dc80df 0x2407781dd00ae) (w 0x2740388027011e 0xc00e88d90b2a 0xe3ac82bd0e9e 0xd4c1a680a31005)))) (q (q (q (w 0x5dc15b8031003b 0xc60788116804f 0xe3a784190005 0x15e00183fd0839) (w 0x642037c5730291 0x1c32038c13b0852 0x205a039c75108a2 0x1c343ab873101be)) (q (w 0x90203ac0030ea2 0x4bc03a407d846a 0x10dc16d40758eb6 0x1cf2042c76b0e0a) (w 0x1c5204ec7190f0a 0x274000873910d2 0x1f1441387d8813b 0x113c531809d0dae))) (q (q (w 0x116c3b4409d8006 0x2743b687110002 0x4e403a80850006 0x26d203ac0750afa) (w 0x1f7400488250b32 0x9c0bb81990372 0x2160a480a3046e 0x5dc03b892500e1)) (q (w 0x4c41d5815c80e3 0x85c2cc8adb0716 0x8dc051808500e2 0x5dc16085d90292) (w 0x1cc2013c075004e 0xc013812f0566 0xff42be825c804f 0x1d6c20d81390006))))))) (q (q (q (q (q (q (w 0x9e013817f033a 0x9c0b5819d12ad 0x39c03d861c80e3 0x2ec110800903fe) (w 0x28c2f48081042e 0x9c0b580770292 0x298c120402780e2 0x165403e875680e3)) (q (w 0x9e001802700ae 0x7202bc7350e21 0xff420e81490ba6 0x7601380770006) (w 0x1c6438384370f81 0x15c2be80758e7a 0xc00e816b02ee 0x268c3b6407b812a))) (q (q (w 0x2374216857f0e7a 0x1ec3ad85cd0b6a 0x5ac013806f012a 0x1be0a48003003a) (w 0x1c3439881af03b5 0x16543a982310482 0x9344a3407b8e46 0x8e403d407d911e)) (q (w 0x5ac03784c7042a 0x9c0b08003003a 0x15e02b8002803b 0x175c2f480a30291) (w 0x1dc013801d02fe 0x742e18656803b 0x1ea405040278836 0x209c22784750d16)))) (q (q (q (w 0x1d6c00f80030dca 0x7401387510b86 0xc0403e805680df 0x1bc0be8143024a) (w 0x170c00f800307fa 0x1d5a02bc027003a 0xecc3da835104be 0x15c00e806b02d6)) (q (w 0x1ae15f801c80af 0xff403e89370e61 0x7c00180570ea2 0x76013801d0b86) (w 0xc46f8a4b0481 0x1d6400e85d30002 0x76013875100d6 0x414013c8390eb1))) (q (q (w 0x236200ec06b003a 0x95446c405782f6 0x106c3ac80570e62 0x5f42fa86e480af) (w 0x1d5c2be875b0432 0x1d443ac8a63089e 0x862035c00300ae 0x872037c01d0236)) (q (w 0x1f04386816b0316 0x113c3ab806f049a 0x15c3a887fd14c6 0x1ac04387310006) (w 0x7143b84057803a 0x9b440781f10172 0x2892035c05b00ae 0x1c8c03589e503f6))))) (q (q (q (q (w 0x23c26e84e70012 0x1ae261801d0106 0x181202dc05b0e45 0x24446c406f812a) (w 0x1cc4001824100d6 0x56402b875500de 0x298c3a74003803a 0x762ca82410832)) (q (w 0x21c39880150ea2 0x285c3bc40578eb6 0xc3ad80570eae 0x15c2c2800280af) (w 0x1ae0f7872280af 0x1d7a037c395043d 0x5d402e407b8002 0x1f63fc872280bb))) (q (q (w 0x73a040c2810259 0x1354334408589a2 0x2462d7828a810f 0x1c8a04ec4fb0e45) (w 0x99c39140a184c6 0x5e00b87228173 0x1c8a06dc2570e45 0x13e439140df84da)) (q (w 0x3ae27b872281cf 0x1c8a078c4ed0e45 0x9bc391410389e2 0x48612d8722823b) (w 0x1c8a092c2590e45 0x18c391412b83ca 0x186030872280c7 0x1c8a049c0930e45)))) (q (q (q (w 0x6f4391412d8376 0x4ee0df87228263 0x1c8a0a1c1930e45 0x7ac39141498382) (w 0x5760f4872282b3 0x1c8a0afc1f10e45 0x7540e8416183da 0x2fe0ea80be82d7)) (q (w 0x125a0bac1e300d1 0x2742cd41778596 0x70c3a8417d8ba6 0x4840ff417f87fa) (w 0x8a4154418b8172 0x34415a4191825a 0x24c03b40d1862e 0xc2c141408f811e))) (q (q (w 0x7cc0e9806a8327 0x676267869c8333 0x149c34d8a791489 0x68e1658100833f) (w 0x6b6155820d02b1 0x6de18685310b7d 0xd40ff801703e5 0x4ec55f40358262)) (q (w 0xfac50741b98206 0x15bc0c58493135e 0x14343f587bf0576 0x5ec39841bb81d6) (w 0x22c20dec741002a 0x24607582cb0122 0x842012c025017d 0x126a05fc50d0016)))))) (q (q (q (q (q (w 0x1ba20dfc0eb0596 0x5620e0c6f51366 0x50c24a4035806a 0x5c07141c58a32) (w 0x394041810e839b 0x52407f821281cb 0x73606481cc821f 0x220e7cb07070d)) (q (w 0x48401a81f300c2 0x3ac3fe81a104d6 0x23d20d0c2cb05a2 0x69c0ac41d1834e) (w 0x75609081f283a7 0x76e153820d02b9 0x22840ff80a300b1 0x122411d82cb0372))) (q (q (w 0x28c01b41038206 0xe940f080768373 0xb2c24a84971142 0x22820eec48901e2) (w 0x7f410041e1824e 0x7a605185a083cb 0x288a0f2c01f03c9 0x3406581070c32)) (q (w 0x32e1278308801b 0x48a0f5c30312e1 0x48e0a6814b0132 0x2a6a0a5c12d1235) (w 0xc643f7414d87ba 0x114c0e441ed903a 0x194c2fd82028393 0x88c30b812283df)))) (q (q (q (w 0x14c40f6880d0db2 0x14bc42a412383ea 0x2da0f6c45307a6 0x29aa05bc6950d46) (w 0x114c23b868b0f52 0x194c41441f187a6 0x37421c80b70cbe 0x7d62c5807c816f)) (q (w 0x11343dd41fb8eb2 0xa8a05bc3dd016e 0x273c353420187ba 0xc04185873101fa) (w 0xd9410082038b16 0x1ac4386883106fe 0x1df42a2844908aa 0x16941ee80b70736))) (q (q (w 0x237c3ab82410266 0x2de3ac81fb0002 0x80612084cf0ead 0x2da109c4cf0de9) (w 0x194205bc1fb0402 0x19a0fdc81b04ee 0x43446685ff0132 0x184430a81ef1052)) (q (w 0x1a54024804d0ca6 0x2cc5738477067e 0x1cc2024c3dd05a6 0x1d5c12080270526) (w 0x1d640fa86ff05a6 0x29cc14c404d816e 0x193c3d486b314de 0xf74024804f0c96))))) (q (q (q (q (w 0x1342678431086a 0x237c37f82410eae 0x1d6400080b703ea 0xb4c332881a8093) (w 0x13e073859a809b 0x224a024c0490ab1 0x942494067864a 0x14343df856f135e)) (q (w 0x2bc0178096804b 0x194c30886290a46 0x53439886b91072 0x1d5c268824f0aa6) (w 0xbe12087590092 0x154c398829b1071 0x1d64024802f0eae 0x285c3a9402f8482))) (q (q (w 0x16143ac802f0eb6 0x13d4012402f8b0e 0xbc13840258b8a 0x943bc402f8eb2) (w 0xbc3a0809f00fa 0x1262ac842d0b16 0x27ea04bc4551605 0x8ac1444099824a)) (q (w 0xd3c37284650f66 0x16e4191820f0a02 0x134417a8ac702ca 0x114c28a860c813f) (w 0x10d42188b030226 0x1541ee86ff1476 0x27c532870c816f 0x237c26883dd016e)))) (q (q (q (w 0x421682410eae 0x1d0424585c90b4a 0x162c027802f0092 0x12601787410b92) (w 0x1de204fc5270545 0x1263a886ef0092 0x156205bc1af0309 0x442024c7590092)) (q (w 0x1cf2086c6ab126a 0x1d2c007801502f6 0x12420a8049005e 0x3c20c8758801f) (w 0x142c0288206801f 0x1b5c35082250c22 0x9dc41b86950d6e 0xf74059852710de))) (q (q (w 0x12622a8698805f 0xc84154814b0695 0xf5c23c405181fa 0x24d432889450f8a) (w 0xc2c4d5833710da 0x6bc0cd862a824b 0xd320a5c4e50a4e 0x9440a5414d8f6a)) (q (w 0xbc3b9405380a6 0x161c37987710e06 0xaa2017c0010ea2 0x3f419080510256) (w 0x13c20a802f0e62 0x162c2e4859b0986 0x1d5c2f3870c805f 0x43a880518eaa))))))))) (q (q (q (q (q (q (q (q (w 0xbe3a0802f082a 0x21ec0b280a10299 0xbd42e480510257 0x1d4401787410002) (w 0x80c522402f882a 0x1c940cf844906ca 0x20043d4870d01fa 0x9a41ee868b0e62)) (q (w 0x1d543ab820110de 0x1d64000800f0dde 0xbc3ac84150ea2 0xbe2ac8759001e) (w 0x14637782a10d3d 0x1c3437285c905c1 0xa6c04b80050e82 0x382002c0010eaa))) (q (q (w 0x235c05b89750522 0x184431487a91102 0x1a54345836d0c8a 0x1544378837106a) (w 0x1405a80af07ba 0x446f87550eea 0x6ac0cd40058eae 0x1562042c0850486)) (q (w 0x1d5c02a8051000a 0x10543a883fd0dde 0x10643ac800f005e 0xe7453e40058eb2) (w 0x14440a181f30936 0x2382007c1f90172 0x1d643bc85590b16 0x7442844005800a)))) (q (q (q (w 0xbe1b585270d36 0x21c435783990751 0x1461ec86a10d36 0x29b203fc32700fd) (w 0x82c0604097860a 0x4ac06d82f0815f 0x2840ff40b590f6 0x136227804c8143)) (q (w 0x1d5a05bc4370f6d 0x1d3c3ac8001022a 0x1d3a05cc751000a 0x61c02540c1800a) (w 0x1bbc02b87408097 0x4560de875a81c3 0x1bda095c5850172 0x64a02bc74900ae))) (q (q (w 0x1d64000873901b2 0x123406c87308287 0x50e09580c10286 0x171c2c6804f0319) (w 0x143ad880b029b 0x16143ac80b305a6 0x4ac05c81430eae 0x4ac34880b88257)) (q (w 0x50e2a987548257 0xd72095c12b0dfd 0x19bc01e83830caa 0xf6430386210cc2) (w 0xd9c256891308ae 0x1541b584d107fe 0x59600286a4807b 0x6f40a681d90e61))))) (q (q (q (q (w 0x2e43ad80010eaa 0x53600287590e9e 0x1124372845f0e19 0xffc3398789018e) (w 0x1541b5824f007a 0x1cc40c68a9503f2 0x4ac000875510ce 0x2e43ad81bd0b8e)) (q (w 0x143ac874f0eae 0x1d6405c8637029a 0x4540b2403d8b0a 0x27a43a840b98b0a) (w 0x2e44dd86430cfe 0x15bc4d7412b8182 0x4ac398414d8f7e 0x6ec24689208257))) (q (q (w 0x400281b50eaa 0x30406c8759007a 0xb0c398812b0ab2 0x643ac803d013a) (w 0x662c28759007a 0x90406cc8670e61 0x92095c0190182 0x25c3cb402585fa)) (q (w 0x2cc1698a670096 0x11ac0b2404b80aa 0x2ce0de8750812f 0x1d6437f89210049) (w 0x35c0254025807a 0x2884012848d019a 0x30405c8019007a 0x140c680010eaa)))) (q (q (q (w 0x25c3a887590256 0x3843ac40198ab2 0x2bc0f940258032 0x1b94031805d023a) (w 0x1d6c3458a170f72 0x295406386ff1466 0x113c3d1804d0b0a 0x90401286ef00ca)) (q (w 0x643a785430002 0x1d6401e809d000a 0x1d542fc8064807b 0xf43ac804b8002) (w 0x1400c874f004a 0x143488750800b 0x822002c5810032 0x4c3724019840a))) (q (q (w 0x282009c6ff0e1a 0x25441ae402581b6 0xf540e7403d820e 0x23b2026c5450a8e) (w 0x77c06781a706ca 0x129409b818306aa 0x18a402a84e70a1a 0xd7202ec76f0d8e)) (q (w 0x17bc355836d0052 0x134c319862f0cb6 0x1af434d86c70c22 0xa613e86c510e2) (w 0xb744cf87330cd9 0x9fc548406590fe 0x1d4204bc59301ee 0xc9419e40a1822a)))))) (q (q (q (q (q (w 0x2e6219836e815f 0xab42cf81c70659 0x30649f85b7055e 0x7a2066c4e714bd) (w 0x112067c1ff000a 0x1f7c015829d1292 0x1b1c32986450c22 0xae18585970d76)) (q (w 0x11629380430b2d 0xdac08880110079 0x184402a84250e5e 0x165c36288710d8e) (w 0x1aec3de897a8023 0x25f453b86ba807b 0x1b143e28065048e 0x165c3638653047e))) (q (q (w 0x2f414740d789ce 0x53207bc005026a 0x1416585cb01d6 0x140548990820f) (w 0x170c0b488b2822b 0x234152412b800a 0x142e1812f03c6 0xcdc1db8a58826f)) (q (w 0x194434a81b7127a 0x181c30786110f52 0x2c4092414d83e2 0x75c006412583f6) (w 0x135c0a688c30226 0x141858055035e 0x1ac10687fa801b 0x17a089c14902b2)))) (q (q (q (w 0x2e416786130246 0x188c33c8433085e 0x1bba02fc455061e 0x48401a80090106) (w 0x4a408580a90046 0x14344d781bf024e 0x8e00280eb0596 0x46c0ab88d900e9)) (q (w 0xdc02c820d0572 0x1ac0c580390146 0xb2c02d80ef03e6 0xe600281a101d6) (w 0x16600480610331 0xb440d281030072 0x79c00280eb0596 0x8e3a780230eb6))) (q (q (w 0x4c408581b903fd 0x16c0f9806b0212 0x4ec0854039800a 0x164030808f00d6) (w 0x1416880390012 0x10d416681ce8073 0x1b2c28386bb089a 0xf7418588550392)) (q (w 0x1d5c39886ff11be 0x130c078875900c3 0xb2c3ad81a90072 0x11ac19980230bbe) (w 0x8e377872d000a 0x7fa035c0cd0ea9 0x2224035407592ee 0x42c03a40838a1a))))) (q (q (q (q (w 0x1ac1d380bf0a6e 0x236428680830176 0x8c3ac8731000a 0x26a43ab406b8e9e) (w 0x139c2cb86c70ca6 0x1cc4011806b0616 0xc3a040238eb2 0x1d6377800500d7)) (q (w 0x1bbc002802300d5 0x16c0ea810a8047 0x12944d78059024e 0x1416582d101d6) (w 0x26843aa405991b2 0x13a4185859714ae 0x1cc42fc84e70eaa 0x182035c02300b2))) (q (q (w 0xe40d484c301e2 0x15f400282cb0eb6 0x1cc4227815a8073 0x11ac03585df0072) (w 0x1d6437783330046 0x414211402380ea 0x1d5a011c46b0046 0xe6011875b142e)) (q (w 0x113c0d080b70dfd 0x904070804b06d6 0x1420c874f0b2a 0x1d5c37780230072) (w 0x18650b875a8073 0x1ae00280a70371 0x2403c801b04e5 0x1ac0c5803503e6)))) (q (q (q (w 0xd600282cb01ea 0x8a035c1e100ed 0x17c386406180c2 0x1e64138437006a) (w 0xd437f80a50249 0x7c403c86230e1a 0x13d4082846b083e 0x342ca82410666)) (q (w 0x362ca848b0482 0x1d0418a858b083d 0x11ac011810509ea 0x8c01c8061001a) (w 0x1bba006c7570e62 0x76011800d003a 0xb2c073800500d5 0xa4c0064035800a))) (q (q (w 0x154c01180350592 0x8c0008755001a 0x164434540398e62 0x1bfc06d871d02b2) (w 0xd4267801f0766 0x39c095875b11be 0x9042a180010596 0x502030c0050b2a)) (q (w 0xf742e480530076 0x1403085950482 0x1bfc4a9869e80d7 0x18cc31a801f0172) (w 0xc04188816f0692 0x924386836906da 0x129c25186e5047a 0x237c029814b0f2a))))))) (q (q (q (q (q (q (w 0xf7404281af0a86 0x1d6c00284d100aa 0x9043a0806100d6 0x3401c85950002) (w 0x36398801d0046 0x1d0406680590ddd 0x7600286ef0006 0x2fc011c1c30e9d)) (q (w 0x172c08a81ff0a6e 0x15f4002823b0eb6 0x18dc3ac801d0eaa 0x7600687570ea2) (w 0x1b201bc005006d 0x1403b4039800a 0x166002809480a7 0x2ea030c0050145))) (q (q (w 0x1405e406b800a 0x1de00285c280db 0x32203cc0050185 0x140714083800a) (w 0x11e0028046810b 0x3ea047c00501d9 0x140804095800a 0x236002808c8147)) (q (w 0x42a052c0050765 0x1408b40a7800a 0x2de00281188153 0x4ba034c00500d1) (w 0x1409a40b9800a 0x2f600281388177 0x7da05fc0051031 0x1409f40c3800a)))) (q (q (q (w 0x26e002809a8193 0x47a071c0050289 0x140a340ed800a 0x3d6002815281df) (w 0x58a07dc00502a9 0x140bc4101800a 0x41600281888207 0x288a084c005031d)) (q (w 0x144af410b800a 0x4660028194822f 0x72a08dc0050349 0x140b3411f800a) (w 0x48e00281e28243 0x842005c0050015 0x140164125800a 0x49e002823a805b))) (q (q (w 0x4f2019c0050065 0x1400f4129800a 0x4ae00281fc803f 0xa32097c00502e5) (w 0x140bb4131800a 0x4e600282ca826b 0x5d2001c0050005 0x1413d413d800a)) (q (w 0x24e0028092827f 0xc200bc005002d 0x141684031800a 0x51600281968283) (w 0x3920a3c0050345 0x140e640e5800a 0x24600280908293 0x772087c005021d))))) (q (q (q (q (w 0x140f2414b800a 0x49429b81fe800b 0x343a84125824e 0x11041f28090824f) (w 0x1dea048c5cb020e 0x49c20a809111b2 0x49c20a872c8123 0xac00940918122)) (q (w 0x3343ac40138eb6 0x1743aa402b882a 0x49202ec02b0eb6 0x1dec28685cb022a) (w 0x1054015805d0eee 0x7409380910afa 0xae09384150eb2 0x49c011c02311b1))) (q (q (w 0x46c027405d8056 0x24607581390ba2 0x49c02e80cd8eb2 0x74433874e820f) (w 0xac02e81070482 0x1c6c00a870a8057 0x41e00680a080bb 0x10543ac802b0afa)) (q (w 0x219c3b14125824e 0x12ac259870e82a7 0x46c4338183025e 0x6bc0a984f5062a) (w 0x4940118741019a 0x90400e81270056 0x1d5c09381250046 0x17c40d8810a803b)))) (q (q (q (w 0x7439840238c36 0x1bbc20b8126803b 0x41c022801c8057 0x15f400e854313ca) (w 0x49c20a87590eaa 0x7fc0308038808b 0x3441328858819b 0x12e40d3882281a3)) (q (w 0x1af4021858f0a4a 0x7fc03081168087 0x1b8c0b881c50132 0x344021805d0e9a) (w 0x1b1432288711152 0xac27089a50d8e 0xd540a588a10b1e 0xe941b1801b0fea))) (q (q (w 0x150c0938139092a 0x12240788135003a 0x33c1c74043808a 0x12dc25c83730276) (w 0x4ec066405d8b1e 0x8b40b040998192 0x71402e809910e6 0x163c20a80430ef6)) (q (w 0xe941b1801b1142 0x150c0938139092a 0x12240788135003a 0x49c20a872d008a) (w 0x1d5446f80868037 0x28400d801d0a86 0x10543a54043801a 0x6c0a1801c808b)))))) (q (q (q (q (q (w 0x1d6c00a804480bb 0x56093804300ba 0x194c06582530025 0x49c27185970d8e) (w 0x1d6400d802b003a 0x3405080150002 0x4e09380d30afa 0x1d8a00ac23d03a5)) (q (w 0x4c3a7401b80f6 0xac0bf88d88057 0x128a015c759001a 0x5619c830b002a) (w 0x84c37a86ed0a4e 0x149c26780148087 0x562ca801b007e 0x5412081d90e81))) (q (q (w 0x13c20d85d50086 0x39c01a811b0592 0x4e401580010b2a 0x4c093801d001a) (w 0x9042a980e0801b 0x74006802b0b2a 0x544338754802b 0x3401580010e9e)) (q (w 0x6b2006c7310026 0x26bc0538569025a 0x1643ab875b01d6 0x4e00681450272) (w 0x4e408181410011 0x3f40334015801a 0x3c41386230e1a 0x15f43ac84150ea2)))) (q (q (q (w 0x4cc17f800b0b26 0x4e40758113005a 0xccc0068145028e 0x31c023400f8b4a) (w 0x113c4a38301102a 0x1d640488751104e 0x4cc007874f0afa 0x1d5c0758113005a)) (q (w 0x340a281470272 0x4b40ac400f8026 0x1d0407580df014a 0x340a281390eae) (w 0x2a4053400f801e 0x15f44bd875b018e 0x51c0558145099a 0x1bbc00587550b26))) (q (q (w 0x3c006810f002a 0x4b405385dc8027 0x1d6407382c3035a 0x51409c80590026) (w 0x164c199800f0a86 0xb1c0ed4013801a 0x16409680a90556 0x340a381450272)) (q (w 0x6c05388d88037 0x342c981450eb2 0x572009c013082a 0x5433a805b0322) (w 0x3409681390206 0x5401e86ee802b 0x6c2c68759099a 0x51416480a7025a))))) (q (q (q (q (w 0x1d5400781470156 0x195c00ac00d0016 0x144282804c8037 0x116422b830d060a) (w 0x149c0ce84a90d5e 0xdac01783ff034e 0x163407381ad099e 0x1d3c00a875b0036)) (q (w 0x4e400580590eaa 0x4c007800d028a 0x5741638130801f 0x1d0405280db025a) (w 0x340a381450272 0x10b4311400f801e 0x1ac033870d0182 0xc400480a7010a))) (q (q (w 0xccc081867501ca 0x4e3a8800d0b26 0x3c02c88fb0071 0x257200ac6ef001a) (w 0x60c03580af034e 0x1d5400784d500b2 0x1bfa00dc00d0016 0x6c00a807901ae)) (q (w 0x1b1c02086290e1a 0x1d4400986ef0b2e 0x2c3aa800f09aa 0x9845374013801a) (w 0x60c014865d03be 0xe411f82470046 0x194c31487a910e2 0x1b1405580b1015a)))) (q (q (q (w 0x1dbc39786c70d7a 0x135402c848b00aa 0x340058755001e 0x105c37781010dfe) (w 0x3f405440138026 0x29c35d830f0e1a 0x3c26a80130592 0x3400587550b26)) (q (w 0x1d6c3ab848b0f62 0x4c47087588027 0x1d6c00685930eae 0x15ec00c806e8027) (w 0x250411f8a6f0f86 0x1b0c32987a90d66 0x93c24586c70d7a 0x56293800f09a2))) (q (q (w 0x4c26887590b2e 0x3c006800b0eaa 0x2ac07e808e8033 0x1d442a7829b0e1a) (w 0x93c00c84151072 0x1d542c9800f0026 0x1cb4009c00d0016 0x188c21b805e8033)) (q (w 0x11c180814c8037 0x6c38680fd0242 0x164c20a875103e2 0x154009800b0eaa) (w 0x3400c8839001e 0x5ac07789168027 0x29ea00cc0a9064a 0x1d543ac84d508b6)))))))) (q (q (q (q (q (q (w 0x34009874f0016 0x20e4006401b801e 0x6e00986670036 0x23a009c0130e9d) (w 0x16402382af0032 0x342c6800f0016 0x100422582748033 0x110200ec7a9089e)) (q (w 0x3456280bf00fe 0x212011c5cb022a 0x8c082806b0106 0x91c00e875102da) (w 0x1b1432987c5047e 0x1bfc2cb86c70d7a 0x13543ab80130212 0x3a40058755001e))) (q (q (w 0x2364006801b0e1a 0x7600680270dde 0x1d5426a848b0021 0x3400987590016) (w 0x2052008c00f003a 0x2422780fb104e 0x31c07c80f30ea2 0x224400c8a330ba2)) (q (w 0xa5c3ab80890e1a 0x1634009801b00b2 0x52008c00d0022 0x13442cb80110afa) (w 0x3400587550eb2 0x42009c011001e 0xb2400788391016 0x2405b80ab011a)))) (q (q (q (w 0x22400c80f901e6 0x16400d870d052e 0x1d4008c00d0026 0x1b405d88d88027) (w 0x164c03480ff0012 0x1d640918033012e 0x3402c87410e9e 0x1e2c3a840158022)) (q (w 0x3400587550e1a 0x4e00a8013001e 0x11ac00cc0b311b1 0x4e00987590022) (w 0x343a081290e9d 0x443a0401b8022 0x4bc16b8750803b 0x1af400e80130eae))) (q (q (w 0x2c3aa84d50b2e 0x4e00a800f001a 0x4c53a844f0031 0x1d5426a85970d7a) (w 0x3c00680110016 0x1d5a009c759002a 0x34009801d0aba 0x3dc1268048802b)) (q (w 0x1d543a7870d0ea2 0x38c00a80050016 0x34009801d0246 0x1420a874e800b) (w 0x1a5a002c01b0026 0x237c3a88073049a 0x7c09b855d0016 0xff400182d5017a))))) (q (q (q (q (w 0x4f409180e3000a 0x7400680130b1a 0x7043e68056802b 0x77c313860f0222) (w 0x1dd411781810db6 0x28c0c180150baa 0x1574001801105aa 0x5ac0d3813d018e)) (q (w 0x2c02c858d0556 0x7409180e3001e 0x141fe800d0026 0x1d4404586fe8023) (w 0x3cc00480fb018e 0x38c2c6813d0022 0x4dc3ad80590246 0x74009800d0006))) (q (q (w 0x2452002c00507fa 0xcc00880050baa 0x1634155816b044e 0x38c007800b00b2) (w 0x34009801d0246 0x2c40868286800b 0x2e3e2827710fe 0xc1c0f582b100c9)) (q (w 0x182c4a4800a801b 0x192c32686510f22 0x1a3406a85628017 0xc1c1228065001a) (w 0x2e185800b0fbe 0x22006c0051285 0x2a44367811f012a 0x43c05c814901da)))) (q (q (q (w 0x1dc00180590b26 0x3e002857e8013 0x20409f80ed0189 0x4603b800300c2) (w 0x28c08c809305dd 0x4e2c5810f0256 0x11a00ac00512ad 0x1446d4019864a)) (q (w 0x7600287528037 0x131406e8503013d 0xa7c345401f8b4a 0x7c338886f0186) (w 0x141c42a824b089a 0x128c0d983dd03da 0xc2c3ab84c50a4e 0x1f400e81330b4a))) (q (q (w 0x3400a874f0b16 0x343a780130e62 0x1d0400680010eaa 0x76518800c8027) (w 0x1cc40a480fd0031 0x299437f870d0016 0x162c03e875707ba 0x400e87550e9e)) (q (w 0x1d04009800d002a 0xec386400b8ea2 0x1c52009c3dd0e62 0x40098739000e) (w 0x9e41be400787ba 0x15e448b80f50826 0x5c01b80530ae6 0xd4c3da814f02a2)))))) (q (q (q (w 0x2d400880250696 0x1dc2c580030002 0x1c3a840018b92 0x5400487570002) (w 0x2c006858b02fa 0x26c37740018e9e 0x340008419000a 0x16d2000c74f0ea2)) (q (w 0xf44373815f0192 0x11dc08e8063085a 0x1a2c3dc86e508e6 0x2742b386ef14aa) (w 0x1d5c519807d0d26 0x113c3ad82410e82 0x1e000800d0b2a 0x1d5c398858d00f9))) (q (q (w 0x6c00680070eb6 0x63406c804a800f 0x142ca83fd0482 0x1d040008007001a) (w 0x4001884e800f 0x3c0384003800e 0x63a880030002 0xe000800f01a5)) (q (w 0x1d6c00281b50e61 0xe001874e800f 0xc1fe80070001 0x8400140018036) (w 0x28001001a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h42 h44 h58 h59 h63 h64 h92 h106 h108
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2695529 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1076,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3385⟩,⟨(R Z349 u69 69),(R u121 Z1280 121),(R u108 Z2474 108),Z3724⟩,⟨Z559,Z1553,Z2753,Z3951⟩,⟨Z823,(R (R u36 Z1842 36) u44 44),(R u58 (R u57 Z2950 57) 58),Z823⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1131 21),(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3508⟩,⟨(R u65 Z443 65),(R (R Z1366 u28 28) u59 59),(R (R Z2615 u49 49) u59 59),Z3791⟩,⟨Z622,Z1585,(R Z2803 u117 117),Z4019⟩,⟨(R Z930 u81 81),(R u101 Z1935 101),(R u121 Z3150 121),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1188,Z2369,Z3577⟩,⟨Z499,(R u85 Z1488 85),Z2646,Z3861⟩,⟨Z721,Z1636,(R (R Z2858 u117 117) u127 127),(R (R Z4068 u42 42) u106 106)⟩,⟨Z970,(R u101 Z1986 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z970⟩⟩,⟨⟨Z181,Z1218,Z2415,Z3652⟩,⟨Z538,Z1529,(R u36 Z2664 36),Z3902⟩,⟨Z776,(R (R (R Z1759 u97 97) u100 100) u106 106),Z2909,Z4129⟩,⟨(R Z1014 u28 28),(R u36 Z2030 36),Z3317,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1085 21),(R u108 Z2198 108),Z3433⟩,⟨Z391,(R (R Z1309 u25 25) u28 28),(R u121 Z2516 121),Z3756⟩,⟨(R (R Z586 u16 16) u28 28),Z1559,(R Z2777 u53 53),Z3965⟩,⟨Z898,(R u101 Z1889 101),(R u121 Z3027 121),Z898⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1157 85),(R u101 Z2311 101),Z3515⟩,⟨Z455,(R Z1388 u92 92),(R (R Z2620 u49 49) u59 59),Z3820⟩,⟨Z648,(R Z1601 u127 127),Z2813,Z4035⟩,⟨Z941,(R u101 Z1939 101),Z3192,Z941⟩⟩,⟨⟨(R u36 Z150 36),Z1195,Z2382,Z3613⟩,⟨Z513,Z1500,(R u36 Z2650 36),Z3866⟩,⟨(R Z747 u16 16),(R Z1653 u92 92),Z2882,Z4075⟩,⟨Z980,(R u101 Z1997 101),Z3303,Z980⟩⟩,⟨⟨Z284,Z1222,(R Z2432 u127 127),Z3658⟩,⟨Z544,Z1536,Z2674,Z3911⟩,⟨Z808,(R u36 Z1771 36),(R u121 Z2936 121),Z4134⟩,⟨(R Z1036 u92 92),Z2047,Z3321,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1107 85),(R u108 Z2205 108),Z3439⟩,⟨Z402,(R (R Z1338 u92 92) u122 122),Z2574,Z3762⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u63 Z1566 63),Z2792,Z3972⟩,⟨Z921,(R u37 Z1906 37),(R u121 Z3040 121),Z921⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),Z2333,Z3522⟩,⟨Z470,(R Z1392 u92 92),Z2633,Z3828⟩,⟨(R Z670 u69 69),(R Z1605 u127 127),(R u63 Z2824 63),(R (R Z4054 u42 42) u106 106)⟩,⟨Z946,(R u37 Z1959 37),(R Z3205 u122 122),Z946⟩⟩,⟨⟨(R u36 Z159 36),Z1201,Z2389,Z3618⟩,⟨Z518,Z1511,Z2654,Z3881⟩,⟨Z760,(R Z1657 u92 92),Z2887,(R (R Z4115 u42 42) u106 106)⟩,⟨(R Z985 u81 81),Z2011,Z3307,(R Z985 u81 81)⟩⟩,⟨⟨(R Z323 u5 5),Z1230,(R (R Z2457 u16 16) u44 44),Z3666⟩,⟨Z548,Z1540,Z2680,Z3930⟩,⟨Z812,(R Z1791 u33 33),(R u121 Z2940 121),Z4141⟩,⟨(R Z1040 u92 92),(R Z2058 u100 100),Z3327,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1112 85),(R u108 Z2259 108),Z3488⟩,⟨(R u1 Z417 1),Z1358,(R Z2592 u122 122),Z3783⟩,⟨(R u108 Z600 108),(R u63 Z1573 63),Z2797,Z3978⟩,⟨Z925,(R u37 Z1911 37),(R u108 Z3095 108),Z925⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R Z2354 u42 42),Z3564⟩,⟨Z488,(R u85 Z1481 85),Z2642,Z3832⟩,⟨Z714,(R (R Z1630 u16 16) u64 64),Z2842,Z4058⟩,⟨(R Z962 u17 17),(R u37 Z1971 37),(R Z3210 u122 122),(R Z962 u17 17)⟩⟩,⟨⟨Z173,Z1214,(R u63 Z2399 63),Z3635⟩,⟨Z522,Z1515,(R u36 Z2659 36),Z3886⟩,⟨Z772,(R u36 Z1725 36),Z2900,(R (R Z4121 u42 42) u106 106)⟩,⟨Z1001,(R u36 Z2023 36),(R Z3311 u127 127),Z1001⟩⟩,⟨⟨Z335,(R u121 Z1268 121),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3716⟩,⟨Z555,Z1544,Z2688,Z3937⟩,⟨Z818,Z1811,(R u121 Z2944 121),Z4163⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3337,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3417⟩,⟨(R Z352 u69 69),(R Z1282 u81 81),(R u108 Z2478 108),Z3742⟩,⟨Z560,Z1554,Z2765,Z3953⟩,⟨Z883,(R (R u36 Z1843 36) u44 44),(R u58 (R u57 Z2951 57) 58),Z883⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1132 21),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3510⟩,⟨(R u65 Z446 65),Z1378,(R (R Z2616 u49 49) u59 59),Z3792⟩,⟨(R Z643 u5 5),Z1587,(R Z2804 u117 117),(R (R Z4023 u42 42) u106 106)⟩,⟨(R Z932 u81 81),(R u101 Z1936 101),(R (R Z3155 u117 117) u127 127),(R Z932 u81 81)⟩⟩,⟨⟨Z139,Z1189,Z2371,Z3578⟩,⟨Z502,(R u85 Z1490 85),Z2647,Z3862⟩,⟨Z722,Z1641,Z2859,Z4069⟩,⟨Z971,(R u101 Z1987 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z971⟩⟩,⟨⟨Z184,Z1219,Z2417,Z3653⟩,⟨Z539,Z1530,Z2665,Z3903⟩,⟨Z805,(R (R (R Z1760 u97 97) u100 100) u106 106),Z2910,Z4130⟩,⟨(R Z1015 u28 28),Z2031,Z3318,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1103 85),(R u108 Z2200 108),Z3434⟩,⟨Z396,Z1322,Z2541,Z3758⟩,⟨(R (R Z587 u16 16) u44 44),(R u63 Z1560 63),(R Z2778 u53 53),Z3966⟩,⟨Z899,(R u101 Z1891 101),(R u121 Z3028 121),Z899⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1158 85),Z2325,Z3517⟩,⟨Z459,(R Z1389 u92 92),Z2627,Z3823⟩,⟨Z651,(R Z1602 u127 127),(R u63 Z2814 63),(R (R Z4039 u42 42) u106 106)⟩,⟨Z943,(R u101 Z1940 101),Z3199,Z943⟩⟩,⟨⟨Z155,Z1197,Z2383,Z3614⟩,⟨Z515,Z1501,Z2651,Z3868⟩,⟨(R Z748 u16 16),(R Z1654 u92 92),(R Z2883 u64 64),Z4076⟩,⟨Z981,(R u101 Z1998 101),Z3304,Z981⟩⟩,⟨⟨Z287,Z1223,Z2435,Z3660⟩,⟨Z545,Z1537,Z2675,Z3923⟩,⟨Z809,(R u36 Z1773 36),(R u121 Z2937 121),Z4137⟩,⟨(R Z1037 u92 92),Z2051,Z3322,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1108 85),Z2222,Z3449⟩,⟨Z403,(R Z1339 u122 122),(R Z2588 u122 122),Z3763⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u63 Z1569 63),Z2793,Z3973⟩,⟨Z922,(R u37 Z1907 37),(R u121 Z3041 121),Z922⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),Z2343,Z3524⟩,⟨Z471,Z1393,Z2636,Z3829⟩,⟨Z671,Z1606,(R Z2829 u53 53),Z4055⟩,⟨Z954,(R u37 Z1961 37),(R Z3206 u122 122),Z954⟩⟩,⟨⟨(R u36 Z160 36),Z1202,(R u63 Z2390 63),Z3619⟩,⟨Z519,Z1512,(R u36 Z2655 36),Z3883⟩,⟨Z762,(R Z1658 u92 92),Z2889,(R (R Z4116 u42 42) u106 106)⟩,⟨(R Z988 u81 81),(R u36 Z2016 36),Z3308,(R Z988 u81 81)⟩⟩,⟨⟨Z331,Z1231,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3668⟩,⟨Z550,Z1541,Z2682,Z3932⟩,⟨Z813,Z1808,(R u121 Z2941 121),Z4144⟩,⟨(R Z1041 u92 92),(R Z2060 u100 100),Z3328,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1128,(R u108 Z2268 108),Z3496⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2593 u122 122),Z3784⟩,⟨(R u108 Z604 108),Z1580,Z2798,Z3979⟩,⟨Z926,(R u37 Z1913 37),(R (R Z3100 u92 92) u122 122),Z926⟩⟩,⟨⟨(R u65 Z127 65),Z1180,Z2358,Z3570⟩,⟨Z491,(R u85 Z1482 85),Z2643,Z3854⟩,⟨Z718,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2851,Z4061⟩,⟨Z967,(R u37 Z1972 37),(R u63 Z3231 63),Z967⟩⟩,⟨⟨Z175,Z1215,(R u63 Z2401 63),Z3639⟩,⟨Z525,Z1516,Z2660,Z3895⟩,⟨Z773,(R u36 Z1728 36),Z2906,(R (R Z4122 u42 42) u106 106)⟩,⟨(R Z1011 u28 28),Z2025,(R Z3312 u127 127),(R Z1011 u28 28)⟩⟩,⟨⟨Z343,(R u121 Z1271 121),(R u108 Z2466 108),Z3719⟩,⟨Z556,Z1545,Z2691,Z3945⟩,⟨Z819,(R (R Z1813 u97 97) u100 100),(R (R u121 Z2945 121) u122 122),Z4165⟩,⟨(R u85 Z1062 85),(R (R Z2112 u97 97) u106 106),Z3339,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),Z3427⟩,⟨Z353,Z1288,(R u108 Z2480 108),Z3746⟩,⟨Z565,(R u63 Z1557 63),Z2767,Z3957⟩,⟨Z894,(R (R u36 Z1844 36) u44 44),(R u58 (R u57 Z2953 57) 58),Z894⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),Z2276,Z3512⟩,⟨(R u65 Z447 65),Z1381,(R (R Z2618 u49 49) u59 59),Z3816⟩,⟨Z645,Z1591,Z2806,Z4024⟩,⟨(R Z934 u81 81),(R u101 Z1937 101),Z3158,(R Z934 u81 81)⟩⟩,⟨⟨Z141,Z1191,Z2375,Z3579⟩,⟨(R Z507 u106 106),(R u85 Z1493 85),Z2648,Z3863⟩,⟨Z723,Z1642,(R Z2880 u64 64),Z4070⟩,⟨Z972,(R u101 Z1995 101),Z3301,Z972⟩⟩,⟨⟨(R Z189 u100 100),Z1220,Z2421,Z3654⟩,⟨Z541,Z1532,(R u36 Z2666 36),(R (R Z3907 u42 42) u106 106)⟩,⟨Z806,Z1765,Z2911,Z4131⟩,⟨Z1022,Z2045,Z3319,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),(R u108 Z2201 108),Z3436⟩,⟨Z400,(R (R Z1336 u92 92) u122 122),Z2560,Z3760⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u63 Z1562 63),Z2790,(R (R Z3970 u42 42) u106 106)⟩,⟨(R Z908 u17 17),(R u101 Z1895 101),(R u121 Z3029 121),(R Z908 u17 17)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1159 85),Z2329,Z3519⟩,⟨Z460,(R Z1390 u92 92),Z2630,Z3824⟩,⟨Z656,(R Z1603 u127 127),(R u63 Z2815 63),Z4040⟩,⟨Z944,(R u101 Z1941 101),Z3200,Z944⟩⟩,⟨⟨(R u36 Z156 36),Z1199,(R u63 Z2385 63),Z3616⟩,⟨Z516,Z1503,Z2652,Z3875⟩,⟨(R Z749 u16 16),(R Z1655 u92 92),(R Z2884 u64 64),Z4077⟩,⟨Z982,(R u101 Z2000 101),Z3305,Z982⟩⟩,⟨⟨Z288,Z1226,Z2437,Z3661⟩,⟨Z546,Z1538,Z2677,Z3925⟩,⟨Z810,(R u36 Z1775 36),(R u121 Z2938 121),Z4138⟩,⟨Z1038,Z2052,Z3323,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1109 85),(R u108 Z2255 108),Z3458⟩,⟨Z404,(R (R Z1340 u92 92) u122 122),(R Z2589 u122 122),Z3764⟩,⟨(R u108 Z595 108),(R u63 Z1571 63),Z2794,Z3974⟩,⟨Z923,(R u37 Z1908 37),Z3052,Z923⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),Z2344,Z3525⟩,⟨Z473,Z1447,Z2639,Z3830⟩,⟨Z690,(R (R Z1628 u28 28) u64 64),Z2838,Z4056⟩,⟨Z956,(R u37 Z1969 37),(R Z3207 u122 122),Z956⟩⟩,⟨⟨(R u36 Z161 36),Z1203,(R u63 Z2392 63),Z3620⟩,⟨Z520,Z1513,Z2656,Z3884⟩,⟨Z764,Z1712,Z2893,(R (R Z4117 u42 42) u106 106)⟩,⟨Z989,(R u36 Z2017 36),Z3309,Z989⟩⟩,⟨⟨Z332,Z1232,(R (R Z2459 u16 16) u64 64),Z3670⟩,⟨Z551,Z1542,Z2684,Z3933⟩,⟨Z814,Z1809,(R u121 Z2942 121),Z4150⟩,⟨(R u21 Z1044 21),(R u121 Z2102 121),Z3333,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1129,(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3500⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2594,Z3787⟩,⟨(R Z612 u92 92),Z1582,Z2799,Z4017⟩,⟨Z927,(R u101 Z1932 101),(R u121 Z3137 121),Z927⟩⟩,⟨⟨(R u65 Z128 65),Z1182,Z2359,Z3572⟩,⟨Z496,(R u85 Z1484 85),Z2644,Z3858⟩,⟨Z719,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2854 u117 117) u127 127),Z4062⟩,⟨Z968,Z1983,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z968⟩⟩,⟨⟨Z178,Z1216,Z2412,Z3641⟩,⟨Z530,Z1525,(R u36 Z2661 36),Z3896⟩,⟨Z774,(R (R Z1737 u33 33) u42 42),Z2907,Z4125⟩,⟨Z1012,(R u36 Z2028 36),(R Z3314 u127 127),Z1012⟩⟩,⟨⟨Z344,(R u121 Z1274 121),(R u108 Z2467 108),Z3721⟩,⟨Z557,Z1546,(R Z2694 u100 100),Z3946⟩,⟨Z820,(R (R Z1814 u97 97) u100 100),(R u58 (R u57 Z2947 57) 58),Z820⟩,⟨(R u85 Z1066 85),Z2170,Z3341,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1080 21),(R u108 Z2197 108),Z3432⟩,⟨Z389,Z1305,Z2485,Z3747⟩,⟨Z567,Z1558,Z2768,Z3958⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u58 (R u57 Z2955 57) 58),Z897⟩⟩,⟨⟨Z88,(R u85 Z1156 85),(R u37 Z2278 37),Z3514⟩,⟨(R u65 Z449 65),Z1384,(R Z2619 u59 59),Z3817⟩,⟨Z647,Z1596,(R u63 Z2811 63),Z4026⟩,⟨Z936,(R u101 Z1938 101),Z3186,Z936⟩⟩,⟨⟨Z149,Z1193,(R Z2377 u106 106),Z3602⟩,⟨Z512,Z1496,Z2649,Z3864⟩,⟨Z724,Z1648,(R Z2881 u64 64),Z4071⟩,⟨Z979,(R u101 Z1996 101),Z3302,Z979⟩⟩,⟨⟨(R Z270 u5 5),Z1221,Z2426,Z3656⟩,⟨Z543,Z1533,(R u36 Z2667 36),Z3908⟩,⟨Z807,(R u36 Z1770 36),(R u121 Z2935 121),Z4133⟩,⟨Z1027,Z2046,Z3320,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1106 85),(R u108 Z2202 108),Z3437⟩,⟨Z401,(R (R Z1337 u92 92) u122 122),(R Z2564 u49 49),Z3761⟩,⟨(R (R Z589 u28 28) u44 44),(R u63 Z1563 63),Z2791,Z3971⟩,⟨Z920,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3039 121),Z920⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1166 85),Z2332,Z3521⟩,⟨Z462,(R Z1391 u92 92),Z2632,Z3826⟩,⟨(R Z669 u69 69),(R Z1604 u127 127),(R u63 Z2823 63),Z4046⟩,⟨Z945,Z1957,Z3204,Z945⟩⟩,⟨⟨Z158,Z1200,(R u63 Z2388 63),Z3617⟩,⟨Z517,Z1504,(R u36 Z2653 36),Z3880⟩,⟨Z756,Z1656,(R Z2885 u64 64),(R (R Z4114 u42 42) u106 106)⟩,⟨(R Z983 u81 81),Z2009,Z3306,(R Z983 u81 81)⟩⟩,⟨⟨(R Z298 u69 69),Z1227,(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z547,Z1539,Z2678,(R (R Z3929 u42 42) u106 106)⟩,⟨Z811,Z1785,(R u121 Z2939 121),Z4139⟩,⟨(R Z1039 u92 92),Z2057,Z3325,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1111 85),(R u108 Z2256 108),Z3467⟩,⟨(R u1 Z408 1),Z1341,(R Z2591 u122 122),Z3776⟩,⟨(R u108 Z598 108),(R u63 Z1572 63),Z2796,Z3977⟩,⟨Z924,(R u37 Z1910 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z924⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),Z2345,Z3545⟩,⟨(R Z484 u42 42),(R u85 Z1475 85),Z2641,Z3831⟩,⟨(R Z692 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2839,Z4057⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),(R Z3209 u122 122),(R Z959 u17 17)⟩⟩,⟨⟨Z172,Z1213,(R u63 Z2394 63),Z3632⟩,⟨Z521,Z1514,(R u36 Z2657 36),Z3885⟩,⟨Z771,(R u36 Z1724 36),Z2894,(R (R Z4120 u42 42) u106 106)⟩,⟨Z990,(R u36 Z2022 36),Z3310,Z990⟩⟩,⟨⟨Z334,(R u121 Z1265 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3680⟩,⟨Z554,Z1543,Z2686,Z3936⟩,⟨Z815,Z1810,(R u121 Z2943 121),Z4151⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2106 121),Z3335,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u21 Z1130 21),(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3505⟩,⟨(R u65 Z441 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2613,Z3789⟩,⟨Z621,Z1584,(R Z2802 u117 117),Z4018⟩,⟨Z929,(R u101 Z1934 101),(R u121 Z3138 121),Z929⟩⟩,⟨⟨(R u65 Z129 65),Z1187,Z2365,Z3575⟩,⟨Z497,(R u85 Z1487 85),Z2645,Z3860⟩,⟨Z720,Z1635,(R (R Z2856 u117 117) u127 127),Z4063⟩,⟨Z969,(R u101 Z1985 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z969⟩⟩,⟨⟨Z179,Z1217,Z2413,Z3645⟩,⟨Z531,Z1527,(R u36 Z2663 36),Z3900⟩,⟨Z775,Z1757,Z2908,Z4126⟩,⟨(R Z1013 u28 28),(R u36 Z2029 36),(R Z3315 u127 127),(R Z1013 u28 28)⟩⟩,⟨⟨Z346,(R u121 Z1277 121),(R u108 Z2473 108),Z3722⟩,⟨Z558,Z1550,(R Z2699 u100 100),(R (R Z3950 u42 42) u106 106)⟩,⟨Z822,(R (R u36 Z1839 36) u44 44),(R u58 (R u57 Z2948 57) 58),Z822⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3378,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
