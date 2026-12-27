import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1492869 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1835134) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 990910679573217428) (lf 141304157569248)) (node (lf 9961593097067841052678) (lf 1396180759026647062) (lf 121510330736797) (lf 3473729)) (node (lf 119307280507017) (lf 125907571875973) (lf 909419) (lf 3424627)) (node (lf 1351717) (lf 15906480269) (lf 1007667) (lf 11274616867))) (node (node (lf 9463472261) (lf 12819226767) (lf 123709622509781) (lf 3244303)) (node (lf 1543675923) (lf 4094124061) (lf 122610245099679) (lf 3260747)) (node (lf 981886983952621714) (lf 14430052551) (lf 110016824868412175078228012) (lf 3441023)) (node (lf 125906229502117) (lf 14966972615) (lf 7852564533) (lf 16912449571))) (node (node (lf 4765048839) (lf 132503030833321) (lf 14564270233) (lf 3309863)) (node (lf 86321931657363) (lf 851282596235411612) (lf 9445746397716005191840) (lf 3178845)) (node (lf 1302559) (lf 114912455614661) (lf 16175194287) (lf 11275534376)) (node (lf 57727112241189) (lf 132506252353741) (lf 8523833403) (lf 125356405981236))) (node (node (lf 110511187370119) (lf 11363716799950764785700) (lf 68725718556749) (lf 3473717)) (node (lf 7822230220957683957892) (lf 1630403) (lf 129757741858980) (lf 3228009)) (node (lf 123705863954589) (lf 1925327) (lf 141303419363537) (lf 92369446043676)) (node (lf 385069) (lf 8043744303020015894674) (lf 1153060609606910172) (lf 15034024008)))) (node (node (node (node (lf 1204359) (lf 15301853284) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 1761367) (lf 3227907)) (node (lf 96217938911367) (lf 12416524441) (lf 69825364451415) (lf 3260741)) (node (lf 119309428072601) (lf 125908377182341) (lf 1958123) (lf 3187075)) (node (lf 55528894308389) (lf 6376005711) (lf 111830139851395718072385586) (lf 13422362659))) (node (node (lf 11074117765) (lf 3288719401) (lf 123709622509721) (lf 3359007)) (node (lf 14161240211) (lf 8389107765) (lf 141302345490653) (lf 3375445)) (node (lf 33537051025429) (lf 13893165191) (lf 139104396091565) (lf 10201726992)) (node (lf 8412526040113556504708) (lf 14966972559) (lf 974935) (lf 98967321215016))) (node (node (lf 11208351879) (lf 3959857203) (lf 6241869907) (lf 3424553)) (node (lf 117108525670547) (lf 1135011022027194524) (lf 1859683) (lf 3514795)) (node (lf 10551960966121102983190) (lf 119310502109321) (lf 1974385) (lf 13423018056)) (node (lf 10920940892388331929608) (lf 132506252353681) (lf 2072701) (lf 138550545711156))) (node (node (lf 110511187370117) (lf 103916265447589) (lf 12839492372788972978204) (lf 3408183)) (node (lf 2080563207) (lf 46734412161093) (lf 15235342503) (lf 3211631)) (node (lf 88521223381137) (lf 6241787981) (lf 1153054011731607728) (lf 15033663516)) (node (lf 1925293) (lf 51132995510293) (lf 1153060608667254972) (lf 15034122324)))) (node (node (node (node (lf 1597587) (lf 16913358972) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 12618104422856248672278) (lf 3350935)) (node (lf 18143082831881) (lf 12819341499) (lf 69825364353055) (lf 3408201)) (node (lf 7969822190145161576584) (lf 8412670172895966150788) (lf 68727060930661) (lf 3416479)) (node (lf 88253503491431971867082756) (lf 5302181903) (lf 1859795) (lf 1835043))) (node (node (lf 13221798021) (lf 7583703085) (lf 15101272277) (lf 3244321)) (node (lf 46731190509587) (lf 68723570810909) (lf 141302345490593) (lf 3490133)) (node (lf 51131384602653) (lf 57729259987013) (lf 8855504637150434525356) (lf 15033565200)) (node (lf 10846892702916925472774) (lf 62127843418185) (lf 1769656) (lf 138549740404776))) (node (node (lf 13356032135) (lf 12550840499) (lf 14832853147) (lf 3195179)) (node (lf 117108525703317) (lf 175925887369248) (lf 59930430972003) (lf 3342691)) (node (lf 8191210140627843104918) (lf 972891882211803272) (lf 62129722695761) (lf 15302066276)) (node (lf 101716705222823) (lf 6107603027) (lf 14020088513050675216444) (lf 1835203))) (node (node (lf 7379454313395251101828) (lf 828761849185206420) (lf 121510733455517) (lf 3522871)) (node (lf 87421443301523) (lf 55530236715013) (lf 15973531814) (lf 3408241)) (node (lf 303139) (lf 7315628109) (lf 958547) (lf 10470015004)) (node (lf 1053944579064430754) (lf 12544308434414017740820) (lf 1720444884832141406) (lf 131955757547606)))) (node (node (node (node (lf 2483101701) (lf 16107159664) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 999917878962176150) (lf 3514795)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 123710025195679) (lf 3539273)) (node (lf 102815008792731) (lf 47834057990151) (lf 68727060930605) (lf 3539325)) (node (lf 125905692598437) (lf 14027448519) (lf 8389566565) (lf 1925155))) (node (node (lf 4764803079) (lf 7583703057) (lf 14564368537) (lf 3309861)) (node (lf 46732801187861) (lf 103915996946589) (lf 141302345474257) (lf 3424599)) (node (lf 8117414157133615939732) (lf 99135754491495030974873608) (lf 69826572574799) (lf 10470227996)) (node (lf 783718705347707014) (lf 123709085573321) (lf 8523849851) (lf 109963242962996))) (node (node (lf 40134926016521) (lf 33538661834789) (lf 1810525) (lf 3457327)) (node (lf 99516339626117) (lf 581699) (lf 107598678076773038304280612) (lf 3457381)) (node (lf 2214846481) (lf 1679555) (lf 13577312605488242360368) (lf 16912679036)) (node (lf 792726454291169416) (lf 14698586323) (lf 139105067180221) (lf 16912449603))) (node (node (lf 112710479093893) (lf 170432221560870) (lf 123709890928797) (lf 3350935)) (node (lf 118207768879239) (lf 117111747322053) (lf 57731139051561) (lf 3506545)) (node (lf 1351843) (lf 14832738501) (lf 974931) (lf 125354929586206)) (node (lf 7315234853) (lf 117112149942421) (lf 17249050865) (lf 1835115))))) (node (node (node (node (node (lf 1106053) (lf 15772450916) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 972894631594852500) (lf 3162371)) (node (lf 87420906365063) (lf 101716973658265) (lf 139103053717661) (lf 3522881)) (node (lf 119309428007063) (lf 125908377247941) (lf 876643) (lf 3539315)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 811091) (lf 12080021539))) (node (node (lf 10000343173) (lf 16040583343) (lf 14564384981) (lf 3178773)) (node (lf 10134659219) (lf 8389107771) (lf 1008928926708973774) (lf 3293515)) (node (lf 1286173) (lf 13490512007) (lf 139104396091621) (lf 3473791)) (node (lf 125906229436549) (lf 16040714439) (lf 7852433461) (lf 16912769148))) (node (node (lf 10134560903) (lf 1080961229026328744) (lf 8265118743802991411352) (lf 3326247)) (node (lf 99516071190675) (lf 1135011022429913260) (lf 9445746397716005126304) (lf 3277149)) (node (lf 17044242358287) (lf 110514274869385) (lf 132507191861423) (lf 12080840756)) (node (lf 10920688686960707141640) (lf 123709085556881) (lf 16980599003) (lf 12080472116))) (node (node (lf 110512261111943) (lf 11363716799950764785684) (lf 51132995575837) (lf 3506485)) (node (lf 1237015) (lf 1728707) (lf 125909249589412) (lf 3309933)) (node (lf 88521357598865) (lf 1794243) (lf 141303419347121) (lf 98966515908636)) (node (lf 10994736881380318609442) (lf 1744981) (lf 1153060609606910140) (lf 131954818023496)))) (node (node (node (node (lf 1335431) (lf 16107044971) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 52232641470487) (lf 3252619)) (node (lf 113810124955783) (lf 101716906541208) (lf 69825364451359) (lf 3293511)) (node (lf 6789122479188201341064) (lf 7822338331541218279556) (lf 1925347) (lf 3219847)) (node (lf 55528088969221) (lf 7449747535) (lf 2056419) (lf 13423108168))) (node (node (lf 13221601413) (lf 62125695688745) (lf 14564384969) (lf 3440927)) (node (lf 7748434236364146507923) (lf 4094009373) (lf 123710025179345) (lf 3391829)) (node (lf 51129237069845) (lf 14430036103) (lf 139104127590605) (lf 85771570872336)) (node (lf 1368103) (lf 16040714383) (lf 2097368) (lf 15033761832))) (node (node (lf 13355835527) (lf 3557187603) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 117110136283283) (lf 12819316910) (lf 13060772240729089523746) (lf 3195235)) (node (lf 10551960966121102983182) (lf 972891882211819716) (lf 62129856946281) (lf 14228324436)) (node (lf 10920940892388331913224) (lf 8855446076609906966672) (lf 68726792364093) (lf 12080627764))) (node (node (lf 92919001391241) (lf 101716973625493) (lf 123709890978005) (lf 3424567)) (node (lf 5838725143) (lf 55530505183301) (lf 15973761222) (lf 3285391)) (node (lf 123705863938201) (lf 7315529805) (lf 1153054011597390000) (lf 125354795368476)) (node (lf 1433763) (lf 12544308438262509879364) (lf 69827243663455) (lf 138552693194836)))) (node (node (node (node (lf 873787397950718084) (lf 1032299) (lf 873787397950718084) (lf 873787397950718084)) (lf 11142328842871013425166) (lf 12618104419007622332438) (lf 3416479)) (node (lf 6493974569610265067656) (lf 12685107355) (lf 12913288357382577635358) (lf 3424585)) (node (lf 7969822190145161560200) (lf 1630279) (lf 62129722662989) (lf 3441021)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 1859763) (lf 1835171))) (node (node (lf 1105927) (lf 3288670225) (lf 123709622493337) (lf 3326241)) (node (lf 46732801122323) (lf 103916399665309) (lf 123709890961617) (lf 3539285)) (node (lf 51131384569877) (lf 44535120453641) (lf 9298240007368015970476) (lf 131951059927056)) (node (lf 11745435815) (lf 44535388905489) (lf 17181638840) (lf 11275321384))) (node (node (lf 1122313) (lf 12148170899) (lf 14967070875) (lf 3244331)) (node (lf 99516071190661) (lf 21475229728) (lf 57731139264549) (lf 3375461)) (node (lf 8191210140627843072142) (lf 647245) (lf 13577312605488510992464) (lf 1245291)) (node (lf 101716168335497) (lf 5704933395) (lf 14020088513050138345532) (lf 15302418532))) (node (node (lf 86321394720901) (lf 846776247694688404) (lf 139103053766813) (lf 3359035)) (node (lf 118207768879251) (lf 55531042086981) (lf 130857051930790) (lf 3441009)) (node (lf 319523) (lf 14027432133) (lf 958515) (lf 10603487262)) (node (lf 1417261) (lf 102762974726246480931749908) (lf 1720444884832075870) (lf 138552827412566)))) (node (node (node (node (lf 2483200005) (lf 16912466044) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 972895731106496662) (lf 3547567)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 123710025162959) (lf 3162443)) (node (lf 120407194837147) (lf 12027628456416746422278) (lf 68726792429645) (lf 3359103)) (node (lf 99517145063557) (lf 14966989007) (lf 8389566549) (lf 1925283))) (node (node (lf 1543626759) (lf 97318524493969) (lf 15101272265) (lf 3326245)) (node (lf 46732801122309) (lf 139100905971885) (lf 141302345375905) (lf 3490135)) (node (lf 8117414157133615939724) (lf 12101532526851584983048) (lf 69826572574767) (lf 10604445726)) (node (lf 1384489) (lf 132506252353743) (lf 8389615707) (lf 116560312827956))) (node (node (lf 9740061023700435124228) (lf 33538661834773) (lf 68725718605909) (lf 3375413)) (node (lf 117108525670533) (lf 680003) (lf 107598678058756990325784612) (lf 3506533)) (node (lf 2214830097) (lf 1794253) (lf 13577312604388730732592) (lf 1245310)) (node (lf 828755251310133384) (lf 14295916691) (lf 141304224653533) (lf 16913031292))) (node (node (lf 918828891648401540) (lf 170432221560854) (lf 139103322218701) (lf 3375425)) (node (lf 101715094462613) (lf 125907840344261) (lf 62129453998121) (lf 3539313)) (node (lf 1368227) (lf 15906480325) (lf 974899) (lf 131951999451166)) (node (lf 11879686309) (lf 121510599237829) (lf 17249050849) (lf 1925344))))) (node (node (node (node (node (lf 1204357) (lf 131956697071716) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 990909030104334484) (lf 3187075)) (node (lf 96217938927759) (lf 12416622761) (lf 139103053652125) (lf 3547567)) (node (lf 101715094446217) (lf 117111747289221) (lf 1007723) (lf 3252619)) (node (lf 55528357437477) (lf 1695823) (lf 811059) (lf 12080930868))) (node (node (lf 11074084997) (lf 16040452239) (lf 119311441764505) (lf 3293461)) (node (lf 10403111059) (lf 4094074925) (lf 123710025212121) (lf 3342667)) (node (lf 18143888236565) (lf 14430101703) (lf 132507057823917) (lf 3506559)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 8523800663) (lf 1032227))) (node (node (lf 11208302727) (lf 1466419) (lf 1794139) (lf 3375401)) (node (lf 117108257235091) (lf 1135011022429913244) (lf 9445746397715736690848) (lf 3211615)) (node (lf 52228882915351) (lf 119311039013061) (lf 16040714415) (lf 1245251)) (node (lf 10920940892388331929636) (lf 132506252353737) (lf 16980598971) (lf 15772057652))) (node (node (lf 84122371432581) (lf 11363716796102272647188) (lf 68725718556701) (lf 3522869)) (node (lf 2080563219) (lf 1859779) (lf 1062975421309026468) (lf 3342701)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 1153054011731837136) (lf 109961632350236)) (node (lf 1433773) (lf 51132995624981) (lf 1153060609606779068) (lf 138551887888456)))) (node (node (node (node (lf 1597575) (lf 16108052592) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 52232641372183) (lf 3293443)) (node (lf 113811198828687) (lf 8254890043) (lf 69825364418639) (lf 3342663)) (node (lf 7969714099905612644488) (lf 8412634141899923931268) (lf 2056427) (lf 3375485)) (node (lf 55528894341157) (lf 6375989319) (lf 2056403) (lf 14227767331))) (node (node (lf 11074183301) (lf 7583703087) (lf 119311441666201) (lf 3178785)) (node (lf 1220629) (lf 8389107757) (lf 141302345490649) (lf 3424597)) (node (lf 33537319477269) (lf 7896134315035445444742) (lf 139104127590573) (lf 98965710602256)) (node (lf 3154452519) (lf 1712209) (lf 2097336) (lf 125355600674856))) (node (node (lf 11208417415) (lf 483379) (lf 14967087323) (lf 3506473)) (node (lf 86321931657349) (lf 21475328048) (lf 1876195) (lf 3228003)) (node (lf 7010483411371519295630) (lf 972888033719779464) (lf 62129856946225) (lf 14362542166)) (node (lf 101716168335525) (lf 1728595) (lf 14020088513050675347548) (lf 13423370312))) (node (node (lf 110511187435657) (lf 846777897163571364) (lf 139103322218715) (lf 3473719)) (node (lf 5838659591) (lf 55531042054213) (lf 15973761190) (lf 3342703)) (node (lf 123705863938193) (lf 6241755205) (lf 974965) (lf 131951865233436)) (node (lf 1532079) (lf 12544200348022960848916) (lf 14093884496544902529118) (lf 14228111444)))) (node (node (node (node (lf 1089541) (lf 1925246) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 103367511432038389123694614) (lf 3449251)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 12913288357382577569822) (lf 3457353)) (node (lf 32437673631771) (lf 47834058006599) (lf 62129722662957) (lf 3473789)) (node (lf 88255274414894044026257412) (lf 7449731087) (lf 1728691) (lf 15301640227))) (node (node (lf 1543577607) (lf 7583703081) (lf 14564368585) (lf 3178789)) (node (lf 29139004465157) (lf 139100906021045) (lf 141302345474265) (lf 3359063)) (node (lf 6936696433977169445004) (lf 44535120437257) (lf 9298226494919463764140) (lf 138548129792016)) (node (lf 11342766215) (lf 62127843418129) (lf 17181638840) (lf 12080144436))) (node (node (lf 40134925950983) (lf 837768498751226002) (lf 14698569883) (lf 3309867)) (node (lf 117108257235077) (lf 175925887369248) (lf 59930162520101) (lf 3391845)) (node (lf 1318945) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 1925272)) (node (lf 101716168319113) (lf 5839151123) (lf 114852565098911132447113276) (lf 16107044931))) (node (node (lf 95118293082253) (lf 846777897163456660) (lf 123709890928845) (lf 3391803)) (node (lf 87421443301511) (lf 55531042021381) (lf 62129454227529) (lf 3457393)) (node (lf 417827) (lf 14832771277) (lf 1007735) (lf 98966650126366)) (node (lf 3288703013) (lf 12544308438262509764628) (lf 1720444884563640414) (lf 14362329174)))) (node (node (node (lf 4630683653) (lf 11745419407) (lf 999917878962077846) (lf 3383707)) (node (lf 7674638256168252833928) (lf 1548349) (lf 123710025162911) (lf 3195211)) (node (lf 120407194820755) (lf 12027664488512300269574) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 125906229469349) (lf 16040730831) (lf 8389566517) (lf 16107044899))) (node (node (lf 2617434119) (lf 132503030849705) (lf 123709622395033) (lf 3211559)) (node (lf 10182836931262867980292) (lf 139100905971869) (lf 9445746397716005191888) (lf 3539287)) (node (lf 8117414155484147122316) (lf 12101532530700077023240) (lf 13503521126143666798638) (lf 1245219)) (node (lf 26940786663461) (lf 123709085573265) (lf 8389615675) (lf 117659824472116))) (node (node (lf 84122371432583) (lf 33538661720085) (lf 51133398294557) (lf 3391797)) (node (lf 117110136348821) (lf 811075) (lf 107598678076773038304034852) (lf 3539301)) (node (lf 1297054836638056464) (lf 1695939) (lf 141303419363565) (lf 86871887822876)) (node (lf 828759099802173576) (lf 14698602707) (lf 141304224653501) (lf 1032259))) (node (node (lf 918828892453707908) (lf 1396180759026647062) (lf 123709890863261) (lf 3408193)) (node (lf 101715631349911) (lf 125908377215173) (lf 1621357445551783976) (lf 3359091)) (node (lf 1466531) (lf 13758931085) (lf 1007715) (lf 138549069316126)) (node (lf 15906250925) (lf 121510330671253) (lf 141304224686305) (lf 16107962480))))) (node (node (node (node (node (lf 1597573) (lf 138553766936676) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 990910679573102740) (lf 3195139)) (node (lf 113810124972175) (lf 12416622745) (lf 1826911) (lf 3178821)) (node (lf 119307280490633) (lf 125907840311429) (lf 1941739) (lf 3449251)) (node (lf 29139809902597) (lf 5436465223) (lf 679987) (lf 1597603))) (node (node (lf 13221568645) (lf 1450033) (lf 15101272279) (lf 3211543)) (node (lf 12013756563) (lf 4094074909) (lf 123710025212113) (lf 3359055)) (node (lf 51129505521691) (lf 118211393151111) (lf 139104396091597) (lf 3539327)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 1040503) (lf 1335422))) (node (node (lf 13355786375) (lf 434227) (lf 6376104027) (lf 3408169)) (node (lf 99516339626131) (lf 1135011022429847708) (lf 9445746396616225063072) (lf 3318163)) (node (lf 52228882882575) (lf 114912455598217) (lf 1080995317913600174) (lf 1597592)) (node (lf 10920940888539839889416) (lf 123709085524113) (lf 1135045110511911098) (lf 131953475846196))) (node (node (lf 92919001325701) (lf 93091568025196665124454420) (lf 12839352759550854397980) (lf 3359031)) (node (lf 5838659603) (lf 1613893) (lf 129757741613220) (lf 3162479)) (node (lf 123705863954577) (lf 1679437) (lf 1153054011731837104) (lf 116558702215196)) (node (lf 1532077) (lf 46734814781461) (lf 1139548160517701820) (lf 13422805064)))) (node (node (node (node (lf 1335443) (lf 16912449643) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 12618104422856248672326) (lf 3326211)) (node (lf 927837190414786694) (lf 11585104750433446281242) (lf 69825364418591) (lf 3375433)) (node (lf 7969822190145161576596) (lf 8412670170696942895236) (lf 1941613) (lf 3391869)) (node (lf 55528894275589) (lf 7449731143) (lf 2056371) (lf 14362001443))) (node (node (lf 13221666949) (lf 3288703017) (lf 14564384921) (lf 3211553)) (node (lf 29139004465171) (lf 8389107741) (lf 141302345490641) (lf 3473749)) (node (lf 51129505521685) (lf 1646665) (lf 130307497500845) (lf 117657408552976)) (node (lf 2751782919) (lf 62127843434569) (lf 17181638840) (lf 131952670539816))) (node (node (lf 13355901063) (lf 417811) (lf 16846135515) (lf 3522857)) (node (lf 99516339658901) (lf 21475328032) (lf 1876069) (lf 3309923)) (node (lf 8191075032088930599054) (lf 972891882211819656) (lf 62129856913457) (lf 1835160)) (node (lf 92919941079177) (lf 5839167571) (lf 14020088513050675347516) (lf 1835075))) (node (node (lf 110512261243017) (lf 846777897163571348) (lf 123709890977949) (lf 3506487)) (node (lf 10256777031044682629126) (lf 46734143692805) (lf 15168225446) (lf 3375473)) (node (lf 123705863905425) (lf 7315497029) (lf 1007733) (lf 138548935098396)) (node (lf 1925295) (lf 12544308438262509879316) (lf 1720444884832141422) (lf 15034138710)))) (node (node (node (node (lf 1409359877) (lf 138554572243056) (lf 1409359877) (lf 1409359877)) (lf 11879702671) (lf 999917878962176198) (lf 3482023)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 123710025195735) (lf 3490121)) (node (lf 87421711769747) (lf 47833655336967) (lf 68727060930637) (lf 3506557)) (node (lf 99517413531813) (lf 100949364644900102929432590) (lf 137454121795762) (lf 15302156388))) (node (node (lf 2617319431) (lf 62125695639569) (lf 119311307448473) (lf 3227941)) (node (lf 46731190509573) (lf 139100906021021) (lf 123709890961569) (lf 3408215)) (node (lf 8117288054694580748428) (lf 12101532530700077023300) (lf 1957999) (lf 9664708624)) (node (lf 11745419399) (lf 62127843385361) (lf 2056315) (lf 13087703092))) (node (node (lf 40134925950981) (lf 1482805) (lf 9224371956933029675162) (lf 3326251)) (node (lf 117110136316053) (lf 565315) (lf 107598678076773038304280644) (lf 3424613)) (node (lf 2214846493) (lf 1695949) (lf 111225344864161882050265136) (lf 16107372656)) (node (lf 828759099802173604) (lf 14430150867) (lf 14020088509751603462204) (lf 16107724912))) (node (node (lf 112710479126669) (lf 170427658059798) (lf 139103322218709) (lf 3522875)) (node (lf 118208171548823) (lf 97926681079912863791333380) (lf 62129454227497) (lf 3482023)) (node (lf 811043) (lf 15906513101) (lf 974947) (lf 15033679902)) (node (lf 4094009381) (lf 121510330785989) (lf 14093884496544902529118) (lf 15302656100)))) (node (node (node (lf 4630814725) (lf 16040452263) (lf 999917328870719638) (lf 3178761)) (node (lf 1204243) (lf 4094124085) (lf 123710025097375) (lf 3244363)) (node (lf 981886983818403986) (lf 13893181639) (lf 110016824881924623630434348) (lf 3408255)) (node (lf 125905424130181) (lf 14027448463) (lf 7852564565) (lf 16107462768))) (node (node (lf 4764917767) (lf 132503030849681) (lf 15101272217) (lf 3227943)) (node (lf 10182981046450943836164) (lf 139100905906333) (lf 8302034753247350751392) (lf 3490139)) (node (lf 8117414157133615890572) (lf 12101532530700077006856) (lf 16175194319) (lf 1335448)) (node (lf 22542605918217) (lf 123709085556937) (lf 8523833435) (lf 15033860148))) (node (node (lf 92919001325703) (lf 11363464594523139899412) (lf 68725718605853) (lf 3424565)) (node (lf 117110136283269) (lf 1614019) (lf 129757741859012) (lf 3211625)) (node (lf 88521357631641) (lf 1794255) (lf 132507192107185) (lf 10469269532)) (node (lf 828759099802157192) (lf 14430134419) (lf 141304224522429) (lf 1597566))) (node (node (lf 43433863667727) (lf 170432221462550) (lf 139103322218653) (lf 3440961)) (node (lf 101715094462601) (lf 117111478853765) (lf 893035) (lf 3391859)) (node (lf 1859747) (lf 15906611405) (lf 1007699) (lf 10604232734)) (node (lf 12684992677) (lf 990910679573217476) (lf 17248952545) (lf 16913268860))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c240ec157059d 0x20862d3881f8b72 0x4d2411c3cf0821 0xfaa412c1ff0402) (w 0x1c4c35785cd0afe 0x1b5c36c86150c2e 0x144417684f509ba 0x15e42bf85f08c2f)) (q (w 0x1b5638886d48af3 0xdf403d48278de2 0x20ae38e86b49053 0x1c74333482d8d1e) (w 0x20c6388870e905f 0x64c0f181ad04f1 0x181430586350ca6 0x169c00086030c12))) (q (q (w 0x20ce2c984ec8c6b 0x4dc09f82930241 0x17c42c0827a906b 0x1864390866f106f) (w 0x20e635c86bb0c2a 0x20ee24f849906c9 0x3ac41ec24704f5 0x21061e783ee907f)) (q (w 0x1c34421c71d0e35 0x1042423c5f1108b 0xf3c075848f1072 0x1bc2425c5a71093) (w 0xa142d8484d9062 0x21460b28110909f 0x214e220843f0fc1 0x214c3a4843b0e9d)))) (q (q (q (w 0x1ad438e86a890ab 0xf3c20783ed10af 0x216e388867c90b3 0x162242ec70b0d39) (w 0x197a30ec61d0dfa 0x20bc32d46fd8e0e 0x21862c184da90bf 0x13ba431c7110d55)) (q (w 0x216c32e48658642 0x21a6190841a90cf 0x1062435c7070d59 0x15fc2f6486d893a) (w 0x10f4400486f881e 0xa243d448718fce 0x1c7433d4873850e 0x21de417867a90eb))) (q (q (w 0x1d9e3b180d70ecd 0x53a077c62701dd 0xf14263462782be 0x97e123825e90f3) (w 0x17a243dc71d0ddd 0x35c3f6487d8a46 0x1b1c351487f8f96 0x22060f183550caa)) (q (w 0x21ba441c25304dd 0xfd21c8c391072a 0x195a1cac3ed0ae2 0x10021f6c1e30c22) (w 0x161426d43f587ae 0x195e15e85e48ae3 0x1eea437c15f0219 0x1d9e3b380cf01a2))))) (q (q (q (q (w 0xd3a442c4830801 0x1972443c34d06e6 0x149c2f448898e22 0x1b24331488b890a) (w 0xfc4132888d8d62 0x22462d18247111f 0x224e36c86f70d5d 0x1c6a44ac4db07e2)) (q (w 0x225e169887590ea 0x99e133858707e5 0x223a44cc6c90d61 0xa142d6489b8b46) (w 0x5ac0af8776913b 0x5e40bd81da913f 0x228e24e841c9143 0x78a452c58707e1))) (q (q (w 0x21ec38d46558caa 0x21ee22884c08e37 0x772453c71b0bdd 0x11fc32b48a9836a) (w 0x22b623f87389157 0x1c4a457c877059d 0x1c1c38948b18dfa 0x184c33e82ce9167)) (q (w 0x22de13188b58cba 0x211e2dc85a7108d 0x22e640e887704ed 0x174413c882f0e19) (w 0x9e245dc5b90b4e 0x1d42457c5a7115e 0x216c38748bd89c2 0x191a45fc2cf10b7)))) (q (q (q (w 0x714460c65d0e22 0x62411a84f704c2 0x231606681129187 0x231e32487070cfd) (w 0x128a464c37b0a65 0x54c0a683a108a6 0x232e17e84e28947 0x1ba2466c24704c5)) (q (w 0x1ba629e835510ba 0x1ae242ec1810389 0x234639088cf8e0e 0x19aa469c7070d25) (w 0x17c413c87210e0e 0x235602c87288cd7 0x432987050c11 0x138c101853291af))) (q (q (w 0x80c0ef48d989be 0x7c246dc53303fa 0x1c1c32448dd8576 0x237615a88dc8c93) (w 0x1a4246fc24704c1 0x9e2470c6ab0e22 0x14ac27048e38b4e 0x239e123827891cb)) (q (w 0xafc0f848e98b4e 0xa5416548eb856e 0x183a476c153029e 0x94c055460f8c22) (w 0x7f42b188c88157 0x67427081df09c6 0x5ec0dc4563850a 0x1aea464c0510c23)))))) (q (q (q (q (q (w 0x23be33786bb8d92 0x16a420748f1881e 0x220e063888291e7 0x23d627b81890389) (w 0x1ae430a8721103d 0xf3c2d288f7881e 0x23ee2dc85d091f3 0x23f60c484f909b5)) (q (w 0x1ab430a87130b99 0xaa413148ff87de 0xf3c4794901848e 0x15a40fe856491e7) (w 0x240e21185aa83fb 0x14d241fc5a9107d 0x6e20fec56503fa 0x9f20e8c21503a2))) (q (q (w 0x14642e7453591de 0x1a5e364869691df 0x15342e7464d8c9a 0x241e17683ea920b) (w 0xfba484c86b0e25 0x1c4c35885d10afe 0x197c33186150c32 0x182c30480008c33)) (q (w 0x182e2cd86188c13 0x161c30a86ad07dd 0x182c2e882630e26 0x110c2d546158b36) (w 0x197e01881a48c33 0x1ab63dc82ed0f81 0x193a1b7c36f0b99 0x186c338464f8c36)))) (q (q (q (w 0x242e0d981f08ce3 0x78a486c61b0cc9 0x182c13148d791ae 0x78a487c59b0c17) (w 0x24241f746538ca6 0x244e27c88049223 0x7c234fc69f06a9 0x174248ac2b90566)) (q (w 0x1aac38783eb0afe 0x1bdc37a457f8c26 0xbb427a83368c27 0x206c2fc88188d57) (w 0x1c3e08d84568deb 0x23d248bc6d50d21 0x186c37d48f5846a 0x1a5230dc6830ab6))) (q (q (w 0x29c12a46958dee 0x246647083f0814f 0x4fa48dc5810be1 0x14b4270491d80e6) (w 0x138c17383f0923f 0x181430180009243 0x181637b864a8c07 0xd92491c5350825)) (q (w 0x5ec0e849258236 0x9fc2bd827683a3 0x9fe1eb841884ef 0x138a493c4350b61) (w 0xaa42e749298612 0x24b607184a29257 0x1aaa497c1170271 0x10bc2d849318d1e))))) (q (q (q (q (w 0x1b2436d84dc9267 0x24de0328094926b 0x16c249cc4390b61 0x169c335493b8882) (w 0x199c38e86448cd7 0x15a249ec8f50ccf 0xf6c442493f8bf2 0x248e2d489229283)) (q (w 0x182a4a1c0eb0ef9 0x182e2ce82b10172 0x173245ac8b504c1 0xa2449c49458a22) (w 0xa6c14c8596928f 0x24ee144893a8537 0x252607180530215 0xb0a4a5c2471245))) (q (q (w 0x38c4a5494d8526 0xa2403781129297 0x1bdc38a494f8882 0x23d42c0864b0b9e) (w 0x1444154859d1186 0x230e14485b08c97 0x26a4a8c2870b61 0x79c164495382c6)) (q (w 0xa242d642c5858a 0x17b438d85548593 0x8ae29d822b12ab 0x16aa4abc4390b55) (w 0x256e4008959887e 0x16aa42fc85f04c5 0x109c2d5495d8876 0x256e4ad875a92bf)))) (q (q (q (w 0x54c0a883a51249 0x1382492c2e11076 0x9840c084e306f6 0xb3433e87110cba) (w 0x17ec40d82a90b3a 0xa243d98235048e 0x17fc40c843f0b62 0x236432f84e08cbb)) (q (w 0x192c404865d0a66 0xa240dc87b303ca 0x1440bd81ab0b62 0x20642fd881b102a) (w 0x1d6c21f82570bfe 0x6e64ad880109d2 0x12fa274c43f12a1 0x192e23c83a10732))) (q (q (w 0x6e43e584e90eb5 0x24241f541b99002 0x182a32ec2ed0bae 0x110c2d8460b88ca) (w 0x25860af894e8cbf 0x18524b1c48f0be1 0x13624b2c2b108ca 0x1b5c13289678b0a)) (q (w 0x1c4c34287070cca 0x229c2aa46658e32 0xcf61db833c914f 0xfba4b4c0850135) (w 0x1c6c2ac496b88ca 0x25b62ff85ac8e37 0xcfa4b7c4cd09dd 0x22cc36b48e191c2))))))) (q (q (q (q (q (q (w 0x25c626e85cf1167 0xfc24b9c49b082d 0x10ec2d849758b3e 0x119448885d092ef) (w 0x25e61d185469223 0xcea4bdc201027d 0x1c1c379497d905a 0x2606377855892ff)) (q (w 0x34c089802504e1 0x261624788209307 0x2e4158846504cd 0x11ec1df84c684cf) (w 0xfcc48485d4930f 0x17562cc82f30a36 0x135a36bc7070dad 0x20ec3ba48939126))) (q (q (w 0xfc241dc7b70f8a 0x262619783cf0d5a 0x262e24b846f0981 0x173a4c6c0691189) (w 0x14444b8498f8a22 0x123c3be497185da 0x1ac24c8c7f31036 0x198413346b1926a)) (q (w 0x10fc2d742678d5e 0x1b6637b86d8926b 0x264e0888023021d 0x9d24cac5ff0b65) (w 0x25fc3494997819e 0xedc19f855b0d27 0xc4c277497f80b2 0x234441149998356)))) (q (q (q (w 0x8c01282749337 0x267e29185e2933b 0x3ac247899b1309 0x11c277499b8b52) (w 0x268e24381529343 0x21362e6884d0ab5 0xcfa4d2c59304d9 0x164c13849a7876e)) (q (w 0x183e30780009353 0xcfa426c5b91099 0x8dc39b49ab80b2 0x20c04d49ad9032) (w 0x26be2d289628107 0xfc41f5812b0291 0x1c7438386a90c56 0xbb420886b50d72))) (q (q (w 0xcea0a4c59f079e 0x8cc399462b9232 0x1a1434146b5846a 0x1ae61db855a8d07) (w 0x1d5a0a4c1570291 0x205a399c729046e 0x1d5a48cc735046e 0x5243a849b192da)) (q (w 0x166c4b841498e72 0x26ce1db872892e3 0x25ae2d180b912d5 0x25c24dac4cd09d5) (w 0x10fc4ca49b78b72 0x1ac635883ea932b 0x225e44b85b912c5 0x258e3f282ed100d))))) (q (q (q (q (w 0x26e60148201034d 0x26e2414c02b1051 0x5f412a49b982f2 0x143628685c684ab) (w 0xf82196c2e10659 0xb7c18843e185c6 0xc2e16f830a8623 0xc3a186c2df0619)) (q (w 0x14242a3430f85be 0x14c628385308a8f 0x69a299c5070a65 0x5e40d241a782f2) (w 0x6a60bc81a8834b 0x25e2053c299014d 0x13fc29042998a12 0x147e27f851e8a43))) (q (q (w 0x6c228ec4ff0a39 0xb5c17b41b182e6 0xc7616c831c85ef 0x64218dc2d90635) (w 0x140429e419182e2 0x132e28184ca8a7b 0x6520c9c1710325 0x18c454419582e2)) (q (w 0x22a62d385f08b8f 0x99a47ec5a111f9 0x169c41c42678b36 0x236e28388da9073) (w 0x19924b2c0b912c9 0x58449246658b42 0x25e627a89b6924b 0x185a2eac4610ba9)))) (q (q (q (w 0x12341c846178b32 0x23fe2cd88fe8723 0x25c211bc23712fd 0x169444b497189ea) (w 0x18d60b88634912f 0x2306c60d0001 0x19440f140018c0e 0x84e32c821283c7)) (q (w 0xa3a303c673051d 0x19dc14746518cea 0x196634d8354851f 0xd52339c69d06a9) (w 0x1a8c1aa46758d42 0xd5635283548cef 0x112a1cbc6a7072d 0x1b34265444b8d7e))) (q (q (w 0x1a7636884ca8d37 0x132a350c6cb0995 0x1bfc2c444cb8d9e 0x1a9638085888d47) (w 0x18a22c4c7030b11 0x1c7430346298e3a 0xe5e38e83968c0f 0x1a8a328c7110ca1)) (q (w 0x1bdc10946a38e22 0x1a9638386a48427 0xa3a225c6c90895 0x1c24373428f8d0a) (w 0x196638486588d0b 0x78a000c70b0001 0x1c2c33941e38e16 0x1a8638586a08ce7)))))) (q (q (q (q (q (w 0x18fa31bc7050c6d 0x1c14370463f8e0a 0x1a6e382869a8d4f 0x19d2344c6eb0d11) (w 0x1b1c31246758dd6 0x1a2e363868a8c4b 0x19da306c6c70c19 0x19e431d46778d8e)) (q (w 0x190e33c86428c77 0x4a319c6790c65 0xb8c009435d86ba 0xb7e16f801285c7) (w 0x4a170c2e10025 0xd6400942e585ca 0xd8e1b1801286b3 0x4a33cc7d30025))) (q (q (w 0x1f6c00946bf8f9a 0x1b263ef80128d8f 0x4a365c7d70025 0x1f4400946cd8e8e) (w 0x4e3db80128d9f 0xd92008c01106c9 0x1c1b246d18f0e 0x360068364800f)) (q (w 0x29a1b2c79b0da1 0x5fc17240a782fa 0x1a760bb869c85cb 0x1a82265c1770995) (w 0x5dc34d46a182ee 0x19e63cb86788d37 0x1b1a35fc78b0d7d 0x1e9c36446c78f46)))) (q (q (q (w 0x1b2e3cf86ca8d93 0x1b3a366c73f0d99 0x1e1400946cf8f26 0xe462d283908027) (w 0x137211bc4fb046d 0x15c413046d18312 0xaa43b745718312 0x92446b46e1854e)) (q (w 0x1b542b846e78496 0x9822b8c5a11112 0x1c4c48686d712ce 0x13dc28885cf0e32) (w 0x263a375c59d0312 0x19c413d46f78b32 0x94429282c68dff 0x26a413a827109c2))) (q (q (w 0x81c2f24701833a 0x7ec0d447038a62 0x6a60da85c703b6 0x171e11c85110d71) (w 0x1c1640482ed0fcd 0x1c1e15482af0ec5 0x20fa381c7030bc1 0x208a384c24710be)) (q (w 0x1b6426c470b9072 0x1bac130857d0cc2 0x14440c485a109ee 0x9b226cc6eb0b02) (w 0x26e409f46eb805a 0x193c0e5471184ea 0x9d40c084da8e3b 0xe541f580ad0b06))))) (q (q (q (q (w 0x1d1e43186d50b3e 0x222443188a504c5 0x18542c0890e8f0f 0x1e2e0d581c48c2b) (w 0x7123cbc23505a9 0x14823cdc17302e2 0x9ea3cfc6770dc6 0xdf403e47b7849e)) (q (w 0x1c00686c88f9b 0x210c41b47d1902a 0x14142e7880e8fa7 0x16e437b47d789fe) (w 0xdf4015830c8fb7 0x1f7e06e813f080a 0x17ba41bc5050b99 0x7426e485f841e))) (q (q (w 0x20de27f8836914b 0x229246bc58504f5 0xdc426e48a58316 0x163c2f2490f86da) (w 0x14042f6496784e6 0x143c2f0497f8a0a 0x5e401882de931f 0x26ee0c084dc936f)) (q (w 0x26f627f850309ad 0x14724dfc5c10bdd 0x14f24e0c6770dc6 0xf441f546ed8dda) (w 0x17d42ba85f287a3 0x17ca2fac8430be7 0x1f4a4e1c2d310ea 0xbc419d47d3905e)))) (q (q (q (w 0x22ce45984d6938b 0x13bc275821f03e1 0x1794294858b0b8a 0x22fc47d49c78bd2) (w 0x27262a084f0917f 0xde44e5c0070619 0x1f424e6c4010806 0x17ba3e8c8150022)) (q (w 0x108c20049cf8b4e 0x13ec48949d187ae 0x107c2c884ee9227 0x274e195841a883f) (w 0x2034008800d0d95 0x19ec417827a93ab 0x1f4e2d387d293af 0x276644383110699))) (q (q (w 0x13bc275821f0c21 0xd3c44383ca93b7 0xf2c1cd834e8797 0xd3c013834a8797) (w 0xc46188834a93bb 0x9ba4efc0cb0805 0x113c28646eb8dd6 0x27861ef82e2889f)) (q (w 0x9ca4f1c5b90bd9 0x16aa4f2c9b90b2a 0xe742a349e7886a 0xbac28d84d693d3) (w 0x22641f542eb8b32 0x6e427649eb8db6 0x27b621785ae8373 0x1f24f7c2fd034d)))))))) (q (q (q (q (q (q (q (w 0x1f604c809b0042 0x131204cc0cf04dd 0x23a04dc49f0772 0x23e0a8814f0442) (w 0x1c7a4f8c35f0932 0x17ec2d749f38d46 0x1c7c41886f68b5f 0x14442dc88a693eb)) (q (w 0x27de1f08596914f 0x17824fcc43f0b5d 0x22641f949fb8a46 0x27f621f85b087e7) (w 0x175a4d0c0451341 0x168415485111166 0x27fe03281129167 0x44a500c0f50221))) (q (q (w 0x13aa021c10f0086 0xbfc4f74a038626 0x180c34382f693df 0x14ec2e088808d0f) (w 0x103c2f985f1071e 0x1382502c82b1086 0x208a292c5250342 0xbb43584a0781d6)) (q (w 0x282629b84ec8d63 0x28362f98a0b8356 0x16b2483c59f120d 0x13342704a0f8bf2) (w 0x284e26684de9423 0x169440f4a158a1e 0x10d44f78406942f 0xc541c8839693df)))) (q (q (q (w 0xe46421882b0a72 0xfd213fc42304fd 0x224c1f843f58842 0x286626685968843) (w 0x100226cc2a909b1 0x231250dc3ff005e 0x11042d548c580ce 0xb3448285ee943b)) (q (w 0x19f438f870d120b 0x91c15486a30c3a 0x287e2dc82dd05b6 0x101a510c88d04c5) (w 0x130a06dc0db05fe 0x9d2511c5fd0792 0x20d2512c283033a 0xe7c0a94a2780f2))) (q (q (w 0x2e41314a29898a 0x179e24185e69457 0x1af2188c9dd0621 0xa1c3754a2d8dfe) (w 0x4fc010810c8dd7 0x10fc3a24a2f819a 0x22ae2fd88aa9463 0x1b72519c2870b59)) (q (w 0xe8420d4a35921a 0xa1c1374a378832 0x187432d82629473 0x21b6213886c9477) (w 0x28f60b1806b0215 0x28fe20083790805 0xb4a520c9d7059d 0x17fc2d54a438466))))) (q (q (q (q (w 0x291e23a8406948b 0x292620b804f0831 0x2922193c3270839 0x2272524c3d70846) (w 0xe9c2a34a4b8bf2 0x293627784eb036e 0x10741cd83dd0019 0x10ac1a788870836)) (q (w 0x2912443c045009a 0x10745268a4f884e 0xcac277804d084e 0x239418584e294a3) (w 0x138c29781a494a7 0x167450f452f89be 0x1d162748744943f 0x221252ac1610981))) (q (q (w 0xf5c212888581a2 0x11542288400884b 0x296612386a294af 0x12fa43dc45310f5) (w 0xf6c2004a5b877e 0xc9e07c832694bb 0x138a52fc2090a65 0x127c25f4a61899a)) (q (w 0x288651083f094c7 0xddc1ff858d0bc1 0xa1c4bb4a6586e6 0x1f542d38a1e94cf) (w 0x17ec2ff87dd0fb2 0x1f7615688ee8fab 0x23be23e8161097d 0x287e11c83b70ab1)))) (q (q (q (w 0x1ed2534c2070a65 0x1d162d587d50e8a 0x16aa3eac1ab09e5 0x234c33f4a6b8bf6) (w 0x1f3c518874494db 0x28c611a85588e8b 0x21a2537c2a904c1 0x221c2774a7187be)) (q (w 0x1334443c32113b6 0x29d62fc85aa94e7 0x43253bc0770139 0x6d40ed4a7980c2) (w 0x29f60d581c894f7 0x263a1eec3dd0831 0x9c24c7c4d708b2 0x30c13840d781ae))) (q (q (w 0x1bc0884a7f833a 0x80610081a49503 0x107420c832b13c1 0x11f403b813693c3) (w 0x2a1610c85469507 0x2a1e0ce825104d9 0x23ac2a0823d0acd 0x8f40ee4a898bd2)) (q (w 0x6fc19d4a8b8366 0xdc42238354951b 0x2a4621885aa951f 0x7fc549c0310349) (w 0x162c54ac4e109be 0x17e4291887d0bc2 0x15cc2b6827a90fb 0x2cc05d860e8adb)))))) (q (q (q (q (q (w 0x3400886cc952f 0x47a366c755000e 0xefc0064295852a 0xa440f84a998772) (w 0x203400389d48523 0x6c3078a8e93ab 0x9842e882630b9e 0x1b9e3738262951f)) (q (w 0x53a437c0f510dd 0x7b41614a9b852a 0x5d453742c383ca 0x1aec4114a6f82e2) (w 0x16a441f80eb0cde 0x14c0aa810c953b 0x181433d81c305a6 0x8d4471866d105e))) (q (q (w 0x5d40b982890f02 0x1e743d285b102e2 0x2b43c8843f0bfe 0x40407f85b0953f) (w 0x29be2ce8a6e8203 0x44c53782870f05 0x10fc2fd81650f42 0x9f433488890f22)) (q (w 0x5cc07b878f0b52 0x2a8608080e302ea 0x1e84551c5fb0f21 0x9dc334888914de) (w 0x1e42552c0e302e6 0xabc45c4aa7887e 0x5cc3c8816b0ebe 0x2a843b980e302ea)))) (q (q (q (w 0x44a3b9caa30f42 0x1e0c1438773154e 0x2b454f8101154a 0x1dce11a879a8203) (w 0x16ba45cc59504e1 0x25722d7c43f050e 0x68448f4a9f8bf6 0x2a8e217873c9543)) (q (w 0x24ca552c44112a1 0x29cc3c44aa7850e 0x2aae1bd830a9553 0x13a439e4aad804e) (w 0x6cc4e44aaf8f22 0x2ac61d1832c9393 0x22245374ab389da 0x1e0a55acaaf0f06))) (q (q (w 0x1e92537caaf14de 0x2abc3c18ab791d2 0x2ad60b98ab50cd2 0x2abc3c18173156d) (w 0x2ae621e8878956f 0x14c61c082090a61 0x267c3ce84fb0ee5 0x179422c89070f2a)) (q (w 0x218c3028261053a 0x2adc334866d1112 0x1e0c2d1817102ea 0x19a44744773955e) (w 0x5cc2db86a30f4a 0x2abc3c1817702ea 0x2abc3c185a30ee6 0x5de55a87a1079e))))) (q (q (q (q (w 0x1cf40bb8a1d0f11 0x16b439e82890f02 0x994080873c82ef 0x1e0c2d1817102ea) (w 0x20bc4744175955e 0x1e0c0b981750cb6 0x5de0bb87a5155e 0x2a423b9c47f0bc9)) (q (w 0x5dc3c687898bf6 0x23a20bbcab50f42 0x5dc3c847a58ce2 0x2ad611d896882ef) (w 0x1a8a1cdc39b098d 0xb9c5094abb8b7e 0x5de2d48176957b 0x16ac0bb8aa30f1d))) (q (q (w 0x2a8c2ff87909547 0x13ec55487948f23 0xa9c442875e8f2b 0x5c4537825f0f42) (w 0x1e3c1eb8aaf0f06 0x23d43ca417182ee 0x5c433086050f36 0xa240808781046a)) (q (w 0x108c39e89031272 0x2abc3c1879902e6 0x1e443ce81770f1e 0x196c4178ab68203) (w 0x4040ba878c82e3 0x1cf421785ab02e2 0x29c2080c1770f1e 0xc4185417181e6)))) (q (q (q (w 0x5ce21688688063 0x165a0bac37d0619 0xa6c053811b0a1a 0x132e16e84ca82ef) (w 0x1a722cbc2dd0d35 0xb74350469b85ba 0x1a761c08a5e85bb 0x29920b8c42d02e1)) (q (w 0x5b4541442d86ea 0x1cf61418a7e8d43 0x1b423afc2871271 0x13d42e346d18b42) (w 0x6a600181a88b8f 0x15fa3c0c5a30f0d 0x13fc3cf457f8b36 0xe4624683908f07))) (q (q (w 0x6a239ec2530e79 0xebc1c8406380c6 0xe4646a87488353 0x285a298c531027d) (w 0x208c3c3c6bb0e4a 0x1e3e2d380e70f1b 0xc5c07687870825 0x169c3a286230c06)) (q (w 0x4a422547918202 0x20dc12d8355017a 0x1c7c39288310d46 0x103c18a869b0be2) (w 0x1d14076860f0f0e 0x1e3408087910b4e 0xf3c2cd85a70f1e 0x4a617482ef05da))))))) (q (q (q (q (q (q (w 0xfba12dc843142d 0x1c3435485d10252 0x4a61e7859b04b6 0x4a41f5825b0d51) (w 0x992094c3cf0b36 0x23841f5425b831e 0x1c961e782ed0897 0x482343c1010d0d)) (q (w 0x4f409f800502c2 0x195a09ec9b9034e 0x17a232bc5c308e6 0xde4018478786f6) (w 0x28d426d478f89c2 0x17a23c8c5a104ca 0x26215dc5290576 0x3cc36440998506))) (q (q (w 0xc070479581f2 0x1b1424a40e18012 0xdbc1f544958ce6 0xdbe418886308c2) (w 0x40430186230179 0x19ce06989fe817b 0x1e6607980c3021d 0x2f21cdc39b0981)) (q (w 0x130a3cdc0e701da 0x15623cec3c108fa 0xb32106c20d0422 0x1e7e2d3824713ae) (w 0x4e411082050521 0x8160a88627026e 0x17b2110c71b0be5 0xc6a148c5bf0912)))) (q (q (q (w 0x123444045ed8d1a 0xb3238dc1010912 0x20de38c87a18d06 0x23561e183bd000d) (w 0x2301c1010c05 0x40430740018202 0x182608086088c1f 0x1952306c1010c19)) (q (w 0x4041f646558202 0x194e080865287db 0x22020f1c10103c5 0x40450248818202) (w 0x1b9e08086e691c3 0x2a5a4dcc101151d 0xeb42b541018202 0x15ee2bd891a93af))) (q (q (w 0x190630686410361 0x18e248dc2891265 0x1b3a499c1930c1a 0x1fec0088007001a) (w 0x2816307835493ff 0x9923c3c3790f0d 0x940eb4a358312 0x26cc3a441d783ba)) (q (w 0x166432e49b38eae 0x824103813e8cbb 0x242e0bd890a94bf 0x1b042334a6589e2) (w 0x6c49944678cb2 0x1a6a499c26104c6 0x14f2537c3170202 0xddc25f420f841e))))) (q (q (q (q (w 0xa9c515453d86fe 0xba45024a2b8b46 0x35421b840694e3 0x6ac276443785fe) (w 0x2a0e023832c94ff 0x9ea547c1890395 0x13aa4a4c1cb1292 0x142c28484ed00a2)) (q (w 0x4440518112952f 0x146628c88809547 0x91c0e588c104c1 0x17b2460c5a10312) (w 0x2a4c26f45ed8c1e 0x141c0f48a9389c2 0x33408541e98a16 0x2abe07384109553))) (q (q (w 0x159255bc04d0c21 0x12c4764abf8792 0x10ec196404b809e 0x219c1664ac1884e) (w 0x2b0e036834e90cf 0x1732077c00101dd 0x1382562c5bb08b6 0x1842283c50b0a0e)) (q (w 0x7bc28484ed152e 0xa243aa41ef8a16 0x1fea3aac5ad03de 0x23a2563c7550bf6) (w 0x14242768ac98356 0x2b2e38c86710a16 0x142454b8ac109d5 0x16c43fd850b06c2)))) (q (q (q (w 0xd8414281ee86c3 0xaa456586f683df 0x20542dc81ef0f8a 0x17fc4068ac71022) (w 0x13b23aac7550ff6 0x141c0f781e9039a 0x14241b087551006 0x245c19b41e98a16)) (q (w 0x144c44041ef89ae 0x242448343618a2a 0xb32284c5cd0a0f 0x1684130450b853a) (w 0x231c0e545158312 0x20dc37b45cd85aa 0xbb422d83d08eab 0x62c17a84da87a3))) (q (q (w 0x1224246869e8f8b 0x194c0d786088ff7 0x203611a82cc9007 0xdba408c3690ab5) (w 0x304497436f879e 0x20de31e81b0902b 0x1822463c0671551 0x6f4473490981da)) (q (w 0x6bc30641bd859a 0x21861768860922f 0x195254bc0bb0c11 0xe242ac4185830a) (w 0x4b41664aa98726 0x2b06076860e825b 0x1234207838f13c5 0x19d4361846893c7)))))) (q (q (q (q (q (w 0x2b1e23e813e8ceb 0x1a341aa83d10635 0x1040e3431b8c1e 0xa940c6825e8d1b) (w 0xbbc18a8a049597 0xa36146861c959b 0x17a44b3850f1375 0x11742318a049377)) (q (w 0x6c0e54acf816e 0xe3c2a94ad1802e 0xba41aa4387870e 0x60c152825e95a7) (w 0x2b5e2df835495ab 0xe3e2f985f1071e 0x18d256cc53b0be5 0x2b6e0c482470306))) (q (q (w 0x2b76307831b0d35 0x1964344831505ed 0xdb423486c10d86 0x196633b84ca85ef) (w 0x132c30e4689862a 0x14861b885208997 0x1b0e230845b0d3d 0x1d963f0847f0ec9)) (q (w 0xfbc1f8836d0d0d 0x2b4e56983ea8d0f 0x2b3256fc00300f5 0x1f42566c2e9062e) (w 0x5943ae4ae18b86 0xe601c868c8ebb 0x104c01e8035038d 0x8cc0ae40398072)))) (q (q (q (w 0x1a3612e82cd059e 0x204633a83711021 0x2042014c0290401 0xe2100caa9088e) (w 0xd5431981010d1a 0x96612c861c8c67 0x137a265c5eb0995 0x2c4567468d8b16)) (q (w 0x1ede07387b69023 0x2b3600e8acd0bd9 0xb3a571c52d0349 0x7c2099c133025e) (w 0x7a42b141f183d2 0x23ae0f488ea8ac7 0x236248ac1e91229 0x7a449248d983d2))) (q (q (w 0x7f60f481fc924b 0x1a46ec1e911b9 0x7a4006400783d2 0x460f48010801b) (w 0x27324e3c1e9138d 0x7a44e549cd83d2 0x221e0f488869397 0x29ca544c1e91511)) (q (w 0x7a454c4a7383d2 0x23560f488d49533 0x2992102c1e90409 0x7a44854a6583d2) (w 0xa36126828c83d3 0x4a0cac1f90329 0x8d42ad41f9800e 0x9140c0826c9217))))) (q (q (q (q (w 0x2b9600886c684db 0xefc1dc8a99000e 0x2ba6306818495cf 0x2bae1df83b90fa1) (w 0x241a576c46f0d99 0xe2419b4aef90c6 0x340fc4389871a 0x2a6c0a941f98022)) (q (w 0x175a045c0f50116 0x34572438d8552 0x7d41664a9b800e 0x19520fac2611266) (w 0x104a499c29f054a 0x5e41384ae5862e 0x2e43a1417d82fa 0x8e402d4af18e72))) (q (q (w 0x2b960768ae495e7 0x1d7644f875d0ed1 0x137257ac06b0225 0x6745304af78a22) (w 0x30406686ce95f3 0x8f412081f095f7 0x81608b82048483 0x636152818d04c1)) (q (w 0x1cae0b5816f0e55 0x1f9a57eca1f02b9 0x2812438c8711502 0x183c5694aff85ea) (w 0x3d40854ad39022 0x3c41024b0180be 0x2dc0588ad2840b 0x84610881b095a7)))) (q (q (q (w 0x29c253cc43d14f1 0x14ec2f74a7185de 0x3e00782049607 0x7e255dc69b1575) (w 0x42a582c499093e 0x2c1e05680b90eba 0x17f62fe83bb0985 0x1552584c85f0599)) (q (w 0x18243614b0b8a76 0xfc41f580b30176 0x27ec291868c961b 0x17b61c385ec8d1b) (w 0x1d643ab868d0ea1 0x239c10885f28d1b 0x29c43078aba8423 0x1b3255dc2ef05da))) (q (q (w 0x10fc0874b0f8932 0x2ace55984ee9623 0x2c42589c29909d9 0xdb433a4b1182d6) (w 0x16e41578910962b 0x2c5e4bb87049223 0x1dca0ebc23d03ad 0x110454047738bf6)) (q (w 0x2c6e2fd85ac9633 0x23ea58ec199123d 0x2c7e15784650a0e 0x54a590c54109d9) (w 0x77a591c21d0436 0xf242634b25847a 0x2ca61798674964f 0xfc22fec49f0bf9))))))))) (q (q (q (q (q (q (q (q (w 0x6a44318ae515a6 0xf3c33d867d1056 0x4744f842d185a2 0x1a8c3348280823b) (w 0x2b9420986890362 0x1adc2cb86a28d13 0x18fe2dc863f0d12 0x18fc361848d0f19)) (q (w 0x18fe22d8461079e 0xa0457282dd106d 0x1c34338882b0c3a 0x1a262dc88fb0e32) (w 0x265a3c6c48915a5 0x14b40f84837857a 0x269448f81f0932f 0x77c10a88dd150e))) (q (q (w 0x141c2e8491f83b6 0x17c07a88508a0f 0x2c94300889c934b 0x1ddc58086cf00ce) (w 0x5f413a8915113e 0x266c067827104a6 0x73c2c88b20950f 0x220c08580ab122a)) (q (w 0x2c0436780f1022e 0x66c067889f0eee 0x220c14e89710ffa 0x227c3bb8b010d9e) (w 0x6044cd85b9019e 0x13a454387e10336 0x13a440080cf02fa 0xf3c58f87688157)))) (q (q (q (w 0x17c36441cf8fc2 0x2b4e12081df150f 0x200258fc05f14f5 0x2ae27480ab039e) (w 0x73e033805f0d8d 0x24540f882510131 0x13a405587fe9657 0x82c31f86888157)) (q (w 0x9c414e8915048a 0x16a40be83cf04ea 0x19e407887788c7f 0x1cf431f86be8cf3) (w 0x6ec4cd8679033a 0x1b2231fc0e3019e 0x231431f88090e7a 0x10fc0b58b110086))) (q (q (w 0x158c2d6463f819e 0x2c044d486cf00ce 0x227c3bb819d0e7a 0x1a264cd80cf0fee) (w 0x138c270837b0a65 0x2b4c0338b248d7f 0x2b4c35f880895a7 0x245415982b904a6)) (q (w 0x5f413a89a904e2 0x67440442b3819e 0x1d1431f86890566 0x81c16342b38156) (w 0x26a413884e104a2 0x1fda15cc19d144a 0x2022163c2b909d2 0x18fe1e7876b1222))))) (q (q (q (q (w 0x1da2344caab09c1 0x1b2235fc3cf1222 0x34c27486bf163e 0xacc16380ad0186) (w 0x19e408742c78156 0x18fa35fc7791602 0x1de40b286bf015a 0x1fdc21f88091336)) (q (w 0xacc163819d0336 0x245413a42b38156 0x29ec36342c7819e 0x85416382b901a6) (w 0x1cf40e781df03b6 0x73e3d18807033a 0x73a055c0ab0566 0x24ec055859b0b3e))) (q (q (w 0x76c02f8ab28157 0x9d44d488dd0366 0x13aa0e7c40902fa 0xb841ae82e5150a) (w 0x22840ef81db036a 0x30c5078951020e 0x7720e7c1cf01a6 0x2acc159c21900be)) (q (w 0x2640d9859309da 0x136a04cc2bd1656 0x26215cc59f13d6 0x2b3a04cc19702f2) (w 0x1b4c41581a915ca 0x132404f889509b6 0xf3c2048ab30d9e 0x27e17685a90b3e)))) (q (q (q (w 0x8ec168815b0e61 0x27c02f81dd044e 0xbb42d4859f08ba 0x8ee50485ee813f) (w 0x1aa42be84c91086 0x7a404f89070572 0xf3c14e82b511ba 0x66c0cb818102f2)) (q (w 0x283c3fe82ed0b52 0x200420480990ed2 0xacc419409993f2 0x94c0f881e90d9e) (w 0x5e404c826f04a2 0x1f844fc819b032e 0x2ac0e7874513f2 0x1b3c0da823a8133))) (q (q (w 0x132435488431002 0xbb444a83f10afa 0x1f842d4859f079e 0x26405680c313f2) (w 0x2ac0e7819b0302 0x2644fc87f68133 0x177427040998156 0x247a04fc2751352)) (q (w 0xc2a0bcc19d1142 0xb94529419b91ca 0x1cf40bc806700be 0x2ac1f18099033a) (w 0x1bfc38c40999276 0x7840d882808157 0x190c00d81910f36 0x2b941aa83f10c76)))))) (q (q (q (q (q (w 0x19c441581a910d6 0x1c4c232846108b6 0x1bdc28387190e1a 0x16941e785b912f2) (w 0x1d5c3ac82ed0b3e 0x9c414e82450e92 0x280c19d41b584ea 0x6442f780190a6e)) (q (w 0x135c31b81f70992 0x2bdc4a286c30dee 0xbb42cf85b90a22 0x1c5c3ab81a90eb2) (w 0x226442186950db2 0xbb41f886a90d5e 0x2643a281bb079e 0x2b43a4859f0b4a))) (q (q (w 0x2643a281bb036a 0x64604c875112da 0x1d6a0dac59f0841 0xf8c32f80990322) (w 0x2c2a0c8c0990812 0x1c6c42186f110be 0x1b54230845b11c2 0x185c15182ad0da6)) (q (w 0x1d5c288897915ee 0x16a4176859f079e 0x1d6c04c87450b72 0x161437f41cf8132) (w 0x73c3ac423b8d66 0x6460c881810132 0x1d220e7c66904f5 0x25b43a880990322)))) (q (q (q (w 0xf8c204865f0132 0x17e42d941918132 0xf8c58d865e84e3 0x6460c880990812) (w 0x16b42b18aad09c1 0xa060ce84cd15f2 0x138c270802f1555 0x17ec1f18280805f)) (q (w 0x6442d8889d0886 0x64604c840907c6 0x170412689f3137d 0x6464bb81908503) (w 0x2660c880990e9d 0x9d4128819703e1 0x158a0c8c91504de 0x145c28c41978692))) (q (q (w 0x9d6078801284df 0xace237847d0021 0x2643a189fd0f7d 0xad644983ea8133) (w 0xb1e2cf898f07d5 0x5ac4c68aa30025 0xd261de807a85a3 0x2b92210c2850131)) (q (w 0x14661e7890710ae 0x167c1f5823b09b5 0x2b9418b897c8477 0xc2c46c45638b52) (w 0xdcc0cf830a8b67 0x17842c584df09c2 0x6ac189896e8c2f 0x18ee23f8a548c6f))))) (q (q (q (q (w 0x26443984210e85 0x11042da40998376 0xeb426481ee8b6b 0x272449f8b210626) (w 0x23ac12081e90a82 0x11ec0fc41ef856e 0x2b94586424188da 0x19bc24688630d76)) (q (w 0x91c13d870b0cd2 0x18fe0c78890856f 0x1b0c1aa86090202 0x23e2321c45b08c2) (w 0xada32fc48d062a 0x23da15bc5a3079e 0x3b4321848d062a 0x1afe17683cf01ce))) (q (q (w 0x2b2c0c78b090dcd 0x1c7c359890d04be 0x168c1f887810cfa 0xc5c0598adc8e7b) (w 0x104c1f884d7070e 0x20ac43586d70c26 0x63c38687130e2a 0xbb42d189710dee)) (q (w 0xf3c288865d08c2 0xe1c18b831a8f37 0x20ac44c86f10826 0x2ec36986db0daa) (w 0x15f40da84d70166 0xbb432e84610f36 0xc6e28885a3079e 0x119444c87170719)))) (q (q (q (w 0x17b2369c5a312d6 0x104c02080b30176 0x20ac309827d04c6 0x1c3438a8671121a) (w 0x168c1e786f70e32 0x1b72020c2470a22 0x14442d184d70dfe 0xc6c020857d048e)) (q (w 0x91c055427d8552 0x208c1c384948157 0x198441586130826 0xfa438482630cb6) (w 0x9f417980ab071a 0xf3c18d80410b76 0x91c28882a90b46 0xc5434b86aa8157))) (q (q (w 0x135c32186db075e 0x168c1e782ed0cba 0x1b2a13ec5110552 0x10fc588804301e2) (w 0x1b2c02f8a008087 0x1db446280430182 0x266c4b2877b0eba 0x102021c43f1032)) (q (w 0x1d7408780e30636 0xe1e3a2843f0132 0x253c071831b0fcd 0x26bc3b8816b1622) (w 0x14443698745070e 0x1bdc3868843079e 0x2c2a1c3c0990552 0xc64207438d845a))))))) (q (q (q (q (q (q (w 0xe34373871b1102 0x2332124c2630492 0x1c644868387015a 0xaa42d180430dee) (w 0x9f443840438132 0x2ac07180e701da 0x1444369877102d6 0x10c2be85b91032)) (q (w 0x10e04c83cf0e8a 0x141a055c5ff0ead 0xf3c18d827d8d7e 0xc6615487450b46) (w 0x1902020c7450081 0x10412388e301da 0x1d6c1c680418632 0x14440dd80b30176))) (q (q (w 0x1c5430987190ce2 0x26415486f70e8a 0xbd4124875a8633 0x17541f88acb08b6) (w 0x184c3a2831911fe 0x1c54486882b10d6 0x1bdc38c870d0e26 0x144415485a3079e)) (q (w 0x16e43ad43198132 0x17fc02180ab0632 0x1b5c58b84d68087 0x206428886f70e26) (w 0x10c2ba85770b4a 0x26415485ff0b46 0x2cc05d80408087 0x19c42d287450376)))) (q (q (q (w 0x1c54309838d0e32 0x26415485b90dee 0x63c12440418a22 0x17543328acb08b6) (w 0x20ac30980410c2a 0x1c643868715121a 0xf3c2d285b90dee 0x1d1404c82a90b46)) (q (w 0x1d5c3ad80418a22 0x10e2ff80430512 0x1aa2055c9770fc9 0x168c1f8889504b2) (w 0x10c4fe875884b3 0xc6e14487588633 0x19e2021c0430632 0x2c44580843f118a))) (q (q (w 0x1de40b080ad0ea2 0xb342a6892a8633 0x210c33e87190bde 0x98c32d8889121a) (w 0x25943b58319070f 0x20142d182471336 0x169404c82a90bfe 0x1d4218cc8090b72)) (q (w 0x10c40383190512 0x67c18084e68087 0x122432c86a28633 0x1c2c33482e9091a) (w 0x168c1e7827b056e 0x7d215bc5b9048e 0x29c21f4c683121a 0x1c6458688fb08b6))))) (q (q (q (q (w 0x39c32f83e90d66 0x168c1e782b701da 0x1bca15bc2470552 0xdbc32c44958dfa) (w 0x19a424684890d46 0xf3c2dc827b0e16 0x1d14273c2470b46 0x38c26780990b4a)) (q (w 0x16ee0c08a108aef 0x1d6c2eac28913f9 0x133c27345778aee 0x16222f6c5a50e8a) (w 0x3b41f481010d36 0x168c1e780b3048e 0x16e42d287450552 0x1c9c33e89048c87))) (q (q (w 0x98c1f488890e32 0xaa412380ed01ce 0x190c1f4c5b90b4a 0x6ec2ea87570bda) (w 0x1d1404c84cf0b46 0x30454381108bdb 0x10fc588816b019a 0x182c3b8875b0512)) (q (w 0x2642bb85ed048e 0x1d62021c5ff0086 0x1b22021c0430baa 0x173a2bbc0f501e2) (w 0x20c4351826109aa 0x9f43f044d59112 0x89c0d581dd00de 0x19a416688e304f6)))) (q (q (q (w 0x91c2dc84d50cfa 0xf3c3fb88010b52 0x7763a282a90b46 0x2622f6c84711f5) (w 0x776144804303ba 0x19663f088551501 0x7760ee80430e9d 0x77432ec0430ffd)) (q (w 0x158c01b892283bb 0x22345154037862e 0x19e60af88c68ccb 0x133c07184e71001) (w 0x1d140ee80990b52 0x1d7432c46bf8086 0x16a40dd899b056e 0xa2440082470c16))) (q (q (w 0x1afc3a78099099e 0x19743a281dd0086 0x118422d88808087 0x19761738a1483bb) (w 0x139c13d84d50cd1 0x169415485a3079e 0xada26ac2470b72 0xaa42d183cf04fa)) (q (w 0x25aa13ec5b90b4a 0x288215bc2470cca 0xf0426344e78b46 0x6ec13e84d48ccb) (w 0x265213ec7450132 0x11f436646bf8512 0x26c26284c70932 0x1d2442a8739078a)))))) (q (q (q (q (q (w 0x2641e7827d056e 0x9f621d88788137 0x1d6c35f80430135 0x3ac26a409b8d7e) (w 0x1d6c1e2c7450e76 0x26e35f80990136 0x95c57889110e71 0x5841e246d38b46)) (q (w 0x2641e7875b0da6 0x1d6204dc09b0d7e 0x24d204dc09b0d7e 0x1b4e02183c58512) (w 0x1d6c26a80410c85 0x1d1404c81bb0eae 0x135402083e88c87 0x1b4c3ab875b0c86))) (q (q (w 0x1d1404c85a30376 0xf143ac40418136 0x16d2020c0430082 0xb243a7409b8512) (w 0x1356164875a87d3 0x106020804307d1 0x1d42021c50f13ad 0xb4a2dac7f70d7e)) (q (w 0x14ec316864395fa 0x2b943208603045a 0x20ac30988e90f6e 0x1abc15386830ce2) (w 0x139c0c786b30d52 0x168c1e7889107e2 0x1b4e425824705da 0x1a5431a80190675)))) (q (q (q (w 0x1abc152829f0ce2 0x22441f884e70d66 0x84200cc2470b46 0x441788430c7a) (w 0x224413282ef0cb6 0xfc231ac2470b46 0x218c1328687003e 0xb3236bc5a31112)) (q (w 0xec41aa461b8c36 0x14ec32146db8202 0x19043418613045a 0x22a433587270e46) (w 0x842321c6090c62 0x154a335c6690e3e 0x1a8c29083690bd6 0x1b941aa83eb054a))) (q (q (w 0x40456681f514de 0x1aec33d8ae50826 0x19b4337882f0c26 0x168c0dd83cf04f6) (w 0x123412380410b92 0x2cc43188890912 0x1a4c2a941f58132 0xdc41b485eb066e)) (q (w 0x1a6c1aa83eb0d46 0x3b4206810114e2 0x91c2d183cf03ea 0x2cc4318489091a) (w 0xba433a41f58132 0x218c0fa83f107de 0x172404c85a3079e 0x7d6244848d0082))))) (q (q (q (q (w 0x29c419b86db0031 0x9ec3db8ae5081a 0x7d433486910d6e 0x91c1e7848d0912) (w 0x184c10641f58132 0x23a410886410e46 0x156a106c0010c7a 0x1a54309833f15e6)) (q (w 0xdc41b4820d0cda 0x168c55d835507d6 0x187c0808863048e 0x832108c0bb0c06) (w 0x8441d7831511e2 0x39c07681bb079e 0x19ac04c80bb0e16 0x4321863d0b7e))) (q (q (w 0x26412381bb0176 0x1c2c07380ed1096 0x83651688228003 0x2ca41f74211848e) (w 0x22244318a2b07e2 0xbcc57f45218b46 0x104c00f82f68bd7 0x28ac13283f107de)) (q (w 0x19bc44488630d76 0x168c1e7827b0cd2 0xbd431f42f7848e 0x160412c873c85eb) (w 0x92e12585eb0b0a 0xd5432985130719 0x243412d860f0c12 0x139c35982a5053e)))) (q (q (q (w 0x9662f585a307e2 0x96e1f88b1507dd 0x92c29086f104b1 0x122429081ce8497) (w 0x73e12383cf091a 0x212cc32d09e5 0xbda000c0990172 0x139a17bc5a90912)) (q (w 0x16c19f44f385ce 0x241c10083690472 0x1a5430983550c3e 0x19b4080860310c6) (w 0xf3c41e80370cd2 0x123402085c90376 0x2ec05982470912 0x26405c81f505da))) (q (q (w 0x116422540378b4a 0x1cc410283b70403 0x2c1c51e86cf00a6 0xbb401b80e30cf2) (w 0x258458087e103ea 0x2b405c87690eba 0x1f3c3c985a3079e 0x121c2d285f90ffa)) (q (w 0x264400848f0eee 0x1042fd874f0512 0x73e0e782f68897 0x48c0af81f50cb1) (w 0x1d3c144848f0eee 0x1ff4076824b01c6 0x12340e780e70bf2 0x112c40085a50912)))))))) (q (q (q (q (q (q (q (w 0x1042e485fb0f9e 0x1962125c3cf0132 0x139c45b8a7102aa 0x39c1258769054e) (w 0x112c0e780e301da 0x168c1e7874f0512 0x122424685a50f9e 0x20042e48099048e)) (q (w 0x1f82125c0410bf6 0x1f3c0008b0700de 0x2643a782890b4a 0x2984266819a8897) (w 0x18d436981810fee 0x57c33c8b190fc2 0x1f3c0dd83cf07c6 0x3b407185f90ffa))) (q (q (w 0x1d3c144870b01ce 0x20042d288490eee 0x16fc538419b8bf6 0x23cc45487e1062a) (w 0x55441588431632 0x28ac27388b70cb6 0x112c0cd8769054e 0x38c07680e70512)) (q (w 0x91c385874f1092 0x1ff440085a50496 0x2642d183cf0f9e 0x66e02085f90bf6) (w 0x92e35e86711079 0x6043388ac903b5 0x168c1f888910d66 0x272447589c683b7)))) (q (q (q (w 0xb2439f87570e72 0xfac20984590626 0x19a433788630d76 0x16942d183cf107a) (w 0x804102444b8172 0x1e4c3b487770766 0x1ac21f86cf0e62 0x43c029806700be)) (q (w 0x168c144875d160e 0x2b7a02fc0b9015a 0x17944f88137057e 0x288c36685c30236) (w 0x1cec23f81610bfa 0x17c3a787570e72 0x3b4080835506ce 0x2b41e7844b01c6))) (q (q (w 0x123c24387450172 0x1040cd8489091a 0x3b4125405f8132 0xf3c02f8a7115ca) (w 0x12343a280b30b4a 0x1cea02fc0990912 0x19e3a787390c76 0xa2404d82710fc5)) (q (w 0x10402f885500ce 0x121c04c80b90336 0xec433a405f891e 0x1aa4347833707d6) (w 0x80621f84c480d7 0xe32102c19b0591 0xcdc32086970df2 0x20bc1d8851311d2))))) (q (q (q (q (w 0xbb4080806b06aa 0xdc0fa80ed081a 0x17242d181bb079e 0x2e405985a50082) (w 0x123404c87450176 0x130201bc05f0912 0x26c3ae87e10eca 0x123c01b885500ce)) (q (w 0x2e40cd8041090e 0x283c3fe40378132 0x1d74087843f00bf 0x19e05c80ad0512) (w 0x1b340f785c30ee5 0x297c29185270b6a 0x11fc39f8a890a1e 0x11fc2fe80ad0b46))) (q (q (w 0x1d3c39d81610eae 0x38c07580670e72 0x16941238037041a 0x26405c80410336) (w 0xb9c176868c8137 0x1ce423f85c90136 0x3ac033874f0172 0x91c01b820d01c6)) (q (w 0x264020819b0b4a 0x26c13e87488137 0x1ce439d847f02c2 0x3ac033874f0eae) (w 0x104123820d01c6 0x26405c85a50336 0x16940004067806e 0x603380370e8a)))) (q (q (q (w 0x401bc8550b55 0xcbc30c40018336 0xecc02d40678812 0x187c1aa833b066e) (w 0x1484301860f0d22 0x1d14538801905ea 0x39c206805b848e 0x123424481cf01da)) (q (w 0x172404c81bb079e 0x1d1400085a50082 0xa9c45689c68137 0x29c418984e7053a) (w 0x1d3c39f85c900b6 0x183c34d405b848e 0x28ec17782ed039f 0x1b320f7c5a309ce))) (q (q (w 0x11fc0b0888b0bfa 0x7bc14e82a70e72 0x1b020f7c4450b7e 0xfbc234801f0c06) (w 0x218c515826507e2 0x23cc35e86b7121a 0x7bc02d8353062a 0x17242d181bb079e)) (q (w 0x1d3c000819b0082 0x91c10680e701da 0x26454e873b0b4a 0x26c10287450eae) (w 0x16e0cd8036803f 0xb042f2401f803e 0x340f689250b86 0xca414c8223009e)))))) (q (q (q (q (q (w 0x7344b784ed1566 0x284c271852d0a56 0xfc41f782e708b2 0x13342d683cf0812) (w 0x23a41c6864083df 0xc2c3388613002a 0x239435986af0a1e 0x13340f784e309c2)) (q (w 0x6043a7873b0ea2 0x3b407386350592 0xf8c04d820d0da6 0x168c12b81bb079e) (w 0x1524000819b0082 0x2644248745048e 0x16c197801f0b4a 0x218c36a82c68003))) (q (q (w 0x1d6c14489f8803f 0x2e43b840419002 0x66c00084d480b7 0x26e0c089208003) (w 0x239455980030615 0x66e0c081ab14c2 0x10420fac18715b5 0x27e43d542058a6a)) (q (w 0xbb4447424b8e82 0x7d2138c5a30312 0x1acc3548671051a 0x98c1328187039e) (w 0x73e12386b3121a 0x9f60d783171245 0x13ac0d583131245 0xe64261428d89da)))) (q (q (q (w 0xeac47642bf8742 0x25ba160c545074e 0x87c11182250946 0x1644d342c78a8e) (w 0x22542c28270862f 0xb1e16082c684e3 0x71a1a9cab113b5 0x20ac302840f0c6e)) (q (w 0x9c21d3c65b0cc2 0x9c62d1818905da 0x83216bc2d714e1 0x2af41f543ab891e) (w 0x6d21d9c4590bb6 0x168c52c41b585da 0x104629f84f087df 0x111619d882d11e5))) (q (q (w 0x8121d5c0eb0755 0xeaa102c0ed035e 0x2b8c271444b848e 0x68c271446989be) (w 0x13427744c58602 0x139e58984ee89ab 0x28a2289c4f904e1 0x11644dd4521893e)) (q (w 0x167c43186d5120e 0xc7c208452d85da 0x14d614585ac8823 0x25a22a2c52903e1) (w 0x214c145423f847e 0x17ae2fc80368b6b 0x150459082150acd 0x16b42da85aa8acf))))) (q (q (q (q (w 0x150e2a185648b6b 0x13841a281fb0ad5 0x1e3c2668a131526 0x21f42668a130b56) (w 0x2a4c0fd84e0868b 0xd16291834483f7 0x13e42d181890d61 0x222c1cd8ae08c3f)) (q (w 0x10fc23f816b0ee6 0x17e43ad88010ee2 0x13ac1cc85648c6b 0x27fc28784c90a7e) (w 0x1164239861f0572 0x1596176818909f2 0x2c8430fc21b0945 0x14a44ff81f1074a))) (q (q (w 0x271c2c585c30b8a 0x40c2b285e50bd2 0x1e4c20485ad0b56 0x9c405c87691116) (w 0x1d742fc83cf09f2 0x16943a7844b0eee 0x13e413880b90c6a 0x256429a4529879e)) (q (w 0x14a629485f90acb 0x20042fc89590eb5 0x23f42648b208c6b 0x9840d586610db2) (w 0x1da412388e911d6 0x15c433481890f26 0x18d42b284f9053a 0x9c417680b90a52)))) (q (q (q (w 0x168c2fc83cf09f2 0x25643a842718bd6 0x9c62fc82710fee 0x25b42d5843f0515) (w 0x17e413887bf0a53 0x13843c3803084e3 0x17e44cf858b09be 0xd1413840318a46)) (q (w 0x1eaa138c5f907c6 0x9c613885f90a52 0xd163f38a1d0eb5 0x2552104c2090269) (w 0x17a42f2850f0b6e 0x15c433e82cc8a53 0x25410b82428b6f 0x17ec4004095813a))) (q (q (w 0x6b43068932842f 0x23a43db8039059a 0x20bc41586050cfa 0x99432d86611112) (w 0x168c1e7824705ea 0x8d427b81890b4a 0x1ff43fb87cf0ff2 0x16d42fd82711002)) (q (w 0x23d433388e68bd7 0x219c1304635835a 0xf3c102860d1266 0x91c0c482350b46) (w 0x1ff231bc5a90c6a 0x1adc01c463f8bf6 0x1d1431b46438c8e 0x16da32cc5fb0ff2))))))) (q (q (q (q (q (q (w 0x18341aa893305e6 0x1d1405980bb0202 0x6bc49e883c85e7 0x169431a82f301da) (w 0xbce24484f7046a 0x18fc3fc8659091a 0x1fdc05980bb0bf6 0x17ec13885eb042e)) (q (w 0x16d42fd87ab0b6a 0x16de2e289968b6b 0xb2a1a2c2170689 0x11a2165c07b03ce) (w 0x1a1c1738015099a 0xe6427545eb87e2 0x7d41304659873a 0x132c44489bf03eb))) (q (q (w 0x39c0e785ea8997 0xf3c123870b040a 0x1eac2d284cf0b46 0x1e0a2f5c7f90f9e) (w 0x28c42aa866786d6 0xa9c0e7825a8cd7 0x3b436b867d059a 0x122412382f701ce)) (q (w 0x1fe411a85eb091a 0xf3c3fe87ab0f9e 0x169426785a30b92 0x9427142f78bf6) (w 0xd0c23445eb804e 0x43426684eb00d2 0x102438580e3058e 0x19d62d2844b0eee)))) (q (q (q (w 0x70c040809105a5 0x20bc30282130cf6 0x14ec0d688e90cda 0x183430489330c42) (w 0xc4c4ed4081846a 0x3b40d78923099a 0x202048c7ab0066 0x210c265408184ba)) (q (w 0xb3433d867d105e 0x1234048860d0102 0x91c225875d0cea 0x1f843fc8855046a) (w 0x1d143fe87ab0e9e 0x2b405c80bb0166 0x169401b85fb05ee 0x168c2da84cf068a))) (q (q (w 0x1d0a01bc271079e 0x20601b87b9143a 0xdc04085fb0f7d 0x2061bb8702806f) (w 0x131a0e1c5651001 0x17a212ec43f02d6 0xbde47585e50b6e 0x2aea040c0810bc1)) (q (w 0xcb400c8669070a 0xc4c02880e711d2 0x13b4275828d0356 0x112c0488777058e) (w 0x110c0818109048e 0xf8c2d584cd0b5a 0x168c19783cf0812 0x1fdc3fc87cf0b4a))))) (q (q (q (q (w 0x184c56a866a8033 0x8d435986af121a 0x1ff427d80188123 0x15941e785130386) (w 0x8d43d086b28033 0x10241f18618851b 0x6a44984345865e 0x18da265c315075e)) (q (w 0x1fe43a280b30176 0x132c17987f70b6b 0x16de3fe87f90fee 0xcb430883a50c3d) (w 0xb1c27684eb00a2 0x40c084844b0eee 0x10242d584cd0b5a 0xd142db85a5065e))) (q (q (w 0x662b281c30032 0x6429a89590f55 0x882081c63f0033 0x96a084c23509f6) (w 0x218c42181a90522 0x16941e786f10dde 0x14c38e86b28387 0xb9c0c0809d07e2)) (q (w 0x2a4c0fd816900ea 0x143c3988a1309c2 0x28c42aa8a1f075a 0x17241e781230386) (w 0x1fe43e7823509f6 0xe9c12f4075899a 0xb9c19a84e30302 0x1c7c148409d899a)))) (q (q (q (w 0x2741f887810122 0x168c2e48109075e 0xf3c28984fb0b4a 0x155424a825e813b) (w 0x284c271850f0302 0x122404883f105ce 0x1da4153809d091a 0x13ec2d185c900ea)) (q (w 0x1fdc26687cf046a 0x71203ac3cf0a26 0x1adc32788630136 0x86c47640918d7a) (w 0xe84091875d0946 0x92204dc777074a 0x118c1778ad50f06 0x21041f888890c26))) (q (q (w 0xb34146867d0d02 0x38c04d8769054e 0x103c209848f0912 0x14419681ab0122) (w 0x14e427584ed0626 0x13343a780750a6e 0x168c19785c90812 0x1f3c11a84fb0b4a)) (q (w 0x17ec10b87f70ff2 0x16d203ac3cf0a26 0x17ec3fc84cb05e6 0x6a429c89808123) (w 0x7cc549409d875e 0x15541d8850f0f06 0x42611a84fb1462 0x172408485f50ddd)))))) (q (q (q (q (q (w 0x13ec11a809d0e8a 0x72402a8a708387 0x1af4415864f00d6 0x13b418981ab081e) (w 0xf3c0e1853709d6 0x2e42d285a30b92 0x8d404e87450166 0x25ba035c4cd09f6)) (q (w 0x28c4189833314fa 0x193c4678613081e 0xa4439387210e46 0x70e11a84fb0b4a) (w 0x6ac20787a50d79 0x14dc27584ed0626 0xf3c266806b0386 0x1ae3fb87f90b4a))) (q (q (w 0x2e42d283cf0c65 0x1bec32786830e8a 0x20f20f9c6ef1056 0xcda0fdc5a5081a) (w 0x7cc17481fb0762 0x1bec379867111a6 0x1d142e484cd0212 0x8d404e87f70ff2)) (q (w 0x1ac244848f09f6 0x17ec08180750122 0x26a084c019042e 0x1440d5832d1296) (w 0x14dc27584ed0626 0x1ac24784cd0212 0x1d3c3b480910fee 0x85c08180750172)))) (q (q (q (w 0x17ec19783cf0812 0x8b4499406b8032 0x17ec03587aa80eb 0x161400f40198032) (w 0xf3c411820d0d6e 0xbda00fc5a905da 0x17ec2b2406b88fe 0x2c1200cc0190f7e)) (q (w 0x17ec263820108f6 0xda048c165087e 0x247200cc2710032 0xb42714037819a) (w 0x26e0348301021a 0x2a6054845507c1 0x210c444857b04c5 0x40e166867b0cfa))) (q (q (w 0x426123886704c5 0x9620f9c0ed04f9 0x7ee0468089044a 0x1eda106c02b0f99) (w 0x169c41e42178b52 0x2f63a280bc8443 0xf42124c59f0f89 0x16840c642598b3e)) (q (w 0x9c62cc8af6831b 0x251213ec59d1255 0x16a4572428d8b32 0x476004811c8523) (w 0xc5a0bec17d0321 0x167c392419189f6 0xbde2cd836e85e7 0x1462045c0090115))))) (q (q (q (q (w 0x13fc13743178b52 0xcce27f836084df 0x112a1a2c5a90755 0x8740fd43618b4a) (w 0x4a62dc812883f7 0xad210ec59f1129 0x10f416842b58b3e 0x8162d4820485a3)) (q (w 0x1c2a1b7c2d9071d 0x169c0e7438f8b4a 0xe9e2ce89b8839f 0x22a1d5c2bd1105) (w 0x304007408b86be 0xa062d38280801f 0x1d6a1afc97f06dd 0x27e4400436f954a))) (q (q (w 0x20021e8c75b050e 0x25d21f0c75b09d2 0xf4400c443d85da 0x2a7c552874e87a3) (w 0xa1c507444b8032 0x64519874888ab 0x17ec3f044958896 0x2842225c44b092a)) (q (w 0x1256291803104d2 0xf8c2fc845500cd 0x19c4327894880cf 0x1fdc3ae843d0d66) (w 0x60412287fd046a 0xaf406788371472 0x212c2d283cf0246 0x19c489874f050e)))) (q (q (q (w 0x144e19981b48947 0x17c429d857d0b7e 0x10f435488430be6 0x14d602b8a048a33) (w 0xbb4355862b0762 0x10f435786950b3e 0x8ec136827a8acb 0x14642448565081a)) (q (w 0xa4414e82a10262 0x1b6416682d3042e 0x1abc34186711056 0xbb421e86b30d52) (w 0x2743fc87f70ed2 0x244c25187fd046a 0xa1c3a285a5079e 0x42a11dc0670e9e))) (w 0x227c36780f51342 0x20dc1d581a30eee 0x9b62668287019e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,761166618121920597),(3,119860593524869),(6,119860593524871),(7,67103500276667713489936531),(8,119860593524883),(9,810728206269186100),(12,1139509673046237269),(15,42540427933748487246204891480413773846),(20,98967322140813),(23,8449626715836416032917),(24,9335137994715539505340),(27,66497856775238581711151237),(28,6937316980619277223369842771656711),(32,16979927166),(33,1153054007570047057),(37,8191250680721137983623),(45,702630816807034901),(47,139103254806640),(49,8412620622303807742087),(51,76473450430174651476516937),(53,77380587539285585618550941),(58,14905478176593420918833),(62,515044718053547161499015979150),(64,77380587633869427754893521),(65,62870636594538024132477063),(69,67103020661321796974485639),(71,549707643026093256057979797638),(72,76472860062306153809518644),(74,594274089346039146732810502280),(76,6235476935654773530676),(77,567044850271411143790996668549),(78,38387564205347329960124464),(79,77682818994166703393636500),(83,12081062043),(84,117661972979867),(85,1135030813504536648),(94,1918587496001439842308),(107,7859141737249454194841),(109,8117540287063193264261),(112,954862087519248519),(119,25994340227052891329839108),(128,15089819494550180372486),(129,38387674840760930791718932),(132,522450545680973844),(142,68010157747890537482051728),(148,38388006882171852031696969),(150,1441178271252455445),(153,175928101806101),(158,310374907631947240924395466014091417723028),(164,37886162312137710761158617878298353686),(184,118210990121107),(185,968389382095708310),(186,1026930679424852100),(187,76170665509897843189719195),(188,9335083926778918805640),(190,6789217066326523355284),(194,122105418945716624359235621),(198,1387164214124494893),(200,12101573059248096878609),(201,10773348923201055662084),(202,10773389486384832880644),(203,5213203259137621209263462988292265),(205,626466879220467564817838039077),(210,810742502202318980),(211,1026915284316102788),(212,15237582624165011775561),(216,1324083581899038726),(218,267426484283635822124312633364),(220,130857051938942),(222,96725503081953778834153509),(225,38051727525170578430948424088690434089),(231,3802449939067823204283339865544347686870859782),(232,101716705206406),(235,8892159402078050238597),(237,3732381831913349539282377173803028),(238,2535563671855448907461402672087084),(241,1769972931565568044),(244,102266125492391),(247,254441591874131851187672059700229309170437996661088276),(248,102266259734690),(249,3210102804130436554759),(250,28320028710929536108034655062333467516171972657158),(252,981897982156111924),(253,8338892201599882748047),(254,77380550699847784177729740),(256,9445746397715199426713),(258,3468379744108309454855),(260,71635791567149200395419796),(262,108313439338637),(263,1648379043718479921),(264,4353854987594887503894),(265,15680227885003563122702),(267,20804460563),(270,257522057164249056065618214932),(272,170432825565206),(277,2576168112700828905866535981408297),(283,4169450589554852831249),(285,42041460310739443240492338003573022740),(287,72845455265533977341075592),(288,9335065932723052249140),(292,107598235323386772274356229),(293,139100570320936),(298,102266662445202),(300,12544348975607361216585),(301,462804624399432961022109002072540758376468),(302,9445746396615687774361),(303,1387141674136010772),(307,128150748948012475185659933),(310,76473007708316887145455646),(311,309519165997544756919495245870),(312,107599010140684363212816420),(314,54407528636407517608443956),(315,20804059158),(318,1711436586065690677),(319,122060220833942),(320,4685995472758717956155),(326,14020088513050473963612),(327,15975429839976319565850),(328,1540278906820042759),(330,981889732597473426),(332,131957435981998),(333,124258908332187),(345,1013431426018943123),(346,267426484283635825972804730948),(347,562996688168853533),(348,257522057164280582913217036324),(349,9445872508950931742893),(351,9445746396615621009568),(352,1076474121133744278),(353,138551150149807),(354,138551150149788),(355,594283460624322215778756845718),(356,17181253785),(357,7527131865269501272196),(360,4564039868334647805547381726953524),(363,262470492295739760873408970758),(366,26374602851),(367,887298196832829572),(368,896305396087570564),(369,950348591616016516),(370,124804368744580),(373,107599010100150317097787465),(377,257522056942897136030431387656),(378,3726625153941189591045),(379,15385147574503235821645),(389,954875284611965060),(390,1026932878649892996),(391,1026937276696404100),(392,68916741666351189388239046),(395,3726656681889508171783),(396,1062975419631083653),(397,138550881624188),(398,1468220762757849094),(403,8191327264457945718919),(406,963883583378350214),(409,279807395833728110513388732462),(414,99136086640974748803276808),(418,572004987136524319),(420,68009789024702986265403524),(425,8818561598410118725766),(426,15053020595190753755202),(428,923326993851793540),(430,932334193106534532),(431,123324527485186520088412231),(432,572004987136548895),(433,986377388634980484),(434,119860593524899),(439,13490364542),(451,21104030036379033118615913971816218644),(452,12101532538946816909380),(454,13577375657532561621039),(455,572008835561725974),(456,900803498021822473),(458,1531274456545656852),(459,124825649582289029129879566),(461,9445746396616225054880),(467,34714098371530974360876913147404806476809793323014),(473,841876909533052773971400499282),(482,140752589234329),(485,594278926931101696093542547592),(488,1139503073157898325),(494,999919528296767638),(496,1482878),(500,17181704361),(502,1842030525603495980),(503,126035018231857714398117941),(505,129661574212671980068962324),(506,1013430876867567764),(520,132505044328614),(527,999917328065151126),(528,54710128814497624928985140),(530,1139528917520195737),(534,9445872495206566863053),(539,990909029500002437),(542,12544240880419607224340),(546,257519941138236355895284498440),(549,1139503070540636232),(551,138555311235258),(554,139104395632793),(563,262471399174598936929398964252),(564,76473007717332334281031812),(586,76473450452709699627720885),(610,1031448572972146821),(613,38387564191836531480715337),(618,124258102730887),(620,563012082606710825),(627,131956563361958),(628,15100977305),(633,59542732931841175828447252),(643,2535603292888619861285517658759228),(644,2535603292888878156238794730913865),(645,21476384816),(646,138555311210682),(649,10323015089890186556851727368241515356483939057684),(650,11363649245956354228265),(654,13429734148748914294828),(655,13429788193594314162220),(656,633893310161393813069164175510),(658,1085493419445756077),(660,348491185025003301196863690493279131648048),(662,567633528451905624252839729501815465197641),(663,69219342024604524800704644),(664,594282856124500891624589729940),(665,1135039063399170220),(666,17614096554156082378927494518110494726),(670,8744770122914773704864),(673,9445818463005819134127),(674,9335137999111840972962),(675,131957436039342),(689,31435281412784490186604551),(690,692767312589129939540321173791569684545326329446990495750),(691,1153054011597537455),(694,20804706326),(696,126034354072493372836585513),(699,716156463525953662),(700,210015244501075),(703,15385147558010427047996),(708,130568490055422470280331314),(715,26643038307),(727,139103321890969),(729,623994323798635252136325742724),(733,15839567909),(739,13577366650332836864017),(742,31434285135464528206888968),(746,15100879001),(755,9335178530960543547549),(757,125909249106053),(758,4686036008453630820412),(761,210015244632158),(766,76473450434699699634307231),(769,1751936540138848260),(770,3481897),(771,15237560077027937501210),(772,1787965337157812228),(773,562996686222671901),(774,1823994134176776196),(775,1842008532686258180),(776,95668787273862),(777,3481969),(778,4612100396326377136148),(779,5192923327529778987906955849826473),(781,4169450606598088523824),(782,124826092412252981700476978),(786,3318037),(787,67101249760377172994998414),(788,3383583),(789,2353017031244464389915278764572680),(794,4353940563682241404969),(797,77380587521269540660175005),(800,19948973304261589440970756),(801,1030001779834429645858621652999),(804,3449129),(805,68010047306143267042885789),(806,2695465),(807,3547433),(808,15385134029617613914138),(809,1783483730447679532),(810,1819512527466643500),(811,1153060607526084765),(812,15168315599),(814,15368822853),(815,4686035992510108131401),(818,77380144799410672119685280),(819,307042076661112990063823175724),(824,3547447),(825,65288783476248604302254213),(827,14942340130748496445506),(833,3547457),(834,3187055),(836,69219342056131922356371588),(837,3318087),(842,3481929),(846,138554573168781),(847,14610298737421724516418),(848,8301958157414907936913),(849,126035018231867610875183154),(850,127243944051482240049889330),(851,3252585),(854,8412616116498780954676),(858,131951059410985),(860,111225344855152481691631633),(861,3514711),(863,132506252026009),(865,119688268305299409180672066),(867,1134987379439861884),(868,80273342496894),(869,1080944183911415920),(870,119860593524888),(871,123155101302916),(872,107598382910851808959569961),(874,3416421),(876,3481957),(880,138548934582325),(884,277332120402534598015944507438),(885,846776247694598277),(886,1837530228068040750),(890,141295700902000),(891,14020088513050473963580),(896,623994626029900987564490457236),(898,1026930674659663941),(899,98966516506685),(903,75566055071195379098968221),(904,4624934140076169162931527503552660),(909,2576128491667288936085707345477676),(917,1013398437112283152),(921,1080947483116707881),(930,67),(931,8458230325794783761826883509592132),(938,4612235519711112560688),(942,88520953937948),(943,14295670937),(947,689132662241525788),(964,16980386005),(965,10921224649951651635236),(966,254429806989397411067508547601176586102542733056057350),(968,257522057164172478927826354196),(970,968358042658701438),(971,1441214007192395808),(972,65289927187903518518485139),(974,77380144799411770892746909),(975,571990141582049302),(1000,119860593524862),(1001,227057674731542),(1002,130857051930663),(1003,1711506404651393084),(1005,14020097521898996146236),(1006,14020088513050675388461),(1007,4624934147632914851794182187778205),(1021,119688342092276803664707650),(1025,2150098843603384418182525842767876),(1030,175929444237353),(1032,262471398990104467994314973190),(1034,66497856775239681491280019),(1038,175925887229981),(1039,1720444885033467998),(1040,210015244755038),(1041,12618104422856248696854),(1042,6383316631413488566420),(1043,3023205),(1044,108313439240333),(1045,3383639),(1047,3383607),(1048,3416445),(1050,544759509646406076895413289100),(1052,188574767759382),(1053,8302039248048467902494),(1055,170430141210655),(1056,12544308438262644121620),(1057,3383679),(1058,3137917),(1061,69824827531295),(1062,2576175539736601708340870654853168),(1063,14496997545),(1064,68010047175512486482985096),(1066,1777736),(1068,292182262422703458125880000532),(1069,3121473),(1070,10921215642752396894246),(1072,881448370657337257603008897060),(1073,3416405),(1074,124259243991206),(1075,20737130544),(1076,972895731106521238),(1078,1013428127752511638),(1079,65287861030954679141466247),(1081,101715093651496),(1082,3137857),(1083,2629943),(1085,9445746396066468855963),(1087,689132665060360244),(1088,262470492037476332793191841836),(1090,9335025395928627650713),(1091,124259243991208),(1092,3416373),(1095,287227781813447336650000859156),(1096,3136315825087020564500),(1099,4686035992507624718367),(1100,3514709),(1101,25692699239112873404039188),(1102,17181352105),(1103,88521223381022),(1105,8302007728899599098006),(1106,881448370804924729784841445381),(1107,314474553264290115619553845296),(1108,210015244730462),(1109,1139548159779184797),(1111,571990141380640800),(1112,3121461),(1113,309519165813126866775161995317),(1114,4279914870218672078880),(1115,4279914870218672046100),(1116,950360688592978068),(1117,38388006981251042021621798),(1118,1062973767880474724),(1119,4686036008453496340512),(1120,31435797822528365793714184),(1121,14496899225),(1122,65288783422205409042309253),(1124,109413085282471),(1125,1031448573777617060),(1127,3449175),(1128,3137879),(1129,3449161),(1130,1013429776952729733),(1131,170432221962262),(1132,9298240002969432588484),(1133,76171182140342292813521032),(1134,1139514621721690274),(1135,1387172460931489828),(1137,170432825540646),(1138,1139536614974398628),(1139,170432221585446),(1140,170432825565222),(1141,1139514621251829917),(1143,68010268680583500598075549),(1145,1540282755446382662),(1146,10920981453922841731110),(1149,14020097521899197399100),(1150,107598124629397786098835497),(1152,1387177412491911188),(1153,17181630677),(1155,12544240884268099321929),(1156,14647106643978392584196),(1157,13577312604388730732585),(1158,3547445),(1159,107598678058756989990314020),(1161,1080989261941514281),(1162,851279847053607069),(1163,14942159959822749024260),(1164,9298239956233342033961),(1165,14429790361),(1170,68009604521225754697244822),(1171,14295834808),(1172,1031448573777313925),(1174,554661822473859659052858064919),(1175,66497856775239681491239059),(1177,1819512527668027438),(1178,140752589357209),(1179,62870046267194771252543621),(1180,14295695513),(1181,13490266265),(1183,1139543212849496240),(1184,9335025395925070807187),(1185,1134993975838171159),(1187,14295572633),(1190,1135011022027194523),(1192,14496997529),(1193,62870636590031125970272392),(1195,17181614233),(1196,17181712537),(1197,2097278),(1198,17181712585),(1199,17181712599),(1201,9298185943824139460677),(1203,77380587498732848476881044),(1206,16175079608),(1207,15369552038),(1209,8302007728900404797638),(1211,15101141176),(1213,66497856833789775383339156),(1217,65288783476258500376731781),(1218,1720444885033213983),(1219,77380587521266241387438240),(1220,6896583820305423996690734640431124),(1221,77379554476576516559077533),(1224,1135024764445753439),(1225,7969822190145161576581),(1226,132506252148889),(1228,15167184935),(1229,572025877991956511),(1230,846777897163235461),(1232,15167725703),(1233,7010483411371250794591),(1234,68010047175517984443801735),(1237,99135754491495030840434705),(1238,1080943083862237225),(1240,123707407401072),(1241,1080973871933423697),(1242,15973785798),(1243,108312969494662),(1245,484604630923275869447128457227154668429380),(1246,13134604256868827963460),(1248,2271899778577775274351287710793772),(1249,572017632124207136),(1250,99135754586070623149162501),(1252,132504440135849),(1253,8412697195593711812805),(1254,564566552341255224669725327508),(1255,210015244730478),(1256,120960709206164),(1257,972895731106103431),(1258,1080983771162443888),(1260,68916741666347340694356100),(1261,124258102870150),(1262,972891882211819653),(1263,7969952822025031950483),(1264,8191327264454925795460),(1265,945889557857643590370040889423),(1266,68916557090809215412502669),(1267,17181614281),(1268,131957436063918),(1270,140751918268569),(1271,66498779297098099254927508),(1273,115759148765143262890180658),(1274,14130768977492731273276),(1275,75566202636138020875944082),(1276,139103321915545),(1277,9445872513900143747292),(1278,15101001881),(1279,123159933731020),(1283,12618104422856248696863),(1285,15167512615),(1286,1720499310993063975),(1287,16980517048),(1288,15839568036),(1289,15839568068),(1291,1720444885033271383),(1292,137454323122354),(1293,990910679573217413),(1294,17181515929),(1295,13577312605488242302993),(1298,8449455562006065258644),(1299,4462669916623847844076646281920645),(1301,1387155418031472669),(1303,544758906216522944908151144581),(1304,13577312605488242360361),(1305,17181352089),(1306,93091568209844249846685716),(1307,972895731106570390),(1308,846776247694598292),(1311,972894631594926228),(1312,531457744734257174),(1313,175924612169745),(1314,16175079640),(1315,8302007727800557535380),(1316,122060220833927),(1317,139104395632809),(1318,1080988170349756551),(1319,16175079639),(1320,124259915194503),(1323,986407079945396372),(1325,68010268698602297154412704),(1326,990910679572709523),(1327,8744747577974843482260),(1328,15369535652),(1329,68010194893607205894095007),(1330,1071965575448985769),(1331,123708548489369),(1332,1135039063399170237),(1333,16980386008),(1334,2695489),(1337,125908511432872),(1338,16980517080),(1339,62871706577752443885592712),(1340,68009493665100585403318407),(1343,15973761063),(1345,963883583378350217),(1348,633901773564598940041336864925),(1349,1085468677011480712),(1350,812120100536059364814025449509),(1351,89464348029142593159110664),(1352,17181712597),(1353,8707894651362471149736),(1354,8707894651363075195048),(1355,119989023840511190087385094),(1356,1013429776953188487),(1357,1135026966690889852),(1359,16980385993),(1360,1139536614974202029),(1362,13490364569),(1363,14429888665),(1364,13577312602189103489072),(1367,12618104422856248672275),(1369,1017931176953036934),(1370,62870599741582824055120008),(1371,95668787273879),(1372,77380144799410671112683673),(1375,9445818464107209957521),(1376,15089828501747421822980),(1377,7969930299079226761361),(1378,14020088509751603454037),(1379,68009641365157813406564492),(1384,10920940892388331790341),(1387,123315119627687931564097602),(1388,1720444884227964975),(1395,9298172442926567202940),(1396,17614319630945720442027993338986151940),(1397,1013429776953188478),(1398,8302030241950336262296),(1399,15385039471619370270793),(1400,810733705034899477),(1402,65288783422205408773832849),(1404,125907236200617),(1405,1008892638462648454),(1408,55616823422433217687486599),(1409,14093884496544902553647),(1410,8302039248048468779060),(1412,115464222261428491102158895),(1415,8302039249149591019672),(1416,8301863581822666064020),(1417,1080988168738947238),(1421,16980385976),(1422,1139536614974136489),(1424,132506319184038),(1425,8191142590481790394518),(1427,77380144799410672119316625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1492869,get4 s1492869 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1492869 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c276864f0f15 0x70c0c088a90a6e 0xb9c16b84e30b7e 0x13ec04e84cd079e) (w 0xe3c07380ed046a 0xb3409883948387 0x1c9c38f868310c6 0x14d2150c5f31386)) (q (w 0x2164222846308ba 0xa8429b84eb0626 0xe3c07680e70386 0x13ec04e84cd0b4a) (w 0xe416b41c3846a 0x19c4327882b042e 0xe61e786fb0dde 0x20ac10b829105ad))) (q (q (w 0xcd40e58645105e 0x143c0c080391216 0xf3c17384df09c6 0x156201cc23509f6) (w 0x1abc30985550cce 0xb4c1558131072a 0x15bc1f84131859a 0x19f442188630bde)) (q (w 0x24b2098c1310cf6 0x19c4169827702aa 0x14c4a942a18d06 0x1a640c8833b0e62) (w 0xe9410a821b0542 0x14419686110732 0x13ac27683130356 0x122401c81310a6e)))) (q (q (q (w 0x1fe43bb87690386 0x1ff427d8235013a 0x8ec26784cd04da 0x16941e784090b92) (w 0x1d3c4258745065e 0x6b4574406780ce 0x17044718249043a 0xe4210ac5810afa)) (q (w 0x6d40e4850f157e 0x13ac27884c90356 0x23cc2fb83130a6e 0x193c27c832f0b4a) (w 0x1aa4421882b0d66 0x238a11dc3cf087a 0x6d426e8585037e 0x15c307835506d6))) (q (q (w 0x13e4176862b066e 0x1a5435986710b3e 0x92621e86af0db2 0x162c28788dd0bc5) (w 0x13c427781b50a82 0x9dc13d81ab0b0a 0x12341248313081a 0x85c27c85a50912)) (q (w 0x20ac14886b30ce2 0x6d61e7843d0d52 0x8cc49f83c90e51 0x17dc11d8537044e) (w 0x85c1488215036a 0x19c441588430db2 0x10f435986a90d5e 0x16941e782ed09f2))))) (q (q (q (q (w 0x1d4c39f85fb0e8a 0x12543a841b589d2 0xf8c50784e9036a 0x144a0dac067065e) (w 0x103413d8585049a 0x22a429d84890aca 0x85c14882150bde 0x19c441588430db2)) (q (w 0x10f435986a90d5e 0x1d4411a809d05da 0x16941e787530eae 0x19c2d789130e8a) (w 0x86c4924215836a 0x14ac29b84ed09d6 0x11fc03585e90a52 0xe3c39c80e3057a))) (q (q (w 0x17ec3a285a50386 0x13ec3a9873f099a 0x13a4425873b046a 0x1b341de87288387) (w 0x130c287852b046e 0x11fc32b81610bd2 0x1f41c8421b857a 0x193c16981c902aa)) (q (w 0x59c03e423b8d06 0x8ec34c81910e52 0x18441ab8399011a 0x6ac028832d03a2) (w 0x4c429b84ed09d6 0x122401c821b0e72 0x212c39d81c3090e 0x1d5c27d8235013a)))) (q (q (q (w 0x16b42748aa10ea6 0xf3c20485c9099a 0x17ec3a2832f0b4a 0x85426781b500ce) (w 0x183c1af88f28073 0x3b4073882b1086 0x1694166838f0cf6 0x1d04143824a80cf)) (q (w 0x641e8844b0072 0x17a42e285448073 0x1d3a03ec8eb0bca 0x16c41448749153e) (w 0x2272046c03910aa 0x26f400041318bf6 0x6d627a80008323 0x110a020c0410071))) (q (q (w 0x8f42b541c38bf6 0x12ac0a942158c2e 0x26840278223156a 0x214559896f09da) (w 0x2160b384cd0366 0x13d416485f90ff9 0x1abc36c81910e9e 0xf3c176859f087a)) (q (w 0xe4144874e8437 0xc2c01381da8477 0xf8c53088e505ce 0x122416b41db899a) (w 0x6a410b829111e6 0xcc432d882f1056 0x76c0c0889104ca 0x1fe43df82470b46)))))) (q (q (q (q (q (w 0xf3c11d805f0fee 0x234020821b065e 0x1fe400041a98072 0x1f20d4c0390352) (w 0x190439c820b08fe 0x91c17a80e71456 0x1cfc11088e90522 0x19c4486882b0e86)) (q (w 0x1acc35482c90eae 0x6ec1e7843d09ea 0x13ca0edc5fb0e8a 0x148c0188a13053a) (w 0x66c132421b87c6 0x1acc338890d11d2 0x133439d821b03de 0x1d4412385a306c2))) (q (q (w 0x10241f182c90e86 0x40ed85fb079e 0x6a42fd83c50ea6 0xe4046832f0082) (w 0x16c408381c28083 0x5e40ce889d013e 0x13d402f4107850a 0x1abc36c8191050a)) (q (w 0xf3c176859f087a 0x102419781070fee 0x234020813107c6 0x2a7c3a440398072) (w 0x6ac16384ec8083 0x133411088e901c6 0xe6c4c38b0e80bf 0x23623f81610c76)))) (q (q (q (w 0x542098c061069d 0x6dc4b741518236 0x2a9400c41798646 0x245c49941918e9e) (w 0x2f20cdc63511ea 0x19a4323821715a2 0x1c4422c83170e8e 0x2b409182bd113e)) (q (w 0xb4a0d4c2ed04ae 0x2044483412d825a 0x19f441588630522 0x6a43b4812d0cf6) (w 0x1fe43a283cf0fee 0x24b420941a98f56 0xa64112822302c6 0x25bc27687310626))) (q (q (w 0x7140e581ab00b2 0x13342d6809f0302 0x20042d282870812 0x20ac32487fd09f6) (w 0x1da4096867b0cfe 0x2743bb81a904da 0x1ff427d82351096 0x1f843d5880108aa)) (q (w 0x1d3c0c88019050e 0x27e01c80ad079e 0x4320c8c37d027d 0x80c09e41a980ca) (w 0x195c2f489670b8a 0x17ec23f88ab057a 0x19a446b82b4827b 0x178c29684590a1e))))) (q (q (q (q (w 0x159a0e1c2ed0bca 0x29fc13c41db8bb2 0xb0415a85850992 0x11ec25b850f0d9a) (w 0x17942f1845908da 0xb0436641ef8bf6 0x6ac23d84b709da 0x161436c82791376)) (q (w 0x167c48382b90d5e 0x86e296866905da 0xe142938007034d 0x116440885e90576) (w 0x170c13981810436 0x19a40f7858b0b1e 0x1d4c2d587450a5a 0x1d243a882ed0e72))) (q (q (w 0x2b409e85fb12ba 0x9340c282b8834f 0x2a3415c41858b0a 0x2c8427884c90626) (w 0x1a540c282790356 0x241c35986af0ce2 0x150410582ed09f2 0xf240b3823e830b)) (q (w 0x123422280530722 0x23740c28811062a 0x38c076860d034e 0x1d4c3a285a9079e) (w 0x2dc3a882ed09f2 0x25743a487390162 0x16bc09e873f0bf6 0x266420941a7815a)))) (q (q (q (w 0x19a435b858b04ee 0x16a41e7852d0386 0xc5c30681848387 0x6163a285a9079e) (w 0x76a02ac0550ac5 0x2044246801f0b16 0x70c46e818500aa 0xbb405b80b1034e)) (q (w 0x1d4c3a8873909f2 0x1d243a2873f079e 0x4f42d785fb12ba 0x2bbc33e401f815a) (w 0x154265812d1022 0x1ce43ab82ed046a 0x7c48987530ea2 0x25743a48745079e))) (q (q (w 0x2b409e85af0bf6 0x123c0758148803f 0x25743a4801f0e76 0x16bc3a085a90bf6) (w 0x16bc3ad80ad027a 0x7e00c809f0072 0x127c09f83490985 0x1b34425873b02c2)) (q (w 0x6840d1852b0eb6 0xaf432b89670bd2 0x1b3202ac5fb08fe 0x11b423d84b30a86) (w 0x13842c585ab13f6 0xc450788dd04d2 0x53a018c5fb0a46 0x12dc0f8811f03f6))))))) (q (q (q (q (q (q (w 0x944129846d094a 0x47e2fd827312ce 0x88c11289a311e5 0x13b40b383130532) (w 0x72c0d5839112de 0x25a09ec4cd038a 0x9c0fd84ed03a2 0x14dc1d689b30006)) (q (w 0x242c106830b11ba 0x138c472811f0aaa 0x102409e8181032a 0x1d5c11a84cf04ae) (w 0x2a842d583e30062 0x47e2fd85ad099a 0xf3c1c7856d0f19 0x38c08f413d8e8a))) (q (q (w 0xa443068639027a 0x20ac43186490c26 0x19f433f8681105e 0x4b404e873b0cf6) (w 0x1d5c11a84fb1096 0x2c4020832f0062 0x1d043a98739016e 0x1d1402a873f0eb6)) (q (w 0xe405683cf07c6 0x16bc00f8019013e 0x1f2a00cc019013e 0xd8439d401f80b6) (w 0x2bc421d808d0eb6 0x1b32018c7430bf6 0x162c2c884ab0e1e 0x2c8449f81610bfa)))) (q (q (q (w 0x16ac0d985410e76 0x1f45448527047a 0x13d43ad875706c2 0x1d0c39f8af108fe) (w 0x42fd80310e92 0xe43a780190ea6 0x15629182148083 0x121c499836700cd)) (q (w 0x54c30689250472 0x88c019804f0e52 0x2acc27781fb010a 0x13342d581b309da) (w 0x1cec0b080550eae 0x1ac105875b06c2 0x2ec01880410ea2 0x1cfc3a987430166))) (q (q (w 0x1d3c2fd847f0e8a 0x2bc400c83e30812 0x6449d80318072 0x6416480308083) (w 0x4641d9813880ab 0x6cc0f4886311d6 0x2c0458e8ab30cd2 0x1fdc3bb84cd00be)) (q (w 0x13d43c9875d0ed2 0x168c05c83cf0812 0xa242fc87fd06c2 0xe601c80ad0032) (w 0x140428189f30bdd 0xe4000405b8a0a 0x15412387e100b6 0xf3c2d188010b4a))))) (q (q (q (q (w 0x1efc02080310032 0x64018828913f2 0xc455287e08063 0x13d421040398e9e) (w 0x292c3fc87fd0fee 0x95c1f18409020e 0xe419780190062 0x6401882851636)) (q (w 0xd041b9830a8033 0x11b424c84c08063 0x1061dc8a628073 0x299202ac0cf02f9) (w 0x7b42a08a8b1506 0x1ae07a827480cf 0x1f63d484f90f81 0x80c2ed802d13dd))) (q (q (w 0x232c4f384df08d2 0x3244a0402d85fa 0xb3c03a82d2810b 0x23626688ca80eb) (w 0x25ba04ec0c9125d 0x2c6266809f9626 0x7e205bc5a11469 0x1d2a083c39b085a)) (q (w 0x4663a780190f12 0xd94006801105bd 0x101208fc3090606 0x1c4e5801105c6) (w 0xb82008c365001a 0xbe41ed83d906ca 0x100418f832305fe 0x4b621a834f06a2)))) (q (q (q (w 0x13bc4d0817b05c5 0x9c1a1859107b6 0x10d40968401080e 0x180c31180be825b) (w 0xf54557413d8e8a 0x5f60d688e68293 0x4449b83a9097d 0xc14015830911aa)) (q (w 0x10cc20083d9080e 0x6161f686ec8023 0x25bc02e804d0219 0x297c298832900f6) (w 0xdf42f386cf13fe 0x101c52b858d0056 0x4e409f8885010a 0xa9c3b480d10906))) (q (q (w 0x13621c8a75053a 0x222428a805f0fed 0x19ec33e8777105e 0x91c3cf82cd01d6) (w 0x1eac11a8409009a 0x10e453a87fd1186 0x14dc27d8a1e80bf 0x133401684ed0fc2)) (q (w 0xa9c39885150fee 0x1ddc3ae81ab02c6 0x2224309883f11d2 0x19ec33e8681105e) (w 0x17c0aa824705a6 0x1ff446187ab046a 0x29d43c487bf1002 0x1452016c1190872)))))) (q (q (q (q (q (w 0x10fc535405f90ce 0x6401687e9010b 0x91c28a402d8232 0x6561ec83fe82c7) (w 0x13e40c582f109b5 0x1ad41c881ca834f 0xb6416d840e8387 0x1f7c4f2813e83b7)) (q (w 0x42e02e810a83d3 0x5260ed81491581 0x1d6a0edc0e71211 0x3ac3e941ef90fe) (w 0x177454a41fb891e 0x17e44ab8118841b 0xb4c0fd867a842b 0xa9c02681550eba))) (q (q (w 0xa1c3df824700be 0x8d440087f71272 0x1d3c3d582150ffa 0xa7c130404d8f12) (w 0x190431e818f03c6 0x3b40c685a10362 0x2434473821704f6 0x1552076c2470ce2)) (q (w 0x161c10e418f846a 0x62427c82ed0f22 0x8562138a6a8363 0x173a10dc53f1369) (w 0x9e42b9824d04de 0x1f0426684ed0356 0x1bdc248848b0a6e 0x20842d385ef1606)))) (q (q (q (w 0x17fc3e587c70b72 0x20bc42188310f7e 0xabc40e867b0cfa 0x8f645f87ca8477) (w 0x9dc30880e31645 0x13ac27681ab00a2 0x121c29b87c1099a 0x20c441085ef0dee)) (q (w 0x19ec33e882f1086 0x16e42d38235059a 0x17fc0b287cb0f8e 0xabc11d87750f7e) (w 0x1d143b187c90f52 0x200a11dc2870512 0x15441cb423f835a 0xfc24981c90a96))) (q (q (w 0x182436280350076 0xfe32981e304de 0xec0e4854b0425 0x16a401f80ef006a) (w 0x8fc13c88e904ee 0x174422f812b0c0e 0x20bc340874504fa 0x19fc32488310cf6)) (q (w 0x2bc13081870306 0x2224123859d04c6 0xd611a82cd0cfa 0x15d42de823f11cd) (w 0x1d1405780350077 0x60c131867b105e 0x91c2ce8261030e 0x8d4166867d1112))))) (q (q (q (q (w 0x16e4287827c806b 0x1dac266877109c2 0x9843eb8181006a 0x2224123805f0b3a) (w 0x8d4166867d1062 0x8944d140358dc2 0x14dc14c85f30446 0x38c0d5896f09da)) (q (w 0x59440d822111d2 0x201c3ff877d099a 0x91c02f8549006a 0xb3433d882f1086) (w 0xd611d86e1046a 0x13b424385371385 0x23a407181ab04fe 0x55c3f5881b0442))) (q (q (w 0x1dbc3f984cd1456 0x19f44448247100e 0xb3433d882f107e 0x12441d3403f8dc2) (w 0x88441080e901ca 0x194a077c2470b72 0x181c1c9823f0426 0x61c3048183074e)) (q (w 0x514123859d04c2 0x39401d80e9028e 0x16741308183030e 0x4f20a2c82f048e) (w 0x182434f86c308be 0x181c32a413d8e8a 0x52a03fc07f0286 0x51409e807f0256)))) (q (q (q (w 0xec13e85d10a2e 0x1d1407480e50c1a 0x19ec41786290d02 0x61c0c182631062) (w 0x2224123859d04c2 0x55c11a82cd0cfa 0x8fc08a865080ff 0x1fc05782770076)) (q (w 0x60c0c380ef0ee2 0x167413082630fae 0x22244188035007e 0x19ec33e882f1086) (w 0x1d1411a82cd00be 0xd611d82470dc2 0xee3b485ff0ed9 0xfe3ff85ff102d))) (q (q (w 0x22bc3038183047d 0x4cc097867b116a 0x2d405782470256 0x243414781f480ff) (w 0x1c6409281af0ce2 0x1fc47d88bf1176 0x16e42ce8247015e 0x49c303888080ff)) (q (w 0x9f4223839306e2 0x1c6441085ef11f6 0x2434114822f1086 0x22dc13181090cb6) (w 0x1fe2dc85a700fe 0x91c2ff880b1032 0x1fc40040e58b3a 0xfc2ce80e50ff2)))))))) (q (q (q (q (q (q (q (w 0x1b843a280350076 0xe1a01ac23b048e 0x169c2dc859d048e 0x1eb42dd88b48077) (w 0x9f437b812f0a1e 0x1fe2dc859d11f6 0x2c0c072c03d0c81 0x19c4421822111d2)) (q (w 0x2d403f87190e1a 0x16e42d3803b015e 0x1eac2ff87b30f5e 0x1d1401a87b10ec2) (w 0x8ec12386e10512 0x1fe05c88b6806b 0x2be28884f70aa9 0x2d627688c909d5))) (q (q (w 0x3a62d3848f140d 0x3be0c382ef111d 0x4563dd80190f79 0x4962e9856f0bad) (w 0x49e15682a30e35 0x67c271802703b1 0x1cb403687b88257 0x21ec23c8294825f)) (q (w 0x7dc440413d8982 0x8d42ad81c506d2 0x51606e83f48287 0x17320a3c5b90ea9) (w 0x236a0a5c23300b2 0x26840094157804e 0x11e40688a2f021a 0xf6c2c8829d0e0e)))) (q (q (q (w 0x61e17d85328307 0xf4050801b0c81 0xa645278792838b 0x5fc0bd84ef09da) (w 0x29143c941d983d6 0x13b429f832d0882 0x7640bf817b09de 0xaa4166400b8016)) (q (w 0x5fc0bd84e683b3 0x1cfc00581eb02f7 0x5fe23e8a5a8017 0x53a0fac0b3152d) (w 0x7de20e808f074a 0x5ea109c4590519 0x101a0bdc1eb0a92 0x11ac26041eb88f2))) (q (q (w 0x51623c81448493 0x105a125c2bf0659 0x3dc451426d884e 0xb8413642758852) (w 0x29aa136c17b05c6 0xd741b186cd0852 0x4a13cc17b06b2 0x1c9c338822112a2)) (q (w 0x10a420d80e31042 0x9b424386c90d9a 0xb841b182790d8e 0x5ec171835906ba) (w 0xd641ae836313fe 0x14dc3ea426d82f6 0x13ac10f854684f3 0x108c201428f89de))))) (q (q (q (q (w 0xb942a4828e852b 0x5ee0bd835d05c2 0x9ea150c59b0a11 0xaae2d486c303b6) (w 0xad618a838911e5 0x135c0c585850556 0x20ac34a86d904e2 0x1acc35486af0ce2)) (q (w 0x25ea155c2ed0b36 0xae652f84e503fe 0x22a0f5c43303d5 0x225a045c49f02ca) (w 0x2b6432a42bb82b2 0x2754003817a857b 0x19f44188124857f 0x49442d87968583))) (q (q (w 0xb2618f8310858f 0x1d6a16bca451031 0x21841f542d98872 0xb6e2cf88630daa) (w 0x1d6c3e5875f0fd9 0x24e1cf809285cb 0x255a177c4d91035 0x762178c8010bf6)) (q (w 0x291440c82f5846a 0xaa446f88890cfa 0x2004178881b0b3a 0x6043d9875b0872) (w 0xf5c14a42f1928e 0xb94178875a852b 0x13544ed42e58fda 0xbe6192897285e3)))) (q (q (q (w 0x4d2182c4750cc9 0x482184c0a3014a 0xf6c4ef431188a2 0x3e0af800e862f) (w 0x4de09b894d027d 0xb56157815b05a9 0xf72198c5fb1205 0x221440d4335892e)) (q (w 0xcde15482a70ee2 0x10020f5c0d103d5 0x26d219dc3db0196 0x6920dcc4cd0372) (w 0x2e40814349904a 0x40e2d1876f0dc2 0xb1a1acc1591485 0x3cc20d42c78e0e))) (q (q (w 0x4fc008817486c7 0x1cb43b3872b03d6 0x171c14e82af0e0e 0x1c8c41886130b9e) (w 0x16643dc83e30e3e 0x84a008c7c10a22 0x208438f80111062 0x121c3e087cb0b72)) (q (w 0x84e1818a4682eb 0x13041dd846b03f1 0xc161828b050402 0xd962e4823b12ad) (w 0x11dc0488039020d 0xe60b284390bf6 0x17fc0b2843f0609 0x131c1e0883a820f)))))) (q (q (q (q (q (w 0x1c1c11e43058982 0x11bc2cd876302b6 0x9040fc872d0f92 0x1eec1e083bb0792) (w 0x5941828459020e 0x17b20adc43f0282 0x166c23e823d8e0e 0x1f24243883b0f96)) (q (w 0x11640ad80910402 0x10fc08383050f76 0x1302048c1650282 0x34423c8213160a) (w 0x1f240b2843f06ca 0x11e412e41078072 0x51c4268707075a 0x13dc3e585110b32))) (q (q (w 0xe43e481070f82 0x21cc04887c7046a 0x51c3e54039926a 0x1ab411b872c820f) (w 0x8041dc83bd0f72 0x11f42378b0503f2 0x21cc04887c702ca 0x56e01c87bb126a)) (q (w 0x8de1d6884d0f95 0x41c383815b04ba 0x8d43e0851109ee 0xe43dd859b10e6) (w 0xe649a80910f8e 0x1f244f689390229 0x1a0c285813e820f 0x2084038872700ee)))) (q (q (q (w 0x27840608487021a 0xae409b415b82f6 0x33403cc079060e 0xcd40fc847d02b6) (w 0x8d426687c90f0a 0x289a0adc16b0f52 0x4fa15cc35b08fa 0x26dc01584e114d2)) (q (w 0xae40fc88d908de 0x3dc07980fb02f6 0x221c4ed832502b6 0x1f2c2ff87c714a2) (w 0x8ec0b584cd1186 0x25642fd843f0b62 0x14cc0f280b482b7 0x26dc19684e10746))) (q (q (w 0xbc402788d90602 0x1e2182c005099a 0x1e6266830508fa 0xdec34e8a690611) (w 0x2941a48a6109c2 0x3ec02780790026 0x133446185ff05e2 0x10fc2d8823b02d6)) (q (w 0x1e60ad89590bf6 0xd0c196864b0615 0xa3a052c9a113b6 0xc8c05a834f073a) (w 0x304185801302f2 0x2364052810d01a2 0x5ac26688c30bfe 0x17ec21f85b10476))))) (q (q (q (q (w 0x29603c815b12b2 0x2a4c02881e5013d 0x133417d837b065a 0xd5c147852f06ae) (w 0x230c4ac85ff014a 0x27e0ad84cd087e 0x27c06685eb0219 0x16c411d816b00f2)) (q (w 0x10fc4ac85fb099a 0x1ee41db884c80f3 0x19403484590e5a 0x27e066810d145e) (w 0xa3441084470285 0x20c430286130e4e 0x9dc334866d0ce2 0x51c15185110b72))) (q (q (w 0x8d445385390a76 0x119a052c4f70b4e 0xa341e9844906da 0x1b5441886a309ae) (w 0x93c264827b0cd2 0x2940d5823f09da 0x14dc29c809f01c6 0x144414e82a3055a)) (q (w 0x51c45385b90b32 0x13dc3e4812302d6 0x17ec11d85a7046a 0x16c43e587c70f52) (w 0x1ed452288c30b56 0x1e43e0843f0f86 0x334086409f802a 0x56e192841c8287)))) (q (q (q (w 0xa3211dc2c105a9 0x93e2dc8821108a 0x1d8c2328155058d 0x166411e427782d6) (w 0x233c41187ba8583 0x1dd4390847901d6 0x166401c8821047a 0x116424380790f82)) (q (w 0xe625487cb0b4a 0xe43e484770229 0x11f416040398812 0x126c12081f90f92) (w 0x116422680390f7a 0x1f2c24380790f82 0x121c11e87ca8073 0x3ae03c87c10b32))) (q (q (w 0x1643de82f30f75 0xc34396849703d6 0xf041e4807d03f2 0x131c1cd87b9075a) (w 0x1afc2ff8ab90f52 0x27c03c87c1087e 0x22a203ec16b0072 0xa343868843090e)) (q (w 0x16e4075807d0f8e 0x1f603c87c10f96 0x16e4410870713e9 0x1f2c24380790f82) (w 0x4c54c812c81d7 0x10041ed83d902ea 0x27c03c843f01a2 0x7720bac0eb0072))))))) (q (q (q (q (q (q (w 0x51c29c82a3055a 0x8d411582c1914e 0x16e4439822b89ee 0xb02163c5a70a22) (w 0xb0627b85a7046a 0x169c28885b90455 0x1f2c03e81750f76 0x1f0c03c87c1090e)) (q (w 0x4bc53b422b8f6a 0x8e41d683af0e5a 0x14e42aa8553044e 0x1f741c682a303ba) (w 0x1c8c41886130dee 0x125c0fc88210e3e 0x1ed404c87bd0936 0x16e42cc84870f86))) (q (q (w 0xb420eec16b0a22 0x13d43dc806f00c6 0xb1c11587a903ba 0x1ed407581750f76) (w 0x121c03c87c10f86 0x2c9a031c07d0f96 0x8cc15d406f82de 0x208443a835880fb)) (q (w 0x1afc3d487cb090e 0x1bc39680910eea 0xe403187c70bfe 0x29ac3e44039887e) (w 0x106201cc43f0072 0x204083858d01fa 0x130403c85c9022a 0x18e01c843f097a)))) (q (q (q (w 0x144438384650475 0x1d8c11c80630f92 0x13040b7816b0e5a 0xe403c87c1087e) (w 0x802031c7bb0f8e 0x13dc13b8235046e 0x1f24288893510e6 0x1eec2cf87c70072)) (q (w 0x18c22c80790f82 0x4c1ef82f880df 0x1bc1208115064e 0xe404f843f00c6) (w 0x3cc00940639522 0x10fc522806280df 0x278407c806e80c7 0x443dd406f8f0a))) (q (q (w 0x233c22c897701d2 0x26142478721049e 0x1ef42dc806b0eea 0x1f2c2fd87c900de) (w 0xe403185ff0f8e 0x10fc03c87c1013e 0x2c444cd87668023 0x20c437b8707055e)) (q (w 0x1ef42dc89850e3e 0x1f2c2fd87c900de 0xe403185ff0f8e 0x10fc03c87c1013e) (w 0x184c35c40818022 0x17438a82350e5a 0x230c00986f70f52 0x1eec3b380c5055e))))) (q (q (q (q (w 0x16e4288809f087e 0x13d43e585fb0f92 0x17fc3e380790f82 0xaac3d4409180c6) (w 0xf3c4c480990542 0x214408780ad0122 0x13d4040877502ca 0x14442cc87c30f6a)) (q (w 0x1f2403787bd0b72 0x17fc3e387cb0bf6 0x1f0404f803900c6 0x46008843f00f2) (w 0x1ee2040c0c11621 0xaca008c01112ee 0x3c25c84790592 0x5fc097807d0eea))) (q (q (w 0x1f2403787bd065e 0x1e404f80390f96 0xd40b58873087e 0x1f603185fb0022) (w 0x45c15980870c4d 0x116452e4087801e 0x123c4cd824f0f76 0x1f403880870eea)) (q (w 0x1ef400980c1021a 0x10fc04f803900de 0x1f2401a816b0512 0x1f0400887cb0bf6) (w 0x18c2ff87c700f2 0x1d9c0c184008027 0xeb442682c10f76 0x16643e187b5097e)))) (q (q (q (w 0xd40b581230a22 0x1694453853b028e 0x27c01c806f0f7a 0x13dc2fd87c9087e) (w 0x21cc11a80790f82 0x17fc3e387cb0022 0xf3c150407d80c6 0x1f422c84790f76)) (q (w 0x1ef42dc85110f72 0x1f1c3e587c900de 0x1f0404f80390bfe 0x4401a843f00f2) (w 0x276203ec0630bf6 0xc8c0308a7901a2 0x1e421f801300fa 0x4401a816b013e))) (q (q (w 0x1eea009c0630bf6 0xb1c2c884590802 0x6ac24784ed049e 0x3ec03580a50eea) (w 0x229c29b801301c6 0x4443984f7046a 0x1f2403787bd0b4a 0x17fc2fd87c70f96)) (q (w 0x1f0404f803900c6 0x1f0c3da843f00f2 0x16b4217828a8023 0x3dc14540138b56) (w 0x4644af87bc8073 0x1f243df80110bf6 0x46008874280c7 0x1384271837b02ad)))))) (q (q (q (q (q (w 0x2a414d406b833e 0x13b4028824a80df 0x1e64ae84cd136a 0x13ac276805103a1) (w 0x1f6054817680a3 0x273a043c2990169 0x3dc1ee40918a6e 0xf5c20b4099885e)) (q (w 0x28c170409f8846 0x274404f8a4904fe 0x27e1eb84231436 0xc2a051c16d097d) (w 0x1ec2052c02b06fa 0xd0c53040a98636 0x13340e981d509de 0x724505855481d3))) (q (q (w 0x28c413c81c881d7 0x81c13940fd846a 0xb7a083c1a109c2 0x1b2a08ac4e31252) (w 0x4540d1811982f6 0x1d040c78756822b 0x31c06c81188247 0x1d2c00c874c818f)) (q (w 0xe041be8a1281b3 0x23cc46888a8825f 0x31406a835c82af 0xb8416f834c82eb) (w 0x13b40d9891482ef 0x6740178a250e02 0x42a017c283099a 0x216c47d410b81ea)))) (q (q (q (w 0x2620c1c2af059a 0x5a401b40998942 0x5a61ef8362806f 0xae20c7c59b1589) (w 0x14040c2419f800a 0x5262d48148830b 0xb6a0e4c3570591 0x79403341d185da)) (q (w 0x74e06e81e880cf 0x3b2077c0bb01dd 0x7fc09f40ed8b52 0x4da014c029026e) (w 0x4da0eac69d14be 0x58439d41dd9052 0x45c15f41e995e2 0x67434441178236))) (q (q (w 0x17c20fcc4cd15f2 0x77a0ffc3550912 0xbc27080270abe 0x133457c819d03f2) (w 0x2b5c0ff402f8506 0x77e2ff8b26833b 0x1b3a0ffc5b90519 0x2192100c0f301f2)) (q (w 0xca410d422b899a 0xf64171800d11b2 0x101c201831706fe 0x32452e400d899a) (w 0x7fe16081fe8193 0x7b60f381ed0485 0x1e7a0a8c15f02a1 0xfc40d82a70472))))) (q (q (q (q (w 0x86e24c824882bf 0x246402f8a13100d 0xddc1e083c306e6 0x8de123839b1536) (w 0x43409e800500e1 0x14840458175029e 0xdd454d839f077a 0x86c5738237094e)) (q (w 0xa2421f87a302ca 0xa1c3e486e10152 0x1b8403f408b9272 0x91c0aa816b0ede) (w 0x2a61e7843c80ff 0x4f63ac85d50f61 0xc320bac16f15e9 0x1cc1be8313136a))) (q (q (w 0x4fc39a8537082a 0x11e41ac85f30af2 0x1c9c06881eb02d6 0x19c414e86e10cf6) (w 0x20fc3cf883903f6 0xa1c40b87c9046a 0x16a409e8939148a 0x212c3f5421b887e)) (q (w 0xcbc3be89430436 0x18a10dc81b090e 0x230211bc43f12a2 0xc4c4b7880709f2) (w 0x23a420789330356 0x203c417882b02fa 0x8ee11980590b52 0xcf2120c4f9151d)))) (q (q (q (w 0xa3c01f831309f6 0x201c2d584cd148a 0x8ec322868f0482 0x121c09e80590466) (w 0x86c24f843f1036 0x205a11dc237079e 0x57423e807503be 0x19ec32d8a2b0ede)) (q (w 0x103a03ac735101e 0x1d4415884306be 0x10fc40d85a90476 0x2a6c1b381650282) (w 0x183410d8499093e 0x121c10280e70c1e 0x3bc3ec81db0c62 0xf3c11b82470b46))) (q (q (w 0x16a411b8211027a 0x6440f54075890e 0x11d414e86e101a2 0x205c11a805e8323) (w 0x76e123813d148a 0x3ec01a808b098d 0x201c181821303d6 0xa1c3e4819103b6)) (q (w 0x1d43f5893908ea 0x59424c849f1536 0x1d63ac843f0436 0x12fc0b2884b0ef9) (w 0x64601a85aa8117 0x16441ec86591535 0x7ac20084bf06e6 0x6440b580d108f2))))))))) (q (q (q (q (q (q (q (q (w 0x6463f5875900ea 0x276c05689a110dd 0x123418984cd04b6 0x203c41184130912) (w 0xf3c2d481bb0fb2 0xe9419641df8ede 0x1f44d0862713b6 0x2e4086876f099a)) (q (w 0xcbc20481bb015a 0x81607187c907c6 0x284c46c83770115 0xfc442082e708b2) (w 0x8140e784cd148a 0x168c3ec880f01ce 0xf3c3e4824703e6 0x22e4038165027a))) (q (q (w 0x218c35d8a2b03bd 0x884334866f1112 0x1d409e88070116 0xd843be85a3048e) (w 0x1d63ac84e90f92 0x1b440cd890f0a3d 0x15c40e88605031a 0x19a433688890daa)) (q (w 0x168c12387d9101e 0x22e176818909f2 0x22c0be893303b5 0x2cc080860d0dca) (w 0x1d40c482ed1136 0x91c2d181f301de 0xf3c3ac84e90f92 0x16a409e87d9101e)))) (q (q (q (w 0x1d40c885b080eb 0x22e04884ec80eb 0x1d603a843f0eb1 0xe3a048c58307e5) (w 0x90440340e79286 0xd6443b822081df 0x9d420e877d01c6 0x6361de83990e6a)) (q (w 0xdc33d83590e69 0x1b1c417829d0dc2 0x3e407982210f3e 0x284c077419181c6) (w 0x1641ac867f0c92 0x14f41e183730e6a 0xcd45738a9b0fca 0x12e401f82350322))) (q (q (w 0x206c257818d0976 0x3be09e843f12b2 0x258c120864d0671 0x1cd426f8059100e) (w 0x14f41e1837309f6 0x2b9c54d85910fca 0x9d404c886d0626 0xfc11a843f01ee)) (q (w 0x12ec25783ad027a 0x3bc3be409992b2 0x10fc09e818d0132 0x2664ac84af1036) (w 0x5043f980e71035 0x39e3f9881b091e 0xee4077c0750fc9 0x39e04c80e68283))))) (q (q (q (q (w 0xefc06681170271 0x1f9414e86e10772 0x3c436380750f3e 0x206c2ff80e301ea) (w 0x12e409e803f046a 0xb2a0c6c9590976 0xa74313813b0112 0x384084811b02a2)) (q (w 0x95c3638a79015a 0x46c01a4089823a 0x2240018993011e 0x10fc57383bf078e) (w 0x12e409e803f046a 0x3bc4ac84bb095e 0x5043f9818d1036 0x2643f980e70efa))) (q (q (w 0x2262d183e31036 0x3e43f980750155 0xa74520408f9036 0x91439a899d02b2) (w 0x34c4c186730226 0x1e6407b86c70efa 0x299c3f280750fe6 0x38c40d843f0b4e)) (q (w 0x8da047c287011e 0x23c03140898112 0x7ec55387f2811f 0x206c1ac80998cf6) (w 0x5bc3be8735027a 0x23e031808f02ca 0x5bc3b7815f0e69 0x23c071895902d6)))) (q (q (q (w 0x1cd41898ac28157 0x1df44c88359082a 0xccc36840d38fe6 0x1234403863509ee) (w 0x105417383010912 0x2774034831306a2 0x34c07a80f10d8e 0x1fcc1e780750fca)) (q (w 0x169c044843f0fb2 0xfc11a879f053e 0x1aec33486d5027a 0x884417867b0cde) (w 0x2564071881b011e 0x4d40f3812081a7 0x11bc0328073012a 0xd640c880cd0e6a))) (q (q (w 0x3e4079877d0d8e 0x1b8433d80d301ee 0x8843cf882f053a 0x6ec071808f0156) (w 0xfc11a881b0bfe 0x23e044813d12b2 0x29c187850d1431 0x1a8409f83830526)) (q (w 0x5cc0ea807100ee 0x121c25481030182 0xf7c51b84191536 0x8d42ff81bb0d8e) (w 0x95c04483e3027a 0x256401f881b00fe 0x10fc04783350b46 0x192430980fc80ef)))))) (q (q (q (q (q (w 0x164427d867f0d02 0x106c3f28359076e 0x17402380610e6a 0x12a40ad40a780a6) (w 0xd40cf88351536 0x144c980230042 0x1fc09e80a700ee 0xcd42d18959007e)) (q (w 0x863be843f011e 0x1b1c528859113a5 0x43401a80c1019a 0x1fc047843f0222) (w 0x45a011c5a312b2 0xd40fb88ef064a 0x11c03b899300ca 0x8c0108275093a))) (q (q (w 0x23c04485ff087e 0x862d1895900fe 0x1b1a011c0690285 0x4341a780c10646) (w 0x20543be40658046 0x1b1c32282b303f6 0x19402980610396 0x17c14e86e10046)) (q (w 0x201c0e4818909ee 0xf8c09e8235087e 0x1fc123808f0112 0x1fcc03a87e50b46) (w 0x256401f881b0042 0x2984159802880ef 0x1b1c4ed8343063e 0x26c0328061020a)))) (q (q (q (w 0x1dc4bb84cd006a 0x22421f813d0376 0x168c03f8257011e 0x843f980750fca) (w 0x1df2010c9591036 0x5540b282d30132 0x18c09e803f046a 0x1964ac881b0042)) (q (w 0x1fcc13a80a70ef9 0x11c03087e500ea 0x43c4c980c30d8e 0x18c14380650222) (w 0x10fc09e808f0042 0x864ac881b007e 0x1d43f28ae70259 0x10044e883d90fe6))) (q (q (w 0x24e401a80d108f2 0x256440d80210fd6 0xa3a010c759087e 0x161410e403f865a) (w 0x11bc22b40479136 0x1a0c0de40638236 0xc2d940658ce2 0x133414789db06ae)) (q (w 0x1de19689da80eb 0x13840528199026d 0x1fe26681d51426 0x241a044c0210ffd) (w 0x23e17584610b06 0xa8204cc82709ad 0x71a04dc51b08c2 0x69c0c584c90faa))))) (q (q (q (q (w 0x11940c140a789f2 0x1c7c41040ab8b36 0x2a0c4d089da8183 0x4600887be8187) (w 0x1b941aa851d031d 0x38602b89c481a7 0x38402b8313014d 0x29e06681a880af)) (q (w 0x3860c2820b0169 0x1492051c4790145 0x85c05f40e7899a 0x6c0c986390c4a) (w 0xe4c2a689c08037 0x207c2f782cd04fa 0x2434421867d0e32 0x237a05fc65b1112))) (q (q (w 0x18a032c90d00ca 0xc0c29940638932 0x3be2668a6109c2 0x209427082070411) (w 0x75401484e081eb 0x3de0b5847901a2 0x27a4308813100e9 0x133405a80b10532)) (q (w 0x4fa07cc5ab0bfe 0xdec530826b04d2 0x3f634e853306fe 0x1314135800d1425) (w 0x16c4266808d05fa 0x76442d827c801b 0x14602885688207 0xc2c27081a31525)))) (q (q (q (w 0xcb41ab88d90a66 0x13b427581e5036e 0x54a082c4cd016a 0x65c0fc4109809e) (w 0x2a4a087c4cd15f2 0xc01f41118a66 0x236410181a506ae 0xe2668a1314c2)) (q (w 0xa6201fc307000d 0xaec39d411383ca 0x45e3a087290e66 0x46e549837b0221) (w 0x9f208ec0190fdd 0x58409b41219162 0x36c064817a8263 0x4b41ec8a9881b7))) (q (q (w 0x37423c80db0802 0x3fc1e540db886a 0xc842c884170836 0xbc2096c42f110e) (w 0x126c17c841d0b22 0x85406c4137864a 0x6c42c180468277 0x198c04888fc827b)) (q (w 0x2e4133825f0db2 0x24623281890562 0x190c4f181010339 0x15c404d86b70e3e) (w 0x62417684f9008e 0x11e2d283cf0b72 0x4061e0847d04b9 0xbb427c81890279))))))) (q (q (q (q (q (q (w 0xcfc1138042827b 0x5c56888a5003a 0x10fc3ad401789f2 0x230c3ad401d9002) (w 0x15844f4401d803a 0x276c10f8045069e 0x2ba021c4cd12de 0xa1c3ad4045846a)) (q (w 0x29120a0c5b1015f 0x203440c41438882 0x19f440082a90286 0x2242cd89011112) (w 0xf8400887f50032 0x50e3ad801d0f66 0x29140f2811b0005 0x46e266843f01f2))) (q (q (w 0x1f9c09e88091002 0x1fd400c83e30286 0xf84008801d0f66 0x7940c3413d8eb6) (w 0x3e45228a6109c2 0x9844048181099a 0x10fc12387b30a2a 0x44409781348287)) (q (w 0x202407c80f50586 0x291403e881909b2 0x5ac21f80110f66 0x133426c880881f3) (w 0x1dfc52280f91032 0x50c32d882f107e 0x1ecc00887f50552 0xaa428a40f9887e)))) (q (q (q (w 0x1a7a0a8c2470287 0x22640478259056a 0x198c41586950db2 0x13e40a8865b0cc2) (w 0x7cc404870503ea 0x200407c87e70236 0x1d6c09e80ad003e 0x1ecc1f08011048e)) (q (w 0x2241e7859b003a 0x204c3a287f50032 0x4043e8401f87c6 0x20642ff81371316) (w 0x1b64400827102d6 0x7c21782ed0cc2 0x1d6c04887710286 0x1f9c27c82ed0312))) (q (q (w 0x23e0dd85a3048e 0x157403a81130a65 0x60453084e106f6 0x10bc2d582a904c2) (w 0x91c00f83e30eb6 0x13342e481bb0b46 0x24604788090372 0x3e600f8a4f1001)) (q (w 0x26b439b83b70aad 0x29840d28025012e 0x4bc287837b06ee 0x86411281111526) (w 0x1d414c84fb03ca 0x198430980f91032 0x13340dc85370122 0xf8c2e4808f1012))))) (q (q (q (q (w 0x960dd82570fce 0x9440d82151001 0x246c00f4025803e 0x963ad80250f66) (w 0x23e00f891b0eb5 0x940088aa7003d 0x1e543ad40258eb6 0x21a42d584af13ba)) (q (w 0x23c4438591082e 0x7c01283210856 0x251c3ad401f9002 0x1004062828a804b) (w 0x2002047c3db0676 0x1dfc2bb810d02ca 0x1fd432d882f107e 0xcdc0b880c504c2))) (q (q (w 0xa2c12385a10312 0xf6c00287b30022 0x234404801d0282 0x1fb4493843505ca) (w 0x10443e84005803e 0x184423884811032 0x4416182c509b2 0x242ef881b06de)) (q (w 0x202400e87b3011e 0x249c21a82e5011a 0x23e00f87ed13ce 0x24612980cb04e5) (w 0x230427b82d71001 0xcdc03687370466 0x202449384350516 0xf6c00e87b3011a)))) (q (q (q (w 0x244008800500a6 0x7c3f682e5011e 0x101c06f828a800b 0x12e4400408f886e) (w 0xd341918177011e 0x242a047c7a706a2 0x13dc28884c90132 0x8440c828f0b32)) (q (w 0x200454f8a450772 0x5dc191834f075a 0x1e9c04782e705fe 0x20244f38435124e) (w 0x7c3f682e5011a 0x86002801d0f66 0x10d425c819515d5 0x16444d082e2811b))) (q (q (w 0xd1c0468800811f 0x8400f87ed13ce 0x1b24034875a811b 0x1fb421a834b0646) (w 0x2340028021003e 0x1b24030875a80d3 0x14010806905fe 0x1eca002c01f0fda)) (q (w 0x1741714021804a 0x1002030c10d014e 0x1d6c21c82871172 0x7bc00f87ed05ca) (w 0x206a034c01f04ae 0x47c40484d90662 0x1e9c04f82f9092e 0x20042188a451032)))))) (q (q (q (q (q (w 0x1fb41fc80690022 0x134177408d803e 0xd2048c1bb1012 0x1e2404bc28b01ee) (w 0x24426685b10b56 0x20640dd808d0fea 0x1fb44008431148a 0x840348011003e)) (q (w 0x151a046c01f0fda 0x59c25f8ab5093e 0x16c404b85aa8133 0x164400e87b30122) (w 0x274420087890fea 0x20640348011011a 0x1fb44008431148a 0xbe44e6401d803e))) (q (q (w 0xfdc1fe880108d6 0x1fb400e800507f6 0x2bc12a4069803e 0x286401289db0012) (w 0x7940f38299089e 0x16c427085db0a66 0x42012c4cd0372 0x206426c808d815e)) (q (w 0x6e42ae84e0812f 0x27e00f82e5099a 0x1c6447e857d0ba1 0x1454330890d0db2) (w 0x166404682470552 0x1bd404f80211012 0x1f9c2a485ab0b62 0xfec22c82e7000a)))) (q (q (q (w 0x1600f87ed003a 0x8640c84d90041 0x8440d87891001 0x86002801f0fda) (w 0x25c3fa804d1035 0x4442787b300d2 0x1fb400e83fb0042 0x16c40028809003e)) (q (w 0x7c3f6801d07f6 0xfdc1fd82e5004a 0x741bc801f0fda 0x741fd85ab000a) (w 0x1b22002c01f0fda 0x31406a879513a6 0xa54211875b07ae 0x7600f87ed000a))) (q (q (w 0x7bc46180910f65 0x743fa84030eb6 0x29843f68a451032 0x8600f82e5000a) (w 0x1ecc06b80910021 0x298446181eb006a 0x743fa82e5000a 0x291440c895b0bf6)) (q (w 0x842ca801f0fda 0x1fb416c88010eb6 0x1ac0874005803e 0x3b400d401d899a) (w 0x19c43a28231045a 0x16c4218874e8037 0x210c045401f8e96 0x23ec45d870d0356))))) (q (q (q (q (w 0x6c13040218b72 0x1a0c48682cd0266 0x145c3fd401b848e 0x1f6c2e788210b2e) (w 0x6c38c87270b12 0x1d141e685910042 0x16e42d3859d048e 0x88200dc2a90076)) (q (w 0x1324338861d0816 0x8411e87190e1a 0x100422c847911f6 0x169c2ce82470036) (w 0xaa401d80ad0b72 0x11ac366401b8022 0xf5c17c89d1147e 0xec056801b0e9a))) (q (q (w 0x1d5c04480050552 0x10c45228a910bf6 0x1d4c3a580110e9e 0x6e0dd8289050a) (w 0x17fc3f440258b62 0x180421f8024809b 0x7c4a385c9009a 0x9600d85ad0036)) (q (w 0x7e00d8947003d 0x1d2c3f589f90fd1 0x6e00d8025003e 0x7e14284e91361) (w 0x963a686bf0fe1 0x269408c80f10101 0x266c0b5877b118a 0x10fc4ca88190eda)))) (q (q (q (w 0x121c0ab404d8512 0x13bc59083130096 0x1c7c58480ec8097 0x1d141f785890cfa) (w 0xf3c2d482470b36 0x237a034c5b90552 0x1a426984d10242 0x1a6154859b0b72)) (q (w 0x1b0c1f7848d0181 0x1b7c353802105ba 0x1d44035c4fd099a 0xaa400285b900d2) (w 0xadc02687530002 0x91c2cd81bb0e8a 0xf3c2d4801f0022 0x1fda00fc0250036))) (q (q (w 0xaa4000806900d6 0x166c0dd8745048e 0x16e41e785a90ff2 0x166c2834025800a) (w 0xe84007835c809b 0x6cc03389c903ae 0x1d7406780551602 0xa2422c84650ed2)) (q (w 0x152007c7771276 0xabc09387690416 0x26c0078129009a 0x2154017899b0fee) (w 0x94008884f1276 0xa241e780050b72 0x1fe43a787fd0fde 0x6c1f18745003e)))))))) (q (q (q (q (w 0xfa2007c5c90016 0x3c2a485c90c02 0x16c0348000803f 0x6ec2d483cf000a) (w 0x44123801b0b36 0x2b40ba872e8003 0x140a3803b0472 0xaa43a68289087e)) (q (w 0xbe2ea8738804b 0x3c00f80010049 0x26427640018022 0x3d40ee81cd0062) (w 0xc6450984e1051e 0x754020807d01d2 0xd840f4873b00fe 0x13342d8802108b2))) (q (q (w 0x17241f188c30ea2 0x1415482470b36 0x4405c802f015a 0x116401040258036) (w 0x1d440f484cd00fe 0x9421f843b06c2 0x91c2cd85c907c6 0xbc05680050552)) (q (w 0x9600d80110172 0xea017c5d50e99 0xaa42a48005004a 0x7c000802f0022) (w 0x6d43a84001801e 0x7442a87530e9a 0x213c142889d09d2 0x172400d83e30002)))) (q (q (w 0x600f800f0a92 0x6406c85d50fdd 0x6c1f180010112 0x2a9c213874e8003) (w 0x22f2007c001109e 0xfbc0ea87db0992 0x22bc33481551062 0x91c0d581cd11d2)) (q (w 0xec05685b90b4e 0x7600882a90eae 0x12c44f080e31481 0x86403f812b02aa) (w 0x1334058822b09da 0x169c5358011048e 0x7e21385ab149e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753257),(1,623994323798581202343190495400),(2,126),(3,119860593524869),(5,163),(6,76170776217402027971879074),(7,1482921),(8,1474612),(9,140751918235816),(11,484616594847470694345703788571649841995781),(12,16979255381),(13,1384532),(14,23021327176864769575565597297829796451491380895826),(15,20920251317617592905022774869949212209992407441468),(16,68308994844235001867239474),(17,65289410570969868984828037),(20,623988277361495025147052269716),(22,16980017239),(26,1157563655115735193),(27,8117414155484079988869),(28,7932933216593492828311),(29,4686036006802081357844),(31,1031444175261311109),(33,77682302485350233054691496),(34,13577366650333441073193),(35,172884213733456386922193986224369273577513),(37,40047577608635471890946507419742298197),(38,309521885785499995704404811836),(40,9445818464106538729657),(43,59157299175711192715443717049172697093),(47,3726512548007385628713),(48,35893435875760034625076810092987433105),(49,9224385467181551575197),(50,15975411856364202795049),(55,1017931177758515355),(58,76171182104317894915047592),(59,8338892204900095426694),(60,77380034136963377419436192),(65,62870636594538024132477063),(66,16980385945),(67,1080988168738947240),(68,2064508),(71,950348591616041092),(73,63174011819632395212128392),(74,594274089346039146732810502280),(77,37783433323421443952320585),(78,66498779238544706425299091),(81,68010268680586249578455185),(82,116561655931021),(83,65287897924442826694860933),(84,12544240881519320178708),(85,572025877857435677),(90,130857051734184),(91,11363649242107862130708),(94,1918587496001439842308),(95,28226666638434625883369909294384473014525151846444),(97,8338892204900095426697),(99,1080963426908545158),(100,990910679572783251),(105,555403963680349886941672969790262272868396),(109,8301994210402994724977),(112,589327769207259710353159176236),(114,19948973304261589776613380),(115,132506520559789),(117,7464659662955549919968473066577928),(119,9298240002968559911076),(126,5111761502976382183584644889575581),(129,563017030878797872),(130,623994324130690157362028282024),(131,8449626698792509481108),(132,67102725648525156399825031),(133,55616491376532992417734791),(138,594280438199043157025853948038),(139,594261999571262099985856962647),(142,139103255052373),(143,1031444175731146949),(145,111230030598389572322558056),(146,1711436585126035516),(147,2576175536713622981926657091674158),(148,38388006882171852031696969),(150,594278926635886228121672949904),(152,5111724359635461049336109596835980),(157,139103322144920),(162,1013428127954018461),(163,4686036006804832878640),(164,15090976935049859096580),(165,31434764804853640183676945),(171,4686022485559650984006),(177,1387164214594281513),(180,972895730300821651),(188,125907571695751),(189,80273342496881),(190,1396180759228047401),(191,68010268680581851062206621),(194,4132570614954423861292),(220,15973785726),(225,732933046185504256289761730596),(226,19948973304261590716178453),(228,8412688191693260447945),(233,4624934147632545862865663305187485),(241,1769972931565568044),(246,131953946140840),(248,102266259734690),(249,3210102804130436554759),(250,14647097636781151133702),(253,227057674674207),(254,77380550699847784177729740),(255,63140905975322333611988512585659301929),(256,1008924524299870340),(262,77682818994189793674821800),(263,1648379043718479921),(266,16980386007),(267,20804460563),(272,170432825565206),(287,262463237744544753136515039236),(288,89464237222577361335427080),(310,968354193227153521),(311,309519165997544756919495245870),(318,1711436586065690677),(320,4685995472758717956155),(328,1540278906820042759),(332,131957435981998),(345,1013431426018943123),(347,562996688168853533),(350,1000371008844342418965220769836),(366,26374602851),(369,950348591616016516),(376,124258102870167),(378,1441220607819030569),(379,15385147574503235821645),(389,954875284611965060),(392,995397782834733202),(398,1468220762757849094),(418,572004987136524319),(425,8818561598410118725766),(426,15053020595190753755202),(428,175924612161553),(454,13577375657532561621039),(455,572008835561725974),(456,900803498021822473),(467,34714098371530974360876913147404806476809793323014),(494,999919528296767638),(502,1842030525603495980),(527,999917328065151126),(530,1139528917520195737),(542,12544240880419607224340),(610,1031448572972146821),(620,563012082606710825),(627,131956563361958),(628,15100977305),(654,13429734148748914294828),(703,15385147558010427047996),(729,623994323798635252136325742724),(739,13577366650332836864017),(755,9335178530960543547549),(761,210015244632158),(770,3481897),(773,562996686222671901),(777,3481969),(778,4612100396326377136148),(781,4169450606598088523824),(804,3449129),(807,3547433),(809,1783483730447679532),(814,15368822853),(815,4686035992510108131401),(824,3547447),(827,14942340130748496445506),(833,3547457),(834,3187055),(837,3318087),(842,3481929),(850,127243944051482240049889330),(870,119860593524888),(874,3416421),(884,277332120402534598015944507438),(885,846776247694598277),(891,14020088513050473963580),(904,4624934140076169162931527503552660),(930,67),(942,88520953937948),(964,16980386005),(974,77380144799411770892746909),(975,571990141582049302),(1003,1711506404651393084),(1005,14020097521898996146236),(1030,175929444237353),(1040,210015244755038),(1044,108313439240333),(1045,3383639),(1047,3383607),(1048,3416445),(1055,170430141210655),(1057,3383679),(1061,69824827531295),(1066,1777736),(1070,10921215642752396894246),(1073,3416405),(1088,262470492037476332793191841836),(1090,9335025395928627650713),(1091,124259243991208),(1092,3416373),(1106,881448370804924729784841445381),(1107,314474553264290115619553845296),(1113,309519165813126866775161995317),(1127,3449175),(1129,3449161),(1137,170432825540646),(1140,170432825565222),(1149,14020097521899197399100),(1155,12544240884268099321929),(1157,13577312604388730732585),(1158,3547445),(1162,851279847053607069),(1165,14429790361),(1180,14295695513),(1192,14496997529),(1195,17181614233),(1198,17181712585),(1206,16175079608),(1207,15369552038),(1211,15101141176),(1229,572025877991956511),(1237,99135754491495030840434705),(1241,1080973871933423697),(1248,2271899778577775274351287710793772),(1255,210015244730478),(1257,972895731106103431),(1261,124258102870150),(1264,8191327264454925795460),(1265,945889557857643590370040889423),(1275,75566202636138020875944082),(1278,15101001881),(1279,123159933731020),(1286,1720499310993063975),(1287,16980517048),(1288,15839568036),(1289,15839568068),(1291,1720444885033271383),(1294,17181515929),(1303,544758906216522944908151144581),(1305,17181352089),(1308,846776247694598292),(1314,16175079640),(1318,1080988170349756551),(1319,16175079639),(1323,986407079945396372),(1327,8744747577974843482260),(1333,16980386008),(1334,2695489),(1337,125908511432872),(1338,16980517080),(1353,8707894651362471149736),(1363,14429888665),(1364,13577312602189103489072),(1371,95668787273879),(1379,68009641365157813406564492),(1398,8302030241950336262296),(1405,1008892638462648454),(1409,14093884496544902553647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1492869 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x19c411080e511d1 0x1bdc0a38719045a 0xf9400e801f0ea2 0xec05680b30176) (w 0x1d1452785b10eae 0x2c00d83e30376 0x42138a6b08b2 0x1ce42dc80110552)) (q (w 0x109c53580890c16 0x91c00d874f0002 0x76002800f0022 0xb344e7854f1165) (w 0x1a0c421875707ce 0x1c4c52286a50ea2 0x132426687190e1a 0x169c2dc802111f6))) (q (q (w 0x91c0008427000a 0xaa400d86150b46 0x3e00e800f0022 0x143c2888a110ea1) (w 0x3e007874e8037 0x23a407181ab083d 0x8543a7401d8442 0x246c000800f0eb2)) (q (w 0x12cc03c40018002 0x16ac2d684cd00a2 0x7e08e87e8801f 0xabc012c1470009) (w 0x45c3a6402f8e72 0x5140e9816d02c2 0xa74157873908f2 0x4411a8005028e)))) (q (q (q (w 0x29143ab875109b2 0xc600087410862 0x4401880db005d 0x1d5c11a875109b2) (w 0x43a08431148a 0x6ac42e80ee805f 0x14dc05a84ed03ca 0x19fc42186490bde)) (q (w 0xc62d384cd0cf6 0x20a452683bd0145 0x165408f81070652 0x4fc203811514ae) (w 0x37406481390802 0xabc0aa873908f2 0xc416682d3053a 0x342dc874909f6))) (q (q (w 0x13342d8828b000a 0x8d43c48759005e 0x2c2188a450eae 0x16ca006c0010e82) (w 0x2940d1826b158e 0xbe2668a1309c2 0xbc07e81e5010d 0x10a017c4cd00ea)) (q (w 0x16ac26680b50532 0x1b3422984be8063 0xacc17d83410272 0x276c0bd8a13063e) (w 0x7940bc80fd018e 0x401784c50062 0xc62d88549099a 0x13ec554826f01d5))))) (q (q (q (q (w 0x2c0c3a483910916 0x192430988871042 0x19fc340874d1086 0xb4c08b873b0cf6) (w 0x1d140aa816d02c2 0x1d0411a8549099a 0xabc39c82a30002 0x1cea020c5b90b4e)) (q (w 0x88c11284ad0212 0x16b44cd83530532 0x1d4017874d020a 0x104018843b084e) (w 0x1d3c006874b0002 0x4414e8549099a 0x1d6415787390552 0x60400d402f800a))) (q (q (w 0x26cc0a5861b0083 0x15240aa816d0e52 0x1d043a484fb046a 0x10407540438002) (w 0x152426683910386 0x1d043a484fb046a 0x184c33f86490002 0x14c04a40418d02)) (q (w 0x29418583730396 0x284c0c081a30342 0x8d42a4850f0036 0x43a0874909f6) (w 0x106020867f0c92 0x48c2dc85370371 0x20c430980410b9e 0x1d2c2cd867d0d02)))) (q (q (q (w 0x1d043a484fb0a92 0x8d400682cd0002 0x1d6402180010e82 0x2b40f281308083) (w 0xec05282990e76 0x1d43a68105068a 0x12d421380050006 0xa2c12385ad0b62)) (q (w 0x1d2c00080410022 0xe2a48759001a 0x20c42bf865d0249 0x1ce405580048083) (w 0x8d4006874b0006 0xe3ac80010e82 0x58400d82690061 0x7ec418873b0b9e))) (q (q (w 0x203439c867b0cfa 0x1d343ad85b90156 0x25dc539843b0516 0x1d0411a802f0006) (w 0x1d2c3ac859b0002 0x2702001c74f001a 0x173c22d86e903c2 0x10417b89e3139e)) (q (w 0x19f441588431062 0x133c2cd87450cf6 0x6e2dc83cf0b52 0x14fc1a980c30105) (w 0x554394800f0792 0xb3416782270466 0x43a087530036 0x293c3a685ff12ba)))))) (q (q (q (q (q (w 0xbe2668757000a 0x53424c829713ed 0x1bc55b8049029e 0x7c4004804b04a2) (w 0x584007854106a6 0x1cec01782af0e72 0xa2c2dc80e71096 0x25b44ae874d000a)) (q (w 0xc3ab85ff149e 0x1d2c000800b099a 0xe3ac874f001a 0xa442e588a50179) (w 0x233c10b89070152 0x1c8433888630daa 0xf3c2cd87270e3e 0x18c366400989f2))) (q (q (w 0x2d41dd858b0b22 0x49c3ce820b03fa 0x273c50b8537090e 0x26c39d81610012) (w 0x1d4c3a285b91096 0x1ce415487510e82 0x141e78759055e 0x293c522874d10aa)) (q (w 0xc006874b0002 0xb32007c74f0bfe 0x1ca411989ab14da 0x2a2017c3ad0792) (w 0x233c4698149002e 0xd5432788630daa 0xc54393871f0e42 0x121c0ab8821071e)))) (q (q (q (w 0x1ce40b0802f0986 0x13422c846508b6 0x212c1e7873b0136 0x21543a684f905da) (w 0x166c3a98745084e 0x142dc874f0bfe 0x43a0800f148a 0x1d643a7800d0e96)) (q (w 0x92007c0030ea2 0x43a08757046a 0x18bc245815c802f 0xe3441081e31102) (w 0x1d142e383b1000a 0xe2c169871f055e 0x11428884f71216 0x5c15682a30de2))) (q (q (w 0x1d643a980030ea2 0x19f40078757046a 0x12fa012c0010e82 0x2084243817f15da) (w 0x21543a481c9000a 0xeb4169802502aa 0x19f4378871f1216 0x1d5c27b8511046a)) (q (w 0xabc39c80010e82 0xc3a8800f002e 0x5e3ac874f001a 0x169c453853b03fd) (w 0x1427b82350e8a 0x3c3ab80171062 0x1d4c3ac80030ea2 0x343a580010e82))))) (q (q (q (q (w 0x3409d40038e9e 0x42001c74f0006 0x180400182a91466 0x412006c5c90a92) (w 0x255c21785ef0a6e 0x19ec2d58843143a 0x340a3880d0fee 0xc2a482350c02)) (q (w 0x17242d380010f56 0x98a006c0050b72 0x116c31880bf03ea 0x7cc010815d08c2) (w 0x169c3a28247056e 0x166c1e7899b0b72 0xa041c2820e801f 0xb740f1868500ee))) (q (q (w 0x33c317862d0216 0x1ddc3fc876902ba 0x1cc40aa87f7099a 0x12340c285ee802f) (w 0x104094824d0e3e 0xa1c00b84650042 0x8bc114800f0022 0x6c16682cf0466)) (q (w 0x1eac3fc87f7099a 0x342dc85a70002 0x144cd88550882 0x166c21787ef079e) (w 0x3e00184390fd2 0x10f414880570179 0x1b5446788d3042e 0x1c84338864f10c6)))) (q (q (q (w 0x1ba44e787270e3e 0x245410585410cbe 0x1d7414380cf0e22 0x119422d80110ed2) (w 0x134023809b08b2 0x166c00784cf09f2 0x1fbc3f4899b079e 0x1d1421788550872)) (q (w 0x1eac3fc80030016 0x1ff400285b90002 0x17c28e400f801a 0x1ba437181e10452) (w 0x111c1b883930cee 0x173c00bc8210bde 0x19438c872711f6 0x254400882470b3a))) (q (q (w 0x1fe40018745001e 0x16e42d380010f56 0x382007c00d000a 0x6b41f6401b8a6e) (w 0x20c417b80d311c6 0x1c9c38f80090ce2 0x9142c9801b139e 0x215451c87e90cbe)) (q (w 0x254406789390fde 0x443b48287154e 0xaa415782ad0546 0x16e4006800f053a) (w 0x1eac3fc80030e8a 0x1fba004c0050002 0x283c2178287005a 0x23c086400d94ea))))))) (q (q (q (q (q (w 0x120c04e8885002a 0x8fc071877701a2 0x884474883f0ed2 0x44153829f054a) (w 0x85c3f4843912a2 0xa743fc87450032 0x138428780ea801f 0x6040e081bf099a)) (q (w 0x7d405b82650fee 0x194c21287e90b46 0x23a40be8769007a 0xa9c14f82a50442) (w 0x1fbc5538011048e 0x169c3fc8745001e 0x184c486864f0ce2 0x8d416981550e46))) (q (q (w 0x563d587270d06 0xa9c007883f0eb9 0x1fa421c89510022 0x13c178400f8032) (w 0xac03d82e300c2 0xb4c0aa813f14be 0xdec007882f0cf6 0x101c2c685910bce)) (q (w 0x34424180c9110a 0x254400882a70ed2 0x1eac00c87e90872 0x24c04a400f853a) (w 0x27fc18881e703da 0x1cc2398485026a 0x1ddc1ac8731006e 0x3fc01c820101e6)))) (q (q (q (w 0x8d4169815501f6 0x1fda00dc7ab0ffa 0x16401382411426 0x1f84398810d0bb6) (w 0x8c05380cd145e 0xcc18e83388043 0x1f8403884fb05d2 0x1eac398812d076a)) (q (w 0x8e02987ef0ffa 0xec40b483130671 0x1f8413684fb05d2 0x14c011806d00ba) (w 0x1fbc21787fd0f56 0xcac2c88a4c8047 0x43457d802593a6 0x14e434588810046))) (q (q (w 0x17cc15e85bf0a76 0x844f084870be2 0x1da421287e90036 0x44153829f054a) (w 0x1d144a885ab0b62 0x5414e85a70ff2 0x1400787ef085e 0x55433686950c0a)) (q (w 0x8d4417867b05a6 0x6e3d5800d0ffa 0x9ec00882450dd5 0x169c07182010442) (w 0x2bec01289e08047 0x14c0aa810d0042 0x181433e81cb05a6 0x62405b86611112))))) (q (q (q (q (w 0x343fe823509ee 0x254400882470b56 0x1c4f04021885e 0x2a4c243852b07ba) (w 0xc9429b81e50be6 0x13344b784ed09ce 0x1fa40fa80210fee 0x194c0d581af084a)) (q (w 0xa94474817d0ed2 0x254400882a7053e 0x1fbc217801b0046 0x1d1414e8015001e) (w 0x8d400285a70ff2 0x1e3d5800d0ffa 0xfc4ff852b1425 0x8c19283dd13c2))) (q (q (w 0x4c008820d003a 0x3e266842f154e 0x1fa421c89510059 0x283447440138032) (w 0x2a9c0078011090e 0x1426680130fde 0xb3433d8843105e 0x1c00687fd046a)) (q (w 0x24e400f400f8f56 0x58c0088287154e 0x19f4444800f0fee 0x1ff411a8007059a) (w 0x2404487ab001a 0x1e001800b0002 0x23ec3eb801704f9 0x16e403287190e4e)))) (q (q (q (w 0xaa412387450b4e 0x21404480050b3a 0x1eba004c003000e 0x1c21f8009148a) (w 0x42004c0010006 0xc003800909d2 0x14e40d783a68013 0x222441089cf11d2)) (q (w 0x27f4003400b905e 0x13fc005400d8006 0x19f438c87270142 0x1943cf81030cf6) (w 0x169c3a2823505ea 0xec2ce82470b72 0x5ac014400b8552 0x13342d584e1006a))) (q (q (w 0x1f6c28784590f5a 0x16e421f827d0ba2 0xa1c008859d0552 0x2c0c0e2400f8112) (w 0x210c11088e904c2 0x1c643868671121a 0xec056800b001e 0x4412382a90b3a)) (q (w 0x169c2dc800d050e 0x21404480090e8a 0x140008003000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h28 h31 h32 h44 h48 h64 h115 h116 h122 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1492869 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4140 u48 48) u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R Z2166 u122 122),(R (R Z3314 u96 96) u127 127)⟩,⟨(R Z322 u5 5),(R (R u27 Z1367 27) u31 31),Z2373,Z3617⟩,⟨Z600,Z1754,(R u37 (R u21 Z2716 21) 37),Z3837⟩,⟨Z883,(R u101 Z1941 101),(R u57 Z2925 57),Z3981⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1169 85),Z2250,Z3385⟩,⟨(R u1 Z408 1),(R u32 Z1503 32),Z2421,Z3666⟩,⟨(R Z670 u69 69),(R u115 Z1799 115),Z2778,Z3883⟩,⟨Z927,(R u101 Z1995 101),(R u57 Z2955 57),Z4013⟩⟩,⟨⟨(R u1 Z104 1),Z1221,(R u124 Z2269 124),Z3505⟩,⟨Z486,(R Z1547 u96 96),Z2484,Z3742⟩,⟨Z724,Z1845,(R u115 Z2839 115),(R Z3922 u12 12)⟩,⟨Z993,Z2051,(R u57 Z3118 57),Z4042⟩⟩,⟨⟨Z176,(R Z1310 u28 28),Z2346,Z3568⟩,⟨Z510,(R u101 (R u65 Z1698 65) 101),(R (R Z2589 u116 116) u122 122),Z3795⟩,⟨Z807,(R u101 Z1896 101),Z2893,Z3943⟩,⟨(R u21 Z1044 21),Z2112,(R Z3205 u122 122),(R Z4105 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4147 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),Z2170,Z3321⟩,⟨Z343,(R u124 Z1440 124),Z2394,Z3637⟩,⟨Z610,Z1758,(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨Z898,(R u37 Z1960 37),(R u57 Z2929 57),Z3993⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1187 32),Z2256,Z3460⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),Z2464,Z3707⟩,⟨Z677,(R u115 Z1810 115),Z2794,(R Z3895 u12 12)⟩,⟨Z934,(R u101 Z1999 101),(R u57 (R u27 Z3015 27) 57),Z4017⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1242 57),(R u37 Z2281 37),Z3510⟩,⟨Z492,(R Z1552 u96 96),Z2488,Z3763⟩,⟨(R Z747 u31 31),Z1859,Z2859,(R Z3928 u12 12)⟩,⟨(R Z1014 u28 28),Z2057,Z3158,Z4048⟩⟩,⟨⟨Z182,Z1325,(R Z2353 u48 48),Z3574⟩,⟨(R u27 Z529 27),Z1723,(R u115 Z2636 115),Z3820⟩,⟨Z814,(R u37 Z1907 37),(R Z2910 u116 116),(R Z3952 u48 48)⟩,⟨(R u85 Z1064 85),Z2135,(R Z3210 u122 122),(R Z4115 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),(R Z2193 u44 44),Z3328⟩,⟨Z358,(R u85 Z1475 85),Z2402,Z3653⟩,⟨Z616,Z1763,Z2764,Z3875⟩,⟨Z904,(R u37 Z1971 37),(R u121 Z2942 121),(R Z3999 u48 48)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1197 32),(R u124 Z2261 124),Z3471⟩,⟨Z466,Z1519,Z2471,Z3713⟩,⟨Z687,Z1821,Z2802,(R Z3909 u48 48)⟩,⟨(R Z959 u51 51),Z2023,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4032⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1268 121),(R u101 Z2311 101),Z3519⟩,⟨Z498,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2542,Z3774⟩,⟨Z773,(R Z1870 u116 116),Z2871,(R Z3932 u12 12)⟩,⟨Z1020,(R u57 Z2070 57),(R Z3181 u64 64),(R Z4086 u48 48)⟩⟩,⟨⟨Z190,(R Z1338 u122 122),Z2362,Z3579⟩,⟨Z539,Z1728,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3827⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),(R u57 Z2917 57),(R Z3960 u127 127)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2141 u44 44),(R (R Z3234 u31 31) u64 64),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4164 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),(R Z2219 u123 123),Z3337⟩,⟨Z403,(R u85 Z1490 85),Z2412,Z3660⟩,⟨Z647,Z1783,Z2768,Z3879⟩,⟨Z922,(R u101 Z1985 101),(R u57 Z2951 57),Z4006⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1202 32),(R u124 Z2265 124),Z3495⟩,⟨Z478,Z1543,Z2475,Z3719⟩,⟨Z720,Z1841,Z2814,(R Z3918 u12 12)⟩,⟨(R Z983 u91 91),Z2042,(R u57 Z3106 57),Z4038⟩⟩,⟨⟨Z160,Z1293,Z2329,Z3540⟩,⟨Z502,(R u37 (R u1 Z1672 1) 37),Z2563,Z3780⟩,⟨(R u32 Z785 32),(R u101 Z1890 101),(R Z2884 u64 64),(R Z3938 u12 12)⟩,⟨(R Z1038 u116 116),(R u121 Z2096 121),Z3193,Z4099⟩⟩,⟨⟨Z291,(R (R (R u27 Z1363 27) u28 28) u31 31),Z2368,Z3613⟩,⟨Z547,Z1749,Z2663,Z3831⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R u57 Z2921 57),Z3973⟩,⟨(R u21 Z1083 21),Z2152,(R u124 Z3301 124),(R Z4135 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4143,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R Z2167 u122 122),Z3317⟩,⟨Z331,Z1434,Z2374,Z3619⟩,⟨Z601,Z1755,(R u37 (R u21 Z2719 21) 37),Z3841⟩,⟨Z894,Z1957,(R u57 Z2926 57),Z3983⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1170 85),(R u124 Z2252 124),Z3412⟩,⟨(R u65 Z434 65),(R u32 Z1504 32),(R Z2429 u127 127),Z3668⟩,⟨Z671,(R u115 Z1801 115),Z2790,Z3884⟩,⟨Z929,(R u101 Z1996 101),(R u57 Z2956 57),Z4014⟩⟩,⟨⟨(R u65 Z116 65),(R Z1230 u96 96),Z2271,Z3506⟩,⟨Z488,(R Z1548 u96 96),Z2485,Z3746⟩,⟨Z735,Z1848,Z2842,(R Z3923 u12 12)⟩,⟨(R Z1010 u28 28),Z2052,(R u121 Z3137 121),Z4044⟩⟩,⟨⟨Z177,(R Z1311 u28 28),Z2347,Z3569⟩,⟨Z512,(R u101 (R u65 Z1703 65) 101),(R (R Z2591 u116 116) u122 122),Z3816⟩,⟨Z808,(R u101 Z1898 101),Z2900,Z3944⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2117,(R Z3206 u122 122),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4154,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2183,Z3322⟩,⟨Z344,(R (R Z1441 u91 91) u96 96),Z2398,Z3649⟩,⟨Z612,Z1760,(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨Z899,(R u37 Z1961 37),(R u121 Z2939 121),Z3994⟩⟩,⟨⟨(R u65 Z68 65),Z1189,(R u124 Z2257 124),Z3463⟩,⟨Z455,(R u32 Z1514 32),Z2466,Z3708⟩,⟨Z678,(R u115 Z1811 115),Z2796,Z3896⟩,⟨Z936,(R u101 Z2000 101),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R Z4025 u48 48)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1245 57),Z2299,Z3512⟩,⟨Z495,(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2511 u51 51),Z3767⟩,⟨(R Z748 u31 31),(R Z1865 u116 116),Z2860,(R Z3929 u12 12)⟩,⟨(R Z1015 u28 28),Z2061,Z3178,(R Z4049 u127 127)⟩⟩,⟨⟨Z184,Z1328,Z2356,Z3575⟩,⟨(R u27 Z531 27),Z1724,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3823⟩,⟨Z816,(R u37 Z1908 37),(R Z2911 u116 116),Z3953⟩,⟨(R u85 Z1065 85),(R Z2138 u44 44),Z3225,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4160 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1154 u31 31),(R Z2194 u44 44),Z3331⟩,⟨Z400,(R u85 Z1481 85),(R Z2405 u48 48),Z3654⟩,⟨Z617,Z1765,Z2765,Z3876⟩,⟨Z906,(R u37 Z1972 37),(R u121 Z2943 121),(R Z4000 u48 48)⟩⟩,⟨⟨Z88,(R u32 Z1199 32),Z2262,Z3475⟩,⟨Z469,Z1532,Z2472,Z3715⟩,⟨Z690,Z1825,Z2803,Z3914⟩,⟨(R u115 Z969 115),Z2024,(R u124 (R (R Z3103 u116 116) u123 123) 124),(R Z4033 u127 127)⟩⟩,⟨⟨Z141,(R u121 Z1271 121),(R u101 Z2317 101),Z3521⟩,⟨Z499,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2545,Z3775⟩,⟨Z775,(R u37 Z1873 37),(R Z2880 u64 64),(R Z3934 u12 12)⟩,⟨Z1023,(R u57 Z2074 57),(R Z3182 u64 64),Z4088⟩⟩,⟨⟨Z284,(R Z1339 u122 122),Z2365,Z3589⟩,⟨Z542,Z1729,(R (R u115 Z2646 115) u123 123),Z3828⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),(R u57 Z2918 57),Z3961⟩,⟨Z1076,Z2142,(R (R Z3235 u31 31) u64 64),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4167 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1166 85),(R Z2220 u123 123),Z3339⟩,⟨Z404,(R u85 Z1493 85),Z2413,Z3661⟩,⟨Z648,(R Z1788 u51 51),Z2770,Z3880⟩,⟨Z923,(R u101 Z1986 101),(R u57 Z2952 57),Z4008⟩⟩,⟨⟨(R u1 Z99 1),Z1214,(R u124 Z2266 124),Z3496⟩,⟨Z479,Z1544,Z2481,Z3722⟩,⟨Z721,(R Z1842 u44 44),Z2815,(R Z3919 u12 12)⟩,⟨Z989,Z2045,(R u57 Z3111 57),Z4039⟩⟩,⟨⟨(R Z162 u12 12),Z1294,Z2335,Z3563⟩,⟨Z503,(R u37 (R u1 Z1677 1) 37),Z2565,Z3782⟩,⟨(R u32 Z791 32),(R u101 Z1891 101),(R Z2885 u64 64),(R (R Z3939 u12 12) u127 127)⟩,⟨(R Z1039 u116 116),(R u121 Z2100 121),Z3198,Z4100⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R u27 Z1364 27) u28 28) u31 31),Z2369,Z3614⟩,⟨Z594,Z1750,Z2666,Z3832⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R u57 Z2922 57),Z3977⟩,⟨(R u85 Z1103 85),Z2154,(R u124 Z3302 124),(R Z4136 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4144,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1110 85),(R Z2168 u122 122),Z3318⟩,⟨Z334,(R u124 Z1435 124),Z2375,Z3620⟩,⟨Z605,Z1756,(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨Z896,Z1958,(R u57 Z2927 57),Z3984⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),Z2253,Z3418⟩,⟨(R u65 Z443 65),(R u32 Z1511 32),Z2462,Z3670⟩,⟨Z672,(R u115 Z1808 115),Z2792,Z3885⟩,⟨Z930,(R u101 Z1997 101),(R u57 Z3011 57),(R Z4015 u127 127)⟩⟩,⟨⟨(R u65 Z117 65),Z1235,Z2276,Z3508⟩,⟨Z489,(R Z1549 u96 96),Z2486,Z3752⟩,⟨Z737,Z1855,(R u115 Z2851 115),(R Z3926 u12 12)⟩,⟨(R Z1011 u28 28),Z2054,(R u121 Z3138 121),Z4045⟩⟩,⟨⟨Z178,(R Z1312 u28 28),Z2348,Z3570⟩,⟨(R u27 Z524 27),(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3817⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),(R Z2906 u116 116),Z3949⟩,⟨(R u85 Z1060 85),Z2124,(R Z3207 u122 122),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4155,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),Z2188,Z3325⟩,⟨Z346,(R u21 Z1456 21),Z2399,Z3651⟩,⟨Z613,Z1761,(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨Z901,(R u37 Z1969 37),(R u121 Z2940 121),Z3995⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1191 32),Z2258,Z3469⟩,⟨Z459,(R u32 Z1515 32),Z2467,Z3710⟩,⟨Z683,Z1813,Z2797,Z3901⟩,⟨(R u27 Z941 27),Z2011,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4026⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u27 Z1248 27) 57),(R u101 Z2304 101),Z3514⟩,⟨Z496,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u121 (R u115 Z2516 115) 121),Z3769⟩,⟨Z771,(R Z1868 u116 116),Z2863,(R Z3930 u12 12)⟩,⟨Z1017,Z2064,(R Z3179 u64 64),Z4080⟩⟩,⟨⟨Z185,(R Z1336 u122 122),Z2358,Z3577⟩,⟨(R u27 Z532 27),Z1726,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3825⟩,⟨Z818,(R u37 Z1910 37),(R u57 Z2914 57),Z3957⟩,⟨(R u85 Z1066 85),(R Z2139 u44 44),(R Z3232 u64 64),(R Z4123 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4161 u127 127),Z35,Z35⟩,(R u85 Z1156 85),Z2196,Z3333⟩,⟨Z401,(R u85 Z1487 85),(R Z2406 u48 48),Z3656⟩,⟨Z621,Z1770,Z2766,Z3877⟩,⟨Z908,(R u37 Z1974 37),(R u121 Z2944 121),Z4001⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1200 32),(R u124 Z2263 124),Z3488⟩,⟨Z476,Z1533,Z2473,Z3716⟩,⟨Z718,Z1831,Z2804,Z3916⟩,⟨(R u115 Z972 115),Z2027,(R u124 (R (R Z3104 u116 116) u122 122) 124),Z4036⟩⟩,⟨⟨Z151,(R Z1282 u91 91),(R u101 Z2320 101),Z3524⟩,⟨Z500,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2548,Z3776⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),(R Z3935 u12 12)⟩,⟨Z1029,(R u57 Z2080 57),Z3183,Z4095⟩⟩,⟨⟨Z287,(R Z1340 u122 122),Z2366,Z3591⟩,⟨Z543,Z1732,Z2659,Z3829⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),(R u57 Z2919 57),Z3964⟩,⟨(R u21 Z1077 21),(R Z2143 u44 44),(R (R Z3236 u31 31) u64 64),(R Z4132 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1167 85),(R Z2221 u123 123),Z3341⟩,⟨Z405,Z1500,Z2415,Z3663⟩,⟨Z657,(R Z1791 u51 51),Z2776,Z3881⟩,⟨Z924,(R u101 Z1987 101),(R u57 Z2953 57),Z4009⟩⟩,⟨⟨(R u1 Z102 1),Z1215,Z2267,Z3500⟩,⟨(R Z480 u12 12),Z1545,Z2482,Z3724⟩,⟨Z722,(R Z1843 u44 44),(R Z2829 u51 51),(R Z3920 u12 12)⟩,⟨Z990,Z2046,(R u57 Z3112 57),Z4040⟩⟩,⟨⟨Z172,Z1305,Z2336,Z3564⟩,⟨Z504,(R u37 (R u1 Z1678 1) 37),Z2567,Z3783⟩,⟨(R (R Z799 u12 12) u48 48),(R u101 Z1894 101),Z2887,Z3940⟩,⟨(R Z1040 u116 116),(R u121 Z2102 121),Z3199,(R Z4101 u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R (R u27 Z1365 27) u28 28),Z2370,Z3615⟩,⟨Z597,Z1752,(R (R Z2669 u51 51) u60 60),Z3833⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R u57 Z2923 57),Z3979⟩,⟨(R u85 Z1106 85),Z2161,Z3304,(R Z4137 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),(R Z2169 u122 122),Z3319⟩,⟨Z335,(R u124 Z1436 124),Z2382,Z3632⟩,⟨Z606,Z1757,(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨Z897,(R u37 Z1959 37),(R u57 Z2928 57),Z3992⟩⟩,⟨⟨(R u65 Z65 65),Z1182,(R u124 Z2255 124),Z3424⟩,⟨(R u65 Z449 65),(R u32 Z1512 32),Z2463,Z3680⟩,⟨Z675,Z1809,Z2793,Z3886⟩,⟨Z932,(R u101 Z1998 101),(R u57 (R u27 Z3012 27) 57),(R Z4016 u127 127)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 (R u27 Z1239 27) 57),(R u37 Z2278 37),Z3509⟩,⟨Z491,(R Z1550 u96 96),Z2487,Z3756⟩,⟨Z742,Z1857,(R Z2856 u127 127),(R Z3927 u12 12)⟩,⟨(R Z1013 u28 28),Z2055,(R Z3155 u127 127),Z4046⟩⟩,⟨⟨Z181,Z1313,(R Z2351 u48 48),Z3572⟩,⟨(R u27 Z528 27),Z1712,(R (R Z2593 u116 116) u122 122),Z3818⟩,⟨Z812,Z1905,(R Z2907 u116 116),Z3950⟩,⟨(R u85 Z1062 85),Z2126,(R Z3209 u122 122),(R Z4113 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R Z2191 u44 44),Z3327⟩,⟨(R Z349 u69 69),(R Z1470 u31 31),Z2401,Z3652⟩,⟨Z614,Z1762,Z2753,Z3874⟩,⟨Z903,(R u37 Z1970 37),(R u121 Z2941 121),Z3997⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1193 32),(R u124 Z2259 124),Z3470⟩,⟨Z465,(R u32 Z1516 32),Z2469,Z3712⟩,⟨Z684,Z1818,Z2798,Z3908⟩,⟨(R u27 Z944 27),Z2017,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4030⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1251 27) 57),(R u101 Z2310 101),Z3515⟩,⟨Z497,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2541,Z3773⟩,⟨Z772,(R Z1869 u116 116),Z2866,(R (R Z3931 u12 12) u48 48)⟩,⟨Z1018,(R u57 Z2067 57),(R Z3180 u64 64),(R Z4085 u48 48)⟩⟩,⟨⟨Z187,(R Z1337 u122 122),Z2359,Z3578⟩,⟨(R Z534 u12 12),Z1727,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3826⟩,⟨Z821,(R u37 Z1911 37),(R u57 Z2915 57),Z3959⟩,⟨(R u85 Z1068 85),(R Z2140 u44 44),(R (R Z3233 u31 31) u64 64),(R Z4124 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4163,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1158 85),(R Z2217 u123 123),Z3335⟩,⟨Z402,(R u85 Z1488 85),Z2409,Z3658⟩,⟨Z645,Z1774,Z2767,Z3878⟩,⟨Z920,Z1983,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4002⟩⟩,⟨⟨(R u1 Z91 1),Z1201,Z2264,Z3491⟩,⟨Z477,Z1536,Z2474,Z3718⟩,⟨Z719,(R Z1839 u44 44),Z2806,(R Z3917 u127 127)⟩,⟨(R u115 Z981 115),Z2030,Z3105,Z4037⟩⟩,⟨⟨Z157,Z1288,Z2325,Z3525⟩,⟨Z501,(R u37 (R u1 Z1666 1) 37),Z2562,Z3778⟩,⟨(R u32 Z780 32),(R u101 Z1889 101),Z2882,(R Z3936 u12 12)⟩,⟨(R Z1037 u116 116),(R u121 Z2093 121),(R Z3184 u64 64),Z4096⟩⟩,⟨⟨Z288,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2367,Z3596⟩,⟨Z545,Z1735,Z2660,Z3830⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R u57 Z2920 57),(R Z3972 u48 48)⟩,⟨(R u21 Z1081 21),Z2148,(R Z3237 u31 31),(R Z4133 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1168 85),(R Z2222 u123 123),Z3351⟩,⟨Z406,(R u32 Z1501 32),Z2417,Z3665⟩,⟨(R Z669 u69 69),(R u115 Z1797 115),Z2777,Z3882⟩,⟨Z925,(R u101 Z1988 101),(R u57 Z2954 57),Z4010⟩⟩,⟨⟨(R u1 Z103 1),Z1218,(R u124 Z2268 124),Z3501⟩,⟨(R Z481 u12 12),Z1546,Z2483,Z3739⟩,⟨Z723,(R Z1844 u44 44),(R u115 Z2838 115),(R Z3921 u12 12)⟩,⟨Z992,Z2048,(R u57 Z3117 57),(R Z4041 u48 48)⟩⟩,⟨⟨Z175,(R Z1309 u28 28),Z2339,Z3566⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),(R (R Z2588 u116 116) u122 122),Z3794⟩,⟨Z804,(R u101 Z1895 101),Z2889,Z3941⟩,⟨(R Z1041 u116 116),(R u121 Z2106 121),Z3200,(R Z4102 u127 127)⟩⟩,⟨⟨Z320,(R (R (R u27 Z1366 27) u28 28) u31 31),Z2371,Z3616⟩,⟨Z599,Z1753,(R u37 (R u21 Z2710 21) 37),Z3835⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R u57 Z2924 57),(R Z3980 u127 127)⟩,⟨(R u85 Z1107 85),(R Z2164 u122 122),(R u124 Z3307 124),(R Z4139 u48 48)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
