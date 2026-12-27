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
private def s1511459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (lf 55528894308389) (lf 12101532526851584983048) (lf 893035)) (node (node (lf 92918464454789) (lf 117657408552976) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 16040714383) (lf 1153054011597390000)) (node (node (lf 10182836931262867980292) (lf 14362632278) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33538661834789) (lf 12618104422856248672278) (lf 1153060609606910140)) (node (node (lf 87421711769747) (lf 14228111444) (lf 87421711769747) (lf 87421711769747)) (lf 1135011022429847708) (lf 1135028616763703500) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 745549) (lf 68726792429613)) (node (node (lf 95118293082253) (lf 15302066276) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 114912858284177) (lf 2056403)) (node (node (lf 117110136348821) (lf 109962437656616) (lf 117110136348821) (lf 117110136348821)) (lf 846776247694688404) (lf 119311441764553) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 1925246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1613893) (lf 122610245099679) (lf 3473719))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 57727649128485) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 82209907429036952849072140) (lf 125354795368476) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8781505959783715618958) (lf 14430150867) (lf 2097368)) (node (node (lf 118207768879239) (lf 131953475846196) (lf 118207768879239) (lf 118207768879239)) (lf 12685107379) (lf 14832853203) (lf 3326217)) (node (lf 122608365592727) (lf 125908377247941) (lf 1859683) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 828759099802173576) (lf 5436465167) (lf 13577312605488510992464)) (node (node (lf 10134659219) (lf 131951999451166) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 12544308438262509764628) (lf 1135045110511911098)) (node (node (lf 119307280490633) (lf 16913031292) (lf 119307280490633) (lf 119307280490633)) (lf 4094074909) (lf 8389369941) (lf 3359007)) (node (lf 88521357631633) (lf 118210990497927) (lf 125909249589412) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 119310502125765) (lf 1941739)) (node (node (lf 110512261111941) (lf 9664708624) (lf 110512261111941) (lf 110512261111941)) (lf 7315365933) (lf 62127843434569) (lf 958515)) (node (node (lf 117108257235091) (lf 1925155) (lf 117108257235091) (lf 117108257235091)) (lf 11363716799950764785700) (lf 119311441748167) (lf 69827243663455)) (node (node (lf 981886983818403986) (lf 131955757547606) (lf 981886983818403986) (lf 981886983818403986)) (lf 21475328032) (lf 6376087639) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 3154452519) (lf 1679555) (lf 139104396091621)) (node (node (lf 918828892453707908) (lf 16912679036) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468943) (lf 132505178579089) (lf 1728691)) (node (node (lf 2080563219) (lf 11275165736) (lf 2080563219) (lf 2080563219)) (lf 170432221560854) (lf 119311441666201) (lf 3318163)) (node (lf 8117414157133615890572) (lf 46734143692805) (lf 122610177917086) (lf 3391803))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (lf 10920940892388331929608) (lf 15906513101) (lf 62129856700463)) (node (node (lf 114908697043081) (lf 10470015004) (lf 114908697043081) (lf 114908697043081)) (lf 7583703087) (lf 14430134419) (lf 17181638840)) (node (node (lf 963853893275631750) (lf 13423370312) (lf 963853893275631750) (lf 963853893275631750)) (lf 12819325083) (lf 16846151899) (lf 3244303)) (node (lf 8191210140627843104910) (lf 7822338331541218279556) (lf 59930162520133) (lf 3375433))) (node (node (node (lf 40133315338245) (lf 3506559) (lf 40133315338245) (lf 40133315338245)) (lf 483373) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 14161207443) (lf 11275624488) (lf 14161207443) (lf 14161207443)) (lf 1080961229026328720) (lf 121510599237829) (lf 14020088513050675347548)) (node (node (lf 6789122479188201341064) (lf 117661166649416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107741) (lf 8389369885) (lf 3309861)) (node (lf 303139) (lf 13893165191) (lf 16040648871) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 114912455598217) (lf 1941613)) (node (node (lf 110512261243017) (lf 1335448) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 62127843418185) (lf 1007715)) (node (node (lf 86321931657349) (lf 16107462768) (lf 86321931657349) (lf 86321931657349)) (lf 101716973740197) (lf 122609976631495) (lf 1720444884832075870)) (node (node (lf 51129237069845) (lf 15772450916) (lf 51129237069845) (lf 51129237069845)) (lf 565315) (lf 8523604055) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (lf 11745435815) (lf 1925327) (lf 139104396091565)) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (lf 11879702671) (lf 1080978823360118928) (lf 8389566517)) (node (node (lf 47830836371463) (lf 12080144436) (lf 47830836371463) (lf 47830836371463)) (lf 101716973658265) (lf 14564368537) (lf 3416479)) (node (lf 10551960966121102950414) (lf 97926090784102505085681668) (lf 6376005665) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (lf 92919941079177) (lf 13758931085) (lf 16175194287)) (node (node (lf 7674638256168252850316) (lf 98966650126366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288670225) (lf 51132995625029) (lf 8389615707)) (node (node (lf 119307280507029) (lf 14362894422) (lf 119307280507029) (lf 119307280507029)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3211543)) (node (lf 2214846493) (lf 1630279) (lf 107598678076773038304280644) (lf 3490121))) (node (node (node (lf 9740205138888510980100) (lf 86871082516496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1417379) (lf 14966989007) (lf 132507192107185)) (node (node (lf 1220629) (lf 1597475) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 990910679573217428) (lf 114852565098911132447113276)) (node (node (lf 7969822190145161576584) (lf 138551887888456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399665309) (lf 105181121517887267174711324) (lf 3309863)) (node (lf 1351843) (lf 57729259987013) (lf 15973531814) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 972888033719779464) (lf 68727060930637)) (node (node (lf 9887797121271134814221) (lf 1597592) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12684992653) (lf 62127843385361) (lf 811059)) (node (node (lf 117108257235077) (lf 1335422) (lf 117108257235077) (lf 117108257235077)) (lf 101716973625493) (lf 999917878962176150) (lf 3162371)) (node (node (lf 103914386137229) (lf 16107044971) (lf 103914386137229) (lf 103914386137229)) (lf 1614019) (lf 8523603999) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 5436448837) (lf 130307497500845)) (node (node (lf 113811198828687) (lf 13087506460) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 5839167571) (lf 8523800663)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 101716906541208) (lf 6376104027) (lf 3547567)) (node (lf 105014032031887) (lf 112713432342661) (lf 193520355475488) (lf 3506497))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (lf 101716168319113) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 1543675923) (lf 117658348077086) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 12544308438262509879364) (lf 114248139091603012690067514)) (node (node (lf 119309428007063) (lf 1925187) (lf 119309428007063) (lf 119309428007063)) (lf 8389107771) (lf 6241869853) (lf 3326231)) (node (lf 2214830097) (lf 12027664488512300269574) (lf 107598678076773038304034852) (lf 3244363))) (node (node (node (lf 92919001325703) (lf 98965710602256) (lf 92919001325703) (lf 92919001325703)) (lf 1925295) (lf 16040714439) (lf 1153054011731837136)) (node (node (lf 29139004465157) (lf 13423108168) (lf 29139004465157) (lf 29139004465157)) (lf 12148170899) (lf 1761367) (lf 141304224653533)) (node (node (lf 32437539397651) (lf 14227955796) (lf 32437539397651) (lf 32437539397651)) (lf 139100905971885) (lf 139103053717709) (lf 3424553)) (node (lf 1351717) (lf 57729259986953) (lf 57731139051561) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 12101532530700077023240) (lf 909419)) (node (node (lf 110510650499205) (lf 125353990062096) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 8781650092566125265038) (lf 974965)) (node (node (lf 10182981046450943836164) (lf 15301640227) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 33538661834773) (lf 12618104419007622332438) (lf 1153060609606779068)) (node (node (lf 102815008792731) (lf 125358687682646) (lf 102815008792731) (lf 102815008792731)) (lf 12819316910) (lf 995415378645057692) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (lf 8412526037914533249156) (lf 745551) (lf 110016382146554406048989228)) (node (node (lf 112710479126669) (lf 1245291) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 132505178595473) (lf 2056371)) (node (node (lf 117110136283269) (lf 116559507521576) (lf 117110136283269) (lf 117110136283269)) (lf 846777897163456660) (lf 14564384981) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 138554572243056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 46734412161093) (lf 122609976598687) (lf 3506487))) (node (node (node (lf 1543577607) (lf 3391859) (lf 1543577607) (lf 1543577607)) (lf 10920688686960707141640) (lf 7315628109) (lf 1957999)) (node (node (lf 82209907429036952849055752) (lf 10469859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 14698586323) (lf 2097336)) (node (node (lf 118208171532435) (lf 138550545711156) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 16846135515) (lf 3178765)) (node (lf 7010483411371519295630) (lf 117111747289221) (lf 13060772240729089523746) (lf 3211591))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (lf 828759099802157192) (lf 6375989319) (lf 13577312605488510992432)) (node (node (lf 10403094675) (lf 138549069316126) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 121510599237843) (lf 2072701)) (node (node (lf 101715631349897) (lf 1032259) (lf 101715631349897) (lf 101715631349897)) (lf 8389107765) (lf 6241820701) (lf 3522847)) (node (lf 88521357598865) (lf 13490512007) (lf 129757741613220) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (lf 88253503491431971867082756) (lf 110514274869385) (lf 1958123)) (node (node (lf 92919001391241) (lf 10470227996) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 7583965263) (lf 1007735)) (node (node (lf 99516339626131) (lf 1335403) (lf 99516339626131) (lf 99516339626131)) (lf 11363716799950764785684) (lf 119311441748119) (lf 14093884496544902529118)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 175925887369248) (lf 8523604059) (lf 3326251))) (node (node (node (lf 78582687194285503361908741) (lf 3211631) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2751782919) (lf 1794253) (lf 132507057823949)) (node (node (lf 9961593097067841052678) (lf 1245310) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 11142328842871013425166) (lf 132505178546321) (lf 137454121795762)) (node (node (lf 47830836371475) (lf 131952670539816) (lf 47830836371475) (lf 47830836371475)) (lf 1396180759026647062) (lf 14564384921) (lf 3326211)) (node (lf 1302559) (lf 55530236715013) (lf 122609909481630) (lf 3277117))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331913224) (lf 14027432077) (lf 13503521126143666798638)) (node (node (lf 6493974569610265067656) (lf 10603487262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703017) (lf 14698569875) (lf 17181638840)) (node (node (lf 963857191810515078) (lf 14227767363) (lf 963857191810515078) (lf 963857191810515078)) (lf 16845889723) (lf 14967070875) (lf 3457297)) (node (lf 8191210140627843072142) (lf 8412634141899923931268) (lf 59930162520101) (lf 3408201))) (node (node (node (lf 40134925950981) (lf 3539327) (lf 40134925950981) (lf 40134925950981)) (lf 483363) (lf 7449731087) (lf 13577312604388730732592)) (node (node (lf 12013756563) (lf 12080021539) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 119311307415701) (lf 14020088513050675347516)) (node (node (lf 7969714099905612644488) (lf 125357748158536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810925) (lf 68725718556749) (lf 3326245)) (node (lf 319523) (lf 14430036103) (lf 15973761222) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 119310502109321) (lf 68727060930661)) (node (node (lf 7379382255801213173892) (lf 11275534376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992677) (lf 7583965261) (lf 1007699)) (node (node (lf 99516339658901) (lf 16912449571) (lf 99516339658901) (lf 99516339658901)) (lf 101716973740181) (lf 118211661586583) (lf 1720444884563640414)) (node (node (lf 33537319477269) (lf 131956697071716) (lf 33537319477269) (lf 33537319477269)) (lf 581699) (lf 6376054815) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (lf 11342766215) (lf 1794243) (lf 132507057627309)) (node (node (lf 113810124972175) (lf 92369446043676) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 1080978823360086160) (lf 7852564565)) (node (node (lf 5838725143) (lf 13087703092) (lf 5838725143) (lf 5838725143)) (lf 12416622761) (lf 14564270233) (lf 3449251)) (node (lf 122606352326811) (lf 97926681079912863791333380) (lf 6241787937) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (lf 101716705222823) (lf 15906611405) (lf 132507191861423)) (node (node (lf 7674638256168252850312) (lf 13087522846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703081) (lf 51132995624981) (lf 8389615675)) (node (node (lf 101715631349911) (lf 15301640259) (lf 101715631349911) (lf 101715631349911)) (lf 1548349) (lf 1810525) (lf 3227927)) (node (lf 2214846493) (lf 47834058006599) (lf 107598678076773038304280612) (lf 3539273))) (node (node (node (lf 84122371432583) (lf 9663963152) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 16040730831) (lf 141303419363537)) (node (node (lf 29139004465171) (lf 1335363) (lf 29139004465171) (lf 29139004465171)) (lf 483379) (lf 972894631594852500) (lf 14020088509751603462204)) (node (node (lf 7969822190145161560200) (lf 13422805064) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021045) (lf 139103053766869) (lf 3326247)) (node (lf 1368227) (lf 40136939708425) (lf 130857051930790) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229502117) (lf 972891882211819656) (lf 68727060930605)) (node (node (lf 9887797121271134789636) (lf 13423018056) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 7583965201) (lf 679987)) (node (node (lf 117110136316053) (lf 98967321215016) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571364) (lf 972895731106496662) (lf 3187075)) (node (node (lf 121506572181645) (lf 16108052592) (lf 121506572181645) (lf 121506572181645)) (lf 1630403) (lf 69825364451415) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 6241787981) (lf 139104127393965)) (node (node (lf 927837190414786694) (lf 109961632350236) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 6107603027) (lf 1040503)) (node (node (lf 118207768879251) (lf 125356405981236) (lf 118207768879251) (lf 118207768879251)) (lf 8254890043) (lf 6376087579) (lf 3383707)) (node (lf 122606218076303) (lf 125908377215173) (lf 1585318752055590944) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (lf 828759099802173604) (lf 1695823) (lf 62129856946257)) (node (node (lf 1812111379) (lf 125354929586206) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 12544200348022960848916) (lf 16980599003)) (node (node (lf 101715631349909) (lf 16107044931) (lf 101715631349909) (lf 101715631349909)) (lf 68723570860085) (lf 68725718605909) (lf 3162395)) (node (lf 270365) (lf 118211393167559) (lf 130307497435301) (lf 3260747))) (node (node (node (lf 110511187370119) (lf 13087408144) (lf 110511187370119) (lf 110511187370119)) (lf 1532067) (lf 13893165199) (lf 1153054011731837104)) (node (node (lf 46731190509573) (lf 14227767331) (lf 46731190509573) (lf 46731190509573)) (lf 12550824083) (lf 52232641372183) (lf 141304224653501)) (node (node (lf 10404224882845128286226) (lf 15772319828) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100905971869) (lf 121510330736797) (lf 3457321)) (node (lf 29140078370853) (lf 57729796874309) (lf 62129453998121) (lf 3539287))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (lf 55528894341157) (lf 12101532530700077006856) (lf 876643)) (node (node (lf 92919001325701) (lf 131951059927056) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 1712209) (lf 1007733)) (node (node (lf 86321931657363) (lf 15302156388) (lf 86321931657363) (lf 86321931657363)) (lf 33538661720085) (lf 12618104422856248573974) (lf 1139548160517701820)) (node (node (lf 120407194837147) (lf 14362173526) (lf 120407194837147) (lf 120407194837147)) (lf 175925887369248) (lf 1135028616763637916) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 110016824881924623630434348)) (node (node (lf 112711552966797) (lf 1925272) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 132505178579145) (lf 1859795)) (node (node (lf 7822230218758660702340) (lf 117659019165736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 170427658059798) (lf 119311441764505) (lf 3260675)) (node (node (lf 8117414157133615939724) (lf 16107159664) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 55530505183301) (lf 122610177982670) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3539315) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331929636) (lf 14027432133) (lf 69826572574799)) (node (node (lf 114909770817679) (lf 131951865233436) (lf 114909770817679) (lf 114909770817679)) (lf 3288719401) (lf 14295916691) (lf 17181638840)) (node (node (lf 118208171532423) (lf 12080627764) (lf 118208171532423) (lf 118208171532423)) (lf 16845873339) (lf 14832853147) (lf 3293453)) (node (lf 8191075032088930599054) (lf 125907840311429) (lf 1876195) (lf 3227975))) (node (node (node (lf 40133315338247) (lf 3441023) (lf 40133315338247) (lf 40133315338247)) (lf 385069) (lf 7449731143) (lf 111225344864161882050265136)) (node (node (lf 12013707411) (lf 10604232734) (lf 12013707411) (lf 12013707411)) (lf 132503030800529) (lf 121510330785989) (lf 68727732019261)) (node (node (lf 119309428072601) (lf 1597566) (lf 119309428072601) (lf 119309428072601)) (lf 4094009373) (lf 8389369933) (lf 3178789)) (node (lf 88521223381137) (lf 14430101703) (lf 16040878279) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (lf 88255274378863047984037892) (lf 114912455614601) (lf 1925347)) (node (node (lf 110511187435657) (lf 10604445726) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 5436465169) (lf 974931)) (node (node (lf 117108525670547) (lf 1925283) (lf 117108525670547) (lf 117108525670547)) (lf 11363716796102272647188) (lf 122610110881991) (lf 1720444884832141422)) (node (node (lf 1286173) (lf 14362329174) (lf 1286173) (lf 1286173)) (lf 21475229728) (lf 6376087583) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (lf 10846892702916925472774) (lf 1695939) (lf 132507057823917)) (node (node (lf 9961593105864873598982) (lf 86871887822876) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702695) (lf 1080978823360118984) (lf 8389566565)) (node (node (lf 5838659603) (lf 138549740404776) (lf 5838659603) (lf 5838659603)) (lf 170432221462550) (lf 14564368585) (lf 3350935)) (node (lf 10551960966121102983190) (lf 55531042086981) (lf 6376104017) (lf 3309885))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 14832738501) (lf 13503584176538449985582)) (node (node (lf 7674566190327676371080) (lf 10940039198) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 8043744303020015894674) (lf 2056315)) (node (node (lf 84122774184073) (lf 14228676692) (lf 84122774184073) (lf 84122774184073)) (lf 12550824091) (lf 14698569883) (lf 3391763)) (node (lf 8191210140077751713934) (lf 8412670170696942895236) (lf 57731139018789) (lf 3424585))) (node (node (node (lf 40134926016521) (lf 10201726992) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 141303419363565)) (node (node (lf 14161240211) (lf 12080930868) (lf 14161240211) (lf 14161240211)) (lf 434227) (lf 121510330671253) (lf 14020088513050675216444)) (node (node (lf 7969822190145161576596) (lf 13422649416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570810909) (lf 51132995575837) (lf 3211559)) (node (lf 417827) (lf 7896134315035445444742) (lf 15973761190) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 972891882211819716) (lf 62129722662989)) (node (node (lf 7379454313395251101828) (lf 12080840756) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 7583965257) (lf 1007667)) (node (node (lf 117108525703317) (lf 16912769148) (lf 117108525703317) (lf 117108525703317)) (lf 103915996995749) (lf 122609976533143) (lf 17249050865)) (node (node (lf 103914386186381) (lf 138553766936676) (lf 103914386186381) (lf 103914386186381)) (lf 680003) (lf 8523604047) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (lf 11745419399) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 1080978823225868432) (lf 7852564533)) (node (node (lf 5838659591) (lf 109963242962996) (lf 5838659591) (lf 5838659591)) (lf 12416622745) (lf 977398781112287384) (lf 3482023)) (node (lf 87421577519247) (lf 117111747322053) (lf 193520355475536) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 101716168335497) (lf 14832738445) (lf 16040714415)) (node (node (lf 7674638256168252833928) (lf 109961766567966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 46734814781461) (lf 8523833435)) (node (node (lf 101715094462601) (lf 15302418532) (lf 101715094462601) (lf 101715094462601)) (lf 4094124085) (lf 6241869909) (lf 3277079)) (node (lf 2214846481) (lf 47833655336967) (lf 107598678058756990325784612) (lf 3162443))) (node (node (node (lf 92918464454791) (lf 10939924496) (lf 92918464454791) (lf 92918464454791)) (lf 1433763) (lf 14027448463) (lf 141303419363505)) (node (node (lf 46731190509587) (lf 1597603) (lf 46731190509587) (lf 46731190509587)) (lf 417811) (lf 990909030104334484) (lf 141304224768221)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 121510733455517) (lf 3375401)) (node (lf 1466531) (lf 57729796874311) (lf 62129454227529) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 972891882211803272) (lf 62129722466349)) (node (node (lf 86321394720901) (lf 14228324436) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 101553901283135817486237712) (lf 111830139851395718072385586)) (node (node (lf 99516339626117) (lf 11274838056) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163571348) (lf 999917878962077846) (lf 3195139)) (node (node (lf 121508719730829) (lf 16912449643) (lf 121508719730829) (lf 121508719730829)) (lf 1728707) (lf 69825364418639) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (lf 26940786663433) (lf 7315529805) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 116558702215196) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 5704933395) (lf 974935)) (node (node (lf 87421443301511) (lf 12080472116) (lf 87421443301511) (lf 87421443301511)) (lf 11585104750433446281242) (lf 104576584825608357357961242) (lf 3178761)) (node (lf 105014031999119) (lf 117111478853765) (lf 193520355377184) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 5436465223) (lf 62129856946225)) (node (node (lf 1812127763) (lf 10604077086) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 12544308438262509879316) (lf 16980598971)) (node (node (lf 119307817394325) (lf 16107724912) (lf 119307817394325) (lf 119307817394325)) (lf 68723570860061) (lf 51133398294557) (lf 3277083)) (node (lf 270353) (lf 13893181639) (lf 129757741859012) (lf 3293515))) (node (node (node (lf 110512261111943) (lf 109960827043856) (lf 110512261111943) (lf 110512261111943)) (lf 1053944579064430754) (lf 16040845519) (lf 1085498367919390896)) (node (node (lf 46732801187861) (lf 14228414548) (lf 46732801187861) (lf 46732801187861)) (lf 837768498751226002) (lf 12618104422856248672326) (lf 141304224522429)) (node (node (lf 10404369013426501156891) (lf 131955623329876) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100905906333) (lf 139103053717661) (lf 3506473)) (node (lf 55528357437477) (lf 12101532530700077023300) (lf 1621357445551784008) (lf 3490139))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357404677) (lf 114912455614661) (lf 1007723)) (node (node (lf 110511187370117) (lf 138548129792016) (lf 110511187370117) (lf 110511187370117)) (lf 7315234853) (lf 5436465225) (lf 958547)) (node (node (lf 99516071190675) (lf 876579) (lf 99516071190675) (lf 99516071190675)) (lf 11363464594523139899412) (lf 103367511432038389123694614) (lf 1153060608667254972)) (node (node (lf 120407060603027) (lf 15772336214) (lf 120407060603027) (lf 120407060603027)) (lf 21475328048) (lf 1826911) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 1695949) (lf 110016824868412175078228012)) (node (node (lf 918828891648401540) (lf 16107372656) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 114912724066449) (lf 1859763)) (node (node (lf 1237015) (lf 125355600674856) (lf 1237015) (lf 1237015)) (lf 170432221560870) (lf 14564384969) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 16912466044) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 55531042054213) (lf 122610177982622) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (lf 10920940888539839889416) (lf 14832771277) (lf 69826572574767)) (node (node (lf 114910844559503) (lf 138548935098396) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688745) (lf 14698602707) (lf 1769656)) (node (node (lf 711652314142883974) (lf 13422362691) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819325107) (lf 14967070931) (lf 3211535)) (node (lf 8191210140627843104918) (lf 125908377182341) (lf 1876069) (lf 3342663))) (node (node (node (lf 40134925950983) (lf 3473791) (lf 40134925950983) (lf 40134925950983)) (lf 368675) (lf 5302181903) (lf 13577312605488510795824)) (node (node (lf 12013723795) (lf 11274616867) (lf 12013723795) (lf 12013723795)) (lf 1080961229026328744) (lf 117112149942421) (lf 68726792364093)) (node (node (lf 119309428007049) (lf 116561655005256) (lf 119309428007049) (lf 119309428007049)) (lf 8389107757) (lf 6241755165) (lf 3227941)) (node (lf 1335331) (lf 118211393151111) (lf 15235342503) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 119311039013061) (lf 2056427)) (node (node (lf 110512261177481) (lf 1245219) (lf 110512261177481) (lf 110512261177481)) (lf 11879686285) (lf 5436448841) (lf 974899)) (node (node (lf 117110136283283) (lf 16107044899) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447603) (lf 119311441649815) (lf 1720444884832141406)) (node (node (lf 33537051025429) (lf 15301697636) (lf 33537051025429) (lf 33537051025429)) (lf 175925887369248) (lf 6376054863) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 1794255) (lf 139104396091597)) (node (node (lf 87420906365063) (lf 10469269532) (lf 87420906365063) (lf 87420906365063)) (lf 12819243183) (lf 941365585509941392) (lf 8389566549)) (node (node (lf 2080563207) (lf 11275321384) (lf 2080563207) (lf 2080563207)) (lf 1396180759026647062) (lf 119311307448473) (lf 3375365)) (node (lf 10551960966121102983182) (lf 55531042021381) (lf 6376103969) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3309947) (lf 4765048839) (lf 4765048839)) (lf 101716168335525) (lf 15906480325) (lf 16175194319)) (node (node (lf 7674638247921714299016) (lf 92369580261406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703085) (lf 1744981) (lf 8523849851)) (node (node (lf 101715094462613) (lf 14362001475) (lf 101715094462613) (lf 101715094462613)) (lf 16845856923) (lf 16846119067) (lf 3178773)) (node (lf 1318945) (lf 8412670172895966150788) (lf 59930162274341) (lf 3457353))) (node (node (node (lf 9740061023700435124228) (lf 85771570872336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433773) (lf 14027448519) (lf 132507192107217)) (node (node (lf 7748434236364146507923) (lf 548899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 990910679573217476) (lf 14020088513050138345532)) (node (node (lf 7969822186296669536392) (lf 131954818023496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 95509714816837451367415836) (lf 68725718556701) (lf 3227943)) (node (lf 811043) (lf 1646665) (lf 15168225446) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 936859236700815496) (lf 62129722662957)) (node (node (lf 1155085) (lf 1245251) (lf 1155085) (lf 1155085)) (lf 15906218149) (lf 5436416017) (lf 811091)) (node (node (lf 99516071190661) (lf 1032227) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447589) (lf 999917878962176198) (lf 17249042672)) (node (node (lf 121506572230797) (lf 15301853284) (lf 121506572230797) (lf 121506572230797)) (lf 811075) (lf 6375989279) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (lf 783718705347707014) (lf 1679437) (lf 139104127590573)) (node (node (lf 113810124955783) (lf 10469531676) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 1728595) (lf 7852433461)) (node (node (lf 10256777031044682629126) (lf 116560312827956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416524441) (lf 1794139) (lf 3514795)) (node (lf 122606218076311) (lf 125907840344261) (lf 1585318752055590944) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 101716705222821) (lf 15906480269) (lf 1080995317913600174)) (node (node (lf 1204243) (lf 116558836432926) (lf 1204243) (lf 1204243)) (lf 7583703057) (lf 51132995510293) (lf 8523833403)) (node (node (lf 119307280507017) (lf 876611) (lf 119307280507017) (lf 119307280507017)) (lf 4094124061) (lf 8389369947) (lf 3293463)) (node (lf 270367) (lf 12027628456416746422278) (lf 107598678076771388835266596) (lf 3195211))) (node (node (node (lf 110510650499207) (lf 92368640737296) (lf 110510650499207) (lf 110510650499207)) (lf 1532079) (lf 14966972615) (lf 141303419347121)) (node (node (lf 46732801122323) (lf 13422362659) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 990910679573102740) (lf 141304224768189)) (node (node (lf 32437673631771) (lf 125358553464916) (lf 32437673631771) (lf 32437673631771)) (lf 103915996946589) (lf 139103053766813) (lf 3408169)) (node (lf 1859747) (lf 44535120453641) (lf 62129454227497) (lf 3473751)))) (node (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (lf 6641602578041397330052) (lf 647245) (lf 68726792429645)) (node (node (lf 112709673787525) (lf 14362542166) (lf 112709673787525) (lf 112709673787525)) (lf 8707709976289488437388) (lf 132505178595529) (lf 2056419)) (node (node (lf 117108525670533) (lf 13087604776) (lf 117108525670533) (lf 117108525670533)) (lf 828761849185206420) (lf 999917328870719638) (lf 3219847)) (node (node (lf 6936696433977169445004) (lf 1032299) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1859779) (lf 69825364418591) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727649128487) (lf 6241755205) (lf 9298240007368015970476)) (node (node (lf 18143082831881) (lf 117658213859356) (lf 18143082831881) (lf 18143082831881)) (lf 16040452239) (lf 5839151123) (lf 17248755897)) (node (node (lf 118208171548823) (lf 15772057652) (lf 118208171548823) (lf 118208171548823)) (lf 12819341499) (lf 14967087323) (lf 3293449)) (node (lf 122606218043535) (lf 125907571875973) (lf 193520221159456) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 828755251310133384) (lf 7449747535) (lf 62129856716849)) (node (node (lf 82814444134824463330082835) (lf 15771877406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390276241) (lf 12544308434414017740820) (lf 16846119099)) (node (node (lf 101715094446217) (lf 16912449603) (lf 101715094446217) (lf 101715094446217)) (lf 4094074925) (lf 6241820749) (lf 3326235)) (node (lf 88521357631641) (lf 14430052551) (lf 129757741858980) (lf 3342667))) (node (node (node (lf 84122371432581) (lf 116557896908816) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 14966972559) (lf 1153054011731607728)) (node (node (lf 46732801122309) (lf 14362001443) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 12617996332616565440534) (lf 1153060609606910172)) (node (node (lf 10404369013426366930962) (lf 138552693194836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1135011022429913260) (lf 139103053652125) (lf 3522857)) (node (lf 29139809902597) (lf 12101424440460528091144) (lf 1621357445551554600) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2236cc6070db1 0x1fc00d49a983a2 0x212440449ab80e6 0x4741098322935b) (w 0x26c6367870e935f 0x12e428049b38d76 0xa4c14a819e936b 0x1ba434984d8936f)) (q (w 0x1cd442b87eb1373 0x176440d881d0e66 0x26ee30983a70bea 0x26f634686930e1d) (w 0x26fe03d80870035 0x20d44e0c8551031 0x141434684fe9387 0x141643087f089ff))) (q (q (w 0x21843cd49c58f92 0x27262cc89b2938f 0x201c4e5c85510a5 0x16e44e7c6e9139b) (w 0x69a4e8c61f0aca 0xc9a4e9c451089a 0x1e14106826d0452 0x1c8438d87230eca)) (q (w 0x275635d80070e32 0xca24ebc6a70bd9 0x1e8c4ecc70f0d2a 0x1fe4399873710ca) (w 0x1a6c28049db8fea 0x43400d49dd8d1e 0x277e27784f10076 0x278637f86a109e1)))) (q (q (q (w 0x4cc4f1c2ed0651 0x279e17d838293cb 0x6a4f4c4b909b9 0x217a4f5c107022e) (w 0x27be42889ed90c2 0x42c0cf49f18e1e 0x4f400d49f38302 0x27de04e89f58272)) (q (w 0x12e435e81330a05 0x167c4ed850093f3 0x27ee35d84b90266 0x20d24fec3bd09e5) (w 0x198437489ff9396 0x280e19986c69403 0x281649a852d126d 0x281e298853312cd))) (q (q (w 0x281c44d852d1139 0x282e43087e49413 0x21543d94a0d8fe2 0x284642687d6941f) (w 0x217c509c8611009 0x1a7250bc5bd142b 0x1e4a420c73b1082 0x271c3c74a199092)) (q (w 0x287634b85d49437 0x201c50fc8550fcd 0x288e50987f09443 0x288c27e4a258b6e) (w 0x28a639d878e944f 0x2032515c3df0bdd 0x28be3dc8a2d901e 0x28ce1c58a318b7a))))) (q (q (q (q (w 0xe1451aca0f0f21 0x28de1ef851a870b 0x1c2a51cc8490fd1 0x178251dc4fd0d26) (w 0xed42774a3d842a 0xcd419b891a947f 0x290e11980609483 0x1ec2522c8610f61)) (q (w 0xe341938a47938e 0x292e0ef81c29493 0x293645a811b1179 0x24d2527c751026d) (w 0xed427b4a518a66 0x29560ef81c494a7 0xc1a52bc4570e09 0x2184419430785da))) (q (q (w 0x296e314870694b3 0xe32394c7290ead 0x46c4c04757948e 0x46c4be4a5d928a) (w 0x20142de4a5f9282 0x1e2440187dc94c3 0xc72531c26d084a 0x43c00d4a6585f2)) (q (w 0x119c2358a3a94cf 0x136c34384e088cf 0x28ee1a9870289b7 0x1e2e136872d0f15) (w 0x1752534c9bd09f9 0xdec3814a6b8d32 0x29be0ef816a94db 0x24da3a9c8470ea5)))) (q (q (q (w 0x29365268113022a 0x10d2538c57d09e1 0x233a539c5750af6 0x28bc1c64a7583be) (w 0x106a53cc5bd14ef 0x1d6253dc419088a 0x21543c847598e5a 0x15fc317870694fb)) (q (w 0x2a0619b892094ff 0x2a0e3f6880f0f2d 0x2a1e26f8a85861a 0x25a2544c6b705da) (w 0x1faa545c5330a56 0x137c546c81d1076 0x28842df4a8f8baa 0x2a4e1f0851a9523))) (q (q (w 0x217a54ac6131141 0x2a442704a97948a 0x2a6e40787ec9533 0x1b0a54ec6b7150d) (w 0x7cc12f4a9f8666 0x18443834aa183e2 0x2a9619b892e9547 0x1542553c6d50e1d)) (q (w 0x154c3814aa98db6 0x2ab62bb84349557 0x9b2557c69b09bd 0x296442f47898f12) (w 0x2ac6119826094b3 0x2ace29f844d0869 0x2ad626581870aa1 0x6a55bc9bd0a01)))))) (q (q (q (q (q (w 0x6a55cc1410276 0x50409d88cd11a6 0x27d446c48cd827e 0x234e466890112a2) (w 0x253447e89f511ad 0xf941ee896893eb 0x2af652383889577 0x277a50cca1910ad)) (q (w 0x212442b49df94e6 0x286650c86ec94e7 0xc1a533c12314cd 0xe1610082d3070a) (w 0x1e4439887b30711 0xbb4560c30b157f 0xc41904ac38d6a 0x15e42238381083a))) (q (q (w 0x10d400d83b509ee 0x2b1635484c3098a 0x10d417c85430d55 0x13c41de83b50036) (w 0x299e5338ac509e6 0x15ec1da811f09ed 0x130c26284350036 0x15ec5294ac593be)) (q (w 0x2b1e261843514a7 0xed420e844709ed 0x130c2628435137e 0x190433e8716937f) (w 0x101c21a85731593 0x13cc27883b50776 0x6a203c39b137e 0x101c4dfc1190212)))) (q (q (q (w 0xd8456144078736 0x178445f898303b6 0x24e401d80390222 0xc2a561c0f1066a) (w 0xd844d48acb946a 0x4140e188bf11b2 0x56c561801b01c6 0x24e417680f1029e)) (q (w 0x8dc15a82b7066a 0x5aa0adc1f3066e 0x22044698ac3811a 0x2b360e781dd03ae) (w 0x262435d82d31491 0x260a524c715131a 0x7e410086110bbe 0x1e4442983090de6))) (q (q (w 0xd8c1c487b30e62 0xbb4524898b0ac2 0x2740654acf8d6e 0x1bb4367898c95a3) (w 0x2b56031817295a7 0x236406981550395 0x73c0ee81d71102 0xf0c2a1858495af)) (q (w 0x2b6627984f113be 0x4ec55c82fd0d56 0x2acc2784adb829e 0x26fe4df8ab389e6) (w 0x9e413b85490dc1 0x1b3c35d89f095bb 0x27be4f786ea93e3 0x1aaa4d5c1811355))))) (q (q (q (q (w 0x9e456e8ab30626 0x26a452383249567 0x2b864e3885095bf 0x1b3c35686ed064a) (w 0x13cc1e388ab1142 0x22340a1801b0246 0xda42b4812715be 0x277c559888b0a32)) (q (w 0xce4454889d0982 0x26fc28c4ab384f2 0x2b8419349bf8982 0x2b7e36786bb0dda) (w 0x2b8644e8335126d 0x13040a78ad91571 0xbf437a86aa9573 0x26fc0a7813b09e2))) (q (q (w 0x161c3874ad98982 0x49c34a851915c7 0x1e6c42f832d064e 0x1aec1c687b10e76) (w 0x2b9e44581db15cb 0x6a574c7b10711 0xc9a575c111020a 0x228255ec6bb157a)) (q (w 0x2bb630886130bbe 0xd841768abd1155 0x283c4294aef83b6 0x1baa578c389141f) (w 0x2b7a579c3270d16 0x21543bb4af586c6 0xc241228af78f22 0x2be610082d30bee)))) (q (q (q (w 0x18fa57dc11102e5 0x152c2d24afd889e 0x72c0e1847715ff 0x7cc1ee84069603) (w 0xe3a203c5e900be 0xeec2f04acb9596 0x2c1636f86aa9607 0x299c4ef8121158d)) (q (w 0xccc11b826f04ee 0x15a450c830894cf 0x2af250cc6b106da 0x2bba563c36103b6) (w 0x299a577c895044e 0x299e29686c703e6 0x2bba583cadf1155 0x14b4562888b14ce))) (q (q (w 0x17c0f9839b07ba 0x2232533c8a50bce 0xbb41854ac5839a 0xec070801a9613) (w 0x152427784f10a32 0x2232585c4c10a86 0x2c3609381cf0396 0x2c1e1768363160d)) (q (w 0x91433581f915d9 0x2c3e24a82d30bf6 0x20aa588c1d71119 0x284632584251422) (w 0xe6c1f684c113bd 0x1b1a4efc05f03e6 0x1fe45344b138672 0x1e8c399873710ca))))))) (q (q (q (q (q (q (w 0x1af42c883270f3e 0x2c56069886c94d3 0x227c1768a691155 0x2bbc44589df07ca) (w 0x229411383d1112a 0x20e45874aef94ce 0x1edc39987350ef2 0x13045734b178f6a)) (q (w 0x89c1cd83ed13be 0x1fd24efc8a500be 0x2c664328ae79092 0x1a5434d870f09fa) (w 0x29a635d859114d2 0xbac3558b0b0dc1 0xb4c45387151566 0x227c1f284c113be))) (q (q (w 0x8dc13b88ab14d2 0x1b0457783331126 0x7cc1e8839b0d8e 0x22942f3805f044e) (w 0xe324efca67099e 0x21243e64a6783ae 0x100c577c8091567 0x1b458dc5bd1617)) (q (w 0x21243cf4b1d83ba 0x1c3c1938b1f90ca 0x2c8e036886c9643 0x1e14592c8470e41) (w 0x177454a4b27800e 0x2ca62ee88a0952b 0x17742f082970c7d 0xa4414b82629657)))) (q (q (q (w 0x1b843554b2d8c7e 0x2cc61bc827c965f 0x89c599c3d114d1 0x2cde4248778966b) (w 0x7e43358245106e 0x2ce62ee85e10c22 0x227a598c3731661 0x277e4ef8523166a)) (q (w 0x10940038b250fb1 0x3bc1a786e0964b 0x16d259dc2f90d56 0x214c37649cf939e) (w 0x27343764b3d8e62 0x1e6a5a0c5bf167f 0xcbc2de8a139426 0xc225a1c1d70b26))) (q (q (w 0x211c3ec4b4585da 0x2d2634885d2968f 0x13f24efc9df1155 0x2d3635c8b4b8b22) (w 0xe841d386111651 0x1f9c42a87ca9653 0x22aa5a8c3fd169f 0x2d4e11383d114d2)) (q (w 0x2d5639d879b064d 0x2d5e0c285770aa1 0x76c0eb888b111a 0x6144464b598db6) (w 0x158c2cc85511116 0x2d6e2df85bd0aa6 0x2d6c5aacb551009 0x1aac17586bb16b2))))) (q (q (q (q (w 0xe6c21a84c70db6 0x227445285e7044e 0x2d4c44f83e513be 0x1c5445384951156) (w 0x2d6e35d832696b3 0x19aa5aec2eb044e 0x17ec16983fd1652 0x1cec3cd8b5c9653)) (q (w 0x18d42ee4b5d900a 0xe841d388a116bf 0x3340e7838c96c3 0x18c036886d013e) (w 0x1cdc3da877d0492 0xff43e687d10e66 0x177a04fc5fb05a6 0x17d44508b638c6a))) (q (q (w 0x1e6c39d87c907fa 0x1aec176832716cb 0x224c199824f112a 0x142400d86c7013e) (w 0x7cc1e8839b0992 0x27e2f3805f044e 0x49c1768b650655 0xccc1278519112a)) (q (w 0x229c11383d10d7e 0x93e45586bb0e2a 0x9f417d86dd0d55 0x177c1e282110036) (w 0xc9a5b2c6350bba 0x89c0fc85d50d32 0xbb41934b678d76 0x22541bd832296d3)))) (q (q (q (w 0x158c4458b6716d2 0x206426f84d901e2 0x1cec398879b0fce 0x17d41fe87c90f96) (w 0x93c5b288a10d66 0xf441cd82310d76 0x229402f822703e6 0x12544558b53113e)) (q (w 0x22745b08715114e 0x2c52127c5e713be 0xab40e781dd00c6 0x7cc11b838d0492) (w 0x1df458ac893044e 0x1f4439987370f6a 0x17ec16983fd0f9a 0x2d8404f824f1126))) (q (q (w 0x179c02f83d116b2 0x2d4c44f89df113a 0x1c5445384951156 0x16f42cc888c813f) (w 0x2da2127c1cf03c2 0x2d9644a8b598d76 0x222c12781a906f6 0x137c26c80f10ac6)) (q (w 0x1ccc3cd87e71012 0x1f2c3e6873b0e62 0x1acc2fa83fd0f92 0x112c5b085dd1142) (w 0x12b422284470892 0x89c1e8809f0966 0xfbc4ef889d0bce 0x22ac5a9889f07ca)))))) (q (q (q (q (q (w 0x27e38a88a7092a 0x93e1ba837d04f9 0x3c42b1888b0352 0x1cc43f384df09b2) (w 0x1acc2fa83fd0f96 0x3145b085dd1142 0x111422384490896 0x12541f788a5095a)) (q (w 0x15fc55640c5914e 0x18ec01d8458955b 0x38c21a827d0036 0x6a40d281850306) (w 0x2ad25b3caad049e 0x27421a801b0db6 0x2dae5568b670146 0x131c36d8b5d0d55))) (q (q (w 0x8542ef4b5d8bce 0x228444a88930c6a 0xff435b86b30bf6 0x2d7421a8b6109b2) (w 0x1cc439987e70f9a 0x76c2df88071012 0x179c1e8839b0ac6 0x229c24a83e5114a)) (q (w 0x222c0f08b6a96bb 0x2ec05e80c516ba 0xf441cd809f056e 0x22942f3805f03e6) (w 0x227c1f289df113a 0x27e455871516a6 0x9f400d8039053d 0x6a40d286dd01c6)))) (q (q (q (w 0x112422580c70e0a 0x2f41278b6b095a 0x2ab40f982b70176 0x31610085d4817b) (w 0x1cc416f88191126 0x4743e5829f112a 0x9f400d83fd0072 0x228436e80e30bea)) (q (w 0x177438281a9034a 0x1114224844b16c2 0xfbc1e884b3095a 0x93c1cd8aad114e) (w 0x285438740c7914a 0xa7e2cc85bd01c7 0x2dac4468b5d83ae 0x293c1974b6b914a))) (q (q (w 0x194003871d0e3e 0x1e6c3a580c300d2 0x2014405873b0e6a 0x30e44b888f044e) (w 0x72c0e283490705 0x2dbe197812716db 0x1960348065000d 0x2dbc5b8c9c70f91)) (q (w 0x1c8c390806507fe 0x13442ca84250fb2 0x30c2df85bd0abe 0xa7c4468b67012e) (w 0x2dac43682d703ba 0x89c0f983d1018e 0x225c451888f0bce 0x1a1c45384951156))))) (q (q (q (q (w 0x1a6c34b86930d1a 0xf9405e84bd0976 0x17c45283ef113e 0x2d8425640978736) (w 0x1ec43e48b1507fa 0xc9c3cd873b0eea 0x8c444985fb05a6 0xf441cd80bd012e)) (q (w 0x22942f3805f044e 0x125444f83e507de 0x25e34d868d114e 0x19405ec72d0e55) (w 0x165421283ff0fbe 0x16fc2de855f09a2 0x12f425d87c9100a 0x30e17c80ee80cb))) (q (q (w 0x1cec3cd8227064d 0x22340f0886d00ca 0xf4404b81cf053e 0x2d4c44b88a3111e) (w 0x1c5445384951156 0x27c34d86930d1a 0x2282032c9df113a 0x25e1d083a7147a)) (q (w 0x158c0ed8b550b7d 0x1a3434d80651116 0x1c544538495013e 0x1964ef889d044e) (w 0x1784148867715f9 0xccc10a85df04c6 0xa7e5838894813f 0x1abc4528227013e)))) (q (q (q (w 0x134644e88a90ac2 0x3c443681dd1531 0x1b7c21a8b3b0952 0x934107867d04fa) (w 0x158435788a503e6 0x93617c86ab1152 0xbdc35583450635 0x19de13182e104fa)) (q (w 0x3c439987e909c1 0x1b7c3748b3b10ae 0xbe412686ab0c22 0x84c107801b04fa) (w 0x1b1c284850f0cee 0x22ac44a86cf0666 0x22842fa88a7160e 0x89c0f9839b09a2))) (q (q (w 0x158435788a500be 0xa7a126c89d1152 0x3c437683530646 0x214c26c84db0d26) (w 0xffc3e587310fce 0x934031825504a2 0x1584357822707a2 0xa7a126c89d1152)) (q (w 0x1abc113824d012e 0x93644e88a90ac2 0x1f9c26c869b064d 0x1f2c39d87310f36) (w 0x1aec04b83fd0f92 0xf4458388ab112a 0x22a42b086af044e 0x1a5c2e8429f913a)))))))) (q (q (q (q (q (q (q (w 0x1cc43f3881909b2 0x936126829e87ff 0xa9408083690715 0x20ac09b864b0002) (w 0x1c6c38f874f0ea2 0x109419787d50fae 0x162c2d8869b097a 0x26c438684d909b6)) (q (w 0x217c3d987e91392 0x1cec39887330f36 0x1ba4428885310ae 0x1b3c35d80970c22) (w 0xb9445588950cfa 0x125c453886d160e 0x12142478487092a 0x17a41138231049a))) (q (q (w 0xf9444b88a30bce 0x22a42b086af113e 0x8da04bc9df113a 0xa7e02f824d83e6) (w 0xe2e0328b53012e 0xcb42df89c91619 0x1aec3ce880710c6 0x2194325870c89a3)) (q (w 0xc9c2ca879f0e66 0x402270c6bb1642 0xbd426c84dd0752 0x1d3c41584e10d36) (w 0x1e043c1871b0e3e 0xa241ac836904da 0x1f9c42986e90dda 0x19de36785610d5e)))) (q (q (q (w 0x123c243858b1421 0x218c26889b10e1a 0x2c1c35d86770e62 0xe2c15082b7056a) (w 0x89c32c88ab0d9e 0x1abc44b88a3111e 0x277c44e88a90ac2 0xbc0d4438b80ca)) (q (w 0x32c068801b088e 0x21b444680a313e6 0x7740eb88951116 0xd4c1b18369039e) (w 0x16d2395c387071a 0x1e06434872d945a 0x196032838b0e2d 0xe2e3e588351651))) (q (q (w 0x2a5240cc50510a1 0x203c3fc4a3d8c22 0x13f257ec7a3152b 0x42c5324b078d7a) (w 0x2c564d7801b161b 0x17dc59dc2010489 0x2d9e2a686aa96ab 0x226c1ef8b53113d)) (q (w 0x26c2032c06516a7 0x13f43fa873310ca 0x8da3fac4b90d72 0x1214308867d055a) (w 0x201442885b50dd2 0x1b3c5714b6b83e6 0x2dac39d885f0d76 0x227c1ef889b012e))))) (q (q (q (q (w 0x1b3c35785610fea 0xf4438a88ab1152 0x277c44e85e900be 0x2d9204bc0650b0e) (w 0x22ac59488930666 0x1e6c3e688390d8e 0x202c39d87330e6a 0x16d428688051012)) (q (w 0xe6c1f7849507da 0x179c02f822707a2 0x11dc2c389df113a 0x2d4c04b88a700ca) (w 0x2b8e2f088a08e6b 0x1a143448b211155 0x6a2594c5870d06 0x604051801b023a))) (q (q (w 0x22342d081c3086a 0x2b9443681cf03ae 0xad42fd82d3163a 0xccc11b8893056e) (w 0xf441cd889506f6 0x229402f822703e6 0x145428684770b0e 0x2b9644d84950a22)) (q (w 0x3542d080a30869 0x75c063886d111a 0x20142de81cf03ba 0x9543cd86910e76) (w 0x2da4590823104a6 0xe6c35d82ed0672 0x179c02f822703e6 0x125423b8587114a)))) (q (q (q (w 0xbfc45383df1136 0xf7c28686c715ca 0x222c2a98097114e 0x158445488ab0ac6) (w 0x89c0328b290e6a 0x227a032c9df113a 0x89c45580651666 0x25e36d86aa80cb)) (q (w 0x1adc2b180fd09b9 0x10d431d827c818f 0x1c1c38186db0dba 0xf2231dcaad049e) (w 0x2bb458b803d0e56 0x19ec45382d3147a 0x229a395c89b0c22 0x134458784850cfe))) (q (q (w 0x214c3988777106a 0x1584367872b0dd2 0x134644d889d0d5e 0x1c0c2cc85451589) (w 0x1aac175830f1642 0x1382187c6bb0db6 0x1c7c1c6882b05a6 0x1ec40e587d7039e)) (q (w 0x165439d888d084a 0x2c843cd858b0b32 0x1aec44b88a3064e 0x20ac169864a89c3) (w 0x1f5c0e7871f071a 0x165444684250396 0x1c3c386858b0b32 0x1cec398885f0f66)))))) (q (q (q (q (q (w 0x1a6c26c87e50fce 0x10d421b8b6109c2 0x225c45188a5061e 0xe9c571471f8d76) (w 0x1cec3f284d90742 0xc9c355879b0622 0x1c7c34986950d9a 0x27041c5471f8d76)) (q (w 0x229c2fa84950ba2 0x2d8431a862f1142 0x184427084350d32 0x29b438386cd0db6) (w 0x158c2af888b06f6 0xf441cd871f0aa6 0x10dc21a438b914a 0x1a14344830f09c2))) (q (q (w 0xab426888a90716 0x8dc15082b7056a 0xe6c44a83331126 0x17a402f822703e6) (w 0x277c44e88a50bce 0x14241ef889b07ca 0x227c360850d0a1e 0xc3e03286c3166a)) (q (w 0xd84454863b1115 0x2b7a1c5c8a506c6 0x222c31d88a90ac2 0x8c41c58abd03b6) (w 0x229411381f30672 0xe2e17686b705fe 0x2c82268c6cf0dd9 0x138636786bb0b32)))) (q (q (q (w 0xe2a284c4950b79 0x2cd444f83e50736 0x22ac18780650d86 0x16fa032c9df113a) (w 0x17e42ea430f939a 0x2144376438b8402 0x18ee51783888a1b 0x289c2dc471f8b72)) (q (w 0x1ccc42b86e88e57 0xc2a39ac4dd0fd2 0x2c1a4e6c2ed06c6 0x2bc437649df8972) (w 0x28f659f85b8944f 0x2ab633f82910cf1 0x1b02571ca230b71 0x1af44f24ae58a46))) (q (q (w 0x19e4556864093cb 0xab41298236955b 0x2c1e1b18abc95db 0x1cdc3be82d30491) (w 0x17ec24a84030fa2 0x2c5e57e832a961f 0x186c37544ff89fe 0x1f4640787d0963b)) (q (w 0x126c2de477d8efa 0x2cce1d384d89653 0x13725a9ca3910ad 0x215c3f686ed0d26) (w 0x1e4c3cb87330e6e 0x1c8c39080068e6f 0x1c8e35787368e43 0x1a6c39987e909b9))))) (q (q (q (q (w 0x1c8c376830b10ae 0x28345a547338d5e 0x1cde25c86b909ba 0x26e23c9c5350d81) (w 0x16443fa4b4b8742 0x25ac309896e8feb 0x161c25b851896c3 0x2c162638b0496cb)) (q (w 0x24ea5b5c03d043d 0x1de25b7c935074e 0x1ce43bf4779935a 0x1e9639c87a48eff) (w 0x6a4d6c7b30719 0x8c413e4b7385f2 0x25bc1c5892a96eb 0x12542fd840296ef))) (q (q (w 0x1e6639c879896f3 0xf22593cb2704d9 0x177c2f08033089e 0x8da5bdc215013e) (w 0x2bbc2df4b7d84ee 0x1c8e391830a96ff 0x1e141364b818d5e 0x2e0e5a984dc8f0b)) (q (w 0x264a5c2c6910ba1 0x1f642124b878bf2 0xddc1b8827c8fb3 0xc741098b729713) (w 0x1a4c3764b738646 0x1f9c4298b8b89b2 0x20ec41c4b8d8e62 0x19ac5c7c80b1073)))) (q (q (q (w 0x2bbc1fe4b918b7e 0x12541d385f50b7e 0xe9c2fa83fc9727 0x269c38a89a4972b) (w 0x2e660c28550972f 0x1f2a5cdc5631531 0xb4c5aa4b9d9382 0x25bc49a896b173f)) (q (w 0x27043bb4ba19242 0x19ac39c883e9747 0x2e9624d87398f76 0x2d6a5d3c2930639) (w 0x1cee402873b0f36 0x1f3a5d4c5631725 0x3ac17e47cf9076 0x2eae5a784de81d7))) (q (q (w 0x21f25d6c6950e1d 0x6a25d7c4950936 0x18dc2ef4bb1813a 0x2ed61d084de9767) (w 0x1a5dbc55f09b1 0x2c5238cc71b0e32 0x1f9c26e471b8666 0x1ecc1c74b158e62)) (q (w 0x1cc63f387311773 0x1dea5ddc5050f1d 0x2c5c2814bbd9076 0x214c3578ad2977f) (w 0x24e4534894495a7 0x2f0e11383d11783 0x2d325e2ca691191 0x2bb2571c59115c6))))))) (q (q (q (q (q (q (w 0x12e45a64aed83e6 0xd8439880c6978f 0xcb434783248e63 0xcb606388c8864b) (w 0x1fc25e4c52d07d9 0x29a44c04a45948a 0x2f3626085189797 0x26225e7c4850839)) (q (w 0x2cc45b94bd1892a 0x2f4e0f982310666 0x13c422685730869 0xfb429184c109e6) (w 0x14b43634bd58736 0x2f661e385e097af 0xbe400d821d1591 0x2b26361831d0646))) (q (q (w 0x7cc1188b890e35 0x2f6e3d8838c8e37 0x91a5eec3630dd5 0x68a5efc2010bf2) (w 0x1a543764be18302 0x1d6e425875a97c7 0x2aee1f28bd11575 0x2f4623b85490b49)) (q (w 0x19f437082730c81 0x16444974be58c1e 0x6040774be7924a 0x1b045728bc897d3) (w 0xf9456c4bc98736 0x9dc4a28a691272 0xcdc4a1893f046e 0x14c436386c1066a)))) (q (q (q (w 0xe6c1e881f3044e 0x2fae03285e700be 0x32c06980a30959 0x28bc2df4bed83ca) (w 0x158c5f8c38d17df 0x2fb445a8bf383b6 0x2c3c031806d10f2 0xf7c1f28935092a)) (q (w 0x25141698a691272 0x8dc38a82b71282 0x29045708aed1286 0x7cc1138335066e) (w 0x2fac032805f07a2 0x1b1c2958bc297eb 0x2d0a5e1c06517ea 0x239418f813305d6))) (q (q (w 0x7940f180a9006a 0x1b444480d3019e 0x1af424a8b0f00c6 0x29a45cb8973125e) (w 0x2924175831e97ef 0x73c0f280a9006a 0x1b444080d3019e 0x24944c48b0f00c6)) (q (w 0x14cc2958bf71516 0x93413782ad0e2a 0x10c41e8822717a6 0xfb423d846f084e) (w 0x27ac36385330a56 0xe6c032805f03e6 0x221c0f280d297a7 0x2b24031806d0702))))) (q (q (q (q (w 0x9bc13b82ad161e 0x27ac1138237125a 0x76c5d44bf783e6 0x1c6c5bd88c7132a) (w 0x17c1cd83d117ee 0x25fc03285e90bce 0x29a45cb471b92e2 0x262c1e882270e36)) (q (w 0x11bc23d8bc317a6 0x14cc1f68431084e 0xe6c5fa86c70a56 0x1c6e5f5806500be) (w 0x14ac5d4c3351781 0x89c38d86c10d86 0x133238dc06507a2 0x158c39b4bc181da))) (q (q (w 0x1f245ca4bc38d6e 0x2fae2b188c697a7 0x17625fac52b0d8d 0x3325fbc80f103e) (w 0x3f45e14bf980fe 0x2fee0368b0e9787 0x249454589891102 0x2e543be8b9e97fb)) (q (w 0x300629886c697ff 0x1b1a601c1df118d 0x2f7c5d04c058a66 0xc243c888550eee) (w 0x14fc31e870506a6 0x5ac2d480630856 0xbf407580e50386 0x7cc11386ab05d6)))) (q (q (q (w 0x1e4610085c705fe 0xbb4590c6bb1641 0x2f7e24a8bfe9743 0x89c3c886cd1741) (w 0x17723c8c5870d6e 0x2dae31a8b6316d6 0x2c10f83c90bc1 0x10d436d86ab05fa)) (q (w 0x39417e4bff96d6 0x1b3403186ab02d6 0x25ac4c98ba1161e 0x144428a879117fe) (w 0xe6c1e882270b0e 0x9e413b826f05fe 0x7cc11b82b5056e 0x112c256479180be))) (q (q (w 0x1b444180d30196 0x25ac4c98b0f00c6 0x2ffc26384348897 0x39c17e4b6b96d6) (w 0x1b6c26386ab0a32 0xbb41b08af897ff 0x68c2cc88e1115a 0x1b3437a86f71742)) (q (w 0x4ec0c582fd0d56 0x89c28c814f027e 0x7cc17f8bff0d6e 0x20ec3d08b588317) (w 0x2dda37acb9f0ef6 0x2e844308691102e 0x2d641d385990f36 0x1adc37a896f11c2)))))) (q (q (q (q (q (w 0x62c28981cb0def 0x2dac22582b50f22 0x9bc13b827915b2 0x8dc15b839b05fe) (w 0xf4402f8aed03e6 0x2f7c4b9418b844e 0x89c225818b172e 0xadc38a8aed07a2)) (q (w 0x9e43608ad916d6 0x17c11b826f04ee 0xbfc29586c7066e 0x265a0c5c1f30736) (w 0x112e5cb897317be 0xbb455e83611189 0x73c37a86f703be 0x2d6416987568a27))) (q (q (w 0x112c0e785131326 0x1c541e882270316 0x9e43608ad916d6 0x17c11b826f04ee) (w 0xbfc29586c7066e 0x1dd20c5c1f30736 0x144e3cd844b90c2 0x25dc4be86f51301)) (q (w 0x2dac38a82270316 0x9dc13c86c115b2 0xcdc02f823704de 0xe6c17f852b0d8e) (w 0x2dc41fe418b83e6 0xe9c24a8b590bea 0x2a04495892f124e 0x2b645b5818b1246)))) (q (q (q (w 0x8dc137827704f2 0x1b1c36083370e2a 0x7cc113852b07ca 0x179c02f839b07a2) (w 0x62e38d82ff00ca 0x262237bca691249 0x27dc066475794d2 0x22fc4408b6d0116)) (q (w 0x75c0ed81dd11b2 0x1e4604580d28ef7 0xe3416182d71102 0x794440477b8ef6) (w 0xe341b082d7117e 0x1ec43bd81cf157a 0xbb45ac879b10c2 0x11bc23b81f3166a))) (q (q (w 0x17c1cd83ed08f6 0x1c5411383d10eae 0x19411883370d86 0x29223bdc18b0e36) (w 0x14c460086c115ae 0x2ce401b83c893ef 0x1bd44408983019e 0xbb44fb806300da)) (q (w 0x25a455d8b0f0bf6 0xf443ab82d314d2 0x11bc23b84270736 0x1c5433f46f588f6) (w 0xab415a86f50eaf 0x89c3bd82370dee 0x17a42f383d103e6 0xfb4237871b00ca))))) (q (q (q (q (w 0x1bd602f839b0316 0x2da23bdc4c514e1 0x23924fbc98d0d7a 0x140c4fc812716da) (w 0x27dc3d1880f0ff2 0x263425c86bd07a2 0x2f140ef88e49493 0x1fb43fc80c713f2)) (q (w 0x1e8c5b44a818972 0x26045248a81101e 0x89c19b82311802 0x1af438d806507a2) (w 0x4cc5a14a49931a 0x34c0f188e51503 0x2c3c031806d1112 0x292411b892f055a))) (q (q (w 0x25cc17686bd092a 0x7cc1138b97131a 0x11dc38d806507a2 0xe6c1f6847b08de) (w 0x2fec4444a4980be 0x24bc3ab80d3134a 0x2bb44b9816502ce 0x292436186c1066e)) (q (w 0xfb4237847b0dea 0xe6c1e882270316 0x62e03285e900be 0x164c09381cb11c9) (w 0x1fe44ef85030b0e 0xf444fb87a3101e 0x1bd64c684b90d7a 0x2224472849b1501)))) (q (q (q (w 0x1cc45e281e503be 0x1af425c86f5039e 0x26344c082d305da 0x1cc61e88b97125e) (w 0x73c5348acf12e9 0x22040438ad08ff3 0x76c0ee8acd117e 0x25d435b8acf02b6)) (q (w 0x1c6c2f3839b044e 0x9bc20382b707be 0xcdc11b827915da 0x1b04363805f03e6) (w 0x68a0adc0650a66 0x29a40ad49f7830a 0x179c1e886f70ff2 0x2bb413784070e62))) (q (q (w 0x8dc15b82b504f2 0x1b1c19b805f03e6 0x62c1ef85330d82 0x56e11380650e36) (w 0x4fc0e189ab02d5 0x77447188870317 0x117c32546f783ae 0x238c2cc87130b7a)) (q (w 0x1e0c426882b0316 0xb2c1aa888704da 0x1bdc1c68abd05a2 0x17c1cd81f315d6) (w 0x1aec176899d1226 0x1ec41e88a691316 0x21943cd8861100a 0x89c5ac879f1092))))))))) (q (q (q (q (q (q (q (q (w 0x1bde1768ac68317 0x7941c682d1110d 0x1bdc463818b039e 0x24b415082b7056a) (w 0x1b1c3d88337046e 0x262c3cd852b10c2 0x1c5c5348b590cb2 0x17c1e881f3044e)) (q (w 0x1bde35e8bbe8317 0x12e42b18a91018d 0x62407686aa8e63 0x1940c589a68f3f) (w 0x238a0c5c15b0e36 0x1bdc0e587f98266 0xadc15a84b908ee 0x8dc4c5897f07da))) (q (q (w 0x14c4299816502b2 0x1b0c36083370a56 0x89c0ad82ed0316 0x17c1cd83d103e6) (w 0x5c20adc71b00ca 0x1c8a0c5c08d03c6 0x1c6e358836d01fa 0x75c391cabf0611)) (q (w 0x28f24d5c6b106c6 0x2926358836d03a6 0x1aaa534c6130dd1 0xd2407586e11782) (w 0xd261cd8b01038a 0x1ac411382ed15e9 0x2aee0ad8a818ac2 0x2afe36782271741)))) (q (q (q (w 0x2d9a3cfc6e10f3d 0x153e0ef879f0a9e 0xcdc600479f81d6 0x2afe55f815a958f) (w 0x25ec4c385311799 0xe6c1f289be959b 0x2c043cf81cc937f 0xadc15a89bf11b2)) (q (w 0x300419b823704ee 0x179c02f81f30a62 0x1e7e0ad86e300ca 0xd8c0e581cf1579) (w 0x8dc17682b7056a 0x25d429586c7066e 0x1644566879f11ae 0x89c55d8abf0b0e))) (q (q (w 0x56c032805f03e6 0xbf4597479f85fe 0x1aec2c884fe9577 0x235c09f897505da) (w 0x13fe09383d1044e 0x1b3c11385911741 0x2b5c1768b06957f 0x89c1f6846f157e)) (q (w 0x2afe02f8aed0736 0x2afc1f284c115b5 0x9dc15b82b5080e 0xcdc576823704de) (w 0xe6c0f985311802 0x1b8c03285e700be 0x2afe3cf82ff02b6 0xd3e1a7834d0d55))))) (q (q (q (q (w 0x19455f8a8109fd 0x2df227fc79f02b6 0x1aac36382fd066e 0x16ac2a385330272) (w 0x11dc5e885a507da 0x17c1cd81f30a2a 0x2a0619b8c048a8f 0x237c09f823707da)) (q (w 0x151c27f82790862 0x17c1cd81f30f3e 0x9e617f80650bce 0x56c11382ed09c1) (w 0x1844579427984f2 0x21542ef879b10a6 0x1ec43d9899710c2 0x26ac1c481f90402))) (q (q (w 0xd8c17686b103ae 0x125c40685be89ff 0x101c3dc8973101e 0x1c6c1688981071e) (w 0x78c46488890ad2 0x151e1b189a103be 0x263458081270ded 0x2b74355479f87a2)) (q (w 0x70c0e580eb0a22 0xfb2288c277027e 0x12dc2038abb085e 0x2c043cf89810272) (w 0x7cc11385110dea 0xbfc2f3805f0736 0x9dc13782ed1342 0x151a203c2b5056e)))) (q (q (q (w 0x13fc4728407039e 0x8dc49782ed04de 0x89c19b8aed0d7e 0x1942f3805f03e6) (w 0x101e13c815b0dc6 0x232447281df0691 0x1bdc38d81270266 0x1b8c1e881f3044e)) (q (w 0x263425c89a105fe 0x15841a4c2ed1302 0x18c0b444ff9302 0x11dc23d84fe8a8f) (w 0x14ac29983ed085e 0x9e42038c010d8e 0x1942f3805f0736 0x2745fc427982b6))) (q (q (w 0xd0e1a1837e880f 0x14cc19b809102e5 0x203c3dc838e86ff 0xe3a27fc5bf101a) (w 0xcdc36346f585a2 0x235424a88e08f3f 0x237e19a86c6901b 0x161c0e6854f0a21)) (q (w 0x1c3c175812711a2 0x218c19383251392 0xad433b88550f3a 0x8dc13b82a1056e) (w 0x7cc11383370d76 0x24f4475893f00be 0x1c5c32c89450d9e 0x237c49a86c70dc6)))))) (q (q (q (q (q (w 0xbac27045118a56 0x4fc55c88d10d56 0x300426089bf128a 0x237c49f8511126e) (w 0x89c1ef852b07ca 0x179c02f839b03e6 0x9e40ad86e300ca 0xf441138ba88a23)) (q (w 0x153e288827900ca 0x19de1e887f51289 0x153c600893702b6 0x9e4288893900ca) (w 0x25d41138bca84f3 0x153c600851107a2 0xab4564493f80ca 0xbe400d82370432))) (q (q (w 0x7cc5b98323063a 0x12e456f898c8433 0xe8442487e909b2 0x190437985e110ae) (w 0xc5438b867d0c22 0x1abc1a986e305d6 0x26244dd89828fd3 0x16fa4d5c6af1516)) (q (w 0x5a40e781df101a 0x277c2818593024e 0x201c4d584b90d7a 0x1bb442988550fe6) (w 0xc410e86cd17ca 0x1b8c00d84cd0d56 0x158446f85331802 0x27ac18f81f90d5e)))) (q (q (q (w 0x1fd44fc88e4901b 0x26344e488d89357 0x7343f988631356 0x214c07680e910aa) (w 0x184437086f30d56 0x2c1e482210bba 0xe043f4831f101a 0x9dc15682b50462)) (q (w 0x179c1e8822704de 0xd4c23d842f1802 0x86449f86af0ac2 0x10c4213847708de) (w 0x144446f853307da 0x9e403281f313d6 0x17c2f486e30a9e 0x1e423f4c15b0736))) (q (q (w 0x22040f1823705ca 0x16fc2cc849711b2 0x21540ed88070b72 0x26345458ad3117e) (w 0x1e462b088df03e6 0x125c5b681e31111 0x201c28185bf024e 0x23943f388550fe6)) (q (w 0x1cac1d3859309b2 0x23240ed86bd132e 0x1e4425c87f512e6 0x1abc2b088df0a66) (w 0x2e2411b8b7b0e2e 0x8641a9893f0fd2 0x109c23b846f08f6 0x237c29983ed0862))))) (q (q (q (q (w 0x153c600827913d6 0xe6c1e881f30a22 0x1942f485e700be 0x1b0a10cc15b0dc6) (w 0x7cc11b8279866e 0x8de10c806500be 0x10c63858a590cc5 0x26c2288c647058e)) (q (w 0x1b022a7c6b90b22 0x14ac360472b8a62 0x26043958b3512ea 0x1fd45fe47918e56) (w 0x14ac0b2816701a6 0xfb4237867f0d86 0xe6c1e8852b0a66 0x1e4415b82270d82))) (q (q (w 0x8dc156823100be 0x56c2f480650432 0xcd41a489448bd3 0xfb421784770d86) (w 0x17a4360852b0a66 0xadc39587910ac2 0x1940ad8219046e 0x1962f3805f0736)) (q (w 0x56e1c68a470649 0x8662f0844f0bbd 0x136211bc3a109ed 0xd261d386f316a6) (w 0x9122f3c0870839 0x130427945e98efe 0x1c6e2b7871a8f23 0x205a3f3c5350d8d)))) (q (q (q (w 0x1e6e3cd87e990c2 0x174a406c1df06fd 0x24fe18688538d32 0x14d24d5c5230d8d) (w 0x34a4dfc3e507ba 0x15bc26e49eb8162 0x1fa63f4885e93f3 0x17ba523ca590cd1)) (q (w 0x2d3c2024ab98b8a 0x29ce539881a9577 0x137a225c44b0fe1 0x2e0c37647f18d66) (w 0x11e432b456f8ade 0x2b264e28400957f 0x19a2566c849106d 0x167c4d94acf9066))) (q (q (w 0x141e34d850695a3 0x174240dc8491035 0x28a442f4849951a 0x217e505885e9453) (w 0xfbc25c8b6f09bd 0x2a360438afa9417 0x17ca569c6130dd5 0x89c56bc64307a2)) (q (w 0x1fb65fb87ec95b3 0x1bc62ec8a730de1 0xc8a40ec83b1039 0x2b343e64a738226) (w 0x1264202866b0f9b 0x60c1a84acd80da 0x2b6e58c89b486a3 0x2b7601780310645))))))) (q (q (q (q (q (q (w 0x1c02575c6430bd5 0x2b6c5684af38c52 0x2b4635e81330b3e 0x19aa56dc0550bdd) (w 0xc6a4ffc6e913fe 0x12642024af58d4e 0x2bee353831e95f3 0x27fa05ec0bd000d)) (q (w 0x1b42024b078d9e 0x269416a8888961f 0x2cd609988e0965f 0x221259ccba7063d) (w 0x1eea5a1c2d305a2 0xd40d447bb8f7a 0x2d9e58c8500969f 0x229a5b5c28b05cd))) (q (q (w 0x32a5b8c86d05aa 0x2baa02bc05300ae 0x3f44fc4aeb87a2 0x17142f549f98d6e) (w 0x2dde01984f296e7 0x26c23b1c7bd0ec5 0x1fb426c47bd93de 0x25c41b488ba8fdb)) (q (w 0x10945a387c093df 0xe9c4ca47c18766 0xa541104b4792e2 0xbf25bdc1f1006a) (w 0x183c37042fd83ea 0xfb61cd83ec8dc3 0xf3a266c39d0999 0xe641e443cf8732)))) (q (q (q (w 0xf2e1cc83ca8793 0x195a1e6c3990799 0x182431e46578c16 0x18fe304863e8c7b) (w 0x882320c6090c81 0x7c410f422183e2 0x88e0f88222843f 0x3aa112c1f10449)) (q (w 0x182c55f40eb869a 0x189e3008626869b 0x188a312c6010c49 0x7ac11646238c02) (w 0xece1c883b2845b 0xf5a1ecc39307b1 0x7a410543d78726 0xec61c883b08417))) (q (q (w 0x192a326c6030c99 0x18142e1464b8c06 0x8360f4820c8b87 0x101a55fc07d1561) (w 0x1aec387440783ca 0x2e0e29386c696fb 0x276a1c5c6b50715 0x182459649db8d76)) (q (w 0x274635689d08c13 0x119a4ddc6ad1375 0x15a452444678b3a 0x1cd635787349493) (w 0x2b32378c6ad0de1 0x7a44ea42d585aa 0x1c9e393800693ab 0x1a38ec71d000d))))) (q (q (q (q (w 0x1cbc01540078e4a 0x37e3a680de8057 0x9b2392c78304d9 0x1e34155426d8f0e) (w 0x1cbe3d3833c8557 0x109219ec7a90679 0x1f5c212474d8faa 0x1e1e3ed84248f07)) (q (w 0x10923c6c7dd0849 0x1f8423644258fbe 0x14f63fe853c88db 0x170a3d3c8150b85) (w 0x210c34e45c39026 0x1a76422869c8f53 0x1d8236cc84f0db1 0x2184397476190c2))) (q (q (w 0x11b6430846c8e5f 0xcf206fc85501bd 0x21543d4433d90aa 0x1d2e41d874a8f53) (w 0x14f2155c83b0555 0x212c3a6453d901e 0x1c76426871c8e9b 0x1e0a392c84d0e49)) (q (w 0x211c3b34783909a 0x1dbe423876e8ecf 0x1a3e2c8470f89 0x20bc1364007905e) (w 0x1e1e417878684db 0x1d1239fc8030e7d 0x200c39347459006 0x1e36401878c8e4f)))) (q (q (q (w 0x1d7a3b5c7af0ed5 0x1ebc3b9475f8f5e 0x1d063d787408ee7 0x6a216c42d0035) (w 0xe6400d439d873a 0x1ebe478801a8733 0x6a1cdc39b0035 0x10a400d439f873e)) (q (w 0x10ce219801a8853 0x6a3eac91f0035 0x252400d47d792aa 0x1f764a6801a8fb7) (w 0x6a3efc9610035 0x257400d47e192ca 0x200e4a8801a8ffb 0x6a407c8990035))) (q (q (w 0x21ec00d48139266 0x6e45c801a902b 0x10d200cc0190869 0x3c21a482f91ea) (w 0x5600a8434801f 0x3aa21ac90d105d 0x79c3d740eb83ea 0xe7e0fb839e83cf)) (q (w 0x170a3d3c1ef0f4d 0x23a43ea45c383de 0x1f5648287d68f5f 0x1f723ebc8f90fb5) (w 0x24543ef47db91fa 0x1f7e48c87e08fbb 0x200a3f0c9110ff9 0x224440747fd9202)))))) (q (q (q (q (q (w 0x203e47688129007 0x6a409c8751029 0x1ae4233401b9162 0xb562fd82d488cf) (w 0x176240ac201127d 0x29ac184482f8402 0xd8c463483b8402 0xbbc593484386c2)) (q (w 0xc4110484585e2 0x20ea423c31f1672 0x20ee35a8a7d1382 0x1e6440d88530611) (w 0x184c375885d10ae 0x212e35882010bee 0x2b4a426c1330651 0x1e94194484f8d5a))) (q (q (w 0xe0242ac86b10a7 0xc7c2ef82f70c5a 0x218610a8afb0646 0x1a8431e829b0e05) (w 0xbe418f4875889e 0x1104531487b842a 0x174c2ea86010506 0x265c1d389729133)) (q (w 0xd8c1b488b49173 0x23d64ed89b491e3 0x1a443ca881d0ba5 0x1ad42fb884b0612) (w 0x212c34a86130402 0xabc15d80ca9097 0x80c3df83b0921b 0x122c2e985d10e9a)))) (q (q (q (w 0x1b442b08565092a 0x213c379866b0d22 0x1edc4e089cb1072 0x1ab42fb838f0f66) (w 0x6a21d8c2d30c26 0x2c9248fc32316f6 0x1012499c4bd0976 0x2dfc202493f892a)) (q (w 0xc8c0fc85d49293 0x136c26c80f10d2e 0xa5c31e494d8d66 0x287c4e0894c92a3) (w 0x287c557830a929b 0x1a545c0495594fa 0x89c12247338e66 0x25862c58aa692bb))) (q (q (w 0x259624584930849 0xc8431e86a30e09 0x6a45bd80a10146 0x2abe350851a94d7) (w 0xe3a2c6c58d0b71 0x180c3314acd85a6 0x7a41224ad38c02 0x131c5ab4b2583d6)) (q (w 0x3ba593c6db0b42 0xbe4596c4c90286 0x10925abc10b0302 0x209c3134b7f8aaa) (w 0x28542dc46278f1a 0x15542c589611703 0x2e9e17a83289743 0x13625d4c5c90f51))))) (q (q (q (q (w 0x162c2dc4bbf8aaa 0x2a8e2a98aa29783 0x13722c6c5550b19 0x201450f89ed137a) (w 0xc825e2c5b9100e 0xacc5b54bcb83f2 0x2f7e36e870297a3 0x9b61b7826d0f55)) (q (w 0xe323d5c5591781 0x16643894bc18f76 0x15f409084f097cb 0x28fe2bc8a3e97ef) (w 0x2fee12585cf0cd5 0x191436b855f14c5 0x2584389870f0b6a 0x3c00a87de97fb))) (q (q (w 0x18443304bff9342 0x15e02b8060980f 0x302605780a10195 0x7a40f785d31205) (w 0x30361ef85169817 0x6b2607c4c10a42 0x27b44ec4c118ec6 0x204440287a513b3)) (q (w 0x181c375899c9827 0xdc1e54c158c02 0x4840d484f508a2 0x306630386e8982f) (w 0x1472549c1451525 0x1b4c3764c1b8b46 0x1c321aec35d183b 0xe4426c42a5854a)))) (q (q (q (w 0x20943124c1f872a 0x174a610c6010e9a 0xae45984c238c0a 0x3062612c1f30c16) (w 0x7a41234c198c02 0xd6460e4c2783d6 0x108c210849c983b 0xc8435187028843)) (q (w 0x181c301870a893b 0x30ae22185d09853 0x1bfa616c5c10ba5 0x18046114c2f8c22) (w 0x30c65c286ea9847 0xe22619c03d0731 0x543ea4c3586b2 0x1ba261bc00f0032))) (q (q (w 0x148451b4c398c46 0x7c461945218982 0x30ee2c3851c9867 0x10e621c843d07fd) (w 0x1c3a21ec3d11875 0x18142e84c3b8b2a 0x1b5c3864c3d8c02 0x193c1f28482987f)) (q (w 0x31062d180b30946 0x188a621c0190735 0x192a622c78d104e 0xb2c3c44c479062) (w 0x543fe4c49858a 0x261e4c38019001e 0x16f4577caef0809 0x313632587109897)))))))) (q (q (q (q (q (q (q (w 0x16fa627c7bb0711 0x1b5c6264b0b9616 0x31363c18a631056 0x1c42628c4bb09b1) (w 0x2a5c388c7130d16 0x1b743824713871a 0x27664e389d898a7 0x1c2a5d1cba3048d)) (q (w 0xae413e4c558c86 0x1a7c36e85ef0bd6 0x315e38387030c62 0x13c4279844d0795) (w 0x316e005810f18b3 0x128c2c281e10199 0x134262ec42f0166 0x1b743804af195e2))) (q (q (w 0x2e065c089b098bf 0x31864718599134d 0x1bc2631c6510be1 0x1bc60fe83670c42) (w 0xf2a632c0151865 0x13cc2268c67801e 0xda45134c6989e2 0x162c3c64a278ad2)) (q (w 0x162c3ec4c6b8b2a 0x154c5f8458b8b2a 0x31be50f84de98db 0x2ffa5dfc4bb177d) (w 0x17c24d0c9a10032 0x1c325ffc64f07ca 0x148c2784c718d76 0x190c3884c738982)))) (q (q (q (w 0x28be51785b898eb 0x31de38a837b14fd 0x2f525c3c5fb170d 0xb4c53c4bd587ca) (w 0x15842dc4c79892a 0x31f62b485b898f7 0x31fe0fa81f10635 0x17ba640c7c307b1)) (q (w 0x146a641c51f0d4a 0x321e0a28c8587d6 0x2e32577caef0b69 0xffa644c94d06a6) (w 0x322e35985610c26 0x310a646c9c10ba1 0x67a621c3db07c2 0x1f82647c32116f6))) (q (q (w 0x32464cd8019002a 0x324e3d889c70651 0xe6a4ecc6bb13b1 0x1aec6094c95821e) (w 0x325e1dc841c9827 0xe3a5e7c3a1179d 0x168c28b4c99941e 0x1dc20d4c9b87b6)) (q (w 0x29ec1e78418993b 0x32860418a7a993f 0x17bc2f582b90499 0x1dc255841a9947) (w 0x329e51084da994b 0x32a620d8a7b0961 0x32a665484710835 0x32ae20d80330829))))) (q (q (q (q (w 0x2f6a656c3cf0829 0x16643894bdb93b2 0x32c608784f2995f 0x16e4659ca2109b9) (w 0x32de51685b8996b 0x1b8265cca1f176d 0x13241ce4cbb8a86 0x16e450a870a997b)) (q (w 0x4845c4831c942b 0x2dec3548320997f 0x330e38b86c09983 0x1c54662c52d0d81) (w 0x33262398656998f 0x16f24ddc5611375 0x332e24383fd08c6 0x1ab41d2861f0ba1))) (q (q (w 0x307e60f894a999b 0x1dbe3c2876f0459 0x1362667c3d907f9 0x26e2668c81f1536) (w 0x287c356861f075a 0xf441fe49b99396 0x89c161826099a7 0xe441fe894699ab)) (q (w 0x1ab46444cd78726 0x33662cb85bc9913 0x1b1266dc0650bd9 0xeec1104cdd8a56) (w 0x3386089831c99bf 0x71c0e282bb0175 0x338e3d488628177 0x1c42672c6290dfd)))) (q (q (q (w 0x14c56d4ce790d2 0x16e4511850095b7 0x1b3c59e886299d3 0xdb62b4836d1362) (w 0x2f1259ec07f02e5 0xf4c3ec4bc58ac6 0x33b624d866a99d7 0x2e42677c07b0739)) (q (w 0x5c2678c2d70936 0x33ce03981e3027a 0x2e3e3348b8f0b7d 0x33d60b6805102e5) (w 0xeca66fc3bd19bd 0x1bca67bc7190f7e 0x2ce4110430f861e 0x1b5c5314b39863e))) (q (q (w 0x1c4438784650c8e 0x33e628289ed09fa 0x177a67dc6850e1d 0x1fb2316c62d0436) (w 0x76c39847ed874e 0x336e66d85ea8e63 0x190c2f64cfd8c86 0x339e54a8ce699ff)) (q (w 0x34060eb85930b79 0x1b0a599c6b31665 0x17142ef4d038e2a 0x341e28285009a0b) (w 0x3426088807f02d1 0x32a685c5c50bb9 0x343612680b1055a 0x13da687c6b91361)))))) (q (q (q (q (q (w 0x341a66fc52d19be 0x16f45ae88050d26 0x38c2dc4d078d72 0x34462e28cda81c7) (w 0x19143854d138c86 0xf4c233846c9a2b 0x119e4f685050c8a 0x2f32236cd130e15)) (q (w 0x1f242014bcd8a46 0x346642484de9a2f 0x136a68dc28d0195 0x7b41934d1d874e) (w 0x17143554d1f83d6 0x212e1b1884a9a43 0x13c2691c52b112d 0x225a692c4ef0076))) (q (q (w 0x30444354d27866a 0x30ca608c9c90b32 0x13d4191831d05f2 0x34ae113825e9a53) (w 0x276a696c9e31261 0x14cc3604d2f8b22 0x14145a689629a63 0x1c4468989529a67)) (q (w 0x34d63e78869172a 0x16442b181db0b71 0x34e6541830a9a6f 0x33a269dc5051699) (w 0x13da0e9c59303a6 0x17aa69ec11f077a 0x8541914d3f87ba 0x21042864d418662)))) (q (q (q (w 0xe5c1ca82ed06c6 0x350e07e830a8a1b 0x13d26a2c297043d 0xeec2794d478bb6) (w 0x352e1ef84189a93 0x32b26a6c57d0e09 0x214c3fd4cad9956 0xe5c1c880c49a9f)) (q (w 0x17a62f48820818b 0x1b3442086bb12c5 0x5aa6a8c397072a 0x354e08881a9005a) (w 0x1c426aac59914f1 0x21a41c685bd0cbe 0x141454a87bb100a 0x197e5e385910ff6))) (q (q (w 0x20826abc3350d85 0x14c43644d598f32 0x146423b851a8d93 0x2b0e0f18ac29ab7) (w 0xc2a6aec3350639 0x31ca6afc8410f1e 0x15f46394d618af2 0x78c04581689ac7)) (q (w 0x13c422684f29acb 0x324e64983889acf 0xe326b4c1d70b71 0xf7c53d4d6b85a2) (w 0x35be67189b29adb 0x17428c4d718d9e 0x348c3604d738a2e 0x35de19b88969aeb))))) (q (q (q (q (w 0x35ca6bccd230d8e 0x17426b9c4c10a46 0x1c5454f46e58dca 0x8d423e86569af7) (w 0x1b026bec5ef0bd6 0x131c00a4d7f8a4e 0x29ec28d851d08e2 0x14c02d85270836)) (q (w 0x2d8c1e485e094f7 0x360e02d851a9b03 0x17444e1c9c30cc1 0x361e31c821e9b0b) (w 0x3126c4c6430be1 0x254c498891d0bee 0x34444ad88df066e 0x257c3218715112e))) (q (q (w 0x2df44d987110d0a 0x1fcc54a89c110d2 0xe4c5a685910d8e 0x349c3634d8b872a) (w 0x363e29988969b1b 0x277c1fe85ad09b1 0x207c28287d11536 0xe4c1c585f9102e)) (q (w 0x1adc1cb8391072a 0x364618b85de8b5b 0x2d3458c854f12c5 0xe4c38a896312be) (w 0x3c41854d93872a 0x365e08a8a709b2b 0x1ea26ccc4c10a4a 0x1e3c1844d9b85da)))) (q (q (q (w 0x177c37f81f91aa2 0xbb452d862906a6 0x367626284f09aa3 0x18fa62fc62918bd) (w 0x49c0b54d9f853a 0x368e2e285e09b43 0x143269ccd3909bd 0xd845604da58d9e)) (q (w 0x1b1619a86c49b4f 0x6926d4c2d317b5 0xb4c3b74dab8146 0x144ab88ef059e) (w 0x1dbe1b38b1c800b 0x2c7616b84990cd1 0x30326d6c29b0c7d 0x1ad40624c0d898e))) (q (q (w 0x35de6bb86c2818b 0x1f226d7cd31112d 0x12542fd8cd71a66 0x35dc48e8daf128e) (w 0x19a26bbc3950726 0x35d44a74daf85a6 0x35de6c58d759aee 0x1fdc54a84951a69)) (q (w 0x14c427e89471296 0x16441ca83930a66 0x34d635e88971aee 0x258a6bbc3630611) (w 0x1b8c38b4d359a6a 0x35d46d8c6591b17 0x36ce2648a369aeb 0xf7c6518a7b0bdd))))))) (q (q (q (q (q (q (w 0x276440b80c494f7 0x254c09385870bee 0x1a942e28a370a2e 0x237c48e893114f6) (w 0x25641ef88970f3e 0x34d44a7852712c6 0xb240028b5a818b 0x1c3461f86690d2a)) (q (w 0xccc4d540058d76 0x1ad435989311296 0xb4c32e891d0ba2 0x253a4acc3970722) (w 0x5b26dacd351af2 0x349c44b88b70226 0xe3449881cf03b6 0x36d448e838b1a46))) (q (q (w 0x25643dd83970722 0x143218d1112a6 0x1f244f687d1107a 0x1f2c4e087d30f4a) (w 0x3144a3849519ae 0x349e69a894f12c6 0xe1c17981db04d9 0x23bc1c58329071a)) (q (w 0x255e1cb839112ae 0x348c36383331a59 0x349c0938957123a 0x254c4ac866b0c2e) (w 0x1432186471a22 0x1e944e089ed107a 0x1f2c3e487d10f76 0x34d44a78cd70fa6)))) (q (q (q (w 0x1aec0628947092a 0xc8a002cd7512c6 0x2d8c1e486fb0076 0x8544d585e10bbe) (w 0x285c38849578666 0x17ec6bc891c92b3 0x253c0628947000a 0x49c19440059a6a)) (q (w 0x285e2e28a7a818b 0x143266bc5271b19 0x257c35d86cf0ac2 0x256c360871512c6) (w 0x3692286c6b7000a 0x1432691c9630d76 0x143666b89310a4e 0x154c3cc8d9518e5))) (q (q (w 0xd8c3588d230d3a 0x258c4af86bb0d9e 0x14344a58ae50e2a 0xe5466b893105da) (w 0x1436002895b072e 0xe5c1ca85911ae1 0x258c35882ed0d7a 0x14362868cd7929e)) (q (w 0x14344988d8f1b19 0x349e38a86c08a1b 0x257c6c7800512b6 0x454639450d8a1a) (w 0x15842b4894b116e 0x24c43588d230aa6 0x256c38a895f11be 0x364c4a74d23800a))))) (q (q (q (q (w 0x1b04002895b1a46 0x348c2958cd69a47 0x34ca66bc3351262 0x14ac4a783950726) (w 0x1a7c6a84d2d9a46 0x1f9460f85530dfe 0x335c4af86291a5a 0x24c435b85ad12a6)) (q (w 0x14344a386c3066a 0x253c6c985311296 0x348c002895b0a56 0x143413c891c8a1b) (w 0x256c295894f1b26 0x1644b8d23000a 0x143634084730cf5 0x19ea2d6c1f90bc5))) (q (q (w 0xf7420d45e38ca6 0x252e0ed8388912f 0x2ba260fc23304bd 0x2b02574c36103b6) (w 0x131c28c4cd783b6 0x17846a285dc9a47 0x1782699c6a51a5b 0x30ba69ac5c5042e)) (q (w 0x16a2617c5d10aa6 0x41c18f4d458856 0x2440b84d51842a 0x35d614a821e9ae3) (w 0x17820c3c18701dd 0x113c1e74d7989d6 0x1f6a6c6c4151956 0x25ec00a800f0032)))) (q (q (q (w 0x41c08b87da92f7 0x14641f58cbc9b1f 0x2bc5214cbd8a3a 0x16bc5904a4387d6) (w 0x364e3678abd15be 0xc6a6cac2b30cad 0x19ea6d2c21505ee 0x1c1c127865105b6)) (q (w 0x8c416d82609b6b 0x36e601e821e9b6f 0x36ee2ef85dd0526 0x18a452d86ff0d3e) (w 0x1b3c50a4dbd8e2a 0x75c4384dbf8ac2 0x1a0c1944dc183ba 0x93c6294dc38d12))) (q (q (w 0x3fc05e4c5384fa 0x15845c64dc581ee 0x5400c88029b8f 0x9f2452c8a5001e) (w 0x3c6484dc9867e 0xc4c17e499b9336 0x2114185431381ca 0x324609e8a6e908b)) (q (w 0x75624b81d50b79 0xdac18482870de5 0xf5a143c9cb14fa 0x1aec48b4dcb88ba) (w 0x373e2c88ab69b9b 0x1e9454a886b122e 0x17526e8c32b0f46 0x344448183a70bea)))))) (q (q (w 0x340c48787110c86 0x7b434e86cf1226 0x1e744e081ef03d2 0x2df234ec7a510d6) (w 0x164434e8dd38d0a 0x1e9443584b90d7a 0x7b46bb469d922e 0x2a544da4d7783d2)) (q (w 0x27940998dd58f46 0x1abc47d4dd78d7a 0x146425b84c10f52 0x2c842c3859111fe) (w 0x7ac35d8b5b0f3a 0x376636781ef03da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,124521868339641412000743429),(43,4016352904779426658705620790739079),(50,1630375),(75,1139534965237235890),(79,636377351153428858003856367752),(93,549707643026093256057979797638),(94,15089733908562725355524),(97,7748447747163028619411),(98,170434436710450),(99,1531270608053510173),(111,126033542186047456325828627),(113,4686022498754260336672),(117,12081062043),(173,26390829465622),(195,66196437058138960729112723),(197,65289410679057359553347729),(233,35666706271399372849913878),(234,1585318750780121105),(243,80273342496803),(261,10773132750418941878276),(262,10773348923201055662084),(268,125909249663140),(271,810742502202318980),(272,1026915284316102788),(273,1026919682362613892),(274,1026919682631049348),(278,1324083581899038726),(283,990910679572709445),(294,95668787273862),(295,9335106447525364908189),(310,2515281252579394438835855339831324),(316,17181253785),(323,126035128903311656718057517),(335,109413085282471),(338,14093884496544902029359),(341,15680227885003563122702),(362,4169450589554852831249),(382,102266662445202),(387,1387141674136010772),(391,37783211994021604985634848),(393,102266997989525),(402,20804059158),(406,12544488600939302371381),(414,15385134029617613914138),(417,1135011022027194523),(420,2535588435190296797492960519856188),(422,131957435981998),(423,124258908332187),(424,75564874335441879278280861),(430,14020088509750529450013),(438,38388006990271437697622045),(447,905316444572688532),(450,34155880916661280966967316),(453,107598124629397786098835497),(460,887298196832829572),(461,896305396087570564),(462,950348591616016516),(463,124804368744580),(472,309519165886913825475666452512),(473,11953940561512800755716),(484,954875284611965060),(485,1026932878649892996),(486,1026937276696404100),(487,1026937276964839556),(491,1468216364308684806),(492,1468220762757849094),(502,963883583378350214),(511,1032477055597741123325957677124),(515,7674552683927042113669),(528,12396716470724299653136),(530,15053020595190753755202),(532,923326993851793540),(534,932334193106534532),(536,2576168112700828914875934930878512),(537,986377388634980484),(538,119860593524899),(540,1032477055450153654989127032909),(542,972895727079120967),(549,2810153),(563,1022576860013884418400430186569),(566,14094343866455941890142),(590,77380587498732848476881044),(614,981902380739747986),(616,14020097521899197399100),(621,1531274456545656852),(624,572025875508543519),(639,414375150210121760),(642,3383639),(643,103367511432038388318232598),(644,1585329197550215200),(646,1153054011597381808),(648,2576168112700828905866535981408297),(649,2548009),(656,118211795820694),(670,129661795582611912733114394),(675,6789122479188201340937),(679,210015244755031),(695,309521886338870791067555569684),(709,14610393321811133169730),(710,1585317102317994015),(726,129757741613093),(737,222108060508226),(753,9445818463005751771311),(755,7969930299079092543621),(756,13171443669380897226788),(772,76171182140342292813521032),(785,13429734148748914294828),(786,13429788193594314162220),(787,2515288693821595319438654726225964),(790,1085493419445756077),(797,23689920544),(798,1080994217999302828),(799,1135039063399170220),(800,1135037413527748780),(805,1648379043718479918),(806,1648386740299874350),(811,131957436039342),(815,4685981949314579611680),(827,7342614857994644135988),(846,11474703524013237936163),(866,140751985352857),(868,140751784050841),(876,14905536733288342437946),(880,138555311210682),(882,7220847341088565082198787138027581),(888,309521885896220996390659399721),(890,1441184868859117585),(891,3210102802481169088534),(904,210015244632158),(905,572017632124207136),(908,14351864145614343290884),(909,562996686222671901),(910,14499438098204019703812),(911,51683221012512),(912,14647012050793696116740),(913,4279914870218672078880),(914,14499618255385133416482),(915,14942159955973048942596),(916,3318039),(917,17181614233),(918,235851553144912),(919,15237560077027937501210),(920,391859902194556957),(921,4612100396326377136148),(922,37783433354950489835978772),(923,38387674831768577091616788),(924,11843318661460032880688),(925,194072325537830),(927,3318025),(928,3350793),(930,3318029),(933,3481873),(934,14352044320389790793794),(937,3252503),(939,1139543212849496240),(940,3350807),(941,3186971),(943,3350811),(944,3383583),(945,3547423),(947,3252517),(949,3350821),(951,14020088513050675388461),(953,3350823),(956,2892073),(957,9335025395925070807187),(958,2695465),(959,3547433),(960,210562785706064),(961,14499618272979467206722),(962,14610298719827390726178),(963,14794766178158820032578),(964,14905446625006743552034),(965,15089914065743839068194),(966,14942340130748496445506),(968,972895731307806868),(969,1153039166579736728),(972,3547445),(973,2924855),(975,14496899225),(978,3547447),(979,224307083763778),(980,126035018231867610875183154),(981,1585336893929947165),(983,756685010740740136),(989,3547457),(990,314474553411886589506170372156),(992,2150183033198643116711202311913476),(994,3252551),(998,3023177),(999,3481929),(1000,3514697),(1002,1026900988382969956),(1003,900800198816596040),(1004,14610298737421724516418),(1005,954843394345042004),(1006,1134987379439861884),(1007,80273342496894),(1008,1080944183911415920),(1011,963886881913110680),(1012,3137893),(1014,2353026940507877377978407697588260),(1016,12544240880419607183380),(1018,572025877991956550),(1020,1134993975838171159),(1022,963850593599782998),(1025,83572682702980),(1030,7416352313389977116820),(1031,810728206269186100),(1033,657604719426961424),(1034,7221300425027028199148616788811796),(1036,3121495),(1037,3449189),(1038,3481957),(1047,881448370804924729786653646889),(1052,3481969),(1053,126034354072493372836585513),(1056,124826092412252981700476978),(1057,138548934582325),(1058,3434472669205577010996348624683278762053255172),(1059,68915560935102388437680265),(1060,103065206253218178899132484),(1061,563012082606710825),(1062,1396180761509773343),(1063,14020088513050473963580),(1065,238052186669078),(1066,210564395974678),(1071,3137877),(1072,623994626029900987564490457236),(1082,633901773527709959895014596805),(1085,8449437547607555735699),(1099,972891882614497416),(1100,32519705015408352836630375904680141983094006906914),(1106,119860593524888),(1116,1026930674659663941),(1126,968358042658701342),(1129,689133764974657566),(1135,14496997529),(1144,98966516506685),(1146,4686004471161141501974),(1158,7047444454062500708488),(1167,4624934140076169162931527503552660),(1177,2150145892881844370974053398265860),(1183,12101573076290862874632),(1188,31435465871218028027576328),(1189,21475328029),(1190,8458230325794783761826883509592132),(1192,1080994217999302821),(1194,126034796722293547827896340),(1195,636377653200402804079133630633),(1196,572017632124469280),(1198,10921224649951651635236),(1200,210015244697691),(1202,15053052129185043718210),(1213,981901280825409620),(1219,981902380337037398),(1229,1080983771162443888),(1232,119860593524862),(1236,175925887229981),(1237,14430150840),(1238,27917680672),(1239,6936804533563372576901),(1240,1720444885033467998),(1241,210015244755038),(1242,12618104422856248696854),(1243,6383316631413488566420),(1244,15385147562958699274317),(1245,4612194980716322824228),(1246,210015244501075),(1247,977397681265107096),(1248,3416421),(1249,13171484235866900856912),(1250,2810185),(1251,3383607),(1252,210015244754975),(1253,3416445),(1254,1387177412491911188),(1255,37783433390988083552026704),(1256,4612235513113573171232),(1257,7564052382712138514580),(1258,3456788386828941772213592664506104151971774468),(1259,15973376166),(1260,227057674731542),(1261,188574767759382),(1262,1540282755446104086),(1263,1540282755446382662),(1264,77380587570808037050065044),(1265,170432221585430),(1266,170430141210655),(1267,105015374364819),(1268,12544308438262644121620),(1269,62870636662092569238446216),(1270,3383679),(1271,1135017067729715261),(1272,209465488941150),(1273,56826191963905616159858828),(1274,7822108621017824526366),(1275,66499000599473590939918484),(1276,12544348966810663952413),(1277,69824827531295),(1278,7969952822025367224453),(1279,2535603292889062655211326757535792),(1280,2535603292889062664220725840937040),(1281,14496997545),(1282,977380080823631924),(1283,119307279958088),(1284,14563311688),(1285,6896583820305423996690734640431124),(1286,2810197),(1287,3121473),(1288,277332120402534598015944507438),(1289,2892087),(1290,38387896309803696905748512),(1291,1053968221316128936),(1292,4612235486722340978717),(1293,2548021),(1294,107598678058756989319151652),(1295,3416405),(1296,2892117),(1297,2892119),(1298,1544786355409256480),(1299,563017031415496733),(1300,3137845),(1301,124259243991206),(1302,3514721),(1303,176477925244960),(1304,176477925146656),(1305,423382349464862752),(1306,2629941),(1307,972895731106521238),(1308,3449173),(1309,1153060609606778941),(1310,37783433390980386836152352),(1311,9335025395928628043977),(1312,101715093651496),(1313,64985998519938045824794759),(1314,2810177),(1315,14130714927699528908848),(1316,4612235509262530633757),(1317,57429843203460139597349006),(1318,689132662241525788),(1319,14462634679850460397574),(1320,977380085454143540),(1321,7969952819276588228756),(1322,67101249760377172994998414),(1323,9335178522163913654413),(1324,3137905),(1325,9445872508951536042172),(1326,689132665060360244),(1327,8855126288044705611828),(1328,226505704210464),(1329,2150158270771006118241827568320546),(1330,846777897163325587),(1331,21475229727),(1332,114852565098911132782731356),(1333,344405636788797412577180640848649682845841),(1334,9445872513898734067869),(1335,65287861030954679275782280),(1336,9335025395928627650708),(1337,6936804533563037032601),(1338,6198831174628346757150),(1339,23689822240),(1340,51682415607840),(1341,1053966572048687272),(1342,3416373),(1343,9445872508949925167261),(1344,13490266265),(1345,2793781),(1346,12581201904967103053844),(1347,287227781813447336650000859156),(1348,3136315825087020564500),(1349,119307279974472),(1350,65289410679057909577621637),(1351,2353017036080758018233946767392788),(1352,187472907206688),(1353,7969961829224622055559),(1354,3514711),(1355,3137857),(1356,35062243352583761979244564),(1357,3514709),(1358,25692699239112873404039188),(1359,17181352105),(1360,101166412488840),(1361,1153060605445120093),(1362,101715094257704),(1363,1720444884563509339),(1364,9335052421375286984858),(1365,1153060609606516829),(1366,633901471333153051283839123660),(1367,1130522268155822230),(1368,828759099801927815),(1369,3449161),(1370,9224371956933029240979),(1371,115465033918165533688782870),(1372,15369552038),(1373,12581147876616525348872),(1374,571990141380640800),(1375,905324691983769735),(1376,4279914870218672046100),(1377,65289410566464070132859025),(1378,67102393444997844392067102),(1379,14295572633),(1380,12654934849062871531528),(1381,35061062616831362475491348),(1382,1441214007192395808),(1383,15200626083974682902576),(1384,572025877991956511),(1385,1657386792460812336),(1386,7969822190145161560073),(1387,124255954919495),(1388,124252263604263),(1389,15167725703),(1390,846777897163235461),(1391,38388006981251042021621798),(1392,116560648372276),(1393,4685887373722203504672),(1394,17181630677),(1395,3449175),(1396,27649286173),(1397,15167512647),(1398,101716705206406),(1399,31435539712241367020765192),(1400,4686036008453496340512),(1401,9445872513900143747260),(1402,1022420481855627428),(1403,2531625),(1404,99136086640974748669059080),(1405,1022418282630906004),(1406,2810167),(1407,122609909481627),(1408,64684874009295898050478222),(1409,1031448573777617060),(1410,1017933926738911410),(1411,2576175539736601708340870654853168),(1412,1387172460931489812),(1413,31435465871218028161794056),(1414,846777897163399315),(1415,99135754491495030840434705),(1416,10604445729),(1417,118759336771736),(1418,15385107025613780828180),(1419,1544799546729873430),(1420,3137879),(1421,31435539658194323000000520),(1422,13577312605488242302993),(1423,3137847),(1424,572024229193990182),(1425,684626313096798217),(1426,1333122667527872547),(1427,1139531116677685405),(1428,1585329197549879313),(1429,76171182126845240645615812),(1430,7932901679850289528979),(1431,1080943083862237225),(1432,9335106447525834768546),(1433,12544240884268099321929),(1434,1080950779504418839),(1435,3449129),(1436,68915560935102388437680260),(1437,89464348029142593159110694),(1438,65288783381669163501232261),(1439,13023964333070359429180),(1440,37783433390979286519218208),(1441,131951059410985),(1442,1387172460931489828),(1443,9298185943824139460677),(1444,107598936367221066481573924),(1445,940937195820136431177092005973),(1446,1540300897388216390),(1447,66497856797758229383905413),(1448,12581147876616525365316),(1449,3121493),(1450,89464680070535919931039782),(1451,968373436358566035),(1452,170432825565222),(1453,170432825540646),(1454,572024230804848671),(1455,1139536614974398660),(1456,8855464086055177527368),(1457,1139536614974398628),(1458,972895727079120979),(1459,14130737436900431904790),(1460,170432221585446),(1461,1080961229026295973),(1462,8191138083033805144206),(1463,8412616116498780954676),(1464,1080947483116707881),(1465,15973785798),(1466,8633913990596103823522),(1467,7969952822021810364549),(1468,12101573059248231096328),(1469,125355601207437),(1470,210015244730462),(1471,123314344729317302069723202),(1472,4686036009553142448160),(1473,14430052536),(1474,107598936367221066481573956),(1475,1080989261941514281),(1476,8633927506343123763357),(1477,940937193163764738970587004988),(1478,126035128903311658865688636),(1479,34156213156234434437316640),(1480,34156139369258139599110176),(1481,34155881060794063376662560),(1482,99136086627470547662479430),(1483,141295700902000),(1484,75566055071195379098968221),(1485,35061985075642132422959124),(1486,2924873),(1487,10920981453922841731110),(1488,572022029969694752),(1489,13171443665532405186568),(1490,11843318661460032618513),(1491,170432221331475),(1492,8458066897759924013777630666465330),(1493,12138480064792407605268),(1494,1720444884563509299),(1495,109960827379793),(1496,66497856775238581375606917),(1497,1139536614974136484),(1498,12544673243026466422804),(1499,12544308434414017814596),(1500,228702445502496),(1501,2810165),(1502,3481897),(1503,1531287651087982660),(1504,29058531360),(1505,4685864854623749578781),(1506,38387674840774673277624340),(1507,1540300897388240966),(1508,1153038616421261446),(1509,846776247694557221),(1510,122060220833942),(1511,972888029558087749),(1512,1080995314088083621),(1513,124523528839377760331309126),(1514,626468389971909203285932933254),(1515,14295834808),(1516,1031448573777313925),(1517,572008832944046102),(1518,14020088513050675347509),(1519,1153060607593251003),(1520,66497856775239681491239059),(1521,14020088509750529458227),(1522,1720444884563640351),(1523,117659019239464),(1524,63475173286816934754680979),(1525,1134992876326592597),(1526,4868288396625371420215267113943176),(1527,176477790928928),(1528,50582903980064),(1529,46734613282845),(1530,14429913241),(1531,9335025395928627847325),(1532,62870046267194771252543621),(1533,61150491679154695724429164440912732168),(1534,34897276695313299362735209529897201220279228268578),(1535,132505581248678),(1536,14295695513),(1537,9297884180111063744540),(1538,13490389145),(1539,13577871053491706593360),(1540,435807185773826451725500874887),(1541,13135108664975164244003),(1542,999919528296767689),(1543,122060220833993),(1544,4686035962269914054678),(1545,194072325898262),(1546,1711506404651393084),(1547,4624934147632914851794182187778205),(1548,1711436585663029340),(1549,7969961827575153287318),(1550,1711436585662906427),(1551,828755251175686279),(1552,307042983687519092713074475052),(1553,13134604256868827963428),(1554,1139542110049312935),(1555,1333122667058061320),(1556,1720444884563615838),(1557,881448370657337264750505599044),(1558,107602773289988398068310052),(1559,59155838735760513194089333094957686852),(1560,7708197100478817945883887129886780),(1561,108312969494662),(1562,175930249535520),(1563,8634103167071704154212),(1564,63145712906401119509957550318031568940),(1565,1720444884832141391),(1566,13134604256868827963460),(1567,1720444884563640379),(1568,1085485721589112977),(1569,579421832775745762476176982148),(1570,2271899778577775274351287710793772),(1571,1837530228068040750),(1572,14905446625006944854050),(1573,31435539658194322865782792),(1574,4259615214973086965939501976721855833262358562),(1575,29058629664),(1576,12544308438262912557124),(1577,626468995135826796303411855517),(1578,14094388902452215595102),(1579,633901773564589932844028493986),(1580,68916741670855888258367620),(1581,68916741670855888258637971),(1582,5111763974019945904703731248758920),(1583,9445872508951535780027),(1584,138549069316191),(1585,132504440135846),(1586,70730204155725630730969234),(1587,70730573144651400432124101),(1588,4746648413806832134428326526255252),(1589,14942434715137905098818),(1590,121501403971616),(1591,15385107021765288689684),(1592,210015244730478),(1593,120960709206164),(1594,210022760964190),(1595,1139543210634682525),(1596,508958439838654496),(1597,1585335794620080160),(1598,1585335794619645981),(1599,103366442524835),(1600,1765458338164301830),(1601,999917328065151126),(1602,972895731106103431),(1603,972895731106177159),(1604,8458220421365709078737456965787716),(1605,126035128889807458127224900),(1606,126034796825896133218549828),(1607,4624854909797813294788254985568404),(1608,65287861030954679141466247),(1609,531457744734257174),(1610,64382642513860942950875268),(1611,7969930301278451204229),(1612,209460992016416),(1613,7969961829225025052831),(1614,7969930299079226695815),(1615,68916741666347340694356100),(1616,7969916788280344584325),(1617,124258102870150),(1618,8892303531561723240583),(1619,1589821251701473300),(1620,72543777397622658661744776),(1621,972891882211819653),(1622,68916741666351189388239046),(1623,572017629037068319),(1624,7969952822025031950483),(1625,13023923784178958221332),(1626,35062317171088003927638036),(1627,235851553144864),(1628,15385107021765288763460),(1629,138555311235258),(1630,8191327264454925795460),(1631,579420320474669516182225436829),(1632,68916557090809215412502669),(1633,16913400024),(1634,17181614281),(1635,139104395894985),(1636,131957436063918),(1637,106397573658617517695336480),(1638,107599010100150317097787465),(1639,6653437518338606477285825278672902),(1640,13171497736768634634308),(1641,12101960385859286540356),(1642,828755249295925287),(1643,4279914870218672021524),(1644,1585311054601388063),(1645,1949922),(1646,140751918268569),(1647,66498779297098099254927508),(1648,6936804533563976556697),(1649,115759148765143262890180658),(1650,9445872513900143747292),(1651,188574767890526),(1652,35666780080896418026618902),(1653,980480550969046753614878007362),(1654,13577312604388730470417),(1655,63778253305456582278062212),(1656,4169450606598893600785),(1657,7969822189595405721735),(1658,7969822190145161560199),(1659,2028429149014349121198275170451460),(1660,37726427271556092952993696872520710163372324519970),(1661,1720444884563697758),(1662,1851503),(1663,15167963247),(1664,193519885615135),(1665,16980517048),(1666,15839568036),(1667,38386863152507483886706710),(1668,55616491367525793297211525),(1669,15839568068),(1670,415998331756530938785947517062),(1671,1720444885033271383),(1672,1949925),(1673,1876079),(1674,115457101795695841719861327),(1675,15200585535083281694728),(1676,2353026940507877405000005461770260),(1677,57128128270896396512624776),(1678,12544240884268099248148),(1679,20804714531),(1680,137454323122354),(1681,999919528296767638),(1682,990910679573217413),(1683,16980517080),(1684,544758000333941088814342766726),(1685,828755251175686183),(1686,8449626707038980866180),(1687,188574767702038),(1688,17181515929),(1689,8449559153044570308740),(1690,125907236102277),(1691,1585336893661945885),(1692,287227781813447340498492997652),(1693,1860056470931521606),(1694,8117540287063193264261),(1695,130857052004553),(1696,8449455562006065258644),(1697,93091568137790504300855325),(1698,122609372602526),(1699,71637304411861567680061588),(1700,8449581680390569533588),(1701,972895730502500488),(1702,9335178530960543547549),(1703,188574163419158),(1704,69217792390006045798506643),(1705,544758906216522944908151144581),(1706,572001136362651679),(1707,17181352089),(1708,2924853),(1709,972895731106570390),(1710,846776247694598292),(1711,2474746160557239841457292339200020),(1712,1139528917520588948),(1713,1139528917520195732),(1714,55616823417926319323906193),(1715,972894631594926228),(1716,193520355475487),(1717,175924612169745),(1718,972895730770976904),(1719,2576175541550174941229050130743346),(1720,65289410679062857581273238),(1721,122060220833927),(1722,810740302977540228),(1723,1387177412491911203),(1724,8449626718586067517589),(1725,139104395632809),(1726,1080988170349756551),(1727,17181630665),(1728,76473007717341131716198532),(1729,7969961829224420794503),(1730,2353039321721917269672125079879748),(1731,71637304344289428509073540),(1732,13288915055),(1733,17248944253),(1734,71637267500358471861739718),(1735,7822234722908043788372),(1736,8707894651363075236021),(1737,4686036008451348774950),(1738,131957436039345),(1739,9335025395928627650713),(1740,1139528917520195737),(1741,126035018231867610875183157),(1742,990910679572709523),(1743,1135039063399170189),(1744,7969714099905478328343),(1745,15369535652),(1746,8449455565305607004329),(1747,4279883343370805026836),(1748,4685981953159917207574),(1749,66498484090639526938230929),(1750,1135039063399170237),(1751,13577312605488242360361),(1752,17248002161),(1753,972895730502123667),(1754,5192923329041194579897064396963997),(1755,1085468677011480712),(1756,887308094182588581),(1757,8707894651363075195048),(1758,9335137994716076212392),(1759,38388006990268139163000864),(1760,10604380193),(1761,20804706326),(1762,123615801299355078483943430),(1763,15385147571204566581308),(1764,8633936517940425097378),(1765,1468218013576126470),(1766,974883),(1767,14094852773213566066710),(1768,4353823442053376532502),(1769,210015244689502),(1770,11474406290286256496662),(1771,423386199433322527),(1772,972859991407960099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1511459,get4 s1511459 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1511459 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164435784b91add 0x14c447f88fb0d72 0x7b43678dd90a56 0x7ac39d4d6f83de) (w 0x1df4202473b83da 0x359447385fb184e 0x7740b4887300c6 0x16f446584d7039e)) (q (w 0x164439d8d010b6a 0x23dc47f88fb092a 0x1afc299852b0a62 0x35bc4898715121e) (w 0x73c0b5473b81e2 0x1ec4121838d00c6 0x2d6c3d089c7177a 0x7ac19b88e705a6))) (q (q (w 0x3c436381e903da 0x244c38a890f0e76 0xe1a39dc9171ade 0x7ac5ad89c70f62) (w 0x1af46e7487383da 0x35be3588d76984f 0x14c447b869d11f5 0x1af46e8469d8a66)) (q (w 0x4fc47f81ed03d6 0x75c6d44d77824e 0x1c5448b890f0b32 0x1e7453e8d6f1226) (w 0x7ac19b88e7064a 0x49c6bb88cb0d8e 0x158465b87969b53 0x12546834cb79ade)))) (q (q (q (w 0x1c5448b890f1b9f 0x75c2c98cb71226 0x14c447b88ff11f6 0x49c6d485330a56) (w 0x23fa65bcd771196 0x14cc29588f71b9e 0x243c36381d70b32 0x232c0938715122e)) (q (w 0x32dc47583351aee 0x7ac2708916996f 0x244c6bb88cb03da 0x192a270c73b196e) (w 0xda451e473b9056 0xe9c2ea48cb8ad2 0x35de255841c996f 0x2d6a6d4c3d100c1))) (q (q (w 0xb4c5924dcf8a26 0x3766354831e9ba3 0x2eca6edc21d0791 0xcd44474ddd8436) (w 0x16fa6f0c6c31bbf 0xd4c3824de3839e 0x1d45214de58c22 0x243c6e888e69487)) (q (w 0x1e845de87150666 0x7ac5ad8de79bc2 0x223a6f4c91703da 0x23fc3638deb8a56) (w 0x1e9443587110b22 0x37b60f681eb16b6 0x76c3c687ad06dd 0x1ec4435838d12c2))))) (q (q (q (q (w 0x2d6c43989c70f4a 0x9ac13381ed03d6 0x1b8c17f890711de 0x1914605865d0c2a) (w 0x240c6f08715121e 0x99e6f686431a22 0x99c41087a51a3d 0x2f52133c9171bd2)) (q (w 0x316c0f385170246 0x23ec2918d730982 0x190c68889030d66 0x21ac47f870d1706) (w 0x2c843d285870b22 0x24240f681eb1a3e 0x79e13389170d0a 0x79e0f38de71a3d))) (q (q (w 0x17d448185c512ad 0x1c544878b8311ee 0x223a133c3331bc2 0x1b1c13388ff0d3a) (w 0x7ac0f68b5b0666 0x14cc46f426783ce 0x17ec47b888f04d7 0x1c54487826711ce)) (q (w 0x373448b81e71bc2 0x99e19a8bf483cf 0x23da1b7c33519b9 0x113c1e4469d942e) (w 0x37ac6ef86c68f5b 0x1b2619a86c890e7 0x23be36785910e15 0x245c36785911641)))) (q (q (q (w 0x21cc47f81ed03d6 0x35920f3c1e71226 0x15844f448738662 0x2f5624b85be920f) (w 0xfb2605c23118c5 0x318e2f68c5b88f2 0x79c4758a7d1add 0x79c6b788ea99bb)) (q (w 0x35be1dd84f49a3f 0x23ac6e6cb59122d 0x7ac66e879d03ce 0x23ac0f58dcc99bb) (w 0xa7431e4dcd83ce 0x17ec6e84ddf88ae 0x2ccc4818af3121e 0xc241a987030aa6))) (q (q (w 0x1e8453e8a1f177a 0x7a40f68dcd0f3a 0x37460f388eb0d6e 0x1ea448b879d16b1) (w 0x7bc0f681eb0d9a 0x1adc6e881e711d6 0x244c25c81e711d6 0x34c447b41ef99ba)) (q (w 0xcdc473888f03de 0x223a0f7c6c3111e 0x7a40f6830d09c2 0x23de0f388eb0d6e) (w 0x23dc3c789c716b1 0x245c0f388eb03d6 0x1cac44741ef83de 0x8da0f7c1ef11f6)))))) (q (q (q (q (q (w 0x1a14186423781e2 0x2d6c3ce8b2114fa 0x23ac0f481ed03d6 0x164444784e103ce) (w 0x1c0a0f7c1ef122e 0x1b543d44cdd8afa 0x378621d85709ba3 0x13726f3c3a11a15)) (q (w 0x1af40f74de99506 0x7bc6f588fe83df 0x21743764deb8d82 0x1e641b185610d9e) (w 0x1c5447b8913122e 0x79c47586b71bd6 0x1ac41b18d929bd7 0x1c5448989171b27))) (q (q (w 0x79c47581ed03d6 0x23fc6f588fb15ca 0xf4420c41ed83de 0x17ec34e8902922f) (w 0xd846cb88ae8d3b 0x7a468f83071226 0x23fc26081e711d6 0x2e7c34e41e983de)) (q (w 0x7a43ca8bbd164a 0xcdc27088e705a6 0x148c4478ae51802 0x79c475890903d6) (w 0x7b448781ef11fe 0x1e3c4e38dcc83cf 0x79c47b88fa83d3 0x223c29586c103d2)))) (q (q (q (w 0x36ca0f3c1ef11fe 0x13044fe41e98276 0x7b601e83c883d7 0x3ac0c286e10d55) (w 0xe5c2e141ef869e 0xe5e1cb87a689c3 0x363a2e1c4571b3d 0x14a40f4469d8236)) (q (w 0x1e9e2938d6c83d3 0x3542447c1451485 0xcd460048af8662 0x23ae35d8be491cf) (w 0x20ba426c6bd1099 0x15ac4dc482f8d6a 0x23ee35b895491ef 0x189a47fc6af1719))) (q (q (w 0x76c51346278c02 0xffe35983fe9207 0x32ba21cc6b30871 0x1ad440a490983ae) (w 0x243e3568c30902b 0x119a489c42718b9 0x164468344678b3a 0x12d421384b292ab)) (q (w 0x169c21785aa8967 0x169e17c88ae896b 0x10e22d5c6b911dd 0x1ac41b644398876) (w 0x119e244846686db 0x22be20c803b193d 0x69622684510349 0x24cc6e28b7f09b1))))) (q (q (q (q (w 0x1004247848700ce 0x23be0f380ff07fa 0x26e62aa855f0849 0x1c1c24e86a11a8d) (w 0x4841bd857d0e06 0x290e00c8c64944f 0x95c207867f0ca6 0x113c110863d0796)) (q (w 0x13d418e827d007a 0x1b6c0f8829709e2 0x183c35086a30dba 0xdec536849d0e0e) (w 0x226a12bc57d0242 0x377c0d4449d9646 0x343a329c7070c1f 0x26d4591ca9510d2))) (q (q (w 0x2dfe35d812d164b 0xf5409a8b230a05 0x1aec002874f0e32 0x63c29e4b8d83ce) (w 0x306418184250202 0x218c43489cb0f52 0x13f41e983970e1e 0x1409a80bd1646)) (q (w 0x2c940f38b8d0d76 0x12e435786bb16fe 0x63e1d183a9074e 0x1372591c9ed1a1d) (w 0x21443f286ed031e 0x63e25c86af1646 0x63c26c8b230fc9 0xc320c7c4b90d5e)))) (q (q (q (w 0x2aec26c4b238412 0x2dfe25c83a71577 0x1a025c6c1e719ed 0x336a171c63105c6) (w 0x15dc5364be58c9e 0x113c3834c318db6 0x177c22681ec98bb 0x137c6e289b883db)) (q (w 0x31960f386b71666 0x1ad41868d590ba9 0x1254309830e995f 0x26464c88c36861f) (w 0xde631883790e0d 0x1f7a61bc33119c1 0x1742670c1410276 0x1a5c34383a50c2a))) (q (q (w 0x32560918c9499ef 0x325427a840909e1 0x7340ef8188992b 0xa9c32641898396) (w 0x1c643a781008c9b 0x45c59e4d0783ce 0x4ec083816c967b 0x16642c9898c9a1f)) (q (w 0x23642c888e49a3f 0x167c55b4d1f9a3e 0x2d244274d478266 0x2d261288168909f) (w 0x354624d849712dd 0x341a6acc2ed1b25 0x19a26b6c12d026a 0x34526c7c2a3054e))))))) (q (q (q (q (q (q (w 0x205268ac6930d1a 0xa0c3134d939382 0x1bb26cfc6610cd2 0xa646e44db386ce) (w 0x29540d081a30576 0x12c09b4299838e 0x1c4215dc329064e 0x185c5314a47948e)) (q (w 0x79c2ea85d30882 0x37263e383d68883 0x373642e87bb070d 0x16e26f5c6a509e9) (w 0x2ff26f6c5bd0876 0x79c44c4bfd83ce 0x1c660f387189133 0x1c72003c1e7000d))) (q (q (w 0x79c499471d83ce 0x2f60f380bc9267 0x1c9a390c1e70e41 0x79c3c4472783ce) (w 0x1e2e0f3878a8f13 0x1c923c2c1e70f09 0x79c626472583ce 0x298e0f38a62989b)) (q (w 0x9b2624c1e71891 0x79c67c426d83ce 0x21160f3884499f3 0x298a0f3c1e71b89) (w 0x7b46854dc5890e 0x2eb26f7c6290b8a 0x14c444f468f8d1e 0xe942e84bad8a46)))) (q (q (q (w 0x25d4295889c9be3 0x25fc38a897c9be7 0x229c298897c9beb 0x1a3c0eb8ac09bef) (w 0x37e62cc870f0d0a 0x37ee39387710459 0x2f23c3c7871001 0x3cc0d681af0092)) (q (w 0x6ba400c0f90322 0x79c0bf81ad0092 0x1ffc4008de101ee 0x117c212874d0ebe) (w 0x180c2dc85bd1bda 0x1ee451687b10ec2 0x6b629f85a88093 0xf5432587211059))) (q (q (w 0x37ca22fcb4d08ca 0x14024475f975a 0x1c3c36b8df90712 0x1c440eb89b112c2) (w 0xcdc5fa40498b32 0x12635d80488fff 0x20064b88497110d 0x75c0248c4f10d5)) (q (w 0x313e0f384248093 0x1da26f0c7190e79 0x1c426f9c20d0e4e 0x1254523459d8b3a) (w 0x37f624a86689bf3 0x37fe2c485551969 0x341a700c5910e21 0x36402687a90606))))) (q (q (q (q (w 0x26d401381930b92 0x136437686e909fa 0x287c4e58ae709ba 0x36fc2d5886310ca) (w 0x1acc25c80050d9e 0x10920c9c6b90b22 0x13422e85c9817a 0x16d401383ad01b2)) (q (w 0x137426c84fd136a 0x21a450f8ae7145a 0x1acc25c886310ca 0x22926dfc6b90b22) (w 0xff2701c57f0aee 0x31f2702c48707a6 0xbe44014c7d83b6 0x6a2703c31b15ba))) (q (q (w 0x31720d9c1a70366 0x8041864c5d889a 0x382e30f8a629c13 0x2afc13080891005) (w 0x984018825a9c1b 0xd2635683489c1f 0x384614e829b0351 0x17c45bac1f316e9)) (q (w 0xc2c0128df29c27 0xc142ec4df38612 0xf540f383969c2b 0x8cc1f585ee9c2f) (w 0x386e06c8d069c33 0x38762c785890fb1 0x350a70fc6b912c1 0x17226a1c6b706c2)))) (q (q (q (w 0x14bc27b4e218746 0x336a711c3bd0232 0xfb2305c60d0c16 0x804125460d80aa) (w 0x1f643e283d69c4b 0x1b3c2c8818e9c4f 0x5c40708172831f 0x38ae50f84d89c53)) (q (w 0x20f2716c61b14c5 0x17a42e94e2f8e5a 0x92c57b83088bd3 0x2bde35a820105da) (w 0x17726e4c0bd1b91 0x5a26dcc5df1b72 0x4b42804e318222 0x17402c81889c67))) (q (q (w 0x16c1264e358022 0x13640138d6c9c6f 0x4cc0eb8bda9c73 0x4141cd4e3b8b22) (w 0x79471ec16b0222 0x39062a984d89c7f 0xa1614282890ba5 0xe02144ca35070d)) (q (w 0x390e18d831f0226 0x1f1a722c08d0835 0x14a47224e47817a 0x293e38e8a4e9c8b) (w 0x3592724cde100e1 0x360a725c1050272 0xc141c74d8380be 0x393e6358b209c9b)))))) (q (q (q (q (q (w 0x1254728c5910b69 0x17445ce83fc9ca7 0x13cc08a8584973b 0x28bc1c7458589de) (w 0x185c30a8a62945f 0x21564ee88549cab 0x2cca72bc9b313b6 0x39663748b5396a6)) (q (w 0xe1a248c4910cd5 0x1ad41844e5b86a6 0xe410f4e5d8402 0x398617783089cbf) (w 0x156e1d3855b18a1 0x398e0fe82cb0495 0x399610183af0ba9 0x10e630a84390cd5))) (q (q (w 0x1c82733c6450cd1 0xe1a734c7850456 0x1741f64e6b85a6 0x39be2af85be9cdb) (w 0x39c611687250ed9 0x13da72dc2d31cb5 0x89c1924e738066 0x38c60428e309ceb)) (q (w 0x164c09989dd1099 0x39e609a87209cef 0x39ee1c3823b16d1 0x1d5615d80070ea9) (w 0x253273ec22b0e4d 0xe9c50e4e7f874e 0x35ae0ee8d6a943b 0x287c6a1869b018d)))) (q (q (q (w 0x3fc3904e818f32 0x1e340fe87889d07 0x3a1e09a80bc9d0b 0x30ae1d68c2b09b1) (w 0x1baa744cdcb09f9 0x13c1234e8b8c42 0x3a3e11385ee9d1b 0xc1a748c6d30dd5)) (q (w 0x3a2a749c35f040a 0xd647484e8b86ce 0xea41e985c89d2b 0xcee19d88409d2f) (w 0x172274cc4651c4d 0x157607d855d0ada 0x15b600f80250495 0x117622e84650cc1))) (q (q (w 0x1c3a74dc3a30849 0x1b542124e9d8dae 0x1c4438784651d3f 0x385c36a88409d43) (w 0x12e41d383a31d2e 0x191c3884ea381ee 0xbb40fd89d49d4b 0x2bc0304ea78402)) (q (w 0xb3416387849d53 0xb361ad8e60858f 0x2e321adcc49070d 0x10fe26e84df087e) (w 0x3a5a730ce9b09b1 0x3a3274bc3a307aa 0x10c1234e8d808e 0x3a3674685030096))))) (q (q (q (q (w 0x21026bac0351ae9 0x19c20043018602 0x3d42ae4e9b87aa 0x2e9e0968ba68abb) (w 0x9f2755c637043d 0x182c04f427d8c16 0x93e305824e813f 0x2caa5c4c60b1711)) (q (w 0x182c5564b2b8c16 0x2cc63058b30955b 0x52007c60b001d 0x182c00c40158c16) (w 0x315e3058c568033 0x319a634c60b18d1 0x182c65f4c678c16 0x310e3058c42997f))) (q (q (w 0x36d253dc60b14f5 0x182c50b4db58c16 0x314e3058c52942f 0x290a14cc60b0531) (w 0x182c7094a438c16 0x182e3058b749c27 0x203a19dc2f30675 0xb4c3354b75801e)) (q (w 0x3abe00c87dc9d5b 0x2dd600c801516e9 0x1eba143c2871be5 0x3872758c00f0032) (w 0xd8c3794eb3875a 0x3ade34a83089d6b 0x3ae616786170cd5 0x3aba75dc08b10f9)))) (q (q (q (w 0xe1a757c00f002a 0x9fe1848df304fe 0x3af61aa835f0f11 0x140a75bceb70dd9) (w 0x7c418f4ebf87aa 0x3f444a4ec183ea 0x28c31e4ec39116 0x3b160d487050142)) (q (w 0x49c0ac89170a05 0x12841ee8416922f 0x3afe09a8ebe9d8f 0x3b260ef81e310dd) (w 0x3b2445681e510e1 0x29d653a88b29d97 0x368a766c2e504c1 0xb640654ecf842a))) (q (q (w 0x6840d481b5049e 0xb8413e4ed1813a 0x60c13e42e185b6 0x6a40d180a11da7) (w 0x79c26f4ed5849e 0x2d465a884de9daf 0xc8c35182151d89 0x18276cc37b063a)) (q (w 0x6a76dc22f016a 0x6e0078019002a 0x3540d482d9049d 0xa6276ec4a70146) (w 0x47440142998302 0xc2276fc88b0216 0x2da2770c35f040a 0x547584ee38c9a)))))))) (q (q (q (q (q (q (q (w 0x3b961d785c89d63 0x174a773c45b0cad 0x1a8c52b4ee98c22 0xc7476c820f014e) (w 0x295e4d783230352 0x39862ae80bd1cc1 0x3b6603c813d02d1 0x398214cc1390531)) (q (w 0x8b2730c0fb01ea 0xea47104eeb854e 0x1dce3b9822c9c43 0x1f5a776c6470e19) (w 0x5c14c4eef810a 0x3bce76c87d69de3 0xe1a6e8c3971ba1 0x1e43eb42a5854a))) (q (q (w 0x3bde24285bc9deb 0x3bae5b48eeb0e21 0xe9c71080bd1ba1 0x318c2f74dd18752) (w 0x3be61a685ec98c7 0x3bee4ca8b470ba9 0x32ca77ecd371159 0x32ce25c8d370ac6)) (q (w 0x15ba44cc6911131 0x137a2b7c6cf06d2 0x18341304eff9c42 0x35c62998d709e03) (w 0x2c92781c2111765 0x19442f64b258b22 0x2f560ee8bd49e0b 0x33a2783c2db04c5)))) (q (q (q (w 0x982784c59303ae 0x3c22117c2db045e 0x12545484f0b8266 0x30ac7504a919666) (w 0x1a4405e8a1f1382 0x2b8c38780fb100e 0x34dc5d085911b7e 0x76c2b184b91966)) (q (w 0x3c362c888f49857 0xdec08981e514ad 0xcbc3b989b894af 0x1c4434786450c8e) (w 0x1dce03a8c08865f 0x302623383d31a2d 0x72a539c37b14e5 0x2ecc13e4d17855e))) (q (q (w 0x3c461f188ae9e1f 0x2cc46d28af51e1d 0x369612f8263055a 0x3bba5a9cb530dd9) (w 0x18847054eef85f2 0xd2415086d10da6 0xc8c1a98b8916a6 0x2e145344e0b8226)) (q (w 0x3c1c38b8a9e970b 0x16444f886ec9e1f 0x44c19183530ac2 0x15840c74f138d9e) (w 0x21f40ee8a3c831f 0x1f5c5868d6506a6 0x16445928ed9024e 0x63c46a81df0ac2))))) (q (q (q (q (w 0x1b3c5688f130426 0x3812789c1130d7a 0x15846e38e0b0f96 0xc8c1a984b9074e) (w 0x144b981131d82 0x3c563288cda9c17 0xc7417b827d134a 0x1a442e08b5306a6)) (q (w 0x2ccc3f5881d0baa 0x12e41d385611376 0x83c4b981131d82 0x382e7898e0b03f2) (w 0xc7c76c8eef02d1 0x3c4e09a8c2a9ddf 0x63c45d8b25025a 0x204a78bc6bd000a))) (q (q (w 0x125c13180790116 0xa3400e802116fe 0xa843b5827d0416 0x187c2ea8a63084a) (w 0x1a4436886d30c42 0xbdc17c8b530692 0x3b04191831f06a6 0x1fac40e80050472)) (q (w 0x1f2c70284b91666 0xd261d385611912 0xb8413180790fbd 0x3c6603c8c1e9027) (w 0xc6c17b88130fc2 0x2d4c534835318fe 0xc6e5998a9b10b6 0x1f8278dc2e51111)))) (q (q (q (w 0x98c12f8f1b0466 0x2dfc24b88df02c2 0x18843b5820b0042 0x33342ea84250c26) (w 0xc6c34886d10ba2 0x8e41a48107022e 0x2ccc3f5881d000a 0x32243e58e050972)) (q (w 0x2322105c3a70ac2 0x17543488b5306d2 0x1fac40e820b03f2 0x12e41d385611666) (w 0x82e7058f1712e6 0xc6e04280790fb9 0xc7c5c482f91e1e 0xd2608989150646))) (q (q (w 0x1fe42f781df1691 0x26d42e083d1024e 0x270457385d5169a 0x12e45be886310ca) (w 0x1dae0fc85910d7a 0x190c0ef8b490be1 0x1c4447183d1024e 0x27b46a38b4d136a)) (q (w 0x1a4477d88170a0a 0x2d1c35e84b90ed6 0x1dae0fc85910b8e 0xd225a4c7170d85) (w 0x30da1a4c1130ed6 0x1dae5c4827d05ee 0x2a421a4c349134d 0x34dc4d34a9183b6)))))) (q (q (q (q (q (w 0x158c5998a1f100e 0x82c4b88349118e 0x4e446d420b8972 0x77c77743498faa) (w 0x25ac46a8127042a 0x44c568818f164a 0x113c31f4ad18d7a 0x3c1a6a3c5e10bbe)) (q (w 0x265a409c813010a 0xddc17c88131a8e 0x2bec18f8b8906e2 0xdc60898ec10646) (w 0x2b441b88215132d 0xa6c1c043718416 0x2bec18f85df05ee 0x265a1bbc2151a82))) (q (q (w 0xddc1c0c96b031e 0x2b463d685de9027 0x12e40c7856f1175 0x15bc78c87de8adf) (w 0x204c0788107022e 0xe021b8c20b06e2 0xdc61058371042a 0x15be0898b890645)) (q (w 0xddc08b8c1f0fb9 0x98c12f82ad0ade 0x265410a85a70636 0x82c1b88377922a) (w 0xdc63908e1c8417 0x82c35786b306ed 0x158c548420b9502 0x97c03c8c6286ef)))) (q (q (q (w 0xc8c57d8b310462 0x17aa409c4f91d82 0xe6c216839f1b2a 0x2a84131825f0466) (w 0x41c68188df02c2 0x20fa409c813022e 0x1e41304a918f76 0x1a9c2f68c630566)) (q (w 0xdec3b58c370462 0x1acc66885d48ed7 0x83c0f8876a99a3 0x351e67f870c8ed7) (w 0x2cca705c2b304c1 0x158c69b8eef9442 0x3ae277dc4b9118a 0x205c4e08cf9106a))) (q (q (w 0x17bc3e48cd29d73 0x175430b85c119f2 0x157c2aa8eb90bb2 0xe9c35e86b30972) (w 0x394a669c4950b22 0x3c1e5998a219442 0x334e25c8efb19a6 0x3c3e5cb83771191)) (q (w 0x7e41b9860b19a5 0x3c042f74373841e 0x9f430582b30caa 0xc7435382f719b6) (w 0x1b8c25c8f0f06e6 0x1b0c681820f03e2 0x3c4a1b9c4f90ed6 0x32cc2c88ce901ea))))) (q (q (q (q (w 0x22ec4b9856303b6 0x13e435e876b06e6 0x82c40980050972 0x164462a43738d66) (w 0x27b43618f0f19b6 0x137c34885c10fca 0x1b8c25c83a7151e 0x22ea669c6bd0d66)) (q (w 0x1acc66989731966 0x7e41b980f10226 0x1daa1b9c20b1026 0x288c5a64cd389f2) (w 0x264c4cb8a239ca6 0x136c67d8e609e03 0x4b450f89ed1c42 0x33a440388051742))) (q (q (w 0x265c2c88e5303b6 0x158c78083d307aa 0x340c4c986bd0972 0x33ec66988c099f7) (w 0x204c1b98cd392d6 0x177a1b9c20b000a 0x204e1918afb0df6 0x33ee10a8aa11b49)) (q (w 0x21403c839f1b01 0xdcc10a85a719f6 0x82e540820b099e 0x96a1b9c0851de9) (w 0x34626c0c23105b2 0x13c6e44d198d66 0x133c27c87e69b4b 0xec3d64e618416)))) (q (q (q (w 0x30fa3d6c5e10bbe 0x3bd636b82f319c6 0x218c6e483af1911 0x15843fa89b308ca) (w 0x64c09a812d0b22 0xfbc0028b250ac2 0x22a445086bd1cc2 0x64e10588ab0416)) (q (w 0x2cc461282b304b5 0x119657d832319b6 0x76c615813519d1 0x1af425c856301ea) (w 0x3832592c5910d66 0x336c13e860b0566 0xc7435382f705f2 0x83c592888b06f6))) (q (q (w 0x322644880f108ca 0x332421383cf082d 0xf8c2f882b31b2a 0x2afe03e8233157e) (w 0x2afc4018edf14c9 0x32cc445837b135e 0x133c6818c8914cb 0x64c45588a10d66)) (q (w 0x64e730820b000a 0xc8c17b820f04f9 0x32265c4820f863a 0x1dca706c1f904bd) (w 0x340c55f477385be 0x3c06209809e957f 0x38b2787c5c51d9e 0x3c3c54f4e2d8c32))))))) (q (q (q (q (q (q (w 0x3c3e0c98e610d8e 0x7642c885630e3d 0x21b443d83531dbe 0x85445588031c0e) (w 0x1f4044808f03b3 0x39840c98f0f19f6 0x4e4407420b8416 0x381e0c7894490f7)) (q (w 0x250a695c1f91a55 0x381e10589351c0e 0xfb411886570bd5 0x212426c4e6198c6) (w 0x381e5408e069093 0x225276fca910719 0xcba703c20b1c0e 0x250424a8b9507aa))) (q (q (w 0x1f3c4348b331a06 0x1fdc54a87a5143e 0x12e44da87fb0fe6 0x381c35e80050472) (w 0x82c2c889351276 0x312c0ee8878865f 0x3c3e078801f1aca 0x81c789c6910881)) (q (w 0x33e45be826904ca 0x3c3c50587e513da 0x2dbc35989b9017a 0x234409a812d024e) (w 0x155475c832f0266 0x157c2c88935092a 0x14105893b0d7a 0x1f2470242078972)))) (q (q (q (w 0x81c783426988ce 0x12e4681894104d2 0x24d449d88951c0e 0x82c4a2820b16de) (w 0x81e1058895180a 0x367a197cd031281 0x157c2aa8d110c86 0x141441c88051ca6)) (q (w 0x9a424a85c70fee 0xb5c43c4d9f926a 0x12045b68df903c6 0x8c4321865708fa) (w 0x4cc55c8d1111a2 0x2f1c4da83d1024e 0xcbc32c89350d7a 0x301a75cc9450b22))) (q (q (w 0xe846888d0b0c86 0x3ae43fb8d9f1072 0x12543718005128a 0x81c6028935065e) (w 0x81e1058e07112a 0x82e3598c2f09b1 0x37ea603c6bd1e19 0xccc1034c2f9b1e)) (q (w 0x2ccc5068ebe9b3f 0x216c3744a0d8972 0x13644248a9b0d22 0x381e359861f075a) (w 0x1af475f83d51591 0x3ae61e48b2a9593 0x81c5208d9f1129 0xe9c42442078472))))) (q (q (q (q (w 0x1b2e29986ca9093 0x21126cfc2091511 0xc1c7498209054a 0x1ecc43187ef0f32) (w 0xa9635b84df11f6 0x1f92422c1390fc1 0x1adc26f8a8f0602 0x23ee19b88a88603)) (q (w 0xa1a2e4c3d50b91 0x1e6413f428794fa 0x4e43ef427f8f76 0x2a044b94e93827a) (w 0x38142124f0f9156 0x371c36881e70f96 0x1adc1d38b53141a 0x283625c85611c0e))) (q (q (w 0x371c18485cf1d69 0xd8c35b8a7d1396 0x369278bc2ed0ac2 0x140c4da832b08c6) (w 0x372c2da44638972 0x28f26d2ce1d13be 0x28f678481d70d16 0x206626888191369)) (q (w 0x347c51e88e50d72 0x28f625c84f90ac2 0x63c3998a0d132d 0x206278cc56106c6) (w 0x118a40cc5610b22 0x1e743f9873301ee 0x1f7c78b801d05da 0x1adc78c8819132e)))) (q (q (q (w 0x4e435e856106c6 0xd8c35b8a3d027a 0x3c6e0938005040e 0x1cca78ec2ed08c5) (w 0x14cc048816f01e2 0x3c7e19b836312e6 0x16444f8c9f109a1 0x1adc78c8f1f1e43)) (q (w 0x1584002820706c6 0x35a278ccf1b0d7a 0x7746784f1b8b26 0x218c2a788aa99e3) (w 0x3c6445082071e2e 0x3c8e6b889709e33 0x3c9635b80fd1965 0x18c1e981dd1635))) (q (q (w 0x5a44dc8801110e 0x81c07881e71aca 0x2f1a793c3ef12be 0x21a428280bd1d42) (w 0x2a2454d87e50412 0x12e42af8f2709be 0x49c2c8895f0d6e 0x77c7868135025a)) (q (w 0xe9c1038f25118e 0xa9c2478c4c9e53 0x1c4470f8e050b6a 0x1f3c4038b5b1dc2) (w 0x287c3d2879913da 0x2ccc3f787e50fd6 0x1adc25c83a71e52 0x164410382ed12be)))))) (q (q (q (q (q (w 0x1fe446381df1e46 0x19647868f25024e 0xcdc4ca8717134e 0x26d2791c2071e32) (w 0x26e470e8e05138a 0x3dc07f81e70e42 0x2a0c6a14f298abe 0x350e17680c71507)) (q (w 0x81c07f83711e4d 0x3c8a1b8c55f12be 0x3c6678c88a90d7a 0x3442718c1df1c61) (w 0x21410b82630cea 0x28f409e81390fbe 0x3c6419b81270e2e 0x1adc09383631032))) (q (q (w 0x1adc40c88ab040e 0x1af4093820706c6 0x28f613f886a9033 0x3564786854f0096) (w 0x1ccc07b82ed0d6e 0xa1a791c56106c6 0x16fc585880707aa 0x222403181dd092e)) (q (w 0x23940ef8d6502d2 0x3dc7918f1f1192 0x350c785873301e2 0x1adc11c84b905da) (w 0xcdc2b0800506c6 0x3c7e113832a850f 0x1af410385c7050d 0x1af479188aa850f)))) (q (q (q (w 0x8e40028819050e 0xa1e78c85c7040e 0x269a40cc5931bad 0x3c9e35e81271e1a) (w 0x5a41b880631591 0x77c07880f709ae 0x12e41038d43118e 0x218c1d08c6e86e3)) (q (w 0x164433687111a16 0x190c25c8b971346 0x38ac4314ac99a22 0x342c38883710742) (w 0x196433685911592 0x34443218717134e 0x3c9c19b84b90d6e 0x81c40c88e31e32))) (q (q (w 0x2a044b84371850e 0xa1c454828706e2 0xdc63228a62850f 0x3aea3f3c3ef0fcd) (w 0x37221bfc16906fe 0x196c39a4ac98c8a 0x158425c86cf0b56 0x287c4f688070b6a)) (q (w 0x158425c84dd0fca 0x2a0c4fc4c6f8b22 0x1adc69c49f985da 0x1c843e18da49507) (w 0x201c78e81350e3a 0x3c5c703879d0fe6 0x1ccc07f80f70972 0x16d269cc3630ac2))))) (q (q (q (q (w 0x6140d04da59d12 0xd8c50687329c0f 0xcdc3654a0d8ac2 0x2d4c3458a0c9c57) (w 0xd8c00286b70972 0x34e2506c561040e 0x141038a0d0d7a 0x2d4e13c88aa941b)) (q (w 0x8e450686bd1e46 0x28361038005050e 0xa1c69cc2791151 0x383c1124287941a) (w 0x2284715896a941b 0x36261e88d889d13 0x38145ca83d518c9 0x2eae5d5893e9d77))) (q (q (w 0x3baa78bc6910e1d 0x271c78cc9ed0eda 0xc341d4878f0e3a 0x3c7617686b71512) (w 0x3132791c0450805 0x6c438884610552 0x1fec54a876310d2 0x255478489b50876)) (q (w 0x75c5d085910972 0xa426f443b8d72 0x29f450f830d087e 0x375442640298d6e) (w 0x1b645d4443f8b26 0xd543c6866b09b2 0xe1c21c85b10b5e 0x1ec450f86b7071a)))) (q (q (q (w 0xca43d089c71072 0xb5c1c6443985da 0x4cc21f446183ba 0x2ea62af87c08db3) (w 0xa426f84dd0006 0xe1a6eac6b7143e 0x20e46c747398e72 0x2d647758dfb10ce)) (q (w 0x1362784c71d0eda 0x1adc25c8e211e52 0x3c9e07b85890b1e 0x1fdc37b87cf1e45) (w 0x2c72791cebf07aa 0x1bc3d288391dc6 0x1cf455d87ef0fd6 0x38847948f271062))) (q (q (w 0x12e479181e70e32 0x125417686b70472 0x3fc07b85890b1e 0x38845a84b1d840e) (w 0x2d4609a812d09f6 0xbb46a7cd4f1369 0x832794c2071e4f 0x836185830d06be)) (q (w 0x277c26e85551d2d 0x1e3c3cb85051536 0x1d9638c8765041a 0x1982772c3ad1dc9) (w 0xffc3ce88351dc6 0x25942128615075a 0x367a771c8311372 0x20e43354d9f875e))))))))) (q (q (q (q (q (q (q (q (w 0x136430e82cf0fd6 0x26e44b284250f0a 0x3dc35b81e70e42 0x214c3f74f2b81fe) (w 0x214e17686b709be 0x3caa000c0011751 0xc9c13f8d8f06aa 0x1fbc3d2896505da)) (q (w 0x1adc26c87eb1072 0x9f25d4c1e71372 0x1e12795c2df05b2 0x36fc7754f2d859e) (w 0x189470a83869e5f 0x99415187bb1382 0x3bac6fd886b10c6 0x8e45ac8f2f0abe))) (q (q (w 0x20a414386e30d6e 0x4d438e876d03ce 0x81c07b80ff1e1a 0x2f1c2af8ea08c4b) (w 0x287c54a886b09b2 0x12e43ce87a30f4a 0x258442f8bbe9053 0x79c35b88290c4a)) (q (w 0x18961038f0d026a 0x3a847758afd1699 0x81c11c84b91b7e 0x774518846090bf) (w 0x14144038da49463 0x28c257ec7e5143e 0x27b47754a318936 0x204440287a51c2b)))) (q (q (q (w 0x1e9438e8f189e5f 0x2a243f787e50412 0x4d435b84b909be 0x137278ccf0d025a) (w 0x89c6d44afd95fa 0x36a6057832713be 0x1a6434a83010549 0x832152c2f11dca)) (q (w 0x137c53e8dd50752 0x17ca178c6b7143e 0xd7c21d430187da 0x79c4dc443b8092) (w 0x33b616b8cec9dcb 0x5fc3d88761035d 0x21a4210872c82ff 0x217c5d0896103ba))) (q (q (w 0x18941d383ad09ae 0x1c9c3b881e70fc6 0x6be10380f701fe 0x135c4b288291e11) (w 0x3dc35b82390aaa 0x108610381e701fe 0x3c22312c57f1db9 0x19142ce872d963e)) (q (w 0x8e42aa89b912ca 0x6a23b0c0bd040e 0x28f45be47e386a6 0x339452d86cd06a6) (w 0xb842f1485f85da 0x14322f1c375049e 0x18a42f18c5f05c2 0x143635e8d4e85c3))))) (q (q (q (q (w 0x3b8c5d445e385da 0x2c7409a81e71c42 0x3c407b880d12e6 0x347c2c4858f0472) (w 0x1af44b18b9709f2 0x81c3718d431192 0xa1c2c888ab0972 0x171c54088b8901b)) (q (w 0x1af440688531156 0x28f625c82070b22 0x1d9c5d382f10f39 0x3c8c70e8425017a) (w 0x8e424a83a90746 0x1af45cb885305da 0x258c2c786e30b12 0x12e410382870b22))) (q (q (w 0x1d9e09e87de85e3 0x2445468d711c52 0x2a360ef83370a66 0x25cc4068a3d05e1) (w 0x350c46488ab151a 0x13e468f84b9040e 0x25cc24a8b510b22 0x1adc455880d151a)) (q (w 0x13e468f85890b1e 0x350c4648963172e 0x164425c82070dc6 0x77459442f1850e) (w 0x28f61ea83fc901b 0x1e2432382c91211 0x4c41af83550e4e 0xbc47934b1d8092)))) (q (q (q (w 0x3a5a594c2070d7a 0x125c6258b1b1742 0x5a4442806303ba 0x1af400282f11aca) (w 0x77c6b8896f025a 0x81c79288c5166a 0x1c5419b8b29024e 0x8cc7064b51850e)) (q (w 0x1f8403c82391e3a 0x25bc5a880f1020a 0x23140ef8e311ae2 0xa1c38a84b9166a) (w 0x49c35e800505e2 0x3c94594812d026a 0x20a25a8c337040e 0x3024784879d1ba2))) (q (q (w 0x1af435b84b9092a 0x1cf403781e705da 0x4d4002812d0e32 0x8e41788a311652) (w 0xdfc39ec20701fe 0x3b2c19b812701e2 0x3c941788b511462 0x2ea65948133040e)) (q (w 0xd5401087a513a9 0x2a0c5d587ef06be 0xbb435b84df1e32 0x4b45a889d59e3a) (w 0x4d435e8ba905e2 0x8e410380051652 0x2c543ce4c098972 0x2c561d48f090ec2)))))) (q (q (q (q (q (w 0x8e425c84951812 0x1af400282f10d6e 0x81c594812d026a 0x34425d4cba916a2) (w 0xb7c16c8225069a 0x8cc130825f00c2 0x235471887d7015e 0x22ec43e81050116)) (q (w 0x3b2c6b88ba906fe 0xbfc19b8b511462 0x49c17882870e2a 0x81c7928b290266) (w 0x20a470a87e496a3 0x1af435b84b909b2 0x3c2450985b49753 0x3b1c452853712ca))) (q (q (w 0x1084509cba90742 0x1dc40f386bd0472 0x1409a80ff0e4e 0x7840478625025a) (w 0x226c5948133111a 0x229c518886d0e7a 0x222c07882f10e2a 0x2d4444882071e4a)) (q (w 0x27544534421850e 0x4b4143871516a2 0x4d435e842105e2 0x8e410380051652) (w 0x368c450473d8972 0x7e439e83a1074e 0x81c11c84b91e3a 0x4d435e800505e2)))) (q (q (q (w 0x10845a88b29025a 0x1d843e18afc8e7b 0x1adc25c8d9f0e3a 0x229c210873d0d7a) (w 0x4b4143871516a2 0xbc40028b29026a 0x218c63a49d5840e 0x22845d4c0291a22)) (q (w 0x1cf44ea8c09800a 0xbc425c8b510842 0x4b409a820705da 0x77462544219652) (w 0x35940b4888900c6 0xcdc1788b29024e 0x2a344b9849503be 0xbb435e86d911ca))) (q (q (w 0x81c6a188c91156 0x1b8c2108b970972 0x318a39ec0f1050e 0x17146d1816904a2) (w 0xe8445c8f29024e 0x3b6454682f109f2 0x350c46481df01e2 0x239445583370972)) (q (w 0x81c17686bd0db2 0x16d239ec73d0842 0x201c05e8e051372 0x1fac50f80210f9e) (w 0x12e426f8a891756 0x3c9c09681350d6e 0x1d924eac6bd092a 0x4b44ea83a9074e))))) (q (q (q (q (w 0x25cc39e8f27026a 0x1b6446488e5151a 0x10845cb88ab1a86 0x12e400286bd05da) (w 0x1b8c10386b70472 0x3bfa178c2f1050e 0x201450f8467000a 0x37fc24a85bd100e)) (q (w 0x368a210c6b70972 0x93c62b473d8742 0xbc413c47659816 0x133c1f787931653) (w 0x217a5a8c2f109f2 0x3a24170c2e11c06 0x222c7868135035e 0x2d445948891114e))) (q (q (w 0xbc414386b70472 0x1407e80f70d72 0x31920d7c591040e 0x1fdc50f87cf147a) (w 0x28f61d384b90fe6 0x13e462fc3ef0f25 0x8e43b08a1298eb 0x4d4393877103ce)) (q (w 0x3dc00280ff1e1a 0x22340f0808f0c4a 0x21b435c82ed0db2 0x31d444d85911462) (w 0x3c40d782f1099e 0x2ca444880fd1116 0xe5a0d7c287040e 0xea41d38625817a)))) (q (q (q (w 0x284e35b8a831abe 0x164435c83a71e31 0x357e13c88a69653 0x1d9421185531b7d) (w 0x1ae41e88dc91d42 0x3baa706c0bd0b22 0x1fec54a87a510d2 0xeb43b88e0d169a)) (q (w 0x30246cf8f190e4e 0x1b0c19b88911116 0xbb479282390972 0x3c3409681350b22) (w 0x26e457e4e0d8d72 0x367c38e80bd0f86 0x4d42c886b70972 0x2bf635c8f0d025a))) (q (q (w 0x145a88e0d1abd 0x6bc1788287040e 0x4d40968b14850f 0x164424a8f0d13aa) (w 0x1ae435b82390972 0x141038287035e 0x2d466df8ea0962b 0x2f41d684230e6e)) (q (w 0x367c78c8afd0ec2 0x4b436183371812 0x2c542c88f0d026a 0x6bc14382ed000a) (w 0x1adc11c84b90d72 0x2322143c2f1040e 0xa1c5a9473781fa 0x2d9c475428785e2))))))) (q (q (q (q (q (q (w 0x1d862c886bd0266 0x3a9a58acc5519b5 0x2c5c2804b6783fe 0x8041d38a86962f) (w 0x3a5c5a64c558d6e 0x284c3c786d50a0a 0x1adc25c830b1506 0xcec5b34a138d72)) (q (w 0xcee3f787e50f4a 0x3744710886312c1 0x13725b3c9b909b2 0x189419d4a85950a) (w 0x1e64185830d03fe 0x22ea19dc2ed0fde 0x1de41254625980a 0x380c62b86528ef3))) (q (q (w 0x141e88dc908b6 0x184441746539122 0x357e2a984d70e0e 0x36fe11583d50ded) (w 0x229237bc3d10ded 0x2db26e8c27d0caa 0x383632a847d0902 0xaf415f8b011571)) (q (w 0x2b2270ac6570572 0x3bbc2da4ac9809a 0x26e44038e529c53 0xf5463281e7143e) (w 0x12541348a3d169a 0x2be2744c3a70972 0x125c5874af980da 0x12e451084dc961f)))) (q (q (q (w 0x3a9e0368b789443 0x3156547869918a9 0x3852763c4b91e0d 0x316c6514e159c1a) (w 0x3b7615c8ab898b7 0x1adc10083a718a9 0x3bae1c88e2098ab 0x2052777c59f1a9d)) (q (w 0x1fbc3f58799103a 0x5f63ad817c9dff 0x154c37c8de709b1 0x5f60be87be9bcf) (w 0x366a3dfc3a71a31 0x193c2f84d198d6e 0x3c1e34f87029b37 0x2482784c6db0e05))) (q (q (w 0x19fa791c8930a66 0x27144ef4f278c9e 0x37a45914f298802 0x6a26f4c6b701fe) (w 0x17842ee80350df2 0x3bbe0998eee9e63 0x2c5e09a822b162d 0x140222ec45d1c4d)) (q (w 0xbb47774f33824e 0x191c3228f129e6b 0x3c4e74e87110e1e 0x372420f842316a1) (w 0x108e35c80ff03ce 0x2d461df81111e61 0x3aae2ee8eab0bc1 0x3cc61df821d0bc1))))) (q (q (q (q (w 0x2a8279bc05b0bdd 0x34d2550c8f90122 0x201c2da4d35877e 0x137455188149e73) (w 0x1adc53e8a1f1382 0x2a8e77c85ee902b 0x366a79dc5f918a9 0xedc5af4d9b87ba)) (q (w 0x3c9e24f8f2696bf 0x1b0a79ec07d1e21 0x3d066988f3f8672 0x9f27a1cea11699) (w 0x336c328864f086a 0x18c434f86db0dba 0x193c4d04f458c5e 0x18c6318827c9e8f))) (q (q (w 0x3b841148e9d0f11 0x1e943cc886916b2 0x108c5a687fb152a 0x1acc6f48727150a) (w 0xbb42c88b170402 0x1af4786812d0972 0x1c1c7a287028847 0x25cc2118de98aa6)) (q (w 0x3d044b68947126a 0x27ae16e89ea9e93 0x27b45a68e990e21 0x2c5c2af85550a0a) (w 0xc242c884230f1e 0xd4c4b986b905da 0x25ac35b82011e92 0x3d044b68947126a)))) (q (q (q (w 0xf4469d49478972 0x299c154817e9a77 0x31243c4875d1212 0x2e840988727000e) (w 0x75c21d835f06aa 0x3fc79285910092 0x27b47a1400781ee 0xc3405e878f0a0a)) (q (w 0xbb435b84b91b3e 0x5fe2c888f5025a 0x34fa3aec715128d 0xab433d49478c9e) (w 0x3a66347830c9a7f 0x1a3a69fc2b91a7d 0x2af41c48f43952e 0x3d2e0ee80709e93))) (q (q (w 0x177c207828b0d01 0x7b42e28d0b1b72 0x36f42e28d0b0d82 0x18a4267871503db) (w 0xa2c2ef440f8eba 0x15dc382475d9b72 0x27b43854f4d8db6 0x3d02385c6430fca)) (q (w 0x7b27a7c9210e2a 0x103c7a741ed8c52 0x1adc10087ec881f 0x12e479d89968fdb) (w 0x2aac2fc87ec9e9f 0x1fb638a86111e8a 0x1b6c53f8f4719b5 0x1fb438088c90d3e)))))) (q (q (q (q (q (w 0x3f438a84b9132e 0x1e645a24aab9e9e 0x8041d385d91042 0xc227a8c6b70bf2) (w 0x26e43cc8cd10d32 0x3a6c63280bd0fde 0x20ec30087cb1c0a 0x17e410083a71ea2)) (q (w 0x3fc35b80050972 0xd4c4cb8cd181ee 0x336a555caab1e9e 0x1a7c3668b330e16) (w 0x1fb438387010aa6 0x164435c84b90e2a 0x12e419d89e88e17 0x117a3f6c6b90d6e))) (q (q (w 0x27b45ad87110452 0x1fbc3f287a50a0a 0x1fb407f81e716ce 0x154c2bb899108b6) (w 0x1adc32c8f450e06 0x16441768b17131e 0x3c944608a7f0972 0x1ae4786812d0e2a)) (q (w 0x1a7c5f2899088bf 0x29fc22f87011e9a 0x1438a870b1182 0x315222fcaab1e4a) (w 0x1c2e25c85f919a2 0xad44028d3b00c1 0x3bc52585b50faa 0x1d5c0ca809d090a)))) (q (q (q (w 0x220c05882dd0196 0xd4c2c8871f03ba 0x1fb60ef8905049e 0x1f3c1c3823f11dd) (w 0x1fcc3fb87bb143e 0xf4c5ad8b4d0ff6 0x1adc26b89b91052 0x3c340968a1303ce)) (q (w 0x164417686b9162e 0x1a943f6423f8972 0x1b0466d81670d4e 0x1944078823f0d86) (w 0x2284093812d1426 0xbb47868b17049e 0x263c48288c111b6 0x117c1a980490e16))) (q (q (w 0x2aac35c85911e4a 0x117e00287150972 0x2d6c32182270be1 0x2d34347871107a2) (w 0x1f943d2850513da 0x2cca385c5910fde 0x12e44a2870b1bd2 0x82a3f6c93b0e2a)) (q (w 0x1a7c2e082271746 0x19441e88cdb0be2 0x7c101824f1e52 0x282c6158d6d116a) (w 0x3c343858135025a 0x1af43f689450b22 0x24ec5b786b30bf2 0x1422f88ed127a))))) (q (q (q (q (w 0x1c5420783ef0972 0x82e38a84cf03da 0x116c38186db1d61 0x4d45998c650aa6) (w 0x29fc4978f0d0e16 0xe9c48e89290e2a 0x12e46a188b30d7a 0x37ec4148b5a88bf)) (q (w 0x2f9c786813503ce 0xa8407f80f7125e 0x117c1a9824f1506 0x2474474892909f2) (w 0xbb435e83a70d6e 0x246c25c8d431166 0x117c0f6892688bf 0x103c26787150416))) (q (q (w 0x381474d8c6483db 0x17e425c87d11536 0xf4c325420b874e 0x265c2fb8efe881f) (w 0xf74747445f934a 0x25cc4d0869f173e 0x184438089a5132e 0x13743f7877f08be)) (q (w 0x1a3a3f6c6b70972 0x13743f289ed0b22 0x8043fbca850972 0x2282477c6b70972) (w 0x23bc4f4c96b1a62 0x22aa3f6c7ed11df 0x1f5a509c9731a62 0x6400a88a51a62)))) (q (q (q (w 0x1147244a83801e 0x7743bf8b9f0496 0x1427e8ae30ff6 0x17dc16985910402) (w 0x2d542258500808b 0x1146e4804f009a 0x1162c8800505a6 0x13e4b78d31114d)) (q (w 0x116c50989e9008a 0x12e407f80f71506 0xc1c10089e88897 0x1fb43f783530f32) (w 0x1adc25c844b09ba 0x1adc25c87f68897 0xa7614e819e8fdb 0x154c2bb857f0895))) (q (q (w 0x184422f444b83da 0xd4c584445f8e0e 0x13743f7879908be 0x117e47786b70972) (w 0x3a345a68ad308b9 0x20543bb87f3106a 0x1402782d30bee 0x80425c855f0aaa)) (q (w 0x399a22ec7070c22 0x17dc1c28e270b66 0x30a4027804d05a6 0x16442aa8b4d136a) (w 0x1426f83ad0972 0x14144f688391536 0xc1c3c787950f2e 0x12e4100845d06a6)))))))) (q (q (q (q (q (q (w 0x284c4f483858d6e 0x117622581ed08be 0x1c0c30886cd0861 0x141474644318e0e) (w 0x205c22fc1e70efe 0x1146af89b91042 0x164421886030c8a 0x1407b80ff0972)) (q (w 0x10c62fb82d30402 0x122c3228e2f0cd1 0x16442fb82d3008a 0x20ec3d98386808b) (w 0xd4c02284d70b67 0xb4c2fb8a130862 0x3fc25c89e9009e 0x49c561404581ee))) (q (q (w 0x112c022845c809f 0x2322022c6bd03da 0x1e64100830706c2 0x76c1c744318fde) (w 0x264c46082d306c2 0x10c63f787bb0862 0x31c45d8d311115 0xe12063c4b90862)) (q (w 0x1ae410087ed0aa6 0x1140f680c713d2 0x3b0c69888ba818f 0x11602280c701fa) (w 0x1160228f411241 0x35406682b105cd 0x245c1f18e3c818f 0x2ef412580630832)))) (q (q (q (w 0x1e3c3ca81df0a0a 0x2a2418688e50742 0x301435e82ed0db2 0x14cc48c86b70972) (w 0xb4c2fb82011156 0x1b8c5cb899712e6 0x30a43f48c228563 0xbb458b817e870b)) (q (w 0x157c2c886b90972 0x2664225c2010fda 0x112a22ec0051326 0x164410085f7070a) (w 0x1422e86b70d72 0x41478887d48fd3 0x220c561801d011a 0x49c096855f171a))) (q (q (w 0x236c26e84df1462 0x1b643858f0d162e 0x1adc25c84cf05da 0x25ac29985910d72) (w 0x1422e87e91142 0x1fa63938ebc88bb 0xcb2158c45d0561 0x230c225432d8862)) (q (w 0xcb479288b71182 0x1140f684b90562 0x2e7c2898b688563 0xa24184432d8452) (w 0x12e458b87271d7a 0xbb410082d30d6e 0x2e7a218c6bd065a 0x4d411584390eee))))) (q (q (q (q (w 0x163c2c48ee303ce 0x1b8c25c86bd0862 0xb4c00280f701fe 0x10e64cb899f0bee) (w 0x28ca225c6e3172e 0x8a40ee848d1d7a 0x26e45ac88851686 0x79c39388291586)) (q (w 0x3c3458b84d7024e 0x1adc25c82ed0846 0x164407b80ff01e2 0x1c470896f0a66) (w 0x229c4cc80050d72 0xdc632383708847 0x17dc10083850861 0x142c886b70d72))) (q (q (w 0x108c218c0ff01ee 0x49c56188828847 0x1b6478688db1462 0x22842c8853305da) (w 0x1ae4211896b1326 0x7b415880f10896 0x17343964045808a 0x122c322817f0b3a)) (q (w 0x3c6409a812d083e 0x12e46cf8f0d15fa 0x249c495891d1252 0x24bc35c84f917ce) (w 0x49c56188768563 0x3c344678a310847 0x224c79182ed0db2 0x1ae415880f10897)))) (q (q (q (w 0x2484495892f17ce 0x1160f684f9008a 0xeca158c2a114c5 0xc09680df02fa) (w 0x26b450f802909be 0x1af436c8d4306aa 0x32d42af8dff05da 0x1adc56584b90d6e)) (q (w 0x36a43ef40df85da 0x444082879d0fe6 0x49c0968ac30052 0x1af44b184b91a9e) (w 0x22244b9808d05da 0x258c58b80df03ba 0x12e46a188c905a6 0xbb435e86d911ca))) (q (q (w 0x137400084de8053 0x635b8a1f1baa 0x177c32186110ccd 0x2a140fc85c51a22) (w 0x20d41c685af0b62 0x163c2c480010f66 0x22ac29982ed0052 0x25cc4b1899f05a6)) (q (w 0x1b8c25c8a13172e 0x602285c70d6e 0x21c03d8be90fbd 0x2222014c1df02d6) (w 0x23945188d4f009e 0x2222027c6bd0db2 0x37e09381dd1586 0xe0a027c2ed009d)))))) (q (q (q (q (q (w 0x15fc05c80a704e6 0x295405d819f038e 0x1ec3ef81810532 0x2464561816b010e) (w 0x17145a840a783be 0x29c09c813d0fbe 0x17146dc40a783be 0x161c05386fb06fa)) (q (w 0xbb436c88e5009e 0x22ac46485330d7a 0x3f45098b9712e6 0x114371800101e2) (w 0x2c7c5ac4001925e 0x3af432382290e22 0x4b45d4404f8e4e 0x12e41768f0d162e))) (q (q (w 0x142c886b90b8e 0x2ee70a8d10814f 0x233c53a817d824e 0xbb436c82999e1a) (w 0x1ae427c80a71126 0x73c05d40a79e4a 0x77c0be8f0c8767 0x231400388e102fb)) (q (w 0x13e44958999114e 0x117600280fd0d72 0x1407b80ff009d 0x1ae458b404f8b22) (w 0x338c614448d8b22 0x123402786070c0a 0x1ae435b84b90606 0x2b24388404f8b22)))) (q (q (q (w 0x14144f68b4d136a 0x12e402783870f62 0x1407b80ff0d72 0x2482027c2d30b22) (w 0x164422e804f0896 0x13e05380f10d72 0x90c05580bf0719 0x271c5de82ab0f62)) (q (w 0x191c1148b590f42 0x1c9c3908ebd0e92 0x2ae18280a785a6 0x7b4022804f0001) (w 0x32d43428a148003 0x49c5618878808b 0x38fc65988b4809f 0x22bc49d83e30d66))) (q (q (w 0x2340f18ac30176 0x28c4468812710f2 0x13e426789fb1e1a 0x1ae42c8894111da) (w 0x22545288895128a 0x13c46840bf926a 0x16444fd8f0d1462 0x3c444a8a510d72)) (q (w 0x25144a08935017e 0x316a000c1ed0002 0x137c1d08eab0012 0x190c6d78835143e) (w 0x13e47a785c51a22 0x17ec35b83ef0972 0x3462027c9a5092a 0x385c4dc86070d7a))))) (q (q (q (q (w 0x3a6c70283fd03ce 0x2acc51685b509ae 0x36bc41a8837107a 0x10e42e38d110c86) (w 0x12542fd80050972 0x3852027c04f134a 0x14d436181df02b2 0x232468f86c11a22)) (q (w 0x133c79d8997017f 0x1cc41f784b909f2 0x10e2155c9a5092a 0xfbc27c84cf017e) (w 0xaac4d284950e62 0xe9c75d404f809e 0x287c24a84b90bea 0x2fe4048ab3100e))) (q (q (w 0x3882027c04f125d 0x2c5c523812d0c8a 0x15541768f0d13aa 0x264c510849505a6) (w 0x1ae435b8b87131e 0x142c884b91e76 0xc0e40c88e08557 0x17ec24a82d3148d)) (q (w 0x59405d83030897 0x3444361864302b2 0x11762c884f90d82 0x13e42678c5f0556) (w 0x12363668a3a8557 0x3aaa155c2ab009d 0x1cb6004859d8792 0x1e4a3a4c00b0b39)))) (q (q (q (w 0x1e4e1f784f9099e 0x207c2eacf170ba9 0x8041d3820b10d2 0x1174105cb871326) (w 0x1ae435b89990b22 0xbb475147ed800a 0x20141ea8a1f09b2 0x12e47298a23100e)) (q (w 0x1fde00286b90d6e 0xf5474d89c51699 0x1554134842503ce 0x263c3fb84d70abe) (w 0x17ec00284b90862 0x12242338bd287ab 0xf543f6481587a6 0x13c155879308ba))) (q (q (w 0x1e64591806e8557 0x10c3f78741054a 0x137c40689b9136a 0x2fc40a8a3d1756) (w 0x1ae425c85f5074e 0x28842aa84950b22 0x206446740bf8d6e 0x1b0c0ac81650176)) (w 0x2fc0acc9270d82 0x24ac48e892909f2 0x59602782ab1e7e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9334863241594775707720),(2,67),(3,172883050780666912143108040207278534811669),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(20,35893415689915194277659305761903378558),(21,124521868339641412000743429),(34,2576158206761961935252237272219668),(36,69823015329823),(39,42540427909012658523077785001906479157),(43,4016352904779426658705620790739079),(50,1630375),(75,1139534965237235890),(79,77682782100701645718757512),(83,11601929382710443779676135111582516198869001355268),(85,11601929382710443779676135111582489172323434807300),(93,8855468597353735512214),(94,1842008532686258180),(95,172882219891462709548384630513778383192084),(97,7748447747163028619411),(98,170434436710450),(99,594274089346039146732810502280),(111,534850851360473661427392192535),(113,4686022498754260336672),(117,12081062043),(172,42540164173311301677544239703762837544),(173,26390829465622),(178,42540427909012658522902143516121931796),(190,39881485075233109828080494610169389141),(191,1416257950998200935389636271341485592462655494),(195,66196437058138960729112723),(196,4503234731298638596562915014361230),(197,65289410679057359553347729),(199,572025877991956553),(201,4624845006277166691098761099911220),(210,7564052382712339865754),(214,122610379243678),(215,51081801829151545802530837),(217,67405731857672160349945996),(233,35666706271399372849913878),(234,1585318750780121105),(236,311729224015017293536253157953216593977429),(243,15089819494550180372486),(244,118210990121107),(245,7969961830873889407109),(246,9335137967774550909013),(247,76170665509897843189719195),(259,6235476935654773530676),(261,179610149009811268615412278423906327186791298966659113),(262,6247705149970195509013553187291140),(263,56826302738953897734586516),(268,125909249663140),(271,810742502202318980),(272,1026915284316102788),(273,1026919682362613892),(274,1026919682631049348),(278,1324083581899038726),(279,8892159402078049992839),(283,990910679572062229),(287,21103644598786671139345516397706256425),(294,95668787273862),(295,1139514621251829917),(299,9445872501803636400285),(307,14429888665),(308,38387564205347329960124484),(309,13490364569),(310,307041168527758110209454997532),(316,17181253785),(318,102266259734690),(319,71946818278980552561635438495902351366),(322,107598678058756990325727277),(323,761166618121920597),(324,20737130544),(332,2676401158032031067524771494588862771507740700),(334,71635791567149200395419796),(335,109413085282471),(341,42540427909012658522902143516121931817),(344,433311053604868139712348897324),(349,93702007941310781935829010),(355,14610330271413866733609),(358,11363757363134139375652),(362,4169450589554852831249),(368,105324997999966684317392282875590472871291533148299136096914259974),(369,9445872508950126370961),(376,9482387620504831451221),(382,102266662445202),(384,71939425159275335990427782),(385,8855148785700199637045),(387,1387141674136010772),(391,309520072839532967774004936736),(393,102266997989525),(397,9297920205609078169724),(402,20804059158),(406,4353940563682241404969),(407,1139511872875003956),(413,31149669903567528281590387330594666961879137665030),(414,15385134029617613914138),(417,1135011022027194523),(420,68914417101837637952241694),(422,131957435981998),(423,124258908332187),(424,75564874335441879278280861),(429,14906410421716219543593),(430,14020088509750529450013),(438,4686036009553142128669),(439,140751918243993),(440,2576145827664243249198766473297964),(441,7379458821943284801608),(443,4169419070955470790685),(444,9445872508950931742893),(447,455613017476545896048858038288),(448,8412616086263217971285),(450,314472437570291788827159412772),(453,107598124629397786098835497),(459,27381235811),(460,887298196832829572),(461,896305396087570564),(462,950348591616016516),(463,124804368744580),(472,309519165886913825475666452512),(473,8855468597353668329505),(484,954875284611965060),(485,1026932878649892996),(486,1026937276696404100),(487,1026937276964839556),(491,1468216364308684806),(492,1468220762757849094),(502,963883583378350214),(511,126034501659974905484714052),(515,7674552683927042113669),(519,110620845065358472718639150),(528,1416251145350720539753141331417346542980448262),(529,4381498177065304712005090233475088),(530,15053020595190753755202),(532,923326993851793540),(534,932334193106534532),(536,314470925859524865888274948117),(537,986377388634980484),(538,119860593524899),(540,5132014168467119424545386320437269),(541,2576143350272306405121632676077590),(542,972895727079120967),(543,4353823461295635292182),(544,32519705027659348935003224510071125509804759826468),(549,4685981961959567335465),(559,39556493720872617302745127685722510382621715103765),(560,21475762193),(561,465557787926220243998034546906401687617540),(562,76471347307688872708948116),(563,15237582624165011775561),(566,14094343866455941890142),(582,1153060607592718397),(584,111225344855152481960271920),(590,900803498021822473),(601,131955422724240),(602,14967029918),(614,981902380739747986),(616,14020097521899197399100),(621,1531274456545656852),(624,27112800355),(639,414375150210121760),(642,3383639),(643,103367511432038388318232598),(644,1585329197550215200),(646,423386199433297942),(648,2576168112700828905866535981408297),(649,2548009),(656,118211795820694),(670,129661795582611912733114394),(675,6789122479188201340937),(679,210015244755031),(685,102763306875734995457712201),(686,262471398990104467994314973190),(694,10920940892388331790341),(695,55617266207344130883035289),(706,623987674226953477864749039769),(709,14610393321811133169730),(710,1585317102317994015),(718,5132016674573996467982646822371460),(723,1031423831812808851),(725,1720444885033402455),(726,129757741613093),(729,31435797858561011438977065),(737,138554573168781),(740,17614096576439607659686152916426702852),(746,63477857651021070496105988728384159780),(753,423386199433322518),(755,7969930299079092543621),(756,2353026940507877404979661744947236),(772,76171182140342292813521032),(773,102266125492391),(774,963883583378350217),(775,594282856124500891624589729940),(785,13429734148748914294828),(786,828748103611383836),(787,307042076661112988414421516332),(790,1085493419445756077),(792,9335137999111840972962),(797,23689920544),(798,1080994217999302828),(799,1135039063399170220),(800,1135037413527748780),(805,1648379043718479918),(806,1648386740299874343),(809,23386847551930819550457481494677482913726862508036),(811,131957436039342),(815,4685981949314579611680),(827,7342614857994644135988),(839,210015244501043),(846,815235655193903188),(866,140751985352857),(868,140751784026265),(869,140750978744473),(876,531472590490189855),(880,138555311210682),(882,7220847341088565082198787138027581),(888,309521885896220996390659399721),(890,1441184868859117585),(891,7342195999587315269654),(901,187475256074322),(904,210015244632158),(905,572017632124207136),(908,1751936540138848260),(909,562996686222671901),(910,1769950938648330244),(911,51683221012512),(912,1787965337157812228),(913,4279914870218672078880),(914,1769972931565568044),(915,1823994134176776196),(916,3318039),(917,17181614233),(918,5132016674573996467982646822371463),(919,15237560077027937501210),(920,391859902194556957),(921,4612100396326377136148),(922,37783433354950489835978772),(923,702630816807034901),(924,4169450606598088523824),(925,1765472634030112814),(926,15369273413),(927,3318025),(928,3350793),(930,3318029),(932,5132016674573996467982646822371475),(933,3481873),(934,14352044320389790793794),(937,3252503),(938,6287839156975629498297256259928068),(939,1139543212849496240),(940,3350807),(941,3186971),(942,8707894651362471190696),(943,14563328084),(944,572017631654723615),(945,3547423),(946,633901773564526870352671031453),(947,5866753749205551972478),(949,5131979528513766957811347611689113),(951,14020088513050675388461),(953,52292277418492987725455495),(956,13023869716791220797448),(957,9335025395925070807187),(958,2695465),(959,3547433),(960,210562785706064),(961,14499618272979467206722),(962,1783483730447679532),(963,12876304794493026664514),(964,1819512527466643500),(965,1842030525603495980),(966,14942340130748496445506),(968,972895731307806868),(972,3547445),(973,2924855),(975,14496899225),(978,3547447),(979,118211258949768),(980,126035018231867610875183154),(981,1585336893929947165),(982,8449626715836416032917),(983,756685010740740136),(989,3547457),(990,314474553411886589506170372156),(991,267426484283635822124312633364),(992,2150183033198643116711202311913476),(994,3252551),(998,3023177),(999,3481929),(1000,3514697),(1002,1026900988382969956),(1003,900800198816596040),(1004,14610298737421724516418),(1005,954843394345042004),(1006,1134987379439861884),(1007,80273342496894),(1008,1080944183911415920),(1009,8117288054694178029629),(1011,963886880839106633),(1012,262463237855265752722788368388),(1016,12544240880419607183380),(1018,572025877991956550),(1019,2576145826152569452340565527404565),(1020,1134993975838171159),(1022,963850593599782998),(1023,14429790361),(1024,1135017066924834897),(1025,83572682702980),(1030,193521630560273),(1031,810728206269186100),(1033,77682818994166703393636500),(1036,47834460495903),(1037,3449189),(1038,3481957),(1047,107598382910851808959569961),(1052,3481969),(1053,126034354072493372836585513),(1056,124826092412252981700476978),(1057,138548934582325),(1058,72541415930626955229036656),(1059,68915560935102388437680265),(1060,2353026940507877405003853953908809),(1061,563012082606710825),(1062,170430141186079),(1063,63145550647122476797166260155119534116),(1065,35666447994456647674282004),(1066,14131746256411572232214),(1071,191585055290427933824573179684958472154403297990688774),(1072,623994626029900987564490457236),(1081,54710129053215347442876561),(1082,633901773527709959895014596805),(1085,54407528636407517608443956),(1095,968366839288701063),(1099,972891882614497416),(1100,3969700083538891580488533408245047315499696164),(1106,119860593524888),(1111,68916741666347340694462600),(1116,1026930674659663941),(1125,4612235521359910010909),(1126,968358042658701342),(1129,689133764974657566),(1135,14496997529),(1139,14295670937),(1141,210015244632095),(1144,98966516506685),(1146,4686004471161141501974),(1147,1878069770868924493),(1149,138550881624188),(1151,15385147558010427047996),(1153,68727664967709),(1155,12544348983853429989396),(1156,69826370732063),(1158,7047444454062500708488),(1159,940942028867007175288410374204),(1161,623994625734856653080328503432),(1167,4624934140076169162931527503552660),(1177,262468981064678267941168398340),(1183,12101573076290862874632),(1187,132506319446217),(1188,31435465871218028027576328),(1189,21475328029),(1190,8458230325794783761826883509592132),(1192,1080994217999302821),(1194,4685864851872420192278),(1195,636377653200402804079133630633),(1196,572017632124469280),(1198,10921224649951651635236),(1200,210015244697691),(1202,15053052129185043718210),(1213,981901280825409620),(1219,981902380337037398),(1224,1026940575633997924),(1229,1080983771162443888),(1232,119860593524862),(1236,175925887229981),(1237,14430150840),(1239,6936804533563372576901),(1240,1720444885033467998),(1241,210015244755038),(1242,12618104422856248696854),(1243,6383316631413488566420),(1244,15053020596840490975298),(1245,4612194980716322824228),(1246,210015244501075),(1247,977397681265107096),(1248,3416421),(1249,13171484235866900856912),(1251,3383607),(1252,210015244754975),(1253,3416445),(1254,1387177412491911188),(1255,37783433390988083552026704),(1256,4612235513113573171232),(1257,7564052382712138514580),(1259,15973376166),(1260,227057674731542),(1261,188574767759382),(1262,1540282755446104086),(1263,1540282755446382662),(1264,77380587570808037050065044),(1265,170432221585430),(1266,170430141210655),(1267,105015374364819),(1269,72845455265533977341075592),(1270,3383679),(1271,1135017067729715261),(1272,4686036008453630820412),(1273,56826191963905616159858828),(1274,7822108621017824526366),(1275,66499000599473590939918484),(1276,562996688168853533),(1277,69824827531295),(1278,7969952822025367224453),(1279,2535603292889062655211326757535792),(1280,2535603292889062664220725840937040),(1281,14496997545),(1282,977380080823631924),(1283,119307279958088),(1284,14563311688),(1285,6896583820305423996690734640431124),(1286,564556275143456272935235666085),(1287,3121473),(1288,277332120402534598015944507438),(1291,125908511432872),(1292,4612235486722340978717),(1293,2548021),(1294,881448370657337257603008897060),(1295,3416405),(1296,314471832996633953728981442580),(1298,1544786355409256480),(1299,9445872502353392214173),(1300,3137845),(1301,124259243991206),(1302,3514721),(1303,423388946534629408),(1304,7584071697),(1305,423382349464862752),(1306,2629941),(1307,972895731106521238),(1308,3449173),(1311,9335025395928628043977),(1312,101715093651496),(1313,981897982156251301),(1314,2810177),(1315,38387564232378274579873840),(1316,4612235509262530633757),(1317,57429843203460139597349006),(1318,689132662241525788),(1319,25994340227052891329839108),(1321,7969952819276588228756),(1323,5132043907440438895658787702775953),(1324,3137905),(1325,9445872508951536042172),(1326,689132665060360244),(1327,8855126288044705611828),(1328,226505704210464),(1329,262470492037476332793191841836),(1330,189339001160429349436431373363776165863216685788078100),(1331,21475229727),(1332,114852565098911132782731356),(1333,344405636788797412577180640848649682845841),(1334,9445872513898734067869),(1335,65287861030954679275782280),(1336,9335025395928627650708),(1337,9334881263145278742681),(1338,6198831172421740118044),(1339,23689822240),(1340,51682415607840),(1341,124259243991208),(1342,3416373),(1343,9445872508949925167261),(1344,13490266265),(1345,1153041365200371784),(1347,287227781813447336650000859156),(1349,119307279974472),(1350,7416352313389977116798),(1351,2353017036080758018233946767392788),(1352,3023169),(1353,7969961829224622055559),(1354,3514711),(1355,3137857),(1356,35062243352583761979244564),(1357,3514709),(1358,25692699239112873404039188),(1359,17181352105),(1360,828755251108716616),(1361,131956563361958),(1362,101715094257704),(1363,1720444884563509339),(1364,9335052421375286984858),(1366,77380550699847784177729740),(1367,1130522268155822230),(1368,828759099801927815),(1369,3449161),(1370,9224371956933029240979),(1371,115465033918165533688782870),(1372,15369552038),(1373,2353017033360195295243216618029064),(1374,571990141380640800),(1375,626466576472445264906278723716),(1376,4279914870218672046100),(1377,65289410566464070132859025),(1378,67102393444997844392067102),(1379,14295572633),(1382,1441214007192395808),(1383,15200626083974682902576),(1384,69219342056131922356371588),(1385,1657386792460812336),(1386,7969822190145161560073),(1387,124255954919495),(1388,124252263604263),(1389,15167725703),(1390,846777897163235461),(1391,38388006981251042021621798),(1392,116560648372276),(1393,4685887373722203504672),(1394,17181630677),(1395,3449175),(1396,27649286173),(1397,15167512647),(1398,101716705206406),(1399,31435539712241367020765192),(1400,4686036008453496340512),(1401,9445872513900143747260),(1402,1022420481855627428),(1403,31435797822528365793714184),(1404,99136086640974748669255697),(1405,1022418282630906004),(1406,21103644618593711767934122093166632980),(1407,122609909481627),(1408,64684874009295898050478222),(1409,1031448573777617060),(1410,1017933926738911410),(1411,2576175539736601708340870654853168),(1413,31435465871218028161794056),(1414,846777897163399315),(1415,12101532526851450544145),(1416,10604445729),(1417,118759336771736),(1418,14094330355657059778654),(1419,35666780058375668963287047),(1420,3137879),(1421,31435539658194323000000520),(1422,21103786607840337021392005138395316228),(1423,3137847),(1424,572024229193990182),(1425,93091568209844249846513669),(1426,2576128494387888588602728654282773),(1427,1139531116677685405),(1428,2576116109848970642566605948911636),(1429,9298240002969432588484),(1430,7932901679850289528979),(1431,1080943083862237225),(1432,1139514621721690274),(1433,12544240884268099321929),(1434,1080950779504418839),(1435,3449129),(1436,68915560935102388437680260),(1437,89464348029142593159110694),(1438,65288783476248604302254213),(1439,13023964333070359429180),(1440,37783433390979286519218208),(1441,131951059410985),(1442,1387172460931489828),(1443,9298185943824139460677),(1444,16913399992),(1445,940937195820136431177092005973),(1446,1540300897388216390),(1447,66497856797758229383905413),(1449,17181253758),(1450,89464680070535919931039782),(1451,968373436358566035),(1452,170432825565222),(1453,170432825540646),(1454,572024230804848671),(1455,1139536614974398665),(1456,8855464086055177527368),(1457,1139536614974398628),(1458,972895727079120979),(1460,170432221585446),(1461,1080961229026295973),(1462,8191138083033805144206),(1463,8412616116498780954676),(1464,1080947483116707881),(1465,15973785798),(1466,981897982156111924),(1467,7969952822021810364549),(1468,12101573059248231096328),(1469,125355601207437),(1470,210015244730462),(1471,2353017036080536666313911580565512),(1472,4686036009553142448160),(1473,14430052536),(1474,63145550647122476797166260155119796292),(1475,1080989261941514281),(1476,851279847053607069),(1477,940937193163764738970587004988),(1479,34156213156234434437316640),(1480,34156139369258139599110176),(1481,34155881060794063376662560),(1482,99136086627470547662479430),(1483,141295700902000),(1484,75566055071195379098968221),(1485,35061985075642132422959124),(1486,2353026940507877404997256078737476),(1487,10920981453922841731110),(1488,572022029969694752),(1490,11843318661460032618513),(1491,170432221863955),(1493,2353039319907679890928203699748872),(1494,14564368470),(1495,109960827379793),(1496,66497856775238581375606917),(1497,1139536614974136484),(1498,12544673243026466422804),(1499,12544308434414017814596),(1500,228702445502496),(1501,2810165),(1502,3481897),(1503,1531287651087982660),(1504,29058531360),(1505,4685864854623749578781),(1506,38387674840774673277624340),(1507,1540300897388240966),(1508,1153038616421261446),(1509,846776247694557221),(1510,122060220833942),(1511,972888029558087749),(1512,1080995314088083621),(1514,193520221102097),(1515,14295834808),(1516,1031448573777313925),(1517,572008832944046102),(1518,14020088513050675347509),(1519,1153060607593251003),(1520,66497856775239681491239059),(1521,14020088509750529458227),(1523,117659019239464),(1525,1134992876326592597),(1526,4868288396625371420215267113943176),(1527,176477790928928),(1528,50582903980064),(1529,46734613282845),(1530,14429913241),(1531,9335025395928627847325),(1532,62870046267194771252543621),(1533,61150491679154695724429164440912732168),(1534,4259921471595861738615137882067529445834866732),(1535,132505581248678),(1536,14295695513),(1537,9297884180111063744540),(1538,13490389145),(1539,69824827531286),(1540,1695029515147979899784937965725901622322806790),(1541,132504440135849),(1542,999919528296767689),(1543,122060220833993),(1544,4686035962269914054678),(1545,194072325898262),(1546,1711506404651393084),(1547,4624934147632914851794182187778205),(1548,1711436585663029340),(1549,7969961827575153287318),(1550,1711436585662906427),(1551,828755251175686279),(1552,307042983687519092713074475052),(1553,13134604256868827963428),(1554,1139542110049312935),(1555,1720563082667417622),(1556,1720444884563615838),(1557,1416257952659837384263596815718697178224541702),(1558,107602773289988398068310052),(1559,61146779975907051915234803731243515908),(1560,1153060607526084765),(1561,108312969494662),(1562,175930249535520),(1563,6936791021115223023769),(1564,63145712906401119509957550318031568940),(1565,1720444884832141391),(1566,13134604256868827963460),(1567,1720444884563640379),(1568,1085485721589112977),(1569,65894390187793823386845316),(1570,2271899778577775274351287710793772),(1571,1837530228068040750),(1572,1819512527466668073),(1573,31435539658194322865782792),(1574,519972560421519405021911862392804667146284),(1575,2150158272886700134584118252052486),(1576,12544308438262912557124),(1577,76473265944715673285705885),(1579,77380587593326033978753186),(1580,68916741670855888258367620),(1581,8818561598410118725766),(1582,1153060606586691772),(1584,138549069316191),(1585,1017931176953036934),(1587,8412697195593711812805),(1588,564566552341255224669725327508),(1589,14942434715137905098818),(1590,121501403971616),(1591,38388006981262588705939476),(1592,210015244730478),(1593,120960709206164),(1594,1153038063040651337),(1595,1139543210634682525),(1596,508958439838654496),(1597,1585335794620080160),(1598,193522435866653),(1599,103366442524835),(1600,1765458338164301830),(1601,999917328065151126),(1602,972895731106103431),(1603,972895731106177159),(1604,55617266207346879662104724),(1605,126035128889807458127224900),(1606,126034796825896133218549828),(1607,4624854909797813294788254985568404),(1608,65287861030954679141466247),(1609,531457744734257174),(1610,544758000333999643855835906182),(1611,7969930301278451204229),(1612,209460992016416),(1613,7969961829225025052831),(1614,7969930299079226695815),(1615,68916741666347340694356100),(1616,7969916788280344584325),(1617,124258102870150),(1618,8892303531561723240583),(1619,1589821251701473300),(1620,72543777397622658661744776),(1621,972891882211819653),(1622,68916741666351189388239046),(1623,257522057164172478927826354196),(1624,7969952822025031950483),(1625,4685995460113461387284),(1626,35062317171088003927638036),(1627,881448370657337264749968695332),(1628,15385107021765288763460),(1629,138555311235258),(1630,8191327264454925795460),(1631,64382089111547529435299997),(1632,68916557090809215412502669),(1633,16913400024),(1634,17181614281),(1635,139104395894985),(1636,131957436063918),(1637,106397573658617517695336480),(1638,107599010100150317097787465),(1639,6653437518338606477285825278672902),(1641,23112537197504004337322337193051826163241020203074),(1642,828755249295925287),(1643,4279914870218672021524),(1644,1585311054601388063),(1645,1949922),(1646,9445872513898264363165),(1647,66498779297098099254927508),(1648,968358042658701438),(1649,115759148765143262890180658),(1650,9445872513900143747292),(1651,188574767890526),(1652,35666780080896418026618902),(1653,980480550969046753614878007362),(1654,1657386792527921169),(1655,63778253305456582278062212),(1656,508966138500841489),(1657,7969822189595405721735),(1658,7969822190145161560199),(1659,107598567378292547061915721),(1660,4605276766547374628050988387758875752364785708),(1661,9335083926778918805640),(1662,1851503),(1663,15167963247),(1664,193519885615135),(1665,16980517048),(1666,15839568036),(1667,19949194611137382822494212),(1668,55616491367525793297211525),(1669,15839568068),(1670,415998331756530938785947517062),(1671,65289927187903518518485139),(1672,1949925),(1673,1876079),(1674,14093884491595489370191),(1675,67101913924231918769062030),(1676,126035018231857714398117941),(1677,57128128270896396512624776),(1678,12544240884268099248148),(1679,14362591327),(1680,137454323122354),(1681,999919528296767638),(1682,990910679573217413),(1683,16980517080),(1684,544758000333941088814342766726),(1685,828755249295843365),(1686,8449626707038980866180),(1687,188574767702038),(1688,17181515929),(1689,8449559153044570308740),(1690,125907571646597),(1691,1585336893661945885),(1692,140754401173628),(1694,8117540287063193264261),(1695,1153054011597119655),(1696,8449455562006065258644),(1697,46734747541533),(1698,122609372602526),(1699,14094330377097872097398),(1700,8449581680390569533588),(1701,972895730502500488),(1702,9335178530960543547549),(1704,131954817769489),(1705,544758906216522944908151144581),(1706,572001136362651679),(1707,17181352089),(1708,69827377405990),(1709,972895731106570390),(1710,846776247694598292),(1712,1139528917520588948),(1713,1139528917520195732),(1714,55616823417926319323906193),(1715,972894631594926228),(1716,193520355475487),(1717,21475172369),(1718,26296571781038489540403204),(1719,8449599694789079015572),(1720,7416419872882147139734),(1721,122060220833927),(1722,98967322140813),(1723,8892303531561589022856),(1724,8449626718586067517589),(1725,139104395632809),(1726,1080988170349756551),(1727,17181630665),(1728,828758550046343313),(1729,972895731106242695),(1730,2353039321721917269672125079879748),(1731,71637304344289428509073540),(1732,11140980807),(1733,17248944253),(1734,71637267500358471861739718),(1735,13577312602188096593959),(1736,8707894651363075236021),(1737,1032535084037082625523725967380),(1738,131957436039345),(1739,9335025395928627650713),(1740,1139528917520195737),(1741,132505044328614),(1742,990910679572709523),(1744,7969714099905478328343),(1745,15369535652),(1746,58492969205793319673201336264530919430),(1747,4279883343370805026836),(1749,66498484090639526938230929),(1750,1135039063399170237),(1751,13577312605488242360361),(1752,17248002161),(1753,14020088513050675216429),(1754,633901773564598940041336864925),(1755,1085468677011480712),(1756,8707894651362471149736),(1757,8707894651363075195048),(1758,9335137994716076212392),(1759,26297162171436536256708615),(1760,10604380193),(1761,20804706326),(1762,2150158271677700514482395692777516),(1763,15385147571204566581308),(1764,23576710133423741717233668),(1765,1468218013576126470),(1766,25568968752),(1767,163285999960102),(1768,72241361421226820662214808),(1769,210015244689502),(1771,423386199433322527),(1772,950360688592978068),(1773,69218825511269061470101669),(1774,1139536614974202029),(1775,131957302001805),(1776,1193490186344906756),(1777,193524851769424),(1778,1139548159443050557),(1779,841876909533052773971400499282),(1781,1022438075987951764),(1782,193520355352608),(1783,9335137994716143583432),(1784,881448370804924729788667109449),(1785,419247151880939454853230208444748456411142),(1786,1157541660789178452),(1787,131955958874196),(1788,38387564232378274579816496),(1789,19948973304261589440970756),(1790,13577312605488242303024),(1792,210015244632151),(1793,1139532215585317016),(1794,12101532534548770398276),(1795,66499000473372251483439244),(1796,93091568209844249846685716),(1797,8818372425783212032136),(1798,1076474121133744278),(1799,828759099802173573),(1800,8744747577974843482260),(1801,1071965575448985769),(1802,72544367751986956798779542),(1804,124259243729031),(1805,19949194611138482535448580),(1806,14610298740171107565634),(1807,210015244476503),(1808,2150158272886700121074969509773318),(1809,990909029500002437),(1810,89464348029142593159110664),(1812,30528845347533144522883145),(1813,140750978621593),(1814,2535581007852476998544656895000622),(1816,55616823417928518548504709),(1817,12618104422856248672275),(1818,549711271242537766876087525511),(1819,95668787273879),(1820,462803294684612302385835136585681315487765),(1821,69824827228191),(1823,4381493223491685054086858595696774),(1824,12544781329417523314756),(1825,623978001639660807331530440857),(1826,7933036810931807658129),(1827,1472713363241877508),(1829,55616823417928518548480145),(1830,11806154924345126027285),(1831,1002769819717413764476090859558),(1832,1585336893997506640),(1833,12987079847172782088265),(1834,2292182188181463838263381710028846),(1835,4686036009553142407190),(1836,2535603292888878156238794730913865),(1837,175934544945193),(1838,11363649245956354228265),(1839,810742502202318997),(1840,72543888069082650577805446),(1841,10920940921525658525704),(1842,881448370657337264749968433157),(1844,2150098843603384418182525842767876),(1845,175929444237353),(1846,963883583378350231),(1847,1585313803447935008),(1848,32038674249289998237229062),(1849,8117540287059636330629),(1850,20805115926),(1851,188037292810271),(1852,14647106643978392584196),(1853,96725503081953778834153509),(1854,14942159959822749024260),(1855,8458230325794783761826883509592137),(1856,1950287892530503709),(1857,119989023840511190087385094),(1858,17614319690372888063741565640026431525),(1859,15089828501747421822980),(1860,172882219891470141419934552469969419280405),(1861,14020088513050675290157),(1862,6937316980619277223369842771656711),(1864,14020088509751603200059),(1865,716156463525953662),(1866,1711436585663037499),(1867,2150158273491421285300415744196626),(1868,945879281988136320428987940884),(1869,99135754523020228232028167),(1870,1720444884563509307),(1871,123315119627687931564097602),(1872,8276168942867644245299615855337538),(1874,1720444884227964975),(1875,12101573059248231096337),(1876,59847953106111429574983815),(1877,76473007717332334281031812),(1878,13577312604388730732585),(1879,1135026966690889852),(1880,981897982156013608),(1881,980480551374911158081626349634),(1882,14020088509751603462197),(1883,940927521757207821935511511076),(1884,623994323798635252136325742724),(1886,1819512527668027438),(1887,12618104419007622356999),(1888,101167217795220),(1889,810733705034899477),(1890,42041906563379013144303608042341171345),(1891,38387564191839280394051657),(1892,725166961448943632),(1893,725163654659670032),(1894,8892159398779313856648),(1895,125907236200617),(1896,2821343744180241810753128682455294829202047109),(1897,6420241645857945133211),(1898,5131994375935408803559223275454609),(1899,8296347362182232346630691140050950),(1900,55616823422433217687486599),(1901,59848285192545700758487175),(1902,131407009071279),(1903,24763564064),(1904,11363716822490753155117),(1906,262471398990104467995925585926),(1907,131957435777103),(1908,107603142224867673034735652),(1909,262470492295739760873408970758),(1910,14093884496544902553647),(1911,4686004467312716300319),(1912,549711874266461908909560070291),(1913,33234432276462064907950048440422006856),(1914,38387748726843908242948155),(1915,193528073011232),(1916,1080988168738947238),(1917,594258371649924955901061144649),(1918,106391301999846026289782814),(1920,5213203259137621209263462988292265),(1921,1139536614974136489),(1922,132506319184038),(1923,1153060608063275196),(1924,1153060607593504956),(1925,531475339403739167),(1926,572022029701259286),(1927,11342430280),(1929,34897321296803696484846056200317282822369359446052),(1930,16175087791),(1932,172883050557530695941996825431608077385748),(1933,193520221216799),(1934,11601985118241049893073522654846237026990262730758),(1935,1396207701625028630),(1936,4686036008453496561724),(1937,119308286492712),(1938,572004987136548893),(1939,1153054009651175600),(1940,257519941138236355895284498440),(1941,837766848812695697),(1942,14610330271413866733614),(1943,874074528469224620481982038022),(1944,1031448572972146821),(1945,12618253054838561235026),(1946,4686004467312716324895),(1947,124258102730887),(1948,228704727564368),(1949,30528513261097222461005844),(1950,68916741666347338748305543),(1951,140749569327256),(1953,176480139853875),(1954,139105067213037),(1955,1085498916467212414),(1956,572008833749401632),(1957,9740205148234359816196),(1958,1139540462795194525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1511459 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x564152c5f51d11 0x24ac48e892909f2 0x13c15581651126 0x1bec0888b4e809f) (w 0x342c75585e103be 0x379c68083a111ca 0x20f450f8a2d09be 0x34443218daf106a)) (q (w 0x1b8c5cb84b90b8a 0x19ac1d1862682b3 0x5963e7883907fa 0x3cec4cb81591155) (w 0x23242fd86b70972 0x1b8c5cb84950e62 0x3a6c7028c4e82b3 0xaae26b855f0aaa))) (q (q (w 0x388474b806716f1 0x13642da858f0b12 0x287c5598a2d0556 0x12e441a8837107a) (w 0x3dc24a85fb0d6e 0x190c688843887ab 0xb4c0ac83d51bfa 0x2e5c4b1899f0bf6)) (q (w 0x13e40be41598dc6 0xea4015417d8d72 0x1c9c04c806b03fe 0x1e242af89ed0e8a) (w 0x32d416882c50e22 0x4c4095835f06aa 0x1240eb843b1212 0x3444321817d11c2)))) (q (q (q (w 0x3c9446285910d6e 0x229c25c8f3b1326 0x82a015c99912b6 0x229c00388e102fa) (w 0x164479288c50056 0x1ae435b899912b6 0x291a003c04f02b2 0x12542c882d30bf6)) (q (w 0x1e3475e823e8057 0x263c01586470c8a 0x1adc510855f0aaa 0x344425c8f3b000a) (w 0xae0ac802b0c86 0x1f4c3e481fb08bd 0xaac3228627084a 0x36bc335855f0aaa))) (q (q (w 0x1b8c25c83d50fee 0x1416985fb0d72 0x2b4a04cc431092a 0x164404c8c2914b2) (w 0x26616985fb0d72 0x12242338645159d 0x1c04c802a8417 0xa62003c04f02b2)) (q (w 0xae49786b909f2 0x1082027c2c91d79 0x75c4aa812b0262 0x224c05f89270056) (w 0x3c942c8891d1252 0x1c4958495125e 0x75c58e89548133 0xa9444989270056))))) (q (q (q (q (w 0x125404c80ff01ee 0x2474495892f1e4a 0x282a003c0071252 0x2512015c5c70d66) (w 0x26600081ed000e 0x3ab4323861717f9 0x27b441c88071bfa 0xac3f287eb143e)) (q (w 0x17ec35c8931127a 0xae24a859105a6 0x2fe68886431bf1 0xb4c015812b9276) (w 0xae4a085fb0b22 0x15b40acc77d127d 0x3c346b6823f803e 0x24c41d38ec70ac6))) (q (q (w 0x4ac16985fb0d72 0x17ec2c882d30056 0x1e003891b1282 0x1f4c70d877f0ad9) (w 0x1acc5bf84050aba 0x1c04c402b874e 0xc22003c1ed0002 0x2bac389409983f6)) (q (w 0x2ec2095c5910cbe 0x3d0c56041ed8222 0x3b42a684cc8533 0xa9641c8eac81db) (w 0xaae17682890615 0xc021eac1351b7d 0x2d605c80b5057e 0x2e9a05cc5f519ed)))) (q (q (q (w 0x1aec4f143018d7a 0x10e619b8d708863 0x341a21dc3951265 0x1ad4591445d800a) (w 0x119e0028e1a88bf 0x3992244c3931b91 0x1acc2ad454d8d66 0x157635a8ee08ab7)) (q (w 0x3ad2313c6b117b9 0x1ab4534465f8d62 0x1d1635e8ebe8e63 0x2be23becec11911) (w 0x31fc10747938bf6 0x1fb60eb8954841f 0x2dfa3fbc6af1b8d 0xe443e048158d66))) (q (q (w 0x1f061c98e968723 0x395240bc6011c59 0xcdc1bf46018c02 0x207e35e8eee86ff) (w 0x2d2414c6b91e69 0x1acc54740b5856e 0x22de35e8f0a856f 0x3a82477c6bd162d)) (q (w 0xccc23249178726 0x23d635c88f488cb 0x1102499c00d1da1 0x1ae467c44419846) (w 0x118e002846292ab 0x2c3219dc6bb0675 0x8bc31e496386f6 0x13c422783cb0826)))))) (q (q (q (q (q (w 0x88463f82f704fa 0x176c6948009052e 0x1a8c38286a909ea 0x484191857d063a) (w 0x289c12b422f86f6 0x104e0f0877284af 0x1b623b9c1051de1 0x1aec77a46d98d7a)) (q (w 0xc3e356830e935b 0x24ca48bcc29122d 0x1af4231493383c2 0x25cc13588aa88c7) (w 0x275c09e8d0c938b 0x29cc6ae816916f6 0x2324472837b0226 0x18c4448ecb0c86))) (q (q (w 0x1e4c6fe83771cee 0x340c4d282d3127e 0x1f3c41c88ab066a 0x1f943f587a50a0a) (w 0x17e435984df0fde 0xfbc25c89971172 0x1d9c70a4793938a 0x258c53981df043a)) (q (w 0x1d9e68883351a06 0x23240ed85630b7d 0x28b473b88e50ece 0x20cc41e87a50a0a) (w 0x17ec3218daf107e 0x340c4d284951a22 0x13e43c988ab066a 0xe9c3f84793938a)))) (q (q (q (w 0x1c3c9892e8fe3 0x22ec3598cb28f27 0x364457949c592d6 0xedc52149d58c52) (w 0x251c6858d050db6 0x1c54681862913aa 0x30c454149e38b8a 0x291a4f4c71518ee)) (q (w 0xb4c2fb89650c8a 0x26e422d89e9114e 0x222c2aa83af017a 0x1acc65984dd09be) (w 0x27a62c888a30972 0x229c0e782d30255 0x171468889e31c2a 0x4b444689e91142))) (q (q (w 0x1c2c0938133026a 0x12e427c826b180e 0xcd4365412b800a 0x1c095879293d3) (w 0x282e19a8d028257 0x284e003812b1136 0x137250ac0730fad 0x44c48f85530e16)) (q (w 0x25ac4e286b306f6 0xcd425c84f90176 0x21f40f18c07024e 0x27ec46a85911462) (w 0x4ac44d8a1312de 0x27a2095c793000e 0x62c43b49e98e2a 0x16446038a31024e))))) (q (q (q (q (w 0x27a449589fb119e 0x24844498f23066a 0x4ae3c980070256 0x76c2b186430089) (w 0x12e446285911a22 0x282c63a40458d72 0x2f20c5c4cf0e2a 0x2eac4f4c9b900d6)) (q (w 0x284e1d386b31d8e 0x4b45238d131142 0x17ec169820b026a 0x229c2c88c07092a) (w 0x288600284b91146 0x12e44c9870b0fe1 0x289e67e8df89447 0x1a9c51182d30b22))) (q (q (w 0x28841bd81131aba 0x264a511c18b170e 0x12e45094a3b9df6 0x76c53b8d369427) (w 0x180c5098a3d9182 0x301c6fc8135025a 0x284e169820b0b22 0x1a4436a86010f7d)) (q (w 0x27b4388870f0c8e 0x28ea3dfc7f10fca 0x145c38a231426 0x5f44704a138316) (w 0x2fe2c880be9447 0x288c521c5fb05a6 0x288c52180449447 0x62c51089fb1426)))) (q (q (q (w 0x2f448b89de8317 0x4b4509c50513da 0xe1c47a87b1026a 0x29cc51d4a218d72) (w 0x1b5c15b87bf03f2 0x13f438783d30d22 0x1fc43f2850513da 0xe9c2fa86b90972)) (q (w 0x21dc0f180bb124e 0xcd4681892b1462 0x49c0998893119e 0x247427c8591180e) (w 0x1c3c9812b0316 0x62e19b88aa8257 0x25cc4558a8d11c9 0xbb46a186d91192))) (q (q (w 0x1e4e09584b9128a 0x1c0c38386dd0c61 0x107c0bf4631849e 0x1ae457e8f190b9a) (w 0x301c09a8591000a 0x8e438a82e082ff 0xb864508891000a 0x228c143817f1811)) (q (w 0x164417682390972 0x1efe603812d026a 0x28c447081df1189 0x38ac21c87151d96) (w 0x25ac68180ba923b 0x235414381df02fe 0xcdc48e896d1176 0x301c79281270f7e))))))) (q (q (q (q (q (q (w 0x207c11c84f90b22 0x5fe095879305da 0x5fc44a8a811269 0x3c3c095417f8256) (w 0x35ec54088a68f27 0x1f404481d88f7f 0x22843598a6480fb 0xccc6028659099e)) (q (w 0x23c048807c8113 0xccc3df808919f6 0x2263b58a7280fb 0x76619984f9138a) (w 0x76467d85a706e5 0x1e4c199807d1136 0xa1a03ec12b02fe 0x17d4143417f987a))) (q (q (w 0x2d4a0ecc99f134a 0x4ac03e81d90e2a 0x85c39e885286e7 0x49c09e81390fbe) (w 0x239446481df0176 0x22ac68188191a86 0x13e40c58945132e 0xdcc09586bd0972)) (q (w 0x1459488948317 0x17d4594832e86e7 0x8e41b98337000a 0x1fc43f5881d02fe) (w 0xdce25c83a70d66 0xb8445383b30841 0x222c0938135025a 0x350c2c88c07111a)))) (q (q (q (w 0x228c45086b71052 0x12e427c8337112a 0x4ac03e818b06e6 0xc0c0be80448843) (w 0xdcc1978d031326 0x11626784f90fce 0x7e40becc1f0fa9 0x38c478e8e4b0116)) (q (w 0x49c09a812d1106 0x143451888db1182 0x24ec17688291e4a 0x164435c82390972) (w 0x1c2c5da8da28e7b 0x4b478e81f90972 0xbb435b850d026a 0x1435c82390972))) (q (q (w 0x3b2c05d450d8b22 0x203469b81270f27 0x21a45738a2d136a 0x1d8438888d110ca) (w 0x14343b0cd110c86 0x12e427c85910e7a 0x11432c80050d72 0x13e426784210fce)) (q (w 0x4ac03e818b06e6 0x62e68181d8808b 0x204c36381610a69 0xccc67d8215153e) (w 0x62e0c5899683b3 0x7e45398d031189 0x192c1328c210bae 0x16d42af87831056))))) (q (q (q (q (w 0x1c441e983f50d22 0x2d3470f8c2916fa 0x1ae437185911966 0x20744f686b3074e) (w 0x17d450f88070fd6 0x1fc43f28505000a 0x7640c587e70972 0xccc26784f907de)) (q (w 0x1fc43f5881d02fe 0x5fe25c83a70d66 0x45c083816102f9 0xccc3638cd308ca) (w 0x5864a98905131e 0xfbc0ec817f0fce 0x11419984cf09f2 0x195a022c12b00fa))) (q (q (w 0x3b6c20d85f108ea 0x1f61f1823300c2 0x106a095c4791cd9 0x1914244417d80f6) (w 0xdce53e8e9882ff 0x366c79382ad0499 0x1dd44f683728843 0xe221b9c2010eee)) (q (w 0x76c44542998532 0x24210800e88eb 0x108402984168a1b 0x14341e789bf1b36) (w 0x31dc61888a5093e 0x245a1e7c715099e 0x2b8c4f68489083e 0x76c2b180bd100a)))) (q (q (q (w 0xf3c44580fb1a6e 0x1af400283ef0972 0x301c09a80d90b22 0x2ae21e7c8ab13c6) (w 0x91220fc3e3046a 0x3902210c32b0a26 0xdec0f08a6b075e 0x1c2c592888b08ba)) (q (w 0x12e445086b30bee 0x36445182ff01e2 0x27ec4468c07026a 0x16444498a3110da) (w 0xecc389450d914e 0x229c16984f91a26 0x223460381270b22 0xece28688ab13f6))) (q (q (w 0xf3c00288931156 0xf3e1f780450002 0x224c4558d270765 0xfbc1e78001000a) (w 0x1c5463a4001808a 0xac035845c8767 0x82c05f88a106ee 0x229c24a82d30bf6)) (q (w 0x301c06c81350766 0x228c44d88931156 0x133c00282ff0972 0x60228001000e) (w 0x35740fc82eb0841 0xece19a837b14e6 0xf3e000826b000d 0xcb45cf8e7d1d79)))))) (q (q (q (q (q (w 0x247c2a988148843 0x119c1bd81df00d6 0x12e44cb83771192 0x17ec24a82ff01e2) (w 0x13e43b3450d925e 0x592289c13311ca 0x162427d880b0c3a 0x16fc5c88e1d0b1e)) (q (w 0x76c2b1872118f2 0x171c28988c901f6 0x4cc09a88e50a1a 0xcd400286e301b2) (w 0xb4c2fd8495133e 0x33fc6fe4165925e 0x247c2a9894d106a 0x1a9c21f88e503be))) (q (q (w 0xecc6ae822705d6 0x265c1bb88c906f6 0x1af419a84b91172 0x269416989730bf6) (w 0x23921d9c92f1416 0x3574175843f0ece 0x10fe35e84f906f6 0xecc21f8bf31191)) (q (w 0x269424a82d302ca 0x3c449789731416 0xdec5868a1482cb 0x119c3128169003a) (w 0x28c4615887d1d92 0x25ac4b786b30bee 0x14078896d11aa 0x27ec35c833505fe)))) (q (q (q (w 0x23d409a80d9024e 0x1cc02b43b38b22 0x2cd44428ec9016e 0x125424b899b0fc2) (w 0x3d342a9857f15de 0xa2c14b83d10e0a 0x1ac35182211e52 0x35745bd801d0752)) (q (w 0xdec5398b0d08ce 0xcd417f80f1031a 0x15e5c38135024e 0xddc015806b08cd) (w 0xb4c24a80050972 0x291c1058603147a 0x15c51d849505a6 0x23d409a82ff170e))) (q (q (w 0xae50583b30b22 0x22cc43b837b14d5 0xddc53a8a310aa6 0x24ac49389fb1d8e) (w 0x3c425c802b1242 0x2ea015ca0b0b22 0x25bc518887d03c6 0x1e4c77e405791aa)) (q (w 0x1eec5168d6b1a6e 0x190c388886b10d2 0x49c02b8a231a22 0x164427c88f513f6) (w 0x2ec0f1887680af 0x301c46781271462 0xac02b892b13f6 0x13e40b285911416))))) (q (q (q (q (w 0x11400083cf000e 0x1e0ac824a8003 0x77424d8bef08c1 0x2774522838c8057) (w 0x1b642c981d70266 0x2de03f816a80af 0x56645d80fd1269 0x6820b2c7371289)) (q (w 0x27b42ea42218a96 0xece3bb87751382 0x17421e7cd1716d9 0xeb465c443f8c02) (w 0x12e41c38a210f66 0x17fa233c5910d66 0x445181af0472 0x4d444a81e71046))) (q (q (w 0x6be0028045180e 0x194c3238ce71699 0x228c2c883531d7a 0x8b436b8b208a1b) (w 0x119c16782c90f0a 0x28c443681e10a1a 0x1c843938771035e 0x228c44a80ff05da)) (q (w 0x12e460380d9026a 0x2284761823901e2 0x11400080050b22 0x122477385f0835f) (w 0x2da45a6822707a2 0x21ac43287a515ce 0x1ae415086470e22 0x1b5c79644898b22)))) (q (q (q (w 0x8b475e8b2108ce 0x1c8439387710912 0x3fc1768c07026a 0x14451889501ee) (w 0x16440d78715114e 0x228411c84b91156 0x229a0d7c001008a 0x228c14385f51a4e)) (q (w 0x22840d783ef0a6a 0x6be00084cf09f2 0x28c443681e10175 0x49c09a82e1114e) (w 0x3dc35b8591180e 0x6bc2e388951156 0x114761800109f2 0x164c6eb8894835f))) (q (q (w 0x2a040d7c1af111a 0xba413142e18002 0x19542398217080e 0x398478184810fbe) (w 0x344436381570272 0x77c05d8ed90b8a 0x5940c5881911ca 0x13e44b982790e2a)) (q (w 0x6bc19b804501e2 0x6ba0abc2e10002 0xdfa13cc00104f2 0x301c51881df024e) (w 0x5644b788d50b22 0x3cbc2de415981e2 0x22143b881dd092e 0x49c09a8d650e4e)))))))) (q (q (q (q (q (q (q (w 0x8e41818591180e 0x220a174c6b9000a 0x5a404588710176 0x301c51881271d96) (w 0x17d419b84f90b22 0x1c54174882901fa 0x419b80f701fe 0x1c32174c04501e2)) (q (w 0x181c301860519c6 0xc0c17482868607 0x1c54176882902b2 0x1adc0ab86b904f2) (w 0x6bc00080450972 0x1964197415785c2 0x17d43b0893a82b3 0x1ae42c881591282))) (q (q (w 0x24f41038935128a 0x12e427c82e102ae 0x55e00081af066e 0x1c420acc0011af6) (w 0x2b8c4f6813502fe 0x76c2b1880519d2 0x222c07d81af9a6e 0x1af425c80d712c6)) (q (w 0x2afc40142798b22 0x11941098279042a 0x3c41998ec1099e 0x229c0008157008a) (w 0x1f9c44d81591156 0x55c19984cf09f2 0x3d40d741598002 0x11943b588bb01f6)))) (q (q (q (w 0x1ae42c88d0312de 0x12e427c826b12e6 0x3c400083331d82 0x3d60ac8157008a) (w 0x62c6bd80891475 0x133c27c83ef03b2 0x1dac23240898666 0x17d41bb81931186)) (q (w 0xbfc25c81610112 0x76402280f11d82 0xccc26784f907de 0x40ab815901ea) (w 0x11607f87e88003 0x9f2044c1130ef9 0x384a07acb3117be 0x9dc3288db70c1a))) (q (q (w 0x55e09e887a81f7 0x366c2f787151791 0x4c0f981f70fb6 0x24ea0acc017001a) (w 0x26f20b0c91b0bf2 0x29f46c9418b90d6 0x1be401c8cde8327 0x33142ee8eab052e)) (q (w 0x1dea0d7c3bb1606 0xe427b41d9821a 0xb861e38bd904f3 0x1f7a174c3551891) (w 0x33744454303813a 0xe24027838c865f 0x27408f81a8809f 0x11962e28b0286ff))))) (q (q (q (q (w 0x2cc0e5847101a5 0x12266ca825c88cf 0x6a286c2af04f9 0x144e2be85730af2) (w 0x1e22040c0811265 0x18f22eac35706ca 0x9f462981831b56 0x2f8216fc2df05b2)) (q (w 0x3be455c45ff821a 0xb6416f86058b8a 0x1ad470442df84ba 0x22ac2c88b7c8c0f) (w 0xb3c155461d8d9a 0x2eec5a6462586be 0x17c46fd83d108be 0xc0409a8227054e))) (q (q (w 0xbb4002843116b2 0xd84197463d8c86 0x1e7453e830b06a6 0x190c68888a10c7a) (w 0x2df44de87110d0a 0x22742c882ed0c3a 0x195a197c2390002 0x3d1466d81cf1c1a)) (q (w 0x1c0c3838f07071a 0x37ec1a982a10546 0x1435a845f0616 0x217c0fc84888c3b) (w 0x2b6c5a68687061a 0x2ae463183d108f2 0x187445085c51a22 0x33142c8800509f2)))) (q (q (q (w 0x1eec11c8001113a 0xc044328ae70f32 0x49c176884d111a 0x2d641138431026a) (w 0x1226197886b0f4a 0x154c2be84750b71 0x21a451684890c3b 0x444e8591065e)) (q (w 0x1c9a197c8951e7e 0x117c6138135025a 0x1e743d18a7d152a 0x18943c488a10c7a) (w 0x1a1436b86471a26 0x145be89bd0e22 0x8e42c882ed1146 0x117c2fa8c2e8913))) (q (q (w 0x16f40e780bb1142 0x18f64538005092a 0x13c44581cf05bd 0x1c9c1a9836103f2) (w 0x1ad422f830b061a 0xb7e45388a31122 0x2ae41cd84c509dd 0xb7c4508d350776)) (q (w 0x1f430e808f1122 0x18f444d8a09011e 0x22340938135044e 0x21342188b590602) (w 0x1e943cc8839145a 0x21ac43388690f76 0x13e4518886d0912 0xbb4000889d000a)))))) (q (q (q (q (q (w 0xb7e11c88a70b22 0x1e52244c3e30be1 0x181c2fb8601054a 0x18943c588a112ca) (w 0x1b5c3238d130c8a 0x2df44b087110d0a 0xa9617688a3000a 0x73c09380bb1141)) (q (w 0x1e641c684310c0e 0xa9443587bb0f4a 0x224c1698e3b111a 0xcbc38a88a705be) (w 0x225417686bd09f2 0x351a152c8ab0b22 0x278216fc69f0d9a 0x15f453884f710ea))) (q (q (w 0x18765a188ce865f 0x10d400a80190731 0x172200cc3c70782 0x100e2028403074a) (w 0x2ada2e4c305070d 0x245e4463d8d72 0x1d5c6f5846f0796 0xb6c782862f0c52)) (q (w 0x194e726824a8c97 0x2e1c4b785f712d5 0x130c21a839a8d47 0xf8c1de83b5098a) (w 0x106c20e84f107ba 0x7cc1ce44358a5a 0x1a9426285ef15b6 0x13c427b80330816)))) (q (q (q (w 0x18f221ac52d086a 0x16442188d2f163e 0x14144f6863c8db3 0x1d94118864a8e17) (w 0x1944693852d1b6a 0xce438a857d0c62 0x1eec3bf86528c97 0x192e3258d028ca7)) (q (w 0x1cde2b9857916e9 0xf2c01b80330199 0x1c643a781028e7b 0x122c3c64103800a) (w 0x13c6f685bd0f56 0x12fc719448b83b6 0x1d860f08ed4897f 0x8fe2fd8027047d))) (q (q (w 0x1c441138d891699 0x14144f68b5b137a 0x22823b2c591138e 0x7c05d84050bea) (w 0x16f408181cf004e 0x1ec43e488050916 0x4cc06c888d0eca 0x13e436c8127026a)) (q (w 0x22ac2c888a3000a 0xbb44538001092a 0x2ac0ed8a328177 0x82c09a80d90206) (w 0xb4c36c8e3b047e 0x17ec24a8591000a 0x225405d82a48157 0x76400e839c8177))))) (q (q (q (q (w 0x222c081807d14e2 0x21b4446848b011e 0x4cc06c87b1100a 0x1d945188127026a) (w 0x2f5c19c82ed0db2 0x229c05d889b1412 0x228c4488895000a 0x3c4000889d0b22)) (q (w 0x2ba203ec8ab054a 0x2da205dc2ed0eca 0x2ec445448b8452 0x224444a807d0c96) (w 0xa940788001113a 0xb4c519407d9156 0xb5c43b42a5892a 0x2d0c495464b85a6))) (q (q (w 0x19c39347678c96 0x1dc605780cc8ed7 0x1dee22284730029 0x8de41d8237060d) (w 0x39723c9c78b188d 0xbb472e42898512 0x15cc26184ee8f7f 0x1fa608487e08fcf)) (q (w 0x119c0e18aff0395 0x141473b44678162 0x3c7c2f7480d938e 0x206636488aa9027) (w 0x17ca40fc49f0835 0x8d632a823507d2 0x296c6de869f1b21 0x20ae3148ce51a06)))) (q (q (q (w 0x30b2429c37901e9 0xa842ea485f9382 0x1e341bc80f50712 0x37b424385530ab2) (w 0x3d60ed85bd0b72 0x16fa1bcc5d50711 0xe322acc48f0ace 0xde61bc8567858a)) (q (w 0x175603f8073101d 0x13c40b584c519dd 0xe62438c52f1c46 0x21c427b813d0272) (w 0x222a43ace230a5e 0x215431e487b8242 0x5f231ec13313b6 0x15f443a417d8a5e))) (q (q (w 0x201478d4855822a 0x1b45854875901a 0xe4c1ca84fc923b 0xe5625f81028727) (w 0x107227ec28d05cd 0x3cca499c52f011a 0x33040d4499b896e 0x1e1c2b849bf982e)) (q (w 0x13c44cd88708ae3 0xbbc72e47878a5e 0x266e039816890e3 0x271603583ab127d) (w 0x183e2be860f1a99 0xe4e1c984bf1d0d 0x183c45887871175 0x180475e88708f0f))))))) (q (q (q (q (q (q (w 0x21c67568b9f1b1e 0xd961b282cb071d 0x276e08a81e50c1d 0x26824eec11509ed) (w 0x21524f0c4a70942 0x2444462885583be 0x4643f449e391c2 0x282e0968e788fd3)) (q (w 0x204e1e884fb1025 0x1f7a44bc4a1112d 0x8c2ec4a15815e 0x11142ee40218042) (w 0x2772011c4ad0892 0x46469949dd8a5e 0x288e52e88aa9443 0x3a4d4c3611351))) (q (q (w 0x9b251dc49f094a 0x37944174a3d850a 0x25441904a439076 0x1a8430749518e0a) (w 0x294637d8dba948b 0x1c8a52ac2b304b9 0x29a52cc36103b6 0x296e12580a780d6)) (q (w 0x29f459b883910e1 0x1ecc3da87b70f1a 0xa941c7858f0b12 0x224a438c2d3092a) (w 0x1de42de4a5d8d92 0x12345be477980da 0x20143dd89ed0712 0xfdc731448d9022)))) (q (q (q (w 0x27b459b8b4d189a 0x1eec0c584870a0a 0x16f46f687b10f6a 0xa8424680f50f56) (w 0x76c32c85f910a6 0x76c53c40f58b22 0x62e1698591092a 0x77416884970ef1)) (q (w 0x1c3c36a8c4c87ef 0x27b43478764891b 0x3d42a985b9100a 0x2244451888b03b6) (w 0x1c5403e80051142 0x95c52e889b0b22 0x206438a872b00fa 0x3d638a872b00fa))) (q (q (w 0x12541698bfb127d 0x1d9641c87cf177a 0x1de60ed81dd10dd 0xd841c78a351cb9) (w 0x45419747ab83b6 0x206639588aa865f 0x95c03e8531065d 0x4d40968a5a84af)) (q (w 0xbb4055828906e6 0x22ec10586d90c7a 0x8041c282d3000a 0x2ae2c886b90d6a) (w 0xa960ed83610549 0x222a197c72b00f9 0xdce44d88a70316 0x206419786c914ba))))) (q (q (q (q (w 0x3c4a12bc0f504ae 0x113c4a84385954e 0x13dc35086a91a9a 0x8bc1bd86bf17ee) (w 0x22aa364c57d0242 0x1f4364889306e6 0x16443528a2686e7 0x276c1a985b290df)) (q (w 0x250410083f7110a 0x1a84364886f1326 0x15f427b83a11b2e 0x21be2c88531022a) (w 0x123c5ac823d0809 0x1f2c4318e05091a 0x276c1a9883b0f3a 0x2d0c4cc89931282))) (q (q (w 0x21bc16982c50596 0x1b2400286b90b22 0x13dc1d08d970d42 0x8f629881150afa) (w 0x2cec1fe8ad91bf9 0x12543bb87cb106a 0x12344e08a42891b 0x2e5c4cb894505a6)) (q (w 0x1a8435283a1047a 0x4543648d9709ee 0x8f629886e30afa 0x21be1b0883b1771) (w 0xd8443783a510e1 0x232416981db128a 0x21be5cb8997133e 0x2302055c18b0155)))) (q (q (q (w 0x2ae2c880ab054a 0x5cc0b6807f1089 0xa960f18cf30fd2 0x1a8c05580bb1189) (w 0x25040c588b48157 0x1a8c11e886f0156 0x2ae00280010dc6 0x76c1b0863b0b79)) (q (w 0x24ac24a84f917ce 0x79451888768177 0x49c0c4418b9166 0xafc32a86d90b4a) (w 0x12466d88cf057a 0x183c1a98375049e 0x1a8435284c30316 0x22cc08a8d9703b2))) (q (q (w 0x24ac4978be70176 0x13e405588e91236 0x3d41b988e70a62 0x2b9c3c340ab84ae) (w 0x1c4c4328353039e 0x336c32187110b66 0x164435c86a312d6 0x6344b782d312e6)) (q (w 0xe846cb86a50d42 0x14c408a857d09ee 0x22ec17687aa8177 0x24d44b782d30176) (w 0x239c055896b1242 0x2ae07a825706e6 0xc2205dc59f0c79 0x1db4104872506aa)))))) (q (q (q (q (q (w 0x157435a822d1bf6 0x2da41808329026a 0x3d617687a50f32 0x6262fa83a71915) (w 0xada0c5c5450b01 0x17e41d38caf0d36 0x193c5b9422d8402 0x238c4218048847b)) (q (w 0x1c344a24257972e 0x1ec44f68d110c86 0x24ec34286830712 0x25121b9c3350d5a) (w 0x76c2b4837315e2 0x250c1b9c33506d2 0x39a22cfc335116a 0x1b4c5b485b38452))) (q (q (w 0x4bc192460f8d16 0x1cbc41285b30e32 0x1bb422181910c46 0x3cc07c860f0c4e) (w 0x8044d487b1138e 0x1ac40e8872303f6 0x1ac45608c1505da 0x1ecc4e581d105da)) (q (w 0x288427740f99352 0x17ec6fe419189ee 0x183e16987aa83a3 0x2bc447280f9125d) (w 0x3e635881db0ad2 0x3e445680491191 0x1438b865904ae 0x3e62cf8843066e)))) (q (q (q (w 0x21744d985af09a1 0x95e3c7879913da 0x198a187c569061d 0x17aa31dc6130bee) (w 0x2a1a14fc5ed053e 0x17621d4c1ff0752 0x2a4433345d98bee 0x198e15e83828c7b)) (q (w 0x1c6649b80011271 0x24e707809304c1 0x1db62ef82951b71 0x25ea3c3ccab0739) (w 0x17ca421c9870002 0x1a1437945f38d4a 0x191438846ef8dde 0x184c6f946f38b2a))) (q (q (w 0x2b4c4cc461b8c36 0x1784019825c908b 0x23449a486f842e 0xdac04c487190f2) (w 0xe6c1ce85168133 0x190c38687de86d7 0x2546514870c91d3 0xd4c1b48a4d0639)) (q (w 0xd84024498785fe 0x28865598ea693b7 0x1f6a513c3630091 0xcc3044a29961a) (w 0x28d6320867c8c13 0x290e11686970fe1 0x296e0f981f70bdd 0xd8c72e82570e45))))) (q (q (q (q (w 0x95e17682010d6a 0x29760fb833714f5 0x7c40fa82711c85 0x2974602427184f6) (w 0x3640128dfa84f7 0xc2c11d82a30096 0x1e641c38431168a 0x23a443587bb0f4a)) (q (w 0x5c35d82ed1ab2 0x1b3c4798013001a 0x17b411dc3630d62 0x203c48c81f703e6) (w 0x4c006801711be 0x16cc72748e98a56 0x8fc07b86910c2a 0x2704303838b0bb2))) (q (q (w 0x23f41d3848d14fa 0x3af41aa88b11b32 0xcb4144835f06c2 0x23cc0fb86b50402) (w 0x203c17686bb1216 0x244416985fb04ce 0x4c00683370f5e 0x7cc302423f802e)) (q (w 0x246411f890504ea 0x23a448a8bf51a4e 0x5c295827b0fae 0x245211fc013001a) (w 0x2a8438a87af04ae 0x4c00680170d96 0x434e425791f2 0x7d419a831f04e2)))) (q (q (q (w 0x8fc48081f10026 0x56411d891483eb 0x7cc0fb85ed1232 0x1b3c4a88b4482b3) (w 0x564000891506c6 0x95c19b87af0402 0x190c32783ed07de 0x24642f785ed0d72)) (q (w 0x24040fb81f30d6a 0x4c0fa880f047e 0xfb2006c017001a 0x17b4327866d1a62) (w 0x177c0f980131572 0x3448281f703e2 0xd8c1c3400d847e 0x7dc0f98aa28027))) (q (q (w 0x340acc275002f 0x641e5400d9122 0x7ce033843a83e3 0x173c27b85530ddd) (w 0x3fc3aa41f58742 0x3a0a0fbc2ed01ee 0x3b7c6fe423b81ee 0x9d432c8016847f)) (q (w 0x15840c48f38802f 0x329c2da4257892a 0x9d629588a484e3 0x9ee17683631925) (w 0x10cc216842904e9 0x4fc2d44275802e 0x22941ce839b0a36 0x5c219842d0852))))))))) (q (q (q (q (q (q (q (q (w 0x9d428b448d84ea 0x123400b839d0736 0x17ac15c865684eb 0x148c279448d8bde) (w 0xe7c32c848c8b9f 0x5e00b842d0736 0x39621cfc52d09dd 0x2b1c03e442d8d5e)) (q (w 0x161629885848bb3 0x181634586930a05 0x212234ecea50f11 0x1b2e34986910d0a) (w 0x1ba23aacc490719 0x45c3fe47d78d96 0x1cc3fe4849820e 0x2143fe48b180fe))) (q (q (w 0x1dc3b8407980f2 0x1bbc5078acc810b 0x23ce1ee8cac91d3 0x29f44e58be31cb9) (w 0x1bd60ee86f491f3 0x23f653e89cb1d6d 0x24060008561134d 0x1362485c5311155)) (q (w 0x1acc50f89c1143a 0x251447389809223 0x1d603a8ab092a3 0xe2250ec66d1a15) (w 0x1c9c1bc4a5d86d2 0x29a61f2823c94cb 0x2e5a4a8c9511155 0xf413c4a6b959a)))) (q (q (q (w 0x32c0848a1484f3 0x348a50ac1e302d6 0x328c00c860d0b42 0x17140b18adb1c1a) (w 0x1b3450c41638776 0x196446486ab172e 0x195c08a831309ce 0xbb42988e0d02d6)) (q (w 0x7443588b9694e3 0x1edc53e8839168a 0x23241b086f50f66 0x22241688a7103be) (w 0x14c44978163142a 0x25cc68886430b8a 0xd8c3914a158776 0x17ec11f4a718d62))) (q (q (w 0x29c45cb8a7985a6 0x2852541c2ed03ae 0x25cc54188e51d26 0x344468586430776) (w 0xa2c14b82950e56 0x88c10f826f04e6 0x300449782ff03f2 0x125c5f786f48447)) (q (w 0x232444483610517 0x28560e781df03c6 0x271c28288130a05 0x1ac45a245038d7a) (w 0xd8c5cb481394d6 0x20142df8813092a 0x33a428187b10f1e 0x3a281c6bd05da))))) (q (q (q (q (w 0x15f42bd87171226 0x76c0ee88c91112 0x140c50a8da09027 0x278422384b08a07) (w 0x106420e83dd1476 0x154c409850312e6 0x263426186a5096e 0x46429884f30982)) (q (w 0x2322281c92f0e56 0x269c3d8857d1352 0x75c4268a71138e 0x13044c6850311ca) (w 0xf401a827909e6 0xbb411181190062 0x4a111c53103f2 0x88c455427985a6))) (q (q (w 0x217432f4223958e 0x173e26085ce8a07 0x26044a882231155 0x204e2298d0a8447) (w 0x624a8c26f0cad 0x32f428d853f08ee 0x11f428b49a98982 0x11f428e4a158bd6)) (q (w 0x10f42da4a3b88f2 0x15d4464443d87fa 0x2a1679b8ca29507 0x2a1e2bd8575001d) (w 0x1dca544c4c51961 0xd0c0d4477383be 0x15d427843438342 0x23246cb89a6951b)))) (q (q (q (w 0x1b92547c36306c2 0xab475446e58d22 0x119e0578b0108ce 0x2a464088e81100d) (w 0x23a2550c5271a4d 0x1e343aa4aa791e2 0x159c63587888eab 0x2ac609d851a9557)) (q (w 0x2ade0ee88711129 0xf6e62183db001d 0x17dc49d85c5035d 0x1f4602879f1482) (w 0x16c0748786957f 0x123451d8a1508e6 0x149c68885c51572 0x11cc479405b87be))) (q (q (w 0x3a62f5848d084e 0x14fc238844716e9 0x15a452684f08f0f 0x27c2479c4cf0aa6) (w 0x1b440a4a3b91e2 0x2b26365842c902b 0x2b2e0a0813b101d 0x1314542805d101d)) (q (w 0x15d42cf4acf8d4a 0x1eec2304ad38ae6 0x16ec43c89411022 0x106c24284a1093e) (w 0x154c5698b7507ba 0x2b3c6b38c5909e2 0x1e7c600815503ae 0x2b2c49c85930a62)))))) (q (q (q (q (q (w 0x4aa56cc15711a2 0x17145678a851a92 0x1e7c5658ad91a22 0x125c48e412b8a62) (w 0x11bc5fc887903ba 0x252223dc3d108f6 0x1c5a48ec1dd00da 0x125c48e49139226)) (q (w 0x52c055891310f2 0x24d42fc85531272 0x21e20a5c91b1276 0x27645fc87b11ad6) (w 0x25142c3878708fe 0x17e423d814b0a2e 0xef45ba893b126a 0x2b4c1d083c7006e))) (q (q (w 0x34942798d670aa6 0x2c3cf891b024e 0x14c4360812b0012 0x52e600815302aa) (w 0xf0c71184470839 0x336c23c8b7507da 0x1a9426084c3150a 0x1e7c60081550296)) (q (w 0x4ae09580090a62 0x280441a86911919 0x52e30986ad0cc2 0x258474e860119d9) (w 0x191c32289ed1072 0x118438987b10f6e 0x215456188790ef2 0x25142c88e3b11a2)))) (q (q (q (w 0x2ac2fb82d30d7a 0x23b43cf812b1236 0x171c4a185311262 0x1b0c2958338878f) (w 0x1714781447b8d82 0x49c2cc8bda9227 0x106c6098ef6923b 0xb5c48d8879011e)) (q (w 0x146c093891d05a6 0x171c1ef80e90d4a 0x1c6455089410a4e 0x16644a18935099e) (w 0x16c49d491d928a 0x1c6455088ed123a 0x75c4a18935099e 0x5c6508878923b))) (q (q (w 0x16840a18a3116ea 0x146c5498c9b0b0e 0x16c07486a50a2e 0x250429388ed07be) (w 0x24d426787191542 0x16e48e88d11286 0x3ab42e8815f179d 0x17043008685078e)) (q (w 0x25845be8e9d1276 0x270441c8d1119b6 0x190c323864513da 0x1c4c3d887b30f6e) (w 0x215445a81db071a 0x164471d8abf11a2 0x1aec49b893111da 0x25041698935128a))))) (q (q (q (q (w 0x250c02d8a051a4e 0x14840a7812a878f 0x24d419c83c71272 0x2f5c48d805b126e) (w 0x16e02d8937126a 0x24d402d8a811129 0x1c54225894080b7 0x2ac688832f0c86)) (q (w 0x164402d83ef1236 0x250c27c8719128a 0x250c27c87190bb2 0x5140a1836a865f) (w 0x1ffc44a436b997a 0x4aa1e3c32f1272 0x2254225cacb0232 0x203a2ecc32f1272))) (q (q (w 0x31cc692810907d6 0x176428d8d5b0e6e 0x250c44a852b0982 0x24fa2ecc32f1272) (w 0x271430a81f383e6 0x344449d8b6f06ee 0x202432186451566 0xb4c2df8b8f1722)) (q (w 0x349c4a085fb092a 0x76c2ec89370ac6 0x24f445a88950a56 0x16c1f789451286) (w 0xf1c48d832f1272 0x2dbc0f98b328bb3 0x24ec4e283ef127a 0x366444a41f38bf6)))) (q (q (q (w 0x18540f98719926e 0x287c5598d111276 0x201c40486430c8a 0x250c2df8b8f1722) (w 0x17641978939128a 0x12541e3891b0bf6 0x7ca39bc05b1282 0x201c50f83ff0c2a)) (q (w 0x24ec24a85fb087a 0x16d20f9c3ef16de 0x287c4058b3316ca 0x24ec0f987cb0f9e) (w 0x251432186451a22 0xf1c48d832f1272 0x354a0f9c05b092a 0x17141b58a510df2))) (q (q (w 0x2dbc2c386c11a16 0x28b421e85b50742 0x36bc41b883d1566 0x366409f893703e6) (w 0x75c44a88d10a56 0x250c4768737039e 0x1764197893907de 0xb4c02d84950bf6)) (q (w 0x7ce1e3891b1282 0x1c4421ec5af0719 0x20fc41987bb13da 0x12542fd89451b5e) (w 0xf1c48d82d300b6 0x24fc03383d88e6f 0x247624a85fb172a 0x18044e2c6d716f9))))))) (q (q (q (q (q (q (w 0x1f444f6883d1d5a 0x1e0c3e1891d0f92 0x24dc2aa855f16de 0x24c42d788951b32) (w 0x24e41f78943127a 0x17ec4a285d9065e 0x16c24a83c71236 0x2f043e94a019276)) (q (w 0x1e0c3e1891c940b 0x15542af8b6f157f 0x24ec1f7893d1262 0x34445008a050e32) (w 0x1cdc32186470c8a 0x24e44a2894303e6 0xb4c02d85d9065e 0x16e1e3891b1282))) (q (q (w 0x16c38a83c708f5 0x16e4a1832f1272 0x18220f9c68d09b1 0x85c2ef85e1089e) (w 0x11b21e3c5c5065f 0x287c4f683a103e6 0x184440388051a16 0x95c4e785b51276)) (q (w 0x16c36785610d5e 0x2cfc2da41f3892a 0x24d2236c6af0ac2 0xd3a23dc495198a) (w 0xbcc2d9434f81da 0x7ce0f989368bb3 0x395a304c3df01d1 0x6140e447198d72)))) (q (q (q (w 0x17b402f8aec8e6f 0x3b40f7405f8bd6 0x14642a486aa83df 0x1aaa072c0e101ca) (w 0x13cc2a189a901ce 0x171426080e509e2 0x15263158d0a8a87 0x190c63845eb8032)) (q (w 0x1c9440b873a8c57 0xaa460e86e91b66 0x26c4388868308d6 0x1d8c4e589ed0362) (w 0x16ec4088807100a 0x348a0d8c6cf0b32 0x5aa154c52b027e 0x130428b412b8256))) (q (q (w 0x1e042a7446b8a46 0x12144a285530b22 0x196438b468380b6 0x11bc23585808e4b) (w 0x225239dc447085e 0x6c43b1c8d10552 0x14dc49e8931024e 0x14ac44a41b180b6)) (q (w 0x15042a981b10a32 0x111c39d8b75128a 0x12143c386831272 0x1d8a0d8c05b0dc6) (w 0x2dd40d8876383ae 0x1b8c34189390e76 0x6c63c3844700b6 0x2342341cde100dd))))) (q (q (q (q (w 0x1a4c638473b8b42 0x16842d18b748f03 0xf6c40f8b748f0f 0x9c1c8481791da) (w 0x195c1ef8edc8723 0x26a60438cee903f 0x2eda4e7c4271a89 0x1cc3b843a38746)) (q (w 0x165424385b49403 0x2b3e2e28e18940b 0x39ca569c11916ed 0xcc2e74ad98232) (w 0x7c20a6cacb029a 0x173c6b3853f0816 0x154407810918e6 0x2f34569851b1ab6))) (q (q (w 0x5360a685250982 0x7c645a8a4d14dd 0x29340f881ad09e1 0xdcc60041ad899e) (w 0x16c5e68d5b035a 0x1304292814d0896 0x2f34070839a829b 0xf2a0d6c46b1ae6)) (q (w 0x53444a41f1939e 0x23440f088f08897 0x14960e785b90b32 0x2e62478c0550ee1) (w 0x3b4c0e24a6f8aea 0x51405784131db6 0x15d47034ae383c2 0x34940d68c7295d3)))) (q (q (q (w 0x33620d6c4c10a46 0x2eb42784aeb890e 0x34c0f280a895df 0x272c48740a9819e) (w 0xaf432b490f9382 0xdc22883c895e7 0x22ec089889a95f3 0x23ec4964afd926a)) (q (w 0x17bc2058da291f7 0x9562e2825504b2 0x96619f828d0a19 0x232a042c4a70109) (w 0x11bc51a440b83b6 0xb6c60580fb084e 0x336c3538cbf01f7 0xb6e1998bd71356))) (q (q (w 0x143604583371d99 0x10c415d80d90619 0x1aec17687a10f2a 0x17845ec83989197) (w 0x1f8600b87e0946b 0x25a51aca35043a 0x4743f04097898e 0x444f410b8216)) (q (w 0x4492411d913a 0x642ee4aff9246 0x262c38d88be9613 0x8fa38dc9751272) (w 0x361c6d1423f83ae 0x2c2e2e280191612 0x115e22b84511a15 0x2dc45bc87cd03a1)))))) (q (q (q (q (q (w 0x127644d88a7093a 0x224c24e8bd1019d 0x2c645be449d8c86 0xe6420c47cd93be) (w 0x10ac2d2439b8736 0x8c45c44b17884e 0x1eb46a088610bda 0x1eb619885c5042a)) (q (w 0x44c4d78ed91451 0x266a514c33103be 0x155c6e2499b827a 0x2c666f685b90b7a) (w 0xd9c1c382830dd5 0xaa62d082a88507 0x12fa0f6c1e503d9 0x132455844bf8d7a))) (q (q (w 0x29be2618a6e8dd7 0x32da05dc6b90175 0x1ac404c4ab18d66 0x28561f28a148133) (w 0x1e4a372c6850dc9 0x1af41c947938c06 0x23f635888fc8727 0x23e2488c3a71221)) (q (w 0x296c62b48f98d5a 0x26fe09089be94b7 0x28ea1d4c0ff0751 0x7741454a3b866a) (w 0x1f5e35987d68517 0x7da3b2c5f90ec9 0x1ac430d41f7800a 0x3d635e80f48c37)))) (q (q (q (w 0x1e221c2cc230709 0x18442d647899dda 0xe8426b865f11fa 0x6a226bc3631396) (w 0xa4e6ba83430526 0x16b62e18e110685 0x136426e8c190721 0xede1db85488723)) (q (w 0x1714767821515a1 0x10942cd870e95a3 0xcc33882628b37 0x85456887ad0bbe) (w 0xcc619885c51d9e 0x2e0a2cdce9f0b35 0x16644ac47ad8666 0x260c0008976963b))) (q (q (w 0x195466484149647 0x30e2592ccdb07ba 0x158436786af0506 0x218c4e5886b0f76) (w 0x2ca62478e6e8507 0x296052863308b1 0x9c6b683630e3d 0x33a44038a1f09b2)) (q (w 0x158425c8c7b196a 0x2cfe36787308c67 0x28aa5a7c3bf0bc1 0xfa411e4b518b8a) (w 0x130c1ce80151656 0x13dc2798a8908a6 0x28c042423d8b8a 0x4360868d9c810b))))) (q (q (q (q (w 0x522362c6c500b5 0xec017841907be 0xee0708f3d024a 0x17b2070c5f91c49) (w 0x270455841498c56 0x2a26133898a8c57 0x1232370c6e11a41 0x1a6415b4b5387da)) (q (w 0x1eec73d42b7953a 0x34c445446998f4a 0xebc1d68a1296cb 0x12e43038a9d0f1e) (w 0xeb610085910d72 0x1ec475e89c70915 0x221c0ee8d6b0e46 0x3c407f8ac30e4e))) (q (q (w 0x250c1768201075a 0x49c09a812d11be 0x22a447a88e30a66 0x1acc2fc897113f6) (w 0x1ae4496895f133a 0x17f21d6c9a70b22 0x122c5e38e01081e 0x1ae44e3850513da)) (q (w 0x2f1a207c8311046 0x1e8c2fe83f9152a 0x31242d9848b0486 0xc241aa835f1d7a) (w 0x1c9c41186b70d72 0x1e3c3ba80f701fe 0xbb447781e7081e 0x1722121c5910972)))) (q (q (q (w 0x103c3d882430482 0x12e417688ef03ce 0x250c4af899d0b22 0x368c08882928483) (w 0x137c2a983a11a5a 0x77c19d85c509ba 0x32cc454812d118e 0x23bc47182410db2)) (q (w 0x250c35b82ed1052 0x24b425c895f133a 0xeb44ca89a70b22 0x2e240c181a48483) (w 0x35ac69b8ecb118e 0xf43dd8a2d0792 0x342c682886b10d2 0x19b4299871104fa))) (q (q (w 0x1b1c32186510c5a 0x245468885c50d86 0x1fe44fd8591099e 0x6964548335180e) (w 0x268c1d689950482 0x2d92120c9a7125a 0x17ec4b882438e2e 0x90649682410cb2)) (q (w 0xaf41f6805d1601 0x1761a68479016a 0x328c21380091d71 0x300a05ac5c5091a) (w 0x2d41e8805d1786 0x13e468885c50486 0xa4e41488e3099e 0x79c71482691371)))))))) (q (q (q (q (q (q (w 0x25c45a38495153a 0x164425c895f133a 0x20cc6d74269932a 0xcec4f686f28677) (w 0x26e4322855512ca 0x19a450582c68677 0x14141c989b4858f 0x181c54e878f075e)) (q (w 0x12e447786bd03ce 0xb1a1c9c20105da 0x270441c85c10a9a 0x201c40580e90c8a) (w 0x27141e883d71b96 0x27b45e389b51b4a 0x1af425c84cf0a0a 0x3a61f785910cb2))) (q (q (w 0xc2407f80f70841 0x3a43ba878f0c0e 0x14cc1c987c70676 0xa4c4ca820104d2) (w 0x1af4120895f133a 0x164447786590d6e 0x22a4176892d0972 0xcb475e40e99286)) (q (w 0xa4e1f68ca284d3 0x290a163c3c90012 0x269a19dcb331dca 0x16444d340e981d2) (w 0x1e3c28284bf0727 0xbb435b80f7061a 0x10543398d30875b 0x1f042f889710a66)))) (q (q (q (w 0x155445489df07a2 0x1e5c2828a9b09ba 0x2a7418683a10f1e 0xbb435b84b9133a) (w 0x38021ebc3ad0726 0xf442f889a70c86 0xe4c28289ed13be 0x1e3c75e830887db)) (q (w 0xbb435b899d07da 0xf5c07f8727044e 0x257c113822b0452 0x9121fcc943075a) (w 0x29f45de830905d2 0x1c9c193879d0f42 0x1adc4af899d01fe 0x14cc20c42e985da))) (q (q (w 0x91c03183f312e2 0x1942828bbd13be 0xf5c1d0878f0f2a 0xfe41748a9d061a) (w 0x1adc35e8241075a 0x22a417684b911de 0x250c07489a30726 0x34c416342e9925a)) (q (w 0x368c327844f0cda 0x265468885c51a0a 0x22a417481f90402 0x13e44a180e91346) (w 0x2d6a074c92d099e 0x1a5436b87a50b66 0x4b45e387cd0ff6 0x27b448b42c7980e))))) (q (q (q (q (w 0x2ccc71487e5091e 0x2f416383d31372 0x1af425c820303fa 0xb1e603812d026a) (w 0x38a4431848f0b35 0xba625c89b91222 0x1e2c2e086431359 0x89c11485ef0be2)) (q (w 0x2f403582471cc6 0x12e41e883d305d2 0x301c09681350d7a 0x18aa05ec2c70d66) (w 0x2f1c3e687f30d22 0x1acc16383b3017a 0x25c40d28995168e 0x267446f8533134e))) (q (q (w 0x1af4120892d12be 0x2f6454839301d2 0x38a41d989e90495 0x26545a386b3058e) (w 0x4b424a80bf0416 0x16446038971026a 0x267416989a70486 0x90449684b912be)) (q (w 0x2f605e89a30d7a 0x25c205fc4951c51 0x1a1407140e98a66 0x44c4638cb303b6) (w 0x6960898beb01e2 0x90605e899d050d 0x177c57c82110685 0x8462e285ad1a16)))) (q (q (q (w 0x90e05e87251a71 0x3c40828cb3118d 0x4e441488e2848f 0x22a435b824702d2) (w 0x91e05e823911f6 0x49c242870b14c1 0xe401a816901aa 0xb941318b970b22)) (q (w 0x22a4045823911f6 0x1f7201ac0bd1346 0x143412380350466 0x268c45480bd0116) (w 0x166a01ac243172e 0x2f1c1e983f11dae 0x287c28289ed0746 0x125c2de8807100a))) (q (q (w 0x164435c86b70972 0x4d421c8971048f 0x257c4ce86d9024e 0xbc401a8887017a) (w 0x2f4454899d172e 0x34e405e40358486 0x2f1c1fa85b68487 0x1f9450f8505100e)) (q (w 0x28945e342878b22 0xa1c26c83f107f6 0x90a143c5910972 0x4c41234035806a) (w 0x221c40088e30fda 0x158c46381e503be 0x257c4ce8971050e 0x77c3fc41318d6e)))))) (q (q (q (q (w 0x5bc0788cb3118e 0x8e447d88a9024e 0x24429986d9017a 0xd44d382410262) (w 0xd645486b7017a 0x1c5c69c413183b6 0x49c36c4241817a 0x392c11987dd1c62)) (q (w 0x8e447d81d711c6 0x77444388a9017a 0x269c09888c7006a 0x22a40ee88870a1a) (w 0xd601a8241017a 0x4c62e2832f15a1 0x16f412883ed1009 0x221c400831f03ba))) (q (q (w 0xc6c045810705f2 0x269c2c888a90122 0xd405e805b0666 0x164435c81a48123) (w 0xd402d89a71152 0x90e1998db6834b 0x49c14380e902dd 0x76c4ca8ce90d66)) (q (w 0x1df446388610ac6 0x24445481a50486 0x9044d386b90b22 0xd402d82070666) (w 0xd64ce84b9017a 0x24603f80730fb9 0x397a05ec3df1c89 0x1f72074cd6f192a)))) (q (q (w 0x35aa0d2c1410276 0x78c4cd42078f76 0x12ec25e8eea8483 0x2992121c4db09ba) (w 0x252440880670f76 0xd454442478b7e 0x10ea128c8e712fe 0x17e434b8ccd0a9a)) (w 0xb1e34b8b32850f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,67),(3,279805883643336828413030989832),(6,163),(7,119860593524869),(9,175930249486384),(10,119860593524871),(11,80273342496881),(12,1031444175731146949),(13,981897982155915292),(16,107598678076773038303551493),(17,8855468603954093998280),(20,35893415689915194277659305761903378558),(21,7584055313),(26,138546787311701),(29,4624924243810036982372559075074197),(34,2150145887743282344719585862893574),(36,69823015329823),(39,14906410425567597207584),(43,47834460454943),(45,12080611380),(46,594283460513596707646261690527),(47,130857051824305),(50,1630375),(58,828759099802001543),(60,7895967656007152246870),(62,139100301754455),(64,5131994374424140835061297017135237),(66,61964864567030738534408327),(68,6789217066326523355289),(72,9297848144166682435708),(73,495231632795869496454140788870),(75,1139534965237276850),(76,11363757328498919055401),(79,77682782100701645718757512),(82,72845898136035275568423069),(83,95043005503163956606282827004571210363482991749046278),(84,4219246330294658315468693994274948),(85,9335079439123485098071),(90,76171182104317894915047592),(91,65287897906426778783719557),(92,13134590742770001485897),(93,8523538463),(94,968388282584080529),(95,34155881069805111727505481),(97,7748447747163028619411),(98,170434436710450),(99,594274089346039146732810502280),(111,534850851360473661427392192535),(112,89464237222577361335427080),(113,4686022498754260336672),(114,68312389455026564260602003),(116,311735206190136958869126669605837936541830),(117,12081062043),(118,117661972979867),(122,1072088114281993258080122814504),(124,9482761462708236943513),(125,41875570517267705416708423041309573289),(129,3099179116718851145732),(133,1080963426908545158),(134,990910679572783251),(142,139102583947416),(149,534854478912727284358365380660),(152,623994323798572195143130456233),(164,1720499313610580090),(165,309519166034501308107826266180),(166,968391029953863732),(171,6641544022998964535348),(172,1966243),(173,26390829465622),(176,8412526037910505988148),(177,325347996309324410679767047771502469628041),(178,810733703290069013),(190,7859249834636969451655),(191,314470926228392185669124931588),(195,66196437058138960729112723),(196,15385147569556373020745),(197,1135028616360984731),(199,572025877991956553),(200,567043036882735784835784442009),(201,126034501659974902867107860),(210,9298127371192272715900),(214,999920077985456290),(215,76473007717341681539252392),(216,121510062096436),(217,67405731857672160349945996),(232,13577312605486161723433),(233,35666706271399372849913878),(234,1585318750780121105),(236,1139529467276009619),(243,15089819494550180372486),(244,118210990121107),(245,7969961830873889407109),(246,8117414155484079988869),(247,623990092004801210732938240155),(248,8412719710292843675780),(249,64079709839461163089862708),(250,7707850503865366739109016880250917),(251,767558490841837217783551795206),(259,29058474001),(261,38387564205347329960124464),(262,6247705149970195509013553187291140),(263,6936804533563708219540),(264,343044507341396075581234760853589404655764),(268,125909249663140),(271,810742502202318980),(272,67405731997284298554245260),(273,11073994836),(274,1026919682631049348),(278,30528992889953937791459348),(279,1139527816062607517),(282,124258706907271),(283,567642167764628043597491691458048284762148),(285,14647097636781151133702),(286,41875489365342743288519534220527435908),(287,4169459613796873404447),(288,6789117975588439728263),(289,6896306499370610955911931900362758),(291,1182081068274506861956818414068603488477265924),(294,95668787273862),(295,1139514621251829917),(296,138550613057660),(298,1031434828002959497),(299,4612194980716926902345),(300,105016045478050),(307,14429888665),(308,1000291219223707491427437420585),(309,13490364569),(310,307041168527758110209454997532),(312,3468402263757727236116),(314,968354193227153521),(316,1441220607819030569),(317,563014828164382742),(318,102266259734690),(319,71946818278980552561635438495902351366),(321,948372087028222228082637578316),(322,107598678058756990325727277),(323,59153181376103029644788629439710044166),(324,3726512548007385628713),(325,414371301919367185),(329,8338892204900095426694),(332,38387674840760930791587860),(334,71635791567149200395419796),(335,130857051734184),(338,594276508710383447080162173040),(340,120410952949913),(341,522450545680973844),(344,433311053604868139712348897324),(347,257522056684620191652699734036),(349,93702007941310781935829010),(355,12544240888116859805769),(358,11363757363134139375652),(362,4169450589554852831249),(365,41875570517267705379729359903497928861),(367,1720513057505927286),(368,8449626720235536687237),(369,9445872508950126370961),(382,102266662445202),(384,20804460563),(385,5792935244414451761278),(387,1387141674136010772),(391,37783101282021518633861149),(393,102266997989525),(402,20804059158),(406,4353940563682241404969),(407,76171182104325590422462597),(408,5111763976437981993371424422903961),(413,462801633332154305006859991990615723548678),(414,15385134029617613914138),(417,623988277361513036796581281932),(420,68914417101837637952241694),(422,131957435981998),(423,1017931177758515355),(424,75564874335441879278280861),(429,14906410421716219543593),(430,14020088509750529450013),(434,1441176622521909277),(437,8191327264454925869188),(438,4686036009553142128669),(439,140751918243993),(440,2576145827664243249198766473297964),(441,833250052092100637),(443,4169419070955470790685),(444,14906410421714944262173),(447,66498779238544706290983045),(448,8412616086263217971285),(450,520010609877164609504432314570898726731812),(453,107598124629397786098835497),(456,4237604392511371314471247240884434861034143816),(458,6936876266711109507465210471956484),(459,27381235811),(460,887298196832829572),(461,65289410579971019784634500),(462,950348591616016516),(463,990909030104375492),(468,287227781813469854648137752581),(472,309519165886913825475666452512),(475,132506520756425),(483,9298240002966613729413),(484,954875284611965060),(485,1026932878649892996),(486,1026937276696404100),(487,8191151593832687255694),(490,3210102804130436554759),(492,1468220762757849094),(493,8043748802220925706402),(507,3837346145831485734929),(511,126034501659974905484714052),(513,29961965646353279914391515904291907012083186728964),(515,7674552683927042113669),(517,563017031416004637),(521,6383334645262242160775),(527,125907571695751),(528,402913930839503727278540315113504108593156),(529,4381498177065304712005090233475088),(530,15053020595190753755202),(532,923326993851793540),(534,309521886043794948981476966473),(536,170432825565206),(537,986377388634980484),(538,990909029970157716),(541,32039670540121858879045636),(542,175928236548144),(543,3969690555134157295794631275832247299990831150),(544,3969690555134157295794631275832246199942234148),(549,118211795648564),(555,15369609357),(558,1918587496001439842308),(559,11363649242107861958661),(560,21475762193),(561,6937351633570501068157775008382980),(562,125908377215140),(563,4340906125292794197627600748216455),(565,122060220833990),(566,4612235509264678518844),(570,10470228001),(573,9445692331423550808116),(580,130855373947015),(581,1396180759228047401),(582,131956563624134),(584,111225344855152481960271920),(590,326710787149711423642776758645378847408198),(601,131955422724240),(602,14967029918),(607,188022797295635),(614,981902380739747986),(616,14020097521899197399100),(619,126038965866607537734197269),(624,27112800355),(638,1080967826297438376),(639,414375150210121760),(641,1945623765749301301),(642,3383639),(643,103367511432038388318232598),(644,1585329197550215200),(646,1085460430070161553),(648,2576168112700828905866535981408297),(649,1139532216055480348),(656,118211795820694),(658,7139853887564145093424474516594740),(670,129661795582611912733114394),(673,567042734651289897722386210948),(675,6789122479188201340937),(676,132506520756420),(679,210015244755031),(684,1585309404931293213),(685,12544348975607361216585),(686,1387164214124494893),(691,175925014896672),(694,10920940892388331790341),(695,55617266207344130883035289),(696,2515281262251981731506388558430236),(706,76170370375519958413639833),(709,14610393321811133169730),(710,1585317102317994015),(718,5132016674573996467982646822371460),(719,1135008821393170484),(723,1031423831812808851),(725,1720444885033402455),(729,262463237744544753136515039236),(737,138554573168781),(743,118211795779732),(746,6641516997552507002932),(748,262463237486290336104581316612),(753,423386199433322518),(755,7969930299079092543621),(756,2353026940507877404979661744947236),(757,8892362087703735025869),(761,130856045297830),(767,66498779238544706425299091),(768,279807395833728110513388732462),(770,1540298698364862486),(771,11363649242107862130708),(772,72543961910107639509582025),(773,102266125492391),(774,963883583378350217),(775,4169419053361137000477),(781,419248647526212502388084480795719975976966),(782,8855193846989065691166),(785,13429734148748914294828),(786,522479682739085332),(787,1711436586065690677),(790,1085493419445756077),(792,77380587593326032367927453),(793,2535593389368047301308287321112604),(797,111225787599531549271654441),(798,11843318662559812943920),(799,1135039063399170220),(800,1135037413527748780),(805,92368641335345),(806,1648386740299874343),(809,1072087508048020365558646218760),(811,131957436039342),(815,1711436585126035509),(817,16040583354),(827,7342614857994644135988),(833,19948751844240868136501252),(839,210015244501043),(844,15975411825577407356965),(846,1000371008844342418965220769836),(849,1080989268317118505),(866,1153040262131318836),(868,77682819043730490698145949),(869,37178453918299661143810121),(876,69824827269142),(880,9298190457325143670962),(882,107599010185720359486521405),(885,972895730300821651),(887,1711436585126035516),(888,309521885896220996390659399721),(889,210015244656719),(890,175925887311889),(891,7342195999587315269654),(904,210015244632158),(905,572017632124207136),(908,572025878461734934),(909,76170222797047273213313074),(910,1769950938648330244),(911,51683221012512),(912,1787965337157812228),(913,4279914870218672078880),(915,1823994134176776196),(916,3318039),(917,17181614233),(918,5132016674573996467982646822371463),(919,15237560077027937501210),(920,14020088513050473963612),(921,4612100396326377136148),(922,37783433354950489835978772),(923,67103463518288104782012558),(924,4169450606598088523824),(925,8228234263402434166814),(926,564563529583925776382690467982),(927,3318025),(928,3350793),(930,1540278906820042759),(932,5132016674573996467982646822371475),(933,3481873),(934,14352044320389790793794),(937,3252503),(938,6490633543660572011995913603325984),(939,1139543212849496240),(940,3350807),(941,3186971),(942,8707894651362471190696),(943,14563328084),(944,626464157218677831915835392145),(945,8191340775255015063585),(946,15680241424941248225288),(947,131952670801969),(949,122406432757876082136391684),(950,8707894651362471116941),(951,14020088513050675388461),(952,62870046294216368882516103),(953,8191345248066774179987),(956,10470162465),(957,1076480171736342663),(958,6789217066326523355284),(959,3547433),(960,210015244632147),(961,14499618272979467206722),(962,1783483730447679532),(963,8228216242956611608628),(964,8195039304453185191610059428675628),(965,1842030525603495980),(966,14942340130748496445506),(968,972895731307806868),(969,4132570614954423861292),(972,3547445),(973,2924855),(975,14496899225),(978,3547447),(979,118211258949768),(980,126035018231867610875183154),(981,3726481021160592318493),(982,118210990350505),(983,756685010740740136),(989,3547457),(990,314474553411886589506170372156),(991,1387164214594281513),(994,3252551),(999,3481929),(1000,3514697),(1002,1026900988382969956),(1003,940872212773717115899065573449),(1004,14610298737421724516418),(1005,954843394345042004),(1006,1134987379439861884),(1007,80273342496894),(1008,131951194325124),(1009,8117288054694178029629),(1011,1139531116745236676),(1012,8855396506223854534768),(1016,12544240880419607224340),(1018,572025877991956550),(1019,1878069769795043388),(1022,963850593599782998),(1023,14429790361),(1025,83572682702980),(1030,27716673567),(1031,810728206269186100),(1033,125908914118852),(1034,2109620690476213338361293927948305),(1035,4888600521627108275957651102302260),(1036,17181614206),(1037,3449189),(1038,3481957),(1039,8855513641600037798089),(1045,9445872508951536042152),(1047,107598382910851808959569961),(1052,3481969),(1053,126034354072493372836585513),(1056,124826092412252981700476978),(1057,9335034403677772824780),(1058,1657456611449176112),(1059,68915560935102388437680265),(1060,7896021699202881994838),(1061,563012082606710825),(1062,170430141186079),(1063,63145550647122476797166260155119534116),(1065,77380587593326032837787810),(1066,76472417308913291784069273),(1071,126038892039111492982579236),(1079,8449626696043126374533),(1080,6641516992599805034512),(1081,54710129053215347442876561),(1082,6174728223),(1085,959366236633997340),(1095,968366839288701063),(1099,972891332455571592),(1100,3969700083538891580488533408245047315499696164),(1106,119860593524888),(1111,68916741666347340694462600),(1112,7895895594564756512854),(1115,50583374020639),(1116,1026930674659663941),(1125,1049857178344461149403657568286),(1126,968358042658701342),(1129,689133764974657566),(1135,14496997529),(1139,14295670937),(1140,37783101313557161385992224),(1141,210015244632095),(1144,62871485144765414771884167),(1145,65289853518005418479820852),(1147,1878069770868924493),(1148,126035128835757662777286697),(1149,138550881255464),(1150,15385147558008749203492),(1151,15385147558010427047996),(1152,69275474387029),(1153,68727664967709),(1155,12544348983853429989396),(1156,69826370732063),(1157,14564368510),(1158,7047444454062500708488),(1159,126035128867289459990233148),(1160,126034354072506568654004260),(1161,139103590260905),(1166,54504960172517318662278337321499131945),(1167,4624934140076169162931527503552660),(1177,7859249834636835233937),(1183,12101573076290862874632),(1187,132506319446217),(1188,31435465871218028027576328),(1189,21475328029),(1190,8458230325794783761826883509592132),(1192,131957436039341),(1194,562167573939998184095022024673987029123116),(1195,636377653200402804079133630633),(1196,572017632124469280),(1198,10921224649951651635236),(1200,210015244697691),(1201,1139511872942481555),(1202,15053052129185043718210),(1213,981901280825409620),(1219,55617266225352479594938429),(1224,1026940575633997924),(1229,55616491376532992417734791),(1232,119860593524862),(1236,7785431311701242953865),(1237,14430150840),(1239,6936804533563372576901),(1240,1720444885033467998),(1241,210015244755038),(1242,12618104422856248696854),(1243,6383316631413488566420),(1244,15053020596840490975298),(1245,4612194980716322824228),(1246,210015244501075),(1247,4624934147632545862865663305187485),(1248,3416421),(1249,13171484235866900856912),(1250,210015244501051),(1251,3383607),(1252,210015244754975),(1253,3416445),(1254,1387177412491911188),(1255,14966956190),(1256,4612235513113573171232),(1257,7564052382712138514580),(1258,633901773896662856317873365173),(1259,15973376166),(1260,227057674731542),(1261,69822545387549),(1262,8117526769666905841817),(1263,1540282755446382662),(1264,981899631221940350),(1265,626470203286797579894965649436),(1266,170430141210655),(1267,105015374364819),(1269,72845455265533977341075592),(1270,3383679),(1271,1135017067729715261),(1272,4686036008453630820412),(1273,56826191963905616159858828),(1274,7822108621017824526366),(1275,66499000599473590939918484),(1276,562996688168853533),(1278,7969952822025367224453),(1279,2535603292889062655211326757535792),(1280,62870046294220767264604295),(1281,14496997545),(1282,1585336893997441097),(1283,119307279958088),(1284,14563311688),(1285,1787976885251268612),(1286,564556275143456272935235666085),(1287,3121473),(1288,277332120402534598015944507438),(1290,1017932277471658191),(1291,125908511432872),(1292,4612235486722340978717),(1293,2548021),(1294,1157557611426259140),(1295,3416405),(1296,15532667456958207696913),(1297,81922072674356),(1299,69827377405983),(1300,524943402849005674570034913364),(1301,124259243991206),(1302,3514721),(1303,423388946534629408),(1304,7584071697),(1305,423382349464862752),(1306,594280438199043157025853948038),(1307,972895731106521238),(1308,3449173),(1309,458084968287831384685550485596),(1310,3969701444668399836492560084647791767146840092),(1311,9335025395928628043977),(1312,101715093651496),(1314,5132043909859360581162755589120148),(1315,38387564232378274579873840),(1316,4612235509262530633757),(1317,57429843203460139597349006),(1318,689132662241525788),(1319,25994340227052891329839108),(1320,77682818994189793674821800),(1321,7969952819276588228756),(1322,8818331890087829471368),(1323,5132043907440438895658787702775953),(1324,522446697188851741),(1325,9445872508950931882172),(1326,175930249314333),(1327,8855126288044705611828),(1329,262470492037476332793191841836),(1331,21475229727),(1332,132506520838351),(1333,96723547763145947482497056),(1334,9445872513898734067869),(1335,9224371956382870790301),(1336,562979093835186208),(1337,9334881263145278742681),(1338,6198831172421740118044),(1339,23689822240),(1340,508967235931676704),(1341,124259243991208),(1342,3416373),(1343,9445872508949925167261),(1344,13490266265),(1345,995415928467341340),(1346,124258102870167),(1347,995412629462950021),(1349,119307279974472),(1350,8080646798916378140820),(1351,65289853518005418546667573),(1352,194069506990109),(1353,7969961829224622055559),(1355,3137857),(1356,35062243352583761979244564),(1357,3514709),(1359,17181352105),(1360,139104395911369),(1361,131956563361958),(1362,101715094257704),(1363,445705566861896854066581282848),(1364,9335052421375286984858),(1365,53171695959888301799214958101689344032),(1366,77380550699847784177729740),(1367,1130522268155822230),(1368,107598235323386772274618404),(1369,3449161),(1370,9224371956933029240979),(1371,810723254305456161),(1372,15369552038),(1373,2353017033360195295243216618029064),(1374,571990141380640800),(1375,29962043701683733706937544618091575413189802213417),(1376,4279914870218672046100),(1377,65289410566464070132859025),(1378,67102393444997844392067102),(1379,14295572633),(1380,309517654655852345189689081929),(1381,7932910683750807928884),(1382,1441214007192395808),(1383,125908511170695),(1384,8449563658843288051844),(1385,7969952822022145908869),(1386,7969822190145161560073),(1387,124255954919495),(1388,8117540287059971874949),(1389,15167725703),(1390,846777897163235461),(1391,38388006981251042021621798),(1392,116560648372276),(1393,36890438091371539232572340068531896455),(1394,17181630677),(1395,3449175),(1396,66196547657539709675143308),(1397,1585310504442920991),(1398,101716705206406),(1399,990909030103941206),(1400,4686036008453496340512),(1401,131957436039359),(1402,1022420481855627428),(1403,31435797822528365793714184),(1404,116561655931021),(1405,1022418282630906004),(1406,900801843922632732),(1407,1139528367697362984),(1409,1031448573777617060),(1410,1017933926738911410),(1411,2576175539736601708340870654853168),(1412,8707894651365021622478),(1413,567042432309113992829350510724),(1414,846777897163399315),(1415,12101532526851450544145),(1416,10604445729),(1417,118759336771736),(1418,14094330355657059778654),(1419,14967029965),(1420,58488567378208455645353970348891406368),(1421,31435539658194323000000520),(1422,572017631184551967),(1423,3137847),(1424,572024229193990182),(1425,1139536064413335652),(1426,8855455087657519489220),(1427,1139531116677685405),(1428,1585313803246575648),(1429,9298240002969432588484),(1430,7932901679850289528979),(1431,1080943083862237225),(1432,1139514621721690274),(1433,12544240884268099321929),(1434,1080950779504418839),(1435,3449129),(1436,68915560935102388437680260),(1437,89464348029142593159110694),(1438,65288783476248604302254213),(1439,14020097521898996146268),(1440,37783433390979286519218208),(1441,131951059410985),(1442,1387172460931489828),(1444,16913399992),(1445,940937195820136431177092005973),(1446,1540300897388216390),(1447,1031448572972007557),(1448,125908511432870),(1449,8855455086557940744326),(1450,89464680070535919931039782),(1451,968373436358566035),(1452,170432825565222),(1453,170432825540646),(1454,572024230804848671),(1455,1139536614974398665),(1456,8855464086055177527368),(1457,1139536614974398628),(1460,170432221585446),(1461,1080961229026295973),(1462,8191138083033805144206),(1463,8412616116498780954676),(1466,981897982156111924),(1469,125355601207437),(1470,210015244730462),(1472,4686036009553142448160),(1473,14430052536),(1474,63145550647122476797166260155119796292),(1476,851279847053607069),(1477,940937193163764738970587004988),(1479,34156213156234434437316640),(1480,34156139369258139599110176),(1481,34155881060794063376662560),(1482,99136086627470547662479430),(1483,141295700902000),(1485,35061985075642132422959124),(1486,2353026940507877404997256078737476),(1487,10920981453922841731110),(1488,572022029969694752),(1490,11843318661460032618513),(1494,14564368470),(1495,109960827379793),(1497,1139536614974136484),(1502,3481897),(1503,1531287651087982660),(1506,38387674840774673277624340),(1507,1540300897388240966),(1509,846776247694557221),(1510,122060220833942),(1514,193520221102097),(1515,14295834808),(1516,1031448573777313925),(1523,117659019239464),(1526,4868288396625371420215267113943176),(1528,50582903980064),(1534,4259921471595861738615137882067529445834866732),(1535,132505581248678),(1536,14295695513),(1538,13490389145),(1539,69824827531286),(1542,999919528296767689),(1543,122060220833993),(1544,4686035962269914054678),(1545,194072325898262),(1546,1711506404651393084),(1549,7969961827575153287318),(1550,1711436585662906427),(1553,13134604256868827963428),(1554,1139542110049312935),(1555,1720563082667417622),(1559,61146779975907051915234803731243515908),(1561,108312969494662),(1562,175930249535520),(1563,6936791021115223023769),(1565,1720444884832141391),(1567,1720444884563640379),(1568,1085485721589112977),(1570,2271899778577775274351287710793772),(1572,1819512527466668073),(1573,31435539658194322865782792),(1574,519972560421519405021911862392804667146284),(1576,12544308438262912557124),(1577,76473265944715673285705885),(1580,68916741670855888258367620),(1581,8818561598410118725766),(1582,1153060606586691772),(1584,138549069316191),(1587,8412697195593711812805),(1588,564566552341255224669725327508),(1589,14942434715137905098818),(1590,121501403971616),(1591,38388006981262588705939476),(1592,210015244730478),(1593,120960709206164),(1597,1585335794620080160),(1598,193522435866653),(1600,1765458338164301830),(1601,999917328065151126),(1602,972895731106103431),(1603,972895731106177159),(1605,126035128889807458127224900),(1607,4624854909797813294788254985568404),(1608,65287861030954679141466247),(1609,531457744734257174),(1611,7969930301278451204229),(1612,209460992016416),(1613,7969961829225025052831),(1614,7969930299079226695815),(1615,68916741666347340694356100),(1617,124258102870150),(1618,8892303531561723240583),(1620,72543777397622658661744776),(1621,972891882211819653),(1622,68916741666351189388239046),(1623,257522057164172478927826354196),(1629,138555311235258),(1630,8191327264454925795460),(1633,16913400024),(1634,17181614281),(1635,139104395894985),(1636,131957436063918),(1637,106397573658617517695336480),(1639,6653437518338606477285825278672902),(1642,828755249295925287),(1643,4279914870218672021524),(1645,1949922),(1648,968358042658701438),(1653,980480550969046753614878007362),(1656,508966138500841489),(1657,7969822189595405721735),(1658,7969822190145161560199),(1661,9335083926778918805640),(1664,193519885615135),(1665,16980517048),(1666,15839568036),(1668,55616491367525793297211525),(1669,15839568068),(1670,415998331756530938785947517062),(1671,65289927187903518518485139),(1672,1949925),(1673,1876079),(1674,14093884491595489370191),(1676,126035018231857714398117941),(1677,57128128270896396512624776),(1678,12544240884268099248148),(1679,14362591327),(1680,137454323122354),(1681,999919528296767638),(1682,990910679573217413),(1683,16980517080),(1685,828755249295843365),(1686,8449626707038980866180),(1687,188574767702038),(1688,17181515929),(1689,8449559153044570308740),(1694,8117540287063193264261),(1695,1153054011597119655),(1700,8449581680390569533588),(1701,972895730502500488),(1704,131954817769489),(1705,544758906216522944908151144581),(1706,572001136362651679),(1707,17181352089),(1708,69827377405990),(1709,972895731106570390),(1710,846776247694598292),(1712,1139528917520588948),(1713,1139528917520195732),(1714,55616823417926319323906193),(1715,972894631594926228),(1716,193520355475487),(1717,21475172369),(1718,26296571781038489540403204),(1722,98967322140813),(1723,8892303531561589022856),(1724,8449626718586067517589),(1726,1080988170349756551),(1727,17181630665),(1728,828758550046343313),(1729,972895731106242695),(1730,2353039321721917269672125079879748),(1733,17248944253),(1734,71637267500358471861739718),(1735,13577312602188096593959),(1738,131957436039345),(1739,9335025395928627650713),(1741,132505044328614),(1745,15369535652),(1747,4279883343370805026836),(1750,1135039063399170237),(1751,13577312605488242360361),(1752,17248002161),(1753,14020088513050675216429),(1754,633901773564598940041336864925),(1756,8707894651362471149736),(1758,9335137994716076212392),(1760,10604380193),(1761,20804706326),(1766,25568968752),(1767,163285999960102),(1768,72241361421226820662214808),(1769,210015244689502),(1772,950360688592978068),(1773,69218825511269061470101669),(1774,1139536614974202029),(1775,131957302001805),(1777,193524851769424),(1781,1022438075987951764),(1782,193520355352608),(1783,9335137994716143583432),(1784,881448370804924729788667109449),(1786,1157541660789178452),(1787,131955958874196),(1788,38387564232378274579816496),(1789,19948973304261589440970756),(1790,13577312605488242303024),(1792,210015244632151),(1793,1139532215585317016),(1794,12101532534548770398276),(1797,8818372425783212032136),(1798,1076474121133744278),(1801,1071965575448985769),(1804,124259243729031),(1806,14610298740171107565634),(1807,210015244476503),(1809,990909029500002437),(1812,30528845347533144522883145),(1816,55616823417928518548504709),(1818,549711271242537766876087525511),(1819,95668787273879),(1820,462803294684612302385835136585681315487765),(1821,69824827228191),(1823,4381493223491685054086858595696774),(1826,7933036810931807658129),(1827,1472713363241877508),(1829,55616823417928518548480145),(1832,1585336893997506640),(1833,12987079847172782088265),(1837,175934544945193),(1838,11363649245956354228265),(1845,175929444237353),(1848,32038674249289998237229062),(1850,20805115926),(1855,8458230325794783761826883509592137),(1858,17614319690372888063741565640026431525),(1861,14020088513050675290157),(1862,6937316980619277223369842771656711),(1864,14020088509751603200059),(1865,716156463525953662),(1866,1711436585663037499),(1870,1720444884563509307),(1876,59847953106111429574983815),(1878,13577312604388730732585),(1879,1135026966690889852),(1880,981897982156013608),(1881,980480551374911158081626349634),(1884,623994323798635252136325742724),(1886,1819512527668027438),(1889,810733705034899477),(1890,42041906563379013144303608042341171345),(1892,725166961448943632),(1893,725163654659670032),(1895,125907236200617),(1908,107603142224867673034735652),(1913,33234432276462064907950048440422006856),(1920,5213203259137621209263462988292265),(1922,132506319184038),(1923,1153060608063275196),(1924,1153060607593504956),(1930,16175087791),(1936,4686036008453496561724),(1937,119308286492712),(1941,837766848812695697),(1944,1031448572972146821),(1948,228704727564368),(1955,1085498916467212414),(1956,572008833749401632),(1957,9740205148234359816196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1511459 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f421287590575 0x2522174c69b0976 0x125c1d3806d0bf2 0x7744c1889f1516) (w 0xd646e68e9085e3 0x190c4ae85ec8637 0x20e42e9863b0b82 0x215c42c877f1036)) (q (w 0x17dc3b781fd10ba 0x7f636786130d5a 0x144449a820b14c5 0x155c2b28591198a) (w 0x1964498893d0e2e 0x251435c86cf0dc6 0x24dc2fb844b1272 0xb4c4a2831b03fa))) (q (q (w 0x7f602d86ad0c26 0x2c1a18dc063127d 0x19644a2871708f6 0x76c55343938dc6) (w 0xf8c64e43a3916a 0x24dc0fe8392875b 0x16c30986ad0bee 0x62441a41fd85a6)) (q (w 0x16c30985f70cd6 0x6261698935092a 0x2a6c302885b0e61 0x12e464584d90fe6) (w 0x24e41e883a1024e 0x2f420d841d1c7e 0xe8c43c8871075a 0x225429985610936)))) (q (q (q (w 0x1ab42fb88ed090a 0x6241f7805b0c26 0x7b40ab40bd83fa 0x10740b588d10362) (w 0x2adc0eb887901e2 0x2e4467884dd039e 0x19ac41a8a1f07de 0x1a4c1a986e50742)) (q (w 0x15844ff83a30dde 0x27040c486ad0a66 0xb4c33588351396 0x225402d86130bee) (w 0x24da05ec1fd017a 0x55e2a9856113ba 0x6262b0844b126d 0x7f630f856b0859))) (q (q (w 0x251432186cf18e1 0xe8e1e184f68727 0x330a1d9c5070651 0xf5e02d86e30cb2) (w 0xfb63b181d70e75 0x38a1f8c58701c5 0x16a1fac1d70b32 0xcdc44a41898312)) (q (w 0x17540b543f98d8e 0x146c25b84dd01e2 0x234444a86eb027e 0x134443c8d690a4a) (w 0x287c4e58a2d1ad6 0x218c43486af0f76 0x112c4d9893710d6 0x246c0c4805b128a))))) (q (q (q (q (w 0x11721fdc58707f2 0x80c20084bd00ce 0x24445598b331a3a 0x102c4038809143e) (w 0x24d45b785f90b72 0x171c02d86af0312 0x161c1fc891b07be 0x24dc36783fb07a2)) (q (w 0x80e02d89450896 0x103e1f0808d1c7d 0x41447f8353033d 0x100440787cb0302) (w 0x23b471f806300fe 0x17e447883d100b6 0x28c207893516de 0x16a443c88b50952))) (q (q (w 0xfb40ee81db16ea 0x2f44a08203039e 0x246c0c488ed0b8e 0xfec28a847707f2) (w 0x80e44a844b126e 0x209406d875b02f5 0xba4311853d09ba 0x1ba45028437188a)) (q (w 0x28b43c38c1d1b66 0x23443d28a1f1396 0xfd4435886310d2 0x7cc20586bb1366) (w 0x13e4498893d126a 0x1abc36785870312 0x16c4a2844b126e 0x81c43540db8406)))) (q (q (q (w 0x103c4d9887902f7 0x225406d8b831476 0x251422589370d5e 0x23b42c383fb0a2a) (w 0xfe448d818900b6 0x7ce1fc8a1681b7 0xf6c40784a5192d 0x348c26489a907c2)) (q (w 0x80e47685190a3a 0x80c56580871a95 0x7cc49d80bd1282 0xf6e06d83f91236) (w 0xf6c1dc8c0d102d 0x25041018acb010e 0x246c0f9893b017a 0x2c4a0f9c0db07f2))) (q (q (w 0x2aaa0f9c1f307f2 0x26cc24786210b62 0x25141fe8c1d0fae 0x1eec4f687cf10b6) (w 0x1fbc3f287eb1536 0x24ec0b08b6f1666 0x246c0c48931127a 0x1abc0f9893507f2)) (q (w 0x1144066416180b6 0x27b41c98d10819b 0x1abc0c484d90fca 0x14741e8816100b6) (w 0x24dc06d8519096e 0x81c4084203829a 0x21e40e784970b7e 0xe40048e3f02d6)))))) (q (q (q (q (q (w 0xe842f08d330062 0x1b1c2cf81610406 0x147425b86a507a2 0x16c37188ed0a32) (w 0x36c1fc891b0312 0x53449b81f3126a 0x1aec1fa40db912a 0x23444a2814d8d9e)) (q (w 0x16c44a80db027e 0x1eec61a40db8312 0x5866268a6310d6 0xd9c1658c991d15) (w 0x2a5c2a741898d5a 0x2a040c841f38ace 0x22541dd841d0362 0xf4409383b28323))) (q (q (w 0x12ac0f2841b02d6 0x22d45268d6b10f2 0x240c3dd87a515ce 0x16442a7886b10ca) (w 0x25044a286bd0d9e 0x225406d8939017a 0x64449d86ad099e 0x153c4a240bd80b6)) (q (w 0x64626c87e513da 0x6c60ed8369061d 0x76c1b4856909fd 0x183456d8ca28407) (w 0x158425c84d8840f 0xe841dd89370d5e 0x21c46bb430f80b6 0x287c6b5830f10f2)))) (q (q (q (w 0x153c43588630f76 0x36c49c805b128a 0xc3e44a8a41126a 0x2f420c8677126d) (w 0xe4e06d893900b6 0x2514367859101c5 0x16c0ab8393156e 0x24d406d89390d7a)) (q (w 0x153a0abc8951482 0x21c44a2817b82f6 0x225452080db1272 0x12e40c8439380b6) (w 0xe4c05e89370ac2 0x24ec35681570742 0x24e402d8935061e 0x250444a8a4101b6))) (q (q (w 0x4aa05ec8b507ae 0x5ec49b8a4d1d96 0x16c4a2818f0176 0x225452080db1272) (w 0x58c688412b817a 0x203c2628c5909e6 0x234443c807f00e6 0x63c05d817b126e)) (q (w 0xcdc06d893900b6 0x57c0aa83ef1482 0x2f40958945112a 0xdcc36340bd8d8e) (w 0x2f602d8895017a 0x24dc02d818f1269 0x2f429589390a62 0x3b407586aa80b7))))) (q (q (q (q (w 0x16e02d894481b7 0xa0a076c8071651 0xf4c58d412b904e 0x16c44a4157890e) (w 0x3b647b80ec80b7 0x2f402d85331129 0x2f632181d080b7 0x2cca05bc111016d)) (q (w 0x12f415d415f85d2 0x76c52e41638d36 0x263468f8b808323 0x2bac6f6878c8507) (w 0xc3e0eb80491d7a 0xdce11487a5064d 0x22021c9c43b1665 0x73c0f2838d174a))) (q (q (w 0x15b406c84208767 0x271c0c98b370652 0xb4c3d887b30f6a 0x64e17686bb0bee) (w 0x8ac01084951e95 0x20e4122824b1d5a 0x299c4658bbd103a 0x17dc4a78193071a)) (q (w 0x1ca439f82010d6a 0xb4c17682891d7a 0x8635d832d130a 0x1e6419480d90c0d) (w 0x18044b0886b0f4a 0x10847a581d10c8a 0xa2475e873f06aa 0x92c35d832d05da)))) (q (q (q (w 0x17dc16982450456 0x286c22f41938402 0x64c001856d0576 0x75c4658bbd1072) (w 0x80435a85f7129e 0xbb41448ebd0e52 0x1aec196898505a6 0x258430041938042)) (q (w 0x1c4c3d8864513da 0x18546358193071a 0xa241aa8ebd0042 0x253c4c282ed065a) (w 0x5a2010c6bb05a6 0x22040c9c8b1066a 0x26c08981df0182 0x37419e8357117e))) (q (q (w 0xaec05680d70006 0x271432d85991a3e 0x49c30086d7187e 0x2d6c194822b0452) (w 0x1d2c4e387b30c2e 0x1d443a3889f0f6e 0x25843a687430f06 0x1bcc4c2894f0d76)) (q (w 0xb4c1c687b113da 0xbcc3c4409b8c2a 0x1bcc3c6809b0d2a 0x1aec4a7898512c2) (w 0x1ec44f686170c2a 0xa2204dc2d3071a 0x1e3402d82ed04d2 0x27b44b086f30136))))))) (q (q (q (q (q (q (w 0x253c4c2838d0f62 0x26e30a86bb05a6 0xaec09380d70325 0x227c08989c70652) (w 0x25d41d3891c815b 0x9ac19a8969045e 0x184c4c580ad0f92 0x1d443e1889f039e)) (q (w 0x1aec4a789850f06 0x77444081d70c2a 0x8402d81db117e 0x22c40b440ad8136) (w 0xca4093833512c6 0x306089886b0f4a 0x3044b086f30159 0x73c309898b0d76))) (q (q (w 0x22040ed88bf113e 0x26c010805b03ba 0x2b41758d5c815b 0x22fc02d811306f6) (w 0x262c0ed889f0042 0x18b204dc6130136 0xbcc19e40ad8b8a 0x35e419140c18dae)) (q (w 0x2a1428f40dd95ea 0x28d41f58d7d0327 0x5662e281590982 0xd22117c1dd0711) (w 0x14bc69e8ac31922 0xd0a19ec1150356 0x3cac14680ab066a 0x6840c181b50196)))) (q (q (q (w 0xd244c1809d06fe 0x5ac0b98c91027e 0x77c08a81ab120a 0xd22146c33d0a62) (w 0x1f5219ec1ab027a 0x60c0c0827d08ce 0xcf40f089051496 0x153c4cb43498142)) (q (w 0x130c1a080ee8773 0x2bc4c8827d0faa 0x24140e180b30162 0x29bc1a2827c8683) (w 0x2cc0df80b11322 0x6fe05180a1120a 0xf2a1e9cd2f184d 0xf5e27884f50a5a))) (q (q (w 0x1af45738501096e 0xf6c43283d287b7 0x265c2c38127033a 0x6641a081bf0392) (w 0x6540f080a1013a 0x50c3ea41bf8146 0x6fc4c183d3828a 0x28c05081e10682)) (q (w 0x6560ca8199013a 0x6fe2d185a11321 0x13141ce82351321 0x24141eb86a50986) (w 0x6740ca833f0706 0x65604e80a30332 0x184064c0c90905 0x72c1f382b5057a))))) (q (q (q (q (w 0x1f540c28145002a 0x2740f085ff0346 0x28c0df80b1032a 0x65c1e981c48333) (w 0x28c0f081bf0332 0x22820ccc0b1013a 0xcfe0e28235867a 0x27411a4197832e)) (q (w 0xe0e039828c8683 0x34a02ac0550191 0xabc02a806108de 0xd040e582b5057a) (w 0x68c3ea8185002a 0x28c0f081970bfe 0x3260588195013a 0x27415783491141))) (q (q (w 0x15d44fb41978162 0xd2603988a08683 0x2c41a4819701a5 0xd044c884710332) (w 0x32405181e1032a 0x14c45618c588193 0x1f5426288a1067a 0xcfa064c09d0192)) (q (w 0x13143ea41978306 0x5ac561807318b2 0x6660e088a10a62 0x65c0cc82350385) (w 0x2414064827d0306 0x2644059809d0142 0x28c0f081950682 0x32408a88a08193)))) (q (q (q (w 0x26d41b18d6c8193 0x6344a986bd0dda 0x272c4cb86cf0b0e 0x1364013886515ce) (w 0xee44318a1f09ba 0x44ca85610d5e 0x260c06489770972 0xd420cac0a3037e)) (q (w 0x1b7c55a82fb033a 0x2bc4c8827d0faa 0x28448280b30162 0x65e0ca809d0146) (w 0x5144c18c07132d 0x72c0c081270faa 0x2740f081970392 0x3260ca80c912ee))) (q (q (w 0x34c237823500c1 0x198c15a82af00aa 0x2db202ac90504fa 0x15602a8277046a) (w 0x1544c88185067d 0x65404e80a303c2 0xcfa02ac0a10192 0x78402a87d50302)) (q (w 0x154202ac195013a 0xd2c1a380ef0336 0x264413e87d50996 0x2cc05880af0372) (w 0x6540648055037a 0x241405080a3013a 0x28608288a080ab 0x2cb44f6854f1305)))))) (q (q (q (q (q (w 0x32626889e710a2 0x3be3cc86991689 0x265a0cac3371c95 0x16c4ca86b10192) (w 0xd4c5c4824f0aa6 0x2c4050819f0342 0x60402a81e1120a 0x65e23889908193)) (q (w 0x96429f80d1088e 0x284482819f0342 0x1540f080c9038a 0x265a064c2350302) (w 0x154c358858713e2 0x2e2402d81c706a6 0x70c058824f132a 0x66648281e10302))) (q (q (w 0x8d40cc80a10341 0x3240c0805503c2 0x324050819e8193 0x28602a81e10302) (w 0x161c24a836308d9 0x2144b589970d9e 0x32605087d503c2 0x1cd450f865b1e71)) (q (w 0x12b20ccc56109ba 0x28040bf847107de 0x66445080ff01ee 0x6fc4c185ab0fea) (w 0x1540f086590192 0x161c05087d50082 0x3264cb86cf0d6e 0x12a40df83b91305)))) (q (q (q (w 0x1f5402a81e11402 0xd0a0ccc8a10142 0x6644c94125824a 0xd8c37640c98192) (w 0x272c36786b70ac2 0x3264cb80c910c6 0x2abc156824f0e09 0x2fb429583eb00c2)) (q (w 0x2bc48288a100e6 0x19642bf81450b46 0x1f540f081bf010a 0x6fc030c4490142) (w 0x3244ca80011306 0x66e50088a08333 0x1f540f080550332 0x18bc22c41998142))) (q (q (w 0x6644c9819d8952 0x6fc042857f079a 0x3244ca80011306 0x2843ea805503c2) (w 0x7840cd40c9899e 0x18405087d500aa 0x1542bf819d1326 0x6fc04284cf079a)) (q (w 0x260c05087d503c2 0x90a030c0c90972 0x287c4f680f11a2a 0xd4c40388050366) (w 0x161c24a846d0b6a 0x4920ccc5610d26 0x264c25480a51402 0x10402a898f0332))))) (q (q (q (q (w 0x25ac4cb86b705fe 0x260c0df8085079a 0x1f540f080c90972 0x1844ca84cf0142) (w 0x184223819a80c3 0x32425c8983037e 0x2843ea805503c2 0xff456b866880c3)) (q (w 0x2960a08c84810b 0x74a064c2f50bb1 0x292435e81330d26 0x235c45e85930ad2) (w 0x66609c87e0824b 0x66e4c5803512fd 0x1ef20cec11f13f9 0xe469641b38d9e))) (q (q (w 0x14b41dd8d491606 0x6f6338875c8373 0x25f20dfccc51139 0x941ca41c18002) (w 0x1fa40f587e08393 0x72e29481410276 0x23520e9c26f0c81 0x94445441eb8b32)) (q (w 0x15842b488bc846b 0x177c14d829c84b3 0x272c1c8429b936e 0x16242c78619143e) (w 0x2b3451788e90f66 0x158425c86af05a6 0xc6411e8d0a853b 0x171423283bb1e62)))) (q (q (q (w 0x2a14642423d8d8e 0x283c31342ad87d6 0xbf404b40138026 0x195c1378db8855f) (w 0xc666f7882a856b 0x84202fc05f0cfd 0x1fdc22688071bc6 0x2b442b083a10792)) (q (w 0x3b3c7808ad0867f 0x18f41c743478b8a 0x23fa1a4c49505a6 0x744399883509ae) (w 0x158416983631136 0x18fc6dc4351913a 0xee623984ac8723 0x6e21e6c5271a95))) (q (q (w 0x245a941b98986 0x2cac14b821f084e 0xa5e2e28d0b1b46 0x2b221e9c26f0699) (w 0x12e41ebc6130bea 0x26bc13a43db8ac2 0xf86199896306f6 0xf9e69e810d002d)) (q (w 0x1ec44f680050709 0x5a1c2c7b31382 0x5040aa8419077a 0x14c429083df03d2) (w 0x2c3c32987d287db 0x32a21fcc06d03ba 0x1a9428b851b02aa 0xfee2958a7b07be)))))))) (q (q (q (q (q (q (q (w 0x22fa207c56107ad 0x8da210c8bd0002 0x23e211bc20114fa 0x2aa216c2370aa6) (w 0x10e6000897d17ae 0xe3c16582c51631 0xb2e2c981d7186a 0x238445385310549)) (q (w 0x1ecc37a88850596 0xc243cb8a7d145a 0x24ac4cc895b06c6 0xb1c55842a59346) (w 0x2a6c3ca881d0ac2 0x149c30442c78f2e 0x112e4ed88ce8597 0x3b2a228c1d71aa9))) (q (q (w 0x1340bf445d80da 0x1ae45e385ab136a 0xd54144417f8b22 0x1a5c15b42ef85de) (w 0x244479c422d845a 0x117e3578c6e856f 0x1ab44e089cb109d 0x1a9451b44678c26)) (q (w 0x1abc356897688db 0x12e42c88e2888df 0x1f3c3e28cce88f7 0x1fac2ca858b00ce) (w 0x7f426c8e291576 0x1b3c1d385f90d5a 0xa1a0fec56108f6 0x1f3c40e840500ce)))) (q (q (q (w 0x582143c3a70bf2 0x16440f989d102ae 0x153a0abc1890bf2 0x11ee428816193da) (w 0x1df4137865105b5 0x74c33e42db8242 0x936576824d03a7 0x8b2241c0491119)) (q (w 0x8b61d385f90402 0x121e2bb857f12f5 0x2a1a247ca871a49 0x67469e86a5128e) (w 0x1a6c7468394833b 0x2b9c72e83070756 0x21943bf87991076 0x8042fc886b10c6))) (q (q (w 0xe5656d87de860f 0x265a24dc5331155 0x133c4d2840f0262 0x25cc25c8001006a) (w 0x1f7c0838d648263 0x1d413182131d26 0x2f5444482e50116 0x2ccc4728a1f100e)) (q (w 0x4c41988997116e 0x133c48c89010a6a 0x126c4b984b90002 0x22e2083c333131a) (w 0x4c61b187f709ae 0x2f5444480c51ac9 0x3c4098879d100e 0xd8c45b873311ca))))) (q (q (q (q (w 0x12e400080350d7a 0xcdc48082ed12e6 0x126c083805b0a6a 0x22aa083c98d099e) (w 0x376a083c1070f3e 0x17742ef834f13a6 0x1944336827d1712 0x3322098c5c50c5a)) (q (w 0x14c24dc41b0ce6 0x171455c8ca30572 0x129619a88aa8573 0x3d1c68844ad8d8e) (w 0x12ee1d088b90a92 0x1abc25c84d91692 0x135e4808001006a 0xd4c6848b0d0fbd))) (q (q (w 0x216c28086ed024e 0x135c3f28a9b0a0a 0x77408988890482 0x102c31988c9039e) (w 0x1429b86d10b12 0x239419a86af0d7a 0xd425c8901116e 0x1a9406144db8002)) (q (w 0x9043ef81811946 0x49c1e881131a12 0x31f428089df1192 0x141419a81070d7a) (w 0x2f5444481e30fca 0x14cc4b98a1f100e 0x12e448088b711ca 0x26340008035095a)))) (q (q (q (w 0x4c468840c39156 0x9043ef82f91672 0x78c48c81131a12 0x1d52098c3350d86) (w 0x1abc60e80051652 0x1f7c1a98b0c89bb 0x1c84624801d070e 0x163c4cf8e1d0f1a)) (q (w 0x1c9c1a9835a89eb 0x1dcc3ef801d03da 0xc0427a84370b02 0x9042c3899f000a) (w 0x49c09843018226 0x39ac34a89a50652 0x24bc4c686bd0dda 0x2c34181819e8263))) (q (q (w 0xc040c2813106a6 0x64446481130482 0x307444481e30186 0x201c42d874517aa) (w 0x2a6c3dd87a50a0a 0x133c3f787e5143e 0xcd4083892f0d5e 0x240445b88e512e6)) (q (w 0x136c00080350972 0x263425688ab0a66 0x17743368b2a8187 0x10ac2e28d110d86) (w 0x136426b89970742 0x25cc48080c31666 0x12e445583350a66 0x263400080350d5e)))))) (q (q (q (q (q (w 0x1abc48340c3895a 0x2a6c098c001006a 0xd435789cd0f2e 0x30c02d898d0002) (w 0x6461e48d2c830b 0x1fbc04c83730f09 0x80459982c7059a 0x26617686af0bf2)) (q (w 0x21044ef86d119d5 0x12e435e80050a0a 0xb3600080350d5e 0x13641d084bb052d) (w 0x10ac70e82cd0fca 0x79c1cb86af086e 0xf5411d8099132e 0x25cc002818505da))) (q (q (w 0x24bc061805b1202 0x401a84b9020e 0x79e4cf898d0d7a 0x79c62d80090321) (w 0x2644cb85c51a22 0x144b983d50476 0xd435e84cf133e 0x41c49784b90002)) (q (w 0x614061805b05da 0x36e20c8c98d1202 0x19b40ef81ef0536 0x1b0443a871711ca) (w 0x14cc4c685c51a22 0x277c75984d883cf 0x1e5c3f983d11536 0x19cc72e88fd195a)))) (q (q (q (w 0x14360871706c6 0xd435784b9133e 0x265c100853305da 0x594480819103ce) (w 0x4455818501e2 0x41c49784cf131a 0x7be66d80c300b6 0x1e743f9812708c5)) (q (w 0xd8c47288fd0052 0xd435386a510ea 0xfbc07f80f705da 0x79c4cb82010a66) (w 0x3c40b289010322 0x263400088ab030a 0x16c083892f099e 0x37c47240298186))) (q (q (w 0x1443a86330bc6 0x401a86af0d7a 0x16c0c280fd01e2 0x14cc4c689010186) (w 0x10dc70e88ab0322 0x26344cf800503de 0x1bdc65140358052 0x8ec50580410456)) (q (w 0x12e40028029006a 0xbb4083892f131a 0x30c02d818501fe 0xb1c1b18e5c8053) (w 0xbb44b985f90402 0x2d41e9863e806b 0x368c2ef844f0cda 0x1b041b1830903f2))))) (q (q (q (q (w 0xa426788ab0a56 0x1b8c11c86b705da 0xd44cb8d110b8a 0xd8c1d08b8a8187) (w 0x14ac360866d1a16 0x158468886b71156 0x2a6c01a89970052 0x30c3cc885d0f2e)) (q (w 0x222424c866481bf 0x87c01880cf165e 0x184422784491b46 0xafc1c88db908ae) (w 0xd342fd826f0566 0x20e406f89a5016a 0x344432180c30f2a 0x1b8c01a89970b8a))) (q (q (w 0x8e417f8973099e 0x268400582ae806b 0x19546dc86350b3a 0x2d62e2826f04ee) (w 0x195c65184270e59 0xc62061c5c5069a 0x344405a80c30e2a 0x3af205ac029099e)) (q (w 0xa240ad864d0c92 0x4fc47281d7047e 0x794416816b024e 0x594444823b0e4e) (w 0x1ac03380f101ee 0x1c116806300da 0xbb417f899f000a 0x269416982010bf2)))) (q (q (q (w 0x22e4455852b1a4e 0xd44d380b5132e 0xbfc4b980290472 0x24bc3ff8028806b) (w 0x22aa01ac8ab006a 0x3c1205ac0290ffe 0x1ac12340c38462 0x158c1bb8949097a)) (q (w 0x37e24a800503b6 0xd402d82670051 0x255c019809e806b 0x171454f8ad11d9e) (w 0xd601a88aa813f 0x269c1a985770351 0x29c439189a11192 0x75c238803714b2))) (q (q (w 0x32ac1e682ed0402 0x55402d88e5139e 0x4fc670814f02a6 0x28dc28b88ab066a) (w 0x24bc5c18a7b0d4a 0x149c4cb86b3016a 0x2d6014803507be 0x2d4412a82310935)) (q (w 0x344436086c7142e 0xd429383df016a 0x2b1c45540298052 0x2d60148981006b) (w 0x3a4c56186f51111 0x271c3d989e511ca 0xc244c6878f14fa 0x80454781e90212))))))) (q (q (q (q (q (q (w 0x16c19c82ed0d6a 0x12b4262800b125e 0x88c2328997016a 0xa44c08bd70a5a) (w 0xbe40878320820f 0x20c03b87de821f 0xbb41008cae80ef 0x13c40788a230107)) (q (w 0x17dc2e0857302cb 0xe8424684c30e2e 0x106425089e1134a 0x14b41f183ad194a) (w 0x88c2328997198a 0x2d449780291302 0x27843f38716830b 0xe6c1de841d0956))) (q (q (w 0x14b46628919030a 0x61608380291302 0x388c27b81230671 0x64624282028247) (w 0x23244d087e7134e 0xe6c0918a87088e 0x107420c83e307ba 0x24bc44482d11232)) (q (w 0x26840c88a8283cf 0x7a64d38717093e 0x16c0f7c2ed0c1d 0x336c3538321047f) (w 0x1bf45cb877b1192 0x7a437185730afa 0x88c232899709da 0xed4497888905a2)))) (q (q (q (w 0xef41cd83e30836 0x2f5c05a818503ce 0x14b448c8107198a 0x592123c0291302) (w 0x11cc66d86a50b82 0x331c5cb84b10bee 0x88c23289970dc6 0x106c1da83a1125e)) (q (w 0x79c1de839b07c6 0x41c6628bd7016a 0xa44c0852d1232 0xce20b2c185048e) (w 0x232427881150242 0x127c4d081910986 0xb440b289a70e2e 0x106c1da892f1112))) (q (q (w 0x79c1de839b07c6 0x33145eb80b5030a 0x26042968919020e 0xe720b2c2470052) (w 0xe7c09186a515b6 0x1f7a091c52d17ae 0x17c42798053005e 0x12c459284730d4a)) (q (w 0x48c22381e9198e 0x331448c840d0822 0xb4401489810a5a 0x41c0b280771112) (w 0x22aa017c0b5125e 0x10541f187df010e 0x59401489810a5a 0x22aa017c02f020e))))) (q (q (q (q (w 0xbc1de87df00f6 0xa44c0810702ca 0xa417f8a22805f 0x1b0450c8a6a80ef) (w 0x8dc04187b30d22 0xa44c085f90402 0x76c176802f12e6 0x19b41a489a480f7)) (q (w 0x1b042ef86430c22 0x1ec4cb85c51a22 0x2a3c08a88c903b6 0x88c03b805b1156) (w 0xbc4b980291302 0xd4497407781e2 0x13ac273807700f7 0x1de1d080291302))) (q (q (w 0x2602041c0330729 0x324a043c02900f6 0x2d61b182ed0d7a 0x1c842ac8e1d18f9) (w 0x273418480250206 0x1ecc3dc8a7d145a 0x25cc014899f000a 0xd8c35882ed005e)) (q (w 0x78c041816a8207 0x239408186f51112 0x2d40938133025a 0xf5401489810a62) (w 0xd8c176802f12e6 0x2dc039839c816b 0x2cc68d410382d6 0xf0c01b89a10686)))) (q (q (q (w 0x40c749815506fe 0x77446488e51112 0x2d40e781db03ae 0x16c48c89a71802) (w 0x130c26286a5096e 0x21c455853109e2 0x260403b8c73131a 0x2a444440b58052)) (q (w 0x195424082d505ce 0x20c62d877b0c22 0x177c1e08bb30032 0x1b045cb8d1117b2) (w 0x2d43718d270156 0x13c435284c50986 0xe8411188ab0a62 0x260403b8c73131a))) (q (q (w 0x8e401789730052 0x37642784083810e 0x20c4558531066a 0xa4111898100ee) (w 0x161c53b85ba80ef 0x23241f281db08d6 0x1c5c2b9857d18d2 0x154c0178973092a)) (q (w 0x1dc27684e509d2 0x269416980291302 0x27044e58b848107 0xbf2043c6130d5a) (w 0xd46518011094a 0x9cc1a68cbb1a42 0x177c37c863f04de 0xd62e28d110d8e)))))) (q (q (q (q (q (w 0x212c05ac4a500b5 0x19b42ef4103934a 0xa411185c51a22 0xe2c34886ec820f) (w 0x1e543cc881d10ba 0x2d417683631cba 0x41c03d89970d5a 0x196436086c7172e)) (q (w 0x154c1d0802f12e6 0xa44c0807709d2 0x2694425807a816b 0x183c55288aa80f7) (w 0x1ec4d3857d1192 0xa44c0807705da 0x269a03dc0b5134a 0x20c081898d0156))) (q (q (w 0x1ec02d8a03125e 0xa44c0807709d2 0x1b1c01780b5132e 0xa44c0807709d2) (w 0x13942748223006a 0x1dc22680291302 0x1dc27486c1016a 0x13ba01ac0291302)) (q (w 0x260203bc4c10a46 0x1f7a03dc0291032 0x42408c8ce1190a 0x173c29188ab0982) (w 0x20e0148981006a 0x316c10384550ee1 0x336c3278f470ce6 0x13cc27b86a50986)))) (q (q (q (w 0x203447281e30e2e 0x1ab410083090f1e 0x1ecc37a888905da 0xd8c49785f9085a) (w 0x269c600833500b6 0x26043cf898d0156 0x368c4cb807b0106 0xbc4b980350446)) (q (w 0x226203dc8ab0052 0xd742c78589058a 0x15a463e87ab1432 0x217403d81151192) (w 0x1e543cc8807103a 0x8041b18309085a 0x300419a805b05da 0x2ac2fc89a70d5a))) (q (q (w 0x14455879f125e 0x265c01789731302 0xa411180351b46 0x26044858083131a) (w 0xb6450640298052 0xbe13782311b02 0xe8a01ac48f18b1 0x340203dc00f150e)) (q (w 0x5b205ac80d100a 0xcbc1a341038332 0x2b1c4be41078b8a 0x186c0d94123914e) (w 0xd8c09a812d0f32 0x1c6443582ed0d62 0x1c5c54f854f00b6 0x1b8c32c86bd000a))))) (q (q (q (q (w 0x59601485910472 0x12fc26c802702fd 0x215c28289ed1472 0x85406e402790a2) (w 0x26ac0b2889e81bb 0x37c44aa417f913a 0x387c4de85c10d0a 0x27044f68cdb16fa)) (q (w 0x201416786430cba 0x16f45198959100e 0x1b2423a80290b22 0x12542fa817f046a) (w 0x227c45180050cb2 0x1b0c5eb889b1356 0x222a0c2c89d0b8e 0x1b3c356840b05b6))) (q (q (w 0x340c01482350b22 0x22442e38185114e 0x61644e89ab113e 0x177c33686fb1b59) (w 0x3b3c10a80dd0782 0x61445085c51a22 0x61644e86c70d86 0x6461c382a301e9)) (q (w 0x12c09687bb04fe 0x153c6ac86d910d6 0xbb445486b10052 0x227c0c2805b00fa) (w 0x228c11c80051356 0x4d40e44185913a 0x2b9c21883090616 0x21ac43287a50f32)))) (q (q (q (w 0xa42c8854f06da 0xd8c35882ed0d7a 0x22920ccc33300b6 0x200c2d0810d0af6) (w 0x321c5ff848f06d6 0x240c44682271116 0x20c36780491ab2 0x66444f875f0982)) (q (w 0x227444886b106c6 0x2eb2086c33300b6 0x43447d8d2700fa 0x436199889d0472) (w 0x358c0ec811f002d 0x940798a4e823f 0x374a0ccca591582 0x27b45e681990b0e))) (q (q (w 0x324c3d881270096 0x222c23a894b157a 0x1244468c87023e 0x227c26082ed000a) (w 0x2c7c47541998d76 0x17c444683290c86 0x360c1f58c87024e 0xd84445811f190a)) (q (w 0x130404186bb0332 0x227403e889f0ebe 0x2b92041c05b05da 0x20c44e889f0e2e) (w 0xccc19b810d114e 0x229c04188fb02ca 0xcdc1998239021a 0x89c4f68148821b))))))))) (q (q (q (q (q (q (q (w 0x1b3c2688adf10a2 0x2b1c3ff89748293 0x5960868363030a 0x14343dd822f10fd) (w 0x35642a7822710d6 0x1b8c0b2871706c6 0x4341b18185158e 0x6661138d5882cb)) (q (w 0xa408681650d85 0x16c6d88a9e82cb 0x9bc32880fa8393 0x102c52688bd0efa) (w 0x48c01486cf0b22 0x1b8c086846f0392 0x28241f7875f09f2 0x59402d889d1406))) (q (q (w 0x3ec198810681f7 0x1b8c006810d113a 0x280c50483ef153e 0x3c1207dc16500b6) (w 0x1df418e82310d4e 0xda4453888b0242 0x2b1c0c2817f06a6 0x4340b2805b01f6)) (q (w 0x180434285d281f7 0x2bd470f8b7d03f2 0x336c4e089ed0b82 0x191c3228807100a) (w 0xd5c4ac85bd0c86 0x12542fa888b08ea 0x229c36485911142 0x1c5403e802901ba)))) (q (q (q (w 0x22a444f889b06a6 0x2f5c36186c7030a 0x4340028ac71356 0xeac201407d81f6) (w 0x1a145a685d107e6 0x27144de85f50c02 0x170425f8e1f16fa 0x14144f68ab312ee)) (q (w 0x20246888cdb1382 0x191c3228807100a 0x144ac85bd0c86 0x3762c8849512f2) (w 0x8920b2c37b1451 0x97c1f48d951a22 0x8cc75480750826 0x49c71887db00eb))) (q (q (w 0x22c0ca805b0db2 0x235c210887f02ca 0x3740eb81db03ba 0x259c09180290ebe) (w 0x3014681879f0ffe 0x3ec03e889d12fe 0x1abc013407d821a 0x164422f84b90ac2)) (q (w 0x5240144027831e 0x3ee2a9814881bb 0xd8c086cf210051 0x48e03e85610d5e) (w 0xc7c13182f71e55 0x266c09c87e10426 0x59604581e310e6 0x1f42b086af0219))))) (q (q (q (q (w 0x1f40c7802882ff 0x26bc5868ef2830b 0x2bf446a89ef03be 0x5fc1a98369030a) (w 0xcdc45b812300b6 0x1584371879f0a66 0xa2091c07d0972 0xd8c0ee817f95e2)) (q (w 0xf5c1e38982830b 0xa20e4c6e30cb2 0x204a0ccc50d0332 0x171475c8211067e) (w 0x1c6c1eb81c91306 0x3c437184cf05da 0x158402d83630e66 0x2d120e4c989092a))) (q (q (w 0x1e743cc832b1a56 0x135437687f710ba 0xbb4357868d0d26 0x49c0e485610e66) (w 0x22c0cc81e502d2 0x1ccc07881851102 0x16c17683630e36 0x1abc3718337099e)) (q (w 0x36042b741858ac2 0x33c40fc88bf1102 0x184c2fa89bb0362 0x133c4c481071306) (w 0x2a2c2b086e3066e 0x234c4394107953e 0x8cc13188490426 0xcdc045850d05ca)))) (q (q (q (w 0xac4107419991b2 0xd9c1ac80f10b2a 0x2a645d080e306a6 0x77424b8b4101da) (w 0xfd41d381991102 0xa44c186bb0d9e 0x2a2c0c281070662 0x1abc2b08123130a)) (q (w 0x1f426780050dc6 0x1e7c2998337001a 0x41e2fa8e7e81db 0x48e67d85a700f1) (w 0x25244b185630841 0x4267806300f2 0x11c50f839280f3 0x201c30a864500d2))) (q (q (w 0x2e4c5c88b8f1292 0xe9c2fa849517aa 0x275a034c2d703ba 0x22461b82311c16) (w 0x1a42b1842106f6 0x261426781dd00f2 0x260c1d385f5092a 0x108203cc0010246)) (q (w 0x133c2a9856314ae 0x59468f82b68113 0x1254539811303f2 0x262409189830bea) (w 0x1a0a0b2c0890002 0x2a6425e801f008e 0x76c1bb8b931292 0x220404481650842)))))) (q (q (q (q (q (w 0x1acc2fa83a700f2 0x133c11c81231306 0x1e60008989092a 0x1adc07e836119ad) (w 0xe3466a8b588113 0x16fc40887bb0f4a 0x59602581f68247 0x1e642188b59061a)) (q (w 0x1adc17686bb0f4a 0x67c04e88d2830b 0x1ff20ccc1e502d2 0x3c408882430082) (w 0x1fbc4088a050332 0x3cac1ba8183030a 0x261412f826103f2 0x446c808b0d6e))) (q (q (w 0x6d479580ca8083 0x27471881990306 0x8cc12787fd0222 0x23640ca80410462) (w 0x22c0f2812303ae 0x262424a802b1102 0x16c17680890842 0x343cf8a8b00f2)) (q (w 0xcdc6818029000a 0x133c076819b0002 0x204469404180fa 0x1ff2040c08b02d2) (w 0x204088815100ea 0x220403ac1950116 0x73c0eb81dd11b2 0x1d2040c3371a06)))) (q (q (q (w 0x23640ef83371a06 0x3dc3f8820c80eb 0x1d4c15d81630006 0x271c53e8a1f0ed2) (w 0x1ec43d98c6b0b16 0x1d444084611462 0x1aec4c489850472 0xbb404484210d6e)) (q (w 0x1e7c545807900b6 0x340c0148005001a 0x3b40cd8001066e 0x1042af8553099e) (w 0xd7c1b8400380fa 0xc0248b1d06aa 0x154c2af85550102 0xbb404484210082))) (q (q (w 0x262424a807900b6 0x340c4c28a8b0052 0x1e7c076819b0002 0x1f42678005066e) (w 0x38e44834003801a 0x218c1b18a1f180e 0x12e4002854f1e42 0x1362020c5610d5e)) (q (w 0x1e6451c83090b9a 0x184c32f885d10ae 0x118a03ac3630d5e 0x217442887a50a0a) (w 0x206020802880f3 0x22a444f8089831a 0x1f42678003023a 0x222c1b4810c8117))))) (q (q (q (q (w 0x22a435785610116 0x133c001811d113e 0xd4c06e400380fa 0x175c0fc832315f6) (w 0xfd450282e88117 0x3c4045861f0052 0x1a6c34686930d2e 0x206c51684d91a3a)) (q (w 0x215c42d87a51472 0xccc27c800510ba 0x22841d386b31146 0x1eb444d84cf013e) (w 0xc133807d0ac2 0x320c0ee83f08117 0x223c0a2823310da 0x2d5c4d7880307d6))) (q (q (w 0x240c44683531116 0x1aec36783f509a2 0xccc2b0808b0052 0x1eb404f88a10d66) (w 0x1f40018267099e 0x11c38e8c808117 0x2a6425e8595003e 0xddc5c980e31292)) (q (w 0x223c1f0888b08ea 0x13e400283f5111a 0x17d424a83a70d66 0xa4034886d0d76) (w 0x22c4548d03114e 0x133c04f88a10666 0x1f445187ad1136 0x2b8a00fc00304ce)))) (q (q (q (w 0x18c1f0888d07d6 0x2aec44585870b32 0x7c3498377017e 0x228c006806910da) (w 0x125401483a70d66 0x22a468188a70bea 0x27c45083330116 0x1eb444d807d099e)) (q (w 0x2ac200fc00304ce 0x1c140fc86111386 0x1a7c2e08af50c86 0xfac1198e190be2) (w 0x158c445837b07c2 0x12542fa801f0aa6 0x22c4548d03114e 0x1eb444d809f1142))) (q (q (w 0x1f4267833304ce 0x144642401f8006 0x96c37f825d0d7e 0x93c1be82b3044a) (w 0x190c6c286110e0a 0x17c434f86a50b82 0x241f582331c32 0x2c7c21840518b8e)) (q (w 0x146c2c381270e22 0xbc04940698a2e 0x179415980690d7e 0xbe11886a500b6) (w 0xe24045c5af0e21 0x1f4c3e487bb13da 0x17c4049c3d107fa 0xbe11883ef005e))))))) (q (q (q (q (q (q (w 0x1b5c2698d190f65 0x197453182ab070e 0xa8435d802f0c8a 0x1c141a9824f0052) (w 0x1adc002869f0dfe 0x15542af855300b6 0x17ba017c611092a 0xd4c12782310126)) (q (w 0x2e540268c2e8127 0x10c45ac8209097a 0x61468c8ab31072 0x218c43288670f4a) (w 0x1b345ae8c7110d6 0x1435d80930e0a 0xe9c2a9800d0472 0x24a04fc5f5092a))) (q (q (w 0xba049ccdb0c86 0x614435402f8b82 0x172c5ae8c71017f 0x190c382809f0d9a) (w 0x1aec0178cdb0126 0x13e430886170052 0x17d402885c71146 0x158c44583a7092a)) (q (w 0x1adc2a985611152 0x3400f807d00b6 0x27b4638402f8006 0x361433086911066) (w 0x1e94026843080a3 0x17445ce882107b2 0x336c3c185c10f86 0x1402886430c8a)))) (q (q (q (w 0xe9c01785f5092a 0x7c02d86b709f2 0xa42aa855f1146 0x1a2017c00300fa) (w 0x384c352804d8c86 0xdd41be82311456 0x2292034c3df049e 0x11c422481a70a96)) (q (w 0x145c6c68ddf0076 0x1a7c3528705146e 0xf7c29380690596 0x133c32c802f1136) (w 0x222c014801f00b6 0x1f42b088a90ac6 0x171c001800d0aa6 0xd4c5938482805f))) (q (q (w 0x30c5ff8f07114a 0x36d4318862f0462 0xc00680290e2a 0x7e40e787228077) (w 0x50c0c08b630386 0x21bc5938803114a 0xaf415f8655111a 0x93c02482310566)) (q (w 0x2b3c2e2800d06a6 0xb7c5ae80be80d3 0x2d8c38281f90d9a 0x24e2e286bb0c6a) (w 0x2c9c4468b111639 0x8c424a8093114a 0x13e440f86571136 0x1adc0348643114e))))) (q (q (q (q (w 0x22c027406985da 0x271c3d287b110d6 0x1e3455c822716b2 0x190c034845b07ca) (w 0x229c01788a11a22 0x22a444580290076 0x15842b1855f0aaa 0x16c001807d000a)) (q (w 0xbe2a988a3003e 0x21743d281650861 0x1aec6ac804909a2 0xc9a027c3630d6e) (w 0x1a6176832902ca 0x1eec3d2838903ae 0x184c68288a08117 0x13c01440938c22))) (q (q (w 0xc27c83630e66 0xbc00f805b00fa 0x1b7417d8d20809f 0xc340978044813f) (w 0x1e640c284310612 0x1adc17680050f4a 0x21ac3c084d8808b 0xa8432180450fde)) (q (w 0x27c305827d0bda 0xe8461980d70992 0x18d45b18d0b03f2 0x7c02d86b709f2) (w 0x171401788a300fa 0xa44898003159e 0x30e006804f1152 0x39c2c385991589)))) (q (q (q (w 0x21ac04b871101d6 0x19543218045114a 0x17b415082bd057e 0x132404f860b04fa) (w 0x7e410b880301ae 0x228c02d84f900fa 0x244c0018acf0b8a 0x2d4206bc00d0052)) (q (w 0x13241e4809f0c16 0x17b204fc9130016 0x376305827d14aa 0x13643498d1318e1) (w 0x1e743d28a1f10d6 0x9dc551822716b2 0x27c401803301ba 0x30c06b8da30742))) (q (q (w 0x171456789130052 0x1adc0068003099e 0xbc00f805b00fa 0x17c204fc04f1152) (w 0x1361ef8527009a 0x222c23a8a910b7d 0x287c0348d1c8187 0x1f4c3e581d70f4a)) (q (w 0x35e24a8b951726 0x9c4182808b1021 0x22e1d382b70b6a 0x2d6409382271905) (w 0x11c21d40dd8862 0x2ccc05c8209127e 0x287c4e089110f9e 0x165406e879d0f42)))))) (q (q (q (q (q (w 0x35c1e8808b0b0e 0x13e41d385f5092a 0x380c3b0408b8d76 0x128411881470186) (w 0x146c0058009090a 0x22bc64f841b009a 0xb2c293808f0d4a 0x21b4045889b07be)) (q (w 0x27c45080290056 0x3403e84cf0cb2 0xbc451801f00b6 0x136001804f1152) (w 0x128c5168bd510d9 0x94c5ac87570f46 0x16c5ff864f044e 0x226c681802f003e))) (q (q (w 0x22a402688a71542 0xea017c003009e 0x3b0c6d3403b9c06 0xbc01d888b08ea) (w 0x16c03e86b705da 0x229c02788a9003e 0xc3ff8029009a 0x7e0a087e08007)) (q (w 0x171414f834d0571 0x324192402f8d82 0x10fa01dc0050652 0x1a4436a86470c8a) (w 0x145be8711138a 0x1ecc4e087b113da 0x405588d6809b 0x1f646f805a809f)))) (q (q (q (w 0x99416282890c45 0x11a43c68a11104e 0x26cc38685390886 0x298c30084908117) (w 0x1b543238645050a 0x1c3c38886850d22 0x23e35d8005138a 0x134460a808b0c4d)) (q (w 0x1b3c077885d10d6 0xd8c17680050d76 0x14ec397408b8d62 0x27e23487931422) (w 0x32f205cc08b0051 0x3642d9401f803e 0x1a2c3698b690652 0xe62061c2ed000a))) (q (q (w 0x1dc6928109014a 0x2c52064c4c118e6 0x1e3c34885c113da 0xe840788607195e) (w 0xbb435d839f09e2 0xb422c40d78402 0x1bec259800f0066 0x354c05b83e502d6)) (q (w 0xb600f851d0222 0x2e0c1fd808d0799 0x4ec65e40d98006 0x18e43ae401f803e) (w 0x26206ec0c701aa 0x1411683d50476 0x158425c86bd05da 0x1a940aa851a8133))))) (q (q (q (q (w 0x14ac53d83df0f4e 0x3b617e8d2081d7 0x193c62d82071921 0x932086c00319b6) (w 0x127c1ee8d9b02fa 0x14c2f941238c9e 0x54609f8c1a828f 0x1f841f581471909)) (q (w 0x13e44698d0f02e2 0x3f607e822c828f 0x1f5c234828710b1 0xe9c12b840f0296) (w 0x12542fd85610c26 0x15840138b3e8297 0x15a443d8aee804f 0x59644f84c10aa6))) (q (q (w 0x356a0b8c5a308d5 0x16ec4528c13024e 0x13042a985730af2 0x6b469281f082fb) (w 0x22442cc817d00ee 0xada0bec88d0982 0x380c1f285170b0e 0x224c2fd84950aa6)) (q (w 0x3c2ce41818006 0x640728398832b 0x31cc17082ad142a 0xc5d684c100ee) (w 0xce45a440e58b8a 0xc32c86e305fe 0x27b42a780288333 0x37f40e1c833036b)))) (q (q (q (w 0xb4c44f889b0bf6 0x344432180031126 0x766296823c8393 0x222c23a83690539) (w 0xfbc0ec889d0112 0x171c0cc805b0392 0xc44986e3001a 0x1040df4089913e)) (q (w 0x66637180290e2e 0x6620dfc4c31519 0xec20ccc659031a 0x228c445847506d2) (w 0x224c45081990393 0x119a0ccc0050006 0x272c309890f03ea 0x12540e18eac83b3))) (q (q (w 0x184c0cc889b0387 0x224c04488a10bee 0x6ca044c89f0006 0x1af41a980290b22) (w 0x1afc18e41998d5a 0x1cf435386a509e6 0x128c0598cdb155a 0xd042bd88a50c9e)) (q (w 0x11d40018121137e 0x79e0ee886d1622 0x7a62b084b91591 0x22c1a981e700b5) (w 0x227401485910366 0x1b8c1f785f903d2 0x229c35e80031126 0xd9c6ad0b8e)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,169),(2,67),(3,279805883643336828413030989832),(6,163),(7,119860593524869),(9,563017030878797872),(10,119860593524871),(11,80273342496881),(12,1031444175731146949),(13,981897982155915292),(15,72543740504142205408190596),(16,64682217331339672074756137),(17,8855468603954093998280),(19,4686036006804833099861),(20,126),(21,7584055313),(22,1575594755011227284398082583496827395898062078213289590930),(23,8855468598455998726312),(26,564565947767651439914572292244),(29,93696104929140909002637316),(32,572025877991956508),(34,8782597827190859222762443828920338),(36,69823015329823),(38,794795892896140490001426923588),(39,76472970706735201910448158),(40,2576153255909089526320508936257604),(42,8412431456273702166628),(43,47834460454943),(45,1474612),(46,594283460513596707646261690527),(47,9445818464106538729657),(48,4624941558950696396677753244131381),(50,1630375),(52,93696104839091457248968725),(58,2535581006643366720500339243917362),(59,120960709206212),(60,943336607208307166850744205316),(61,65894427121817113412665477),(62,14496768052),(64,68725315903516),(65,1139509671972708436),(66,61151140996055200249412649841441931312),(67,126035128889807458127282244),(68,117657945743473),(69,9297731039029283430441),(71,4259943287716678599706449633954644470067077168),(72,9297848144166682435708),(73,738673910162006125),(75,1139534965237276850),(76,309517050082199019188964991017),(77,64682217331344071128170537),(79,4605269959903074647624126627099505832166277164),(80,68914638489795267929342052),(82,972895731106128007),(83,95043005503163956606282827004571210363482991749046278),(84,4219246330294658315468693994274948),(85,9335079439123485098071),(86,132506520559789),(90,5839126559),(91,65287897924442826694860933),(92,1134975833090727977),(93,8523538463),(94,13577880060688477847593),(95,115759333088451766459334686),(96,1878070867628875802),(97,6287856499320219078100818484961284),(98,170434436710450),(99,594274089346039146732810502280),(100,8117540288163510239385),(102,62871706672328035255042184),(107,299484376366985281723852094406536898977833),(108,1080982121559392409),(109,9224389968032534266011),(110,326709125979819883587411568427023536849032),(111,2292174759936765193653670946086941),(112,89464237222577361335427080),(113,4686022498754260336672),(114,8449599695888791650390),(116,311735206190136958869126669605837936541830),(117,7933023300132053254297),(118,9224403476630648291474),(119,15975411856364202795049),(122,1072088114281993258080122814504),(124,9482761462708236943513),(125,68312462841133007930622002),(126,3726625148993387438109),(129,4868313150589863562559089147953284),(131,8458230325794783802359280155926601),(133,1080963426908545158),(134,4888620328667699930516412272156820),(135,959370086870974611),(142,139102583947416),(143,76472528052456166236668017),(145,41875570492504370900940869397017591961),(146,64078898313332905663430709),(149,1000371311075851369116980650060),(152,186922815889428),(163,39881667621888228807980734957646544926),(164,68308994844235001867239474),(165,37783101304554911611559977),(166,69827377725471),(168,7969961827575153287321),(171,11602063208965356476732562413478714067639486119944),(172,72543998754054539478106258),(173,26390829465622),(175,31060366569418350764793522552670707133934278819870),(176,227057674985559),(177,93702007941310784285073438),(178,7859128210504096129110),(184,968391031766171807),(189,572025877991596049),(190,344403642703402448115645690073780226490400),(191,563013731270230048),(192,2821345113119999061245756108785677049579249700),(194,130870905833634631143161886),(195,66196437058138960729112723),(196,4612235513110284541984),(197,1135028616360984731),(199,572025877991956553),(200,71950955905405557070930847313135206439),(201,8338928238645588050088),(202,42041480598111992749618204686033518760),(203,8412719720189254008932),(204,851249056298344535),(205,138552828133500),(206,8892303538158994432133),(210,9298127371192272715900),(214,999920077985456290),(215,76473007717341681539252392),(216,563012082606874653),(217,3245561908139274443509093120942113),(218,27716984919),(220,69219342087664266842112168),(222,72846599206897212504547496),(223,986407079945412756),(224,1139542661348065367),(225,37783101313563760267960361),(228,47153715338181028124049449),(229,72543482236206677406965872),(232,13577312605486161723433),(233,623994626362140554120622637231),(234,1585318750780121105),(236,8458299659200478544801664596746300),(243,41875570492504370642614383774251810849),(244,37782916828106975395618889),(245,900806795416297544),(246,8117414155484079988869),(247,508962286787174429),(249,4686035992507557683232),(254,21104029996759812782912649839069642793),(257,68724845838365),(259,8338892204900095426697),(261,38387564205347329960124464),(268,125909249663140),(271,810742502202318980),(272,67405731997284298554245260),(278,3726625148993387438100),(285,14647097636781151133702),(287,810710062111989789),(288,6789117975588439728263),(295,1139514621251829917),(296,138550613057660),(300,116558702551133),(307,14429888665),(308,1000291219223707491427437420585),(309,13490364569),(310,307041168527758110209454997532),(314,968354193227153521),(316,1441220607819030569),(317,563014828164382742),(318,102266259734690),(321,64683361083524783847161888),(324,3726512548007385628713),(325,414371301919367185),(326,4624934147631033090224635966980196),(329,8338892204900095426694),(332,38387674840760930791587860),(334,2535581005131692905615643214422048),(338,2810220601481530383881798546517819747861938212),(340,120410952949913),(341,522450545680973844),(342,8338901217047823581319),(346,594283460882599157408984367272),(348,77682302485350233054691496),(349,93702007941310781935829010),(355,93394131719678423422541860),(362,4169450589554852831249),(367,1720513057505927286),(369,9445872508950126370961),(372,51509978423468004342075216353135443998),(375,454896001514602537),(376,564566250035468340984839217169),(382,102266662445202),(387,521332194284571682528455552468290908790812),(391,58488607943027663575915646345426616351),(393,102266997989525),(397,12101681167631802507332),(402,20804059158),(406,4353940563682241404969),(413,462801633332154305006859991990615723548678),(414,8412431454075081490532),(416,66196547783641049131622548),(423,1017931177758515355),(424,4645196746264788882262427422859305),(434,1441176622521909277),(437,8191327264454925869188),(439,140751918243993),(440,2576145827664243249198766473297964),(441,1950123513193291817),(443,4169419070955470790685),(444,14906410421714944262173),(448,8412616086263217971285),(449,4624934147631033090224635966972004),(450,6510967955209756524897492586446884),(453,107598124629397786098835497),(460,887298196832829572),(462,950348591616016516),(468,287227781813469854648137752581),(470,972891882211385479),(472,309519165886913825475666452512),(473,4340834319330090995700118024011824),(475,132506520756425),(476,1080995316235862216),(484,954875284611965060),(485,1026932878649892996),(486,118210990473352),(487,8191151593832687255694),(492,1468220762757849094),(493,4612194980716457140297),(499,66498890031621679220834417),(502,7933059328929072095345),(506,572024230804946975),(507,3837346145831485734929),(508,257513593576562975357236584465),(509,72543482182154686792147088),(511,126034501659974905484714052),(515,7674552683927042113669),(517,563017031416004637),(527,125907571695751),(528,1139528367697264668),(529,4381498177065304712005090233475088),(530,15053020595190753755202),(532,923326993851793540),(536,170432825565206),(537,986377388634980484),(538,990909029970157716),(540,76473413554702557270376535),(542,175928236548144),(544,3969690555134157295794631275832246199942234148),(549,6198817647330079342621),(552,69824357466143),(555,15369609357),(558,48664909271960694204629001),(562,125908377215140),(565,122060220833990),(566,1022435877098954902),(570,10470228001),(573,209465488941143),(579,9335047913376740253780),(580,130855373947015),(581,1396180759228047401),(582,131956563624134),(590,326710787149711423642776758645378847408198),(602,14967029918),(614,981902380739747986),(622,4237620758465098473316531221354265304933670944),(624,27112800355),(638,1080967826297438376),(641,1945623765749301301),(642,3383639),(644,1585329197550215200),(649,1139532216055480348),(673,567042734651289897722386210948),(675,6789122479188201340937),(676,132506520756420),(679,210015244755031),(684,1585309404931293213),(685,12544348975607361216585),(686,1387164214124494893),(691,175925014896672),(696,2515281262251981731506388558430236),(706,76170370375519958413639833),(709,14610393321811133169730),(710,1585317102317994015),(718,5132016674573996467982646822371460),(729,262463237744544753136515039236),(737,138554573168781),(755,7969930299079092543621),(756,2353026940507877404979661744947236),(757,8892362087703735025869),(768,279807395833728110513388732462),(771,11363649242107862130708),(775,4169419053361137000477),(782,8855193846989065691166),(786,522479682739085332),(790,1085493419445756077),(792,77380587593326032367927453),(793,2535593389368047301308287321112604),(805,92368641335345),(811,131957436039342),(815,1711436585126035509),(817,16040583354),(839,210015244501043),(846,1000371008844342418965220769836),(849,1080989268317118505),(866,1153040262131318836),(868,77682819043730490698145949),(869,37178453918299661143810121),(876,69824827269142),(880,9298190457325143670962),(882,107599010185720359486521405),(885,972895730300821651),(887,1711436585126035516),(888,309521885896220996390659399721),(889,210015244656719),(890,175925887311889),(904,210015244632158),(905,572017632124207136),(908,572025878461734934),(911,51683221012512),(913,4279914870218672078880),(915,1823994134176776196),(917,17181614233),(921,4612100396326377136148),(923,67103463518288104782012558),(924,4169450606598088523824),(927,3318025),(928,3350793),(932,5132016674573996467982646822371475),(934,14352044320389790793794),(937,3252503),(939,1139543212849496240),(940,3350807),(942,8707894651362471190696),(943,14563328084),(946,15680241424941248225288),(947,131952670801969),(949,122406432757876082136391684),(950,8707894651362471116941),(956,10470162465),(959,3547433),(965,1842030525603495980),(966,14942340130748496445506),(968,972895731307806868),(969,4132570614954423861292),(972,3547445),(973,2924855),(978,3547447),(980,126035018231867610875183154),(981,3726481021160592318493),(983,756685010740740136),(989,3547457),(991,1387164214594281513),(994,3252551),(999,3481929),(1000,3514697),(1004,14610298737421724516418),(1006,1134987379439861884),(1008,131951194325124),(1009,8117288054694178029629),(1011,1139531116745236676),(1012,8855396506223854534768),(1016,12544240880419607224340),(1018,572025877991956550),(1019,1878069769795043388),(1025,83572682702980),(1034,2109620690476213338361293927948305),(1038,3481957),(1047,107598382910851808959569961),(1052,3481969),(1057,9335034403677772824780),(1058,1657456611449176112),(1059,68915560935102388437680265),(1061,563012082606710825),(1062,170430141186079),(1065,77380587593326032837787810),(1066,76472417308913291784069273),(1071,126038892039111492982579236),(1082,6174728223),(1099,972891332455571592),(1106,119860593524888),(1111,68916741666347340694462600),(1126,968358042658701342),(1129,689133764974657566),(1135,14496997529),(1139,14295670937),(1140,37783101313557161385992224),(1141,210015244632095),(1145,65289853518005418479820852),(1147,1878069770868924493),(1153,68727664967709),(1156,69826370732063),(1158,7047444454062500708488),(1160,126034354072506568654004260),(1166,54504960172517318662278337321499131945),(1167,4624934140076169162931527503552660),(1177,7859249834636835233937),(1188,31435465871218028027576328),(1189,21475328029),(1190,8458230325794783761826883509592132),(1192,131957436039341),(1200,210015244697691),(1201,1139511872942481555),(1202,15053052129185043718210),(1213,981901280825409620),(1219,55617266225352479594938429),(1224,1026940575633997924),(1229,55616491376532992417734791),(1236,7785431311701242953865),(1237,14430150840),(1240,1720444885033467998),(1244,15053020596840490975298),(1246,210015244501075),(1248,3416421),(1250,210015244501051),(1251,3383607),(1252,210015244754975),(1253,3416445),(1255,14966956190),(1258,633901773896662856317873365173),(1260,227057674731542),(1261,69822545387549),(1262,8117526769666905841817),(1265,626470203286797579894965649436),(1266,170430141210655),(1269,72845455265533977341075592),(1270,3383679),(1271,1135017067729715261),(1273,56826191963905616159858828),(1274,7822108621017824526366),(1276,562996688168853533),(1280,62870046294220767264604295),(1282,1585336893997441097),(1283,119307279958088),(1291,125908511432872),(1293,2548021),(1294,1157557611426259140),(1295,3416405),(1296,15532667456958207696913),(1299,69827377405983),(1302,3514721),(1304,7584071697),(1310,3969701444668399836492560084647791767146840092),(1311,9335025395928628043977),(1314,5132043909859360581162755589120148),(1315,38387564232378274579873840),(1317,57429843203460139597349006),(1318,689132662241525788),(1320,77682818994189793674821800),(1321,7969952819276588228756),(1324,522446697188851741),(1325,9445872508950931882172),(1327,8855126288044705611828),(1329,262470492037476332793191841836),(1331,21475229727),(1332,132506520838351),(1334,9445872513898734067869),(1336,562979093835186208),(1337,9334881263145278742681),(1338,6198831172421740118044),(1340,508967235931676704),(1341,124259243991208),(1342,3416373),(1343,9445872508949925167261),(1346,124258102870167),(1349,119307279974472),(1353,7969961829224622055559),(1357,3514709),(1361,131956563361958),(1364,9335052421375286984858),(1368,107598235323386772274618404),(1369,3449161),(1372,15369552038),(1374,571990141380640800),(1375,29962043701683733706937544618091575413189802213417),(1376,4279914870218672046100),(1377,65289410566464070132859025),(1382,1441214007192395808),(1385,7969952822022145908869),(1386,7969822190145161560073),(1388,8117540287059971874949),(1389,15167725703),(1390,846777897163235461),(1392,116560648372276),(1395,3449175),(1396,66196547657539709675143308),(1397,1585310504442920991),(1398,101716705206406),(1401,131957436039359),(1403,31435797822528365793714184),(1404,116561655931021),(1405,1022418282630906004),(1406,900801843922632732),(1407,1139528367697362984),(1409,1031448573777617060),(1410,1017933926738911410),(1412,8707894651365021622478),(1413,567042432309113992829350510724),(1416,10604445729),(1419,14967029965),(1420,58488567378208455645353970348891406368),(1422,572017631184551967),(1424,572024229193990182),(1425,1139536064413335652),(1428,1585313803246575648),(1430,7932901679850289528979),(1432,1139514621721690274),(1433,12544240884268099321929),(1434,1080950779504418839),(1435,3449129),(1436,68915560935102388437680260),(1437,89464348029142593159110694),(1438,65288783476248604302254213),(1441,131951059410985),(1442,1387172460931489828),(1444,16913399992),(1445,940937195820136431177092005973),(1446,1540300897388216390),(1447,1031448572972007557),(1450,89464680070535919931039782),(1451,968373436358566035),(1452,170432825565222),(1453,170432825540646),(1455,1139536614974398665),(1456,8855464086055177527368),(1457,1139536614974398628),(1461,1080961229026295973),(1462,8191138083033805144206),(1469,125355601207437),(1470,210015244730462),(1473,14430052536),(1476,851279847053607069),(1480,34156139369258139599110176),(1481,34155881060794063376662560),(1483,141295700902000),(1485,35061985075642132422959124),(1487,10920981453922841731110),(1488,572022029969694752),(1494,14564368470),(1495,109960827379793),(1497,1139536614974136484),(1502,3481897),(1503,1531287651087982660),(1506,38387674840774673277624340),(1509,846776247694557221),(1515,14295834808),(1523,117659019239464),(1526,4868288396625371420215267113943176),(1528,50582903980064),(1534,4259921471595861738615137882067529445834866732),(1535,132505581248678),(1536,14295695513),(1538,13490389145),(1543,122060220833993),(1544,4686035962269914054678),(1545,194072325898262),(1550,1711436585662906427),(1553,13134604256868827963428),(1554,1139542110049312935),(1561,108312969494662),(1562,175930249535520),(1565,1720444884832141391),(1568,1085485721589112977),(1572,1819512527466668073),(1573,31435539658194322865782792),(1576,12544308438262912557124),(1577,76473265944715673285705885),(1580,68916741670855888258367620),(1581,8818561598410118725766),(1582,1153060606586691772),(1584,138549069316191),(1587,8412697195593711812805),(1588,564566552341255224669725327508),(1590,121501403971616),(1597,1585335794620080160),(1601,999917328065151126),(1602,972895731106103431),(1603,972895731106177159),(1607,4624854909797813294788254985568404),(1609,531457744734257174),(1613,7969961829225025052831),(1615,68916741666347340694356100),(1617,124258102870150),(1621,972891882211819653),(1622,68916741666351189388239046),(1630,8191327264454925795460),(1633,16913400024),(1634,17181614281),(1635,139104395894985),(1637,106397573658617517695336480),(1645,1949922),(1656,508966138500841489),(1657,7969822189595405721735),(1658,7969822190145161560199),(1665,16980517048),(1668,55616491367525793297211525),(1669,15839568068),(1670,415998331756530938785947517062),(1671,65289927187903518518485139),(1672,1949925),(1676,126035018231857714398117941),(1678,12544240884268099248148),(1679,14362591327),(1680,137454323122354),(1682,990910679573217413),(1683,16980517080),(1688,17181515929),(1695,1153054011597119655),(1704,131954817769489),(1707,17181352089),(1708,69827377405990),(1709,972895731106570390),(1710,846776247694598292),(1712,1139528917520588948),(1715,972894631594926228),(1717,21475172369),(1722,98967322140813),(1727,17181630665),(1729,972895731106242695),(1733,17248944253),(1735,13577312602188096593959),(1738,131957436039345),(1739,9335025395928627650713),(1741,132505044328614),(1745,15369535652),(1751,13577312605488242360361),(1756,8707894651362471149736),(1758,9335137994716076212392),(1760,10604380193),(1761,20804706326),(1767,163285999960102),(1768,72241361421226820662214808),(1774,1139536614974202029),(1781,1022438075987951764),(1786,1157541660789178452),(1787,131955958874196),(1788,38387564232378274579816496),(1789,19948973304261589440970756),(1790,13577312605488242303024),(1792,210015244632151),(1793,1139532215585317016),(1794,12101532534548770398276),(1798,1076474121133744278),(1818,549711271242537766876087525511),(1819,95668787273879),(1821,69824827228191),(1823,4381493223491685054086858595696774),(1826,7933036810931807658129),(1827,1472713363241877508),(1832,1585336893997506640),(1833,12987079847172782088265),(1837,175934544945193),(1848,32038674249289998237229062),(1850,20805115926),(1858,17614319690372888063741565640026431525),(1861,14020088513050675290157),(1866,1711436585663037499),(1870,1720444884563509307),(1876,59847953106111429574983815),(1878,13577312604388730732585),(1879,1135026966690889852),(1880,981897982156013608),(1884,623994323798635252136325742724),(1886,1819512527668027438),(1890,42041906563379013144303608042341171345),(1892,725166961448943632),(1893,725163654659670032),(1908,107603142224867673034735652),(1923,1153060608063275196),(1924,1153060607593504956),(1930,16175087791),(1936,4686036008453496561724),(1937,119308286492712),(1956,572008833749401632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1511459 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200c0878b7b13e5 0xce40ce83ad0332 0x171c0018bd70a5a 0x20444e410f8956) (w 0x21b40d9889b021e 0x76c23a8b1103ba 0xda40bf4199914e 0x222a0cec5610102)) (q (w 0x240c436888d021e 0xa4367817b0176 0x1ab400188931136 0x28b458c410f913a) (w 0x11ec0c488691d2a 0x1b3c2a7859103e6 0x43c01486ad000a 0x224c4518199033a))) (q (q (w 0x43e35688a70006 0x2ec43681e11119 0x240c445418982f6 0xa40c4c6cf0312) (w 0xc449810f0333 0x43e3568089113e 0x66600181991125 0xd4c0ba8121191d)) (q (w 0xe2460882eb113a 0x2c44099884d0c66 0x164435e8005111a 0x1eec36789031116) (w 0x5d62a7886b0f4a 0x1b3c1c486e701c5 0x2bb433e419d8b22 0xeb4452864f1b36)))) (q (q (q (w 0x2f5c29684ab14a6 0x6ce09081e70682 0xf2c452809d15d1 0x37ac25184ab0952) (w 0xb742a98cdb0cfa 0xd4c5c48f210ca2 0x34090819d0366 0x5ec43688a70d7a)) (q (w 0x1eec36789031116 0x16c0ba854f10d6 0x66437188930116 0x227204ec0030c22) (w 0x240c04e81758082 0x1ab408780290d9e 0x276044889f0b8e 0x22341a085eb1149))) (q (q (w 0x224c09081890176 0x240c4458b890c9e 0x3400180290d9e 0x240c0ba8d110ca2) (w 0x2d32087c0290d9e 0x2c841138ab907a2 0x2b9c08786890d0e 0x1644045886500b6)) (q (w 0x228401486cf0a9e 0x227c04488a7013a 0x22637180031126 0x1ac404ec8e700b5) (w 0x362c361410f8112 0x78c5004175866a 0x2be443f88d70313 0xa4685817b0176))))) (q (q (q (q (w 0x316c0ba866d0ce6 0x25dc2e28d110d86 0xcd4602810f1246 0xc35786b100b6) (w 0x19d406a410f8112 0x316c29986c1011a 0x5d600185c51a22 0x106c01483d10fe9)) (q (w 0x25dc1c08533011a 0x2240c481e302ea 0x28605087e08333 0x67c01f844d0315) (w 0x2c427e8b6b0352 0x44403f840701aa 0xfe0c481e30142 0xda410184950539))) (q (q (w 0xb4c01f88c103b6 0x1b8c49389771326 0x31c148875c807f 0x14cc04688df01aa) (w 0xc2e28d1118b6 0xc0cc803f018f 0xfe044818903c6 0xcf41cc810902d5)) (q (w 0x78c499808d077a 0x2cc03d40d58a62 0x45405081bf080e 0xb4c24a82031182) (w 0x22c02d407b9326 0x196446f80290317 0x249c06a896b00f6 0x14c4371800d0006)))) (q (q (q (w 0x1ec0ba80c680f7 0x2240f18189007e 0x1db433685c2807f 0x171429986c111be) (w 0x19d46ab81bc80f7 0x34c159828f05ce 0x1ec62d8adb015e 0x78c00185c51a22)) (q (w 0xda42b4817e80f7 0x1ec02a88c103b6 0x43c04486e3007e 0x1ee3368716807f) (w 0x368c2ef83c90e56 0x1e3a063cd110b8a 0xc24069c02902c2 0x16c176836301ab))) (q (q (w 0x3ae20b0c1f90436 0x1b0c60083c9143a 0x31c0b0821f066a 0x34442e286e30006) (w 0x71c0ae8d5c82c3 0xd3c690834b068a 0x2c5c328827d05ee 0x1b0c60084cd0e2e)) (q (w 0xc10f833511be 0x10ac68885c5001a 0x2c2426686e082bb 0x9cc31c821b05fa) (w 0x4f400885c502ba 0x58410c842b084e 0x224371800318b6 0x177a0bacd110b8a)))))) (q (q (q (q (q (w 0x1b0468885c500f6 0x7e406a407b8a66 0x16c176836300f6 0x1b8c0ba853311be) (w 0xefc2f3407b8112 0x1ec0048c5b0a66 0x22400185c51a22 0x3560bd802880f7)) (q (w 0xfc03d89271106 0x249a01fc10f0006 0x28203dc00301aa 0x2861c1828d00fe) (w 0xb4c32c848518da 0x25dc2b08bf081ab 0xb4c24288c101aa 0x1ec44184850406))) (q (q (w 0x356001892705a6 0x20420bdce530051 0x249c35e817b01de 0x239c02d83630006) (w 0x15ec4c884a112d6 0x4540508ae90aa6 0x230402a865903c6 0x1ec44180d503b6)) (q (w 0x154040897680ab 0x43c01f80d503b6 0x2744bb40558112 0x25ac014818f0116) (w 0x220c02a89930956 0x1b8c001892700f6 0x5d202ac03f0112 0x34c468585df007a)))) (q (q (q (w 0x171404486730cde 0x14cc661407b9a22 0x11cc03d80230103 0xfc02a85c51a22) (w 0xfe08780890dc6 0x1e941c789e50c39 0x1b8c04040558f76 0x7e45a2407b8112)) (q (w 0x18443d985df14fa 0x192c5d78667071e 0x23845a18056813b 0x20fc04e892b12fa) (w 0x22b202acdc100aa 0x49425c89f910ea 0x15406e81e504b2 0xc02d8b0b06c6))) (q (q (w 0x115c2158d110c86 0x1562e284270046 0x58402a83351691 0x1ec62d800915b6) (w 0x171404486e30006 0x4c452640559a22 0x34841a28d5d01e2 0x240b0842b099a)) (q (w 0x316c17b840b0022 0x2b46028c0104fa 0x3400182ff066a 0x1b3c68886510112) (w 0xa42a78863143e 0x22c467407b8b8a 0x347c03d805b144e 0xc02a86590052))))) (q (q (q (q (w 0x2ec01440558dc6 0xfc02a88db00f7 0x1aec141403f821e 0x15840d581d70052) (w 0xf2202ac03f0ebe 0x19b468585df02ba 0x4460086c3015a 0xcd46028c5b0012)) (q (w 0x1c5c2e28d110006 0x2402a88d911a6 0x237c60286c318b6 0xc04486e3066a) (w 0xfc4c18d110b8a 0x31c01180cc80ab 0x7e470680af1b46 0x1bd45a281cf1102))) (q (q (w 0x20fc3dd8799159a 0x7440048adb027a 0x224371896918b6 0x260c68886430b8a) (w 0x15402d86b106c6 0xfc492898905a6 0x22437180810006 0x2e2040c03f11b2)) (q (w 0x4a04ec6e30cb2 0x271c2ef80c30c22 0x1ec40fc81ff03f6 0x75c13c8a711582) (w 0x2744c4808105a6 0x16c17683630d62 0x26144c185c500aa 0x4e001803f124a)))) (q (q (q (w 0x1d7c01485610299 0x804538403f91be 0x75c01f805b05da 0xc49280130112) (w 0x249437180b8807f 0x336a02ac6590006 0xb02040c00318b6 0x194416e80b1121a)) (q (w 0x35745bd8d0d1712 0x2043538afb108e 0x78c45f81130482 0xbc436788811206) (w 0x30143af80290ac2 0x15402d833511be 0x1ab42e38089001a 0x236400189250026))) (q (q (w 0x1d7c363403f807e 0xcd460289690296 0xfc4c4884b00b6 0x2240018925130a) (w 0x1aa4479403f8026 0xec4015898700ab 0x231476488bd1186 0x77c0e7805b000a)) (q (w 0x2d841458884813b 0x1ecc4e586ef0c26 0x2741b48569071e 0x171c0e781e31686) (w 0xd4c0ee83b0813b 0x2cf44be897910fe 0x1aa43f08ad315ba 0x5b467a88470272))))))) (q (q (q (q (q (q (w 0x1402d809d02e6 0xa944be409d8b8e 0xbb4425820112de 0x1ab43718003013a) (w 0x4c0448c05007e 0x1efc163896e813b 0x1a8c1b1884b0402 0x2cf408140a18b8e)) (q (w 0x2052056c1e319e6 0x1a8c4b788851aa2 0x33c443e40b18b8e 0x2b4058861307b6) (w 0x2742b080a100b6 0x22460286a3007e 0xa204ec0130b8e 0x9e009803f004e))) (q (q (w 0xfc01381c3140d 0x9e00986130112 0x158463d858909b9 0x1ac27d803a8173) (w 0x1af42d8840507fa 0x2ce417c87e08077 0xec28081271a12 0x381405c81db118a)) (q (w 0x14143e7880710b6 0x287c54d87bb0f4a 0x9043f787e50fd6 0x2c4599862103c6) (w 0x158425c81e900b6 0x25bc4be8099074e 0x27429880271332 0x4c2e380030d46)))) (q (q (q (w 0x224602803f0d7a 0x21dc2a98cf0804f 0x4e43d7807f15b2 0x14c40b9816d19ea) (w 0xf6c0d8892314ea 0x24ac49085f50c26 0xfc0098003004e 0x9e0448c050356)) (q (w 0x6c449181151165 0x293201dc92107b6 0x16c08d89670362 0x27bc0ed88e88133) (w 0x96404c83db15fa 0x212c02d811b0226 0xee37186130076 0x231470281db0171))) (q (q (w 0x1eec3e7880710b6 0x1fac50f8a9b0226 0x4c41d3805b0fde 0x1a8c4cc80f10142) (w 0xa9204cc96f0b8e 0x297c4be82ed0402 0xec495896f0132 0x1b8c0018c05004e)) (q (w 0xfc00986ad0112 0x1e46788422804f 0x248407880ff01ee 0x1ccc32f80751e46) (w 0xc2b084b907b6 0xd8c176803f0112 0xee009884b0c26 0x22cc3cc85690a05))))) (q (q (q (q (w 0xd8c07881150616 0x1b8c38b8cc480eb 0x4d474a8e7080f3 0x3d4194832710ba) (w 0x20d433582cf0592 0x12542fa81d90f3a 0x14c403a80791242 0x212c494803b1246)) (q (w 0x1ab400180050c26 0xbb401f86bd0026 0x9c19a805b06c6 0x34c01f403b8112) (w 0xc49580130f7e 0x9c19a805b06c6 0x9ea013c0890076 0x1af44708b3503ae))) (q (q (w 0x75c0998c928077 0xd8c01d884b119e 0x2d201dc6bd05da 0x30044b34075892a) (w 0x1d449082d300ae 0x22401f8335180a 0x14c402a40578006 0x125446b89871722)) (q (w 0xb4c2fb83b10296 0x15c46e88cf11aa 0x16c19a8c05000a 0xc01f80270076) (w 0x15600986130112 0x2354473814b11ad 0x30140eb88dd119e 0x9c01d805b066a)))) (q (q (q (w 0x2240018013007e 0xfa013c65900aa 0x77c2a3403b80f6 0x259c4bc8a4d02ae) (w 0x964093892311ae 0x38c38c85610aae 0xa436785910816 0xbfc19a8c051802)) (q (w 0x1ab40448003000a 0x9c01f86bd0026 0x6d43d8403b8076 0xec02d83630712) (w 0x1eec0c8403b807e 0x3564045886b1252 0xd8c37180050a9e 0xfc00980030052))) (q (q (w 0x1a9c0404027804e 0x21fc0b48241108e 0x301400188d7149a 0x49c020805b066a) (w 0x300401485910e32 0x224013805b066a 0x73c00985c7007e 0xec0ee81d703b6)) (q (w 0x2cf467a82748027 0x14ac19a8d0f0226 0x22342958cc2804f 0x330a01dc0130dc6) (w 0x4c01fc52b0dc6 0x26ac32183508083 0x212c5c188a11a22 0x16c02088930672)))))) (q (q (q (q (q (w 0x368a02ac0130006 0x272c50f80931696 0x344432181d1106a 0x285c449889b05a6) (w 0x158435780030026 0x5146414057913a 0x91413a822707d6 0x161c02b81f9043a)) (q (w 0x125444e85610b6a 0x28b441f877f0bf6 0x344432181d1107a 0x4c50b889b05a6) (w 0xc0ac80031126 0x1c5c6bf40578026 0x21a03cc0130dc6 0x130427988350742))) (q (q (w 0x1d7c75681650242 0x52c24a807b913a 0x228430985f71136 0x224c23a8b5700ae) (w 0x4c27c80031146 0xdba040c05500f2 0x1b8c02a80810e2e 0xdbc0c540558026)) (q (w 0x229c49580290e2e 0x1b8c001803b00aa 0x1ec0e4403b8026 0x228c27c86130296) (w 0x2b3202ac5fb092a 0x222c41f83690f76 0x15c3218b571b5e 0x1402a88a11a22)))) (q (q (q (w 0x17ec24a803b0026 0x229c44680791136 0x15600180411126 0x1edc68888390179) (w 0xd8c4258acd1142 0x1e444d805500b6 0x10444988a705a6 0x39d201dc0030076)) (q (w 0x15628d85f1024e 0x15e2b081651139 0x1ec44f689c90051 0x10444982d3071a) (w 0xee01d81d70006 0x29ea020ca791135 0x229a03cc52708da 0xee009803b007e))) (q (q (w 0xfe61a85670f25 0x1ac1ec84bd1c8d 0x10141fe81fd00ce 0x30ec378803f0b62) (w 0x1aec36789b10e1a 0x1f2c1d385f9000a 0x228c32c802910c6 0x99c02b80031126)) (q (w 0xfe00984f90076 0x1d345168a050051 0x404193874f0f46 0x1a6c34684bd0b66) (w 0x3074745802506d2 0x3474599855b0dca 0x272c48887f711ee 0xe9c01f8a1f1382))))) (q (q (q (q (w 0xbfc35680050bf2 0x15c00188931146 0x9600984f904ce 0x200c28b8143139d) (w 0xeb46558cad0d4a 0x149c53d83df00f2 0x21b4012889b0956 0x99c44985c71ad6)) (q (w 0x133c00180130076 0x226c2fc8248804b 0x49c09b80790086 0xc9c192875305ea) (w 0x187c16282290b16 0x30ec3748e8b0f26 0x1b3c4e489b10e1a 0x228c32c80050d76))) (q (q (w 0x27b44e380031126 0x30743da8b370f62 0x15c35687b31396 0x4c27c803b04ce) (w 0x960128029007f 0x360c57681d31c6d 0x193c5ff84a31ab6 0x4846b381bf114a)) (q (w 0x240c6b5888b10da 0x130401486cf007e 0x943af889d0d8e 0x1b8c00182671126) (w 0x171c01d801309f2 0x1a9c07d40258d5a 0x6ec0828b2d0342 0x32f40c480d10852)))) (q (q (q (w 0x3ac405b84a90146 0x2ffc29582a9027e 0x224c46788771166 0x346ac808b044e) (w 0x1ab432c80130dc6 0x75c0e7894b05da 0xe1c161838903ba 0xec012805b06c6)) (q (w 0xa9c04f403f8006 0x26c4386855d086e 0xaa44f68a7d1d62 0x233c3d887b317fe) (w 0xfc11389291126 0x1b3c0248d590116 0xbb41b180290d76 0xc002802500b6))) (q (q (w 0xec32c80130dc6 0x15845848922804b 0x1b0415481490cda 0x233c5ff85c51a22) (w 0x35640458227124e 0xbb41b186b1144e 0xc295826700b6 0xec32c80130dc6)) (q (w 0x31443c6403f804a 0x2274357812b140a 0x10dc2a485eb0742 0x21a44528a1f145a) (w 0x1c3417b8b0510c6 0x194444d805704fa 0x285c02d862d0c86 0x22c2e28d1114d2)))))))) (q (q (q (q (q (q (q (w 0xfc45188931142 0x3400286bb0d9e 0x4c27c86e30006 0xa4012803b0cb2) (w 0x9605589768027 0x11f428581e116d9 0x4742c186550902 0xee2a084e3114a)) (q (w 0x16842a2850f0399 0x13a4452848d023a 0x9f46d18655057e 0x348417b83110cc6) (w 0x154c015886d0076 0x22346ee86c1001a 0x275445382d31212 0x22a436183390b8a))) (q (q (w 0xc01488930026 0x226a015cd110c86 0x368c55c8a790812 0x29b418b8c2508ea) (w 0x2754453802b0e06 0x171400988a91126 0xce43608d110c86 0x3742015c0030d86)) (q (w 0x3401586db0dba 0x1b0c19c8ddd1a22 0x171400988a90006 0x342c18b8c5c8057) (w 0xce4015863516c6 0x4c45480030d86 0x18c24e402b8b8a 0xf441d085fb000e)))) (q (q (q (w 0x226c01181f9057e 0x115c32b848d1a16 0x109c31a8b5f16c6 0x229c1698d110b8a) (w 0x4c454802b0e2a 0x1c12011c0031126 0x15cc2618d21062a 0x285c1e4403b8db6)) (q (w 0x4c4548003023a 0x19542be8c52807f 0xec53c88a508ea 0xeec041889b1bba) (w 0x176c01e803f099e 0x22a40018893001a 0x344432185c50026 0x29e4232889a8077))) (q (q (w 0x383400481cf007e 0x224c23c8a851946 0x344432185c50006 0x11d42c38736807f) (w 0x17ec53c8a47039e 0x472021c2d3092a 0x10c44d8a171606 0x229432b8af3057e)) (q (w 0x22342e2803b007e 0x1c5445382d31212 0x224c00988a90056 0x344432180030052) (w 0x130c074403b8046 0x226c50b841f023a 0x123457982bf0086 0x1714006842f0cae))))) (q (q (q (q (w 0x229c1698909111a 0xc01488930e2a 0x1be46d18d110c86 0xec68586370056) (w 0x10201fc0131152 0x14c7068417039e 0x11cc5518a851946 0xfc452865508f2)) (q (w 0x242444680230076 0xac38a88a705a6 0x22a42e28d110c86 0x4c00188931142) (w 0x383446d40238052 0xca411381271572 0x27b43868695064e 0x20fc41981cf0f4a))) (q (q (w 0x1aec2fd8dfd14f2 0xa4169890908f2 0xdac4b4402b8c86 0x73c38985911516) (w 0x2a146518e0d0012 0xac4b588d50b8a 0xc00682d31212 0x11f432180230052)) (q (w 0x14ac0a8402b88f2 0x192c3898be70077 0xa470681cf03c6 0x171454286430046) (w 0xfe001892708f2 0xfc46781d71639 0xc0158921092a 0x2eca015c6430052)))) (q (q (q (w 0x2d0c06780a9052a 0xec4c4403f8586 0x38340e787130b22 0x2401f890911c2) (w 0x2ae45428ca300a6 0x268c49589930b8a 0x120423c84730056 0x4c00186430c9e)) (q (w 0xae21380230052 0xee29585311645 0x236a012c0010049 0x260c1f2815108a2) (w 0x264c1698495004a 0x249c4b5803b1a4e 0xc0158d11132a 0xae01180290026))) (q (q (w 0x1b1400581df0059 0x158c68c801f1182 0x58c2c387090aa6 0x1d6427085bd0b7e) (w 0x10943c689c7145a 0x19143d887b30f72 0x1453c838d1742 0x10dc4c786bb001a)) (q (w 0x236c09f802b1322 0xb4c4b5849508a2 0x249c01d8d271326 0x944c180230052) (w 0x2e0018013132a 0x2dc02d806106d5 0x7744608883004e 0x4fc00581cf03b6)))))) (q (q (q (q (q (w 0xa4006845111b6 0x249c16980251306 0x349c4c984950006 0x4c4ca80230076) (w 0x15e4064400b92d6 0x944c1800b12ee 0xc4ca89910076 0xac0118013001a)) (q (w 0x1be422985848017 0x39400c8b090982 0x1b0427c85c5001a 0x349c15a40198a56) (w 0x25ec4bf8635005b 0xc29582670032 0x171401580230026 0x21fa00cc00b1a22))) (q (q (w 0x235c3dd81891ad6 0x342c05d886b088a 0x25d457f86351c02 0x8c01480130336) (w 0x17141498d110c86 0x10622b802b0006 0x10429888df1615 0x641498009002a)) (q (w 0x171401580230006 0x237c01640198016 0x36f44a8402d8b8a 0x33c6e040419b72) (w 0x9dc15f8e3514f2 0x2bcc6ca848d1312 0x10419a8d030cae 0x342c4b48445089a)))) (q (q (q (w 0x2bfc31a800108ae 0xa4c103819b1086 0x8c00980030b4a 0x344432185c50056) (w 0x10600c84cf0016 0x2fa021c6350059 0x161c4e787110356 0x177c0d281f9197a)) (q (w 0x1c5c2a4866d078a 0x4c00680030086 0x344432185c50052 0x16c29586c109f2) (w 0x3aba021c02304ce 0x1041338043032a 0x2c2e28019099e 0x8c00980030056))) (q (q (w 0x3abc0d788428017 0x2d7c1db87168033 0x1b0415c84790032 0xc2e28d11142e) (w 0x28fc4c840198026 0x336c2f886a507ba 0x1c4c7a48643044e 0x215446081db06c2)) (q (w 0x164471d897711b6 0x16c014800d0002 0x2654693899305a6 0x237c00c89270026) (w 0xc00580230a66 0x39140cb85168057 0xf7c07583fb0d4a 0x3014015898314f6))))) (q (q (q (q (w 0x237c00c89951a4e 0x4c001800b0a66 0x14244b5400b8046 0x2764516812700f2) (w 0x166453387b10f72 0xa415488db03ae 0x349c4c982d30016 0x8c00989950076)) (q (w 0x122200cc003124e 0x3d242198643044e 0x76c1b081090e26 0x16c1de88c109e2) (w 0x130c3f388550ae6 0x38ec4bb826b11b6 0x260c0008591004a 0x349c4c982d30032))) (q (q (w 0x344ca89270076 0x8c01480130006 0x1de438940198016 0x12d45258ac31686) (w 0xbf407383130b0e 0x190c0148d211552 0x36c5798aff180a 0x10bc01686f90db6)) (q (w 0xbc15f82770d82 0x237c0dc819b1a4e 0x14cc009800b0b8a 0x6468880030046) (w 0x78c35b88d6804b 0x108406589db14b2 0x7e46ba81a70962 0x2d3c1df80390bce)))) (q (q (q (w 0x9426589a9073a 0x365406d86f9057e 0x1b6c0168a51005e 0xbb40dc819b1a4e) (w 0xae446f83e300b6 0xc00685330d82 0x10bc01180290026 0x34442e2800b0856)) (q (w 0x9dc07640258032 0x1b6c2ce86570986 0x1714215842f1a4e 0x35ac0c488868057) (w 0x21ac05d87bb11c6 0x31c70086731aea 0xac4c5892d0e2e 0xa400986c111be))) (q (q (w 0x3444321842b0046 0x9414980090022 0x2c21780190b8a 0x288444040118006) (w 0x16443da89691312 0x3702015c713071a 0xfc01581cf00ba 0xee41e880590152)) (q (w 0x3774314848d1b2a 0x2bfc1e4859d1a16 0x2400885310336 0xc0128293040e) (w 0x10bc01180290026 0x190c2e2800b0856 0xbf2004c0191a22 0x1be413b80c90e92))))))) (q (q (q (q (q (q (w 0x349c01680970cae 0x2c215842f001a 0xc50b8d110b8a 0x2429586c104ce) (w 0xf22008c0190046 0x342c01e8c330a86 0x4438b866d0bbe 0x285c26386c1055a)) (q (w 0x171468880090a56 0x8c005842b0032 0xc3a004c00d0006 0x23ac1628869145a) (w 0xaa44718c611212 0x190c3278eaf0a6e 0xa44b8899d000a 0xc496825100b6))) (q (q (w 0x4140c3400b8026 0x32146ad87dd1d5e 0xdcc0224011834a 0x8b441080f70033) (w 0x17e44ce897f1562 0x1aec10082ed12e2 0xe2c3cd80548047 0x1e4401a83a107ca)) (q (w 0x170400881110046 0x2c66d86a70d4a 0x296446389710b8e 0x80417686b50052) (w 0x24b4004825100b6 0x2e27c80130006 0x1a942e08c690045 0x6443540118b8e)))) (q (q (q (w 0x8b434880f70e1a 0x25c44ce897f0046 0x6635d820105da 0x190c00c84c10069) (w 0x231c2e3801119b6 0xbb435a802914b2 0xc49680090402 0x25fa008c4f90026)) (q (w 0x25c40788115045a 0x109c21580108033 0x296446380190016 0x16c10082ed0d6a) (w 0x4c004892d04a2 0x1a9462c400b8006 0x238c093810d016e 0x2ec36c88871d96))) (q (q (w 0x66c4c5859107ee 0x296446380190016 0x25c42fc85c70052 0x16c10086b505da) (w 0xc496800904a2 0x1314048400b8026 0x221c05b816b18b2 0x164436c83f7024e)) (q (w 0x238c0ef802912e2 0x171c0cd898b00ea 0x6410089710bf2 0x2c4d1860f118e) (w 0x24b4128805b05da 0x4600180130012 0x238c630804d14cd 0xe846ad8029027e))))) (q (q (q (q (w 0x171c2608791006a 0xb4c35a89710bf2 0x268c30788c70032 0x94402d82ed0016) (w 0xc0098009125a 0x8a475e40238022 0x238c0eb828902b6 0x7940b58127027e)) (q (w 0x18c0338727110e 0x1c07b80ff07f2 0x8c4bf83a7045a 0x183c46380190022) (w 0x80400589a305a6 0x25c402d85f905da 0x144968251133a 0x2e00480130006))) (q (q (w 0x4601485990099 0x271c00481271b86 0x321404a40198f62 0xc740f280310d52) (w 0xdec539816d02de 0x1ad40084023866a 0xe3400c802300b6 0x2c004800303ae)) (q (w 0x3fc3b582688023 0x8b4144800701ee 0x1aec00282ed0402 0x1c22e8172804b) (w 0x29cc46681f90062 0x2c00183350046 0x94014402b831a 0x2354015805b005b)))) (q (q (q (w 0x4446788dd11ae 0x2e4a008c0090006 0x7b40378553008e 0x50409d87af003a) (w 0x760f2806302d6 0x312c4a485971371 0x3af43c5873f003a 0x1254494835306aa)) (q (w 0xc6c0b5401d83ae 0xe243da80191566 0x9c0eb805b003a 0x7944908923119e) (w 0xb3c16482d705a6 0xc00280110c96 0xe9c49140118012 0x14e42b840199242))) (q (q (w 0xe9457585bf0b7a 0x760eb8495074e 0x2d52015c5990051 0x9c038805b0456) (w 0x2ebc4b281e50e82 0x2cdc00285bd1462 0xe343dc8a2d0f6a 0x9c02d402f85a6)) (q (w 0x92c5d7820103ca 0x16e42aa802f0b7a 0x744b383af0056 0x2cdc41c8a2d108a) (w 0xe343da87b70f72 0x349c009800503ae 0x64169818d0016 0x235200ec0030012)))))) (q (q (q (q (q (w 0x4400e88d7074e 0x17d449040118012 0x171c00180110d46 0x460058d270012) (w 0x7619a837b123d 0x8ac0978c4902b5 0x8b4391823b06aa 0x7402d82ed0402)) (q (w 0x1f64442855303ca 0x16340ea85b90f1a 0x171c0028b2915d6 0x1acc0eb892b1332) (w 0x4a41d485b2804f 0x26f41938691147a 0x2df44e2868f13b2 0xa0416280290d76))) (q (q (w 0x27044f6838d0712 0x201c40287bb0f4a 0x4c00280271022 0xc4958999031a) (w 0xac00486b303ae 0x25bc470897d0d46 0x171c00180111256 0x460058d270012)) (q (w 0x9e5a183f91109 0xf440c287d30801 0x1cc3f086eb0052 0xe9c116802700fe) (w 0x25bc4be86a30402 0x242e380031256 0x6ac27c800b1a4e 0x2584531402780c6)))) (q (q (q (w 0xa435d86f30916 0x20fc6118ead0c2a 0xd544e089c713da 0x1ddc3ba877f06be) (w 0xb4c10080e115ee 0x17d424a86b5000a 0x12f46fd402f8012 0x8240258d8f0fe2)) (q (w 0x6142188b5900d2 0x1e942fa80050d76 0x1f4450f883d0052 0x6420287d30f96) (w 0x12542fa802f1246 0x6ac27c80090006 0x16cc5ad8028806b 0x271c30380f701fe))) (q (q (w 0xd543bb877514fa 0x80457b824b06be 0x24844b386a305a6 0xbb4013803512da) (w 0x8c0b5805b00c6 0x14008813f03be 0x349c00485c70006 0x2b447040118016)) (q (w 0xa2c38f88850b32 0x332c2ac878c8047 0x1ecc3e5880706f2 0x2e840118353129a) (w 0x1b1419a8b970d76 0x158c0ed80fd00b6 0x25f446286a3074e 0x144cc892b12de))))) (q (q (q (q (w 0x242e380130006 0x37a011c00b1a4e 0x5bc765813f11ba 0x17d4031806d02e6) (w 0x396c1914027874e 0x1c3b281f90f6e 0x12541d38451004e 0xaea013c2d30bea)) (q (w 0x3043ac817702f2 0x180421282f306ae 0x20e44b08ead0c2a 0x1ecc3db89c713da) (w 0xe3432386450f62 0x25e445e81db14f2 0xcd401486bb004e 0x125427c800500b6))) (q (q (w 0x9e16980090bea 0x22f4016c3a70059 0x9c176860f1186 0x4401185f505a6) (w 0x1e9406240278012 0x12dc1e888110a36 0x2e4c2df869b0d1a 0x22cc0ed856306ee)) (q (w 0xc24a80271246 0x9e00880230012 0x5c2dd807f175d 0xbe428c8c850b0e) (w 0x49c0b788470d52 0x1ee44e38a2d0652 0xa435d838d0f62 0x171c3d5805b066a)))) (q (q (q (w 0xc49082d30012 0x22ec2b181db0046 0xd601389670022 0x4fc3d881eb13b1) (w 0xa40b78acd024e 0xcd46ae884706a6 0xd417582ed00b6 0x9c49088bb03b6)) (q (w 0x171c00180110046 0x76c45640118012 0x1d9a011c38d14ce 0x1ec401182c3019e) (w 0x161c238847f13b2 0x356c2358029024e 0x319c01983e502a2 0x365c62c80370ae6))) (q (q (w 0x13043c880c91ac2 0x171c001800d0022 0x460058d270012 0x9e26080a50fd1) (w 0x23142c381db1789 0x45c0898b97003e 0x1acc116805b0d8a 0x24ac4b7802712fa)) (q (w 0x240098003001a 0x44078800b1a4e 0x174c2498e84804f 0x180434286910cd6) (w 0x20e44b08b7d138a 0x191c32289ed1382 0x1ec43d987b70c06 0xb4c002838d0e26))))))))) (q (q (q (q (q (q (q (w 0x2cf40a340338d76 0x190c012805b066a 0x230c45e8df9074e 0x76c0eb87791176) (w 0x171c3518033039e 0xb4c0058d270012 0xe9c0124035804e 0x1eac45d88c3117a)) (q (w 0x7c08b805b05da 0x4400680350b0e 0x349c00485c70d46 0x9601382d30016) (w 0x1bcc5be86910881 0x1e544f6881d12c2 0xcb430385870f1e 0xbb435a820105de))) (q (q (w 0x44c088805b003e 0x3400286bb004a 0x171c351801101e2 0xb4c0058d270012) (w 0x2e6a012c029004e 0x363c5fe403583b6 0x27b441c880716b2 0x1f943f58a1f0f4a)) (q (w 0x321425b84df0fde 0x1ebc31285870282 0x414088805b003e 0x1aec01a88b30226) (w 0x12542fa86b30052 0x24a449089230032 0x340018005004a 0x3c40058d270012)))) (q (q (q (w 0x1f8200cc0270022 0x130408c8109014a 0x2c69380110032 0x262411f88be8023) (w 0x2ac08a811b124a 0xe9c06f40198b8e 0x16444b4898512ea 0x1a8c0ed80290066)) (q (w 0x171c001801115fe 0x7e0058d270012 0x964b4822d12e9 0xa42c3808f0555) (w 0x3aa41f48bed079e 0x1b40ef887f015e 0x27944b3804f13ea 0x89c03180250002))) (q (q (w 0x20e45cf824b1846 0x271c4f68bbd103a 0x804303878f0f2a 0x16c3f082ed0d6a) (w 0x108408981050222 0x1a8c07882d3003e 0xc008801915fe 0x2c69380090b8e)) (q (w 0x9c0e08988804f 0x349c00480030032 0xa200cc0110016 0x18c0b581270db2) (w 0x349c000897d005e 0xc44fa402783be 0x2b84539816d02e6 0x10840ef802700b6))))) (q (q (q (q (w 0x25f403a801f009e 0x242e3800112ce 0x4457f80191a4e 0x2b52013c0030016) (w 0x7e404d80070766 0x16c19a8a730052 0x349c4c482d30012 0x7c1d38421005a)) (q (w 0x26144c4897505a6 0x2bfc351802712d2 0x349c00485c70006 0x1e00c80110016) (w 0x2624014802100f9 0x4400380ab124a 0x171c001800b1a4e 0x154c08340078012))) (q (q (w 0x20d47658113123e 0x1144210833506f6 0x37c02d8ead05aa 0xb4c010809b092a) (w 0x2bfc2fc89850b8e 0x2ef459d400b874e 0xd7c03485b30f42 0x14177828908a2)) (q (w 0x3fc07b82ed0d76 0x1a5c61d833a8023 0x101455880670d22 0x1f4c3f7882110d6) (w 0x1400882c5008a 0x8041d385f90d76 0x2084417401181ee 0xb1434080450c22)))) (q (q (q (w 0x2cea00cc2010586 0xa241af85b31b9e 0x44242801905de 0xbb401280f701fe) (w 0x340c38a833500b6 0x17e41d3800b1312 0x144b4875f130a 0x14c40cd8aff0012)) (q (w 0xc00980070a56 0x17c411385e88017 0x184423b85c10586 0x1c040e2805f0eae) (w 0x1b740c1864f0166 0x93c318827d090e 0x340c171816713d6 0x121424a8df71bea))) (q (q (w 0x66c57f85f9001a 0xc009852b0a62 0x184442f40118012 0x193c380880700be) (w 0x154c24386dd1ca2 0xb8c4f5863104fa 0x3c244bd40198002 0x59c00c84a3090e)) (q (w 0x37dc6fa8d0314fe 0x66c0008009001a 0x66009852b0a62 0x6410580a7005d) (w 0x2ec002828906a6 0x4409a812d12f2 0x16441fb8ec910fe 0xbb452c84210bf2)))))) (q (q (q (q (q (w 0x2bfc10086d9024e 0x400486b50006 0x4c29585310336 0x19ec3488ee8803f) (w 0xc1c328882116fa 0x641a9824f01de 0xb0c1698df71bea 0x3b2443f8011003e)) (q (w 0x29641fb81270842 0xbb435a82010db2 0x164400086bb001a 0x14c40cd8aff0bf2) (w 0x2400180130a56 0x34240938c128023 0x266c2a980171ca6 0x10845268963003a))) (q (q (w 0xcc43f81cf03b6 0x2b8468184391462 0x13c2fc801100b6 0x405d859112ce) (w 0x2bfc00485c70016 0x1c29585310336 0x1e01480030026 0x16542c587c51239)) (q (w 0x1ed402686151566 0x17e400283870e72 0x125416983a70d66 0x1eec21e81068017) (w 0x1f1448e87d30f96 0xb4c1d385950b16 0xba42e087a88023 0x1e945598839010a)))) (q (q (q (w 0x218c4328867044e 0x1b5c74e8b2110d6 0x191c322826d05e6 0x185c30a80111bf2) (w 0x37c02d86b3000a 0x114435d85f9074e 0x2e005849505a6 0x2acc5df855f157d)) (q (w 0x20dc3228a1f020e 0x2c7568051106a 0xe9c35985f9000a 0x1742005c49500b6) (w 0x190c4e08cdb0b82 0x17e47568051106a 0xe9c35980031126 0x1c44d84950012))) (q (q (w 0xf942d181928023 0x1c04701869f0d42 0x1afc00886110e0e 0x228c06f888b023a) (w 0xe9c0148451111a 0x4c45485f9113a 0x125444982d30012 0x4600380031136)) (q (w 0x16bc3d28a1f02bd 0x37e441f88350b2a 0x17e40028a7903a2 0x125416984510d76) (w 0x42c5e540178c2a 0x1a943828c870302 0x190c66d869f0d4e 0x408e8611002e))))) (q (q (q (q (w 0xa4228888d0cb2 0xdec008849505a6 0x22741d380df1116 0x224c44d80090bf2) (w 0x1c45488a30006 0x1a445be40118026 0x27b41c685d10b5e 0x20cc3dd89c107fe)) (q (w 0x44756883f106a 0x222c1bd80290016 0x228c169849501be 0x1acc00188930bf2) (w 0x444d8009074e 0x4c00388a9113a 0x35ac436400b80b6 0xffc44687b31882))) (q (q (w 0x154c35d86cb07ea 0x17e41f28a5b0052 0xe9c08e80031126 0x1c5444d8009113a) (w 0x4600980071152 0x2ca42b3835714c5 0x222c23a894b06ca 0x190c66d8f071c06)) (q (w 0x143658a050e1a 0x224c44d85f91146 0x1c5444e80090006 0x4400980071152) (w 0x218c4b088070f66 0x19416f40118d76 0x442a98a5b0e06 0x1c454871510c6)))) (q (q (q (w 0x214a008c6bb0026 0x17442a985c11e2a 0x17e400689c107fe 0xe9c35980031126) (w 0x16c44d8009113a 0x22a400588a70e2a 0xa200bc013000e 0x252c44540118022)) (q (w 0x1ecc008835306f6 0x2c453805b002e 0x4600980071152 0xb7437f8447095d) (w 0x19e433d8bff0d3e 0x1c543288d3f19b6 0x28b4665815e802f 0x10dc3d28a1f1566))) (q (q (w 0x218c432886908ea 0x1c3470188a510d6 0xfd466d86430c9e 0x1a7c36686db0d76) (w 0x214c38085530052 0x4430880171662 0x16c00588a70e2a 0x17e4451800d000a)) (q (w 0xe9c08e80031126 0x2274000889b0012 0x2e00980071152 0x340c45382d30059) (w 0x227400582ff0672 0x17e400988a91146 0xc00388931136 0x321c08f400b8012))))))) (q (q (q (q (q (w 0xf2c01989cf08ea 0x6b403b8d250b0e 0x224c44d85f9001a 0x349c453889f0982) (w 0x171c00580ab175a 0x4c45480030012 0x5f2008c029000e 0x229423a83e502e2)) (q (w 0x442b985790afa 0x229c24a889f0052 0x2c0558bad1a4e 0x22a400180090b8e) (w 0x1e003889b0026 0x161c2c88c0f113d 0x1b242fb84750066 0xc4498339114e))) (q (q (w 0x331c5eb80090b8e 0x2e0038cc50052 0x4649280211311 0x144c00d84c301ad) (w 0x237c02d80290012 0x5e003852d0016 0x5c1da84a70839 0x14b43bc808d112e)) (q (w 0x291200bc00b000e 0x73c00b8d97022a 0x7bc144803306a6 0x242e382d30bee) (w 0x16c1768029198e 0x1c296800b11be 0x542398cda802f 0xf9c35283b5086a)))) (q (q (q (w 0x365c4ee8115037e 0x2c003852d0afa 0x1c9c4e2869c802b 0x3cc3d8804b13da) (w 0x2af46498209040a 0xd8452c82990712 0x24a400a88b303b6 0x1aec0018005002e)) (q (w 0x16c35a82ed0052 0x1c296800b11be 0x79476240158012 0x4545a183530d42) (w 0x38ec024857d1b2e 0x80452c89e3118a 0xc2c880151256 0xbb40148cc70b8e))) (q (q (w 0x2c46f805b0d6a 0x5600480070a5a 0x4403c83ed0395 0x2c46f805b002a) (w 0x240018cc70052 0x2e0038bd70a5a 0x6fc52981231d5d 0x171c52c88c7022a)) (q (w 0xbb40038bd70a5a 0x94402d82010d6a 0x2c49680091152 0x2c38b80130006) (w 0x1f8a005c007198a 0xdc75787230a7e 0x3e41e6847103ae 0x3ac28b8cab11c6))))) (q (q (q (q (w 0x4fc0a9814f02aa 0xbb410086a5034a 0xf7c03c8b830d66 0x14cc02d8a7b1afe) (w 0x24b4128819b12fe 0x2400980031152 0x10c200ac00b000e 0xd4c09383091436)) (q (w 0x7940468ec502d6 0x5e2bb86db05da 0x21fc2fb81dd0065 0x2bfc00085911bea) (w 0x2400983fb0022 0x1b1c19c8d270016 0xa436082ff0006 0x37d200cc015000e))) (q (q (w 0x380421b897906e2 0x1400888430002 0x327a000c6bb12c2 0x41ef80eb001e) (w 0x21ac2ae8b4506aa 0x10c43ce87a514fa 0x4c00b816b024e 0x1ad4176800b0b8e)) (q (w 0xa469386c10012 0x640f2808d112e 0x1c00a86c70672 0x38fa000c2ff0006) (w 0x2340a788af07c6 0x145c2bb8220800b 0x1a9464f8eb1006e 0x29ec1ef80eb01b2)))) (q (q (q (w 0x14000820115fe 0x242e3800d03ca 0x23444b8d270016 0x5436383390032) (w 0x600382ff0006 0x22cc03c813f0895 0x1b1c19c800b15fe 0x1c01482ff0006)) (q (w 0xe12002c001002a 0x17dc45680230056 0x231403c813f05a6 0x141008a590842) (w 0xce401486bb0002 0x1c00186c71a4e 0xbb417f80150016 0x472000c0090d6a))) (q (q (w 0x68a002c5330a4e 0x2a4c0db8e030216 0x11d4588837b1936 0x145c2c38033039e) (w 0xf7c03c85f70d4a 0x224c08e88a714f6 0x4014805b04d6 0x2c00a80051a4e)) (w 0x18009000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u112 := (R u48 Z2435 48)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1511459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,Z898,(R Z1842 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z179,Z3908,Z179,Z179⟩,(R u21 Z1078 21),(R u101 Z2000 101),(R Z2911 u116 116)⟩,⟨⟨(R Z480 u12 12),Z3998,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1293,(R Z2193 u44 44),(R Z3206 u122 122)⟩,⟨⟨Z645,(R Z4123 u127 127),Z645,Z645⟩,(R Z1550 u96 96),(R Z2376 u112 112),Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,(R u37 Z1875 37),Z2771⟩,⟨⟨Z287,(R Z3932 u12 12),Z287,Z287⟩,Z1129,Z2044,(R u121 Z2940 121)⟩,⟨⟨Z504,Z4022,Z504,Z504⟩,(R Z1339 u122 122),Z2251,Z3321⟩,⟨⟨Z719,(R Z4161 u127 127),Z719,Z719⟩,Z1712,Z2421,Z3577⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,Z1002,(R u37 Z1911 37),Z2804⟩,⟨⟨Z377,Z3953,Z377,Z377⟩,Z1180,(R u121 Z2093 121),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z547,Z4046,Z547,Z547⟩,(R u85 Z1478 85),(R u101 Z2307 101),Z3359⟩,⟨Z769,Z1755,Z2488,Z3635⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,(R Z1040 u116 116),(R u37 Z1962 37),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z434 65),Z3977,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,(R Z2143 u44 44),(R Z3155 u127 127)⟩,⟨⟨Z606,Z4100,Z606,Z606⟩,(R u32 Z1512 32),(R u48 Z2341 48),Z3460⟩,⟨Z805,Z1800,(R (R Z2591 u116 116) u122 122),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,Z1846,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z183,(R Z3917 u127 127),Z183,Z183⟩,(R u21 Z1085 21),Z2017,(R u57 Z2918 57)⟩,⟨⟨Z489,Z4006,Z489,Z489⟩,(R Z1310 u28 28),Z2198,Z3225⟩,⟨⟨(R Z669 u69 69),Z4129,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u48 Z2383 48),Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z941 27),(R u101 Z1890 101),Z2790⟩,⟨⟨(R Z298 u69 69),(R Z3938 u12 12),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1145 21),Z2053,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z524 27),Z4028,(R u27 Z524 27),(R u27 Z524 27)⟩,(R (R (R u27 Z1364 27) u28 28) u31 31),Z2258,Z3326⟩,⟨Z723,Z1727,(R (R Z2432 u112 112) u127 127),Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1014 u28 28),(R u101 Z1934 101),Z2816⟩,⟨⟨Z392,(R Z3960 u127 127),Z392,Z392⟩,(R u32 Z1191 32),(R u121 Z2106 121),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨⟨(R Z562 u91 91),Z4080,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u85 Z1487 85),(R u101 Z2316 101),Z3385⟩,⟨Z774,Z1760,Z2547,Z3652⟩⟩,⟨⟨⟨Z154,Z3885,Z154,Z154⟩,(R u21 Z1046 21),(R u37 Z1972 37),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z447 65),Z3982,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1232 u96 96),Z2154,(R Z3179 u64 64)⟩,⟨⟨Z612,Z4104,Z612,Z612⟩,(R u32 Z1516 32),(R u48 Z2345 48),Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),(R u115 Z1810 115),(R u115 Z2639 115),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1857,Z2753⟩,⟨⟨Z187,(R Z3921 u12 12),Z187,Z187⟩,(R u85 Z1106 85),Z2023,(R u57 Z2923 57)⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,Z1316,Z2207,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z678,Z4143,Z678,Z678⟩,(R u37 (R u1 Z1666 1) 37),(R u48 Z2388 48),Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u115 Z969 115),(R u101 Z1896 101),Z2794⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,(R u85 Z1158 85),(R Z2061 u112 112),(R u57 Z2953 57)⟩,⟨⟨Z530,Z4036,Z530,Z530⟩,Z1434,(R u124 Z2265 124),Z3331⟩,⟨(R Z749 u31 31),Z1734,(R u48 Z2444 48),Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1018,(R u101 Z1938 101),(R u115 Z2839 115)⟩,⟨⟨Z403,Z3964,Z403,Z403⟩,(R u32 Z1199 32),Z2122,(R u57 Z3111 57)⟩,⟨⟨Z595,Z4084,Z595,Z595⟩,Z1496,Z2325,Z3424⟩,⟨(R u32 Z780 32),Z1765,Z2562,Z3658⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3897,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1061 85),(R u101 Z1986 101),Z2889⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,(R u57 Z1245 57),(R Z2166 u122 122),Z3183⟩,⟨⟨Z616,Z4112,Z616,Z616⟩,Z1532,Z2354,Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),Z1821,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,(R Z1868 u116 116),Z2767⟩,⟨⟨(R Z271 u5 5),(R Z3927 u12 12),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1110 85),Z2030,(R u57 Z2927 57)⟩,⟨⟨Z500,(R Z4016 u127 127),Z500,Z500⟩,Z1328,(R Z2219 u123 123),Z3317⟩,⟨⟨Z714,Z4154,Z714,Z714⟩,(R u101 (R u65 Z1692 65) 101),(R u48 Z2392 48),Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u37 Z1906 37),Z2798⟩,⟨⟨Z346,Z3948,Z346,Z346⟩,(R u85 Z1168 85),(R u57 Z2067 57),(R u57 Z3011 57)⟩,⟨⟨Z539,Z4040,Z539,Z539⟩,(R (R Z1441 u91 91) u96 96),(R u37 Z2278 37),Z3339⟩,⟨Z764,Z1751,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1029,Z1957,Z2859⟩,⟨⟨(R u1 Z408 1),Z3971,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,(R Z2138 u44 44),Z3129⟩,⟨⟨Z601,Z4092,Z601,Z601⟩,(R u32 Z1504 32),(R u48 Z2333 48),Z3430⟩,⟨(R u32 Z791 32),(R Z1791 u51 51),Z2567,Z3665⟩⟩,⟨⟨⟨Z175,Z3901,Z175,Z175⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R Z2906 u116 116)⟩,⟨⟨Z476,Z3994,Z476,Z476⟩,(R u121 Z1271 121),Z2170,Z3198⟩,⟨⟨Z624,Z4118,Z624,Z624⟩,Z1544,Z2372,Z3510⟩,⟨Z883,Z1828,Z2663,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,(R Z1843 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z180,Z3910,Z180,Z180⟩,(R u21 Z1080 21),Z2009,(R u57 Z2914 57)⟩,⟨⟨(R Z481 u12 12),Z4001,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1294,(R Z2194 u44 44),(R Z3207 u122 122)⟩,⟨⟨Z647,Z4125,Z647,Z647⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2377 u112 112),Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,Z933,(R u37 Z1879 37),Z2776⟩,⟨⟨Z288,(R Z3934 u12 12),Z288,Z288⟩,(R u21 Z1130 21),Z2047,(R u121 Z2941 121)⟩,⟨⟨Z505,Z4023,Z505,Z505⟩,(R Z1340 u122 122),(R u124 Z2252 124),Z3322⟩,⟨⟨Z720,Z4163,Z720,Z720⟩,Z1723,Z2426,Z3578⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1010 u28 28),(R u37 Z1913 37),Z2806⟩,⟨⟨Z379,Z3955,Z379,Z379⟩,Z1182,(R u121 Z2096 121),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,(R u85 Z1481 85),(R u101 Z2310 101),Z3372⟩,⟨Z771,Z1756,(R Z2511 u51 51),Z3644⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,(R Z1041 u116 116),(R u37 Z1969 37),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3979,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,Z2144,Z3158⟩,⟨⟨Z608,(R Z4101 u127 127),Z608,Z608⟩,(R u32 Z1513 32),(R u48 Z2342 48),Z3467⟩,⟨Z808,(R u115 Z1801 115),(R (R Z2593 u116 116) u122 122),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,Z1848,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z184,(R Z3918 u12 12),Z184,Z184⟩,(R u85 Z1103 85),(R u48 Z2019 48),(R u57 Z2919 57)⟩,⟨⟨Z491,Z4007,Z491,Z491⟩,(R Z1311 u28 28),Z2200,(R Z3232 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4131,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u48 Z2385 48),Z3525⟩⟩,⟨⟨⟨Z61,Z3820,Z61,Z61⟩,(R u27 Z944 27),(R u101 Z1891 101),Z2791⟩,⟨⟨(R Z322 u5 5),(R (R Z3939 u12 12) u127 127),(R Z322 u5 5),(R Z322 u5 5)⟩,(R Z1154 u31 31),Z2056,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z525,Z4030,Z525,Z525⟩,(R (R u27 Z1365 27) u28 28),(R u124 Z2259 124),Z3327⟩,⟨Z724,Z1728,(R (R Z2433 u112 112) u127 127),Z3602⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1015 u28 28),(R u101 Z1935 101),(R Z2829 u51 51)⟩,⟨⟨Z400,Z3961,Z400,Z400⟩,(R u32 Z1193 32),(R u121 Z2109 121),(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩,⟨⟨(R Z564 u91 91),Z4081,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u85 Z1488 85),(R u101 Z2317 101),Z3395⟩,⟨Z775,Z1761,Z2548,Z3653⟩⟩,⟨⟨⟨Z157,Z3886,Z157,Z157⟩,(R u21 Z1053 21),(R u37 Z1974 37),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z449 65),Z3983,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,Z2158,(R Z3180 u64 64)⟩,⟨⟨Z613,Z4106,Z613,Z613⟩,Z1518,Z2346,Z3496⟩,⟨(R u21 (R u1 Z842 1) 21),(R u115 Z1811 115),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,Z923,Z1859,Z2764⟩,⟨⟨Z189,(R Z3922 u12 12),Z189,Z189⟩,(R u85 Z1107 85),(R u48 Z2025 48),(R u57 Z2924 57)⟩,⟨⟨Z497,Z4013,Z497,Z497⟩,Z1317,Z2211,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z683,Z4144,Z683,Z683⟩,(R u37 (R u1 Z1672 1) 37),(R u48 Z2389 48),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u115 Z972 115),(R u101 Z1898 101),Z2795⟩,⟨⟨Z335,Z3943,Z335,Z335⟩,(R u85 Z1159 85),(R Z2062 u112 112),(R u57 Z2954 57)⟩,⟨⟨(R u27 Z531 27),Z4037,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u124 Z1435 124),(R u124 Z2269 124),Z3333⟩,⟨Z754,Z1735,(R u48 Z2450 48),Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1020,(R u101 Z1939 101),Z2842⟩,⟨⟨Z404,Z3968,Z404,Z404⟩,(R u32 Z1200 32),Z2124,(R u57 Z3112 57)⟩,⟨⟨Z597,Z4087,Z597,Z597⟩,Z1500,Z2329,Z3425⟩,⟨(R u48 Z781 48),Z1770,Z2563,Z3660⟩⟩,⟨⟨⟨Z172,Z3898,Z172,Z172⟩,(R u85 Z1062 85),(R u101 Z1987 101),Z2893⟩,⟨⟨Z465,Z3991,Z465,Z465⟩,(R u57 (R u27 Z1248 27) 57),(R Z2167 u122 122),(R Z3184 u64 64)⟩,⟨⟨Z617,(R Z4113 u127 127),Z617,Z617⟩,Z1533,Z2361,Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),Z1822,(R (R u115 Z2646 115) u123 123),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z927,(R Z1869 u116 116),Z2768⟩,⟨⟨(R Z272 u5 5),(R Z3928 u12 12),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),(R u48 Z2031 48),(R u57 Z2928 57)⟩,⟨⟨Z501,Z4017,Z501,Z501⟩,(R Z1336 u122 122),(R Z2220 u123 123),Z3318⟩,⟨⟨Z715,Z4155,Z715,Z715⟩,(R u101 (R u65 Z1698 65) 101),Z2394,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,(R u37 Z1907 37),Z2799⟩,⟨⟨(R Z349 u69 69),Z3949,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R u57 Z2070 57),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z542,Z4042,Z542,Z542⟩,(R u21 Z1456 21),(R u37 Z2291 37),Z3341⟩,⟨Z765,Z1752,(R (R u48 Z2459 48) u64 64),Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1037 u116 116),Z1958,Z2862⟩,⟨⟨(R u1 Z411 1),Z3973,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,(R Z2139 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z603,Z4095,Z603,Z603⟩,Z1507,Z2335,Z3441⟩,⟨(R u48 (R u32 Z793 32) 48),Z1796,Z2586,Z3666⟩⟩,⟨⟨⟨Z176,Z3905,Z176,Z176⟩,(R u85 Z1069 85),(R u101 Z1997 101),(R Z2907 u116 116)⟩,⟨⟨Z477,Z3995,Z477,Z477⟩,(R u121 Z1280 121),Z2188,Z3199⟩,⟨⟨(R Z639 u5 5),Z4119,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1545,Z2373,Z3512⟩,⟨Z894,Z1830,Z2666,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,Z901,(R Z1844 u44 44),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z181,Z3914,Z181,Z181⟩,(R u21 Z1081 21),Z2011,(R u57 Z2915 57)⟩,⟨⟨Z486,Z4002,Z486,Z486⟩,Z1305,(R Z2195 u44 44),(R Z3209 u122 122)⟩,⟨⟨Z648,Z4127,Z648,Z648⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z2379 u112 112),Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,Z934,(R u37 (R Z1888 u5 5) 37),Z2777⟩,⟨⟨Z293,(R Z3935 u12 12),Z293,Z293⟩,(R u21 Z1133 21),Z2049,(R u121 Z2942 121)⟩,⟨⟨Z509,Z4024,Z509,Z509⟩,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2253,Z3323⟩,⟨⟨Z721,(R Z4164 u127 127),Z721,Z721⟩,Z1724,(R (R Z2429 u112 112) u127 127),Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3841,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1011 u28 28),(R u101 Z1932 101),Z2814⟩,⟨⟨Z388,Z3957,Z388,Z388⟩,(R u32 Z1187 32),(R u121 Z2100 121),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z556,(R Z4049 u127 127),Z556,Z556⟩,(R u85 Z1482 85),(R u101 Z2311 101),Z3378⟩,⟨Z772,Z1757,(R u121 (R u115 Z2516 115) 121),Z3645⟩⟩,⟨⟨⟨Z148,Z3883,Z148,Z148⟩,(R u21 Z1044 21),(R u37 Z1970 37),Z2882⟩,⟨⟨(R u65 Z440 65),(R Z3980 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1227,Z2148,Z3167⟩,⟨⟨Z610,(R Z4102 u127 127),Z610,Z610⟩,(R u32 Z1514 32),(R u48 Z2343 48),Z3488⟩,⟨Z814,(R u115 Z1808 115),(R u115 Z2632 115),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,Z1851,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z185,(R Z3919 u12 12),Z185,Z185⟩,(R u85 Z1104 85),(R u48 Z2020 48),(R u57 Z2921 57)⟩,⟨⟨Z492,Z4008,Z492,Z492⟩,(R Z1312 u28 28),Z2201,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z671,(R Z4132 u127 127),Z671,Z671⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u48 Z2386 48),Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z959 u51 51),(R u101 Z1894 101),Z2792⟩,⟨⟨(R Z326 u5 5),Z3940,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1156 85),(R Z2058 u112 112),(R u57 Z2951 57)⟩,⟨⟨(R u27 Z528 27),Z4032,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R (R u27 Z1366 27) u28 28) u31 31),(R u124 Z2263 124),Z3328⟩,⟨(R Z747 u31 31),Z1729,(R u48 Z2437 48),Z3603⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R u101 Z1936 101),(R Z2832 u51 51)⟩,⟨⟨Z401,Z3962,Z401,Z401⟩,Z1195,Z2112,Z3105⟩,⟨⟨Z593,Z4082,Z593,Z593⟩,(R u85 Z1490 85),(R u101 Z2320 101),Z3403⟩,⟨Z776,Z1762,Z2557,Z3654⟩⟩,⟨⟨⟨Z160,(R Z3895 u12 12),Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),Z1983,Z2887⟩,⟨⟨(R u65 Z450 65),Z3984,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2161,(R Z3181 u64 64)⟩,⟨⟨Z614,Z4108,Z614,Z614⟩,Z1519,Z2347,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,(R Z1865 u116 116),Z2765⟩,⟨⟨Z190,(R Z3923 u12 12),Z190,Z190⟩,(R u85 Z1108 85),(R u48 Z2028 48),(R u57 Z2925 57)⟩,⟨⟨Z498,Z4014,Z498,Z498⟩,Z1319,Z2214,(R u124 Z3301 124)⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,(R u37 (R u1 Z1677 1) 37),(R u48 Z2390 48),Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u115 Z981 115),(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z343,Z3944,Z343,Z343⟩,(R u85 Z1166 85),(R Z2063 u112 112),(R u57 Z2955 57)⟩,⟨⟨(R u27 Z532 27),Z4038,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u124 Z1436 124),(R Z2271 u112 112),Z3335⟩,⟨Z761,Z1749,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,(R u101 Z1940 101),(R u115 Z2851 115)⟩,⟨⟨Z405,Z3969,Z405,Z405⟩,Z1201,Z2126,(R u57 Z3117 57)⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,(R u32 Z1501 32),(R u48 Z2330 48),Z3427⟩,⟨(R u48 Z786 48),Z1774,Z2565,Z3661⟩⟩,⟨⟨⟨Z173,Z3899,Z173,Z173⟩,(R u85 Z1065 85),(R u101 Z1988 101),Z2894⟩,⟨⟨Z466,Z3992,Z466,Z466⟩,(R u57 (R u27 Z1251 27) 57),(R Z2168 u122 122),Z3187⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,Z1536,Z2362,Z3508⟩,⟨(R u85 (R u65 Z873 65) 85),Z1824,Z2659,Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3780,Z35,Z35⟩,Z929,(R Z1870 u116 116),Z2769⟩,⟨⟨Z284,(R Z3929 u12 12),Z284,Z284⟩,(R u85 Z1112 85),Z2034,(R u57 Z2929 57)⟩,⟨⟨Z502,Z4020,Z502,Z502⟩,(R Z1337 u122 122),(R Z2221 u123 123),Z3319⟩,⟨⟨Z717,Z4158,Z717,Z717⟩,(R u101 (R u65 Z1703 65) 101),Z2399,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,Z995,(R u37 Z1908 37),Z2802⟩,⟨⟨(R Z352 u69 69),Z3950,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R u57 Z2074 57),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z543,Z4044,Z543,Z543⟩,(R Z1470 u31 31),Z2299,Z3351⟩,⟨Z767,Z1753,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1038 u116 116),(R u37 Z1959 37),Z2863⟩,⟨⟨(R u1 Z417 1),Z3975,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,(R Z2140 u44 44),(R u121 Z3138 121)⟩,⟨⟨Z604,Z4096,Z604,Z604⟩,Z1510,Z2336,Z3446⟩,⟨(R u48 (R u32 Z797 32) 48),(R u115 Z1797 115),(R (R Z2588 u116 116) u122 122),Z3668⟩⟩,⟨⟨⟨Z177,Z3906,Z177,Z177⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R Z2908 u116 116)⟩,⟨⟨Z478,Z3996,Z478,Z478⟩,(R Z1282 u91 91),(R Z2191 u44 44),Z3200⟩,⟨⟨(R Z642 u5 5),Z4120,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1546,Z2374,Z3514⟩,⟨Z896,(R Z1839 u44 44),(R (R Z2668 u51 51) u60 60),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z902,Z1845,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z182,Z3916,Z182,Z182⟩,(R u21 Z1083 21),(R u48 Z2016 48),(R u57 Z2917 57)⟩,⟨⟨Z488,Z4005,Z488,Z488⟩,(R Z1309 u28 28),Z2196,(R Z3210 u122 122)⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2382,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,(R u101 Z1889 101),Z2778⟩,⟨⟨(R Z296 u69 69),(R Z3936 u12 12),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),Z2050,(R u121 Z2943 121)⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,(R (R (R u27 Z1363 27) u28 28) u31 31),(R u124 Z2257 124),Z3325⟩,⟨⟨Z722,(R Z4167 u127 127),Z722,Z722⟩,Z1726,(R (R Z2431 u112 112) u127 127),Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1013 u28 28),(R u101 Z1933 101),Z2815⟩,⟨⟨Z389,Z3959,Z389,Z389⟩,Z1189,(R u121 Z2102 121),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R Z559 u91 91),Z4079,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u85 Z1484 85),(R u101 Z2313 101),Z3384⟩,⟨Z773,Z1758,Z2541,Z3651⟩⟩,⟨⟨⟨Z151,Z3884,Z151,Z151⟩,(R u21 Z1045 21),(R u37 Z1971 37),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3981,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1230 u96 96),Z2152,Z3178⟩,⟨⟨Z611,Z4103,Z611,Z611⟩,(R u32 Z1515 32),(R u48 Z2344 48),Z3491⟩,⟨Z830,Z1809,(R u115 Z2636 115),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,Z1855,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z186,(R Z3920 u12 12),Z186,Z186⟩,(R u85 Z1105 85),(R u48 Z2022 48),(R u57 Z2922 57)⟩,⟨⟨Z495,Z4009,Z495,Z495⟩,Z1315,Z2205,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z677,Z4142,Z677,Z677⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u48 Z2387 48),Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u101 Z1895 101),Z2793⟩,⟨⟨Z331,Z3941,Z331,Z331⟩,(R u85 Z1157 85),(R Z2059 u112 112),(R u57 Z2952 57)⟩,⟨⟨(R u27 Z529 27),(R Z4033 u127 127),(R u27 Z529 27),(R u27 Z529 27)⟩,(R (R u27 Z1367 27) u31 31),Z2264,Z3329⟩,⟨(R Z748 u31 31),Z1732,(R u48 Z2439 48),Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3871,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1017,(R u101 Z1937 101),(R u115 Z2838 115)⟩,⟨⟨Z402,Z3963,Z402,Z402⟩,(R u32 Z1197 32),Z2117,(R u57 Z3106 57)⟩,⟨⟨Z594,Z4083,Z594,Z594⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3412⟩,⟨Z777,Z1763,Z2560,Z3656⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3896,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1060 85),(R u101 Z1985 101),Z2888⟩,⟨⟨Z455,Z3989,Z455,Z455⟩,(R u57 Z1242 57),(R Z2164 u122 122),(R Z3182 u64 64)⟩,⟨⟨Z615,Z4110,Z615,Z615⟩,Z1525,Z2348,Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),Z1818,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,Z925,(R Z1867 u116 116),Z2766⟩,⟨⟨Z247,(R Z3926 u12 12),Z247,Z247⟩,(R u85 Z1109 85),(R u48 Z2029 48),(R u57 Z2926 57)⟩,⟨⟨Z499,(R Z4015 u127 127),Z499,Z499⟩,Z1325,(R Z2217 u123 123),(R (R (R Z3314 u96 96) u112 112) u127 127)⟩,⟨⟨Z706,(R Z4147 u127 127),Z706,Z706⟩,(R u37 (R u1 Z1678 1) 37),(R u48 Z2391 48),Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z983 u91 91),Z1905,Z2797⟩,⟨⟨Z344,Z3947,Z344,Z344⟩,(R u85 Z1167 85),Z2064,(R u57 Z2956 57)⟩,⟨⟨(R Z534 u12 12),Z4039,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u124 Z1440 124),Z2276,Z3337⟩,⟨Z763,Z1750,(R u48 (R Z2457 u44 44) 48),Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1026,(R u101 Z1941 101),(R Z2856 u127 127)⟩,⟨⟨Z406,Z3970,Z406,Z406⟩,(R u32 Z1202 32),Z2135,(R u57 Z3118 57)⟩,⟨⟨Z600,Z4091,Z600,Z600⟩,(R u32 Z1503 32),(R u48 Z2332 48),Z3428⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z1788 u51 51),Z2566,Z3663⟩⟩,⟨⟨⟨Z174,Z3900,Z174,Z174⟩,(R u85 Z1066 85),(R u101 Z1995 101),Z2900⟩,⟨⟨Z469,Z3993,Z469,Z469⟩,(R u121 Z1268 121),(R Z2169 u122 122),Z3188⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,Z1543,Z2365,Z3509⟩,⟨(R u85 (R u65 Z875 65) 85),Z1825,Z2660,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,Z930,(R u37 Z1873 37),Z2770⟩,⟨⟨Z286,(R Z3930 u12 12),Z286,Z286⟩,Z1128,Z2043,(R u121 Z2939 121)⟩,⟨⟨Z503,Z4021,Z503,Z503⟩,(R Z1338 u122 122),(R Z2222 u123 123),Z3320⟩,⟨⟨Z718,(R Z4160 u127 127),Z718,Z718⟩,(R u101 (R u65 Z1704 65) 101),Z2401,Z3575⟩⟩,⟨⟨⟨Z87,Z3832,Z87,Z87⟩,Z996,(R u37 Z1910 37),Z2803⟩,⟨⟨Z358,Z3951,Z358,Z358⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u124 Z3097 124)⟩,⟨⟨Z545,Z4045,Z545,Z545⟩,(R u85 Z1475 85),(R u101 Z2304 101),Z3357⟩,⟨Z768,Z1754,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1039 u116 116),(R u37 Z1961 37),Z2869⟩,⟨⟨Z429,Z3976,Z429,Z429⟩,Z1220,(R Z2141 u44 44),(R u121 Z3150 121)⟩,⟨⟨Z605,Z4099,Z605,Z605⟩,(R u32 Z1511 32),(R u48 Z2340 48),Z3449⟩,⟨Z804,(R u115 Z1799 115),(R (R Z2589 u116 116) u122 122),Z3670⟩⟩,⟨⟨⟨Z178,Z3907,Z178,Z178⟩,(R u21 Z1077 21),(R u101 Z1999 101),(R Z2910 u116 116)⟩,⟨⟨Z479,Z3997,Z479,Z479⟩,Z1288,(R Z2192 u44 44),(R Z3205 u122 122)⟩,⟨⟨(R Z643 u5 5),Z4122,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1548 u96 96),Z2375,Z3515⟩,⟨Z897,(R Z1840 u44 44),(R (R Z2672 u51 51) u60 60),Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
