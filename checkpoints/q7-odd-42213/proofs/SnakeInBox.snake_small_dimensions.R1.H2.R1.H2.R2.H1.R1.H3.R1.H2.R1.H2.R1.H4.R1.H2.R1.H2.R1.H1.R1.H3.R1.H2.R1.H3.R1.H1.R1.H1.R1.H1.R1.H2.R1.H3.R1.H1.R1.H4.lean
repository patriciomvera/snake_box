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
private def s1556974 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 13423067208) (lf 548869) (lf 548869)) (lf 7449468967) (lf 8855446076609906966728) (lf 1859763)) (node (node (lf 87420906365063) (lf 14227767363) (lf 87420906365063) (lf 87420906365063)) (lf 12416614568) (lf 9224371956933029675162) (lf 3416479)) (node (lf 6936696433977169445004) (lf 97926090784102505085681668) (lf 141302345474265) (lf 3440961)) (node (lf 11745419399) (lf 6241787981) (lf 139104396091621) (lf 3506545))) (node (node (node (lf 2483200005) (lf 1597603) (lf 2483200005) (lf 2483200005)) (lf 3288703017) (lf 64327135043605) (lf 8389615707)) (node (node (lf 7674638256168252850316) (lf 1597566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124085) (lf 68725718491165) (lf 3424537)) (node (lf 270365) (lf 118211393167559) (lf 59930430971973) (lf 3490121)) (node (lf 97318121824421) (lf 14832738445) (lf 69826438094895) (lf 3539325))) (node (node (node (lf 13355835527) (lf 16107462768) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 990910679573102740) (lf 141304224768237)) (node (node (lf 10182981059645553156100) (lf 138552693194836) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 139100905971885) (lf 121510330736797) (lf 3424553)) (node (lf 811043) (lf 12101424440460528091144) (lf 16040878279) (lf 3490133)) (node (lf 876591) (lf 16040845519) (lf 13577312605488510795824) (lf 116557896908816))) (node (node (node (lf 110510650499205) (lf 138549740404776) (lf 110510650499205) (lf 110510650499205)) (lf 101716973740181) (lf 15101272277) (lf 1720444884563640414)) (node (node (lf 102815008792731) (lf 15772450916) (lf 102815008792731) (lf 102815008792731)) (lf 565315) (lf 1008928926708973774) (lf 3506485)) (node (lf 125905692598437) (lf 745549) (lf 1007723) (lf 3424613)) (node (lf 7315267629) (lf 101553901350691461298487312) (lf 958547) (lf 109961632350236)))) (node (node (node (node (lf 1335429) (lf 15302115428) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 1728595) (lf 8389566549)) (node (node (lf 927837190414786694) (lf 15033172035) (lf 927837190414786694) (lf 927837190414786694)) (lf 11585104750433446281242) (lf 53332555816989) (lf 3514795)) (node (lf 8117414155484147122316) (lf 125908377215173) (lf 141302345441441) (lf 3547567)) (node (lf 22542605918217) (lf 7315497029) (lf 139104396091565) (lf 3506547))) (node (node (node (lf 10000343173) (lf 14228414548) (lf 10000343173) (lf 10000343173)) (lf 7583703081) (lf 12544308434414017740820) (lf 16980599003)) (node (node (lf 12013707411) (lf 125357748158536) (lf 12013707411) (lf 12013707411)) (lf 4094074909) (lf 139103322218715) (lf 3244315)) (node (lf 270353) (lf 118210990497927) (lf 107598678076773038304280612) (lf 3244363)) (node (lf 101716705222821) (lf 5436465223) (lf 16175194287) (lf 3441023))) (node (node (node (lf 2751537157) (lf 1335422) (lf 2751537157) (lf 2751537157)) (lf 12550840499) (lf 999917878962176198) (lf 139105067180221)) (node (node (lf 99516339626117) (lf 1753195) (lf 99516339626117) (lf 99516339626117)) (lf 1135011022429913260) (lf 9298167940976811278492) (lf 3162411)) (node (lf 1859747) (lf 114912455614661) (lf 15973761222) (lf 3211615)) (node (lf 1433773) (lf 1712209) (lf 132507192107185) (lf 9664552976))) (node (node (node (lf 900799099506311300) (lf 109963242962996) (lf 900799099506311300) (lf 900799099506311300)) (lf 103916265447573) (lf 6376104027) (lf 17248952545)) (node (node (lf 120407194820755) (lf 16107044971) (lf 120407194820755) (lf 120407194820755)) (lf 1614019) (lf 53332690051105) (lf 3424567)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 2056427) (lf 3178861)) (node (lf 11879686309) (lf 123709085573265) (lf 974931) (lf 125354795368476)))) (node (node (node (node (lf 1597575) (lf 16912728188) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 14295916691) (lf 7852433461)) (node (node (lf 88520417992841) (lf 876611) (lf 88520417992841) (lf 88520417992841)) (lf 16845873339) (lf 68725987057749) (lf 3178761)) (node (lf 105014032031887) (lf 125907840311429) (lf 9445746397716005126304) (lf 3211591)) (node (lf 57727112241161) (lf 14027432133) (lf 139104127393965) (lf 3187075))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (lf 97318524493969) (lf 117112149942421) (lf 2072701)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (lf 8389107741) (lf 139103053766813) (lf 3178789)) (node (lf 88521357631633) (lf 14430036103) (lf 107598678076773038304034852) (lf 3391821)) (node (lf 792726454291169416) (lf 7449731143) (lf 1974385) (lf 10604380176))) (node (node (node (lf 4899086345) (lf 109962437656616) (lf 4899086345) (lf 4899086345)) (lf 1482805) (lf 122060220809414) (lf 1153060609606910140)) (node (node (lf 954862087519248530) (lf 1753214) (lf 954862087519248530) (lf 954862087519248530)) (lf 12819218590) (lf 1576312652513886286) (lf 3309867)) (node (lf 55528894308389) (lf 119311039013061) (lf 130857051930790) (lf 3440993)) (node (lf 1532079) (lf 53331750395977) (lf 141303419347121) (lf 9664708624))) (node (node (node (lf 9887797121271134814221) (lf 125356405981236) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 846777897163571348) (lf 14832853203) (lf 3195139)) (node (node (lf 51131384569877) (lf 1032299) (lf 51131384569877) (lf 51131384569877)) (lf 1613893) (lf 1585320401457250336) (lf 3359035)) (node (lf 8412490009117514285188) (lf 1925325) (lf 62129722662957) (lf 3285391)) (node (lf 11611185293) (lf 114912724066449) (lf 811091) (lf 138548935098396)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 3288719401) (lf 8043744303020015894674) (lf 2097336)) (node (node (lf 114908697043081) (lf 16107724912) (lf 114908697043081) (lf 114908697043081)) (lf 12550824091) (lf 68725987057693) (lf 3277077)) (node (lf 8191210140627843104910) (lf 8412670170696942895236) (lf 13060772240729089523746) (lf 3375433)) (node (lf 10920940892388331929636) (lf 14832738501) (lf 9298226494919463764140) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 1925155) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030833297) (lf 990910679573217476) (lf 14020088513050675216444)) (node (node (lf 3556941829) (lf 125358553464916) (lf 3556941829) (lf 3556941829)) (lf 103916399665309) (lf 139103322218701) (lf 3309863)) (node (lf 123156108116112) (lf 44535120437257) (lf 129757741858980) (lf 3375445)) (node (lf 385069) (lf 16040730831) (lf 62129856716849) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 125355600674856) (lf 92918464454791) (lf 92918464454791)) (lf 11363716799950764785684) (lf 123709622509769) (lf 14093884496544902529118)) (node (node (lf 153933775536136) (lf 131956428636256) (lf 153933775536136) (lf 153933775536136)) (lf 21475328032) (lf 123710025162911) (lf 3375413)) (node (lf 88253503491431971867082756) (lf 972888033719779464) (lf 62129453998121) (lf 3539297)) (node (lf 1053944579064430754) (lf 62128917192777) (lf 1153054011731607728) (lf 92369446043676))) (node (node (node (lf 112710479126669) (lf 138550545711156) (lf 112710479126669) (lf 112710479126669)) (lf 417831) (lf 16846151899) (lf 3260675)) (node (node (lf 121508719730843) (lf 16912466044) (lf 121508719730843) (lf 121508719730843)) (lf 46734143692805) (lf 123710025179297) (lf 3309885)) (node (lf 1324083581899038754) (lf 1794243) (lf 68726792429613) (lf 3408241)) (node (lf 8707709976289488437388) (lf 132506252353737) (lf 2056419) (lf 11275583528))))) (node (node (node (node (node (lf 141841429446660) (lf 14228373588) (lf 141841429446660) (lf 141841429446660)) (lf 11879702695) (lf 8265082710607389065360) (lf 1728691)) (node (node (lf 96217938927759) (lf 14228676692) (lf 96217938927759) (lf 96217938927759)) (lf 1531963) (lf 1810525) (lf 3449251)) (node (lf 8117288054694580748428) (lf 97926681079912863791333380) (lf 123709890961569) (lf 3473729)) (node (lf 783718705347707014) (lf 7315529805) (lf 132507057823949) (lf 3539313))) (node (node (node (lf 4630683653) (lf 13422362659) (lf 4630683653) (lf 4630683653)) (lf 3288702993) (lf 12544308438262509879364) (lf 8389615675)) (node (node (lf 7674638256168252850312) (lf 116561655005256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094124061) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 6509830173) (lf 13893181639) (lf 59930430971941) (lf 3539273)) (node (lf 101716168335525) (lf 15906480269) (lf 13503521126143666798638) (lf 3359103))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 434227) (lf 119311441748167) (lf 141304224768221)) (node (node (lf 99516339626131) (lf 14228111444) (lf 99516339626131) (lf 99516339626131)) (lf 139100905971869) (lf 139103053717661) (lf 3457321)) (node (lf 1351843) (lf 12101532526851584983048) (lf 16040878247) (lf 3539285)) (node (lf 483363) (lf 14966972559) (lf 13577312605488242360368) (lf 14362476560))) (node (node (node (lf 110512261111941) (lf 11275321384) (lf 110512261111941) (lf 110512261111941)) (lf 103915996995749) (lf 14564368585) (lf 17249050865)) (node (node (lf 120407194837147) (lf 131956697071716) (lf 120407194837147) (lf 120407194837147)) (lf 581699) (lf 1008928926708908190) (lf 3522869)) (node (lf 99517145063557) (lf 647235) (lf 1941739) (lf 3457381)) (node (lf 4094009381) (lf 123709085573321) (lf 958515) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 1294443) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 6107603027) (lf 8389566517)) (node (node (lf 927837191354310790) (lf 15033983072) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819341499) (lf 68725718605909) (lf 3522821)) (node (lf 8117414157133615890572) (lf 117111478853765) (lf 141302345375905) (lf 3178821)) (node (lf 57727112241189) (lf 5167947789) (lf 132507057627309) (lf 3539315))) (node (node (node (lf 11074084997) (lf 1753123) (lf 11074084997) (lf 11074084997)) (lf 62125695639569) (lf 12544308438262509764628) (lf 16980598971)) (node (node (lf 12013756563) (lf 13422649416) (lf 12013756563) (lf 12013756563)) (lf 8389107765) (lf 123709890977949) (lf 3277083)) (node (lf 6509830161) (lf 13490512007) (lf 107598382910851810972958756) (lf 3260747)) (node (lf 97318121808009) (lf 6376005711) (lf 132507191861423) (lf 3506559))) (node (node (node (lf 4899020805) (lf 98967321215016) (lf 4899020805) (lf 4899020805)) (lf 12148170899) (lf 122060287959250) (lf 141304224653533)) (node (node (lf 117108525670533) (lf 1925334) (lf 117108525670533) (lf 117108525670533)) (lf 1135011022429847708) (lf 1826911) (lf 3195179)) (node (lf 1351717) (lf 119310502125765) (lf 15973761190) (lf 3318163)) (node (lf 1532077) (lf 53331750412361) (lf 141303419363537) (lf 15771762704))) (node (node (node (lf 900812293645844612) (lf 116560312827956) (lf 900812293645844612) (lf 900812293645844612)) (lf 101716973625493) (lf 6376087579) (lf 141304157569248)) (node (node (lf 981886983818403986) (lf 16108052592) (lf 981886983818403986) (lf 981886983818403986)) (lf 1630403) (lf 1585320401457348688) (lf 3473719)) (node (lf 125906229436549) (lf 1695949) (lf 1941613) (lf 3309933)) (node (lf 12685025453) (lf 132505178595473) (lf 1007715) (lf 10469859356)))) (node (node (node (node (lf 1335443) (lf 1294462) (lf 1335443) (lf 1335443)) (lf 16040452239) (lf 14698602707) (lf 1040503)) (node (node (lf 114908697059465) (lf 1925187) (lf 114908697059465) (lf 114908697059465)) (lf 12819325107) (lf 53332555767837) (lf 3195149)) (node (lf 855771900802187406) (lf 125908377182341) (lf 9445746397715736690848) (lf 3227975)) (node (lf 26940786647049) (lf 14832771277) (lf 9298240007368016167116) (lf 3219847))) (node (node (node (lf 11074183301) (lf 15301640227) (lf 11074183301) (lf 11074183301)) (lf 132503030849705) (lf 121510599237829) (lf 68726792364093)) (node (node (lf 1946329093) (lf 13422805064) (lf 1946329093) (lf 1946329093)) (lf 68723570810909) (lf 123709890928845) (lf 3309861)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 125909316706469) (lf 3178833)) (node (lf 828755251310133384) (lf 7449862223) (lf 62129856946281) (lf 9663963152))) (node (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 33538661720085) (lf 123709622509781) (lf 1153060609606779068)) (node (node (lf 270357) (lf 125359358771296) (lf 270357) (lf 270357)) (lf 4094042145) (lf 123710025195735) (lf 3326251)) (node (lf 55528088969221) (lf 119310502109321) (lf 62129454227529) (lf 3473761)) (node (lf 1925295) (lf 62127843418185) (lf 1153054011731837136) (lf 10604478492))) (node (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 828761849185206420) (lf 16846135515) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 1925246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 46734412161093) (lf 1585320401323032608) (lf 3522875)) (node (lf 8412526040113556504708) (lf 1695939) (lf 68727060930637) (lf 3309935)) (node (lf 15906218149) (lf 132506252353741) (lf 811059) (lf 10470015004)))) (node (node (node (node (lf 872488965) (lf 12080930868) (lf 872488965) (lf 872488965)) (lf 62125695688745) (lf 1744981) (lf 1769656)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845856923) (lf 68725718556749) (lf 3293461)) (node (lf 999903581619609742) (lf 8412670172895966150788) (lf 1876195) (lf 3408201)) (node (lf 10920940888539839889416) (lf 15906480325) (lf 1957999) (lf 3441021))) (node (node (node (lf 11208302727) (lf 1335403) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 990910679573217428) (lf 14020088513050138345532)) (node (node (lf 5704425477) (lf 14227955796) (lf 5704425477) (lf 5704425477)) (lf 139100906021045) (lf 123709890863261) (lf 3326247)) (node (lf 303139) (lf 57729259970569) (lf 125909249589412) (lf 3391829)) (node (lf 368675) (lf 14966972615) (lf 13577312605488510992464) (lf 9664225296))) (node (node (node (lf 110510650499207) (lf 11275165736) (lf 110510650499207) (lf 110510650499207)) (lf 11363716796102272647188) (lf 15101272279) (lf 1720444884832141422)) (node (node (lf 155037179543579) (lf 138553498501216) (lf 155037179543579) (lf 155037179543579)) (lf 21475229728) (lf 123710025097375) (lf 3391797)) (node (lf 88255274378863047984037892) (lf 972891882211819656) (lf 893035) (lf 3342691)) (node (lf 3288703013) (lf 53331750363153) (lf 1153054011597390000) (lf 98966515908636))) (node (node (node (lf 112711552868493) (lf 12080627764) (lf 112711552868493) (lf 112711552868493)) (lf 974887) (lf 14967070875) (lf 3293443)) (node (lf 121506840682637) (lf 55530236715013) (lf 141302345490641) (lf 3350935)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 110016382146554406048989228) (lf 3441009)) (node (lf 1433647) (lf 123709085524113) (lf 2056403) (lf 12080889908))))) (node (node (node (node (node (lf 1106053) (lf 1753246) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 8855378520966094717072) (lf 137454121795762)) (node (node (lf 113810124972175) (lf 1753155) (lf 113810124972175) (lf 113810124972175)) (lf 4094124083) (lf 53332555817045) (lf 3457285)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 141302345474257) (lf 3506497)) (node (lf 1384489) (lf 5436448781) (lf 132507057823917) (lf 3359091))) (node (node (node (lf 78582687194285503361908741) (lf 13423108168) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7583703085) (lf 12544200348022960848916) (lf 8523833435)) (node (node (lf 7674638256168252833928) (lf 14362935368) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107771) (lf 105181121517887267174711324) (lf 3490073)) (node (lf 2214830097) (lf 113812943986823) (lf 59930162274341) (lf 3162443)) (node (lf 101716705222823) (lf 8707854109071898083468) (lf 13503584176538449985582) (lf 3383707))) (node (node (node (lf 891803995215036551) (lf 16912769148) (lf 891803995215036551) (lf 891803995215036551)) (lf 3959857203) (lf 122610110881991) (lf 141304224768189)) (node (node (lf 117108525670547) (lf 15034138720) (lf 117108525670547) (lf 117108525670547)) (lf 139100905906333) (lf 139103053652125) (lf 3506473)) (node (lf 1368227) (lf 12101532530700077023240) (lf 15235342503) (lf 3178845)) (node (lf 876603) (lf 16040714383) (lf 13577312604388730732592) (lf 123154966773776))) (node (node (node (lf 110512261177481) (lf 12080144436) (lf 110512261177481) (lf 110512261177481)) (lf 99517816152213) (lf 15101272265) (lf 17249050849)) (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 680003) (lf 1843297) (lf 3359031)) (node (lf 125906229469349) (lf 745551) (lf 1958123) (lf 3506533)) (node (lf 7315234853) (lf 132505178595529) (lf 1007735) (lf 14362574876)))) (node (node (node (node (lf 1204359) (lf 1925278) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 14430150867) (lf 7852564565)) (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 12685107379) (lf 68725718605853) (lf 3547567)) (node (lf 122606352326811) (lf 125907571875973) (lf 8302034753247350751392) (lf 3227973)) (node (lf 26940786663433) (lf 7315628109) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 13221568645) (lf 1753251) (lf 13221568645) (lf 13221568645)) (lf 7583703057) (lf 119311307530437) (lf 16846119099)) (node (node (lf 14161240211) (lf 15772221512) (lf 14161240211) (lf 14161240211)) (lf 4094009373) (lf 139103053766869) (lf 3326235)) (node (lf 794657) (lf 14430101703) (lf 107598678058756990325784612) (lf 3293515)) (node (lf 101716168319113) (lf 7449747535) (lf 16040714415) (lf 3539327))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 12550824083) (lf 118761685926086) (lf 141304224653501)) (node (node (lf 117110136348821) (lf 16107880560) (lf 117110136348821) (lf 117110136348821)) (lf 12819316910) (lf 69825498701915) (lf 3244331)) (node (lf 29140078370853) (lf 110514274869385) (lf 15168225446) (lf 3375457)) (node (lf 1925293) (lf 62127843434569) (lf 141303419363505) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 14362771508) (lf 900812294115631238) (lf 900812294115631238)) (lf 103915996881045) (lf 8255135771) (lf 3162371)) (node (node (lf 981886983952621714) (lf 16912449643) (lf 981886983952621714) (lf 981886983952621714)) (lf 1728707) (lf 12986944728738600452128) (lf 3506487)) (node (lf 6641602578041397330052) (lf 1679555) (lf 68727060930661) (lf 3342701)) (node (lf 15906250925) (lf 123709085556937) (lf 1007699) (lf 15771861020)))) (node (node (node (node (lf 1597587) (lf 11274616867) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 14430134419) (lf 17248755897)) (node (node (lf 97317584773263) (lf 1597547) (lf 97317584773263) (lf 97317584773263)) (lf 12819325083) (lf 68725987057741) (lf 3293453)) (node (lf 999887088878043278) (lf 7822338331541218279556) (lf 9445746396616225063072) (lf 3293511)) (node (lf 57727649128457) (lf 15906513101) (lf 8855504637150434525356) (lf 3375485))) (node (node (node (lf 13221666949) (lf 15302156388) (lf 13221666949) (lf 13221666949)) (lf 132503030849681) (lf 119311307415701) (lf 14020088513050675347548)) (node (node (lf 3557007381) (lf 14363033684) (lf 3557007381) (lf 3557007381)) (lf 68723570745373) (lf 139103322218709) (lf 3211559)) (node (lf 123705863954577) (lf 1646665) (lf 130307497435301) (lf 3211601)) (node (lf 828759099802173576) (lf 14027448519) (lf 62129856946225) (lf 10939924496))) (node (node (node (lf 4899282953) (lf 14362673192) (lf 4899282953) (lf 4899282953)) (lf 11363464594523139899412) (lf 119311441764553) (lf 1139548160517701820)) (node (node (lf 172041) (lf 15033262176) (lf 172041) (lf 172041)) (lf 175925887369248) (lf 123710025195679) (lf 3178801)) (node (lf 55528894341157) (lf 972891882211819716) (lf 62129454227497) (lf 3490145)) (node (lf 1532067) (lf 44535388905489) (lf 1153054011731837104) (lf 10469269532))) (node (node (node (lf 112709673787525) (lf 15772057652) (lf 112709673787525) (lf 112709673787525)) (lf 846776247694688404) (lf 14832853147) (lf 3227907)) (node (node (lf 85837127663781805736230924) (lf 138554572243056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 55530505183301) (lf 141302345490653) (lf 3178813)) (node (lf 1368103) (lf 1794255) (lf 68727060930605) (lf 3342703)) (node (lf 15906349229) (lf 123709085556881) (lf 679987) (lf 1294371)))) (node (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 3288719377) (lf 51132995510293) (lf 2056315)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9224227824150620029082) (lf 51132995575837) (lf 3375385)) (node (lf 999903581552459918) (lf 1630279) (lf 1876069) (lf 3424585)) (node (lf 10920940892388331929608) (lf 13758931085) (lf 69826572574799) (lf 3473789))) (node (node (node (lf 13355786375) (lf 1925283) (lf 13355786375) (lf 13355786375)) (lf 1080961229026295952) (lf 972894631594852500) (lf 114852565098911132447113276)) (node (node (lf 5704687637) (lf 15772319828) (lf 5704687637) (lf 5704687637)) (lf 139100906021021) (lf 139103322218653) (lf 3375401)) (node (lf 319523) (lf 57729796874249) (lf 1062975421309026468) (lf 3424597)) (node (lf 483373) (lf 16040714439) (lf 13577312605488510992432) (lf 13087408144))) (node (node (node (lf 110512261111943) (lf 15771959336) (lf 110512261111943) (lf 110512261111943)) (lf 103916265447603) (lf 14564384969) (lf 1720444884832141406)) (node (node (lf 155037179789339) (lf 15033417824) (lf 155037179789339) (lf 155037179789339)) (lf 175925887369248) (lf 122610245099679) (lf 3424565)) (node (lf 88255274414894044026257412) (lf 972891882211803272) (lf 909419) (lf 3375461)) (node (lf 4094042157) (lf 62127843385361) (lf 1007733) (lf 10469531676))) (node (node (node (lf 918820095555379332) (lf 13422362691) (lf 918820095555379332) (lf 918820095555379332)) (lf 170432221560870) (lf 14698569883) (lf 3326211)) (node (lf 121506572181645) (lf 55531042086981) (lf 141302345490593) (lf 3375425)) (node (lf 11745435815) (lf 1679437) (lf 110016824881924623630434348) (lf 3457393)) (node (lf 3288719399) (lf 132505178546321) (lf 2056371) (lf 1294403))))) (node (node (node (node (node (lf 1204357) (lf 15033679968) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 8855446076609906966672) (lf 8389566565)) (node (node (lf 113811198713999) (lf 1753283) (lf 113811198713999) (lf 113811198713999)) (lf 8254873627) (lf 68725987057755) (lf 3482023)) (node (lf 8117414157133615939724) (lf 125907840344261) (lf 123709622460577) (lf 3522881)) (node (lf 26940786663461) (lf 6241755205) (lf 139104396091597) (lf 3391859))) (node (node (node (lf 9463472261) (lf 14227767331) (lf 9463472261) (lf 9463472261)) (lf 3288670225) (lf 12544308438262509879316) (lf 8523833403)) (node (node (lf 10403094675) (lf 123158724870216) (lf 10403094675) (lf 10403094675)) (lf 4094074925) (lf 123709890978005) (lf 3522841)) (node (lf 6509830173) (lf 14430052551) (lf 107598678076773038304280644) (lf 3195211)) (node (lf 101716168335497) (lf 1695823) (lf 16175194319) (lf 3408255))) (node (node (node (lf 1122313) (lf 1032227) (lf 1122313) (lf 1122313)) (lf 483379) (lf 122609976631495) (lf 139105067180253)) (node (node (lf 117110136283283) (lf 15302574180) (lf 117110136283283) (lf 117110136283283)) (lf 851282596235411612) (lf 8265136760400524181660) (lf 3522857)) (node (lf 1466531) (lf 12101532530700077006856) (lf 16040648871) (lf 3277149)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 141303419363565) (lf 125353990062096))) (node (node (node (lf 756683911430455428) (lf 13087703092) (lf 756683911430455428) (lf 756683911430455428)) (lf 103916265447589) (lf 1008925627905638600) (lf 141304224686305)) (node (node (lf 102815008776339) (lf 15301853284) (lf 102815008776339) (lf 102815008776339)) (lf 811075) (lf 53332690051153) (lf 3408183)) (node (lf 125905424130181) (lf 876623) (lf 1925347) (lf 3539301)) (node (lf 7315365933) (lf 132506252353743) (lf 974947) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 16107421808) (lf 1335431) (lf 1335431)) (lf 12819226767) (lf 14698586323) (lf 7852564533)) (node (node (lf 114908697059469) (lf 15302418532) (lf 114908697059469) (lf 114908697059469)) (lf 12685107355) (lf 53332555767885) (lf 3383707)) (node (lf 122606352326799) (lf 125908377247941) (lf 9445746397716005191840) (lf 3342661)) (node (lf 57727649128487) (lf 100344827939109294114897932) (lf 139104127590573) (lf 3449251))) (node (node (node (lf 11074117765) (lf 15033172003) (lf 11074117765) (lf 11074117765)) (lf 91882494582086001678942224) (lf 121510330785989) (lf 1135045110511911098)) (node (node (lf 945853788618653843) (lf 131954818023496) (lf 945853788618653843) (lf 945853788618653843)) (lf 8389107757) (lf 121510733455517) (lf 3490077)) (node (lf 6509830161) (lf 13893165191) (lf 107598678076771388835266596) (lf 3342667)) (node (lf 828759099802173604) (lf 6375989319) (lf 1080995317913600174) (lf 85771570872336))) (node (node (node (lf 2751602697) (lf 13087604776) (lf 2751602697) (lf 2751602697)) (lf 837768498751226002) (lf 122060287959238) (lf 1153060609606910172)) (node (node (lf 117110136283269) (lf 16913186940) (lf 117110136283269) (lf 117110136283269)) (lf 12819316894) (lf 69825498701903) (lf 3260715)) (node (lf 55528357437477) (lf 119311039013063) (lf 15973531814) (lf 3408225)) (node (lf 1433763) (lf 62128917192783) (lf 141303419347153) (lf 138548129792016))) (node (node (node (lf 900812294115631236) (lf 123157382692916) (lf 900812294115631236) (lf 900812294115631236)) (lf 846777897163571364) (lf 14967087323) (lf 3187075)) (node (node (lf 1286173) (lf 16913358972) (lf 1286173) (lf 1286173)) (lf 1859779) (lf 1585320401457348640) (lf 3522871)) (node (lf 8412526040113757855906) (lf 1794253) (lf 62129722662989) (lf 3211631)) (node (lf 12684992677) (lf 132505178579145) (lf 1007667) (lf 131951865233436)))) (node (node (node (node (lf 873787397950718084) (lf 11275624488) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 14698569875) (lf 2097368)) (node (node (lf 114910844559503) (lf 16107044931) (lf 114910844559503) (lf 114910844559503)) (lf 16845889723) (lf 53332555702301) (lf 3326221)) (node (lf 999903581619609754) (lf 8412634141899923931268) (lf 1859683) (lf 3342663)) (node (lf 10920688686960707141640) (lf 14027432077) (lf 9298240007368015970476) (lf 3391869))) (node (node (node (lf 13221798021) (lf 876579) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 121510330671253) (lf 14020088513050675347516)) (node (node (lf 5704491029) (lf 123159530176596) (lf 5704491029) (lf 5704491029)) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3227943)) (node (lf 123705863938193) (lf 57729796874309) (lf 129757741859012) (lf 3342673)) (node (lf 828759099802157192) (lf 14966989007) (lf 62129856913457) (lf 92368640737296))) (node (node (node (lf 9740205152083120300036) (lf 123156577386536) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11363716799950764785700) (lf 14564384981) (lf 1153060608667254972)) (node (node (lf 270345) (lf 15772418144) (lf 270345) (lf 270345)) (lf 21475328048) (lf 123710025162959) (lf 3244337)) (node (lf 55528894275589) (lf 936859236700815496) (lf 57731139051561) (lf 3514795)) (node (lf 1925307) (lf 62128917192781) (lf 1085498367919390896) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 131953475846196) (lf 95118293082253) (lf 95118293082253)) (lf 846777897163456660) (lf 14967070931) (lf 3252619)) (node (node (lf 88521223397525) (lf 16107159664) (lf 88521223397525) (lf 88521223397525)) (lf 55531042054213) (lf 141302345490649) (lf 3277117)) (node (lf 3154452519) (lf 1925327) (lf 68726792429645) (lf 3375473)) (node (lf 15906218125) (lf 132505178579089) (lf 111830139851395718072385586) (lf 1335454)))) (node (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 7583703087) (lf 64327672045589) (lf 8523849851)) (node (node (lf 7674638247921714299016) (lf 1032259) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1548349) (lf 68725718556701) (lf 3408153)) (node (lf 1318945) (lf 179225630400578) (lf 55531981545509) (lf 3457353)) (node (lf 10920940892388331913224) (lf 15906611405) (lf 69826572574767) (lf 3506557))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 1080961228892078224) (lf 990909030104334484) (lf 14020088509751603462204)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 103915996946589) (lf 139103053717709) (lf 3408169)) (node (lf 417827) (lf 12101532530700077023300) (lf 129757741613220) (lf 3473749)) (node (lf 483375) (lf 13893165199) (lf 111225344864161882050265136) (lf 109960827043856))) (node (node (node (lf 92918464454789) (lf 131952670539816) (lf 92918464454789) (lf 92918464454789)) (lf 101716973740197) (lf 123709622493385) (lf 1720444884832075870)) (node (node (lf 87421711769747) (lf 15301697636) (lf 87421711769747) (lf 87421711769747)) (lf 1597507) (lf 122609976598687) (lf 3473717)) (node (lf 99517413531813) (lf 647245) (lf 876643) (lf 3391845)) (node (lf 3288702989) (lf 62128917192721) (lf 958563) (lf 13087506460))) (node (node (node (lf 918828892453707908) (lf 13423370312) (lf 918828892453707908) (lf 918828892453707908)) (lf 12416622761) (lf 16846119067) (lf 3350935)) (node (lf 121508719730829) (lf 55531042021381) (lf 123709890961617) (lf 3408193)) (node (lf 11342766215) (lf 5436448837) (lf 110016824868412175078228012) (lf 3482023)) (node (lf 7449485359) (lf 132506252353681) (lf 1859795) (lf 1597598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8447dc78f0ea1 0x3240b1827691fb 0x240630f865c91ff 0x17b421149038c26) (w 0x1e6c39f89058c6a 0x1d843b186830d0e 0x15b417b85530a62 0x17a42f6865c920f)) (q (w 0x242e3cc875e9213 0x1714298890d8ef2 0x244605e8258921f 0x1b92489c2430c22) (w 0x245e34e89158f4a 0x1d3c48cc7990f2d 0xe741cc81089237 0x247e0248002923b))) (q (q (w 0x3b2490c2130111 0x248e081810b051e 0x249626d84d506f5 0x10ec01a80c5002d) (w 0x1e943d149278872 0x9d40d682709253 0x24b6185843c9257 0x2d412c492f819e)) (q (w 0x17d42f082a91263 0x21e42c088709267 0x9fc30d493590ee 0x21a4231886a926f) (w 0x24ee3cc86fe9273 0x1d3249ec7930e4d 0x13c449fc7a30f4a 0x1a3c3c285f69283)))) (q (q (q (w 0x250e3c786dc8f0b 0x14b24a2c9150db1 0x1e6439d49478be2 0x1b624a5c74f1293) (w 0xc9c2a6494d8d1e 0x25463ab8754929f 0x24ec36d49538e0a 0x37216ac2d512ab)) (q (w 0x113206ec46d050e 0x1e3c39e4287864e 0x255e26c844a88db 0x10e24acc6890f55) (w 0xca4227495b860a 0x257e0bf804492bb 0x1bf24b0c7a50df9 0x259613e8963922a))) (q (q (w 0x57c0ec496785b6 0x25ae182844092d3 0x25b6241856b0ca9 0x1dda12ac24304a9) (w 0x125c1b4496f8f4a 0x160432b49718912 0x1abe34486ae92e7 0xda4368874b0e59)) (q (w 0x92c1384975838e 0x25e6063801692ef 0x109621285e10855 0x1b4e0e3867f0da5) (w 0xb0c329497b8e5e 0x25fe261843a92fb 0x260625784c106f5 0x13c44c1c95305b5))))) (q (q (q (q (w 0xd641c8835a930b 0x26263cc86da930f 0x262e26285870cad 0x26363a087570dc1) (w 0x90c4c7c42904b6 0x1dfc39f49918c22 0x14b421489938ec6 0x252e4a584f2932b)) (q (w 0x9c24cbc3290899 0x242421449998586 0x25864b087a29337 0x1d024cec94b0855) (w 0x18444c7499f8eae 0x268613f8618931f 0x268e0a181450365 0x19724d2c56b0cad))) (q (q (w 0x18a424049a78c4a 0x26ae258837a9353 0x71a4d6c5f50851 0x25bc3d146d18da2) (w 0x6d24d7c65b12df 0x12f44be49b182fe 0x26d607181149367 0x26de237839906f5)) (q (w 0x39620b80e50901 0x5a4dcc6810dcd 0x3d23ffc7f70ffe 0xc8c45249bb8932) (w 0x74412749bd865a 0x27064b182d8937f 0x1e6a4e1c40d0895 0x18e44a1c2591286)))) (q (q (q (w 0x182c05a84990566 0x26064c08926938b 0x90c4e2861f1165 0x27263c7879a938f) (w 0x21a44bcc0cf12f1 0xe64458843d138e 0x1f84237837b097e 0x514456840d1302)) (q (w 0x8a416a82549397 0x7e40ec42d582a2 0x21440be81a50346 0x191445782a905aa) (w 0x271c45886630c56 0xc3c1cd839d1152 0x21a4302847906f6 0xd400b80c70152))) (q (q (w 0x272c21d84390162 0x270c4c087e10246 0x228c206861b0c2e 0x51417588ad0666) (w 0xb624e3c5450086 0x272e36d86810dfe 0x183c12189cd84b2 0x103c1cf837a939f)) (q (w 0x5b4019843d0882 0x14dc29d81a303e6 0xaa44e788c70612 0x232c0a2886d016a) (w 0x9d24e7c1230c36 0xe4c165835d0056 0x5c1828441097e 0x180c207841106f6)))))) (q (q (q (q (q (w 0x274e239860493a3 0xc1400b837b0496 0x274421e843b0616 0x7240e889d192f2) (w 0x3bc4e7827f0306 0x273e30d88cb028a 0x130418280cb0881 0x103c208837b002e)) (q (w 0x273c3f289d59302 0xdec260896a939f 0x175c335496b881e 0x255412c49d78b32) (w 0x184c114896693b3 0x276e33188d1119a 0x18e44eec61f11a1 0x85c08f82dc93bf))) (q (q (w 0x10f44db843a93c3 0x74423c862e936f 0x24543ca49e383a6 0x187c309863904fa) (w 0x279e265865c93cb 0x1e8c13e85ef0896 0xb6c37e868f0dca 0x1bf416c49e98c26)) (q (w 0x184c4e0827c93d7 0x27b649d87969383 0x1e6435f49ef85b2 0x95c0cc86db13e3) (w 0x27ce0a882290aaa 0x27d6360878f0e01 0x13824fbc39b0b2d 0x46c08983bb08f6)))) (q (q (q (w 0x1814321843a93f3 0x27664ec82dc93f7 0x18124fec3090a75 0x3344b549ff8c5a) (w 0x7240e889d11302 0x186c0a2827f0306 0x24f43b7496b88c6 0x26024e8c5a306d2)) (q (w 0x5141758333081a 0xa0430d4a018086 0x1c72502c1851407 0x28263a88a078f1e) (w 0x28362788a0b868a 0x283e3d4878f0dd1 0x19d2508c65d04fa 0xc3668a138f1a))) (q (q (w 0x14ec0f98596942b 0x7cc0db4a178a6e 0x9da50cc59703da 0x14e429d864d086a) (w 0xb040ec4a1b82ca 0x287e3c786c0943b 0x1ca250ec2bb1439 0x284e1b480031426)) (q (w 0x18ba510c6c1032d 0x92c30280af0536 0x25a64b482729447 0x95a512c313142d) (w 0x1e343944a278486 0x1cec3cc871a9453 0x2702516c33f1457 0x17c0db4a2f8552))))) (q (q (q (q (w 0x1a3c372827c9463 0x28d630989669467 0x12c42404a3782ea 0x9240ec4a3981c6) (w 0x28f6309827c9477 0x14e251fc58d0a6d 0x18ac3024a418b1a 0x764522c24d1487)) (q (w 0x14e41888161002e 0x9c2523c58d0a6e 0x17cc13e4a49853e 0x2936121827c9497) (w 0x2932527c1310235 0xb140ec4a518c26 0x13144d54a53857a 0x164401a83a49357))) (q (q (w 0x29c1bd81d9002e 0x42c08380e301c2 0x3921d2c9ab14a6 0x1cc1bd80170c52) (w 0xe964d583a500f2 0xcc0fc4a558262 0x18ac05381d9002e 0x25c32a810b020e)) (q (w 0xe942008395072e 0x82c044808b14a6 0x14b204bc9ab028a 0x24fc32e43a582a2) (w 0x45414a82cc94af 0x19fc33e4a598236 0x19fe12580ae8cfb 0x27da52dc29f04ed)))) (q (q (q (w 0x6dc29d81ed0ba2 0x27de13f81650a72 0x9f252ec4e50cd5 0x29862118a5f8bea) (w 0x108c531c5f10a4d 0x2996340873b0ebe 0x5140c14a678e36 0x196a535c04314d3)) (q (w 0x1ba434187a90b46 0x184c508827d099e 0x29be178853694db 0x25da538c25f0501) (w 0x23fc00b89778186 0x15540a8819894e7 0x29de101818294eb 0x279e309861f13cd))) (q (q (w 0x11dc53cc6290c09 0x16440ec4a7b89c2 0x194c314862b06f6 0x29f64d58a530cae) (w 0x18e253fc17d0501 0xf642784a818c3e 0x246e48d84f29507 0x155c2964a858c6a)) (q (w 0x1e5431c4a8782a2 0x2a2e4a982d89513 0x1a2437082ab1225 0x1e6c31a4a8d8e82) (w 0x2a3e213873d0d06 0x2732548c9ef0c71 0x2f4121812d0556 0x9f2549c60910e2))))))) (q (q (q (q (q (q (w 0x2f412184270bd2 0x1cf43ca868f0dca 0x13ca54ac79b0d06 0x4b44348a9787b2) (w 0x1d3c54a886d064e 0x2a4a54ac7970d02 0x18d42b5856d0a72 0x2a4e2488609152a)) (q (w 0x17541da858b06f5 0x185a2c5c2eb0bb2 0x4c40514a9588ae 0x2a6e11482da9533) (w 0x118c1a785d9117d 0x80c0d28182953b 0x2a864f68636953f 0x90c09682ab1381))) (q (q (w 0x60c13f886d1547 0x672552c175028a 0x1a243628aa78452 0x15641ec83450e42) (w 0x2334555c0551553 0x5f4556c5d910aa 0x22941da8aa50406 0x234445a84630666)) (q (w 0x10c0ba831d05d6 0x18da552c6170a8e 0x1d5c3904aaf8aea 0x18da559c6c51563) (w 0x2a8c4354ab58b6a 0x270255bc17504fe 0x1f8c30282b10482 0x46c08e813108fe)))) (q (q (q (w 0xe541bd84031006 0x82410185d90baa 0x51427281830416 0x45a55cc8bd02ea) (w 0x1a343534abb8262 0x22fa55ec0d90d4f 0xbac0968aa91572 0x151c0218175063a)) (q (w 0x2adc42980550a8a 0x110c22288c31146 0x2a94193832d152a 0x21da552c6190c2e) (w 0x2ade2b5856d0baa 0x1f6a55cc2f70845 0xf242794abf816e 0x1a042ec874f1583))) (q (q (w 0x18d4549879710ee 0x2adc30f812d1527 0x9fc0d181a510f6 0x15142a381750c32) (w 0x2a4a55bc4910c12 0x69429c812d0ad6 0x21c430f86190346 0x15142a3817510f6)) (q (w 0x2a4e55b84910c12 0x109455bc46d0f35 0x14ec2b582f10c6a 0x109a561c6090a72) (w 0x1e6c3a086390bda 0x1b7437086830d12 0x182415589130e83 0x2b1e05e8491158b))))) (q (q (q (q (w 0xa549c9a11526 0x2b2e33b8ac98cea 0x239a3a0c6090e81 0x17bc0a581511586) (w 0xaac3a0825904aa 0x109a566c4910c12 0x1e6c2fa86830e7a 0x18243a0863904b2)) (q (w 0x10945158340959f 0x1514566886295a3 0x2b3655280bd1526 0x15ac2b68537118d) (w 0x66c4f8873a95a7 0x27c617b8557084a 0x124456ac2ab159d 0x2b3430f8aa5017a))) (q (q (w 0xcfc1e485d2959b 0x15ac2b6852310be 0x1a0c38d879b0c6a 0x109439d873d0d02) (w 0x52c561885905ee 0x11fc0574ad78c12 0x5ac30280170c5e 0x74c0e8825f04d6)) (q (w 0x5140c1828115b3 0x110c56dc6190c62 0xbac561861708ce 0x106c2a2804309ca) (w 0xcd45528a930922 0x1544f84add8c3e 0x17641ca859895bf 0x2aac4714ae18baa)))) (q (q (q (w 0x2b7c42f4ae390b2 0x80c5708ae3120e 0x2b740c181c903a6 0x10c0ba8145063a) (w 0x124430486310a8e 0x2b42483caa51526 0x14ec2ec82f10792 0x80c5548ad911ee)) (q (w 0x110c4f8818311ce 0x15430b861908ce 0xbac483886310f6 0x5d40a284e5063a) (w 0x18c42a285470086 0x2a9454984910836 0x362483c335159a 0x218c02a8ad1825a))) (q (q (w 0x2b7430f8ac295bb 0x109439d86810d3e 0x2b0e248853b05e2 0x2b4256fc5570685) (w 0x2b82572c0550d3e 0x60c57181c90406 0x2b9e0ba814511c2 0x2b9456e861f15ad)) (q (w 0x109439d86810d3e 0x52c5618ae705ee 0x151c021831d120e 0x2a4c24886310a8a) (w 0x15b45424907954a 0x4b4570885f07b2 0x187c0c181c90406 0x18c40a2885d10c6)))))) (q (q (q (q (q (w 0x297e2f48a5e950b 0x1a04372873b0846 0x1c6438d8ac38d1e 0x2a1402a85570686) (w 0x18c40ba8ae705ee 0x14e2542c4910c12 0x187c31a856b15b6 0x15ac178890495af)) (q (w 0x60c56c85390a76 0x1cec3cb8ad710f6 0x12443048631028a 0x165c1e485d895bb) (w 0x14ec178839b0682 0x7240e982030a72 0xc74175818315b6 0x3543188043028a))) (q (q (w 0x110c56e86810e36 0x1394175861708ce 0x241c19a841b0a8a 0x2a945498acd150a) (w 0x186418e80430a8e 0x21a4193886c920f 0x2b4e56988cc950b 0x106c27284670696)) (q (w 0x22a42b688ae95b7 0x151456d832715cb 0x74c1018ae10c2e 0x2a4c48381830392) (w 0x18c40218145154a 0x4b454d4adb8a8e 0x2ba642888af15cf 0x2bae0968a9b10a9)))) (q (q (q (w 0x1bfc5748327119a 0x2b6c31a87970d02 0x7240e9820315c2 0x10c0a2861f0306) (w 0x124430486310a8e 0x2b6e5528a93120e 0x22cc570c32711a1 0x2b6e4838adb15db)) (q (w 0x2b4577c11d1009 0xdbc270862f0c0a 0x97c0b58597002e 0xd3c29b853b0bb2) (w 0xbac23383230696 0x2bc620d863109ca 0xbc4530c73d14c1 0x1a0429d86830dce))) (q (q (w 0x2b7456c86130f36 0x80c578844315ae 0x7440e9820b0412 0x2bb454281830392) (w 0x241c30b861915b6 0x18242488a93159a 0x5d40a282eb154a 0x18c42a285470086)) (q (w 0x1a0c3728a60920f 0x29863ca879b0d1e 0x5ac542c3910629 0x18d42b585390bae) (w 0x182420d82f114c2 0xdec2098ad89527 0x2a4c29b853b0b06 0x74c30f86310c26))))) (q (q (q (q (w 0x132c204844a9527 0x1d3c39e84ef0846 0x1e5c3cd86810d06 0x60c5498280954b) (w 0x2a4e2488175028a 0x175c542c0371509 0x104c4ff4acd8a72 0x2b36566853695af)) (q (w 0x19ac0a28a771525 0x2b7a53bc4e50c62 0xbdc4384a9380aa 0x2f456a4ad990d2) (w 0x175c3a88ac095ab 0x18d438e856b0d06 0x1542ab8aa50686 0x2b062488609063a))) (q (q (w 0x2b6e15286d30ee9 0x270456eca6d055e 0x2b7e30f881510b6 0x20cc46f8add0c71) (w 0x187c56f8ac1154a 0x16c409684910c12 0x2b762b585d6954b 0x13cc31a8af18792)) (q (w 0x1a0c3a7879b15e7 0x182439d873d0d02 0x88456d473d8922 0x208c4f489c114da) (w 0x17d456f8aa51156 0x124430484230812 0x187c096873d0b62 0x2b6e265844a954b)))) (q (q (q (w 0x10242f485f51422 0x1d343ca8af295bf 0x2bd6248860915e7 0xc3b787930ce1) (w 0x4fc267855d0b46 0x184c13e865d0cb6 0x1a3c37287a315ef 0x2b7c21380bb15ea)) (q (w 0x80c39e8aa505c2 0xbac53b818303f6 0x151c0218175028a 0xcb4193861f0a8a) (w 0x16c409684910c12 0x185427286310cd6 0x14ec56c4a77920e 0x17d42118aa585e2))) (q (q (w 0x184c34786e504fa 0x68c0d2873d15ea 0x5d456a8a7704fe 0xc9c30f85450a8e) (w 0x19ac09684910c12 0x29de27289070c62 0xda43cb83890c69 0x19dc37f87290d02)) (q (w 0x168433a84cd05b6 0x196c32e81c103fe 0x2ec3d18af70006 0x1cf457a84270d1e) (w 0x4b424886090c3e 0x17d409f82e10b62 0x29220e0c61304fa 0x109c31c83898162)))))))) (q (q (q (q (q (q (q (w 0x14fc39d879715b2 0x60c37f81a10d02 0x85c10185d105b6 0x9f412085f50382) (w 0x4b43048175028a 0xbc427286310cd6 0x184c30f849115aa 0x2bd410b82da8343)) (q (w 0x1543f041c18dfa 0x1b940d0453f8fb2 0x19ac09681c10d1e 0x10c30f84e50c62) (w 0x1b020d0c3270a8e 0x1b1a2e8c4f311f6 0x1a3437746c78d1a 0x85c37f82da91f7))) (q (q (w 0x1cec39e8a498d02 0x1b9413e85f50846 0x5d430981c10d1e 0x19ac09686090a8e) (w 0x12440d084e50c62 0x28241a041a18c3e 0x92c00b4ad589e6 0x2bd613888ff15bf)) (q (w 0x68257cc17d03b1 0xd120d0c90714ee 0x15453bc3d90ab2 0x2f4121825a95f7) (w 0x1b8e34686e295fb 0x2bfe17f82f91151 0xc5250aca15038d 0x14e429d802d0736)))) (q (q (q (w 0x60a580c16513ee 0xdbc302862f03a2 0x5c18a84150496 0xbac29b8539006e) (w 0x13ca581c043028a 0x17440cb4b059412 0x1f3411383db0ba3 0x2c1e09680551552)) (q (w 0x8a402783df0ba1 0x4b458388af0f7e 0xc541b88b028ba3 0x14dc29c803702ca) (w 0x2c40574b0385d6 0xdec096847f01b2 0x15453b88f70b06 0x1a7c38d88b310c6))) (q (q (w 0x187431a87970d02 0x5c20a824b0c0a 0x51418e82eb02d6 0x11fe2b585630086) (w 0x1543e883db15a9 0x22cc431809f025a 0x82c10185970b9e 0xb401881830392)) (q (w 0x14ec178839b062a 0x2c0c2b18b0108fe 0x10c0a2831d05d6 0x2aa443b447f8c62) (w 0x1d0412c4aa980aa 0x2b1605e8ac48e83 0x21ea56ac6090e81 0x15140d0847f158e))))) (q (q (q (q (w 0x182419683270836 0x10aa23fc9070922 0x154c1ec82f7145a 0x28b645988f711ce) (w 0x2a3a581c6cd038d 0x2a3e30485ef0bea 0x1824193831d1459 0x17ac2934a2d8922)) (q (w 0x175c39e856b1613 0x15419e88630476 0x1f4434f876301b2 0xf241ed86810d0e) (w 0x10ac4ce873b0e7e 0x28b445988e705ee 0x18241938547025a 0x155c471442b8922))) (q (q (w 0x15453b8343145b 0x2c3608f80d89617 0x10aa587c72906d1 0x762215c47f0342) (w 0x2bd4588c2bf0572 0x58c56f4af584fe 0x18fa56fc27704e2 0x2c443f94b1393da)) (q (w 0xa444b44b1591e6 0x2b7a148c5690bfa 0xbac0be827f162a 0x18e24b4c043028a) (w 0x1cec3cb84230bda 0xd0c38d8b158d02 0x218c17b855700aa 0xa7c30488b311ce)))) (q (q (q (w 0x1df258bc491063a 0x2c663a9877d8efe 0xcfa58dc4f30b8a 0xbdc2a984f31412) (w 0x2c7e42c8b1d87b2 0x60c09682031581 0x52c47b82770c2a 0x17c431a852d0ada)) (q (w 0x1d7c3cb84230bda 0xd0c38d86810e76 0x218c17b855700aa 0x25a458b88b311ce) (w 0x151c0218145063a 0x2c42488609064e 0x10ac0d0887b016e 0x686483847f158e))) (q (q (w 0x10ae17b8553067d 0x11fe47c866311ed 0x239c23f8b1d1165 0x2a7c2ec4969825a) (w 0x155c4314ac1828a 0x21ec38e89a1067e 0x26743a880bd0d06 0x2c5e17b860d09e6)) (q (w 0x2c5c47b83c91581 0x239c30c812d163a 0x10c18e89691166 0x2c5e2fe827492d3) (w 0x21ec590c2c312fa 0x66c05880bd0296 0x1a2435186c501b2 0xd0c38f87210d0e)))))) (q (q (q (q (q (w 0x5f443180550aae 0x1fcc17b8a7d025a 0xbac47c88f311ce 0x120c0ba8145063a) (w 0x17a42144b238926 0x1a04372873b04fa 0x2c9638c871b0d1e 0x22ca593c3d90855)) (q (w 0x2c8e19683271646 0x21ec594c27f15bd 0x2c92595c0b1017a 0x294c59584290bea) (w 0x23cc3f9886302fa 0x1a0439d8aab11f2 0xbdc1ec842b0e36 0x5d40a2831d05d6))) (q (q (w 0x22cc23f860d0086 0x25a42498b2311ce 0x29124b4c3270a8e 0x58400b81d9082a) (w 0x124c4ce4a4582ce 0x21ec08486110fe6 0xc430282490532 0xdec18a8413006a)) (q (w 0x16341788b2b03b2 0x193432586410b1e 0x5f452285390a76 0x22cc1ec8aab10c6) (w 0xbac23f812d11e6 0x10c0ba8145063a 0x23e419683270a8a 0x2672591c41b12d2)))) (q (q (q (w 0xbc424988f707b2 0x1fcc30880bd0b02 0x29f443d85390a76 0x5140be89a10346) (w 0x2cae09688f30c32 0x14e42c08aab11ed 0x1a7a596c175063a 0x364597c6db0f32)) (q (w 0x160454285369663 0x2cb455588f71582 0x22cc30c8b2b10c6 0xbac4b488f91646) (w 0x151c0218175063a 0xcb4193841b0a8a 0x99c0f7816c92d3 0xdc18a83990cae))) (q (q (w 0x68c5384a858a6e 0xe4c04f8b0694e3 0x2c1e32b85d50906 0x2c8e298890b0e35) (w 0x183417b85571616 0x2c1c2b5858711c6 0x52c0b8802b005e 0x16345424b079556)) (q (w 0xf7c2a9890e9657 0x2c1c3db885f045a 0xac30682f7013e 0x5c4571820b0406) (w 0x19241d1839503b2 0x5142b585910b0e 0x18ac2b4814b02ea 0x15405b89f08c93))))) (q (q (q (q (w 0x2b8c58e885f0fde 0x120c4d583930ba6 0x5ba487c31d05d6 0x195c583c26703de) (w 0xdec5958649121e 0x29c430286290ad2 0x51418e82eb025a 0x68c0a5841b02ea)) (q (w 0x27d457446498c32 0x22bc2aa82290332 0x2cac2c388a9121f 0x29c4302862906f6) (w 0x22b40a58175028a 0x2cae30c81a310a2 0x131c1c985d3121d 0x194432b86291356))) (q (q (w 0x2cac5428b071152 0x68c32488ad10a2 0xbac30b86190886 0x151c0ba814509ca) (w 0xcb4193841b0a8a 0x8a453a44c78296 0x1c8c363819a8ba7 0x96a324cb0b0aae)) (q (w 0x243e36d873b135a 0x2f406c869f0d02 0x29d602a8aa90c22 0x27a2487c611121d) (w 0x2a1642888af0452 0xe441ce806b013d 0x2ac419f4aa9806e 0x66c1e486c505ee)))) (q (q (q (w 0xac0178557013e 0x2aa429b817115c6 0x2aac4f482270f9a 0x52c0968a8500aa) (w 0x4c43ec4b2b863a 0xbc58e809b0926 0x14dc0b88ae30056 0x8b43fc87b71552)) (q (w 0x2a14595885f13d2 0x60c0e4820b0406 0x18142b4862906f6 0x1514021814505d6) (w 0x18540d08969065a 0x198c0d1812d14e2 0xc740ba8327098e 0x2c7e58f885093d3))) (q (q (w 0x109c595c0b70fc1 0x1e64456873b1356 0x18342aa81990d7e 0x2c7c55582291152) (w 0x120c096831d05d6 0x2cce05b87ee965b 0x238c02a89ab13e2 0x2cb4457885f11d6)) (q (w 0x14dc58386550906 0x17ec20a8017006e 0x51417589e90812 0x68c19685450086) (w 0xc9c0a584c70cc6 0x242c35f49e982ea 0x155c0cd853113e3 0x238c02a860d05ee))))))) (q (q (q (q (q (q (w 0x10aa583c8af10be 0x183417b85531646 0x1e0a591cae307b2 0xf7c38385c50d1a) (w 0x1efc57482290aaa 0x2c1c59188511152 0x60c1058203013e 0xac017858d072a)) (q (w 0x1054209801706f6 0x158c2b586410c0a 0xbac0d18a7113d2 0x10c0ba8145063a) (w 0x52c19683270a8a 0x25924f4c4c70cc6 0x904538cae90c26 0x5d43208605160f))) (q (q (w 0x2c1e0ba8b069647 0xcc2148a6f02e1 0x21a439d82710162 0x178c2fa82430d02) (w 0x2ba453881c90dfe 0x2c1c30286450306 0x198c0ba81451646 0x5c06f8138960f)) (q (w 0x9c2591c0371552 0x14dc0b8816f0066 0x1fe408d811d1646 0x1904322862906f6) (w 0x5be42e84e50c0a 0x1edc3ec8a4f0ff1 0xb6c279822d0926 0x1b9434786fd0e9a)))) (q (q (q (w 0x184c0b7824104fa 0x72410582090406 0x5be0ba81450306 0x5ba591c02b00d5) (w 0x5d418e812d1556 0x110c58383d9088a 0x25a426389e90c36 0x1514193832d0342)) (q (w 0x9c20b7c2eb0086 0xbdc3244b0783de 0x1812324c05515c6 0x5ac3208183137e) (w 0x51400380370a6e 0x29d40f98a6e937f 0x29be0a5864902da 0x2aa43f784930ba1))) (q (q (w 0xdec10582030186 0x18a40c1853704e2 0x92c30286410c8a 0x19244df801714de) (w 0x22bc42f88eb025a 0x51418e82eb02de 0xc9c2a2804302ea 0x131c331814b065a)) (q (w 0x5be4f4861b0886 0x57c1258a4303b1 0x29344dc890e8c93 0x192443b890f817a) (w 0x291430988e305ee 0x5d40a288af11d6 0x292a4dcc17d0296 0x1b943af852d0bce))))) (q (q (q (q (w 0x1c6438d868f0d02 0x179e30685530856 0x179c4388613121d 0x184c4a2827c8bcf) (w 0x243e308824315fa 0xf640ba85e715b2 0x251648788688bcf 0xdc42b183150a6d)) (q (w 0x179c4a249bf948a 0x15a430245e782ea 0x26fc2f3824b0c92 0xc7417580171372) (w 0x106c2a28043028a 0x25160be814b064e 0x179c487c90f10ed 0x5bc4a2816302ce))) (q (q (w 0x198c4f4861b0886 0x5d418e814b098e 0x5be0d08969064e 0x131e30880bd04b5) (w 0x1d3434786e51479 0x1204241812d09e6 0x18ac30282410532 0x161c1e481d906f6)) (q (w 0x17542ec85630b12 0x18642228443034a 0xbac48786630c2e 0x112a487c175028a) (w 0x132c32989458c2a 0x17f427984f10906 0x132c4cd49b98c06 0x1854457844b0672)))) (q (q (q (w 0x29f43f7499b8cc6 0x266c32885d90ac6 0x17f430189b90792 0x7642c587ee9337) (w 0x15a4314862b14fa 0xbac30b84430c0a 0x10a42f6865a8b17 0x8bc17b81ff137f)) (q (w 0x19bc35886d502b6 0x225c02880030cda 0x266c2c58663115e 0x11c00e8217036e) (w 0x1d343d480d905b6 0x1a0c34e86fd0e72 0xa9c37286e90d1e 0x270413e829f0552))) (q (q (w 0x61417586130486 0x4b405e86110276 0x243c0b78175028a 0xcb40d0896902fa) (w 0x162e2a38545064e 0x24d456c860d1339 0xf2424980b70b02 0x69456087db0baa)) (q (w 0x198c096861914fa 0xbac2c5887510ee 0xc9c2a38043028a 0x162e0be81a1065a) (w 0xb64120829f04dd 0x1a0c372870104fa 0x184c34e86a10d1e 0x2b7c16187ee921f)))))) (q (q (q (q (q (w 0x18124cdc0b1016e 0x8dc0ec862b0492 0x11c02881b70f9a 0x4b4487899b01b2) (w 0x186c45788eb0886 0x162c4d0827f0cc6 0x10c0ba814505d6 0x6844b483270a8a)) (q (w 0x18122c5c17d02de 0x27024cdc26f0c8a 0x290e0ba89e9853e 0x2b7c10b8029036d) (w 0x5141758a43146e 0x92c00b812d0086 0x514175899b0482 0x25c52c4a378086))) (q (q (w 0x290e3bf871e812f 0x4c404b4a458d46 0x25404881b6812f 0xbc429d87e88123) (w 0x10ac27983410926 0x1a84341875107b2 0x25635186870e3e 0x1b9404a8a5110d1)) (q (w 0x2afa04ac69d0d1e 0x25406c4687817a 0xa4c08b40958d0e 0x76431586050532) (w 0x25402381b7046e 0x139404480970122 0x10c2d8812d02ea 0x22618e814505d6)))) (q (q (q (w 0x181414c82930239 0x2ac12740918c56 0x2f41218b248157 0xf6430682f70856) (w 0x1c7e3df87c70f72 0x1c7c11b807b03f1 0x1914314853906f6 0x47405586050c82)) (q (w 0x22404882cd03b2 0x51451b82eb02ea 0x1dc0fc407b863a 0x6dc023809514a6) (w 0x85c4b34089846e 0x17c0db80918c26 0x1814120824d002e 0xbac04481d90c56))) (q (q (w 0x24404f4089863a 0x5c1d1839500be 0x5140e5824d0b2a 0x24612085b102ea) (w 0x2ac2c8848106f5 0x1904302809103b2 0x51417580890c96 0x5f4045854502ea)) (q (w 0xa640ec40898086 0x19042c784810c0a 0x291c29c837b0c96 0x244044871e8123) (w 0x10c096817500f6 0x15140be8a3705d6 0x1fb203dc31d028a 0xaa4055880d1576))))) (q (q (q (q (w 0xb3430282431382 0x75c2b488750f96 0x28dc096817500f6 0x1ee0a2854502fa) (w 0x22643a82431469 0x21c4341871d0855 0xb6c121870110d2 0x291406c41cb946a)) (q (w 0x22404881ca83af 0x4b403d822d07be 0x186c2228443146e 0x5d40a2831d05d6) (w 0xcb419385450086 0x2c9c0ad407b82fa 0x19bc34886b100ae 0x4ec17080030cda))) (q (q (w 0x1ce406c84c70852 0x1a3c34e86d90e32 0x28d43728225045a 0x184405e8243149a) (w 0x25c3fd40898c26 0x106c272803901a2 0x10c0a280170b62 0x1f6a048c87505d6)) (q (w 0x22c0988b1d0926 0xc4404f80a510e2 0xc7403a80910722 0x10c0968145002e) (w 0x72a03ac86905d6 0x1d43dc822d1482 0x21d4434837b07b2 0x4b40ba831d0112)))) (q (q (q (w 0x10c0a280170032 0x102420a841305d6 0xcb419385450896 0x22203ac17d030a) (w 0x90c0ab8a110bda 0x184c43488a9025a 0x9f42f7865c8123 0x1a3c068c6e50f46)) (q (w 0x4b4278874d0397 0x19161ec85918c26 0x5d418e85e70122 0x1efa048c4cb064e) (w 0x27c2c883d907be 0x10041bd84dd0116 0x29042b183150062 0x132c04885390a76))) (q (q (w 0x69c13f861500ea 0x1394175807b034a 0x106c2a2804302ea 0x6140b7832d064e) (w 0x25a42c585b102fa 0x28bc3f040758342 0x22b44348a7d0486 0x285203dc175028a)) (q (w 0xa8415487d50fd6 0x2704172821f044a 0x2261218089146a 0x1f6c249894b0849) (w 0x12c0444091954a 0xf643438091012a 0x194412189e88113 0x29f42b1856910ea))))))))) (q (q (q (q (q (q (q (q (w 0x2684096807b0112 0x6140be858b00ea 0x5d40a2831d05d6 0x25a419683270a8a) (w 0x1eda03ac16f0342 0x28d4116811b0262 0x90451a407b8486 0x3dc3db8275045a)) (q (w 0xb0c08d811d0262 0x2aac3fc807b1096 0x109203dc31d025a 0x1d3c17886810e76) (w 0x2dc58f84f30a76 0x4b455587d90926 0x1c0416d408987b2 0x1644265807a8123))) (q (q (w 0x2240c1820b0412 0x10c0ba8145063a 0x25a41ec83270a8a 0x1ee03a816f0342) (w 0x22602a80510f6d 0x25608f811b1001 0x247a2c5c8fd09e5 0x1ca40ce86770cea)) (q (w 0x133c45483690aaa 0x19741be8a41099a 0x18a43d186c106f6 0x1c04302868f0d06) (w 0x184c12085ef0dfa 0x21f42d88a7115d2 0x8a441188ad1156 0x163c29c45e790a2)))) (q (q (q (w 0x179e0ba85e68e3f 0xa0416180f704e9 0x186c53581d101d6 0x180c20a84130886) (w 0xbac08d811d0bce 0x1d40b7832d0a8a 0x1ec19381a112d2 0x3ac105818281d7)) (q (w 0x3ae03a8043028a 0x10c0a282090305 0x11142238a848bcf 0x16c40ba85e701d6) (w 0x1ec0d08969025a 0x1ec4008075064e 0x1a343ac407b864e 0x9f414f86ef1372))) (q (q (w 0x3ae12086131382 0x111e1bd86290c0a 0x80c04a85d50b0e 0x5140c1820b0412) (w 0x186456083c902ea 0x111422188ad0cc6 0xbac45786630c2e 0xc9c2a285470086)) (q (w 0x245c06c4095865a 0x27022f3c0bd149a 0x36412080b114b6 0x179c43b890f1336) (w 0x217c096861300aa 0x1bbe0ba86190cc6 0x2dc3f789ab1641 0xbe457b47cb8162))))) (q (q (q (q (w 0x178c2f785f50852 0x1b943d1873b04fa 0x1a7434f868f0d02 0xa0409687cb01b2) (w 0x217c02a8613112e 0x181409680ea8f97 0xf242c3837b0c52 0x18543e58ac10baa)) (q (w 0xcb42a3817505d6 0x60c10181fb03a6 0x2543778043028a 0x25a40b7807500f6) (w 0x342075c5450342 0x121450940d18c26 0x1d3406c84ef0176 0xf2c068868f0d3a))) (q (q (w 0x1bbe096859107a2 0x20fc42f805515b6 0x185c331889711d2 0x25a404a817501d6) (w 0x3ae03a807b0342 0x1e8c13e85ef15ed 0x2c2c38c868f0dca 0x225c42f82f70c26)) (q (w 0x64520866315c6 0x110c00b837b0c2e 0x7ec07584150826 0x1ec04a818303a6) (w 0xc74175816f00ea 0x15140218175028a 0x1d60d08969065a 0x105407480a71445)))) (q (q (q (w 0x2bdc08e8019002e 0x5140fd820b0412 0x5d4309827d0bde 0x2564a4869e80f7) (w 0x2ec02580d90852 0x1cec247842281d3 0x1bfc394868106d2 0x7fc33a82db0cee)) (q (w 0xbdc0748af70006 0x1ec0c18b0111ca 0x17bc2fa88790cb6 0x133426788110bc6) (w 0x34413e8a4d0996 0x5d40a286e50f46 0x23bc47688b10836 0x184c096889b1086))) (q (q (w 0x19bc336800281d7 0x2dc15b86f502df 0x90c123889b1086 0x218458088e48deb) (w 0x364214805505ee 0x17d412188790dea 0x23bc458841b0bc6 0xcdc20e84f28deb)) (q (w 0x1540cd80d90f97 0x131c43c8b0110c2 0xbdc472853b0296 0x23bc458841b05e2) (w 0x2044071811c921f 0x82c10486ef0996 0x21840c1837b00aa 0x5145668b010b06)))))) (q (q (q (q (q (w 0x23b4458841b02ea 0x1bbe44d884311de 0x23945498b2910c1 0x2c405b87f10dde) (w 0x10c0a2831d05d6 0x9fc53946ef9162 0x124c43087f1122f 0x1bbc06c842500aa)) (q (w 0x22c4021814505d6 0x25140db46ef825a 0x102448488610996 0x10a402380550296) (w 0x184405e85e7098e 0x1ea448786ef10f2 0xbac13e86e90d06 0x184c09688b102ea))) (q (q (w 0x1bd417c80e88dd3 0xa7c37485e30bea 0xb6c16c821703ba 0x1bf438c87390e9a) (w 0x1a3c34e86bd0db2 0x151c02182eb01d6 0xc9c458832d0a8a 0x3a64b4812d11ea)) (q (w 0x38c083808f0229 0x124c40887f10262 0x100c1bd84cb0906 0xf241ca859109e6) (w 0x85c14f85d50bb2 0x1bf43a682db05b2 0x4b447784e505d6 0x268403d8182811f)))) (q (q (q (w 0x2934265881110f2 0x1a3c37287a301a2 0xbac30980e9011e 0x151c0218175028a) (w 0x23bc19683270a8a 0x23e4b488f51136 0xa9c150821f1429 0x179c4e08a350096)) (q (w 0x218413f88790486 0x19ac0968aab0c32 0x22c40ba84e5063a 0x226c42188ed064e) (w 0x25a4309808f0b62 0xb7203ac1a100ea 0x1d4467408f8dfe 0x3ae3bf86c281d3))) (q (q (w 0x4fc26341a18d46 0x24540e044038276 0x2344335861304fa 0x175a0e0c12d09ca) (w 0x15ac569873b1492 0x7042fa8a8f084e 0xd2c1a7812d13ba 0x139413f861b08ce)) (q (w 0x106c2a2854702ea 0x2b1c43684910c12 0x1ba603a80e9120e 0x1a0446686ff1535) (w 0x17d4213873b0e7a 0x4b424886090bde 0x1bd648f80d88ddf 0x80c37789dd0381))))) (q (q (q (q (w 0x514374818310aa 0x241c2a3804302ea 0x60a0e0c07501d2 0x277a374c14515ea) (w 0x2852377c7970c12 0x1bbc39ec2af054a 0x232441588850922 0x1bfc39e82d88ddf)) (q (w 0x7ec09686ef0d02 0x2ec05b87e50dd2 0x2b1c43681c10162 0x221441588c91196) (w 0x3a403a804305d6 0x19dc00e8ac881d3 0x71c36c86cd15fa 0xa84153821f0d1e))) (q (q (w 0x179c4e08a350dca 0x1844309824304fa 0x179e071837a8383 0x1c04366c78f0d41) (w 0x23440e088cc8ddf 0x5d4442882b1192 0x1d0a39ec12d0cc6 0x13ca346c4270d1a)) (q (w 0x1bfc3a782db0b72 0x109c32d873b0d02 0x184c13e85e30bde 0x2334468812d02ea) (w 0x124c074866300ea 0x297c3d186e5016e 0x65a3cbc6e502ea 0x1bd402b490f8296)))) (q (q (q (w 0x19bc33b86910cea 0xf7c1b487250e52 0xce426784cd07ae 0x109427784f3003e) (w 0x1a7439c874d01b2 0x124c05b87970d1e 0x23244158885025a 0x198c03a88cd11a2)) (q (w 0x13c487467581d2 0x4c407b87c304ea 0x1b04402811b023a 0x26f4120868314f6) (w 0x276c10582090e02 0x60c5758aab0452 0x1f94161891710aa 0x1cf443688cd0cea))) (q (q (w 0xc741758663025a 0x10c0ba814509ca 0x19d603a80e90a8a 0x1a0c027814b1441) (w 0x3dc38087c304ea 0x27e408e8aeb0262 0x26ac32985fd14f6 0x232c27282eb0586)) (q (w 0x1c1a07bc8550452 0x2bac2f185f50d1a 0x2dc468861304fa 0x82407b87e50926) (w 0x5144d081830416 0x234207bc04302ea 0x201407b886d0382 0x5d4442882b1192))))))) (q (q (q (q (q (q (w 0x185c23383230a8a 0x106c03a80e90cea 0x3a6372812d09ca 0x233207bc145153d) (w 0x10c07480f70bb2 0x119c1a786190a8e 0x106c03a86750c2e 0x24ec39d40e989ca)) (q (w 0x2bac13f886c8cef 0x20ac46488cd0382 0x1764468812d110a 0x119c1a7804301ee) (w 0x151c272841b0c2e 0x1864074868f0dfa 0x1d60ba80750cea 0x22d4074c4630665))) (q (q (w 0x2ab44de41c185d6 0xd3e18e83b5065a 0x17542c383c9088d 0x214c55588bf0bb2) (w 0x2a5422188a31186 0xbac1a781c1064e 0x151c0218175063a 0x185c30c80750a8a)) (q (w 0x74c101817d025a 0x19d602580d8888f 0x176454e83b50665 0x22d2346c2eb0b62) (w 0x1f8a37ac32708c6 0x230c394c9c10552 0x4b4196824314fa 0xbac45e846710d6)))) (q (q (q (w 0x111c0ba814509ca 0x9fc03a86170dea 0x2a64402473b8c32 0x8b415487c30fca) (w 0x90c4688a351382 0x21b409683bf076a 0x5d439d84570382 0x9fc03a86170086)) (q (w 0x70630c81a7034a 0x1ca2346c68d1199 0x230c53e812d0486 0xcb454a88bd10d6) (w 0x9fc0d281c10d1a 0x10c0ba814505d6 0x186430b80750a8e 0x5142238183088e))) (q (q (w 0x28cc38c41a58086 0x90c02a861314ee 0x215443688a511a2 0x29541be84008383) (w 0x13343a28803094a 0x1644279866f0996 0x1f041ec874d0d92 0x271c34787e3038e)) (q (w 0xaa4150822d043e 0xc9c19686e5054e 0x22d413e89c1146a 0xa04309824302fa) (w 0x5d40a284e505d6 0x22ec41386310086 0x198c45f88c3117a 0x21ac0d28615025a))))) (q (q (q (q (w 0xc9c451440180ea 0x214c223caab116a 0x5d418e840104fe 0x1d40d28663117e) (w 0x25c4151897a8803 0x87c14f89170fc6 0xb6c16c84f3044a 0x220441386fd0e9a)) (q (w 0x58c00b466f9176 0x9f4120899b0c92 0x133c337868f0dca 0xf64429859102fa) (w 0x22d445184431556 0xc7417586130dea 0x15140218175028a 0x198c45f88c3117a))) (q (q (w 0x186c03a81a5025a 0x3c427746498802 0x5f404b88028cdf 0x8b43f188530f82) (w 0xcb422282a90452 0x1bd445a89c1146a 0x186c324886b0486 0x230c45f812d0802)) (q (w 0x5d427282eb117a 0x69433180750086 0x1f0c0988a58812f 0x5f4154822d0fca) (w 0x90c0e089c1146a 0x2334402812d077e 0xc74175833310da 0x706265804302ea)))) (q (q (q (w 0x273a200c4571385 0x232c0e0832308c6 0x10c0a282eb0802 0x70626586630a8a) (w 0x233442a8aab1149 0xc8c46589ce8c93 0x10c0a282eb064e 0x19143f7468d8a8a)) (q (w 0xf6443446f58fc2 0x1bf416c82a910ee 0x4b406885910d1e 0x5d433181c10dea) (w 0x229432288cc8deb 0x130c493840d0c8b 0x5d40a282eb0dea 0x1a340e086630086))) (q (q (w 0x1912346c1a5012e 0x704346845708c6 0x25c0d2866302ea 0x19b43c886b08383) (w 0x183c112800302b6 0x96406c82dd003a 0x1b6c350870504aa 0x1d5434086830d12)) (q (w 0x2aac278874f0ea2 0xaa4121812d07b2 0x28043f98645816a 0xc9c19684571166) (w 0x211c0ba831d11a2 0x2342336c8f3113e 0x25c33684cb0802 0x18c40e0887b08fe)))))) (q (q (q (q (q (w 0x287456f41c1834a 0x19b60a2817d04fe 0x10c175832312d5 0x12b41bd46838a8a) (w 0x103421e843b0732 0x1a26175833308ae 0x1a0c344832d0c91 0x198c0ba831d0d13)) (q (w 0xbac0a2804312f2 0x6140d280970382 0x1a86231861a8d1b 0x61434681d30305) (w 0x1a22346c043028a 0x25e40ba831d10ba 0x1a2617581450086 0x19b430d84571195))) (q (q (w 0x25e4346868904fe 0x69433180970382 0x25e021814505d6 0x92c21f802d002d) (w 0x7ac13981b70c06 0x6964bc8adf02be 0x18140b18411002d 0x69451d897904e6)) (q (w 0xdd41bb86e90992 0x115c231833306d6 0x9fc56f861b0522 0x10c4bc854502fa) (w 0x21520d2c2eb028a 0x13940d2861b08ae 0x270443141c1812e 0xdec23986050482)))) (q (q (q (w 0x10f43ec83990562 0xcb420689810876 0x10c0ba814505d6 0x4b442a885d0a8a) (w 0x218448381c10c2a 0xbac0a2804312f2 0x7062728097034a 0xccc1ba80970c5d)) (q (w 0x14ea148c04305d6 0x175c324466d8626 0x104400b866d0b32 0x97413382910c0a) (w 0x15142a38175063a 0x139404b81a5028a 0xdac10181d10392 0x1a0c1758333076a))) (q (q (w 0x275a12ec04303a6 0xa4612580170cda 0xdac4bc84e504e6 0x18641758333076a) (w 0x1a260b589d68c93 0x1814208868d802e 0xbac19983b506d6 0x97432482630c32)) (q (w 0x7240e982030d06 0x151c2a2809709ca 0x25c31781450086 0xbac199837503a2) (w 0x97602181d30d06 0x115c20689810595 0x514175825d065a 0x7440e480970086))))) (q (q (q (q (w 0x26dc225425d83a6 0x25e41968457081a 0x74c17581450086 0x5d430a834e84c7) (w 0x10c17583330a8e 0x192601b8016869f 0x1104301841104ea 0x10fa374c9790876)) (q (w 0x9dc301824b0c92 0x25e4374834f04e2 0x69417581450086 0x1a0c10184e5012e) (w 0x1926131825d03a6 0x9c413b824b0d19 0x97c148468d8c32 0x28c07d809e8523))) (q (q (w 0x10f429a85d70ba2 0x1a2400b81710822 0xa4413a814b1646 0x1324346834f0c2e) (w 0x5d418e86490906 0x5144bc85450a8e 0x7042728097034a 0x974101820b0392)) (q (w 0xccc1da837506d6 0x74c34182eb04c6 0x27d40cb40fb8086 0x69407d81828383) (w 0x25c021814509ca 0x27042f18a9081f7 0x5d446181a58c3e 0x23041588499025a)))) (q (q (q (w 0x97604b807501f6 0x5140be8b11122d 0xa4618e844684c7 0x34432d84cf0b45) (w 0x178c579868f0f46 0x1b2c339876f14da 0x69415782a5038e 0x22fc461861f0c26)) (q (w 0x209c2a381750522 0x25c03a88c11176 0x1ec4014291825a 0x1b943d180d10996) (w 0x1ee45e888102ea 0x42c08280790bcd 0x89c40187c10262 0xb6416d80b1053e))) (q (q (w 0x1a3c34e86fd01b2 0xcb4451805500f6 0x16c446188b5064e 0x120c09680970a8a) (w 0x60c0fd82030522 0x1f8c1318853028a 0xbac02188bd04ba 0x22fa03dc0fb00ea)) (q (w 0x98c429807b088e 0xc74175825d0fc6 0x3ec45e804302ea 0xaac31b407b80ea) (w 0x3ee05c80d881a3 0x9760a885570335 0x21ac0ba8aa31185 0x1d404b88c100f6)))))))) (q (q (q (q (q (w 0x98e56d84ee80eb 0x23bc15489810fe1 0x4b41218aa31382 0x10c0ba814505d6) (w 0x25c196840d08ae 0x37c082429180ea 0xa4455188ce869f 0x2752148c175012e)) (q (w 0x514175833308c6 0x1dc05044478086 0x9642f786388ba3 0xc9c22b8a008c93) (w 0x19ce4798447888e 0x2342344c21715b9 0x1d4339868d865a 0x2b6c27846738522))) (q (q (w 0x19cc14887f28d1f 0x115c20682628ce7 0x1b6c34088d10e9e 0x19cc05a849904b2) (w 0xa4403a860b0556 0x1912131c12d0486 0x22c422387f115b6 0xc9c1968457081a)) (q (w 0x23bc03a8175063a 0x233c04b889b1086 0xa4404b826308fe 0xa46189844084c7) (w 0x191640080550ff1 0xcb403d826310d9 0x19cc48388ce8ce7 0x3a2339c097065a)))) (q (q (q (w 0x3a61758617152a 0x13bc0588abd0eb1 0xac40d2887a8d03 0x21e424c812302ea) (w 0x98c43a84470fb6 0x19cc074807b012e 0x192203ac04300ea 0x1ee305879f0dc2)) (q (w 0xb6c04bc95309e5 0x98e24987f081d3 0x1af2324c6131421 0x1762339c6e50f4a) (w 0x10444bf46e58cc6 0xacc05f87408deb 0x29c08a47298c16 0x1cee4e58256814f))) (q (q (w 0x181239ec56d0c69 0x1d2214dc29b0532 0xb223a0c369127a 0x89c16e428f851e) (w 0x18dc3bf879c8593 0x27cc2e985ef0d86 0x1d262b682ab0c16 0x185a33bc67705b5)) (q (w 0x250c31b475588ca 0x217622d86168f2f 0x185c483c45b11a1 0x285a487c07511ba) (w 0xd0c19982f106d6 0x245e175831d08b6 0x46c08b83bf0bcd 0x280a1dfc2eb124a))))) (q (q (q (q (w 0x1b143ab8721122e 0x22cc02a8559033a 0x8a412888f30086 0x23e4431874911ce) (w 0x280a2f3c17511ee 0x15142f3874988ca 0x237433282510cd2 0x239a2f3c90f00ea)) (q (w 0x245e2b5856d0a72 0x230c3f9868d088d 0x23cc12c8913016a 0x199447c82ab0c16) (w 0x90c487807511ba 0x18dc2f28a4c8d1b 0x1e643c786e70f36 0x245c34686db0dba))) (q (q (w 0x15140ba861b0346 0xaac305866911ee 0x1d446e866511f2 0x237448385e7121e) (w 0xe6c29c45e780ea 0x2acc1a1468d8a76 0x1b6e02a82f7033a 0x110236ec31d15da)) (q (w 0x17ac241852705e2 0x1e6c3af86370c7e 0x1b0435f878f0f32 0x25e44598055033a) (w 0xbac0a281750d06 0x181c11488f30086 0x155433288f90ada 0x1d446e866911ee)))) (w 0x186c13f8863121e 0x3afc5e710f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(58,13356032097),(61,15790975927630359339028),(68,92368641007625),(71,228702445502496),(72,28186116128),(74,2793753),(75,1445708812874547232),(83,8191075032088595030158),(85,837768498751226011),(104,14020088513050675347509),(110,18925707291),(114,9224371956933029240979),(116,436899746758918176),(117,3481897),(123,101716705206406),(125,1261037034869424133),(183,213859441065988),(208,2433305),(210,4686035995257209143328),(224,11843025890646184722440),(229,1860056473011994662),(235,180871810416648),(298,1387141674136010772),(302,89464237222577360865640456),(305,9297861642867715055701),(323,118761685926089),(327,1135011022027194523),(328,8449599696438547349637),(333,124258908332187),(356,1441184868859117585),(362,34155880916661280966967316),(423,66497856775239681491239059),(452,828761849184362517),(466,881448370657337264748827680809),(479,579423947990079194407554506909),(512,14899929301),(513,169330495365155),(530,1531274456545656852),(533,99136086627470547662479430),(547,8634035606479753765021),(566,3449173),(575,141295700902000),(611,1387155418031472676),(671,900812294920044553),(709,1265564827779727392),(712,572010485298888742),(744,62870636653085369849487502),(745,10920981453922841731110),(755,109412615176245),(802,109962438361097),(804,572024229193990182),(822,1031448573777313925),(823,106389051217809569252352021),(825,2548009),(826,1261048029985800197),(827,22884515872),(830,3350787),(831,945855437886095507),(832,5497566634812522102792),(833,8634035603730974810279),(835,98966516178965),(836,1085498366039531569),(838,125909249663140),(839,106393442087916585016229920),(848,14295834808),(851,3547417),(855,3514653),(867,3547433),(870,3449113),(872,14905446625006743552034),(873,15089914065743839068194),(877,257522056684579660355229524006),(878,492738220636276887855271583782),(881,3547445),(882,1139543212849496240),(884,544758907139013288025268699270),(887,2629913),(890,9335025395925070807187),(911,1139536614974136484),(916,4612100396325907349533),(925,4279914870218672078880),(926,114852565098911132782731356),(928,12950091770787864870978),(932,123708548481192),(938,17181712585),(943,65289853468473519227314236),(958,3481969),(962,124826092412252981700476978),(971,309521886338974361763887595540),(997,871541525538723793949604184085),(1023,86871217586308),(1070,17181712599),(1149,3547447),(1150,2892057),(1151,6936804533563372576901),(1152,1720444885033467998),(1153,210015244755038),(1154,940937193163764747767149928516),(1155,15101272190),(1156,210015244501075),(1157,3416421),(1158,3023205),(1159,140750844387454),(1160,11363716813695129919538),(1161,169330495422517),(1162,3383607),(1164,3416445),(1165,1715924790516776992),(1166,7564052382712138514580),(1168,1076473570304057478),(1169,544759509646406076895413289100),(1172,3383679),(1173,6936791021115222950025),(1174,7969952822025367224453),(1175,7969952822025367494789),(1176,11363716799950764785693),(1177,169330361147421),(1178,8744567407048492089396),(1179,14496997545),(1180,977380080823631924),(1183,3137889),(1184,1724931989905735712),(1187,107598678058756989319151652),(1188,3416405),(1190,3367221),(1191,124259243991206),(1192,3514721),(1194,2629941),(1195,1013428677844287647),(1196,3498367),(1197,8117540287063797637321),(1198,999917878962102407),(1199,891805644482478215),(1200,3137857),(1201,2629943),(1202,176479535513638),(1206,1139548157295566941),(1207,3137905),(1209,9445872508951536042172),(1210,2150158270771006118241827568320546),(1211,846777897163399315),(1214,9445872513898734067869),(1215,9335025395928627650708),(1217,23689822240),(1218,436900846270545952),(1219,972890232944377992),(1220,3416373),(1221,9445872508949925167261),(1222,2793781),(1223,25692699239112873404039188),(1224,3136315825087020564500),(1225,2924885),(1226,2353017036080758018233946767392788),(1227,972895731106521223),(1228,9334881263146218266772),(1230,287231408959917638049996210196),(1231,3514709),(1232,17181352105),(1233,101166412488840),(1234,1153060607593250925),(1235,1720444884563509339),(1236,9335052421375286984858),(1238,12544308434413078077460),(1239,1661898089676324974),(1240,828759099801927815),(1241,9445872513899069612189),(1242,8191340745017036873870),(1245,703187724824897537175839735820),(1246,13893165128),(1247,7748722306209400887378688766148628),(1248,571990141380640800),(1249,122060287959253),(1250,4612235510911798231069),(1252,3432829),(1254,4279914870218672046100),(1256,277332120402534598015944507438),(1257,1017935026519163058),(1260,35061062616831362475491348),(1264,175933740032060),(1265,138555311251631),(1266,38388006981251042021621798),(1267,210021687222397),(1269,27649343520),(1270,3121473),(1271,25568968736),(1272,2924841),(1274,2629929),(1275,636377351153428858003856367752),(1277,636377653089677302541762052244),(1278,1031448573777617060),(1279,1017933926403367090),(1281,14496989352),(1282,14496989225),(1283,3449161),(1284,2892105),(1285,13023869734385554604040),(1286,257520848090832965900962103304),(1287,3137847),(1289,32039854985043497655222276),(1290,32038969451239472898523140),(1291,76171182126845240645615812),(1292,623994324093819181713308590216),(1293,5213205735017699780030608983892137),(1294,9335106447525834768546),(1295,3449129),(1298,623994323983116211369488777349),(1299,1387172460931489828),(1300,3236171),(1301,2793801),(1302,8855464037675323433001),(1304,6789194545579271790725),(1306,571984643688284192),(1308,76473782462581677969629341),(1310,170432825540646),(1311,1139536614974398660),(1312,1139536614974398628),(1313,3481929),(1318,170432221585446),(1319,8191210140077952999566),(1320,170432825565222),(1321,9335106447525364908189),(1323,1589840495638397022),(1324,999894785526587534),(1326,141304157569121),(1328,115154538272362964359610406),(1329,107598678076773038304157764),(1330,1032477055597741123325957677124),(1331,814599608683514194943711813700),(1332,95668787273862),(1333,109413085282471),(1340,1139534965237235890),(1343,101716906598567),(1344,14020097521899197399100),(1345,12987016787982039982112),(1347,881448370546643275763792912425),(1348,15200680133768086519868),(1349,23689920544),(1350,187475121840181),(1352,4612235521359776022560),(1353,12101519016052702871593),(1354,17181630677),(1355,12987016787981905764384),(1360,11843372712352948256828),(1361,572025878662783014),(1363,10920981455571303841800),(1367,114852565098911132782395437),(1368,3514697),(1369,2695465),(1370,940872213290279999756806094897),(1371,3121493),(1372,102762974766782726070222921),(1377,126045754227898115567419430),(1378,68725651447861),(1379,68725986992181),(1381,218257487577092),(1383,37783433282889045829394452),(1384,153938137612296),(1386,37782326446705681499570196),(1387,1017933926738911410),(1388,8412616116498780954676),(1389,118761685925983),(1392,13490511998),(1394,8855464086055177527368),(1395,175929444540457),(1396,11806997181047119814728),(1398,13355696200),(1399,999916777772368014),(1400,1085498363892047953),(1404,8633913990596103823522),(1405,12101573072442572193833),(1406,1387172462609211428),(1407,1026930671908069381),(1409,14610298719827390726178),(1410,1481737609893511200),(1411,6789217068525815111828),(1412,107598936367221066481573956),(1414,153942432579592),(1415,14610298737421724516418),(1416,8633927506343123763357),(1417,11843372709053876371516),(1418,126035128903311658865688636),(1419,1130506872711053460),(1420,3023201),(1421,279807093712985204193264795680),(1424,77380587498728999045275796),(1425,900812295524917382),(1429,900805693085909013),(1431,2531609),(1432,169876694138888),(1433,1080949679992774677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1556974,get4 s1556974 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1556974 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d43af86dd1185 0x19a447b85550452 0x218c487807511ba 0x179c43d861b04fe) (w 0x230c25b86e88ebf 0xa7c15887f30dba 0xbac0ba85550ebe 0x10c0a2866511f2)) (q (w 0x186c13f88630452 0x19a447b85e710f6 0x1b76487807511ba 0x1ba43afc4b70fe5) (w 0x1432374c29f0562 0x111c25b83bb076a 0xb7408f81210fe6 0x1b043c787010dd2))) (q (q (w 0x22cc02a8559033a 0xbac0a281750d06 0x199447c88f30086 0x186c13f88630452) (w 0x19a447b85e710f6 0x111e487807511ba 0x1f440508079142d 0x47c09483c905e2)) (q (w 0x1c8416e83450686 0x1b143c787570e02 0x23cc02a819d0d82 0x362341c8f70452) (w 0x1dfc05b81210d46 0x67434186c30fe6 0x2b8445980550ab2 0x1a0e47b8229063a)))) (q (q (q (w 0x14dc2d2856b0b79 0xd0c1a282f1079a 0x1e3c3ab877b0e42 0x15640ce86c10d8a) (w 0x1e4c3b78aed00aa 0xa9415781c70d96 0x239c22388c30d06 0x7ec10582290dba)) (q (w 0x3dc13f818310c6 0xc740a281750c36 0x211c47885450086 0x19a447b866511f2) (w 0x23742f3887b121e 0x1d446e890700ea 0x111e08d88068307 0x1696158812105b9))) (q (q (w 0x1d722f3c49f0e51 0x17cc29446838f4a 0x1b0e22b861a8d83 0x1b76196832308cd) (w 0x1564374c0550339 0x1ca64d785bc8e43 0x28a483c44910d9 0x1a0c3d1490f8106)) (q (w 0x245e4b785c28d07 0x247e35289591201 0x1532492c6690c31 0x28ac1a349278a36) (w 0x24f64e487609277 0x11224a1c4d70891 0x10a24a2c41309a6 0x252e30682f7128e))))) (q (q (q (q (w 0x1efe02a804f0f7d 0x9da4a9c60d0851 0xef42d749598296 0x25a622d861a92cf) (w 0x1d824b5c78f0ef5 0x264c29347618f1e 0x1e8e4a687a28f1f 0x14c24a6c56d0c6d)) (q (w 0x24f431e43398672 0x1dfc3b149718a62 0x1c764b5871c8ec7 0x14c1ee83470b8a) (w 0xa7c058895880a7 0x25ae070829c92b3 0x19424bcc4531385 0xf42a6497b8b02))) (q (q (w 0x264e300826e9303 0x9ca4cdc3dd068d 0xe5428a49ab8c02 0x19f633e8002935f) (w 0x26de47b822b0fa1 0x28a4dcc0830235 0xcac1ad49c38102 0x27265838272938f)) (q (w 0x272e11482270f99 0x1712383c7090e0d 0x146c2a449cf87ba 0x22c415887e093ab) (w 0xda4514870c93af 0xbdc472470d8606 0x7c40b849db9162 0xf1449041f1805e)))) (q (q (q (w 0x7c60a181f09243 0x18ba127c147049d 0xbac199462f8ad2 0x106617684188667) (w 0xc5218dc2e90635 0xba418b431585d2 0xc661748318862f 0x164a2d7c5650b5d)) (q (w 0x158c2ca45938ac6 0x165e2b185968b2b 0x5c22ccc5630b31 0x50c0b641718286) (w 0x5ce0a1817282db 0x259a055c2990155 0x156c2bf42998aca 0x15f62ad857c8aff))) (q (q (w 0x5e22bdc55b0af5 0xb841814179827a 0xc7e171831e8607 0xc020acc13b02b1) (w 0x15742d1430185c2 0x14662af85188b47 0x5720adc13b02b5 0x1744d8415d8276)) (q (w 0x27763088afc92cf 0x186a4efc6130cb9 0x183c54349e988ba 0x27e62b18a1893e7) (w 0x1b6a1dfc133077d 0x181c4b846db8aae 0x14e115805292e3 0xa115c67b0005)))))) (q (q (q (q (q (w 0x19e400146718ce2 0x19e634280248007 0x71a012c68b0049 0x1b2c0e3467b8d92) (w 0x71e36781c68d0b 0xa22345c6f10511 0x1c941b442898de6 0x1b2e39383688d93)) (q (w 0xda2367c72b06d1 0x1cbc1b446f18e5a 0xe3e398838e86d3 0x17da28cc75b0a31) (w 0x1e2c2fb46f38f0e 0x17de3c485f68e4b 0xe3a345c7a50d15 0x1e64379438f8f32))) (q (q (w 0x19e63bf86788de7 0x92352c7570d49 0x1c2414440258e12 0x19ee3c8867a8513) (w 0x1a4a364c7910d91 0x1e4c33846938f26 0x1a163c986848ce3 0x1ada365c7930d95)) (q (w 0x1e3438946b78f1a 0xe3b880028e13 0x1b3a0e3c771038d 0x1d2c34a46cf8ee2) (w 0x1a6e3a5869a8d2b 0x8aa389c74b0e29 0x1d2c378422b8e96 0x1ab637d86ac8de3)))) (q (q (q (w 0x1a5a35dc6fb0d75 0xdcc00b46978df6 0xbb6176801686e7 0x5a174c2e9002d) (w 0xb7c00b46fb912a 0xbae175801685bf 0x5a177c2ef002d 0xde400b436d86da)) (q (w 0x1c56427801686f3 0x5a393c88f002d 0x220c00b472b90fe 0x1cbe44e80168e5b) (w 0x5a398c8a1002d 0x221c00b474b9132 0x1d6e44580168eaf 0x5a3b8c867002d))) (q (q (w 0x1f7c00b477f8f7a 0x5600a837a802f 0xdea3c3c82106f5 0x441bd400b8016) (w 0xdee41e87868023 0x1bea055c1470155 0x207c16f46fb9076 0xbbe0a482ee85bf)) (q (w 0x1c5228cc1410a31 0x20d43934715902e 0x1cae412872a8e4f 0x1cba396c8290e59) (w 0x2124398472f908a 0x1d2e420874a8e63 0x1d6a3abc82d0ead 0x206c3b8475b9062))))) (q (q (q (q (w 0x1dfe3da877e8ee3 0x14a00bc7d7002d 0xaac3f840538ab2 0x242c29447878552) (w 0x1d8436082568f13 0x18dc3d0879b0dc6 0x182c0a885550ada 0x1e2e303894c8d83)) (q (w 0x1e362ca81f50ca5 0xb2e4e482cb04e1 0x1e46116856d139d 0x1e4e47382f71165) (w 0x1e6615582b10fb5 0x14a23c6c78d0c9d 0x95c2f586df0ec6 0x54430785550d82))) (q (q (w 0x1b0636085ef0ada 0x26a3d2c12d152d 0x26a107c205041e 0xcc13747b58426) (w 0x1f5e2058a128f7b 0xd1a3efc0b70849 0x2dc4ce481f87b2 0x25421248218926)) (q (w 0x124c05b809581b2 0x20f658283469077 0x1142427c14b0a59 0x26b412c48678996) (w 0x2b5243fc9891292 0x269a441cacf0bde 0xf5c1b44887899a 0x15bc1b4488b879e)))) (q (q (q (w 0x222c27885c5099e 0x364024867d110e 0x2256061872c911f 0x285244cc0b301b1) (w 0x66c13e8153048e 0x228611482dc913b 0x25362ad855d0b79 0x66609e813b0331)) (q (w 0x18a426e84131471 0x273e20a80ae934f 0x280606180df0496 0x2846378876b0afd) (w 0x285606c80bb0cf9 0x285450cc0490cf9 0x288e26783689443 0x222c27984f1091e))) (q (q (w 0x13ba515ca211453 0x13344438a2f927e 0x16741b44a33890a 0x28de2e285c30ade) (w 0x28ac44587530efa 0x54c33e4a399442 0x286650c819f1477 0x1b343a88a2901d6)) (q (w 0x108a514ca390d46 0x13342774a45890a 0x1bca524c485148f 0x67c0ce82790a3e) (w 0x24a448484268a3f 0x13bc3a7874d1292 0x1c043668a389213 0x18ac3294a399466))))))) (q (q (q (q (q (q (w 0xadc0e386f69497 0x221c4458a36838f 0xc34c46f79432 0x67c01086998182) (w 0x28de36386a701b2 0xb6a244c489148d 0x28641b44a478e0e 0x296e3638a1894ab)) (q (w 0x297e2448a191115 0xd1a536c4bf12b5 0x33c21d4a6f8e3a 0x67c29285c494e3) (w 0x1541ec834714e7 0x29de2f7827c94eb 0x29ee02a82f7068d 0x23cc00580110e61))) (q (q (w 0x1cc03080a494fb 0x270e02d89c2950b 0x26a543c56b0b75 0x13ca04dc08100ee) (w 0xbfc33c4a8f87ae 0x2a660a980490176 0x4ec0a085291065 0x115419384489537)) (q (w 0x10343474a9d881a 0x2a7e494869c8d1f 0x223444d856d0a4d 0x13ca552c2e105ce) (w 0x18dc4764aa98922 0x1e2a555c55b0ac2 0x158431a4aad8c3e 0x33422a843a9577)))) (q (q (q (w 0x2afe3118638957b 0x108a560c1ff0cb5 0x196a564c2e505c2 0x1092566c5610aba) (w 0x1da42be4acf81a6 0x1da60f0855b0d92 0x29de0fe8a771581 0x14c233dc67b0da9)) (q (w 0x1b2439946d58046 0x15f60f0857c8e67 0x2a4a569c02301b1 0x196a56ac2e305c2) (w 0x156c55d4add8b46 0x4f409d819a9577 0x15dc17e8a6495bf 0x2afe1528abe95c3))) (q (q (w 0x15dc1bf8b090c69 0x2bae05d80d895c7 0xbf43eb4aed8092 0x2bce5648427084a) (w 0x1c3c06c80550601 0x2b4a180c67d0d32 0x2b2c36b470f8092 0x1b560a986d48daf)) (q (w 0x2b4e1c3838d0a61 0x14c42af870f1425 0x2b4c3b48a9b0a52 0x17f4329470f8d4e) (w 0xe343b44ad384ea 0x15842ae86588ed3 0x2bde193854895eb 0x133c27883ad0cb1))))) (q (q (q (q (w 0x2af62068abc95fb 0x2b5444087dd10fa 0x2c1658486369603 0x1f4a583c03705d1) (w 0x2af64008803157a 0x1c9a584c2a505b1 0x2c2e00580150022 0x2c760a98049033d)) (q (w 0x2c7e2068455050d 0x68606c81a1033d 0x2c9620680cd087d 0x113a583c143160d) (w 0xe0c5324b278996 0x133c32e4b2986fe 0x156c2af8526965b 0x2cd6313865a8abf))) (q (q (w 0xfac2d3832d078d 0xbaa59bc4df010a 0x1dac2bd4b39802a 0x1dd42d14b3b8de2) (w 0xc7c3848b0e8eeb 0x2cfe0058726967b 0x25d24c1c98309dd 0x2bf431a84f30706)) (q (w 0x292430f8491055e 0x86411086d095fb 0x2c00887569683 0xd1a5a1c8cb002a) (w 0x26e2504c4f11412 0x168c32f49b98262 0x2d1e37e8929168b 0x1522048c6cd0121)))) (q (q (q (w 0x2c225a4c4510bfe 0x6725a5cabf13da 0xb624fac2db13ea 0x181c5484b4d8e0e) (w 0x2d460bb89f4969f 0xb6437e80db0d15 0x2d4e1528623048e 0x1c8c5a98b4114b5)) (q (w 0x1bc41b483470d5a 0x125424c84cf09ce 0x2d02356c055090e 0x1c1c51b86f11612) (w 0x277c50487ad0796 0x12436a867896ab 0x2b2c1bf838502a6 0x1e7c3b0895109e6))) (q (q (w 0x15dc31a879b0f3a 0x8641108b0312ea 0x15dc1b4437f8c0e 0x246450f86351432) (w 0xdfc16d86ff0e02 0x2d2c30f84cf099a 0x28bc4ef437f8c0e 0x13ca36ac37f070b)) (q (w 0x2d1c16c47619416 0x1d1431384a50546 0x1b2c36489750ede 0x1d1650f8a548d93) (w 0x282e2ab82db0e02 0x25d43b786271689 0x102c2114a198d96 0x75e05881d694ab)))))) (q (q (q (q (q (w 0x1b243d686a71441 0x88410c8a1906d2 0x1bbe37780d89433 0x179633085e50cbd) (w 0x25842f2465f9252 0x18ac32a466185b6 0x2d1e1158b40968b 0x1d0c38382d90546)) (q (w 0x2dc306804915e6 0x2d6617d834296af 0x1d8441e82f51679 0x133426780550aae) (w 0x24f649e85268ec3 0x7625adc0bb0129 0x18ac2a68549041a 0x195c32985890bf2))) (q (q (w 0x2d7e193835a96bb 0x10ec21e8399062d 0x2d8e00380c716c3 0x2a524f7c9ef1501) (w 0x1caa5b2c8b10cc6 0x18a4198832d002a 0x195c3298b5d0b0e 0x1912412c8ad104a)) (q (w 0x148431a4b67830a 0x17d44a489190846 0x64416d8a350dfe 0x64630f860d032a) (w 0x6441bf8a2f1201 0x13ba0c8c4910c26 0x64445941958756 0x15443e88ab1046)))) (q (q (q (w 0x2c008872a8a43 0x28be4568a01134e 0x2dc5ab867715e5 0x28ba33bc60d0092) (w 0x123c33b853f166e 0x133c2668a1306fa 0x208c3df8049030a 0x2d5e02a887d1156)) (q (w 0xe9c32b8587145d 0x123c29f8a130586 0x1240c284830926 0x15443e88ab1046) (w 0x14fc06a89088a7f 0x184c5ab853f9466 0x148445886631166 0x1004451860d16ce))) (q (q (w 0xb6a290c0551152 0x1eb43838b09168e 0x2d945a3c6131202 0x12441188ab10fa) (w 0x183429f4b5780aa 0x22c43318b571146 0x2d9c4598613168e 0x22a402485210996)) (q (w 0x15443e88ab1046 0x14fe2d4854e8a43 0x19425abc6ef05b5 0x2d960ec8a1d0b12) (w 0x25c25b3c2f10685 0x25c60a782af0af2 0xc5a5b4c011160d 0x10ec21e83990016))))) (q (q (q (q (w 0x12641588a9096d7 0x2a8655082d89523 0x2db626784cd0de1 0x1ab62ab86ad06fd) (w 0x2d1c26784cd1425 0x13ba5b7c2fb05ea 0x254416c85310c66 0x1eac0a987071216)) (q (w 0x19745a387ad0f4e 0x22ec4138b6f0d5a 0x181c30985571102 0x28ec0cd4b6f8c3e) (w 0x8645a84a3b8d8e 0x133c2668b0e96a3 0x1b1c5a0851e96e3 0x1e9c2f185f5048e))) (q (q (w 0x189444386490f5a 0x2dc42c883cb161e 0xbec17a8acb0456 0x196a28fc6130aae) (w 0x1dcc51d85a30f5a 0x133c3098b6d06d2 0x88444e4b73899a 0x1c8c51b88fb0d8e)) (q (w 0xf443b08347092e 0x147c2ab8b510c26 0x1c8c18f834296eb 0x2dc41b487091476) (w 0x155c26784cd16ea 0x53c44e4a3b8a3e 0x23ec363890b0a5a 0x1eb43d385e30be6)))) (q (q (q (w 0x2276309865d0c92 0x270451a81dd12e9 0x22742f786270c4a 0x28ec2c883cb07a2) (w 0x28ee2ab8b510a3e 0xb6406c866f0601 0x1eac38386a712a2 0xf2c50643018f5a)) (q (w 0x221c2f28b0f0762 0xbd45658b710602 0xc06309855705f6 0x296c4948b351681) (w 0xc7c54987230e32 0xda43b987090b46 0x184c2ab8b6d16e2 0x14aa337c4cd099e))) (q (q (w 0x242c0c3870f0bbe 0xe34391871b146e 0xf443b08347092e 0x2d4426784cd0cde) (w 0x14ae51d83010aae 0x25444ba8489038d 0x17940ec87ab0506 0x17642c4859b0b52)) (q (w 0xb6c0ee82170bb6 0x286450545df85b2 0x24a44a8888709de 0xf442ef86fd0e0a) (w 0x14ac50483c90796 0x198c5a8852b8602 0x230c3098b6f1182 0x22f445d88810aae)))))))) (q (q (q (q (q (q (q (w 0x228c41488b9104e 0x14842d882510802 0x189c12386488e1f 0xbf45658b711606) (w 0x12441bf477385fe 0x189c0e389c086ff 0xbfc17e8a129417 0x2ec2bb8a12946f)) (q (w 0x187c04a8a610c6a 0x28cc51b860d0922 0x120c04a4a5b8c26 0x6405d882514c3) (w 0x169c4de8b48904b 0x20941be8a1296eb 0x198c412c2c3145e 0x296c41d88b10fc2))) (q (q (w 0x21f44558823146e 0x2dde40086131466 0x20ec1238b47038d 0x1dcc16c827d15da) (w 0x88438388fb0d4e 0x179433087ad0432 0x2ddc2678591075a 0x22ac411825116ea)) (q (w 0xeb6459861310fa 0x2dd62d389bd0a9d 0x2d1e48480bb168d 0xdfe306849106fe) (w 0x28dc41d88250fc1 0x22ac41184cf1002 0x262c517482590fa 0x2dc4844a2f8586)))) (q (q (q (w 0x28bc4004b778926 0x198c4128b770fc2 0x20963098a330c1a 0x24644a88afd0c71) (w 0x1bf437f87051252 0xdfc5a5818f05b6 0x209445884910c3e 0xeb40ba817716ea)) (q (w 0x22ac43e88b30c26 0x25c21d6c60d1046 0x19f436883690c42 0xf2c1e880bb0456) (w 0x155c248883d012a 0x120c074482585ee 0x1f445ae822707b6 0x23cc4248b37065a))) (q (q (w 0x28044d3898b14fa 0x23e43f988130586 0x102c52240e988fe 0xf2c1e886f112e3) (w 0x290c0ce8a7b1682 0x1a7c351894901d6 0x291617b85570c1a 0x20941528623169d)) (q (w 0x20962ab8b510922 0xbdc41d85b101d2 0x123c1e8876081d3 0xbdc2ab889d16e6) (w 0x1d842f78a0a8ec3 0xdfc5a889f50442 0x155c2d8825101d2 0x2c82074c2f71076))))) (q (q (q (q (w 0x120c248889b0cc6 0x66c56480b10296 0x1a9c363894901b2 0x2b543ee87230e36) (w 0xbdc41d85570c1a 0x1d8638b831e86ff 0x1a9c5588a150686 0xd9c2af87670eca)) (q (w 0xbdc2ab860d01d2 0x27c429640e986fe 0xd9e09d814115be 0x18342ab82f7104a) (w 0x28241e58a18913b 0xbdc1b3848f0cde 0x27c644e860d0aae 0xf2c1e880bb1425))) (q (q (w 0x184c519883d012a 0x1c041e587449417 0x27c433782db1412 0x184c5198a0b091e) (w 0x18342ab82f706ce 0x1d1600a8a7c8cdf 0x2d744be832d0c52 0xb0c4c588f31092)) (q (w 0x1d16479874493e3 0x2d3e39f8a431525 0x1f5c3888423063e 0xf2c1e880bb0ce2) (w 0x27c4241883d012a 0x19bc23f88f90fe6 0x5dc41d85b1113a 0x155c17b836701d2)))) (q (q (q (w 0xcb42a749f18c1a 0x61c2964b738b4e 0x1c6c383890b05b6 0x2de61738ad50e46) (w 0x18341b380e913e2 0x196a074c55705ee 0x24a447889f18c26 0x15842ae855f0eba)) (q (w 0xeb42ab82f701d2 0x28f447340e98c1a 0x91c0cd86bd122a 0x2b2c3588b0302ba) (w 0x223441988df02de 0x139c50c88e6875b 0x124424783470796 0x1a8c04a8a43090a))) (q (q (w 0xeb417c8aed0176 0x9445a889f50442 0x223441988df0b62 0x16442678a12875b) (w 0xcde19b8aff05e6 0x2d040ae81c105b5 0x2ec0b7822b0d62 0x6945a58095055e)) (q (w 0x2cfa0aec6090922 0x11420e0c8e10022 0xcb45a445618bfe 0xb0c4c581c10b4e) (w 0x5744728663134e 0xcdc41d87e91402 0x239c3098a331012 0x20cc46f8251075a)))))) (q (q (q (q (q (w 0x1d320aec8a9111a 0x13c41d883378cbe 0x284c5b883cb141a 0x28cc57f82f31596) (w 0xcb40e043ad8c26 0x262c5ae86291402 0x198c161897d1012 0x1fa4241849111ca)) (q (w 0x20d41d6883b1416 0x223441988df11c2 0x2bf458a43ad9152 0x28cc304849116a6) (w 0x702358c9190c26 0xb0c4d3898b16e6 0x1f2c35888e50cc6 0x1aac40487e91402))) (q (q (w 0x3645768003016e 0x1c1449486cd12a2 0xb6c37e86ff0e02 0x5dc47383ad031e) (w 0x2234454815d02ea 0x1c3c07488df1066 0x120c34040e98a42 0x103422b8439087a)) (q (w 0x70617888a302bb 0x209c45d851f1185 0x132c0e0815d05c2 0x75c5b541c185e2) (w 0xc741dd84dd1526 0x113445988f31026 0x75e461840d08ae 0x10ea0e5c6130395)))) (q (q (q (w 0x28ea28fc40d08ae 0x147c45188271176 0x2c424180f11602 0x1d3416c80d909de) (w 0x72c37e869d0e32 0x704265825103ae 0x1a0618e844c8383 0x2c406c81cb0d39)) (q (w 0xeec26e88e716d6 0x103422b844d1012 0x132c0e088e11172 0x57417881d68383) (w 0x75e46188e70996 0x1ac6303861f1521 0x198c06688b10fc2 0x137426f8a9516d6))) (q (q (w 0x115c20688ad1002 0x88444d86c88e1f 0x221c4808af509de 0x1c1c494875305b6) (w 0x1b2639187191486 0x88431380f1038d 0x36432e8af509de 0x1d4c31882db05b2)) (q (w 0x1b2438386a71252 0x2a4c39187191486 0x28241e583d10d02 0x1c3c17880f18aae) (w 0x944206845702ba 0x1792364c4cb0b62 0x1f2e494870f8b36 0x177c22286fd0a9e))))) (q (q (q (q (w 0xf241e583d10c2e 0xc044608a090cc6 0x22ec4408b6f0aae 0x1b244518829117a) (w 0x5dc0eb861304a2 0x132c0e0813d02ea 0x36448f88e48383 0x2dac30b80b10cc6)) (q (w 0x137426f840d08ae 0x70440488e11172 0x148426581d70c26 0x242c2af41c181d2) (w 0x2a4c5a0871b03af 0x8ac38b831f0db6 0x155c1b38aed142a 0x29122efc60d05ee))) (q (q (w 0xd9c2ef869f03ae 0x75e30682f70aae 0x15f42428a671525 0x1c5c3b68369063e) (w 0x15f62ab82f70c1a 0x19f40388a990d45 0x20942be8697142a 0x75c0de81c513ea)) (q (w 0xbdc2ab83671076 0xf6c1e583d10c1a 0xbdc1bf85571412 0x6f626585b11166) (w 0x284c2be84851305 0xf441e5889d142a 0x2bb42ab82f71412 0x1da429841c5827a)))) (q (q (q (w 0xb6c2778187090a 0x1b3448587010ea2 0x227c44e81c50d3e 0xbdc2ab8a090796) (w 0x183426588b311e2 0x6f647385b1037a 0x71624783d109d9 0x1f8426f8663145d)) (q (w 0x284a0ebc8011162 0xdfc2ab83670abe 0x20cc4468a1286cf 0x75c1e5836711be) (w 0x107420f8491091e 0x36457684ef016e 0x72c34e874d0eba 0x132c3098a330b22))) (q (q (w 0xdfe2488b4686cf 0x2ddc455887d03ae 0x155c5bc41d78996 0x157c3418af4883f) (w 0xbdc2ab841f0cde 0x132c309860d03ae 0x75e0bb813d0b62 0x13c40e283cb1425)) (q (w 0x1c14366895115da 0xeb40c782db0e02 0x75c46f888d1152 0x184c5198367027a) (w 0x262a0dec4cb037a 0x7020e2c6630586 0x3a629080e9037a 0x223a0dec5591459))))))) (q (q (q (q (q (q (w 0x24a4366877d12a2 0x1c0438187050162 0x184c5748b6b0dfa 0x191445984dd09be) (w 0x22b44558823030a 0x22bc2aa822910fa 0x100420680551152 0x70602a88a308ae)) (q (w 0x6143098a3915d1 0x8a443e88ab1046 0x22cc0ebc8af0aaa 0x70602a88a90382) (w 0x115c3478a5f0d31 0x21f445588231146 0x3640eb8555163a 0x1c143668a1f12a2))) (q (q (w 0x8a44598ae90e02 0x61412888a9115e 0x19bc47b41d78382 0xd9e474889716a2) (w 0x6f44718401117e 0x281c3be8a74875b 0xb6c3808703143e 0x13b611488b9083f)) (q (w 0x1e9220fc229083d 0x254406c8347083a 0x1c0438286cd140e 0x8a427682db07b2) (w 0x70420081bd075a 0x3c21d6c0e903ae 0x57417888f70c26 0x132c0de825116a2)))) (q (q (q (w 0x103422b883f11c6 0x7044718367117e 0xeb407481d7037a 0xf64114898481e3) (w 0x75c1d684cb01e2 0x124427740e981d2 0x51c0a1826e81e3 0x706388831e82bb)) (q (w 0x75e06c88fd09e1 0xd9e22885ff0a99 0x29921d6c3310899 0x107630684910ada) (w 0x13b606680cf002d 0x1b52074c12d01d1 0xca459c45218c3e 0x1a2431a457d8642))) (q (q (w 0x1e9c383891905b6 0x138c4ef83c10f5a 0x12bc2be84490996 0x2af421e84830732) (w 0x106c206892f019a 0x1f4c3fb880d066a 0x11222c8c8130c3e 0xdac1b7841509c6)) (q (w 0x16c030831b0ffe 0x16441938b5f06aa 0x198c1fe88110c0e 0x1646404845d09ca) (w 0x200c2efc40d0899 0x25444438a2b064e 0x1c0438289290d9a 0x204c30982db0dfa))))) (q (q (q (q (w 0x1644322c80f0452 0x1fd440587fd08ba 0x204435888128b23 0x1ec42c886450cc6) (w 0x20243fe880b0fea 0x443a5459188ba 0x28a2322c8eb002a 0x1a0e3098a330aaa)) (q (w 0x24ba2c8c59101d1 0x2c4c16e4689881a 0xb72347c2af0aea 0x137c224469793da) (w 0xc142be46998642 0x10f454e844d08f6 0x103412580c7015e 0x16c1ad46c98d12))) (q (q (w 0x261c18d83588dab 0x13b606384ec8db7 0x5c17584af06f5 0x28043f686c88ed3) (w 0xc143b447ed8026 0x177c276843d0a3e 0x1fb420686990d12 0x1ac439745df88ba)) (q (w 0x1322358c7270e62 0x147c54e847b06e2 0x92c06380af0d92 0x1a2427286b10026) (w 0x10344cb85df01de 0x29e41bd437188ba 0x11ee17782eb028e 0x31c364856713f5)))) (q (q (q (w 0x29b423d80130496 0x1a644cb844d06e2 0xdc622e840d0d12 0x15342a4820d14d1) (w 0x11342efc5ff08f7 0x272c3414699830a 0x1f343e387bb0f92 0x16c4c346c98f66)) (q (w 0x343e88a7d0ed3 0x1f043b480108fdb 0xff41ad4769917a 0x18341bf47f780b6) (w 0x1f1c3e787bb0f92 0xdfe33187f70f66 0xdfc36d805b0d91 0x132c26f87ed0ed2))) (q (q (w 0xca44cb844f0826 0x1a6202dc45d000a 0xdc4193805b08ba 0x101a02dc0e90b22) (w 0x138a194c35b130e 0x11241ad846f07ca 0x19c1bfc51f064e 0x2340c284e509da)) (q (w 0x265c22e8689081a 0xdfa203c40d08ba 0x139403386b1018e 0xdfe22e8689081a) (w 0x13b61ad85cb0a9d 0x198c203899706fd 0x1034046845d030a 0x101e1db835a86ff)))))) (q (q (q (q (q (w 0x19c19384490652 0xdfc4cb840d0d12 0x11740c284e5081a 0x19c36d4329811a) (w 0xd6c016835486ff 0x104c27183e50b23 0x1a261bf844d089e 0xf9434cc31b06a9)) (q (w 0x113c20984e306d6 0xc9c3448005089a 0x23422e818509ca 0x200c11386828d13) (w 0x202c3fa880f1026 0xca434488090ffa 0x1532194c05b01d2 0x265c36d85ff0076))) (q (q (w 0x2c9c2784683800a 0xf2416d870512a2 0x1a0c0c2837f0b22 0xdc41938227011a) (w 0x3a422e805b0652 0x236063843c80b7 0x185a194c7bd04e1 0x16e074845d00b6)) (q (w 0xbb2074c4730c5d 0x24fc32c4371882a 0x4b402d437f89de 0x1a0e04180a080b7) (w 0x1a260668b1104e1 0x2a4402a86ad16a9 0x1254248861f0c0e 0x4b42ab8521090e)))) (q (q (q (w 0x94429084910602 0x4b446488851056 0x231c452855700aa 0x14aa180c05b11a2) (w 0x2214415882d1196 0x184c46785b11192 0x231c2ab805516a2 0x198c5a8866f025a)) (q (w 0x22141288301119e 0x155c02a812d1192 0x16c46888c7114a 0x107c46643018b62) (w 0x231c45285570602 0x9d2180c05b025a 0x10ec0f8841f8c06 0x2d0a295c0cd0216))) (q (q (w 0x104420782ed064a 0x26f45a14325905a 0xc2c192843b095e 0xff41ae835b060a) (w 0xcd4023804f0f86 0x181c30f8a910fca 0xec5ba466f825a 0x2d0c19283e506b6)) (q (w 0x103c182830b0eae 0x120c21d84410822 0x132c1bf4325866a 0x169c04285a3078e) (w 0x12bc5a183a7137a 0x1dbc14f852b0982 0x1a140d283fd0262 0x864110818f0f86))))) (q (q (q (q (w 0x23244158185044e 0x2a443f28613066a 0x181c5a585b10c3e 0x5dc0cb452b918e) (w 0xabc2bb852312ea 0x221c5968a810c6a 0x1c044948919143e 0x14ac16d86fd0dfe)) (q (w 0x19bc1928b4b0a42 0x22144158463019a 0x1f9430983011192 0x231c303861f1522) (w 0x65e02d8805025a 0x2d043b98b5b0455 0x4b410c8221031e 0x2bf40bb8a5a831f))) (q (q (w 0x24644a88b2d1502 0x1bf437f87051252 0x2d2c290818f05b6 0x181c09684910322) (w 0x185a0c7c6130c3e 0x118c0cb81918cd6 0x1394468818f116a 0xc0446488851056)) (q (w 0x63e02d88c7119e 0x2420cbc4630c2d 0xda43728a21042e 0x7641d383e50b56) (w 0x18ac31485891686 0x714161897d0cae 0x124c24784850fca 0x232c2418197116a)))) (q (q (q (w 0x2324442882b105a 0x65a192c663025a 0x16ac5b241978cc6 0x191c25882491686) (w 0x20b44658ad304ea 0x1d5a290c2c30b0e 0x5c429080c31386 0x16241fe8131150a)) (q (w 0x19dc51b883a8a43 0x14843f28b77099e 0x1f0c1fe85db0dca 0x20ac0c28217044e) (w 0x183433188c9110a 0x65c45a8a33118e 0xc9446888050c26 0x16c0968301031e))) (q (q (w 0x28d40c5852e87fb 0xe0c21185f50be2 0x133c5b88a371652 0x2bb427784f31596) (w 0x252448586cd12a2 0xb6c37f87010e0a 0x23443098a3307fa 0xc940cb88b50c1a)) (q (w 0x231c46488851056 0x63c180805b025a 0x287c3be86f68317 0x1bf438087031252) (w 0x8a4468861305b6 0x20ac0c588cd0aaa 0x4b446388c9110a 0xee42d7418b80b6))))))))) (q (q (q (q (q (q (q (q (w 0xcfc1d784f0832f 0x15dc29343018796 0x5e2192c60705ea 0xc5a1c1cb030d6e) (w 0xc7c19f43fd8736 0x14ae18e83408a43 0x181c2bb82fd1209 0x13ca2d1c9191292)) (q (w 0x19ec1174195832a 0xe2612083888cdf 0xb8c170833f10f9 0x28c01380a08cef) (w 0x7960f28158804f 0x19ee17f80bb0849 0xb42356c1830a95 0x1ca2167c2cf03a2))) (q (q (w 0x193a168c56d0c3e 0x29bc3c846b18b02 0x15dc31e46b787ba 0x1b2601d89808c7b) (w 0x1b6e2e18b1909e5 0xc0e0b7870b0605 0x14e2372c91b0c7d 0x152a37bc58502d2)) (q (w 0x152a385c54900ea 0x183455c47298b36 0x1dce33186188ed3 0x14da3d9c51b0a71) (w 0x1f262b587bd8a36 0x1f7a3f6c45d10a1 0x295c27747df85ee 0x203628d870a8fef)))) (q (q (q (w 0x223e32d88258b36 0xc2421c489d9252 0x1444cd48ad88be 0x246e1fc85da91fb) (w 0x109248fca630851 0x4fc13e498185ee 0x146c3024983827a 0x1b0615586c0930b)) (q (w 0x270e21c80350875 0x27ba41dc1231075 0x2b224fdc49f0242 0x2c1a505c4910c12) (w 0x10fc13b82710496 0x2dc24984249427 0xb5c55a865a942b 0x1e1437f87a70f2a))) (q (q (w 0xb9412182ab0de6 0x962379c61f05ce 0xc2c2204a19931a 0x1e144f54a218196) (w 0x28a6191854893d7 0x90c15587851511 0xb7a515c2e705ca 0x96216fc0150016)) (q (w 0x7cc0b64a2d817e 0x28de29a843e945f 0x195251cc32706b1 0x164434c4a3b8986) (w 0x21340b5818a8d33 0xca4064827f04ea 0xb841d243298586 0x6c442643a585ce))))) (q (q (q (q (w 0xb6c0ba8189042e 0x364023889f14a2 0x52c38388fb0d4e 0x2f421489910e86) (w 0x184417082e5025a 0x22124c8c8650313 0x19944d94a4588b6 0x295e37187669367)) (q (w 0xeec2264a5b84b6 0x6244444a5f8896 0x255e22d89568313 0x10f2533c4c30a3d) (w 0x261a537c43b0732 0x10644c24a75864e 0x2a16334861694fb 0x47c1e484830a19))) (q (q (w 0x1e7416d85c50c6a 0x242c3b187070ef2 0x181c2b68aa50ece 0x2212544c89b111a) (w 0x17da54cc7fd09b2 0xb9c17282430c16 0x296a2fbc61f0c26 0x22221d2c3a502a2)) (q (w 0xe9252dc45b00b6 0x296c4328243017a 0x10a21d2c88d0c1a 0x6244324a5b817a) (w 0x2a9630b89a108b6 0x62655286650311 0xb9405e8a8d0851 0x2682546c60905c2)))) (q (q (q (w 0xf042d74aa58cc6 0x2ad62a685490302 0x113c1db84130021 0x11741ad8987089a) (w 0x116c54249878076 0x2af62ff844c9573 0x2a964328aa51135 0x116c2278ab91569)) (q (w 0xe944404ac98662 0x182c37943a588ae 0x155454c8a888de7 0x8a444d861f111a) (w 0x2bd60cb835a95d3 0xb84172861114b5 0x2bf6133853894b7 0x962580c8fb1479))) (q (q (w 0x11545364b078162 0x15ac51d4455881a 0x26be4d7865694db 0x2c4e158812105b1) (w 0x110258cc3ed0a19 0x104421d4b298612 0x224c00882de965b 0x2ce60fb859685bf)) (q (w 0x143259fc51b0a75 0x25ec4464b4789b6 0xb9450c84289697 0x135c16f4a1985c2) (w 0x187c5154b5189a6 0x225c30986f296a7 0x1994334889f1136 0x89411483828de7)))))) (q (q (q (q (q (w 0x2aba1c1c891103a 0x4cc2864aaf855e 0x10044404b558976 0x5d40d28885093e) (w 0x166c446851b0a96 0x24a448c865b0f16 0x48416c86fd0dfe 0x1ff45aa87dd0562)) (q (w 0x226c44b86130c3e 0x2a643328669113e 0xf742e147fd8c2e 0x2d444424a99845a) (w 0x2d6e0fa859696a3 0xb7c5afc4130895 0x146c564847b065a 0x186c13f884d15d2))) (q (q (w 0x19a43798865112e 0x227c3328b51110a 0x1bce3fe82df8c2e 0x185a3fec1750aa1) (w 0x154c5444ae98cca 0x187c11687bd111a 0x199427d889f1136 0x21f444b87bb0c2e)) (q (w 0xe441f9839507ea 0x291437982df07da 0xfce09682da85bf 0x166c379c2290b85) (w 0xe945588781101a 0xf64171855915f6 0xb7c444845d10fa 0x21344d0899085c7)))) (q (q (q (w 0x2a5430b888105c6 0xb8e16f8889110a 0x95a1d2c77d0b81 0x18c433549918556) (w 0x291616f82e30b62 0x146c493898708f5 0x224c13f884d00b6 0x221419382df1112)) (q (w 0x224e206828680b7 0x219414081891102 0x22144f4845d00b6 0x1532544ca451136) (w 0x261e193847b130e 0x17bc10f83831479 0x184c32d8b350b86 0x220413f86c28707))) (q (q (w 0x149c307860d10ca 0xb8411485b5109a 0x1c1c1f94afb85ce 0x20344468afb16a3) (w 0x2ac43c083830b36 0x1c8c47d87191252 0xf6433b871b1216 0x2a2416f888910fa)) (q (w 0x9da1c1c885113e 0x290418a864d006a 0x594361853b0a72 0x25042f2464d84fe) (w 0x4b422584cb0cef 0x6244408457081a 0x20342cd864d10ca 0x154c426888d0a36))))) (q (q (q (q (w 0x21f41ec83830ab2 0x291444d889f1512 0x221417182df1112 0xb8e28d89868313) (w 0x16e22e805b0c35 0x184c30f84911455 0x185c331889f1136 0x62444b82df1112)) (q (w 0x184c5a943838c22 0x11741c14941913e 0x147a1c1c05b10ca 0x1c9424186e3160e) (w 0x187c155860b1282 0x198c44f889b0c26 0x90c1c18881152a 0xb9c172805b10ca))) (q (q (w 0x185a02dc189112e 0x16c44243838cc6 0x2b545a5889a80b7 0x1e1452185f70c3a) (w 0x1ce439f899f053e 0x2f43088a5b1432 0x184c17382e50486 0x226c16189728bef)) (q (w 0x27ba4a0c4830922 0xa7c161889b0c12 0x187c44e87389433 0x184c16f88891416) (w 0x14dc1948314913b 0x7144bd85f90bfa 0x286444e889b0b02 0x21940c5812d1282)))) (q (q (q (w 0x1f740c488970bee 0x221454a88811076 0x15416f888905c2 0xca644f805b10fa) (w 0xa0454686c31101 0x198c44d888510ca 0x3022fbc189112e 0x3641588b410d36)) (q (w 0x1a9c58482d905b6 0x4448881d0e0e 0x187c3d6888e8003 0x227c30986631136) (w 0x61419485f70316 0x62444b82df1112 0x24a43b78adc8183 0xabc10c87390d0a))) (q (q (w 0x2c2416c82db1416 0x94406087070002 0x4b430f86130bee 0xca4331889b113e) (w 0x225c448881d06c6 0x61416f88890312 0x602d887d00aa 0x3065058a5b1549)) (q (w 0x90c30582ab13d5 0x2194096861f0c26 0x198c13f889b113e 0xb9c1728a950d86) (w 0x213444282df1112 0xca60c488970002 0x1d0c35380bd15a1 0x222419488810182))))))) (q (q (q (q (q (q (w 0x21340c4889705be 0xe243c243638002 0x182430982d901b2 0x226c44f812d0c3e) (w 0x21944d0827f0cc6 0x1ce417382e506c6 0x3043a186a70e0e 0x442683291102)) (q (w 0xb7c4448189112e 0x13cc19e852c86c7 0x4b42488609111a 0x6dc44d814b02ca) (w 0xb844d0827f0cc6 0x1d3c39f876305ce 0x8ec02380c11292 0x227a1c4c0510f76))) (q (q (w 0x52c0d88175147a 0xe24432824313ba 0x11c02887bb0476 0x1d0c47d86e306c6) (w 0x213419488810182 0x225c02d887d0002 0x616f88890312 0x16e448881d0cdd)) (q (w 0xb62060c30906a9 0x5fc0d94189824e 0x14ec517853685bf 0xd8e32584c88653) (w 0xe2628d81670a75 0xb622fbc0750899 0x54396466f8556 0x1a6e45e80110016)))) (q (q (q (w 0x113c225833106e1 0xcc4040895e86e3 0x1e1610385ae8edf 0x1eee0b2824904dd) (w 0x294c2d482330ba9 0x8cc0da45d58cae 0x118430b47dd82fa 0x21f601b816c909b)) (q (w 0x17e429c853703de 0x198c2c089730c9e 0x124430f837e9103 0x7645298b4486ff) (w 0x1044063867e9113 0xf8c1f68010911b 0x23ac0058644911f 0x2a4130824e8c8b))) (q (q (w 0x225e47d87429123 0x17fc44ec4b312b5 0x22f63098846913f 0x155451e86730331) (w 0x19a441f88470452 0x20ba4a0c13f027a 0x205428e89410316 0x4fc4c8494184fe)) (q (w 0x1bf416b495b8276 0x4fc09e8a3d122a 0x2646185835892bf 0x2d5a4adc60b12b5) (w 0x14b24f5c04f044e 0x5060a0813b05ee 0x662027c04f01b1 0x16043d941998452))))) (q (q (q (q (w 0x28660b583149417 0x213429c85370972 0x20cc28d89730b02 0x208c2ac8557107e) (w 0x199430c827f102a 0x1d52515c6650eaa 0x282c4194a2f8cca 0x208c2ac8557107e)) (q (w 0x20545158267145e 0x28ae332861904fe 0x2454522ca3d108d 0x4fc09e819b0d7a) (w 0x9fc40a8a2b0276 0x208a515c6650c32 0x205451580550eaa 0x28ae332861904fe))) (q (q (w 0x269c29b800b0629 0x1f542c081c50b4e 0x3642ac80b7107e 0x1bb407586a515be) (w 0x203428d88390dd6 0x1544138a2b105e 0x5a438f4a5b9046 0x1fd452d8a449513)) (q (w 0x20ac0c58a9508ba 0x2054096813f027a 0x185c515882f1342 0x1dbe02c876e8feb) (w 0x2916302854108a1 0x9fc41f81991029 0x1fd437580eb0cc6 0x296e28d8af68333)))) (q (q (q (w 0x4fc09e81991479 0x1bac4c14199908e 0x1e942478a10951b 0x16ec36188270282) (w 0x20ac4f4882307b2 0x1eb42f28887099e 0x28f437688fb12a2 0x4f454687630efa)) (q (w 0x20dc40e81bb027e 0x20fc515882f0c62 0xada0a0c7f50cc6 0x221c09386f10df2) (w 0x23ec37e87ad05b6 0x4f451e895f122a 0x20740e181bb027e 0x20bc3188251106e))) (q (q (w 0x2a6c2da856f1456 0x1fd4331883f0b3a 0x5042cd880d1066 0x260a0a0ca2b105e) (w 0x6640a0876711f6 0x258c4c14141908e 0x1004413419985b6 0x166c40688330c1a)) (q (w 0x132c3d6882b0cb6 0x4f44c1864911f6 0x1774515882f027e 0x19320a0c141108e) (w 0x208c2a988330a36 0x1fd4331883f13d2 0x5060a0882b04fe 0x2054114812d0331)))))) (q (q (q (q (q (w 0x20bc331883f0282 0x50645e87f51456 0x1bac41180eb0e41 0x20cc1148a3d05c6) (w 0x2ae44a0883f108e 0x20e409f813d0c2e 0x6ee22d827f102a 0x187c51e8a0f0cb5)) (q (w 0x504421813f027a 0x20342cd88470387 0x20540dd882f031e 0x63e45e814104fe) (w 0x186a0ddc39b0629 0x2bc441f42b7831e 0x2a5c2798635042e 0x4b430484910332))) (q (q (w 0x117422b8823104e 0x70c2cd861f056e 0x246445e81411086 0x28f437689510dce) (w 0x50609e813f108e 0x63c0a08969105d 0x1e2435f41419056 0x6662c18314831f)) (q (w 0x14fa0e1c3db09e5 0xef419942b782fa 0x256a37cc54b0a7f 0x1e260a088191312) (w 0x206409e8a51108d 0x7dc2ca47f58282 0x123c54748158746 0x5042018818903b)))) (q (q (q (w 0x1b6448a8a508807 0x20ce332884c9047 0x96a41bc5fb087d 0x1b9c32489890bba) (w 0x4ec09f813d147a 0x243a09dc1411032 0xedc28a48398462 0x246c4f08514876f)) (q (w 0x22f62658400907f 0x130c28f80b10276 0x4b44e082a90faa 0x1e244218665105e) (w 0x4fc09e8a510dce 0x20ac54a81411032 0x24543fa413b908e 0x100c413413d8db2))) (q (q (w 0xc5209dc13d0276 0x12e44d7413d806e 0x38c3178604827f 0x14620a0c29b0156) (w 0xe8c59c42e785ce 0x146622f889e8807 0x1e423c4c45d14e9 0x126c2d147918aa6)) (q (w 0x1f56308887e8b47 0x2c523fac55714f5 0x49c54848198c12 0x20ae3068a64904f) (w 0x29da417c60915c1 0x4a44f548438c26 0x20860918820908f 0x2b8a43fc6071609))))) (q (q (q (q (w 0x894347489f8c0e 0x1ade2a986b68d1f 0x1b6036800500dd 0x1be11e81c9047d) (w 0x20ba11ec41116c5 0xe0444f423f8936 0xe641ce8106905f 0x12142478368913f)) (q (w 0x4ec059822a921f 0x2b4c2fd8a368167 0xb0c26186530cae 0x545b4491b819a) (w 0x6a41a885d90b56 0xe6c0b88595062e 0x10fc13881d9006e 0x18a40a181f30876))) (q (q (w 0x15a42fd85fd0c56 0xb0c4be8ad30cae 0x42a2b4c4c3019a 0x55c12d45ab902a) (w 0x24ee49d8422902b 0x3b2181c13b0605 0x42408580070266 0x25f24a0c1f102e2)) (q (w 0x195a4adc6290962 0xe6409e495f8736 0x295c29649638a72 0x1b5a4bec60f04b6) (w 0x16e09d822f00b6 0x1b92117c28504f9 0x2c2a13ec3d90ada 0xb0432b428591c2)))) (q (q (q (w 0x15bc29342c18b12 0x17862f885e105ea 0xc0c1b4848b0845 0x1f3a36bc13b0cfa) (w 0x143a372c7af0932 0x12f432a43b7876e 0x7f410085c28a1f 0x26be26c83709307)) (q (w 0x17924f0c013000e 0xc9c4a24917922e 0x283e09a811493d7 0x28463d0870705ad) (w 0x2a122c2451221 0x5ba488c3f507d2 0x4ec001416f8276 0x19c609d86708007))) (q (q (w 0x19f23ebc13b0fad 0x4ec565467d8276 0x8ae09d822a9457 0x1b4a368c13b0da1) (w 0x4ec58146d38276 0x1a1609d8684946f 0x25d252bc13b15e5 0x4ec5a049758276)) (q (w 0x4ee09d81c694cb 0x160428d89630f79 0x258e17b852e838f 0x29d64608663117d) (w 0x29de11586b902f1 0x1b4253dc6cf0e8d 0x2f44e64a8d8456 0x231c0a88854951f)))))))) (q (q (q (q (q (q (q (w 0x2a6e5a687ac9523 0xcc01780ed0211 0x5bc348402f800e 0x20540a8805780ae) (w 0x8ac35940ed84b6 0x740adc15b02df 0x184426380ed0326 0xf642e1401d817a)) (q (w 0x2c008875a81db 0xda20c9c8d7002a 0x43408546918cfa 0xe644af41098212) (w 0x1ace0a8825a821b 0x257e0da802b035d 0x42a552c0b50fc5 0x2be20fbc1f703ea))) (q (q (w 0x2b462a78acb828a 0x95c12c802102b5 0x5fc198854c8043 0xe7c1ca850c82b7) (w 0x18441548a2c95ab 0x2b761798690945b 0x2b7e2b385650e15 0x2b8629b813d0a71)) (q (w 0x1522571c03d0665 0x1594578c54b0086 0x15d44ba4af38ace 0x2be6385819295ef) (w 0x21f629c887d0a6d 0x7362b38563039a 0xcca57dc31d0855 0x14a2581c45b08ca)))) (q (q (q (w 0xb5a0f3c1e303ce 0xabc4ba452992aa 0x1884245863492ab 0x2c1e02a819e960b) (w 0x42a585c0430899 0xb7258ac11f0906 0x158c29c425384a6 0x2bcc53445638ace)) (q (w 0x1c2c46b4b398a96 0x235c42e88ca9683 0x159459c48cb95be 0x2d020e9c56703a6) (w 0x232c2b385650cca 0x2d060ba8a509673 0x159c2b28b458a96 0x15225a5c7a111f6))) (q (q (w 0xddc2b28af31606 0x186c56f88d70ace 0xddc13f81d286ef 0xaac5a5878a83a7) (w 0x23cc30f81d310ea 0x19a44758b3911de 0x21d64658adf11ae 0x74c0e681a30a95)) (q (w 0xddc43a88e10ac6 0x1f520e6c5670aca 0xbc0b841d3817a 0x15c42b78974805f) (w 0x158e37782dc86ef 0x159631a8ab70ed1 0x95a2b3c3d30b89 0x1e2a377c1510c1e))))) (q (q (q (q (w 0x79429348759422 0xbdc3ea41e58a5a 0x114c28648cb817a 0x122c52a445389b2) (w 0x8840cf48d785ee 0x1ccc1f048e1829e 0x14b2475c3a90e67 0xd1a17fc15305fe)) (q (w 0x8a416b48ef80aa 0x28ac2cf8a3691e7 0xabc11282d694ab 0x19be096866e95bf) (w 0x1ad2579c48f09e5 0xe042e24b398d0a 0x2ce659c81789697 0x2932148c0cb0521))) (q (q (w 0x251a0c3c2d7030e 0x5cc0d8494785ee 0xecc1d585c2969b 0x199c25e8b2096a7) (w 0x1b3c3a384a29643 0x1b3e06180ae8947 0x18da3a3c4bb0215 0x188c31b45798af2)) (q (w 0x2d962dd88e896c7 0x16ea2bcc2af0af1 0x9525b4c3a90762 0x19720a6c14d054e) (w 0x2040224b6f8c4e 0x126c2458b0e96eb 0x128c1c68b4a96ef 0x14da5a5cb5308d2)))) (q (q (q (w 0x163c0b64b538bf2 0x21c449a87bc96f3 0x7660e681d8926b 0x27da512c1cd1449) (w 0x73452949f7839a 0x2c460e68b1094a7 0xefa50bc1cd142d 0x73450e43bf839a)) (q (w 0x2e0e6800a943b 0x52008c1cd0021 0x7345ae4015839a 0x2dae0e68b6a96bb) (w 0x15f2344c1cd0d11 0x7344c3457d839a 0x17560e685d4930f 0x223a171c1cd05c5))) (q (q (w 0x734444488f839a 0x24460e689109113 0x2b2a568c1cd15a1 0x2c3b841cd839a) (w 0x2dee11485c49597 0x2c5bec0150e5d 0x2dfe1f683e3111e 0x2e061f683e30e89)) (q (w 0xeae1d783ab067d 0xebe00a80111595 0x2b2e0b085850a71 0x2e0e00580150e29) (w 0x2df25c2c2ab0c7d 0xb5a5bec00b0022 0x8612b802103b6 0x76e15082a70da1)))))) (q (q (q (q (q (w 0x9ca12bc2b10fb1 0x16520a3c1470286 0x42c32a807700f2 0x2e1e2b6853084e7) (w 0x5a5c4c165167d 0x2e2e00580150022 0xd5a5c6c1ef0cad 0x445c14357872a)) (q (w 0x2e3e31581d89707 0x19f217cc2f915b9 0x167c32d4add8176 0x199c1f385109723) (w 0x2e4e56082d687cf 0x2d4e358858116a5 0x2e564af8173035d 0x152a37cc6f90a99))) (q (q (w 0x2dc3f94b978532 0x2e6e05b87e69733 0x1ade17b80510d6d 0x2e7617782ed0c09) (w 0x6d25cfc23312bd 0x58438f4ba195c6 0x2e962d4854a9747 0x6d20e1c12f0385)) (q (w 0x14520bdc23302f6 0x2e9e333851587fe 0x26a1f3c4db07cd 0x199c358409b80b2) (w 0x264c38f81d89753 0x6dc1018a1d0f76 0x19ac4d041b38366 0x2eae0dd85388f77)))) (q (q (q (w 0x196a5d6c7070f05 0x268c0d947298e52 0x8c40d741b382ca 0xd40dd49a382fa) (w 0xb7a01ac53b0a72 0x57c0ec41bb80ba 0xb7e13882770492 0x17342a74baf9622)) (q (w 0x2ec60bf89670656 0x6d204dc2370135 0x27da11bc23102fa 0x15cc57b4bb386a6) (w 0x2ed636486f895ef 0x2ede25584bb0029 0xb6a3c7c78f0845 0x166c5434bb9975a))) (q (q (w 0x29da543c80d0f7a 0x87c16d4bbb9306 0x2efe18a8a16977b 0x1e3a5e0c59b13a9) (w 0x7345d2478f85ee 0x17e43158bc383b2 0xb5c2da80d0978b 0x24a437f87a10cb6)) (q (w 0x96436c89890dc6 0x1c1c3718020978f 0x11b623684228043 0x165a5e4c71b0855) (w 0x843d64bcb83da 0x126c24589748043 0x1f2617887c8979b 0xf7c2794bcf8b76))))) (q (q (q (q (w 0x8b42b14bd18256 0x6ba5e9c12900a2 0xb6a5eac143028a 0x2f660978bd7845a) (w 0x2d725edc12101b1 0x128a5eec2b714a6 0xed42884bdf87a6 0xf1452c4be18776)) (q (w 0x11ea5f1c5ad0782 0x834493453f8a7e 0xbe617082f897cb 0x153a58bc1f1162d) (w 0x17e43294be78b4e 0x14dc5bc853a97d3 0xc340b5853a96f3 0xc36186838897d7))) (q (q (w 0x15321c4c74f09d5 0x4439544eb972e 0x9525f6c0150016 0xc8c5f34255965e) (w 0x28fe1838a3e97cf 0x18625f7c5870bb5 0x169c3a24bf18502 0x2fd62c481d897e7)) (q (w 0x176a514c5a71451 0x21f429c835103d2 0x140b641e98f7a 0x18a4258865486a3) (w 0x2fde49489de8bb7 0x14dc29c810d0279 0x1604331897b0bf2 0x174c3398a4c821b)))) (q (q (q (w 0x1540eb413d82ee 0x1429f45d3825a 0x193c1ca878c8ce7 0x2de618a8b7897f3) (w 0x4842b14bfb800a 0x2e3438f456380aa 0x87c0ed4b8d8b1e 0x2ace559881e97fb)) (q (w 0x2b6056847d0831 0x11f6121852904b1 0x17824f5c45913d5 0xb943eb45e18aa6) (w 0x1f5e307881485cb 0x912181c2e10605 0x18c449a42458c22 0xbfe30682fe902b))) (q (q (w 0x2e1a46bc60d11ad 0x182c06849358c0e 0x2e163058b8481a3 0x2eba39ec6070e79) (w 0x57416f4147828e 0xb86170870c85bf 0xdda386c55b15ed 0x18344ca43778ab6)) (q (w 0x2a3e3088a8e932b 0x2d2a52bc60d14ad 0xb9436b494d929a 0x2bde16189768daf) (w 0xc5c1a9817b0b29 0x9240ec843b0736 0x140f9817102ba 0x180c21f85351426))))))) (q (q (q (q (q (q (w 0x130c13885fd0caa 0x57616180cd04ee 0x26a0bdc91b0ad1 0x181c13e409b8262) (w 0x9f630486d684ef 0x25ea2b4c2f712a5 0x109236bc58115fa 0x87c1f9491b929a)) (q (w 0x195c3158bf492a7 0x3624bdca530ca6 0x1522509c12900a2 0x6044934b4b8e1e) (w 0x2acc0cf4b878656 0xf7c04b8bd89567 0x7cc4a04097825e 0x256c32b8ad30c56))) (q (q (w 0x4be25e89b30586 0x143a1efc59f0cc1 0x12f42d5810b162e 0x4be09786670586) (w 0x4ea287c5870ba9 0xe4418a45ab8442 0x292c0ec49418692 0x2b8c56849b3943a)) (q (w 0x292e0e885a90fba 0x4400a800b05dd 0xa9c1ef86d0962f 0x7a21efcbfd0542) (w 0x146c1c186630b02 0x2d9e18e8b6683d3 0x110237ac0c50de9 0xc4c3368baf8066)))) (q (q (q (w 0xb645fe82da97eb 0x1cc065810a97fb 0x27f628d89fc97ff 0x257c600c1f302e5) (w 0x8140ec4c03835e 0x1e41188682980b 0x7245a6423194a6 0x19b25a6c7850d07)) (q (w 0x1b42603c51b02ce 0x1dc2156c2a3055a 0x2e5c4934c09818a 0x183c3594b978a36) (w 0xa9c112847c8d67 0x17e430e87289817 0x2ca622f8b288e53 0xdec008801505d1))) (q (q (w 0x20da606c313061e 0x94c0cf4837862e 0x22bc2aa88a884a7 0xdec1754c0f837a) (w 0xc2c1828411081e 0xd7421d83230656 0xbb2608c46306b6 0x10442a686c9028a)) (q (w 0x1104016834d0bfe 0x30462318c110876 0x20da609c55911dd 0x42c5ff827300f2) (w 0x1b1c12942738986 0x52437c42538e0e 0xeba41bc00f028a 0x2725ffc4ad097e))))) (q (q (q (q (w 0x305618b8031005a 0x1ede114822d0f6d 0x305e1c883b90021 0x1bba3bac6d30ee9) (w 0x90c37745298a52 0x12b420784389833 0x95612a80d89837 0x10cc60686290d61)) (q (w 0x160440687bd0b4e 0xbec2964c1d8706 0x2bf2296c55702a6 0x1dcc4b988810bf2) (w 0xbb24b9c5810d62 0xb044d94afd86f6 0x308624b84f2983f 0x86416d4c2387a2))) (q (q (w 0x8d611a81d8984b 0x3082613c21f0559 0x29ec2524c2187ae 0x13417d881e894b) (w 0x2266024889894f7 0xab2342c2a70d09 0x2ef637882d9177a 0x2d962ad855d16c9)) (q (w 0x30a637881db05b1 0xbb2615cc211779 0x12c5ac4c2d8016 0x19c40598674985f) (w 0x4ea35cc6b50d72 0x19d41154c3183ce 0x54c01240b38166 0x7540e88c1e804b)))) (q (q (q (w 0x14d629a827483ab 0x207a33ac2070361 0x3ac1ec822914e6 0x1142539c77d1486) (w 0xbdc20e4c1f8a8e 0xf645b2441d8aa6 0x17d44ca4b6591d2 0x5442ab82f712fa)) (q (w 0x30ce22d8ae8932b 0x27522afc2f70abd 0x124c45d4c358b4e 0x30763318c1c986f) (w 0x23d261cc1771519 0x2f1a61dc8db0cd2 0x184c30f860b0486 0x1354253850c978f))) (q (q (w 0x9de24c8276987b 0x30fe2b685550b79 0x29ae2a58a6b0a91 0x21c2620cbad0b81) (w 0xb3248fcad9123e 0x4a43d84c438422 0x311619084488f63 0x1a64af80690369)) (q (w 0x116626b84591889 0x18ee31d85dd0c7d 0x18fe267859d0bc9 0x2ec06c801f0849) (w 0x1d3c4a487590d4e 0x311633d8a56803f 0x59c29d802d0361 0x206455f8954988f)))))) (q (q (q (q (w 0x21d240cc6091232 0x2c9400b48758c3e 0x120c24884990e5a 0x1b4c3b6857e92ab) (w 0xb2609482c88aff 0x175a3b6c02d13f1 0x62c42a49f98b32 0x26542f88568964b)) (q (w 0x5140a4854c932b 0x5240a284ea9893 0x2d52625c1cf028b 0x1d042684b5587ea) (w 0x14323a0c8d709a3 0x8a443a4c4d87ea 0x5240a18538989f 0x14f62c6853c98a3))) (q (q (w 0x1a3258cc4bb1631 0x3b2629c1490286 0x16c40a24c559772 0x10741c44145839e) (w 0x26521c4c3d90922 0x15cc4824995817a 0x8a40d0490585e6 0x26344ee4c57825a)) (q (w 0x13a4c6c151132a 0x2f84199404f8252 0x26964d28526932b 0x1ffc26c845b0891) (w 0x1ffe0a282ed05d6 0xde43ff812d0325 0x1ffe0a2836d06e6 0x1ff25f0c06506b1)))) (q (q (q (w 0xbbc33081cb0b36 0xb6c37e814505d6 0xbac114886718b3 0x1cc43ff814505da) (w 0xbb4175886698b7 0xbbc5a54c5d828a 0x64a5a5c14505d6 0x2a0e226845b1506)) (q (w 0x2a0c5f6845d17c1 0x1dfc5a587ab12a2 0x1c5462e8c59045a 0xbac174837918b6) (w 0x514176836d06e6 0x24121b6c7310ffe 0x2ec11543798936 0x152410685ae8eff))) (w 0x7ff8a9a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,26911195140),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,51177002020818886387481087039577915401),(15,1589821251701178373),(16,948297132631016200125018423336),(18,1072086601907026440054445768709),(19,7674638256168252850309),(23,37887460549781589250162963966414012573),(26,8449626715836416032917),(39,153934379515921),(41,4169450589554852831249),(43,2656628406180888256516),(45,277316100032297702698772463620),(52,60453080175277038141309062),(54,109962438246537),(55,131953274978448),(58,13356032097),(61,15790975927630359339028),(68,92368641007625),(70,7969952822025031950483),(71,228702445502496),(72,18857984032),(74,3394583752916426981384),(75,62128917282833),(77,6383334645262242160775),(83,8191075032088595030158),(85,12081062043),(86,117661972979867),(89,14943123747737004408861),(96,8449581680390435315910),(104,1711436586065690677),(110,18925707291),(114,9224371956933029240979),(116,138555311235258),(117,3481897),(118,111225344864159682557190192),(120,12987070831177568526368),(123,101716705206406),(125,1261037034869424133),(132,67405731857672160349945996),(134,9335137994715539505340),(151,626466576951970530033482834068),(157,307041168527758110209454997532),(158,4353940563682241404969),(159,77380587521266241387331744),(160,76170665509897843189719195),(162,1335409),(163,6789217066326523355284),(166,1387137825308483604),(172,10773132750418941878276),(173,124259243729031),(174,1139527816062607517),(182,810742502202318980),(183,19663437828),(184,1026915284316102788),(185,1026919682631049348),(188,161631296618535),(189,1153060607123431581),(193,13356032126),(195,96725503081953778834153509),(196,175928370495517),(197,125356473065513),(199,89767022237457257977364516),(200,138554573062360),(201,1008926177124515936),(202,1585320401323024416),(203,131957436063918),(204,72846525419913222427287684),(208,31433842382078812738453512),(210,4686035995257209143328),(217,9335083926778918805640),(221,905324691513966727),(222,1080989261941514281),(224,26307313735),(225,1585320401322975249),(226,1139543210634682525),(227,9335137994716143583432),(229,227057674731558),(230,102266125492391),(233,1878047778421571637),(234,9445872508950931792053),(235,3579091732647238598664),(236,102266259734690),(237,1819512527668027438),(242,59156568563266547544185103954687098884),(243,107598678058756990325727277),(244,9335137994714801143976),(248,125355601207437),(251,8744747577974843482260),(263,7047444454062500708488),(277,27179630596),(279,1396180759765016614),(280,42041054615508068115742951271843471505),(282,8892168410377017901201),(283,828758550046187656),(286,8412688192242479177875),(287,15385147564608570695757),(290,1387155418501308469),(295,102266662445202),(297,1072087508048020365558646218760),(298,2213847999418753777672),(299,756690507694317608),(302,89464237222577360865640456),(305,9297861642867715055701),(313,42041703709567881475056924164462117009),(315,309519165702428374188352077853),(318,56494725384532895667503592564140294148),(322,1026940575633997924),(323,118761685926089),(324,15975429839976319565850),(327,1135011022027194523),(328,8449599696438547423365),(332,131957435981998),(333,124258908332187),(342,1819512527667970077),(347,132504440135849),(352,9445872508950931742893),(356,175925887311889),(357,76169189653278907144831124),(359,1564830),(360,314474553264290115619553845296),(362,34155880916661280966967316),(367,6936804533563708219540),(368,262473514794756239832910438404),(369,125908511432872),(370,3911092595229719101444),(371,27381235811),(372,887298196832829572),(373,896305396087570564),(374,950348591616016516),(375,124804368744580),(380,3911115114327367557189),(383,107598235323386772274356229),(384,871608923411475773052359835680),(385,450401749011308548),(390,125907571646597),(394,954875284611965060),(395,1026932878649892996),(396,1026937276696404100),(397,1026937276964839556),(399,21878128711),(402,107599010100150317097787465),(404,8449626707038980866180),(409,963883583378350214),(411,194072326029406),(412,7220825053633943386419414843031561),(423,66497856775239681491239059),(424,810742502202318983),(427,8744680039376146169992),(433,77682228675858689999601820),(435,122060220711078),(436,15053020595190753755202),(438,968354193227153521),(440,999917878961782916),(441,932334193106534532),(443,279807395833728110513388732462),(444,940937193163764750515459170377),(445,119860593524899),(447,314474553264276597673174933536),(449,16980517080),(450,4686022487209388245024),(452,37783101282034715055530057),(455,126034501605920164077404172),(466,15680241429891399680048),(469,12101532538946816909380),(470,118761685926023),(471,981897982156111924),(475,9445746396616225054880),(479,8301953676907440758941),(495,1000293939306801620494789812256),(499,76473450434699699634307231),(505,21475631152),(510,1067478469435760772),(512,14899929301),(513,138554573168781),(515,8228220748206916026504),(524,981902380739747986),(526,126035128889805808591347785),(527,950362887616233620),(530,1531274456545656852),(533,99136086627470547662479430),(547,8265141248603498594400),(553,68010194889106355112902815),(554,1139528917520589001),(556,1013428127752904905),(566,15532680978203457241156),(573,124258102870150),(574,522450545680973844),(575,141295700902000),(580,12987079838376621506589),(593,2515281263158786803703400460992540),(594,2515281262251981731506388558430236),(611,1387155418031472676),(616,32040076422541273222185026),(629,131956563361958),(630,77682376213771486198284424),(647,633901773564526874200961728669),(650,77380144799410672119316625),(652,1022440824767094985),(655,120960709206164),(656,99143944953953997900292164),(660,3726512548007385628713),(661,12101960372664677203976),(662,107598678045244540498288645),(666,71637304308265030409142420),(670,9335083949870273822884),(671,8818561598410118725766),(687,107598678072269438676803657),(688,124809469681862),(689,2693494877130267533332),(690,2535603292888878156238794730913865),(691,111225344855152481960271920),(692,12544240880419607224340),(700,14020088513050675290157),(701,13429734148748914294828),(702,65894390187793823386845316),(703,307042076882518952194490089516),(709,1265564827779727392),(712,972891882211819653),(713,1135039063399366860),(714,1080994217999302828),(715,1135039063399170220),(716,1135037413527748780),(721,1878069770868924493),(722,175930249445405),(725,2515281252579394438837504741548060),(727,131957436039342),(744,62870636653085369849487502),(745,3579091732649990234132),(746,633901773564598940041336864925),(749,1139540462795194525),(751,116011765661830),(752,13134590742770001485897),(754,210015244632158),(755,562996686222671901),(763,972895731106242657),(791,138555311210682),(797,1711436585126035516),(798,940872213290279993158461399100),(799,1720444884227989583),(802,1080983771162443888),(804,572024229193990182),(806,636377653200402804079133630633),(815,227057674862686),(816,572017632124207136),(822,1031448573777313925),(823,175930249846837),(824,26374324228),(825,8818561598410118725765),(826,8818331890087829471368),(827,4685968444013859700768),(828,128450877253388956818538501),(829,1531279404817883141),(830,27448066052),(831,945855437886095507),(832,118761685925959),(833,564555066070058200467288162436),(834,14499618257035206238254),(835,98966516178965),(836,64382089111547529435299997),(837,15237560077027937501210),(838,125909249663140),(839,4612208498112744235040),(840,3911115110478942584836),(841,3219725),(842,3318029),(843,209460992016416),(844,68916741666351189388239046),(845,981901280825409620),(848,14295834808),(850,3514649),(851,3547417),(854,130857051938942),(855,3514653),(856,9445872513900143747292),(857,11363649242107862130708),(859,4612194980716322824209),(860,10884840051520903053341),(861,3350823),(864,563012082606710825),(865,14430150840),(867,3547433),(868,15167725703),(869,14499618272979467206722),(870,3449113),(871,7748447760357637963923),(872,1819512527466643500),(873,1842030525603495980),(874,7969930299079226695815),(875,633901773896662856317873365173),(877,279807698175895011507852148768),(878,1008925627771379911),(881,3547445),(882,9297861653862831333392),(884,10920940906132697063462),(887,11363649245956354228265),(888,14942340130748496445506),(889,13577312605488242360361),(890,1139529467276009619),(891,1085493419445756077),(892,1017931176953036934),(893,80273342496875),(899,3547457),(900,3252551),(901,15973761121),(902,309519165997544756919495245870),(903,210022760964190),(905,3318087),(906,756685010740740136),(910,3023177),(911,1139536614974136484),(912,10920981438529343397926),(914,130568490055422470280331314),(915,1026900988382969956),(916,1720513057505927286),(917,900800198816596040),(918,954843394345042004),(919,1134987379439861884),(920,80273342496894),(921,2271892347914856037619194541916176),(925,4279914870218672078880),(926,14020088513050473963612),(928,462804790350095960513441234820419295977538),(930,119860593524862),(931,68009641365157813406564492),(932,123708548481192),(933,1080944183911415920),(938,17181712585),(939,117657543164036),(941,1008886589873487968),(943,1013431426488451100),(944,27381055559),(945,3481957),(948,12544240884268099321929),(950,623994324093684069876196778117),(951,968366839288701063),(952,810728206269186100),(953,16980517048),(954,33854018603818425759678508),(958,3481969),(959,222656809418773),(962,131957436039345),(963,138548934582325),(964,118211258949768),(965,14020088513050473963580),(966,77380587633869427754893516),(967,2353026940507877405003853953908809),(968,13577366650332836864017),(969,1026930674659663941),(971,309521886338974361763887595540),(972,98966516506685),(977,3137845),(978,1585329197751697481),(984,10604380193),(985,15839568036),(986,72239811764105944402854024),(987,92368641335345),(989,1135039062526566569),(990,15839568068),(991,109960826789897),(996,15368822853),(997,227065191194718),(1002,15384967400829514850324),(1003,11363649242107861958661),(1006,1085468677011480712),(1007,12544240884268099248157),(1014,977399327914262568),(1018,12101519022650443767849),(1019,38387896309796550080167968),(1022,130857051930663),(1023,131956563624134),(1030,15973785697),(1034,9334935305787561246772),(1036,567611759361722722525695781234740327628846),(1038,12987016787981436035104),(1039,99136086640987943144554504),(1040,4280081520999084359709),(1041,169883069751334),(1042,15368839265),(1043,563017031416029213),(1045,126034501659974905484714052),(1047,114861087508177387602452557),(1049,16980386005),(1051,14362935459),(1052,62870599741582824055120008),(1053,436895897662758920),(1054,257520848017045989605989679112),(1055,53174312725013603604717112378764369980),(1057,1720545490481061935),(1059,2751627281),(1062,17181712597),(1063,107600485893721058859302980),(1070,17181712599),(1075,118211594469471),(1082,4686036006804832878640),(1086,8707894651362471149736),(1087,940942028867007175288410374204),(1088,9335137994716076212392),(1089,4612100396326377136148),(1091,1720444884563533915),(1092,76473265944715673285705885),(1093,123314603042287727034376258),(1094,117110136324243),(1095,1013429776953188487),(1096,102266997989525),(1097,118761685950665),(1098,64079746868077093224218708),(1099,2793783),(1100,1261030437799829509),(1102,8302007727800893153481),(1103,7564052382712339865754),(1104,1441214007192395808),(1110,8449622216635707965641),(1118,14430150751),(1125,15385039467770274086965),(1131,12544348975607361216585),(1136,10920940921525658525704),(1141,2271892347914856037618094694744080),(1143,12101532530700077006889),(1145,175929444237353),(1149,3547447),(1150,12101573076290862874641),(1151,6936804533563372576901),(1152,1720444885033467998),(1153,210015244755038),(1155,8191327261708562890804),(1156,314471832406347153318309265428),(1157,3416421),(1158,3023205),(1159,123314344747336099095494722),(1160,1013429776952729733),(1161,169330495422517),(1162,3383607),(1163,38387564232378274579873840),(1164,3416445),(1165,33618328954093348772453064021560416958756012916756),(1166,7564052382712138514580),(1167,484618587310121850950680875282186333749268),(1168,131401304367238),(1169,544759509646406076895413289100),(1170,16175079608),(1171,15369552038),(1172,3383679),(1173,6936791021115222950025),(1174,7969952822025367224453),(1175,7969952822025367494789),(1176,11363716799950764785693),(1177,169330361147421),(1178,107599010140684363212816420),(1179,14496997545),(1180,977380080823631924),(1181,2353017033360195295243216618029064),(1182,115154464449364470646194244),(1183,3137889),(1184,954878033323925636),(1185,8302007728900404797638),(1186,1013430327178879174),(1187,881448370657337257603008897060),(1188,3416405),(1189,881516070503235676836121051156),(1190,61147003104702867452716371966354128924),(1191,124259243991206),(1192,3514721),(1193,175929444540463),(1194,4361203391989789400602839052197981),(1195,123709488251039),(1196,828761841332428821),(1197,1153060607526084765),(1198,999917878962102407),(1199,828759099802173573),(1200,3137857),(1201,881448370804911217339645108260),(1202,176479535513638),(1203,905324691983769735),(1204,15101255864),(1205,75564874335441879278280861),(1206,1139548157295566941),(1207,3137905),(1208,12544308441011691626564),(1209,9445872508951536042152),(1210,262470492037476332793191841836),(1211,846777897163399315),(1212,123709958054101),(1213,77380587593326032367927453),(1214,257522057164172478927826354196),(1215,9335025395928627650708),(1216,12544240884268099248148),(1217,13577312602188096593959),(1218,137454323122354),(1219,124259243991208),(1220,3416373),(1221,9445872508949925167261),(1222,454910296507981865),(1223,25692699239112873404039188),(1224,7969952817077363474565),(1225,1022420481855627428),(1226,633893310308999296356407574662),(1227,972895731106521223),(1228,9334881263146218266772),(1229,99136086640974748669059080),(1230,287231408959917638049996210196),(1231,3514709),(1232,17181352105),(1233,828758550046343313),(1234,59155838735751448906827414835320078404),(1235,1139531116677685405),(1236,9335052421375286984858),(1237,1022418282630906004),(1238,12544308434413078077460),(1239,8302007728897183178884),(1240,828759099801927815),(1241,77380587498728999716487330),(1242,8191340745017036873870),(1243,1080943083862237225),(1244,8191210148874180337809),(1245,703187724824897537175839735820),(1246,13893165128),(1247,7748722306209400887378688766148628),(1248,571990141380640800),(1249,990910679573217413),(1250,4612235510911798231069),(1251,972891882211311751),(1252,828761849185280148),(1253,131951059410985),(1254,4279914870218672046100),(1255,968371786755506323),(1256,277332120402534598015944507438),(1257,1017935026519163058),(1258,15973785798),(1259,1135017067729715261),(1260,35061062616831362475491348),(1261,9298185943824139460677),(1262,169330495365156),(1263,210015244730462),(1264,1013428677843869843),(1265,138555311251631),(1266,38388006981251042021621798),(1267,210021687222397),(1268,14430052536),(1269,123709756727497),(1270,3121473),(1271,4686036008453496340512),(1272,210015244730478),(1273,107598124629397786098835497),(1274,3837138962656239288328),(1275,77682782100701645718757512),(1276,623994626362140554120622637228),(1277,4686036008453026578461),(1278,125908377215140),(1279,1017933926403367090),(1280,968373436358566035),(1281,14496989352),(1282,14496989225),(1283,3449161),(1284,257520848090832965900827885576),(1285,139104396026020),(1286,257520848090832965900962103304),(1287,8302034719708084838542),(1288,25568968752),(1289,153936526999569),(1290,1531277205324726301),(1291,9298240002969432588484),(1292,69218825511269061470101669),(1293,5213205735017699780030608983892137),(1294,1139514621721690274),(1295,3449129),(1296,8117540287063193264261),(1297,1010197459362789713817104908354),(1298,76171182104325592368906373),(1299,1387172460931489828),(1300,132506319446217),(1301,26642759684),(1302,1387155418031472669),(1303,16980385993),(1304,6789194545579271790725),(1305,4686004472810677379104),(1306,571984643688284192),(1307,1783483730447679532),(1308,972895730502500488),(1309,9335178530960543547549),(1310,170432825540646),(1311,1139536614974398665),(1312,1139536614974398628),(1313,3481929),(1314,9224448519225938165938),(1315,29058531360),(1316,12987079838376621940768),(1317,596751784067862054622849237161),(1318,170432221585446),(1319,8191210140077952999566),(1320,170432825565222),(1321,1139514621251829917),(1322,314470926228545305310361124868),(1323,841831266974935055394060533764),(1324,999894785526587534),(1325,130857253396681),(1326,141304157569121),(1327,118761685926095),(1328,8153843723933491298312),(1329,107598678076773038304157764),(1330,1819512527466668073),(1331,1139528917520195732),(1332,95668787273862),(1333,130857051734184),(1334,9335178518314481852525),(1335,972894631594926228),(1336,8117540287063797440645),(1337,1052283189384355031163605426184),(1338,1157541660789178452),(1339,297262866858565636),(1340,1139534965237235890),(1341,812122821762991257833175326725),(1342,75566313316602463133253778),(1343,101716906598567),(1344,14020097521899197399100),(1346,16175079640),(1347,111229624896099299399311440),(1348,1139536614974202029),(1349,23689920544),(1350,3911007013090755969028),(1351,382838957232504864),(1352,1026938374059368485),(1353,12101519016052702871593),(1354,17181630677),(1355,12987016787981905764384),(1356,13577312605488242302993),(1357,25703186464),(1358,122060220833993),(1359,3137817),(1360,4612235521360849764384),(1361,572025878662783014),(1362,954848888547090453),(1363,10920981455571303841800),(1364,12987070831176964505632),(1365,1711506404651393084),(1366,14020097521898996146236),(1367,14020088513050675388461),(1368,3514697),(1369,2292169806059954773563903186337800),(1370,1080988170349756551),(1371,3121493),(1372,16175079639),(1373,1711436585663029340),(1374,124809067028678),(1375,1711436585662906427),(1376,14093884496544902029359),(1377,126045754227898115567419430),(1378,68725651447861),(1379,68725986992181),(1380,124259915194503),(1381,1085493419445690537),(1382,210015244697707),(1383,1531274456545656865),(1384,1071965575448985769),(1385,77380587498732848476881044),(1386,8744770122914773704864),(1387,1017933926738911410),(1388,8412616116498780954676),(1389,118761685925983),(1390,224855832674325),(1391,175930249977901),(1392,8707894651364618895560),(1393,963883583378350217),(1394,8855464086055177527368),(1395,175929444540457),(1396,16980386008),(1397,1261054627055468549),(1398,1261054627659644933),(1399,999916777772368014),(1400,15973761159),(1401,12986944723789992796192),(1402,72544367693433017367642248),(1403,1139511872942481555),(1404,8781668115761466032332),(1405,99139259521503217662427209),(1406,65894242622850078675615876),(1407,1026930671908069381),(1408,238052790648870),(1409,1013429226996031622),(1410,14020088509751603454037),(1411,10920940906132697063460),(1412,175930249535520),(1413,972895731106242695),(1414,153942432579592),(1415,14610298737421724516418),(1416,851279847053607069),(1417,21475860509),(1418,6936682918229545033761),(1419,124809201172684),(1420,68010268680581851062206621),(1421,279807093712985204193264795680),(1422,10920940921525859852293),(1423,14430150857),(1424,76473450434678256271859860),(1425,900812295524917382),(1426,1026938374932725857),(1427,118761685827679),(1428,8449622216635707891860),(1429,900805693085909013),(1430,990910679572709523),(1431,2531609),(1432,169876694138888),(1433,1080949679992774677),(1434,1720444884563640379),(1435,1085485721589112977),(1436,3910970977696532987943),(1437,2271899778577775274351287710793772),(1438,3911115110478942625858),(1439,15369535652),(1440,170435510526005),(1441,119861130412236),(1442,1396246741536202805),(1443,68010194893607205894095007),(1444,130856783634630),(1446,39881687934005673171805183348067860612),(1447,12581134361969151213609),(1448,29058932784),(1449,9445872508951536042180),(1450,68010268680581848243609745),(1451,26390426714120),(1452,99135754586070623149162501),(1453,1135039063399170237),(1454,77380587593326033978753186),(1455,122060489294039),(1456,68916741670855888258367620),(1457,14020088509751603200059),(1458,13577884560991651110985),(1459,12101960436988187844616),(1460,13577312604388730724423),(1461,564566552341255224669725327508),(1462,122408425186410819356295234),(1463,1720444884563509307),(1464,119688342092277903713206338),(1465,132505581248678),(1466,7305658338148032249991),(1467,119688268305299409180672066),(1468,5132016674573996467982646822371460),(1469,13577312604388730732585),(1470,1135026966690889852),(1471,9298172442926567202940),(1472,1013429776953188478),(1473,981897982156013608),(1474,1711436585126035509),(1475,125907571695751),(1476,125907236200617),(1477,981897982155915292),(1478,9445872502354264948909),(1479,1139548706112372898),(1480,14093884496544902553647),(1481,115464222261428491102158895),(1482,68915560930597689567289510),(1483,131956764688550),(1484,85770363379733),(1485,1008892084881104917),(1486,9224173766658688598148),(1487,8892159402078050238597),(1488,529900603873446858035872211110),(1489,1139536614974136489),(1490,132506319184038),(1491,76473450434699700238286993),(1492,9335178533710396661980),(1493,69219342056131922356371588),(1494,3023169),(1495,8117540287062857785477),(1496,9482711931910173827207),(1497,5213203259137621209263462988292265),(1498,1017931176953036937),(1499,1013431426018943123),(1500,24763564064),(1501,911158024905727087188285644804),(1502,6490650879657268016648745268805661),(1503,623994323798635252136325742724),(1504,15369551983),(1505,8892348559309915103394),(1506,9335183037306198368418),(1507,4686036006802081357844),(1508,125732454658992389506015302),(1509,1135039063399170225),(1510,2535563671855448907461402672087084),(1511,111229624522298881059979333),(1512,1585329197751697425),(1513,508946894093975569),(1514,101166882300067),(1515,175929444007953),(1516,175929444540433),(1517,153933574209544),(1518,633901773564526870352671031453),(1519,168798831488399070400004514319924462108700),(1521,131405532364959),(1522,131407009071279),(1523,132505044328614),(1524,1153060608063275196),(1525,1031448572972146821),(1526,981897982156275784),(1527,9445872508950126633136),(1528,17181343912),(1529,1085498916467212414),(1530,8449626720235536687237),(1531,227057674960990),(1532,77380587633869427754893521),(1533,5132016674573996467982646822371463),(1534,14906410425567597207584),(1535,9335047913926496256052),(1536,1067478468093321348),(1537,71637267356225689452093606),(1538,860289795288826018),(1539,125908376952965),(1540,64381941429492603098791988),(1541,522479682739085332),(1542,1031444175731146949),(1543,1080989268317118505),(1544,990909029970157716),(1545,12101573063096723341353),(1546,564563529583925776382690467982),(1547,1076480171736342663),(1548,1387164214594281513),(1549,1139531116745236676),(1550,1139543212245557345),(1551,1076482371162357927),(1552,12987016787980898795549),(1553,12986944719391476154397),(1554,175925014896672),(1555,14905478176593420886045),(1556,6490633543660572011995913267822624),(1557,58492522465415955934092620724577763357),(1558,65894242622850079749456006),(1559,12101532542244949114885),(1560,3969701444668399836492560084647791767146840092),(1561,16980386007),(1562,132506520772806),(1563,954821951384952861),(1564,32038969451238373185609732),(1565,1157563651021733984),(1566,68010158000121807321170079),(1567,111225787599531549271654441),(1568,11843318662559812943920),(1569,16040583354),(1570,102762605831901251879157780),(1571,8449626696043126374533),(1572,1622179),(1573,1966243),(1574,68010268698602297154076817),(1575,4686036006804832878633),(1576,15839568035),(1577,15369609379),(1578,34156213156237182746624032),(1579,34155991763752312031576072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1556974 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffa482c4570879 0xdcc17582ef0b62 0x118c21c4a83828a 0x2f86177847a9697) (w 0x2f222b2c6090ac9 0x112a20ec3d9083a 0xad431b4bc989a6 0x1e3a15ac6d30e1a)) (q (w 0x1c362f685eb0bba 0x2cf23c7c5ff0e15 0x12141ec842b16d2 0x2fc4d64b3d891e) (w 0x2fe4a48989145a 0x26b6322800b1505 0x129c25983230e89 0x18ec4f688a0945b))) (q (q (w 0x316e158812118b3 0x1d1262ec3230d31 0x234262fc3e907ea 0x2f44614c6188ae) (w 0x108a631c87b18c2 0x18344a4890b128e 0x16602c89b0928f 0x21ec4618c61126d)) (q (w 0x3196630861a9363 0xac416c4c6784ce 0x31ae1968c3498d3 0x11cc60684df0801) (w 0x103421e85330c0a 0x218c468818b0a3e 0x318412f826b1026 0x26c463288c310f6)))) (q (q (q (w 0x317c5a344739186 0x4140f880e3181a 0x12dc06684410216 0x4a43f988130fa2) (w 0x1fca0f8c11f0242 0x14ce24184b718b6 0x10ec608840f1701 0xd52299c56d0a66)) (q (w 0x2ca41848505145a 0x19a447b853311ce 0x9ac419884d11f2 0x1416630861b10c6) (w 0x67c075870305b5 0x19a447b82290ab2 0x14144598055109a 0x318423988dd03e2))) (q (q (w 0x21ec4d8886318ce 0x2eba0f8c8c30296 0x9441404473806e 0x14da299c61b0a0b) (w 0x3184299484d8b06 0x28b626e8b5e9363 0x2ca630582ab0e75 0x23425a3ca9511a1)) (q (w 0x114e46e84b708a6 0x317c2078bc911a1 0x1fcc3e8846108a6 0x4b4090812911ba) (w 0x90c39d4453823e 0xaac30584530296 0x2d1c46e866511f2 0x24162068904975f))))) (q (q (q (q (w 0x262437f845305b1 0x284c3e844539186 0x1cc44cb809b1166 0x11cc37a80b102e6) (w 0x130c22b840d0a3e 0x114c15487f311a2 0x2d1c12885b10cd6 0x230c4d88baf09ca)) (q (w 0x26e37086a503e2 0x1bfc04d866f08fd 0x7c45d78b471312 0x318c4bf409b9186) (w 0xaa405888f90fe6 0x90c513825b0556 0x114e0a5860f04a2 0xaa447c8a3b0fe5))) (q (q (w 0x114c2fd8a270556 0x52c0b981f303de 0x5ce473860f04a2 0x1fcc63184c30881) (w 0x96c15582a911f2 0x183c1288243144e 0x26c0b980370066 0x230c0f8814b11ce)) (q (w 0x26e1cf87bc8067 0x13743a28c0d0872 0x115c206840109be 0xce461803311a2) (w 0x204a0b9c1c90b5d 0xeec60640338066 0x10341b8844d08de 0x15241e0844883df)))) (q (q (q (w 0xef41e0844e83e3 0x1304257800a84b7 0x250e196894288a7 0x2924cbc09f0fa1) (w 0x232087c09f021e 0xa3c085408d8822 0x49416e428f8206 0x17c44d241258562)) (q (w 0x242c0e98429053e 0x2f7a0e9c6111292 0x134c5af49a5879a 0x173e2e7835c89a7) (w 0x10ea4d8c4af0875 0xc0a063c411018e 0x3d421280550716 0x1abc4cf889901b2))) (q (q (w 0xe0a07ac0b70d4a 0x1ab44ea438b88ba 0x2d44e646ad8a36 0x182c44cc2430242) (w 0x8641f94baf8562 0x30945b686d09793 0xdac1ba84c897bf 0x21ec45e86768993)) (q (w 0x166c62fc86d025a 0xf642a98871101a 0x15f4190800a98c3 0x146c12d87fe8afb) (w 0x318e193845d101a 0x1ffc1b583b918b9 0x146c3364c5d8a92 0x11bc1cf836298cb)))))) (q (q (q (q (q (w 0x10e43de80c509ea 0xd8e22b840d120a 0x297c4c284791819 0x319e22b840d0152) (w 0xd8c63381ef0875 0x115c54a815b0ee2 0x301c28d881b081a 0xfd41f483ae86c7)) (q (w 0x22e109808a8ee3 0x2f322b2c70d0ac9 0x21d42ce82a5055e 0x1554309822905a2) (w 0x319e02a883a8e1b 0x26125d1c51b1745 0x2af462e447188e2 0x11741938c63157b))) (q (q (w 0x21a420d886d0716 0x28bc437438b90f2 0xe2e43488790716 0x2a7426e857d0899) (w 0x1fec40d840d08aa 0xe2c49c886b10f2 0x317a1c5c86d10d2 0x284a22ac38b07b2)) (q (w 0x2d4c56c493995ba 0xfdc5f74a9d85e2 0xf6c2c58a1287ef 0x153c57d88708b17) (w 0x2d4e43583d9101a 0x1c2a5f7c36b0b29 0xcec54345618ac2 0x28541788ad90677)))) (q (q (q (w 0x1a9c4a4877d01b2 0x2a5c3ac874f0ea6 0x4b419a86870926 0x2a1e3ed838b07b2) (w 0x21e421c8a5f17fd 0x30aa5ffc40d08ae 0x1c1c4948753110e 0xcfc39187191486)) (q (w 0x2ffc178844d063a 0x318430984550b3a 0x2a1c4358457081a 0x4b443d887310ca) (w 0x1f6c1c583d910da 0x132c1b3445590ee 0x21ec2a7859b0cee 0xe2c1ec886d025a))) (q (q (w 0x13c440e8b70950f 0x89410f813a97ff 0x23ec1f982d9045e 0x12c1a04c2b8e0e) (w 0x1c2451582f9063e 0x1d643d68bff0c7e 0x21cc4328c2b0e46 0x317e3098a3307b2)) (q (w 0x84410980ab0239 0x2d4c3948299148a 0x21b41c587230f5a 0x2d4e43d861310ee) (w 0x87c53b804b15d5 0x2d4c38386a707e6 0x5d454384450886 0x115c43587fb18be))))) (q (q (q (q (w 0x4b443d818510ca 0x3bc1c5887710da 0xd8c1394a8788aa 0x2ec1b8813110d6) (w 0x12c06c87fb0162 0x87c14f8a770032 0x2f641f982d90f72 0x206c38386a71856)) (q (w 0xe2c19a887310ca 0x3bc43b812d030a 0x2a1c309886d08aa 0x28aa139c87b10f2) (w 0x2ffc1b1c3710032 0x13c4265840110d6 0x206c54382730eb2 0x4b443d887310ca))) (q (q (w 0xe2c43b83d910da 0x2cdc1fb83ae84e7 0x2a742958bdc88ab 0x1441ed84f30906) (w 0x1d6439183351036 0x115611d845487b7 0x4ec05d8a77045d 0xb645098223043a)) (q (w 0x1c1c47d86a707e6 0x269c22a87b907b6 0x21e4439886501de 0xbc440a4223830a) (w 0xf6e2498a150fbe 0x13bc4218b6d0559 0x1d3c1f982d91846 0x252438388fb1252)))) (q (q (q (w 0x124c1ed87430e72 0x184c3fd82230fb6 0x16c43318a9510d6 0x21cc432812d04e6) (w 0x21b41c5887b10f2 0x132c3408a0c8447 0x21dc2ac83d90802 0x115c206838b00aa)) (q (w 0x9ce43682231096 0x29ec43982e50ed1 0x21aa1edc55910e2 0x15bc1ed827384e6) (w 0x2524503880d10e2 0x1d3c3a8859b0b3a 0x21ec27986db1636 0xf64111884b0ab2))) (q (q (w 0x8a4096838b10ee 0xf6e111884b10ee 0x24a42f284e905b5 0x1bcc3c187770e0e) (w 0xe2c1ec855910f6 0x1156111884b0452 0x13a61ec831f0855 0x1c8a295c62713bd)) (q (w 0x1c442744627948e 0x2194242848f0d96 0x189c139887110e6 0x166c2ce880d025a) (w 0xe2c43d83db08aa 0x88c42588770452 0x198c1118bf084e7 0x682111c87904e6))))))) (q (q (q (q (q (q (w 0x21b20d0c1530176 0x88c437866510ba 0x1c745bd422390f2 0x227422c83ae84e7) (w 0xa1a1c5c465081a 0x147455e43db8bfe 0xe2c19384650b62 0x2bd21c5c86913d6)) (q (w 0x249c52d817d034e 0x16c41c5887113d2 0x1d24434832708ca 0xe6c3b6438b90d2) (w 0x11560b385390a76 0x2c72274c0ad0535 0x241a0c7c153031e 0x7245ca46278996))) (q (q (w 0x1b6e1938c5c8d03 0x1c7638b831f0681 0x1cf43a4c5f11279 0x2b642b685530ed2) (w 0x1db619a860910e2 0x27542a580431329 0x3da3aac7550a36 0x1dde2a4854b0086)) (q (w 0x181240ac29914d5 0x11e6054844b08f2 0x11e421d81ef0879 0x1ef20f7c51b081a) (w 0xf1404544798b06 0x212e0258a2a8117 0x27c2483c16706e1 0x1034224493d8b36)))) (q (q (q (w 0x17b44f8499588ae 0x137426f83ae948f 0x8e01182e0875f 0xb862d7832717c9) (w 0x108a53dc51b02b5 0x1fea543c0bb05ca 0x18c454a866b09b2 0x302254ec4010446)) (q (w 0x187c1c24aeb8196 0xeb21c2c12d0446 0x12641c24af5881a 0x88c57a8aeb0fb6) (w 0x2a7454a866910de 0x1fea1c2c4010996 0xe145378401075e 0x39c4e74385881a))) (q (q (w 0x38410782cc875f 0x83e09881150236 0x21ec166c4570709 0x273e09b850c870b) (w 0x2a76485891910fd 0xc52575c2110b5d 0x247a018c031073a 0x242c4a488710ada)) (q (w 0x15b45318568923f 0x298e485894905ee 0x16f410083cd12e9 0x23be114872111de) (w 0x6b42a6834d167d 0x2f2a1a6c51b034e 0x2c6e2a581b10b8e 0x7ae14581eb1809))))) (q (q (q (q (w 0x2d4e43680b50fc9 0x292c1b583b513f1 0x18043448233056e 0x9fc35086c30e16) (w 0x27e62f8897c8d13 0x27fa4e9c41713a5 0xac43f149ff882e 0x14e40fa82749497)) (q (w 0x282c42041f582d2 0xdfa0a2c143028a 0x5144224841825a 0x14ec33682e896f7) (w 0x1d2e541874a972b 0x29e25cacb9502d6 0xc4429e4a798826 0xe229ec16b0016))) (q (q (w 0x135450740398192 0xb243e64a0f81c6 0x2a9c4664bcb90be 0x3243a54aa790aa) (w 0x272c0ce4bd98186 0x1bcc46c4bdd8f7e 0x303429b4be590ae 0xe8c1ce87bc97ff)) (q (w 0xa640e8862e8747 0xbac17483588c5f 0x5be025816e980b 0x1b2c56e840b0851) (w 0x1092604c7110e2e 0x78431b4a87950e 0x2a020f0c2af05ae 0x27b615882d713da)))) (q (q (q (w 0xeba611c0e10231 0x117c44e43af849a 0x157e306855e88bf 0x2cd2060c4630181) (w 0x1824582489d8c26 0x156e2ad857e960b 0x1dd20f8c32d03e1 0xbdc4a3457f8aba)) (q (w 0x4ae095858a8eeb 0x6822c5cc4916b9 0x155c53941a18092 0x74e05e81d2928f) (w 0xa3a539c0bd10f1 0x8a0fbc40303ee 0x8e21184271576 0x29aa55dc30708f1))) (q (q (w 0x80e2eb854b0406 0xccc00880411369 0x38c06f89ac966b 0x2e240b28baa96bb) (w 0x19a428a4bab8a36 0x30ae56e80d88a2b 0x2dc462fc3691096 0xf445794c61899e)) (q (w 0x317e62f8b0e95e7 0x318e2478485025a 0x30ae615804b0cf9 0x31b6121860b04b1) (w 0x2c8e5ec8b2304e9 0xdc239ec61f0e79 0xacc4984c6f8996 0x146c4a749318c16)))))) (q (q (q (q (q (w 0x31960b58c6498e3 0x285c61ac32f1869 0xe7c20782ed0022 0x146c220843d011a) (w 0x213461a801098e7 0x2a6c4f84c358a36 0x3145964a9b8242 0x5944a08202965b)) (q (w 0x1ecc28d854902d6 0x1c3439e49418f7a 0xfa426b850c8e1b 0x4040f5811898eb) (w 0x1002053c0a701be 0x13644084c7789b2 0x69c1ad4c79919e 0x2c645168b7c98f7))) (q (q (w 0x31e458cc8110266 0x1a6263ec78708b6 0xdac19083e3132a 0x2c643f84c7f88b6) (w 0x183c63f8c7d1132 0x2c6663c845b11ca 0x14640948a8f1181 0x6b4032853b0f9e)) (q (w 0xdca28cc30706ba 0x16441ad841500ba 0x14645be857d08b2 0x90c4228b5f16fe) (w 0xdca28cc2510502 0xf8c2c8841512ba 0x146463e832108b2 0x116c422861b1632)))) (q (q (q (w 0x255c408432198f2 0x14660a589dc88b3 0x100229dc969119d 0xe84052457d98f2) (w 0x20e42d78b7d0eee 0x24442ff832d0a1a 0x4d4269844b089e 0x2044422837100be)) (q (w 0x14ec63c845b0b62 0x29cc5ab43a190c2 0x23040288129045a 0x23d41d0857d0f9e) (w 0x21e419088b11572 0xc86430853b04fe 0x233a1d0c12917ad 0x9cc3fa43218642))) (q (q (w 0x14ee49e854a84e7 0x155458e88e11871 0x15f446747cf8452 0x261c2ff84588afb) (w 0x20e64678321030a 0x139461d885d119d 0x21e6604831e90bb 0x1fd454983d3079a)) (q (w 0x23b447289db0c1a 0xc8442e899f1136 0x230441c88b11562 0x5ac140457d8afa) (w 0xbc430d8371167e 0x1364227831d0686 0x1540c288451022 0xc8442e855908b6))))) (q (q (q (q (w 0x20e445888cf1562 0x2f6420f457d8afa 0x8ac0ed822308b2 0xdc43f880050032) (w 0x2044090829f09b2 0xb6c16b81770296 0x8a42ac8721160e 0x226c4768a8511ea)) (q (w 0x1b14382845b108a 0x20e445888cf0afa 0x242c4a541778642 0x155c58386bf1292) (w 0x107e25b8a208643 0x116620784a71159 0x61e47d8707030d 0x2efa273c4e70b81))) (q (q (w 0x1ffc23d836b000a 0x4f40ed457d8a36 0x1c86199847a827b 0x14e40188161051d) (w 0x7de28d81f70f7a 0xa3e18383570a6d 0xb2a183c17711b5 0x105433f80e71402)) (q (w 0x102c17c40e78496 0x1f8a165c425084e 0x2521abc7e1163e 0x1e7c582467f8242) (w 0x15a4388899f0d96 0xf4c1e682e5063e 0x1de42e28b1d1526 0x15b411486bf0e36)))) (q (q (q (w 0xbdc306855714c6 0x1c4617f82e48d97 0x1fd454985f10752 0x25244858a430ad2) (w 0x25434f86a3093a 0xbdc2ab812101b2 0xc745ba449d80aa 0x1b2440281750f86)) (q (w 0x1d5c51e804f1526 0x30c47d86a71486 0x2b4c3a1873f0192 0x17cc2f8814b0ad2) (w 0x18342ab85270a62 0x195c2b58be905ee 0x232424e87e50586 0x128a298c98d10da))) (q (q (w 0x15a41d483810816 0x267c3fa8a93084a 0x234429887651562 0x199424e87e5097a) (w 0xbdc4648885119e 0xcd420d846709ca 0xea424d87328a63 0x1fd4549842511ae)) (q (w 0x1a9c558899f009e 0x20e617b87670eca 0xea442eca2b16ed 0x226e17b87f51526) (w 0xffc28889e711a1 0xb2406c87c3023e 0x1c6438386a71252 0xbfc319889b0e46)))))))) (q (q (q (q (q (q (q (w 0x15a424185f10a4e 0xbdc3068557084a 0x1b2c41c88cd00aa 0xb2644288c909ca) (w 0x1a4c33880710049 0xea441783e10e6a 0x23843fa8a930242 0x290c3cf80d9009e)) (q (w 0x1cfc4cf86a70d8e 0x15417b85570e86 0x139429886cb1072 0x232420d833508ce) (w 0x233433482c9110a 0x119c46488850d96 0x96298841b066a 0x15b41bc8b6311dd))) (q (q (w 0x2ac417b85570c1a 0x1d8c3ce890b0ef2 0xb263b2899f11ae 0x14465328c390dd1) (w 0x122c20583e11275 0x89c06d836506c2 0x2dc17b860d0452 0x28ac3548add0e6e)) (q (w 0xb5c2ab80550176 0x144431182470512 0x2634436818b1192 0x1b1c47087070a3a) (w 0x1dfc05d855700aa 0xa9428840db910a 0x2324442877f01b6 0x155c02a86c711c2)))) (q (q (q (w 0x136c5a140db8176 0x19a425d84ab0a26 0x1f9440283ff0a2a 0x47c09087c3119a) (w 0x9406c804f0d96 0x154464888501b6 0x2634436818b118a 0x2d0a06dc6a70a3a)) (q (w 0x283c33283b7027e 0x4bc5d38bd90102 0x1f9440284bd0586 0x13c08f81210f86) (w 0x1540c2802501b2 0x2634436818b118a 0x36c46786a70a3a 0x4fe0998804809f))) (q (q (w 0x2c405b87e5025e 0x61406d88cf009e 0x2634436818b118a 0xb04017404f8a3a) (w 0x199c59081d512b6 0x4dc3e1899b119a 0x231425e812f0266 0x13c0c582c30e46)) (q (w 0x2f405b886d0fca 0x155c28e81850162 0x128a017c05505ee 0x2a4c20583a907aa) (w 0x252452185690fea 0x36404a869f0d46 0x4a4272805505ee 0x3bc01788c9110a))))) (q (q (q (q (w 0xe0417240db919e 0x15a421281530752 0x1d0c19087f51526 0x233402782290e46) (w 0x36c3e18137174e 0x9417b88c9097a 0x1f92012c8cf005e 0x62c4628025093a)) (q (w 0x147446488cf005e 0x19f2012c98d10da 0xe042f8836905fe 0x15a421288d70752) (w 0x1d0c3b387f51526 0x2324442804f0e46 0xbe01282f70aae 0x155c2f883250e21))) (q (q (w 0x28ac5bb876881b7 0x1fd454983a901b6 0x13c39187430ece 0xbdc46488850176) (w 0x2b743b04025804a 0x96012802e809f 0x492017c22b0a21 0x2e4415a40db845a)) (q (w 0x1bf437f89291232 0xac430f836905b2 0xb42092c48d0942 0x28445b1412f8aaa) (w 0xcac36a41d5854a 0xa945e684228513 0x149c3b282c9133e 0x8042a882e50a2e)))) (q (q (q (w 0x30fc0ba831d0b36 0x2c7437488e11526 0x155435f871b0ef2 0x154114856d0c0e) (w 0xb060968aa8856b 0xb26248838510d5 0x54c28b87fd0335 0x2cfa0a9c5570a5a)) (q (w 0x5d40a5892716ce 0x281c50f819d160e 0xc743ff419b80aa 0x8d611c8234833b) (w 0x21b211cc4ab0021 0x116c50142ff9572 0x1024236432190da 0x40431a81410f36))) (q (q (w 0xc442b58b5b0906 0x14e40fb82f10062 0xdc40b38035167e 0x116c30486310266) (w 0x127c4f641418a36 0x13640a043258c12 0x21ac111861f1036 0x21b4190887b059a)) (q (w 0x2f3431a414185fe 0x1f6c3cc89fa8643 0x21ac30487fb0282 0x88c436887b059a) (w 0x1db455b873c8283 0x247a1b2c8710c3e 0x10ac081871b0162 0x38c1b8831d00e6)))))) (q (q (q (q (q (w 0x14341e48771128a 0x182440d84d9026a 0x1fec43488710aa6 0xd94241849f0fb6) (w 0x50443886b70f72 0x21dc166886b10d2 0x88c436845b05fe 0xcd41c5414190f6)) (q (w 0x21b417f88770282 0xbfe2d881908283 0xd960a082230c62 0x1eac4a8812d01e1) (w 0xb3459389df10d6 0x21bc193887b0c3e 0x1fda1c0c2230282 0x184c435849115b6))) (q (q (w 0x88c43d861f059a 0x504437812d0826 0x169c3c78626870b 0xe2e0a0886f065a) (w 0x1da43a186a71855 0xe0443488650812 0x50443782230922 0x21cc1b488710896)) (q (w 0xc443de438190ca 0x2c1be83810b06 0x1fdc26584cf0716 0xd9443b83851466) (w 0x184c166886b0922 0x50443782230c3e 0x21ec0a0886f025a 0x21bc1648222859b)))) (q (q (q (w 0x206c1b842c98282 0x240c43d42cd859a 0x132c277874d1252 0xb24111812d059a) (w 0x1da2166c14110de 0x113c204831d169e 0xb3443643658896 0x88434b8578859b)) (q (w 0x9da1c0c607055e 0x181213bc1270562 0x1dea1c2c0ad0156 0x20342cd86f30336) (w 0xe2e2ac822907b2 0x1d34494870f0e15 0x504437812d01e2 0x2bca1dbc22310d6))) (q (q (w 0x1f2443843d58e9e 0x24643b484230c6a 0x21ac30482c91292 0xf8611182cd08ae) (w 0x1e9c35385a318bd 0x219443989f10f5a 0x187c0a0886f025a 0x1c2c2cd846d8446)) (q (w 0xedc26684cf10d6 0x50443782cd08ae 0x25445798c60891b 0x27c43d687ab0d4e) (w 0x187c096886510e6 0x50443784cd0446 0x1234438880d0b36 0x504437887b076e))))) (q (q (q (q (w 0x21b422b886b10d2 0x254c51b43b7859a 0x1c1c347801f1456 0x1d3c48c8abf0eb2) (w 0x1236304812d152e 0x1fdc3a785e907c1 0x504437812d01e2 0xb3422b886b0592)) (q (w 0x2b02078c2230c3e 0x206449482db0bd2 0x1d3438385a307c2 0x219443987590e9e) (w 0xb3422b886b0592 0x2421f0c2230c3e 0x21942368c2b03fe 0x25d40a0886f025a))) (q (q (w 0x13341f08af306d2 0x3c415282af099e 0x4b4432887313de 0x21ac164814110de) (w 0x181c43d82cd08ae 0x2b64111851b10e2 0x146c436845710d6 0x24643482cd076e)) (q (w 0x21b2078c5a307a9 0x246166809108ba 0xb742e281e30671 0xc7a0a0c2250ae2) (w 0xd0c1a387170752 0x79206ac0d515ba 0x15a4025816f0be2 0x1345ac41e581b2)))) (q (q (q (w 0x13418e81528447 0x11c5ed404d8446 0x88e1808c6282a7 0x792093c12718d1) (w 0x122c4e841e58242 0x6fe0df8abf0936 0xa720acc16f02b1 0xaa44ec416f8c5a)) (q (w 0x12e45a1429d8486 0x35c55342c98952 0xb6c58e81e71872 0x1c1c363890b05ae) (w 0x221446487ad0f4e 0x91c2f985e3030a 0xb361238a8c81af 0x233c5838a2f1149))) (q (q (w 0x2c741668adf029e 0x221446487070d8e 0x24428e818b118a 0x155406b8b910486) (w 0x17bc30985b10452 0xb342b6818e829f 0x53c3b381e71862 0x17cc2f188851192)) (q (w 0x2e4407782470486 0x16c4114855501ae 0x22d206bc5ef0c26 0x5ec452814f804a) (w 0x21d44678665145e 0x14740c588c501ae 0x35e12180910452 0xa12166c51b0ded))))))) (q (q (q (q (q (q (w 0xa1218fc4d509b6 0xf1a19cc4df09ba 0x231a04cc03d0132 0x25aa19cc0790672) (w 0x18b4072824d01fe 0x20414281d90e4e 0x1dc41a80850106 0x46c19c807300f2)) (q (w 0x112072c3390262 0x81404c80a3076a 0x20d40ec8c430412 0x2640e88a588133) (w 0x2644da82848133 0x39419c80790262 0x37c08a409980ee 0x1cc09880990e4e))) (q (q (w 0x3f424040998672 0x105c14b8293015e 0x44414281d90e4e 0x26404280830102) (w 0x1e4039833901ca 0x2cea03bc83500ee 0xb5c06883b30b6a 0x1bfc3d089010cb6)) (q (w 0x1b644c486e31252 0x1b8c0c38a2680f3 0x4b454587a48103 0xf45f183c68107) (w 0x2141f4809d063e 0x4cc25584bb050a 0x180430181f08133 0x3e411a845b1646)))) (q (q (q (w 0x17c03081191846 0xc7c05080a70e4e 0x4cc1f4809d106a 0x12ac25d8285010a) (w 0x180c59140a380ee 0x404070823512ae 0x2b1404880a303d6 0xa4030805f118e)) (q (w 0x12f447284830e4e 0xfa405080a7013a 0x12ac142808500ee 0x20d409984bb063e) (w 0x109a014c0770132 0x32c496405f8922 0x2765158b708133 0x214c051ca9510a9))) (q (q (w 0x2be0ca8c44814f 0x39608b83c30225 0x2a9207cc39f0b31 0x1f8a07ec0910d0e) (w 0x2c0a07fc4910932 0xc3c2cb4111801a 0x44e28d8b3f0a72 0xb8420a84070891)) (q (w 0xc54541834d064e 0x45628d815b0c36 0x65c2d783c50ba1 0x99c08541178392) (w 0xe7c1cd8b3f04d6 0x1c120c3c4030b2e 0x31cc3de40f581ea 0x27f41848beb04d6))))) (q (q (q (q (w 0x29e20cac61b0a36 0x71c35841eb849e 0x25ca102cba3178a 0x1ddc2ec4235838e) (w 0x21f218fc507061f 0x165c18a853902d6 0x604199836b142e 0x29ac2a585490392)) (q (w 0x2ecc5d543398a36 0xb721a3c51b1712 0x38448e43b79882 0x15645e7881e8787) (w 0x146c385859b07b2 0x25d41e585d287ab 0xf860968c2517be 0x29241f082a10489))) (q (q (w 0x1c143ac814d15e6 0x1a7c35286a71312 0x15409680bd01b2 0x9164ff8014829b) (w 0x2fd451283130135 0x105c4c2409b8a36 0xf862cb887c8627 0xfa647a8ac7117d)) (q (w 0x19aa203c45d1471 0x109e30d861908b6 0x2312188c3110015 0xef4581446d8cca) (w 0x136e0058bbe8943 0x1592238c62d08e1 0xdb2283c56d0aa6 0x9fc57b82c311fe)))) (q (q (q (w 0x14465b68bfc86db 0xc7426584090891 0x124420e83890a0e 0x107630f8aa08713) (w 0x11265108b2d1505 0x135e19684d7089d 0x21fa139c55504e5 0x1cfc4cf87630f3e)) (q (w 0x17d42f687968a27 0x15a228ac2ab0c16 0x15b42a982f70a26 0x22d44c688a48a27) (w 0x19fa296c855118e 0x231a24fc49f016e 0x29b2298c8cf0d82 0x10fc2e2829f0bf6))) (q (q (w 0xbc43c184c31142 0x94c0588b530e06 0x15462b89471566 0x2a4429688c707b2) (w 0x8a40968531114a 0x117436d42538122 0x28ac5b883de887f 0x228c45981a10456)) (q (w 0x4b416a85550452 0xb5638183f28343 0x14c61148055128e 0x112c18e84cb1419) (w 0x1aca225c055089a 0x181c45c45519662 0x263445945658c12 0x166643188e70ae3)))))) (q (q (q (q (q (w 0x344241856b107d 0x1b8c37f87a11502 0xaac30f83f91312 0x1740bf84ec87f3) (w 0x12c4262869a89db 0x174622989c28b6b 0x174e3f180c91129 0x14e4274891d1431)) (q (w 0x171c0ec8b110a6e 0x14de28d86f70b52 0x178e1ad85cb032d 0x249c23d820d0076) (w 0x2fcc35645ef8a36 0x17c6178879308f2 0x1092194c3150651 0x1a9c4a480d9162a))) (q (q (w 0xc741a187230e36 0xe6c194800508f6 0x14e401a82f10062 0xa7c0a587f3167e) (w 0x15448989dd1262 0x944459841b017a 0x239c28d81850486 0x47c08043298ae2)) (q (w 0x764248829b012a 0x2fcc2c288dd0826 0xc41cd8ab90b52 0x14e401a88f705e2) (w 0x52c3f98559167e 0x27744988329053e 0x212405e80551226 0x90c45988d10836)))) (q (q (q (w 0x15c447386ad0a36 0x2ae456388dc8203 0xf742df432991a2 0xac04f89b70fa2) (w 0xe6c1ca8b3f02da 0xf8443e83a30ad6 0x15640e482070426 0xca447b857d0532)) (q (w 0x166c08086df0efa 0x15c4473851b0d5a 0x944459841b0c62 0x1c0f5402b830a) (w 0x16345bc87450203 0x7240e885ad10fa 0xdac5fd41eb8a36 0x146c14c85af08f6))) (q (q (w 0xe6e33182348653 0x106c35681eb0652 0xac47c859911a2 0x144a015c251030a) (w 0x2f42b682ab0a2a 0xd426c890683d7 0x146c09b81f71026 0x239c24187f30fa2)) (q (w 0x7ac56285e717a6 0x2f457481770556 0x234420d884908b6 0x218c12182511166) (w 0x23e20fbc5b10056 0xf860fb88dd158e 0x1a9c50389510445 0x43c1877b0f02))))) (q (q (q (q (w 0x2f4c3e84223825a 0x294c30a89a30a27 0x1954327814b053e 0x1c2c28b85f912fa) (w 0x3b42e2859b0ad6 0x208424187f30446 0x212417b8553133a 0xf64308824311e2)) (q (w 0x1f42076c12d017a 0x284c4098047041e 0x111452186a50682 0x249c36f86e1063a) (w 0x52c0be821313ba 0x14e444482f10062 0x22cc20d88490f7a 0x1ab428d88d1017a))) (q (q (w 0x83e01588631746 0x4b41ec8bb90b81 0x120c10787f28683 0x1ef4178899d1042) (w 0x1ab42cd83410ad6 0xf6430880ed11ce 0x237409680bd1166 0xac43183e103ee)) (q (w 0x84c509899681db 0x1b841c882990d4a 0x6b44ee8315124e 0x52c0b381a90346) (w 0x146c3de85390062 0x218c05e88b30836 0x88c2e1420f8056 0x239c3c98553133a)))) (q (q (q (w 0x1844478859b041e 0x2f42d888b307b2 0x186c0fb88dd025a 0x232c04740ed81da) (w 0x26742418655053e 0x1c2c47387930bf2 0xf6430880ed101a 0x237409680bd1166)) (q (w 0x1712047c3e103ee 0x1e4c2a9899d0446 0xd042cd880d11ce 0x2f4096808f0ad6) (w 0x23c40fb88dd07b2 0x2cf2047c6111166 0x149c11187651562 0x1e4c28b8553133a))) (q (q (w 0x4406870b11ce 0x22cc1ec861111e2 0x16ea076c12d017a 0xbdc2a9899d0446) (w 0x16ba0fbc12d07b2 0x204c2658aeb1372 0x254463184f1074e 0x4b447880010d4a)) (q (w 0xc52111c4930fe6 0x2cfc5208183188e 0x27741d3814b0ffe 0x88c38286e11852) (w 0x106c000848f090a 0x85c2d8802b10c6 0x23c11687d1043e 0x2b1c47c812d07b2))))))))) (q (q (q (q (q (q (q (q (w 0x166c0fb88e70a36 0x22cc30880bd01da 0x146459f418391e2 0x26743ac82f10dc6) (w 0x7dc47381830f4a 0x184447880ed0b36 0x4b405e88b307b2 0xbc43de879281db)) (q (w 0x28dc3eb8a2a8307 0x1b8412c82a10ab6 0x90c47880010446 0x26742478ac70b62) (w 0xf6409680bd0c22 0x2b4438d8afa8447 0xa7c15e82c51196 0x1c2c47385f90caa))) (q (q (w 0x120c3f98223101a 0x15ac0c1899d1042 0x2b1c09688f901da 0xac4318611017a) (w 0x8b43e88225043e 0x3b645983d9011e 0x165c40984d915a9 0x109c09b8117041e)) (q (w 0x179c47387f30d5a 0x116c574817703d6 0x8b43e880ed11ba 0x16c412188b311a2) (w 0x1d12047c08f042e 0x1f4440989a7166e 0x2e92076c09500a2 0x83e5f4811782fa)))) (q (q (q (w 0x262c076848312f6 0x212414f82a90fe6 0x269c3a240ed817a 0x8ec1fb8813074e) (w 0x28543e8890f0fe6 0x267c5098c2b1302 0x244c46586e10d3e 0x814473879301da)) (q (w 0x2b1c09688f908fe 0x23c44248001017a 0x23c47b88d10836 0xae459802b10c6) (w 0x23dc0158ab911b9 0x20aa015c8d1011e 0xf341e982b510ba 0x15b436582730176))) (q (q (w 0x447387930aa6 0x282047c8b311e2 0x1f4409b87bd0062 0x84c3f983c90ad6) (w 0x16942e185bd1532 0x1e14380877b0532 0x66c2be84d70b36 0x106c47c808f0d5a)) (q (w 0x24dc43185590452 0x24422d8a8511ee 0x2ba445988d10056 0x23da047c8d108b6) (w 0xf0a050c8dd0716 0x11e404a88130162 0x23e43a285f10922 0x764086824915ae))))) (q (q (q (q (w 0x1bdc63585a91622 0x106c424812d0142 0x1ab428d88b300aa 0xac04888d10316) (w 0x2672076c08f11ba 0x166c05881f712da 0x18042a7860d04e2 0xcc447387930bf2)) (q (w 0xb0c53d817f02b6 0x23dc33583d906da 0x9fc45988d111e2 0x218c01580911342) (w 0x23c46e812d01da 0x6d40238094821b 0x153c13885cd0162 0x5fc0ad83310c02))) (q (q (w 0x7de47f89770e62 0x1cc413680e71025 0x2e7c1198331035e 0x2c4415c81cd056e) (w 0x234442481f7057e 0x124413f8773025a 0x268408685b108fe 0x3b4431802b0122)) (q (w 0x1e4a073c08f11ba 0x218c07382f11712 0x39e015809101da 0x2e24326802d13ed) (w 0x3b628d89a11756 0x1ab42e383d511ed 0x17c456b81d8821b 0x186412f80a10b52)))) (q (q (q (w 0x7cc521877d021a 0xbc40c186a3167e 0x218c02a883b01b2 0x212428d86ad01da) (w 0xac04888d10836 0x1fcc0918b991166 0x60e04788dd01ce 0x268454b8c6908fd)) (q (w 0x1c1c3a7818b10c6 0x239c3ef87431292 0x1fcc09184930306 0x24404788dd01ce) (w 0x11fa015c8b30056 0x10fa047c5b1158e 0x106c04780e787b6 0xac22e89370122))) (q (q (w 0xac22e861711a2 0x2784409408f91a2 0x16441ad805d0e62 0x23c46e89eb1702) (w 0x2344015832708ba 0x60e1ed8986811f 0x2344015845d011e 0xd340be85e2811f)) (q (w 0x186c17181f398e2 0xc9c04786ad0c2e 0xae468802b08ba 0x23e0158b1f1185) (w 0x7de182839306a9 0x242047c08f11a1 0x33c14042238316 0x303c40f426d8882)))))) (q (q (q (q (q (w 0x22cc02a88f70142 0x11fa050c8dd011e 0x2842d88617024e 0x1a8c3528a430e0a) (w 0x1fcc096805501b2 0x22cc01588c3019a 0x281405888dd011e 0x23442fb81b08143)) (q (w 0x36416e8047042e 0x1b844c486a50dfe 0x24401982ab18da 0x49e015812d126e) (w 0x8ac16c895303b5 0x75c3ac804b0e0e 0x234420084cb09e2 0x4b4093847f07b2))) (q (q (w 0x218c49b86170122 0x2c421a84310142 0xac46188f10002 0x2374178808f1166) (w 0x28428f88d08143 0x2342050c02b1186 0xac461881318ee 0x250c5b540a18142)) (q (w 0x297c5b542b9894e 0x10dc15c866b095a 0x284219842f011e 0x1d7a15cc02b1186) (w 0xaf647c866b0562 0x316215cc2b911a1 0x27c3e882bd0252 0x230c431847b0d92)))) (q (q (q (w 0x23e447b84830056 0xaf404f8512857f 0x249c1e282bf034e 0x7b40cb82990b5e) (w 0x192c20185970392 0x1ab430d85390ad6 0x22cc01982b90a36 0xac4618433011e)) (q (w 0x185c47b80a10732 0xac46180a10866 0x1ecc4f988e6857b 0x18ec31c856b0bd6) (w 0x1b7c37187630f42 0x90c155860b04b2 0x146c086853884b3 0x1a8c521877d0316))) (q (q (w 0x24402a812d01b2 0x11fc093886304b2 0x16c4542861711ba 0x23c4598033057a) (w 0x10bc219848305e2 0x43601588c30142 0x1ab4093c5c70a71 0x96601580330a36)) (q (w 0x1e844f985eb0c71 0x1bbc36f86e30ec6 0x181c11182430556 0x1884348422391ce) (w 0x45c286390aee 0x19ba15ec2ab0c0e 0xe9c15e87a10e0e 0x24405a87f308a6))))) (q (q (q (q (w 0x641118863126e 0x11fc12c88e716c2 0x16c4542861711ba 0xbc404788b311e2) (w 0x10dc21784330906 0x43401588c30142 0x12dc05a87f28447 0x88c15c42598cd6)) (q (w 0x24dc12c80908573 0xa642d783c5057e 0x165c0e481ed032e 0x14e42b5864b0806) (w 0xcc15c851b0d5a 0xe6401588c30866 0x185c111810d0142 0xac46180a10866))) (q (q (w 0x103422b84388143 0xac5a388c2821b 0x88e158856283db 0xac461845715e9) (w 0x1d64371893084b3 0x48c25f84ef11f2 0x297c3f982430e8a 0x1cc411e80c50122)) (q (w 0x11bc27a88dd04b2 0x2cfc04784010996 0x120c20681ed0066 0x115c0508905021a) (w 0x1ea019c02b1186 0x23e427782b312a2 0x1d1446e84bf0246 0x1004265846f09ea)))) (q (q (q (w 0x120c22b840d14be 0x33c04880cb0fe6 0x43448280b10066 0xac46181ed0142) (w 0x11541a3402b91a2 0x305c1ad40338a36 0x1740bf83590a9e 0x2a0a03dc4490656)) (q (w 0x23e53386f50196 0x1e540ba89290a75 0x28630f8a8113ca 0x32e25584bb09b5) (w 0xd9a0f6c9ef0055 0x70212cc33102fe 0x24a44f841c18ce2 0x18ac12689848573))) (q (q (w 0x1eb45238422857b 0xaf40e68c70857f 0x2e8c0038415062a 0x76433a854a858b) (w 0x252415f42dd839a 0x184452886e711f6 0x29440ba8366857f 0x1e142a386808683)) (q (w 0x13fc3aa43478532 0x185c30c851b061e 0x9ac3a38bbe861f 0x1ef429c803102d6) (w 0x72440a43558a36 0x146c2be8355030e 0x29ac14c85ee830f 0x1c321aac6170a36))))))) (q (q (q (q (q (q (w 0x430982d10b3e 0x29aa1c9c5550452 0xf260e483c38b5e 0x36e06d8bad0f21) (w 0xf562b682f71539 0x6e410c85290af5 0xecc37889d10ed6 0x240c32d8469071a)) (q (w 0x25d41bb85668373 0x18942cf859d03ce 0x19742f285dd0bd6 0x79e30980010a56) (w 0x34210cc7b705ad 0x1eb45408aab0372 0x184c30f80810f42 0x182c15582430002))) (q (q (w 0x2744235868a8103 0xaa068c3b30afe 0x16b419441b98102 0x656231819485af) (w 0x7b2194c40f1361 0x171c33543778562 0xf8636489c6871b 0x6e21fbc38d0a71)) (q (w 0x60a0dcc6310b62 0x22040b9418388ba 0xbdc429417390fa 0xfc41ae442790a2) (w 0x10d649b818287e3 0x1d2c314824b0625 0x28fc5c385ad1686 0x146c4068beb06aa)))) (q (q (q (w 0x10d44628383126e 0x23140c586170cca 0x24dc332843510aa 0x9140ec43138c2e) (w 0x19ac1668abb0b52 0x1d5c23d824b077a 0x10d628d8beb105a 0x203421a832b0bdd)) (q (w 0x24dc27288550316 0x10d604883130c2e 0x295221bc5ef13a9 0x63c21fc2d1055e) (w 0x15b42aa887503aa 0x10dc62e88c70a2e 0x22d430488c90002 0x184c42a88cd0452))) (q (q (w 0x2c7461c418f8056 0x23ec3638a3d08a7 0x35c3d081d5055e 0xe4c2b6855510ea) (w 0x1f9430488c90002 0xd3a06bc229064a 0x23cc402811f053e 0x4721a7c22905b6)) (q (w 0x82440280df81be 0x132c2cd854b0416 0x1bf449489010cb6 0x2fac1758bb7069e) (w 0x35c463851b06aa 0x63c4de832b17b2 0x184c30f83250fca 0x2a14466802b0452))))) (q (q (q (q (w 0x20b446288b510aa 0x233c30b8335126e 0x60c04884350626 0x201206bc091126e) (w 0x31c3a58011187a 0x117c27a84fb09fa 0x142c52c418f925e 0xec0c0803f06b6)) (q (w 0x16943d7403f8656 0x2f2a189c7b70742 0x1c1c18987ef0562 0x187c1fd89f10f5a) (w 0xd3e15c869c8627 0x233446389cb025d 0x166c189828910aa 0x334402803f0a9e))) (q (q (w 0xcac00884a70876 0x117c3098c4b032a 0xac49b8183031e 0x35c5428a2f02ee) (w 0x5201fc0910c2e 0xfc3a580c7094e 0x35c497845f150a 0xac4479403f8122)) (q (w 0x246439e88590fd2 0x4be3d687a70e0e 0x153c1e3808714d1 0x63e1588a9a810f) (w 0x187c4f8812f0fde 0x12dc043859b025f 0x19c063848309ea 0x5dc30b89370e96)))) (q (q (q (w 0x2a146258a2f032a 0xc8c1f1835b0056 0x120c25b812e80cf 0x181c09240878b36) (w 0x231c3f28283025e 0x7e40ec88c9119a 0x9a4066811f00fa 0x21c21d850d04d6)) (q (w 0x153c2cd85ad0782 0x19c144803b00de 0xe9c1f1832306b6 0x117c4978593007e) (w 0x6540bb861b0002 0x184c5428c4b145e 0x24dc06b81830056 0x33c176403b8122))) (q (q (w 0x10442ff83e11822 0xf8c4478c2c807f 0xc8c005406787da 0xfc176847b0966) (w 0x103c208806707c2 0x2a14625803b0bfe 0xee06b8091126e 0xc8c00584bf0cd5)) (q (w 0x185c49b82ed08f6 0x312c208840f0bfe 0xcac3648358807f 0xfbc2e58af880cf) (w 0x1f60058afc80df 0x4e44908a591009 0x1c2c2d4875700c2 0xd7403e84c1118a)))))) (q (q (q (q (q (w 0xfc19184e100de 0x1044217806708f6 0x24dc2ff840f081a 0x2343ab403f8c2e) (w 0x1be2b68c5a80c3 0x1f9c303812106ed 0x2232043c30711a6 0xc143ab801508ea)) (q (w 0xc8c193832b00c2 0x231201fc03f125e 0x23649b80618306 0x4960c5818310a9) (w 0x492097c25710c1 0xfc30b8937086e 0x18404880d70076 0xfe01d8091126e))) (q (q (w 0x1522030c30b04d9 0x11042ff840f182e 0x27f409241398876 0x186c49b813904d6) (w 0x4e649b8b24824b 0x24dc09280c10306 0x1840638be1011a 0x1d5a046c9370c36)) (q (w 0x18404683270656 0x35c01d803f018e 0xee04889370c36 0x152c2e38c510315) (w 0x1d2c17580750c2e 0x24dc3ad871505de 0xef438588c4807f 0x29c42ff840d0666)))) (q (q (q (w 0x29c201fc0c7007e 0x2f8401f89370bbe 0xfe0638937007e 0x217c3ec827710c1) (w 0x2312030c85110b2 0xfc57a808d8272 0x14e4320838c8183 0x10ec130826b130a)) (q (w 0x35e28d861b0c2e 0x4962d38c0d1869 0x4e630184310a69 0x60e220826b167d) (w 0x19ac15d81390ca9 0x60c21881f503b2 0x17ec301840f024a 0x2754493818101ae))) (q (q (w 0x186c30b80c10a36 0x60a007c03f001e 0x103c046861b181a 0x3c01f8331065e) (w 0x146c06b854a811b 0x3c021808d0182 0x9ac089400f807e 0x2e5c20781c90876)) (q (w 0x2e541978043181a 0x2a1462580c70a36 0xfe574861b0306 0x23630f818f0fc9) (w 0xee42cd850d027e 0xfc3ff89d5156a 0x2b2457483070056 0x1394063851b172a))))) (q (q (q (q (w 0xfe0078a851896 0x1eb438382191795 0x5c413a829f13e2 0x166c3c281c9013e) (w 0x104021854b09d6 0x1401586c90ffe 0xc5c1b58391073a 0x2d8422086030bfe)) (q (w 0x187c01f8a85019a 0x24dc41983070056 0x10e002800f09ca 0x166c060c3310a9d) (w 0x1ba4152845281af 0x6f456f8aad0452 0x1fac3f787d90fd2 0x246458980010fc2))) (q (q (w 0x1eb43d387070d8e 0x24643c588cc8227 0xac416c86ff118e 0x132c20081210c3e) (w 0xc1c01581131206 0x1f9454284e51066 0x44c48184cb0802 0x139441983070056)) (q (w 0x24dc01f8043150a 0x10e048803b001e 0x44e4638c4f1199 0xc1c542893710aa) (w 0x9d414f802b09ca 0x33c2398603081a 0x31c021874b14e2 0x3c419803f150a)))) (q (q (q (w 0x2a82007c0910076 0x1f64303856d0242 0x1f9201fc85910be 0x4bc01f40438562) (w 0x13d42008042807f 0x12d425b84e5060e 0x13d420081128087 0xc1c015861f007e)) (q (w 0x24dc25a84b709ca 0x3a2021c043150a 0x92c535898503a2 0x31e28d874b0a7e) (w 0x146c578859b0119 0x10bc6068943018e 0x10c28d809b142e 0x129c54289370056))) (q (q (w 0x12d418384b70966 0x26b2021c61709ca 0x2c94462409b8022 0x1860308856818f) (w 0x234c3f3806f060d 0x186030818b11b2 0x31c04d840d14bd 0x8f403084ad097e)) (q (w 0x18649b80430906 0x14e4217825f1309 0x146c321864b0f7a 0x10c03086170cd6) (w 0x76412f847080c3 0x171c62887b317fe 0x1be166851b0b52 0x5d409082b10349)))))))) (q (q (q (q (q (w 0x20342a587e7060e 0x1324241851b00de 0x181c4f740cf8056 0xc1c09082b10227) (w 0x44a09cc8d30fce 0x62c42c8861025e 0xac0678139025a 0x186c03083830c2e)) (q (w 0xec00780430906 0x2652030c091126e 0x187c19687f70996 0x31c0c588611706) (w 0xac49b8613025a 0x2bc40138756819f 0x305421e85ff0eee 0x1f141f58b37010a))) (q (q (w 0x169c08f8129100e 0x72407c8202804f 0x169c2a48a6b076a 0x2d8401b843c810b) (w 0x21430085ff04ea 0x181c01389ef053e 0x33c46983070326 0x24dc0218483047a)) (q (w 0x2612013c02b0c36 0x744125841101d2 0x169c5788a6b0eb6 0x21628d8c650326) (w 0x21440685a700dd 0x24dc30b861b004e 0x12bc26081910086 0x10c03084c3019a)))) (q (q (q (w 0x3e01d8091001e 0x2164430838910bd 0x9e0c5885110a6 0x4843e7894d16dd) (w 0x1de43d382db0dd2 0x184c00086ff0d7e 0x79a021c22900aa 0x24a43c088f3129a)) (q (w 0x1c8c38c8ab10e0e 0x2a4a030c2290002 0x405b8061009e 0x1674021890b05ee) (w 0x102c2f084a280df 0x16740378429093a 0x252430682f70002 0x1982037c0431216))) (q (q (w 0x102c234856901a6 0x1844d287f4810b 0x186021890b0002 0x184067c0b70939) (w 0x10c4a4806f010a 0x229c46c88d30452 0x10e45b88d510ae 0x1dd43be814102b1)) (q (w 0x7c41e87071216 0xf643ac874f0ea6 0x109c09687a50c1a 0x215c428885310be) (w 0x18656782da803f 0x1c8c38d87071292 0xd92037c2f70fea 0x1df447981e70996))))) (q (q (q (q (w 0x1cfc38389290ec6 0x8a417b87430e72 0x1bc1e983cd150e 0x236417b860d0452) (w 0x62c45b88d5114e 0x7e0488001003e 0x1be469818b10b1 0x184c43a81d5087d)) (q (w 0x216114860d0002 0x2143d086c71639 0x22a4572802b0726 0x22bc11488a31156) (w 0x3a626c8800810b 0x21407ccc33060d 0x13a042c4e5114a 0xd1406c86f30762))) (q (q (w 0x1c0c50386cd0efa 0x15400082db0e02 0x316c3f141138452 0x22e434d856d0976) (w 0xbdc1b241418906 0x1fa405b822282b3 0x5040ac82850976 0x26a0a0c4830452)) (q (w 0x56625d8bb70956 0x26a0a7c14f118d 0x246415a409b802a 0x15742ce83d30726) (w 0x42b682d104e6 0x5c611482f70c26 0x35207cc4e501f2 0x211c16d8701140e)))) (q (q (w 0x44e587cd0252 0x143426c880e8303 0x4dc63a864507ea 0x4dc26b8158826f) (w 0x33c3f7818109a6 0xac17b80f911d2 0x12e40a0817681f3 0x5061fa89ce826f)) (q (w 0x60609483dd0225 0x1b341a1804f01b1 0xb6c1e68701140e 0x8a402a80010226) (w 0x9f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,26911195140),(5,119860593524869),(7,14497259572),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,51177002020818886387481087039577915401),(15,21925067149845070542383475368635179397318015942708),(16,948297132631016200125018423336),(17,4237604392511371314471247240884434861034143816),(18,963825851299340329),(19,41875550210095674238819089847994876001),(20,564568668145663767486845976661),(21,126),(23,6003855717403987777991249328676868),(24,116561655931021),(25,5213203262462277893674181917581481),(26,8449626715836416032917),(28,59244043621148172366184581),(29,14497161268),(31,623994323761480524418891333672),(33,326708959785765493274338216602011511291997),(38,59157299175711192715443717049172697093),(39,34155991709726710836830240),(41,4169450589554852831249),(43,2656628406180888256516),(44,828759099802001543),(45,277316100032297702698772463620),(47,102763306875732796031778836),(48,12545227172586493345840),(51,1017932276532019335),(52,60453080175277038141309062),(54,109962438246537),(55,1026943872490864740),(58,13356032097),(59,8412431456273702166628),(60,28226666638434625883369909294384473014525151846444),(61,544759511712689135321053634673),(62,8043730788922128744582),(64,9297731039029283430441),(65,508960090381426748),(66,594280135930690272062981341225),(67,9298185957020426567772),(68,92368641007625),(69,131402243891334),(70,963856090688102510),(71,76472528052456166236668017),(72,1474612),(74,3394583752916426981384),(75,62128917282833),(76,7969952822025367298181),(77,131956026753228),(78,38387305919409498479935492),(80,68308994844235001867239474),(81,140751783919656),(83,140748763332648),(85,12081062043),(86,117661972979867),(87,7140250011752362946806673410621460),(89,14943123747737004408861),(95,15385107021764349042717),(96,130856313471111),(99,1026943874705563816),(101,41875550212574577000914307440315007133),(103,3911164653922932826141),(104,4605269959903074647624126627099505832166277164),(106,99135754514013028977491989),(107,118208641163375),(109,4612194980715517157393),(110,18925707291),(111,8191210140077953015950),(114,932349587209052314),(115,8855464094857311191241),(116,1013432526134902856),(117,3481897),(118,8449577176240515096745),(120,37782658542155949306093600),(122,794787731761288250733589954589),(123,101716705206406),(124,4868335443184006150442607744458793),(125,1261037034869424133),(126,116560313417749),(127,954848891298914397),(128,76472897005353140395344005),(132,67405731857672160349945996),(134,120960709206212),(135,67405289081771194986889352),(136,1013429226996031635),(137,34155991709730559463071776),(138,326710787575681653607331578349308536193137),(139,132506319184041),(146,8892407129747658285191),(147,9482711952803915120804),(149,436899746288926737),(151,1134999475543580712),(155,20828907468007667450782994171598913367275834253353),(156,76170739359911336523595868),(157,307041168527758110209454997532),(158,1000291219223707491427437420585),(159,123709420740765),(160,68010268698602297154052241),(162,16980418723),(163,6789217066326523355284),(166,314468810091757573902090805289),(167,1026938377012322345),(169,153940822040596),(172,1080987620459790493),(173,124259243729031),(174,1139527816062607517),(182,810742502202318980),(183,8080529691580627828890),(184,314474553079782137536734371881),(185,5132041436397724013013412529733800),(187,16913277052),(188,161631296618535),(189,1153060607123431581),(192,4169432581753748660241),(195,2810220604140818063209493714484698458197590173),(196,175928370495517),(197,125356473065513),(200,138554573062360),(201,1008926177124515936),(203,131957436063918),(204,72846525419913222427287684),(205,15533189891557614288937),(206,131956563624007),(208,2364151235715278429746687809419749820872335380),(217,9335083926778918805640),(220,132499540189225),(221,905324691513966727),(222,1080989261941514281),(223,63140865388219903554545874821716656187),(224,42885718753284),(225,1585320401322975249),(226,1139543210634682525),(227,9335137994716143583432),(229,227057674731558),(230,102266125492391),(233,8458398706495535807934371929292853),(234,563013732343963696),(235,3579091732647238598664),(236,102266259734690),(237,1819512527668027438),(240,14020966716627682754605),(242,266421886471633854488385104439352373800897137533493268),(244,9335137994714801143976),(245,4612194980716322824245),(246,563013731270230048),(247,567042734651289897722386210948),(248,1017932277471658191),(249,5213171072696230845487642232430761),(251,8154433775210881163462),(258,633901773564567410447979192482),(263,77380587593326033307558057),(277,27179630596),(279,1396180759765016614),(280,42041054615508068115742951271843471505),(282,77380587593330982720700584),(283,828758550046187656),(284,8302030241950336262279),(287,15385147564608570695757),(290,8338856175002692501651),(295,102266662445202),(297,4624919288422327564682491077599273),(298,2213847999418753777672),(300,122060220473479),(301,131406136795343),(302,89464237222577360865640456),(305,9297861642867715055701),(318,56494725384532895667503592564140294148),(322,1026940575633997924),(323,118761685926089),(327,8449626711988192723080),(328,8449599696438547423365),(332,131957435981998),(333,124258908332187),(334,4279883342271293399060),(342,1819512527667970077),(347,132504440135849),(348,227057674961006),(350,1139536613900509331),(351,38387453470838591924379686),(352,1585335794821406800),(354,626466878814630183598726389907),(356,1139534415615672526),(357,841834289473951532704093249556),(358,132506520559789),(359,1564830),(362,28454953008),(363,5132043913184496885427392197591208),(366,68311171771734023971553416),(367,6936804533563708219540),(368,8855513641600037798089),(369,125908511432872),(370,3911092595229719101444),(371,27381235811),(372,887298196832829572),(373,896305396087570564),(374,950348591616016516),(375,124804368744580),(380,3911115114327367557189),(383,138553499254897),(384,871608923411475773052359835680),(385,450401749011308548),(387,16912449632),(390,125907571646597),(391,77380144857962415681880224),(392,1031444175261311109),(394,954875284611965060),(396,1026937276696404100),(397,1026937276964839556),(399,633898146676414598467282215073),(400,4237311749177358828784596970818876761342066732),(402,572025877857435677),(404,986407079945412756),(409,963883583378350214),(411,194072326029406),(412,623994324130690157362028282024),(413,7464493769923341982349129410977801),(416,11437981243027986833461),(419,594283460587347654593318650025),(422,1031434828002959497),(423,154489907527790),(424,810742502202318983),(427,968359687429357596),(433,14647714712404345765954),(435,122060220711078),(436,15053020595190753755202),(438,76472491005821442231156849),(440,999917878961782916),(441,932334193106534532),(444,940937193163764750515459170377),(445,119860593524899),(447,314474553264276597673174933536),(448,4612235513110284541984),(449,16980517080),(450,9224389968032534266011),(453,1031386443584970793),(454,1157563658740277472),(455,126034501605920164077404172),(461,9335137994715539505320),(464,21475762193),(465,15369609357),(466,15680241429891399680048),(469,12101532538946816909380),(470,118761685926023),(471,968376734893375635),(475,34156213174242234534854688),(479,8301953676907440758941),(481,1080988169208709288),(484,1080988169208701096),(490,1032479775865302696978226421820),(493,124809067028681),(495,1000293939306801620494789812256),(496,1017932277001822343),(499,76473450434699699634307231),(500,9298239993615932465205),(504,7969916788280210366600),(505,21475631152),(507,77682782145739294280253604),(508,51346624230806019401343426787118317621),(510,1067478469435760772),(512,14899929301),(513,138554573168781),(515,118210990473352),(524,981902380739747986),(526,4686036008454570082336),(527,8302007727800288780421),(530,1531274456545656852),(531,7822320299544079278120),(533,99136086627470547662479430),(547,8265141248603498594400),(548,66498890031621679220834417),(549,4381532852078096414519325379338272),(556,1031448024424554697),(566,141304224464992),(572,132506520756420),(573,124258102870150),(574,522450545680973844),(580,12987079838376621506589),(582,309519165886895825372486115394),(591,562996687229132808),(592,1076484020563927174),(594,2515281262251981731506388558430236),(611,1387155418031472676),(616,32040076422541273222185026),(617,123709756735703),(619,123709555400911),(627,911158025127214133908488298544),(628,1017931177758515355),(629,131956563361958),(630,77682376213771486198308999),(642,12416516149),(643,37783101282031965672456265),(647,633901773564526874200961728669),(648,53171695977222787670108087562583580704),(655,120960709206164),(656,99143944953953997900292164),(661,210015244501051),(662,8412679184493468516405),(664,508962289740226601),(665,14496890933),(667,349850321036160697527115928806201369010324),(670,76473007717344430653874309),(671,8818561598410118725766),(680,30527332525343723378343944),(687,13134563722822712729673),(688,1071978771534889057),(690,125358553669749),(692,12544240880419607224340),(700,14020088513050675290157),(702,76171182104317894915047592),(703,4132570614954423861292),(709,9445872508950931882172),(714,1080994217999302828),(721,1878069770868924493),(722,175930249445405),(725,2515281252579394438837504741548060),(727,131957436039342),(730,9335047913376740253780),(743,77682376308355324911845512),(744,7969952822025702842501),(745,7822234720708013490204),(746,633901773564598940041336864925),(749,1139540462795194525),(754,210015244632158),(791,9298289548613520146631),(798,940872213290279993158461399100),(799,1720444884227989583),(804,572024229193990182),(806,636377653200402804079133630633),(815,227057674862686),(816,572017632124207136),(822,1031448573777313925),(823,175930249846837),(825,8818561598410118725765),(827,4685968444013859700768),(828,128450877253388956818538501),(829,1531279404817883141),(830,27448066052),(833,564555066070058200467288162436),(834,14499618257035206238254),(836,343044673677457042470742916329455033229409),(838,125909249663140),(840,3911115110478942584836),(842,3318029),(844,68916741666351189388239046),(845,981901280825409620),(848,14295834808),(850,3514649),(851,3547417),(854,15973785726),(855,3514653),(856,9445872513900143747292),(857,11363649242107862130708),(860,10884840051520903053341),(861,3350823),(865,14430150840),(867,3547433),(868,15167725703),(870,3449113),(871,7748447760357637963923),(872,1819512527466643500),(873,1842030525603495980),(875,633901773896662856317873365173),(878,1008925627771379911),(881,3547445),(882,9297861653862831333392),(888,14942340130748496445506),(889,13577312605488242360361),(890,1139529467276009619),(892,1017931176953036934),(893,80273342496875),(899,3547457),(900,3252551),(901,15973761121),(905,3318087),(910,123322535025135385328517128),(911,1139536614974136484),(912,8338892204900095426694),(914,130568490055422470280331314),(915,1026900988382969956),(916,1720513057505927286),(917,900800198816596040),(918,954843394345042004),(919,1134987379439861884),(921,2271892347914856037619194541916176),(925,4279914870218672078880),(926,14020097521898996146268),(928,462804790350095960513441234820419295977538),(932,115154464449364470646071364),(933,131951194325124),(938,77380034136963377419436192),(939,117657543164036),(941,1008886589873487968),(945,3481957),(951,968366839288701063),(953,16980517048),(955,130857051824305),(958,3481969),(959,222656809418773),(962,131957436039345),(963,138548934582325),(964,118211258949768),(966,77380587633869427754893516),(977,3137845),(978,1585329197751697481),(984,10604380193),(985,15839568036),(986,72239811764105944402854024),(989,1135039062526566569),(990,15839568068),(991,109960826789897),(996,15368822853),(997,227065191194718),(999,6003873049170033700790540037316616),(1002,15384967400829514850324),(1003,11363649242107861958661),(1006,1085468677011480712),(1007,12544240884268099248157),(1014,977399327914262568),(1018,12101519022650443767849),(1019,38387896309796550080167968),(1023,131956563624134),(1030,15973785697),(1038,12987016787981436035104),(1040,4280081520999084359709),(1041,169883069751334),(1042,15368839265),(1043,563017031416029213),(1045,126034501659974905484714052),(1051,14362935459),(1053,436895897662758920),(1054,257520848017045989605989679112),(1056,38388006990268139364401237),(1057,1720545490481061935),(1061,218257957601289),(1062,1085493419445952708),(1063,107600485893721058859302980),(1075,118211594469471),(1084,6896306499370352669968602929594434),(1086,8707894651362471149736),(1089,4612100396326377136148),(1091,1720444884563533915),(1093,123314603042287727034376258),(1096,102266997989525),(1097,118761685950665),(1099,2793783),(1100,63775701377053),(1102,210015244632123),(1103,7564052382712339865754),(1118,14430150751),(1125,15385039467770274086965),(1131,12544348975607361216585),(1141,2271892347914856037618094694744080),(1145,175929444237353),(1149,3547447),(1150,12101573076290862874641),(1151,6936804533563372576901),(1153,210015244755038),(1156,314471832406347153318309265428),(1157,3416421),(1158,3023205),(1159,123314344747336099095494722),(1161,169330495422517),(1162,3383607),(1163,38387564232378274579873840),(1164,3416445),(1165,33618328954093348772453064021560416958756012916756),(1166,7564052382712138514580),(1169,544759509646406076895413289100),(1170,16175079608),(1171,15369552038),(1172,3383679),(1173,6936791021115222950025),(1176,1387177408264028189),(1177,169330361147421),(1178,107599010140684363212816420),(1179,14496997545),(1180,15090697706924220629009),(1183,3137889),(1184,8892402629997059801269),(1188,3416405),(1190,61147003104702867452716371966354128924),(1191,124259243991206),(1192,3514721),(1194,4361203391989789400602839052197981),(1196,828761841332428821),(1197,1153060607526084765),(1199,828759099802173573),(1200,3137857),(1201,881448370804911217339645108260),(1202,176479535513638),(1203,905324691983769735),(1205,75564874335441879278280861),(1207,3137905),(1208,12544308441011691626564),(1210,262470492037476332793191841836),(1211,846777897163399315),(1212,123709958054101),(1213,77380587593326032367927453),(1215,9335025395928627650708),(1216,12544240884268099248148),(1217,13577312602188096593959),(1218,137454323122354),(1220,3416373),(1221,9445872508949925167261),(1222,454910296507981865),(1223,25692699239112873404039188),(1224,7969952817077363474565),(1225,1022420481855627428),(1228,9334881263146218266772),(1230,287231408959917638049996210196),(1231,3514709),(1232,17181352105),(1235,1139531116677685405),(1236,9335052421375286984858),(1237,1022418282630906004),(1239,8302007728897183178884),(1241,77380587498728999716487330),(1245,703187724824897537175839735820),(1247,7748722306209400887378688766148628),(1248,571990141380640800),(1249,990910679573217413),(1250,4612235510911798231069),(1252,828761849185280148),(1253,131951059410985),(1254,4279914870218672046100),(1257,1017935026518900883),(1258,15973785798),(1259,1135017067729715261),(1262,169330495365156),(1263,210015244730462),(1264,1013428677843869843),(1265,138555311251631),(1268,14430052536),(1271,4686036008453496340512),(1272,210015244730478),(1274,3837138962656239288328),(1276,257522056610770156716539805716),(1278,125908377215140),(1280,968373436358566035),(1283,3449161),(1284,257520848090832965900827885576),(1285,139104396026020),(1289,153936526999569),(1293,5213205735017699780030608983892137),(1294,1139514621721690274),(1295,3449129),(1296,8117540287063193264261),(1297,1010197459362789713817104908354),(1300,132506319446217),(1301,26642759684),(1302,120411020517535),(1303,16980385993),(1304,6789194545579271790725),(1305,4686004472810677379104),(1306,571984643688284192),(1307,1783483730447679532),(1309,9335178530960543547549),(1310,170432825540646),(1311,1139536614974398665),(1312,1139536614974398628),(1313,3481929),(1314,9224448519225938165938),(1316,12987079838376621940768),(1317,954848891298807869),(1318,170432221585446),(1319,8191210140077952999566),(1320,170432825565222),(1321,1139514621251829917),(1323,841831266974935055394060533764),(1325,130857253396681),(1326,141304157569121),(1327,118761685926095),(1328,8153843723933491298312),(1329,8458074324795586113269525281054740),(1332,95668787273862),(1333,130857051734184),(1335,972894631594926228),(1338,1157541660789178452),(1339,297262866858565636),(1340,1139534965237276850),(1341,125908511170695),(1342,75566313316602463133253778),(1343,101716906598567),(1346,16175079640),(1347,841834289473951532704093274180),(1348,1139536614974202029),(1350,3911007013090755969028),(1351,382838957232504864),(1353,12101519016052702871593),(1354,17181630677),(1355,12987016787981905764384),(1357,572024230267813917),(1359,3137817),(1360,4612235521360849764384),(1361,572025878662783014),(1364,12987070831176964505632),(1367,14020088513050675388461),(1368,3514697),(1372,16175079639),(1373,132506520756425),(1374,72543961865071093278646470),(1376,14093884496544902029359),(1377,126045754227898115567419430),(1378,68725651447861),(1379,68725986992181),(1380,124259915194503),(1381,1085493419445690537),(1382,210015244697707),(1387,1017933926738911410),(1392,8707894651364618895560),(1393,963883583378350217),(1395,175929444540457),(1396,16980386008),(1397,131957436039359),(1398,1261054627659644933),(1399,999916777772368014),(1400,15973761159),(1401,12986944723789791436832),(1402,118761685950599),(1403,1139511872942481555),(1407,1026930671908069381),(1408,238052790648870),(1409,1013429226996031622),(1410,1711436585126027349),(1411,10920940906132697063460),(1412,175930249535520),(1413,972895731106242695),(1414,153942432579592),(1415,14610298737421724516418),(1416,851279847053607069),(1419,124809201172684),(1421,5213203261555472789928331915329672),(1422,10920940921525859852293),(1423,14430150857),(1426,1026938374932725857),(1428,562979093835186208),(1429,900805693085909013),(1430,990910679572783251),(1431,2531609),(1433,1080949679992774677),(1434,4503224832614691859438760224874653),(1435,1085485721589112977),(1436,3910970977696532987943),(1439,15369535652),(1440,170435510526005),(1441,119861130412236),(1442,1396246741536202805),(1444,130856783634630),(1445,990909030104375492),(1446,39881687934005673171805183348067860612),(1448,29058932784),(1450,68010268680581848243609745),(1454,72543150154257864512987270),(1455,122060489294039),(1456,68916741670855888258367620),(1458,13577884560991651110985),(1460,13577312604388730724423),(1462,122408425186410819356295234),(1464,119688342092277903713206338),(1465,132505581248678),(1468,5132016674573996467982646822371460),(1469,15369265276),(1470,1135026966690889852),(1473,981897982156013608),(1476,125907236200617),(1477,981897982155915292),(1478,9445872502354264948909),(1479,1139548706112372898),(1480,14093884496544902553647),(1481,115464222261428491102158895),(1483,131956764688550),(1485,1008892084881104917),(1486,9224173766658688598148),(1487,8892159402078050238597),(1488,529900603873446858035872211110),(1489,139103590260905),(1492,9335178533710396661980),(1493,8449563658843288051844),(1495,8389042205),(1496,9482711931910173827207),(1498,1017931176953036937),(1501,911158024905727087188285644804),(1502,6490650879657268016648745268805661),(1503,623994323798635252136325742724),(1504,15369551983),(1505,8892348559309915103394),(1506,9335183037306198368418),(1507,4686036006802081357844),(1508,175928370389033),(1512,1585329197751697425),(1514,101166882300067),(1516,1080963426908545158),(1518,89469365989437036803989542),(1519,435582533303409925842092692377595275452448),(1522,911196412728114770315634802768),(1523,132505044328614),(1524,1153060608063275196),(1526,981897982156275784),(1527,1080994217999327404),(1528,17181343912),(1531,227057674960990),(1532,77380587633869427754893521),(1534,14906410425567597207584),(1535,8707894651365021622478),(1536,1067478468093321348),(1537,71637267356225689452093606),(1538,65289410579971019784634500),(1539,125908376952965),(1541,522479682739085332),(1542,1031444175731146949),(1543,1080989268317118505),(1545,12101573063096723341353),(1548,1387164214594281513),(1549,1139531116745236676),(1550,1139543212245557345),(1551,1076482371162357927),(1552,12987016787980898795549),(1554,175925014896672),(1555,14905478176593420886045),(1557,15090697706924220629024),(1559,12101532542244949114885),(1562,1085493418909008007),(1563,954821951384952861),(1564,32038969451238373185609732),(1569,16040583354),(1571,8449626696043126374533),(1572,1622179),(1573,1966243),(1574,68010268698602297154076817),(1576,15839568035),(1577,15369609379),(1578,34156213156237182746624032),(1584,381137354596059771688469349600866700116000),(1585,693278462113119973416117018690),(1587,3579051196404717658141),(1589,132506520838351),(1590,1387177408733814804),(1591,972895727884730463),(1597,65289669010057027776749735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1556974 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3240c1cb5d0205 0xdc45aa8077000a 0x1fa4404802909b2 0xa6625811f0242) (w 0x9e417386250e49 0x36461582f90842 0x1c1c57f86cd05ca 0x13c1e983cd0e02)) (q (w 0xa408982db13ea 0x8a426b81810f8e 0x407c88df11c6 0x184c042814f00aa) (w 0x4dc62640298056 0x200c265869b026a 0x287c3e7852b09a6 0x27d437e87011252))) (q (q (w 0x22ec02a800105b6 0x60a027c2291172 0x50400280c900e6 0x200c0ac84d906e2) (w 0x13c08f81210fc6 0x13e26b88bf1896 0x183439e87490a0d 0x35406c40778ada)) (q (w 0x154000869f0e36 0xf345b4833e81f3 0x277a089c7790e36 0x43d3811309a2) (w 0xce43398bbe8227 0x124424641358a36 0x31c1c588cc826f 0x215446288a50303)))) (q (q (q (w 0x60e04889370076 0x66c2cd87a913e1 0x1564467861f0672 0x21540a788cd0452) (w 0x2ba449b803b001e 0x229404881830056 0x21445341838076 0x24dc4288c0f0316)) (q (w 0x5ac1888b3e810b 0xa7c08f8186831f 0x61e11488f305b6 0x2f744008141077d) (w 0x152c53581750412 0x287c074865b0b36 0x61c37e87011252 0x187c19287e10196))) (q (q (w 0x135c015857d0c26 0x22c4451861b0322 0x146c42888af0452 0xc82065c937010a) (w 0x2abc2ce85b303aa 0x24a448c865b1722 0x1f840c386fd0dfe 0x19ac309861f064a)) (q (w 0x8a445580010056 0x228c3048851115e 0x24dc04280cb1162 0x29aa065c6170c36) (w 0x10544c289e30c5e 0x63c3a583710496 0x24dc26b8c4b09a6 0x19ac2be851b1592))))) (q (q (q (q (w 0x1f8a074c617126e 0x13c3e088b901b6 0x6f40158029117e 0xc1c015861f007e) (w 0x1012013c937004e 0x145ae810300e6 0x42c1338038807f 0x5041c8839700da)) (q (w 0x2f64099850d007e 0x135c26c802702b2 0x3a4065861b126e 0xa44014027800a) (w 0x2162014c9370ff2 0xe6607885f0aa6 0x19ac0148027135d 0x3a401c86171896))) (q (q (w 0x3c01d89370196 0x19da013c1830122 0xa65b88b0f0b3a 0x212c00c8c6f1411) (w 0xf6401480011456 0x109c096848f090a 0x62c42d885310be 0x401c801f0086)) (q (w 0x214048806f1896 0x60c49b800f0076 0x24430b86650c62 0x1a4200fc0270056) (w 0x25442678aed103a 0x1c0438286610d9a 0x203451983f30b36 0x228c453812d0452)))) (q (q (q (w 0x44558851115e 0xf2c33b40398c26 0x46158c6106d2 0x2f7a01fc6131466) (w 0x22742f283f30442 0x1a7435289290e0a 0xfc027c12d0002 0x22742d5406d825a)) (q (w 0x24a41f982d9184a 0x1d643a68c670e0e 0x22fc0368af305e6 0x4b41c5859b11d2) (w 0x7c01c8631101a 0xec00786170cca 0x9c0158091126e 0x1bcc1968bc080e7))) (q (q (w 0x15641be83d30326 0xcb429e874a810b 0x32e28d89d515e2 0x17941e6862509a1) (w 0x32c2cd8be50cb6 0x1f9c50089a7010a 0x1ea416d88070242 0x8a40cd87010ef6)) (q (w 0x1cc46a88d90ab2 0xe430981830002 0x3c30b8665003e 0xac04889370076) (w 0x2d7c29e4073804e 0x132c1b8844f065a 0x2034096859b0cee 0x1cc42f885707b2)))))) (q (q (q (q (q (w 0xe428d81831896 0x9c332802b003e 0x24dc01d800f0c2e 0x31c048401f8122) (w 0x27c41d984d0804f 0x252411f892911ae 0xc74549871b0e32 0x187c00084cb089e)) (q (w 0xda2039c55705ee 0x1fd41d487331272 0x8fc50388d71526 0x1e9c3d486a71292) (w 0x155c03989030f5a 0x22dc46a885705ee 0x1ce00088a7060e 0x1fdc265836316e1))) (q (q (w 0x4b4248861f01e2 0x216c428885310c2 0x1bc039818b102e 0x3c01d8001004e) (w 0x24dc1c18a850b62 0x24400f802b0c26 0x200c405806c804f 0x5ac1b840738ff2)) (q (w 0x20342e387b30286 0x63a042c4cb0c2e 0x132c635837116be 0x21654280851062) (w 0x99c24f81090fcd 0xe643d982f104d6 0xdc42c183a308f2 0x201c516818f0326)))) (q (q (q (w 0xc1c45b885700aa 0xe0c5428831114e 0x32e63589370c36 0xba437286c9021d) (w 0xdc427183af0212 0x1eac113895109de 0xc409685e50cc2 0x218206dc3150732)) (q (w 0x2b5c06d88531082 0x9ac12f826703b2 0x1ef43d9814302d6 0x17342d485cb0b8e) (w 0x214065880d0b36 0x186c1c18a8518d6 0x185c0158613126e 0x14da042c2cd0a36))) (q (q (w 0x171c04687b304d6 0xac30d880d0b36 0x21446788370c2e 0x3c048803b004e) (w 0xd2065c01f0706 0x32c462403584d6 0x7c5428027010a 0x3e048803b001e)) (q (w 0x4cc08284bb0471 0x764274808d100a 0x166c2d385a90a7e 0xac13f82cd106e) (w 0x3c2338925006a 0xc3a00fc0910a36 0x9e334851b063e 0x99c29c8199167d))))) (q (q (q (q (w 0x9c29f801f000a 0x19a413f8235060e 0x119c28d8091124a 0x146c346401f801e) (w 0x2614317857c804f 0xdbc20c802704be 0x9fc29f800d026a 0x99c32b40358a36)) (q (w 0xee520858d0972 0x194c2d686291685 0x191c53e40859366 0x97c13380850952) (w 0xec18a8b3f0f7a 0x3400280351512 0x9fc41b851b0a7e 0x2b408c8804806b))) (q (q (w 0x2162818647130a 0x23344fa85591149 0x1fc04f87bf1396 0x1d5203fc11f027e) (w 0x92c03f87bd010a 0x1ddc3a5806b062a 0x82401d8a8910aa 0x29ac2a5820b02ea)) (q (w 0x2bc458183bb076a 0xd419c89d50a36 0x9fc00784670c2a 0x14c3e1403b8122) (w 0xb404f88cd114a 0x2cfc2b582f10062 0xed401d816b0a72 0x1ddc42a8b030416)))) (q (q (q (w 0x27545788a6b0a96 0x24413f8615006a 0xd600784670a36 0x261413289230119) (w 0x3408d862f0832 0x2bac1b783a3004e 0x12841de80410b36 0xcc2be8339026a)) (q (w 0x140427b802b060e 0xd430c86650a12 0x3c0488467003e 0xce23288c4803f) (w 0x1f9a00fc00f003e 0x2a840c982b101c6 0x18244a0856b0b06 0x8a44fa4035916e))) (q (q (w 0x47c01a88d90ab2 0x82c403811b023a 0x111430f81750412 0x1ab42a58a6b0dba) (w 0x229c02a851b13aa 0x117404880ed10ae 0x15f201ac00f08b6 0x1b145588343063a)) (q (w 0x14e4178814b160e 0x1dec2de856b0f7a 0x23642ac82290336 0x215c45380550a36) (w 0x2c4586403b8b36 0x2c44070891d020e 0xbc424f88070fce 0xe8c23c83990d4e))))))) (q (q (q (q (q (q (w 0x2b5c4f881930f5a 0xac0ec861f0492 0xec1668c6b0b52 0x146c18380350b36) (w 0x229c02a88b71062 0x117404880ed10ae 0xd0a01ac00f08b6 0x1b141b58ab1033a)) (q (w 0x52c0b5819f062a 0x2443de853905e2 0x111a01dc0550a36 0xb6c104820b023e) (w 0x27542a58a6b088a 0xec2b585bd0b36 0x8a40cd87010ef6 0xd41cd88d90ab2))) (q (q (w 0x117407688a710ae 0x24428d801f08b6 0x10c030401f801e 0x1c6c38389490056) (w 0x154c31882f70e46 0x229c42b88d90452 0x7c46988b708ba 0x70201ac00f08b6)) (q (w 0x43a186c7163a 0xf4c43c82290aa6 0xd454987f50752 0x183446a800110ae) (w 0x229c46c88b705ee 0x3c22d88d308ba 0x219c3244035803e 0x15a42fa85ed0812)))) (q (q (q (w 0x154c17b800101aa 0x1a9c0a9403b863a 0xdb43d681b50fce 0xf043b785e50f0a) (w 0x3541b388070996 0x244015827f0002 0x117445388fd0f8a 0x166c007845b11b2)) (q (w 0x5d4021c31d0a9e 0x229c2a982f70076 0x116c46c802b08ba 0x213c137403b801e) (w 0x28f450e82410be6 0x1d8c021817502fa 0xec3a1873f11f6 0x154c17b860d1062))) (q (q (w 0xac13f845d114e 0x3c22d88d90122 0x2e6c0f287e68077 0x1c8c35382f70c1a) (w 0x10e38d890b1292 0x56c28b884f1325 0x242c02182c306da 0xbdc30680010e36)) (q (w 0x117422d88a70aa6 0x24413f8185001e 0xb640598c268087 0x1d0c38386a705b6) (w 0x2e6c3f385690242 0x201a029c8d50002 0xb94029836d0ede 0x10ac61783d3079a))))) (q (q (q (q (w 0x10c47e803b0f8a 0x24446c8553006a 0x229c45b82f711aa 0x3c22d88d308ba) (w 0x4a407c4035803e 0x15ac59b882b0f8a 0x120c2fc8651100e 0x1b742d3858b0a92)) (q (w 0xb0c0e2895b0326 0x215c2ab80cf0fce 0xd43b9866304fe 0x22dc17b88d50122) (w 0x7c469845d114e 0xba01ac00f08b6 0x1d741238579009a 0x19243ca86bd0e32))) (q (q (w 0x150c22884cb0396 0x155c00081750a8a 0x1fd2017c5ff0c3e 0x281c46b8a9311d6) (w 0x1e9c3d48949047e 0x152201dc55705ee 0x1d02017c54f005e 0xd0c38d8949047e)) (q (w 0x166c1d9802f063a 0x183430f890313e2 0xec02a855705ee 0xc1c2d888570252) (w 0x116c45388d511a6 0xac000800f08ba 0x30945768a8c805f 0x438386a71612)))) (q (q (q (w 0x132c2cd8b488077 0x2a4c48189f1063a 0xe0401d87230f5a 0x215c017802b0c3e) (w 0x117445382f711aa 0xc1c007845b11a6 0x1bfc2d184d0805f 0x6fc2bf81ff05b6)) (q (w 0x15e448189f10766 0x1d0c3d087ad11ae 0x10e30f860d0002 0x1f1449580b11425) (w 0x56c02c81b50c02 0x25dc47f875b02fe 0x85c14f82b10fce 0x1c1c35382db05b2))) (q (q (w 0x28c2021c8d50086 0x8ec02c875b02c6 0x1f9c40387c51402 0xac02181210252) (w 0x2442d8802f04fe 0x116c469845d114e 0x215a017c307001e 0xc1c0b8866b1342)) (q (w 0xbc01588d90aa6 0x229c45b88d3006a 0x3c048845b08ba 0xd6462802f803e) (w 0xf5453189591269 0x154c17b860d1216 0x1dc24d848b0226 0xac2a9856d0c3e)))))) (q (q (q (q (q (w 0x215413f8925119a 0x2294464802505ee 0x10e00784650122 0x229401289a110a9) (w 0x24402183070cca 0xd4463800f08ca 0xbc45a802f003e 0x9628d8a1a803f)) (q (w 0x2312017c7bb0121 0x3c00f846108ae 0x133c2668368803f 0x24a461583791206) (w 0x1d3435389491232 0x455487590e9e 0x18540bd403587b2 0xa6c0b7404382ba))) (q (q (w 0x2c440ec840f0492 0x203429f85a9024a 0x20b4592851b059a 0x7c007809108ae) (w 0x36454f8658809b 0x47c05881310112 0x227c48e84cb09c6 0x181414d84510c3a)) (q (w 0x30d4588859b0c26 0x92456b8c6b0022 0x16a404882cd03b2 0x3c2338331101a) (w 0x146c19a801f09ca 0x17ec4b5807280a7 0x31ac008837d00a6 0x92456b8b110b36)))) (q (q (q (w 0x1394007804d08ce 0x24416681d9066a 0x146c00f880d0b52 0xbac14d86ce80a7) (w 0x63c029847b0886 0x146c0ec824915ae 0x119c6358091059a 0xcd4272800f009a)) (q (w 0x14e00f880d0b52 0x50c6298315167d 0xcd402680530012 0x1c1456082da8013) (w 0x30ac34e86a51252 0xa94267897506d2 0x28cc4f787f7055e 0x4b4248861f01e2))) (q (q (w 0x216c43088530c1a 0x4004818b10b2 0x134309801f0122 0x2b0c34e4009866a) (w 0x8bc09d40538d3e 0xb6c16c81df1086 0x1c1c47d838f1252 0xf443ac874f0e9a)) (q (w 0x14c615836915e6 0x120c2fc86510ad6 0x2dcc2c5854902ea 0x109c1d386dd0b4e) (w 0x2e0c42d8a330c1a 0x4b40c58859014e 0x198c16181c512b6 0x119c00486310736))))) (q (q (q (q (w 0x3c0488001009a 0x3bc19a801f09ca 0x227409d40098c26 0x148410f82250b6e) (w 0xbcc3838a0705b6 0x1c5c1b487590ea2 0x318c6158a970106 0x4b43098a330002)) (q (w 0x8ba026c63f07b2 0xda44ba86bb02f2 0xb64579821f044a 0x1a9c382875905b6) (w 0x24a431f804d0d4a 0x184c5198001122a 0x288c278404d825a 0x1a743a68c2b15e6))) (q (q (w 0x217c51983d9009a 0x184c000885b10a6 0x30ac38e4053825a 0x1d643a886a7140e) (w 0xd7c57983d105e6 0x166c47488bf00da 0x62c02a880d0716 0x244000812d00a6)) (q (w 0x18c40218053803e 0x166077800f0122 0x187c579893f13e1 0x23a447a88bf00da) (w 0x20341c584570b36 0x3c048818b0302 0x18600f812d09ca 0x115c42986090069)))) (q (q (q (w 0x215442d886110be 0x2402c812d00c2 0x4da004c01f001e 0x2401540358002) (w 0x204430489628013 0x1bfc48588031012 0xa7c2eb82d90ad6 0x1a450089770126)) (q (w 0xf40a5846705de 0x145c0d78689042a 0x8cc2d487dd173e 0x73c0be82b7022e) (w 0xcd4272800f0392 0x4b4048827f0ee6 0x30201ec01f0012 0x1ae38582ef02fe))) (q (q (w 0x1a74039c4cb0cbd 0x6d402380d906ce 0x2dc203bc17f0662 0x25541bf80951096) (w 0x174c37d82f701e2 0x173403b87270e5e 0x119c18c806b0b36 0x2c406680c90186)) (q (w 0x3c000803d028e 0x2684077833509ca 0x184c048827f0ee6 0x7c004802b025a) (w 0x594093880c807b 0x2444d0801f0a36 0xf6004803d00ff 0x3345ec815b08cd)))))))) (q (q (q (q (q (q (q (w 0x24e161866a810b 0x19ac1988af70e95 0x257c2a681b515c6 0x51c0be82070b5a) (w 0x24c1384085810a 0x1e141e280448127 0xac13780770356 0x2f642338a5d0586)) (q (w 0x150404980b1019a 0x166c04286010a86 0x9fc19a84e5001e 0xf400480911342) (w 0x119a022c01f025a 0x33406480c300d6 0x7c272800f0122 0x1c2c3008093014f))) (q (q (w 0x7c27280450127 0x2444d0827f066a 0x2912004c03d0012 0x17e410885af0782) (w 0x1aa01ec5ff0c02 0x1a240b184671402 0x18040a489ab1392 0x1394007870b014e)) (q (w 0x24413f8773003e 0x1dc5ce404580fe 0x33406480c308ce 0x2f5412482970162) (w 0x16a42e68c43028e 0xac16780450b36 0x2419a84e5001e 0x4b404889a104fe)))) (q (q (q (w 0x3342334045803e 0x8440428147007a 0x9fc4d080450126 0x7c272800f0122) (w 0xaa01ec009066a 0x217c429803500a6 0x7c048818b10b6 0x2c9201ac03d01de)) (q (w 0x203401ac03508ae 0xf400f800f0122 0x7c01a800e808b 0x28a01ac091007a) (w 0x164030857d0cd6 0x84401a802b0532 0xcd400f84e5008a 0x7a01ac03d0012))) (q (q (w 0x24744264045825a 0x103c209846680a7 0x914008807c80b3 0x4c404480d88023) (w 0x2134029889f0162 0x146c4c280590022 0xcd400f84e5001e 0xf401a8045059e)) (q (w 0xa5c14580910492 0xfa029c009052a 0x216c22b885301e2 0x14c0c580c700de) (w 0x310c4f887ad0d4e 0x3c048859b0b4e 0xf401a804509ca 0xac30f801f0012))))) (q (q (q (q (w 0x1a7c4a48a8680a7 0x1fdc26783691856 0x214c519849101e2 0x216c22b8607084e) (w 0x20340c580c700de 0x244000861f00a6 0x184c19a84e5001e 0x7c015803d008a)) (q (w 0xdf40088984808b 0x1b4124829715ae 0x2034460859b1886 0x62c22b8c6b0a36) (w 0x24443088ed119e 0xd401e8009001e 0x46022801f0056 0x1b742d384df1691))) (q (q (w 0x256c233818b1706 0x198c0e28043046a 0x139400780910022 0xd41678335003e) (w 0x233a004c009007a 0x233460e802b011a 0x2154406838b0b36 0x3c0488467164a)) (q (w 0x2419a801f09ca 0xf443f5806c8023 0xb6427982b11496 0x1eb43d5870712a2) (w 0x4b430f80ff13e2 0x20ec179806c806b 0xd43f888ed1182 0x166c004802b00aa)))) (q (q (q (w 0xaa01ac01f101a 0x1fbc41d82f300da 0xd41cd88bf11d2 0x3c22b8009066a) (w 0xe2c406859b00aa 0x7c04880110316 0xac30f8a9a806b 0xe6c2cd8861025e)) (q (w 0xaa01ec7d9101a 0x28ac3a78b0f1492 0x25241e883cb0096 0x18343ef88211076) (w 0x401e806f084e 0x4b419a84e50122 0x243ec849310b6 0x115c01a8853003e))) (q (q (w 0xcea01ec00f0022 0x2604212806f05e2 0x1a9c4a4877d01b2 0x2a5c3ac874f0ea6) (w 0x24401e885f07b2 0x7c249812d09ca 0x214c00487d9016e 0x3c0088457006a)) (q (w 0x157c5b884ee8023 0xcf43b1874f1096 0x267439f894907a2 0xbdc0008981012a) (w 0x7ec36840358c1a 0xabc3fb8b6d05be 0x187c078829f054a 0x2dc3f887eb13de)))))) (q (q (q (q (q (w 0x430680350162 0x209a01ec613025a 0x2394021c61f0aca 0x124413140458fd2) (w 0xf620d8045007a 0x10e53a80430fc5 0x1f9430f8607104d 0x115c022c8c7119e)) (q (w 0x1dcc015803d0086 0x2400785b100fe 0x2444d0827f003e 0x133c5de403d8022) (w 0x1d3461084f10912 0x20f2021c0010dfa 0x125c17a8a371096 0x2ef4112821f0546))) (q (q (w 0x154c00082db0312 0x10c49488870c7e 0x28aa029c61307b2 0x1c24030c52105f6) (w 0x281c4a88c21161e 0x221c02987010e0a 0xf6402189290c7e 0x231c46488cd0aa6)) (q (w 0x4b43f286130002 0xc0463187a480db 0x154c34e87190e9a 0x1fac3f4804d05ee) (w 0x13600087e30fde 0x1d340218c370f49 0x281c030406f87b2 0x2c3c2a987010e12)))) (q (q (q (w 0x124c45d88b900a6 0xf6400087a51842 0x1bc49488870c7e 0x2cc15640538c26) (w 0x62410f8acd0002 0x1d6438386a705b6 0x184c037892900a6 0x2ccc249803480a7)) (q (w 0x13402988e314ea 0x19ac3188185025a 0xac036845709ca 0x4404889a1007a) (w 0x26007801f0012 0x146c012864d08cd 0x1394007866b0012 0x268413f8335003e))) (q (q (w 0x2601e80110122 0x4623184571149 0x96451845d1169 0x24008800f0012) (w 0x62c3f6403d801e 0x7c0078091164a 0x1174466404d8012 0x16a45c74053915e)) (q (w 0x20345bd82cd0dae 0x198c13f804d0a36 0x24431880530ee6 0x186004801f001e) (w 0x1b6467845d1161 0x196c157803b0f59 0xac309861f13de 0x1fc2cd88550077))))) (q (q (q (q (w 0x4b42488609101a 0x7c01e806100da 0x2324007800900a6 0x25dc5d8875680df) (w 0x27bc022829f11fe 0x2c9413f89a10056 0x1824048805300de 0x24030806d0922)) (q (w 0x117400f812d007a 0x166c01d4053801e 0x18240268851101a 0x184036812d0922) (w 0x22ac007801f007a 0x1caa01dc00900a6 0x132c47f897704b2 0x27bc3fb829f13ae))) (q (q (w 0x9fc01586130c3e 0x4b402984670076 0x124430484e50122 0x2420d806100da) (w 0xee00f803d001e 0x16c400f84e5005d 0x1692017c6310076 0x8a44eb803d81ea)) (q (w 0x21443f088a30246 0x13428e803b0c62 0x2400880ff005e 0xf2029c01f001e) (w 0x215409182290562 0x14c22e88b50fca 0x24008803b01fe 0xbc026851d001e)))) (q (q (q (w 0x1174455403d803e 0x2bb417240539192 0x1c0448c86cd0046 0x4b430483f30dfe) (w 0x15cc1d287528047 0x1d0a030c81d07ae 0x8a4030802316a2 0x147401d8851025a)) (q (w 0xbc026880d0b36 0x3c0048053003e 0x45768a2a80df 0x1d0c3838ae680fb) (w 0x117442a801f0076 0x1fe017800f00de 0x4b411480610045 0x1bc22e885500fe))) (q (q (w 0x20342cd851d0076 0x14c00f802f009a 0x2152011c00f0012 0xba2030c85108ba) (w 0x119c40083311402 0x2ec13e406f8696 0x1b4202fc60900be 0x4115807f9792)) (q (w 0x166c44e802a8113 0x2240248678811b 0x2f4403f869500e2 0x1fc3bf814b06c2) (w 0x1ef429c82f1011a 0x1e7c582856b0aea 0x1e9c02f873f133e 0xec00086ff0e9e))))))) (q (q (q (q (q (q (w 0x134406851b0a3a 0x14c01e80ef003e 0x3c004802f00c2 0x126011840b06c2) (w 0x24644b887c91609 0x7c01180491292 0x8e304802f009a 0x461c896500fd)) (q (w 0x83403789268093 0x1dfc024828303b2 0x10942fa85e90176 0xbc401b81690846) (w 0x15ac2ba87bd0a72 0x312c27280910002 0x203428d80110b62 0x240308053007a))) (q (q (w 0xbc02689490c12 0xbe007801f0076 0x18d401bc61f0055 0xbe3048919005e) (w 0xf3c017874f0581 0x8e00f803b0046 0x8a012c0110049 0x7c00780250922)) (q (w 0x22744ba40238012 0x18fc112821f0b72 0x292440e84f305b6 0x1d3c37f8001025a) (w 0x7c015802f8f4e 0x3c00480530076 0x13401c802a807b 0xec2d8801f09ca)))) (q (q (q (w 0x3c22e80090836 0x242417e809c8093 0x1c2c0428b2b084a 0xec2d884e50002) (w 0x4b44d0827f00a6 0x1834048802b003e 0x2401e89490cf6 0x404e405f801e)) (q (w 0x1c619b84ee80df 0x14bc058814b1355 0xf5c2b782fd133a 0x2caa03fc5170c1a) (w 0x2422042c0b11332 0x180403f808500de 0x4b4306867b00be 0x9fc076802b1152))) (q (q (w 0xf44a4890b0092 0x14c01d801f0122 0x24011841b00da 0x2a1a01ec00f08ba) (w 0x2bb440e85dd0606 0x24a4366895113e2 0x1bf43808705099e 0x8a42cd82db0cc2)) (q (w 0x134030851d101a 0x14c0178949025a 0x3c00f803b0012 0x242417e806e8093) (w 0x287416f80b1084a 0x231c306867b046e 0x1f0c02480650366 0xac0178949012e))))) (q (q (q (q (w 0x14c2d88c4b0c2a 0x244096803b114a 0x3c004802300da 0xaa01ec01f007a) (w 0x24401e89a10092 0xf6004800f004a 0x13c330807d16e1 0x20342cd812d0452)) (q (w 0x940268061091e 0x24007800100a6 0x12600f803b007a 0x2e2401683531755) (w 0xdac3c2404d8366 0x2140af80770b2a 0x17e430089930caa 0xdb447f815b00d6))) (q (q (w 0x1f8409682c315ee 0x120c2d884e508ce 0x7c01284930076 0x24008804d007a) (w 0x244007804904fe 0x1e145f78654809f 0x57c2a6854f0bf2 0x5fc0dd89670656)) (q (w 0xb0c57b88ff0e96 0xec2d8845d0fca 0x7c01284930906 0x24008804d007a) (w 0xee048800f04fe 0x2bdc47f859b00d5 0x119c3f0804f0586 0x4401284930076)))) (q (q (q (w 0x2400f84e5001e 0x244024827f007a 0x24011806d0056 0xcc4524009801e) (w 0x169c26f8560801f 0x269c4c58bed0dba 0x200414f82a90fc2 0x90c331812d139a)) (q (w 0x9430880bd0022 0x116c22e88a70012 0x7600e80d8803f 0x28d44c486a5045a) (w 0xd040ba86e70dda 0x302c121800106ce 0x28f2011c611017a 0x1eb40fd88fb1672))) (q (q (w 0x194c5f4872909d6 0x1d436e8bed098a 0x445f881850046 0x184405e8c0b00a6) (w 0x1f844d382a1053e 0x90c0968a8f0552 0x116c453801f115e 0x2412880251002)) (q (w 0xce22e802b0c26 0x18401c81a11151 0x2f402980110002 0x9400488a7115e) (w 0x1f5c2738a568073 0x1df42cf863f0bca 0x2ce449489891292 0x28d437e86ff0e06)))))) (q (q (q (q (q (w 0x15ac601821705b6 0xd1c38585f90caa 0x2f460582511152 0x2a3c150829f0c22) (w 0x2409688af0486 0x1a201dc18500ea 0x1e145758213149e 0xec28d880d09d6)) (q (w 0x2fb41be84c50072 0x1d436e83310c2a 0x1f844d380230066 0x4b454788010552) (w 0x9402980110486 0xac00f88af0012 0x8e22d845d114e 0xf7a019c10116f1))) (q (q (w 0x13c44e683cf0de2 0x40968a49103a 0x184405e80530486 0x7c4578009004a) (w 0x116c22e88a70056 0x2ce201cc0230996 0x4b40e582db03fa 0x131c359852b03c6)) (q (w 0x1c1c37189291226 0x90c01c87590e9a 0x2401280bd00a6 0x116c22e88a70056) (w 0x1ffa01cc0230996 0x22a428d880d0782 0x7c01184450072 0x7e22d845d114e)))) (q (q (q (w 0x52c4ee865f0db1 0x943ff834b167e 0xf04265859b0056 0x229428d800f101a) (w 0x1ac2011c009003e 0x18a423780230cc6 0x3c40683c11686 0x7c452851b147e)) (q (w 0x68c1a589268047 0x7a42c08a0b0f7a 0xe600482510ee6 0x16bc575821315dd) (w 0x445a18629070a 0x146c51f800f101a 0x7c45280390046 0x26fa008c00904a2))) (q (q (w 0x1b9c47d89490f5a 0x52c59f82f114a2 0x249c0ba8823098e 0x20342cd80110646) (w 0x9430880bd0486 0x2294007802b0c26 0x28da008c009003e 0x3645158057043a)) (q (w 0x78c09682db0542 0x244c26386b30fae 0x24544c486a50dfa 0x90c00086e70dda) (w 0x8e00488c7017a 0x25244a8890f015d 0x198437f8705099e 0x19f40fe820105b6))))) (q (q (q (q (w 0x1f5c0968a3d14ee 0x2f412180010d66 0x2ce201cc009118e 0x3641538843031a) (w 0x28f416c82a105b6 0x2f401dc243025a 0x1b8435286d91252 0x8c01c89890dfe)) (q (w 0xac00f800f0022 0x3e0048053004a 0x952008c2a91131 0x12c05c8157053e) (w 0x7ec08b8a7717d2 0x198c140818512f6 0x2412880010ee6 0x1df45dd401f801e))) (q (q (w 0x1cec381815702a2 0x315201ec60f05b2 0x94a024c1fd0402 0xa840248b39030a) (w 0xf642a9803d054e 0x1f94261801f119a 0x119c0968a3d0022 0xcd4121800109ca)) (q (w 0x183c464882d001e 0x7e0048251118e 0x194c5fc82310f19 0x1e9c1d087290f86) (w 0x12f409981d30dfe 0x23342a980110fca 0x14b4309860f105a 0x231c45a82f7066a)))) (q (q (q (w 0x1a7c35c8178809b 0x48414e80bf03fa 0x2cd2027c0bd0002 0x161c15b8b4309aa) (w 0x4cc2ea897b07ce 0x13402787e5097a 0x53c17b8a3d02ea 0x231423088b50a5a)) (q (w 0x90c402801f08da 0x183c416800f066a 0x25ea00fc009118e 0x74c2a988cd022e) (w 0x24cc2418be90fca 0x232c2b48425053e 0x22d429680bd05ee 0xcd423688c508c2))) (q (q (w 0x24463882d001e 0xa02026c9491312 0x1dcc331897b041e 0x1482029c00904a2) (w 0x1c4c2528057870e 0x154c5fe87a50c7e 0x130c02988cd07b2 0xb6444387e5053e)) (q (w 0x18c4000812d0022 0x2430788c9105a 0x1394233841b0c26 0x1eb4026800f066a) (w 0x23ec52189510dfa 0x1b9c37586ed122a 0x7e01588c7003e 0x1ffc1468111049d))))))))) (q (q (q (q (q (q (q (w 0x11dc5d48653130a 0x1d541e08b430c52 0x119c332851b09f2 0x94400f800f066a) (w 0x2bac577404d8012 0x1ffc5818af10082 0x2d0c3148ba9070a 0x3c19a84670a36)) (q (w 0x1340048251003e 0x1361de8b448083 0x24540268b41124d 0x194c14f89130db2) (w 0x17e00488b50a36 0x7642d68a7f0a95 0x20b4020805f0c56 0x146c3328b8d0c32))) (q (q (w 0x3c19a84670056 0x1060048251003e 0xa7c3ea87a70e51 0x195c32781a305e2) (w 0x1634013887d0f7a 0x2e3401586130082 0x94445a80bd0a36 0x119c33286190012)) (q (w 0x10600f800f066a 0xb5a02fc51b15c1 0x13449385490346 0x52c4ee86d9122a) (w 0x2412888b50a36 0xa4c0728804809b 0x1c20c8985049e 0xe140268b3f062a)))) (q (q (q (w 0xb24015805f0c8e 0x12a425c8503038e 0x119c33286190082 0x3c19a800904a2) (w 0x29a2020c01f0a36 0x13649381a306a2 0x192c1de85ad0c32 0x1ef459f8b430b1e)) (q (w 0x203421984ad097e 0x9440208461118a 0x132030c01f0012 0x2412883bd0b5a) (w 0x146038720809b 0x18a44c240698a36 0x16345a1406b881e 0x1ae127806b17fe))) (q (q (w 0x1be400685af03a2 0x134034816d0346 0x241288619171a 0x8345d040698a36) (w 0x1be2d787850ffe 0xdcc03bc4110579 0x16b449381d902fe 0x2e8c0b3806f077a)) (q (w 0x1a430a838b10aa 0x146c416800f066a 0x231460e88cd101a 0x184020801f08c2) (w 0x290c609885480c3 0x294417486eb02fe 0x249c0ec8175057a 0x20b41de85ad0056))))) (q (q (q (q (w 0x307446683d9101a 0x2423088c5001e 0xbc428d871f0cda 0x7c0308b3f085a) (w 0xe2c42a40698082 0x1f60e885ae80df 0x1f40e68bb505b9 0x18438f806900de)) (q (w 0x23144068c1d119a 0x7c28d804108c2 0x7e0078335105a 0x11142c781cd124d) (w 0xdbc4d4805f16f2 0x7c22b800f066a 0x1c05586030a36 0x1060048251049e))) (q (q (w 0x47c12a80bd1005 0x6d4081811d008e 0xa7c1638213088a 0x1ffc30a8ba3039a) (w 0x52c2d7878515d6 0xe8c32781730caa 0x10404d858d004e 0x17f4055824f0152)) (q (w 0x7c22b800904a2 0x2ce2020c80d0a36 0x131c0ee82a11176 0x1b8c16d82d9147a) (w 0x27c43d6870711f6 0x261430e812d0486 0x1ffc0c281fb0886 0x5cc0a5802b0b5e)))) (q (q (q (w 0x29e404d858d004e 0x115c00482510082 0x7c28d880d0b36 0xbc4a482ca8083) (w 0x26a017c7eb0fde 0xba023c4b1098a 0x20a017c6110022 0xbc45f87e30552)) (q (w 0xac0968071099e 0x120c406859b001e 0x944020804701fa 0xbe00f84570012) (w 0xcd433182050469 0x51400f8457001e 0x201c06f87e68083 0x311c22280110e96))) (q (q (w 0x1e1457587ff0426 0x29ec0e681d90a96 0x18440a2851b1746 0x115c020802f116e) (w 0xbe004801f08b6 0x21f2019c0330135 0xbc019858d0792 0x3c19a800904a2)) (q (w 0x10428d801f08ae 0x74428d83c2805f 0x184400887e68067 0x203424088b7008e) (w 0xa6c3ff85af088a 0x115c22d80090826 0xbc31581d10a36 0xaf2023c01f0082)))))) (q (q (q (q (q (w 0x1ef40b382e9082a 0x11c04d858d004e 0x7c017803314f6 0x10a2017c041028a) (w 0x2f43088a51112e 0x18540db4033916e 0x28d414f82170ca6 0x18ac121812d1382)) (q (w 0x163c0a2820d03b2 0xcc016836b00be 0x1d2c0b38b3f05e2 0x5d42048a7b082a) (w 0x152416b802b124e 0xcd428d845b0dba 0x94400f8457001e 0x11e020802f0012))) (q (q (w 0x28d445f822d0f81 0x3dc04f812d057e 0x11c241864b0c32 0xbc4018802d0066) (w 0x10543a58167167e 0xdac02f82430812 0x166c49381750056 0xb5c53d83c50772)) (q (w 0x146c22d86dd0a92 0x115c020800f066a 0x7c017800904a2 0x1b742a483c108a2) (w 0x115c22d851b005e 0x1c5c02b402f803e 0x2a5c27885110c7e 0x254437e87ad0da6)))) (q (q (q (w 0xa84153821f1486 0x1bac376891511f6 0x452889c1146a 0xc609683d90486) (w 0x1a12019c2a11671 0x5e401e86b50542 0x61409680310092 0x22ec00482430002)) (q (w 0x22e4007855307b2 0x116c22b88b7005e 0x14c4429403d803e 0x22dc00788bf007a) (w 0x115c01788b908b6 0x2cdc3e0403d803e 0x120c2da88030386 0x4414f87e300a6))) (q (q (w 0x183c41482431382 0x254422d88b7025a 0xbc45c8a510dda 0x7c22b803d001e) (w 0x269c40140418012 0x16d42ea85870d36 0x94414080110fc6 0xbc45c860f1052)) (q (w 0x198c3b9800908ae 0xf4020817516e6 0x144530403d803e 0xadc3e2897b0252) (w 0x10641886dd166e 0x64c023c4c50a1d 0x10641889a70082 0x2fc373804f1479))))) (q (q (q (q (w 0x90c40380410fce 0x1060c28611017a 0x161c36e837b1789 0x195c2c586290b12) (w 0x2734241829f0ca6 0x2f4121812d006a 0x3c17b80410c22 0xf400f845708b6)) (q (w 0x2412882810cc6 0x4ac3e340418ee6 0x14c1428483166e 0xa7c3f489a7008e) (w 0x4b440489cd0022 0xa04020883511a6 0x90c12887730cc6 0xbc00f845b001e))) (q (q (w 0x2401e8611017a 0x3ec59787d68083 0x27e44c740478096 0xf2c2d086768097) (w 0x13e5b88b0f146e 0x154c5b2890d0abd 0x123c515804f11d2 0x28cc0008035008e)) (q (w 0x273415382a10c26 0x1844121812d017a 0x1a94382851080a3 0x28ac42580fb03ae) (w 0xf640968001009e 0x123c179899c80a7 0x237c47183d900a6 0x28cc15082a700a2)))) (q (q (q (w 0x184c121812d139a 0x10402bc611017a 0x24007802f007a 0x25243be891a80bf) (w 0xf7c10f86ff0e06 0x28ac1158a3717fa 0x90c00089cd0542 0x1863088011017a)) (q (w 0x17b44a6896f1721 0x154c17b8569084a 0x18941e98b0e80d3 0x2e441d589831456) (w 0x24a4521877d147a 0x1d0c39c873f11f6 0x55c309800100d2 0x2f42a982f70096))) (q (q (w 0x1a630880110486 0x15a2037c0011455 0x1e9c58789490816 0x245c2f283d3079a) (w 0xb4c51b859f00d2 0x55403080010542 0x90c05e804b02ae 0x28f2030c2f70aa6)) (q (w 0x11f4373821f14ee 0x55c03780611196 0x263417b85530096 0x17c46988d511b2) (w 0xf405e86110082 0x18c400482430002 0xbc00f845b001e 0x17a453b8a4c801f))))))) (q (q (q (q (q (q (w 0x1b9c370899f0ad2 0x415088cb1226 0x154200fc98d017a 0x3c015402f80aa) (w 0xf605c8046801f 0xc4020c04914ed 0x154c45d80010056 0xf40078383117e)) (q (w 0x3062023c0090486 0x97435f898903b6 0x411580551176 0x24121803d008e) (w 0x9ec09e873a8097 0xe0c45f88bb0c1e 0x41158151001e 0x241218047007a))) (q (q (w 0x3ac10d82d480bf 0x15402f825d0096 0xe0c45f8009008e 0x228a023c12d001e) (w 0x22d428e804701ce 0x35a023c00f0706 0x132c17485e51616 0x1034200810d1386)) (q (w 0xac00783831896 0x6c460085da8097 0x1124032807b02fe 0xc202ac4c31442) (w 0x1f0c02a88a50aa6 0x2334114822d10aa 0x85c3d6804b1192 0x28f451a829f11f6)))) (q (q (q (w 0x944121802b1382 0x1bd428e83830012 0x185a025c4c3001e 0x1240194055801e) (w 0x302c2a9802f139a 0xbe46488cd114a 0x90c220810d0162 0x24307800f0706)) (q (w 0x2c457a802e8067 0xff451d85fb12fe 0xe0c121874b0066 0x3c37a80090c1e) (w 0xbe28e804b0986 0x270c2ff840d0df1 0x29da002c00f000a 0x273439d80b902a2))) (q (q (w 0xce30782430002 0xbc14f8a5303f6 0xe0c6258009000a 0x12c0ba84c3001e) (w 0x65c1038682800b 0x174195835b0a9e 0x1a8451082810e96 0x9440258175000a)) (q (w 0x3c37a83830012 0x11c096851d0986 0x12b425f809a800b 0x11e00887e4805f) (w 0xf4018844b0081 0x90c00083d90aa6 0x443f587ef06ae 0xac023840d025a))))) (q (q (q (q (w 0x3c1c1860f000a 0x443f140318012 0x2430780050062 0x3c57488b6800b) (w 0xeb40474031800a 0x103400887e70083 0x154332846d11b2 0x2430780050062)) (q (w 0x3032002c00f0706 0x4343ad803183de 0xa040178a7b180e 0x103428d861b03e2) (w 0x154332846d11a6 0xe0c625800904a2 0x22f44ef4047801e 0x4402185dd1252))) (q (q (w 0x10e1ec812d0012 0x237c02180410fd1 0x1034007838311c6 0x1060158047118e) (w 0x231c0208b1f1151 0x306c2038b428083 0xc2451f834d009a 0x3c30d851b13fa)) (q (w 0x3403540439746 0x1ffc2d7833303a2 0x1dc3ab400d8a36 0x16b427581d902fe) (w 0x312c0048251001a 0x2e8c28d800f0706 0x432006c043180e 0x29ec017874b0062)))) (q (q (q (w 0x301c006840d03e2 0x146c30d880d0502 0x2412880470082 0x3600783831896) (w 0x228c1ec8c6f0ced 0x1e141708075188e 0x22fc45a8c4b0ffe 0x944140851b0706)) (q (w 0xac096861b0012 0x2ba445b880d0b36 0x1400688b9001e 0x2ba445b880d04b6) (w 0x1400688b51172 0x3c12d4005801e 0x17b415c86d8801b 0x9c0a5898f13ba))) (q (q (w 0x106c12182f1058a 0x1d2c015859b017a 0x1ffc03a8785188e 0x146c002880d001a) (w 0x24128828114f6 0xbe00783830c36 0x2ac36c80730901 0x52c04d898513ba)) (q (w 0x2cfc2c6864b0c82 0x1d2c20a802f0f7a 0x1ffc3c28075188e 0x141c18a7b001a) (w 0xac406859b0a36 0x2412886170502 0x2942017c00f0c36 0x1b640fd89151672)))))) (q (q (q (q (w 0x52c02689dd0b5e 0x61401580050706 0x2412882811746 0x13aa018c00f0c36) (w 0x1060ba8b3903f6 0x262435280530039 0x1b9c376822d091e 0x1045268a35057e)) (q (w 0xa840188b3f05e2 0x4b46058a33151e 0x61401788c9119a 0x166c01582810c26) (w 0x428d861b101a 0x3c1c182510486 0x140048611017a 0x1a9437f803a803b))) (q (q (w 0x1b844c4802f9252 0x14401180390db2 0x231c4648005017a 0x3c1c18009003a) (w 0x222c01440238056 0x2bfc17e8a2b0cfa 0xc63098a330002 0x1b6426585ed17ed)) (q (w 0x55c3eb8371131e 0x267200cc2430032 0x19f44458029091e 0x22ac01880191456) (w 0x184405e80011152 0xa609686131466 0x3c018c38301cd 0x14011801d0836)))) (q (q (q (w 0xe401488ae8073 0x312c004802b00ae 0x74002800f0706 0x14cc004401d8046) (w 0x1f2a014c00f0047 0xdc42a586d90996 0x52c0b381a313ba 0x344ea40398a36)) (q (w 0xe40138193065a 0x201c4d383831896 0xac00887e708da 0x7400480050c22) (w 0xa430d80550cca 0x7c51b400d801e 0x11f437387a71086 0x6403780611196))) (q (w 0x302c00688d305ee 0x11b446a88d9114e 0x18c401580550cca 0x2f400783831896) (w 0x7400480050c22 0x1b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,26911195140),(2,2072660),(4,52),(5,119860593524869),(6,2072776),(7,2072793),(8,7785062429),(10,119860593524883),(11,702641815212294172),(12,35893517005388473527405059074817163269),(14,2072673),(15,30528513220557129233317892),(16,948297132631016200125018423336),(17,1769640),(18,14563311688),(19,15369609380),(21,126),(23,8702183810912280476813682385788948),(24,9335079440773759533257),(25,3726512548007117119520),(26,314467298934514587410553372692),(27,1024123),(30,3726571094802541314053),(31,5679389159041817391336881666990112),(32,72543887582612516491296807),(34,9298185951522868682849),(39,539028372847375217223801330048162721005600),(41,172882219891452806934432670784826252820500),(44,1008926727618584776),(45,277316100032297702698772463620),(51,1017932276532019335),(54,138553028739144),(55,3252228),(60,28226666638434625883369909294384473014525151846444),(61,544759511712689135321053634673),(64,9297731039029283430441),(67,9298185957020426567772),(69,131402243891334),(76,7969952822025367298181),(80,68308994844235001867239474),(104,4605269959903074647624126627099505832166277164),(110,18925707291),(126,116560313417749),(134,120960709206212),(138,326710787575681653607331578349308536193137),(139,132506319184041),(156,76170739359911336523595868),(166,314468810091757573902090805289),(167,1026938377012322345),(173,124259243729031),(187,16913277052),(220,132499540189225),(236,102266259734690),(240,14020966716627682754605),(245,4612194980716322824245),(246,563013731270230048),(247,567042734651289897722386210948),(248,1017932277471658191),(249,5213171072696230845487642232430761),(251,8154433775210881163462),(290,8338856175002692501651),(323,118761685926089),(327,8449626711988192723080),(328,8449599696438547423365),(351,38387453470838591924379686),(369,125908511432872),(372,887298196832829572),(373,896305396087570564),(374,950348591616016516),(380,3911115114327367557189),(383,138553499254897),(384,871608923411475773052359835680),(387,16912449632),(390,125907571646597),(394,954875284611965060),(397,1026937276964839556),(404,986407079945412756),(422,1031434828002959497),(423,154489907527790),(449,16980517080),(453,1031386443584970793),(454,1157563658740277472),(465,15369609357),(470,118761685926023),(475,34156213174242234534854688),(493,124809067028681),(496,1017932277001822343),(500,9298239993615932465205),(504,7969916788280210366600),(507,77682782145739294280253604),(508,51346624230806019401343426787118317621),(512,14899929301),(513,138554573168781),(515,118210990473352),(526,4686036008454570082336),(527,8302007727800288780421),(530,1531274456545656852),(548,66498890031621679220834417),(556,1031448024424554697),(566,141304224464992),(574,522450545680973844),(630,77682376213771486198308999),(642,12416516149),(655,120960709206164),(692,12544240880419607224340),(700,14020088513050675290157),(727,131957436039342),(743,77682376308355324911845512),(744,7969952822025702842501),(798,940872213290279993158461399100),(823,175930249846837),(827,4685968444013859700768),(840,3911115110478942584836),(844,68916741666351189388239046),(848,14295834808),(850,3514649),(855,3514653),(865,14430150840),(881,3547445),(901,15973761121),(918,954843394345042004),(919,1134987379439861884),(925,4279914870218672078880),(933,131951194325124),(939,117657543164036),(963,138548934582325),(964,118211258949768),(977,3137845),(984,10604380193),(986,72239811764105944402854024),(990,15839568068),(1030,15973785697),(1042,15368839265),(1057,1720545490481061935),(1089,4612100396326377136148),(1096,102266997989525),(1097,118761685950665),(1125,15385039467770274086965),(1153,210015244755038),(1161,169330495422517),(1162,3383607),(1164,3416445),(1172,3383679),(1176,1387177408264028189),(1191,124259243991206),(1192,3514721),(1200,3137857),(1212,123709958054101),(1218,137454323122354),(1220,3416373),(1224,7969952817077363474565),(1231,3514709),(1245,703187724824897537175839735820),(1249,990910679573217413),(1250,4612235510911798231069),(1254,4279914870218672046100),(1257,1017935026518900883),(1258,15973785798),(1262,169330495365156),(1263,210015244730462),(1264,1013428677843869843),(1268,14430052536),(1272,210015244730478),(1283,3449161),(1289,153936526999569),(1300,132506319446217),(1303,16980385993),(1305,4686004472810677379104),(1325,130857253396681),(1327,118761685926095),(1335,972894631594926228),(1341,125908511170695),(1346,16175079640),(1351,382838957232504864),(1354,17181630677),(1357,572024230267813917),(1360,4612235521360849764384),(1361,572025878662783014),(1372,16175079639),(1373,132506520756425),(1374,72543961865071093278646470),(1378,68725651447861),(1379,68725986992181),(1380,124259915194503),(1381,1085493419445690537),(1400,15973761159),(1408,238052790648870),(1419,124809201172684),(1421,5213203261555472789928331915329672),(1428,562979093835186208),(1430,990910679572783251),(1439,15369535652),(1445,990909030104375492),(1446,39881687934005673171805183348067860612),(1456,68916741670855888258367620),(1470,1135026966690889852),(1477,981897982155915292),(1481,115464222261428491102158895),(1483,131956764688550),(1495,8389042205),(1503,623994323798635252136325742724),(1505,8892348559309915103394),(1507,4686036006802081357844),(1523,132505044328614),(1535,8707894651365021622478),(1538,65289410579971019784634500),(1539,125908376952965),(1541,522479682739085332),(1542,1031444175731146949),(1551,1076482371162357927),(1571,8449626696043126374533),(1572,1622179),(1573,1966243),(1576,15839568035),(1589,132506520838351),(1590,1387177408733814804),(1597,65289669010057027776749735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1556974 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x14236841b0061 0x3400e800f0c2e 0xa3c08a83588053 0x146c1a6830d14b6) (w 0x236414083270052 0x185c517861b08da 0x1420d801d001a 0x24128800f0706)) (q (w 0xb8c0f98a5a800b 0x3630b861b064e 0x185c007c0050cd5 0x185c2e787bc803b) (w 0x241288281069a 0x172c4ea40298c36 0x93412240318692 0x4c01dcbc30073))) (q (q (w 0xa401883e10eae 0x28a4140830d1596 0x185c006801d1576 0x24128851b0c36) (w 0x7602281388027 0x14194843b0906 0x2ebc3f340298056 0x31402283070063)) (q (w 0x1400483270052 0xa601584170026 0x15340d385cb06b5 0x94414080290a92) (w 0xa630d86170012 0x3a021c0c50651 0x185c009831b0052 0x274a003c015000e)))) (q (q (q (w 0x186c5a5843d1122 0x2b1c45a400f882e 0x2400288cf0053 0x253c0d38406808f) (w 0x11e02388c48093 0x2412882810092 0x5401c8007001e 0x172c34c40078c36)) (q (w 0xc9c023400f8a92 0x4c002866b001e 0x172c335400f8c2e 0x1c2c0434049800a) (w 0x2d2c04c84830092 0x2c185835d081e 0xc9c195875700c6 0x1c30b8013000a))) (q (q (w 0x186c00482510502 0x2644602400b801e 0x31242a6817f034e 0x1c140800f0016) (w 0x1e30d800904a2 0x185c0038a290cd5 0xa44624007800a 0x3e14380468017)) (q (w 0x19aa014c0070bfe 0x14195828109da 0x2412886170c36 0x120c257801c8093) (w 0x114018401d800a 0x10e44e182e90086 0xac0028009003a 0x17fc0a48b170092))))) (q (q (q (q (w 0x4c003802907b6 0x2f9c1f28c7a803b 0x94414088cd0646 0x1c1ed861b0012) (w 0x233c00282ff003a 0x1e002800707b6 0xc9c00ec0450055 0xa65a581f70982)) (q (w 0x1e240d383db129d 0x14003861b119e 0xa044f488ce8063 0x1400482510062) (w 0x253c0d387888063 0x29bc062801c8087 0x1403187570822 0x11c18280670026))) (q (q (w 0x76003861b0086 0x741ae83ef0cd5 0x140218047060a 0x7630b861b000e) (w 0x4c00283050051 0x742ff800f000e 0x4e03283f0801f 0x186a00ec00f1189)) (q (w 0x76003801d0086 0x4a40f6402987b6 0x4c5a587c50906 0xaac0148047060a) (w 0x1c007801d0bfe 0x8c00480310c16 0x244c33483f8800f 0xaac30588b5119a)))) (q (q (q (w 0x1400381770012 0x2f1c015400f8056 0xaac00788b5017a 0x1400381770012) (w 0x153c5a685ae801f 0x5fc02e837508b2 0x107c224807b0656 0x2a1412887e5096e)) (q (w 0x1c0bb860b0022 0xa044668009000a 0x94400786a1150a 0x2af2007c009000e) (w 0x1c0068893150a 0x18f2003c00f064e 0x1194005400d892a 0x1c036845d08c6))) (q (q (w 0x1e0048335000a 0xc35580dd1389 0x3644dd80f30036 0x126437086a50d5e) (w 0x90c00089310566 0xe0918009016a 0x141838baf0011 0x2a6c41288e48017)) (q (w 0x1e1c00885dd0c1e 0x3bc00580030056 0x2ffa001c0050012 0x29ec39785c703de) (w 0x146c603880d18d6 0xa0430b8005108a 0x115c30d800904a2 0x115c52f85d08017)))))) (q (q (q (q (q (w 0xeb4397400f881a 0x140038b61018a 0x46007840d08ae 0x4430b800b0cd5) (w 0x2e272800508ae 0x19aa008c5050011 0xd3c01f4013822e 0xdf44c2861d0056)) (q (w 0x166c28d8039049a 0x2efa00dc12d101a 0x7645658161004e 0x56c39780130036) (w 0x211427281f10022 0x230447680071162 0x186c30b851b000a 0xbb453d80108027))) (q (q (w 0x144228013082a 0x59c1fb40118c36 0x203430b80110046 0x4600284e50a36) (w 0x123c15082a7009d 0x1bc01a8a8f1466 0xf405e80010c26 0x4e0158243025a)) (q (w 0x1400388b111da 0x6e00288e50012 0x23b4008801311c9 0x1446080071162) (w 0x6c46040118012 0xba009c00b000a 0x1b643708989122a 0x137460f8c468037)))) (q (q (q (w 0xc545be85c900b2 0x52c59f80270a72 0x534430801b13ba 0x42d3802b1022) (w 0x1c45888ed09ca 0x2400288c1017a 0x46406851b0022 0x14c17c848f057d)) (q (w 0x19dc15084cf0082 0x184c6058a33151e 0x184405e82430056 0xe2c1ec812d0012) (w 0x20342cd801111ea 0x2c46080130a36 0x1445888ed0fe2 0x2b1c004400b800e))) (q (q (w 0x130400a40118016 0x1132009c1ef165a 0x4e206801305d6 0x5662585c718a1) (w 0x2e2c5ff839f0219 0x4c00b81ef181a 0x301c54a81f1002a 0x29ec28d8457081a)) (q (w 0x14e40a5873a8027 0x24121838d002b 0xaa00bc0050a36 0x14e42b5801b883a) (w 0xaac096860b02ce 0xea00ec51b0012 0x146c6358acb0b06 0x27c098808a8047))))) (q (q (q (q (w 0x8b40d687c1014a 0xedc0138395042e 0x22fc5df840307b2 0x4b4002856b0046) (w 0x20a4406859b0a36 0x29ec39680071146 0x7400b8619002a 0x139412180130fc6)) (q (w 0xaac09680110c16 0x203428d800b0012 0xe2c0dc83e88027 0x186c361802510a6) (w 0x2412880130502 0xc008800b000a 0x121c18086908027 0x2a8400686390a4a))) (q (q (w 0xf445d8001006e 0xaac59480071146 0x24643058243025a 0x25443808a070dfe) (w 0x36004866f0e0a 0x2ca400685230035 0xaac096860b0486 0x7b2006c8b90012)) (q (w 0x2734058851f0906 0x4b41558013001a 0x2c30582430022 0x1f4a005c0090006) (w 0x27c2006c97909b2 0x126c5c9857901a2 0x184c30f80119206 0x267c3d0802b084a)))) (q (q (q (w 0x1b8437186ff0f4e 0xbdc48988cb0db2 0x343f180fd03d6 0x1f843f587e90556) (w 0x1c12182510002 0x16a009c0090c16 0x210c2bc8019003e 0x245449487a105ee)) (q (w 0x4a445788e30102 0x11f45e386d90dc6 0x90c05e8913151e 0xaac625861f0c16) (w 0x2f1c0698aa0802b 0x22e445f856d002f 0x187c55c82ab002a 0x14183860b000e))) (q (q (w 0x56015845b0012 0xac40782ab178d 0x2a1428f84d90162 0x4c00a84b712f2) (w 0x14183800908b6 0x7ac54a88b68027 0xc1c00488d90cd6 0x5600388a7000a)) (q (w 0x2c44ef87a318d9 0x3c2008b610996 0xaac0038457081a 0x4200cc61f0012) (w 0x220c37f87a70f42 0x244c46586d90dc6 0x16c400c88b7017a 0xac309861f002a))))))) (q (q (q (q (q (w 0x229c30582430002 0xaac46988d5000e 0x1f9c00283070012 0x1e840f040118026) (w 0x262437180790dfe 0x4489849b0916 0x187c30982ab0c16 0xa0453d82e88027)) (q (w 0x3c361810d165a 0x120c00988b708ae 0x1f9c155802b0142 0x90c128883111aa) (w 0x2400283070c16 0x3e008851b0a3a 0x346038b2d0e95 0x2842418ac9150a))) (q (q (w 0xac28d860b0556 0x3622d80090486 0x152c08f87b50f61 0x68c0d68b29172e) (w 0xe8c4f0814b0352 0x90c5df874b004e 0x2a1400380050012 0x116c30d851b1592)) (q (w 0x5d458087a0802b 0xb42b58b1b0c6e 0x59c59f80270a72 0x90c155800d002a) (w 0x146c004860b000a 0xac30f845b0c2e 0x3c22d861b0502 0x94400583070022)))) (q (q (q (w 0x2e00180050012 0x232456280130055 0x14740048005119e 0xaa006c00b116a) (w 0xffc2ec859b0cb6 0x17a42f686690476 0x7ac2b48855119a 0x1f0c00688c7029e)) (q (w 0x24a4352899f1426 0x2f448986d90dc2 0xaac00388a5116a 0x1400588cf0012) (w 0xac30f8016800f 0x24155860b0ada 0x1c2308a85119a 0x360058005119e))) (q (q (w 0x187c2cd80210cb5 0xac57881850c26 0xa4430d87570502 0x2cb400688c70a36) (w 0xaac00384b708c2 0x1f9412182510002 0x2c467860b0006 0x19ba000c009000a)) (q (w 0xe30f89f112c2 0x2314406859b0056 0x1400588cf0002 0x80401940078012) (w 0x4b415580031546 0x1446780090056 0x1c4638001118a 0x16))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h27 h28 h31 h32 h44 h64 h115 h116 h122 h124 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1556974 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3969 u15 15),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1142 21),Z2058,(R u121 Z2943 121)⟩,⟨⟨Z331,Z4081,Z331,Z331⟩,(R (R (R Z1441 u76 76) u91 91) u96 96),Z2325,Z3331⟩,⟨Z718,Z1734,Z2473,Z3616⟩,⟨(R u115 Z981 115),(R u37 Z1907 37),Z2790,Z3831⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1193 32),Z2137,(R u57 Z3111 57)⟩,⟨⟨Z403,(R Z4102 u127 127),Z403,Z403⟩,(R u32 Z1501 32),Z2349,Z3434⟩,⟨(R u32 (R u12 Z789 12) 32),Z1796,Z2553,Z3658⟩,⟨Z1016,(R u101 Z1940 101),Z2826,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,(R Z2169 u122 122),Z3186⟩,⟨⟨(R Z484 u9 9),Z4122,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1544,Z2373,Z3510⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1840 u44 44),(R u115 Z2632 115),Z3713⟩,⟨(R u21 Z1052 21),(R u101 Z1998 101),(R Z2883 u64 64),Z3907⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,Z1317,(R u124 Z2261 124),(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z647,Z4143,Z647,Z647⟩,(R u37 (R u1 Z1666 1) 37),(R Z2429 u127 127),Z3569⟩,⟨Z922,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z3778⟩,⟨(R u21 Z1080 21),Z2035,(R u57 Z2917 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3973 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),Z2064,(R u57 Z2952 57)⟩,⟨⟨(R Z349 u69 69),Z4085,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1470 u31 31),Z2333,Z3337⟩,⟨Z722,Z1752,Z2480,Z3620⟩,⟨Z992,(R u37 Z1911 37),Z2794,Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3996,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1200 32),(R Z2141 u44 44),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z440 65),Z4106,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1512 32),Z2358,Z3445⟩,⟨(R u32 (R u12 Z794 12) 32),Z1800,Z2563,Z3665⟩,⟨Z1026,(R u37 Z1959 37),(R u115 Z2839 115),Z3883⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4016 u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,(R u121 Z1268 121),(R Z2217 u123 123),Z3193⟩,⟨⟨Z502,(R Z4127 u43 43),Z502,Z502⟩,(R Z1548 u96 96),Z2379,Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),Z1845,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3752⟩,⟨(R u85 Z1060 85),Z2011,Z2889,Z3912⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4038,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1326,(R u37 Z2278 37),(R u124 Z3307 124)⟩,⟨⟨Z657,Z4154,Z657,Z657⟩,(R u101 (R u65 Z1692 65) 101),Z2439,Z3575⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z3810⟩,⟨(R u85 Z1103 85),Z2046,(R u57 Z2921 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3979 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R u57 Z2956 57)⟩,⟨⟨Z384,Z4091,Z384,Z384⟩,(R u85 Z1482 85),Z2341,Z3351⟩,⟨Z764,Z1757,Z2485,Z3644⟩,⟨Z999,(R u101 Z1932 101),Z2799,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1214,Z2152,Z3158⟩,⟨⟨Z459,Z4112,Z459,Z459⟩,(R u32 Z1516 32),Z2365,Z3488⟩,⟨Z805,(R u115 Z1811 115),Z2567,Z3672⟩,⟨(R Z1038 u116 116),(R u37 Z1970 37),Z2859,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4022,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1288,(R (R Z2222 u75 75) u123 123),(R Z3206 u122 122)⟩,⟨⟨(R Z508 u76 76),(R (R Z4132 u43 43) u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z2404 u15 15) u43 43),Z3524⟩,⟨Z898,Z1855,(R (R u115 Z2646 115) u123 123),Z3760⟩,⟨(R u85 Z1066 85),Z2022,Z2900,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4042,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1337 u122 122),(R u101 Z2307 101),Z3319⟩,⟨⟨Z690,(R Z4160 u127 127),Z690,Z690⟩,Z1712,(R (R Z2460 u44 44) u64 64),Z3589⟩,⟨Z932,(R u101 Z1892 101),Z2766,Z3823⟩,⟨(R u85 Z1108 85),Z2050,(R u57 Z2926 57),Z3959⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,(R u32 Z1187 32),Z2112,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z392,Z4096,Z392,Z392⟩,(R u85 Z1490 85),Z2345,Z3417⟩,⟨Z774,Z1762,(R Z2511 u51 51),Z3652⟩,⟨(R Z1011 u28 28),(R u101 Z1936 101),Z2804,Z3875⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,Z1224,(R Z2164 u122 122),(R Z3181 u64 64)⟩,⟨⟨(R u12 Z473 12),Z4116,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1532,Z2369,Z3505⟩,⟨(R (R Z829 u76 76) u96 96),Z1831,(R (R Z2589 u116 116) u122 122),Z3707⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),Z2869,Z3901⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,(R Z1311 u28 28),Z2254,(R Z3232 u64 64)⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4137,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2415,Z3563⟩,⟨Z904,(R Z1868 u116 116),Z2666,Z3764⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2028,(R Z2910 u116 116),Z3943⟩⟩,⟨⟨⟨Z288,Z4048,Z288,Z288⟩,(R u27 (R u11 Z1355 11) 27),(R u101 Z2316 101),Z3323⟩,⟨⟨Z707,(R Z4167 u127 127),Z707,Z707⟩,Z1727,Z2468,Z3603⟩,⟨(R (R Z959 u3 3) u51 51),(R u101 Z1898 101),Z2771,Z3827⟩,⟨Z1128,Z2054,(R u121 Z2939 121),(R Z3963 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R Z3970 u15 15),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u85 Z1156 85),Z2059,(R u121 Z2944 121)⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,Z1447,Z2329,Z3333⟩,⟨Z719,Z1735,Z2474,Z3617⟩,⟨(R Z983 u91 91),(R u37 Z1908 37),Z2791,Z3832⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3993,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1196 32),(R Z2138 u44 44),(R u57 Z3112 57)⟩,⟨⟨Z404,Z4103,Z404,Z404⟩,(R u32 Z1503 32),Z2353,Z3436⟩,⟨(R u12 Z790 12),(R u115 Z1797 115),Z2554,Z3660⟩,⟨Z1017,(R u101 Z1941 101),(R Z2829 u51 51),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2198,Z3187⟩,⟨⟨Z491,(R Z4123 u127 127),Z491,Z491⟩,Z1545,Z2374,Z3512⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1842 u44 44),(R u115 Z2633 115),Z3715⟩,⟨(R u21 Z1053 21),(R u101 Z1999 101),(R Z2884 u64 64),(R Z3908 u43 43)⟩⟩,⟨⟨⟨Z183,(R Z4033 u127 127),Z183,Z183⟩,Z1319,(R u124 Z2263 124),(R u124 Z3301 124)⟩,⟨⟨Z648,Z4144,Z648,Z648⟩,(R u37 (R u1 Z1672 1) 37),(R Z2432 u127 127),Z3570⟩,⟨Z923,(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101),Z3780⟩,⟨(R u21 Z1081 21),Z2042,(R u57 Z2918 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3975 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),(R u57 Z2070 57),(R u57 Z2953 57)⟩,⟨⟨(R Z352 u69 69),Z4086,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1475 85),Z2335,Z3338⟩,⟨Z723,Z1753,Z2481,Z3632⟩,⟨Z993,(R u37 Z1912 37),Z2795,Z3841⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3997 u43 43),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1201,(R Z2143 u44 44),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1513 32),Z2359,Z3446⟩,⟨(R u12 Z795 12),(R u115 Z1801 115),Z2564,Z3666⟩,⟨Z1027,(R u37 Z1960 37),Z2842,Z3885⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4017,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u121 Z1271 121),(R (R Z2219 u75 75) u123 123),Z3198⟩,⟨⟨Z503,(R Z4128 u43 43),Z503,Z503⟩,(R Z1550 u96 96),Z2382,Z3519⟩,⟨Z883,Z1846,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3756⟩,⟨(R u85 Z1062 85),Z2016,Z2893,Z3913⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4039,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1328,(R u37 Z2291 37),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R Z669 u69 69),Z4155,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2456 u44 44) u64 64),Z3577⟩,⟨Z929,(R u101 Z1889 101),Z2753,Z3816⟩,⟨(R u85 Z1104 85),Z2047,(R u57 Z2923 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3980 u15 15) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,(R u85 Z1484 85),Z2342,Z3373⟩,⟨(R Z771 u75 75),Z1758,Z2486,Z3645⟩,⟨Z1001,(R u101 Z1933 101),Z2800,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4001,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1215,Z2154,Z3178⟩,⟨⟨(R u12 Z470 12),(R Z4113 u127 127),(R u12 Z470 12),(R u12 Z470 12)⟩,Z1519,Z2366,Z3495⟩,⟨Z807,Z1813,Z2577,Z3689⟩,⟨(R Z1039 u116 116),(R u37 Z1972 37),Z2860,Z3898⟩⟩,⟨⟨⟨Z160,Z4023,Z160,Z160⟩,Z1305,Z2250,(R Z3207 u122 122)⟩,⟨⟨(R u12 (R u11 Z566 11) 12),Z4133,(R u12 (R u11 Z566 11) 12),(R u12 (R u11 Z566 11) 12)⟩,(R u32 Z1620 32),Z2409,Z3525⟩,⟨Z899,Z1859,Z2659,Z3761⟩,⟨(R u85 Z1068 85),Z2023,(R Z2906 u116 116),(R Z3940 u15 15)⟩⟩,⟨⟨⟨Z284,Z4044,Z284,Z284⟩,(R Z1338 u122 122),(R u101 Z2310 101),Z3320⟩,⟨⟨Z694,(R Z4161 u127 127),Z694,Z694⟩,Z1723,(R (R Z2461 u44 44) u64 64),Z3596⟩,⟨Z934,(R u101 Z1894 101),Z2767,Z3824⟩,⟨(R u85 Z1109 85),Z2051,(R u57 Z2927 57),(R Z3960 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3984,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1189,Z2117,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,(R u85 Z1493 85),Z2346,Z3418⟩,⟨(R Z775 u75 75),Z1763,(R u121 (R u115 Z2516 115) 121),Z3653⟩,⟨(R Z1013 u28 28),(R u101 Z1937 101),Z2806,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,(R Z2166 u122 122),(R Z3182 u64 64)⟩,⟨⟨(R u12 Z474 12),Z4118,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1533,Z2370,Z3506⟩,⟨(R u21 (R u1 Z836 1) 21),Z1834,(R (R Z2591 u116 116) u122 122),Z3708⟩,⟨(R u21 Z1045 21),(R u101 Z1995 101),(R Z2880 u64 64),Z3904⟩⟩,⟨⟨⟨Z174,Z4028,Z174,Z174⟩,(R Z1312 u28 28),(R u124 Z2255 124),(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u15 15),Z4139,(R (R (R Z640 u5 5) u9 9) u15 15),(R (R (R Z640 u5 5) u9 9) u15 15)⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2417,Z3564⟩,⟨Z906,(R Z1869 u116 116),(R u37 (R u21 Z2710 21) 37),Z3774⟩,⟨(R u21 Z1077 21),Z2029,(R Z2911 u116 116),Z3944⟩⟩,⟨⟨⟨Z289,(R Z4049 u127 127),Z289,Z289⟩,(R u27 (R u11 Z1361 11) 27),(R u101 Z2317 101),Z3325⟩,⟨Z712,Z1728,Z2469,Z3613⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),Z2776,Z3828⟩,⟨Z1129,Z2055,(R u121 Z2940 121),(R Z3964 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3971 u15 15) u43 43),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1157 85),Z2060,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z335,(R Z4083 u43 43),Z335,Z335⟩,(R u21 Z1452 21),Z2330,Z3334⟩,⟨Z720,Z1749,Z2475,Z3618⟩,⟨Z989,(R u37 Z1909 37),Z2792,Z3833⟩⟩,⟨⟨⟨Z61,Z3994,Z61,Z61⟩,(R u32 Z1197 32),(R Z2139 u44 44),(R u57 Z3117 57)⟩,⟨⟨Z405,(R Z4104 u43 43),Z405,Z405⟩,(R u32 Z1504 32),Z2354,Z3437⟩,⟨(R u32 Z791 32),Z1798,Z2560,Z3661⟩,⟨Z1020,Z1957,(R Z2832 u51 51),Z3881⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4014,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u57 Z1242 57),Z2201,Z3188⟩,⟨⟨Z492,(R Z4124 u43 43),Z492,Z492⟩,Z1546,Z2375,Z3514⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1843 u44 44),(R u115 Z2636 115),Z3742⟩,⟨(R u21 Z1057 21),(R u101 Z2000 101),(R Z2885 u64 64),Z3909⟩⟩,⟨⟨⟨Z186,Z4036,Z186,Z186⟩,Z1322,(R u124 Z2266 124),(R u124 Z3302 124)⟩,⟨⟨Z651,Z4146,Z651,Z651⟩,(R u37 (R u1 Z1677 1) 37),Z2435,Z3572⟩,⟨Z924,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101),Z3782⟩,⟨(R u21 Z1083 21),Z2043,(R u57 Z2919 57),(R Z3951 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3976 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R u57 Z2954 57)⟩,⟨⟨Z353,Z4087,Z353,Z353⟩,(R u85 Z1478 85),Z2339,Z3339⟩,⟨Z754,Z1754,Z2483,Z3635⟩,⟨Z995,(R u37 Z1913 37),Z2796,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1202 32),Z2145,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1514 32),Z2361,Z3449⟩,⟨(R u32 (R u12 Z796 12) 32),(R u115 Z1808 115),Z2565,Z3668⟩,⟨Z1029,(R u37 Z1961 37),(R u115 Z2851 115),Z3886⟩⟩,⟨⟨⟨Z157,Z4020,Z157,Z157⟩,(R u121 Z1280 121),(R (R Z2220 u75 75) u123 123),Z3199⟩,⟨⟨Z504,(R Z4129 u43 43),Z504,Z504⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2385,Z3521⟩,⟨Z894,Z1848,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3758⟩,⟨(R u85 Z1064 85),Z2017,Z2894,Z3914⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z4040 u43 43),(R Z192 u76 76),(R Z192 u76 76)⟩,Z1331,(R u37 Z2296 37),Z3317⟩,⟨⟨(R Z670 u69 69),Z4158,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2457 u44 44),Z3578⟩,⟨Z930,(R u101 Z1890 101),Z2764,Z3817⟩,⟨(R u85 Z1106 85),Z2048,(R u57 Z2924 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3981,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,(R u121 Z2106 121),(R u124 Z3097 124)⟩,⟨⟨Z387,Z4093,Z387,Z387⟩,(R u85 Z1487 85),Z2343,Z3378⟩,⟨(R Z772 u75 75),Z1760,Z2487,Z3649⟩,⟨Z1008,(R u101 Z1934 101),Z2802,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1218,Z2158,(R Z3179 u64 64)⟩,⟨⟨(R u12 Z471 12),(R Z4114 u43 43),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1520,Z2367,Z3500⟩,⟨Z812,Z1818,Z2586,Z3690⟩,⟨(R Z1040 u116 116),(R u101 Z1985 101),Z2863,Z3899⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4024 u43 43),(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1309 u28 28),Z2251,(R Z3209 u122 122)⟩,⟨⟨(R u12 (R u11 Z567 11) 12),Z4135,(R u12 (R u11 Z567 11) 12),(R u12 (R u11 Z567 11) 12)⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2412,Z3545⟩,⟨Z901,(R Z1865 u116 116),Z2660,Z3762⟩,⟨(R u85 Z1069 85),Z2024,(R Z2907 u116 116),Z3941⟩⟩,⟨⟨⟨Z286,Z4045,Z286,Z286⟩,(R Z1339 u122 122),(R u101 Z2311 101),Z3321⟩,⟨⟨Z697,Z4163,Z697,Z697⟩,Z1724,Z2464,Z3598⟩,⟨Z936,(R u101 Z1895 101),Z2768,Z3825⟩,⟨(R u85 Z1111 85),Z2052,(R u57 Z2928 57),(R Z3961 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1190 32),Z2135,Z3105⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,Z1496,Z2347,Z3432⟩,⟨(R Z776 u75 75),Z1765,Z2541,Z3654⟩,⟨(R Z1014 u28 28),(R u101 Z1938 101),Z2814,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1233 u96 96),(R Z2167 u122 122),Z3183⟩,⟨⟨(R u12 Z475 12),Z4119,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1536,Z2371,Z3508⟩,⟨(R u21 (R u1 Z842 1) 21),Z1837,(R Z2592 u122 122),Z3710⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),(R Z2881 u64 64),Z3905⟩⟩,⟨⟨⟨Z177,Z4029,Z177,Z177⟩,Z1315,(R u124 Z2257 124),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),(R Z4140 u127 127),(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2421,Z3566⟩,⟨Z908,(R Z1870 u116 116),(R u37 (R u21 Z2716 21) 37),Z3775⟩,⟨(R u21 Z1078 21),Z2030,(R u57 Z2915 57),Z3947⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4079,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R u27 Z1363 27) u28 28) u31 31),(R u101 Z2320 101),Z3327⟩,⟨Z715,Z1729,Z2471,Z3614⟩,⟨(R u115 Z969 115),Z1905,Z2777,Z3829⟩,⟨(R u21 Z1130 21),Z2056,(R u121 Z2941 121),(R Z3967 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3972 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),Z2061,(R u57 Z2951 57)⟩,⟨⟨Z336,(R Z4084 u43 43),Z336,Z336⟩,(R u21 Z1467 21),Z2332,Z3335⟩,⟨Z721,Z1750,Z2479,Z3619⟩,⟨Z990,(R u37 Z1910 37),Z2793,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3995,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1199 32),(R Z2140 u44 44),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z437 65),Z4105,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1511 32),Z2356,Z3439⟩,⟨(R u32 Z793 32),(R u115 Z1799 115),Z2562,Z3663⟩,⟨Z1023,Z1958,(R u115 Z2838 115),Z3882⟩⟩,⟨⟨⟨Z141,(R Z4015 u127 127),Z141,Z141⟩,(R u57 (R u27 Z1248 27) 57),Z2207,Z3192⟩,⟨⟨Z495,(R Z4125 u43 43),Z495,Z495⟩,(R Z1547 u96 96),Z2377,Z3515⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1844 u44 44),(R u115 Z2639 115),Z3746⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,Z2887,Z3910⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4037,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1325,(R Z2271 u76 76),Z3304⟩,⟨⟨Z656,(R Z4147 u127 127),Z656,Z656⟩,(R u37 (R u1 Z1678 1) 37),Z2437,Z3574⟩,⟨Z925,(R u37 Z1880 37),(R u101 (R u85 Z2745 85) 101),Z3783⟩,⟨(R u21 Z1085 21),Z2045,(R u57 Z2920 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3977 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R u57 Z2955 57)⟩,⟨⟨Z383,Z4088,Z383,Z383⟩,(R u85 Z1481 85),Z2340,Z3341⟩,⟨Z759,Z1755,Z2484,Z3641⟩,⟨Z996,Z1931,Z2797,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1205,Z2148,(R Z3155 u127 127)⟩,⟨⟨(R Z455 u75 75),Z4110,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u32 Z1515 32),Z2362,Z3456⟩,⟨(R u32 Z797 32),(R u115 Z1810 115),Z2566,Z3670⟩,⟨(R Z1037 u116 116),(R u37 Z1969 37),(R Z2856 u127 127),Z3896⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4021,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1282 u91 91),(R (R Z2221 u75 75) u123 123),(R Z3205 u122 122)⟩,⟨⟨Z505,(R Z4131 u43 43),Z505,Z505⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),Z2390,Z3522⟩,⟨Z896,Z1849,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3759⟩,⟨(R u85 Z1065 85),Z2019,Z2899,Z3916⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4041,(R Z193 u76 76),(R Z193 u76 76)⟩,(R Z1336 u122 122),(R u101 Z2304 101),Z3318⟩,⟨⟨Z671,Z4159,Z671,Z671⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨Z931,(R u101 Z1891 101),Z2765,Z3820⟩,⟨(R u85 Z1107 85),Z2049,(R u57 Z2925 57),Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3982,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,(R u121 Z2109 121),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z389,Z4095,Z389,Z389⟩,(R u85 Z1488 85),Z2344,Z3380⟩,⟨(R Z773 u75 75),Z1761,Z2488,Z3651⟩,⟨(R Z1010 u28 28),(R u101 Z1935 101),Z2803,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4005,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,Z2161,(R Z3180 u64 64)⟩,⟨⟨(R u12 Z472 12),Z4115,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1525,Z2368,Z3501⟩,⟨Z818,Z1830,(R (R Z2588 u116 116) u122 122),Z3696⟩,⟨(R Z1041 u116 116),(R u101 Z1986 101),Z2866,Z3900⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4025,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z1310 u28 28),(R u124 Z2252 124),(R Z3210 u122 122)⟩,⟨⟨(R u12 (R u11 Z570 11) 12),Z4136,(R u12 (R u11 Z570 11) 12),(R u12 (R u11 Z570 11) 12)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2413,Z3547⟩,⟨Z903,(R Z1867 u116 116),Z2663,Z3763⟩,⟨(R u85 Z1073 85),Z2025,(R Z2908 u116 116),Z3942⟩⟩,⟨⟨⟨Z287,Z4046,Z287,Z287⟩,(R Z1340 u122 122),(R u101 Z2313 101),Z3322⟩,⟨⟨Z698,(R Z4164 u127 127),Z698,Z698⟩,Z1726,Z2467,Z3602⟩,⟨(R u27 Z941 27),(R u101 Z1896 101),Z2770,Z3826⟩,⟨(R u85 Z1112 85),Z2053,(R u57 Z2929 57),(R Z3962 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1191 32),Z2136,(R u57 Z3106 57)⟩,⟨⟨Z402,(R Z4101 u127 127),Z402,Z402⟩,Z1500,Z2348,Z3433⟩,⟨Z777,(R (R (R Z1791 u3 3) u43 43) u51 51),Z2551,Z3656⟩,⟨(R Z1015 u28 28),(R u101 Z1939 101),Z2815,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1234 u96 96),(R Z2168 u122 122),(R Z3184 u64 64)⟩,⟨⟨Z478,Z4120,Z478,Z478⟩,Z1543,Z2372,Z3509⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1839 u44 44),(R (R Z2593 u116 116) u122 122),Z3712⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),Z2882,Z3906⟩⟩,⟨⟨⟨Z179,Z4030,Z179,Z179⟩,Z1316,Z2260,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z645,Z4142,Z645,Z645⟩,Z1659,Z2426,Z3568⟩,⟨Z920,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3776⟩,⟨(R u21 Z1079 21),Z2031,(R u57 Z2916 57),Z3948⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4080,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u124 Z1435 124),(R u101 Z2322 101),Z3328⟩,⟨Z717,Z1732,Z2472,Z3615⟩,⟨(R u115 Z972 115),(R u37 Z1906 37),Z2778,Z3830⟩,⟨(R u21 Z1133 21),Z2057,(R u121 Z2942 121),(R Z3968 u15 15)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
