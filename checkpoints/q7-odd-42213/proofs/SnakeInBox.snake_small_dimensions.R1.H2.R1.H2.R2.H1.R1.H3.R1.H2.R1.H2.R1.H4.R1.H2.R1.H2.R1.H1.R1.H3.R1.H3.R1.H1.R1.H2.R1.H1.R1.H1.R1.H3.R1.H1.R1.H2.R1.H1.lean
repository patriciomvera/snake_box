import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (lf 40136939708425) (lf 13134568226422340206628)) (node (node (lf 13490004101) (lf 3514795) (lf 13490004101) (lf 13490004101)) (lf 15906218149) (lf 14966972615) (lf 13503584176538449985582)) (node (node (lf 10182836931262867980292) (lf 117657408552976) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 846776247694688404) (lf 103367511432038939215151126) (lf 1693419988264484952)) (node (node (lf 51129505521685) (lf 126455112319016) (lf 51129505521685) (lf 51129505521685)) (lf 12819226783) (lf 139103322218653) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 126455515504774) (lf 15435915366) (lf 126455515504774) (lf 126455515504774)) (lf 647245) (lf 1071984270166999238)) (node (node (lf 112710479093893) (lf 3457383) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 15101206735) (lf 15906513073)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 66526963769431) (lf 16980598971)) (node (node (lf 34636831121435) (lf 136351522422836) (lf 34636831121435) (lf 34636831121435)) (lf 680003) (lf 52232909938719) (lf 3227925))) (node (node (node (lf 1543577607) (lf 3260747) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 16712016103)) (node (node (lf 927837191354318991) (lf 3539315) (lf 927837191354318991) (lf 927837191354318991)) (lf 11879702673) (lf 5704933395) (lf 811059)) (node (node (lf 10134659209) (lf 117658348077086) (lf 10134659209) (lf 10134659209)) (lf 33538661785629) (lf 14832853203) (lf 1139548161054703804)) (node (node (lf 999903581552459918) (lf 1597547) (lf 999903581552459918) (lf 999903581552459918)) (lf 117111747322053) (lf 140202699612319) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (lf 128655344124076) (lf 13758931085) (lf 1925347)) (node (node (lf 3422740499) (lf 3441021) (lf 3422740499) (lf 3422740499)) (lf 417811) (lf 12544182333624451366932) (lf 16980549845)) (node (node (lf 120407194837147) (lf 15033172003) (lf 120407194837147) (lf 120407194837147)) (lf 16980091053) (lf 68725987057693) (lf 140203706269886)) (node (node (lf 29139809902597) (lf 138551887888456) (lf 29139809902597) (lf 29139809902597)) (lf 98531217821735768159698950) (lf 123709958095056) (lf 3260715)))) (node (node (node (node (lf 286739) (lf 3178813) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 126458870415456) (lf 6912548903) (lf 6912548903)) (lf 99135754527523827993837576) (lf 1892455)) (node (node (lf 13490266249) (lf 3228003) (lf 13490266249) (lf 13490266249)) (lf 8707709976289488437388) (lf 14966972559) (lf 17114718415)) (node (node (lf 14295408787) (lf 15771762704) (lf 14295408787) (lf 14295408787)) (lf 9002857884217955877012) (lf 122609976631495) (lf 16712106216)) (node (node (lf 85837127663781805736280076) (lf 138549740404776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 140200551768223) (lf 139103053652125) (lf 3383707))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929636) (lf 139653412798566) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 876623) (lf 1071983720075411622)) (node (node (lf 25840603766799) (lf 3195245) (lf 25840603766799) (lf 25840603766799)) (lf 12819226791) (lf 14027432137) (lf 1071986469257216176)) (node (node (lf 2080563207) (lf 10469859356) (lf 2080563207) (lf 2080563207)) (lf 8254873627) (lf 66526426865737) (lf 8389615709)) (node (node (lf 52231030431767) (lf 13423370312) (lf 52231030431767) (lf 52231030431767)) (lf 1728707) (lf 105785658228184424664121374) (lf 3277083))) (node (node (node (lf 4764917767) (lf 3211601) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 7315529805) (lf 128108608430249)) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686289) (lf 14430150867) (lf 2007267)) (node (node (lf 10067542152) (lf 10604077086) (lf 10067542152) (lf 10067542152)) (lf 11658900734477227884572) (lf 14967070875) (lf 2089087)) (node (node (lf 53328528793617) (lf 16912449603) (lf 53328528793617) (lf 53328528793617)) (lf 918844288368394372) (lf 140202699514015) (lf 3326245))) (node (node (node (lf 40133315338247) (lf 3178845) (lf 40133315338247) (lf 40133315338247)) (lf 7315267629) (lf 5436465223) (lf 68726792429613)) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 121510330671253) (lf 8121147495)) (node (node (lf 102815008776339) (lf 1925155) (lf 102815008776339) (lf 102815008776339)) (lf 139100905971869) (lf 105181121531399715726917660) (lf 8523817057)) (node (node (lf 55528894275589) (lf 14227898452) (lf 55528894275589) (lf 55528894275589)) (lf 127008023060679) (lf 15101313232) (lf 3522863)))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 138553498501216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 128107132035271) (lf 56631493189671)) (node (node (lf 42333143965709) (lf 3391845) (lf 42333143965709) (lf 42333143965709)) (lf 7449485359) (lf 53331750412361) (lf 140203773452463)) (node (node (lf 12147990677) (lf 86871887822876) (lf 12147990677) (lf 12147990677)) (lf 1396149972701069334) (lf 122060220809366) (lf 8389615707)) (node (node (lf 121508719730843) (lf 109963242962996) (lf 121508719730843) (lf 121508719730843)) (lf 12752224432) (lf 1826911) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 16913358972) (lf 92919941079177) (lf 92919941079177)) (lf 1679555) (lf 57731273498665)) (node (node (lf 87420906365063) (lf 3211631) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 15101206729) (lf 1007735)) (node (node (lf 10256777031044682629126) (lf 139648446742556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819325083) (lf 6376104027) (lf 8389501021)) (node (node (lf 86441664369572614550765582) (lf 14362894422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 55530505183301) (lf 123710025162959) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (lf 483363) (lf 7315628109) (lf 136904835670185)) (node (node (lf 7674638247921714299016) (lf 3539321) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450153) (lf 14430134419) (lf 2056403)) (node (node (lf 17044376608787) (lf 139648580960286) (lf 17044376608787) (lf 17044376608787)) (lf 16980091067) (lf 1810525) (lf 8523604031)) (node (node (lf 1297089471455674384) (lf 116561655005256) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 56630151028807) (lf 9371954918370892693662) (lf 3408169))) (node (node (node (lf 40134926016521) (lf 3211615) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 7449731143) (lf 16980484269)) (node (node (lf 1220629) (lf 3211649) (lf 1220629) (lf 1220629)) (lf 1387141674136125476) (lf 1098995421161226388) (lf 8523800663)) (node (node (lf 981886983818403986) (lf 98967321215016) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341791) (lf 139103053766869) (lf 3162371)) (node (node (lf 95119098552453) (lf 136353669906516) (lf 95119098552453) (lf 95119098552453)) (lf 118211393151111) (lf 106993846205060452603936802) (lf 3375413)))) (node (node (node (node (lf 106662426886276) (lf 3350935) (lf 106662426886276) (lf 106662426886276)) (node (lf 127005338427527) (lf 1925220) (lf 127005338427527) (lf 127005338427527)) (lf 936859236700815496) (lf 108203214755541699262988326)) (node (node (lf 95117487743109) (lf 3539301) (lf 95117487743109) (lf 95117487743109)) (lf 4228243471) (lf 12396644407632502292552) (lf 16040927441)) (node (node (lf 14295670933) (lf 10469531676) (lf 14295670933) (lf 14295670933)) (lf 1396180759831953430) (lf 53332287348821) (lf 8255135803)) (node (node (lf 990895282651873420) (lf 12080414772) (lf 990895282651873420) (lf 990895282651873420)) (lf 1540272) (lf 69825498701911) (lf 3358995))) (node (node (node (lf 13221666949) (lf 3490121) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 139654620758136) (lf 128104447385737) (lf 128104447385737)) (lf 1794255) (lf 66527500738633)) (node (node (lf 113810124955783) (lf 3482023) (lf 113810124955783) (lf 113810124955783)) (lf 26941055115281) (lf 8265082710607389065360) (lf 1007715)) (node (node (lf 14429708439) (lf 10603749406) (lf 14429708439) (lf 14429708439)) (lf 1548349) (lf 8255168603) (lf 14020088513050138345532)) (node (node (lf 122608365592727) (lf 1597540) (lf 122608365592727) (lf 122608365592727)) (lf 55531042086981) (lf 123710025097375) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 15906513101) (lf 876643)) (node (node (lf 1204243) (lf 3309947) (lf 1204243) (lf 1204243)) (lf 434227) (lf 51132995624981) (lf 1126034062429536434)) (node (node (lf 10404369013426501156891) (lf 1597475) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12685058221) (lf 51133398294557) (lf 140203773386943)) (node (node (lf 811043) (lf 126457259802696) (lf 811043) (lf 811043)) (lf 56630687948871) (lf 6510338137) (lf 3522857))) (node (node (node (lf 13490004103) (lf 3375457) (lf 13490004103) (lf 13490004103)) (lf 11879686285) (lf 14027448519) (lf 1957999)) (node (node (lf 29139004465157) (lf 98965710602256) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 48934106488855) (lf 974935)) (node (node (lf 51129237069845) (lf 116559507521576) (lf 51129237069845) (lf 51129237069845)) (lf 8523341855) (lf 139103322218709) (lf 3252619)) (node (node (lf 98967590600869) (lf 14362116182) (lf 98967590600869) (lf 98967590600869)) (lf 8486466157489704943750) (lf 55531981545509) (lf 3506485))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 3154452519) (lf 138552827412566) (lf 3154452519) (lf 3154452519)) (lf 99135754527527676485877828) (lf 13134550210374361710628)) (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 16040714439) (lf 17114718439)) (node (node (lf 10182981046450943836164) (lf 123154966773776) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1098981675319574692) (lf 103367511405016791359471638) (lf 16712106216)) (node (node (lf 33537050976269) (lf 11275165736) (lf 33537050976269) (lf 33537050976269)) (lf 17114325167) (lf 139103053717709) (lf 3416479))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 15772467302) (lf 1384489) (lf 1384489)) (lf 745549) (lf 1071984270166999206)) (node (node (lf 918828891648401540) (lf 3506535) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 123709085573265) (lf 15638077617)) (node (node (lf 2080563219) (lf 123155772080156) (lf 2080563219) (lf 2080563219)) (lf 8254890043) (lf 66526426882121) (lf 17114816731)) (node (node (lf 34636831121431) (lf 138550545711156) (lf 34636831121431) (lf 34636831121431)) (lf 811075) (lf 69825364418639) (lf 3277077))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (lf 1044928033423917192) (lf 1679437) (lf 15638257865)) (node (node (lf 927837191354310790) (lf 3252619) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450159) (lf 6107619411) (lf 679987)) (node (node (lf 10067542152) (lf 123155906297886) (lf 10067542152) (lf 10067542152)) (lf 68723570810925) (lf 16846135515) (lf 1139548161054572732)) (node (node (lf 999903581552427150) (lf 1925315) (lf 999903581552427150) (lf 999903581552427150)) (lf 112713432342661) (lf 140202699579599) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 15906611405) (lf 2056427)) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 12544200348022960848916) (lf 16980549813)) (node (node (lf 102814874558611) (lf 819235) (lf 102814874558611) (lf 102814874558611)) (lf 16980091037) (lf 68725718556749) (lf 1148555359906676926)) (node (node (lf 55528894308389) (lf 139651399532616) (lf 55528894308389) (lf 55528894308389)) (lf 118211393167559) (lf 123709958095056) (lf 3309867)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244349) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613383) (lf 15033262176) (lf 56627600613383) (lf 56627600613383)) (lf 99135754527527676485877768) (lf 57731273252903)) (node (node (lf 7379454313395251101828) (lf 3309923) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 16040714383) (lf 17114718383)) (node (node (lf 117108525670547) (lf 136349106503696) (lf 117108525670547) (lf 117108525670547)) (lf 1098981675319459988) (lf 122609976631447) (lf 2040040)) (node (node (lf 85837127663780156267462668) (lf 139649252048936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 3522823))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 16643981419) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 876635) (lf 1908841)) (node (node (lf 43432789811215) (lf 3244397) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 15101206733) (lf 130857723101360)) (node (node (lf 47830836371463) (lf 15771861020) (lf 47830836371463) (lf 47830836371463)) (lf 94905178124558541550665754) (lf 66526963769417) (lf 8389615677)) (node (node (lf 86440483642843358226989070) (lf 14227767363) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1859779) (lf 123710025195735) (lf 3326235))) (node (node (node (lf 4765048839) (lf 3244369) (lf 4765048839) (lf 4765048839)) (lf 483373) (lf 6241755205) (lf 16712016073)) (node (node (lf 82209907429036952849072140) (lf 3449251) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1450157) (lf 14698586323) (lf 2007251)) (node (node (lf 1228936) (lf 15771877406) (lf 1228936) (lf 1228936)) (lf 11658900734476825231388) (lf 14698569883) (lf 8523833455)) (node (node (lf 53328528777233) (lf 16913031292) (lf 53328528777233) (lf 53328528777233)) (lf 954875284410613892) (lf 8265145767599913156766) (lf 3211559))) (node (node (node (lf 40134925950983) (lf 3244381) (lf 40134925950983) (lf 40134925950983)) (lf 4094009381) (lf 6376005711) (lf 13429720636300764741676)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 1098999269653364932) (lf 8121147479)) (node (node (lf 837756402579759250) (lf 16643981347) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 123709890978005) (lf 8389599329)) (node (node (lf 88255274378863047984037892) (lf 126458065109076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 118210990497927) (lf 15101296848) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3244351) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 139653010145376) (lf 96218610196615) (lf 96218610196615)) (lf 128106595147913) (lf 61029808136231)) (node (node (lf 9887797121270329483268) (lf 3424613) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 44535523123217) (lf 9372022478413690945710)) (node (node (lf 14295474325) (lf 10469269532) (lf 14295474325) (lf 14295474325)) (lf 1396180759832051750) (lf 118211594469526) (lf 8389615675)) (node (node (lf 846763051944411276) (lf 116560312827956) (lf 846763051944411276) (lf 846763051944411276)) (lf 1556668) (lf 53332690034775) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3408201) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 17046683755) (lf 128104984289447) (lf 128104984289447)) (lf 1794253) (lf 66527500755017)) (node (node (lf 96217938927759) (lf 3244399) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 123709085524113) (lf 974947)) (node (node (lf 10671546515) (lf 10603487262) (lf 10671546515) (lf 10671546515)) (lf 12550824091) (lf 8255152219) (lf 8389500989)) (node (node (lf 122606218076311) (lf 15033172035) (lf 122606218076311) (lf 122606218076311)) (lf 55531042054213) (lf 140202833862871) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 7315496973) (lf 1117020816129196200)) (node (node (lf 936845489248256140) (lf 3187075) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879653521) (lf 14698569875) (lf 2056371)) (node (node (lf 32437673631771) (lf 11274616867) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 53332555817045) (lf 69827243532351)) (node (node (lf 303139) (lf 117661166649416) (lf 303139) (lf 303139)) (lf 56630687899719) (lf 9371950412022486253726) (lf 3424553))) (node (node (node (lf 9740205138888510980100) (lf 3277151) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7315234829) (lf 5302181903) (lf 15906480301)) (node (node (lf 29139004465171) (lf 3342721) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136125460) (lf 9003002017000365523092) (lf 1040503)) (node (node (lf 981886983952621714) (lf 11274838056) (lf 981886983952621714) (lf 981886983952621714)) (lf 8523341883) (lf 121510733455517) (lf 3187075)) (node (node (lf 99517145063557) (lf 138552693194836) (lf 99517145063557) (lf 99517145063557)) (lf 127008023044231) (lf 128658297348290) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 95668787273862) (lf 16643981412) (lf 95668787273862) (lf 95668787273862)) (lf 1044945627757707400) (lf 108203214782563847118569510)) (node (node (lf 112709673787525) (lf 3359079) (lf 112709673787525) (lf 112709673787525)) (lf 7449600047) (lf 12396644407632502292496) (lf 16040927409)) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (lf 11437512784544167936022) (lf 48934106603593) (lf 114248139091603012690067514)) (node (node (lf 990895282651824268) (lf 126455917625396) (lf 990895282651824268) (lf 990895282651824268)) (lf 1597507) (lf 53332690001951) (lf 3490067))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289417) (lf 139654889193596) (lf 128104984289417) (lf 128104984289417)) (lf 1925327) (lf 66527500738601)) (node (node (lf 113811198697607) (lf 3359091) (lf 113811198697607) (lf 113811198697607)) (lf 1369121227842879504) (lf 1728595) (lf 1007699)) (node (node (lf 14429642887) (lf 13087522846) (lf 14429642887) (lf 14429642887)) (lf 33539064504349) (lf 8255135771) (lf 139105067049149)) (node (node (lf 855771350710796430) (lf 15435874371) (lf 855771350710796430) (lf 855771350710796430)) (lf 55531042021381) (lf 140202833862815) (lf 3178785))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 14027432077) (lf 1007723)) (node (node (lf 1543675923) (lf 3342715) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 51132995510293) (lf 16980582645)) (node (node (lf 10404369013426501148690) (lf 13422362659) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685058205) (lf 53332555767885) (lf 140204511707358)) (node (node (lf 1351717) (lf 13422649416) (lf 1351717) (lf 1351717)) (lf 56630687883271) (lf 6510288929) (lf 3162411))) (node (node (node (lf 110512261111943) (lf 3408225) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 14966989007) (lf 69826438291535)) (node (node (lf 46731190509573) (lf 9664225296) (lf 46731190509573) (lf 46731190509573)) (lf 103915996995733) (lf 52232641372183) (lf 2039929)) (node (node (lf 51129237069837) (lf 117659019165736) (lf 51129237069837) (lf 51129237069837)) (lf 11732696719070832476190) (lf 123709890928797) (lf 3260675)) (node (node (lf 94569275629700) (lf 126458199326806) (lf 94569275629700) (lf 94569275629700)) (lf 1646665) (lf 57731139018789) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 139652339056726) (lf 56628003282983) (lf 56628003282983)) (lf 99135164195684672269221896) (lf 13134568224772871192612)) (node (node (lf 11342585993) (lf 3162467) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 13893165199) (lf 16040911055)) (node (node (lf 10537312403) (lf 9664495632) (lf 10537312403) (lf 10537312403)) (lf 1098981675319574676) (lf 103367511432038939215052822) (lf 16712106216)) (node (node (lf 85835946946058649289785356) (lf 15771959336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 17114325151) (lf 121510330736797) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 136354877866086) (lf 22542605918217) (lf 22542605918217)) (lf 876621) (lf 1044962122311188646)) (node (node (lf 918828892453707908) (lf 3539303) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 14027448465) (lf 130857723298000)) (node (node (lf 47830836371475) (lf 10469802012) (lf 47830836371475) (lf 47830836371475)) (lf 4228341787) (lf 53332287332425) (lf 17114816699)) (node (node (lf 34636696870935) (lf 139650057355316) (lf 34636696870935) (lf 34636696870935)) (lf 1614019) (lf 52232641437727) (lf 3277079))) (node (node (node (lf 4764852231) (lf 3342667) (lf 4764852231) (lf 4764852231)) (lf 1044931881915957384) (lf 5436448837) (lf 15638257833)) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (lf 11879686313) (lf 5839151123) (lf 13651140118577370775602)) (node (node (lf 10067542152) (lf 10604019742) (lf 10067542152) (lf 10067542152)) (lf 68723570810909) (lf 14832853147) (lf 1139548160517701820)) (node (node (lf 18144022470673) (lf 16643981379) (lf 18144022470673) (lf 18144022470673)) (lf 117111478853765) (lf 122609976598687) (lf 3227941))) (node (node (node (lf 1122313) (lf 3178841) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 14832738445) (lf 1941613)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 12544200349672429617172) (lf 16443416757)) (node (node (lf 120407060603027) (lf 15435874339) (lf 120407060603027) (lf 120407060603027)) (lf 103915996946589) (lf 51132995575837) (lf 8523849849)) (node (node (lf 55528088969221) (lf 117661971955796) (lf 55528088969221) (lf 55528088969221)) (lf 127007486189767) (lf 15101313244) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 15772418144) (lf 6912598055) (lf 6912598055)) (lf 99135754527527676485861384) (lf 61029808365639)) (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (lf 3288719399) (lf 8781650092566125265038) (lf 16040714415)) (node (node (lf 117110136283283) (lf 138548129792016) (lf 117110136283283) (lf 117110136283283)) (lf 3422871575) (lf 122609976533143) (lf 2056315)) (node (node (lf 85837127663781805736230924) (lf 12080144436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819341489) (lf 9298167940976811278492) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331929608) (lf 16644923512) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 12175328519692063703106) (lf 66527500755045)) (node (node (lf 25840603750407) (lf 3342701) (lf 25840603750407) (lf 25840603750407)) (lf 12819226767) (lf 123709085556881) (lf 130857454665904)) (node (node (lf 5838725143) (lf 136349911810076) (lf 5838725143) (lf 5838725143)) (lf 12819341499) (lf 12691792317210438565960) (lf 68727732019261)) (node (node (lf 86441664369572614550798358) (lf 14228676692) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1613893) (lf 140202833862875) (lf 3440925))) (node (node (node (lf 79187223900077411688054791) (lf 3375445) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 385059) (lf 7315497029) (lf 16712016041)) (node (node (lf 792713258540826760) (lf 3473785) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879686289) (lf 14295916691) (lf 2007219)) (node (node (lf 1212552) (lf 136350046027806) (lf 1212552) (lf 1212552)) (lf 12685107381) (lf 16846119067) (lf 8523833439)) (node (node (lf 1297054836638056464) (lf 17046683715) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1630279) (lf 9371954918371161194654) (lf 3309863))) (node (node (node (lf 22541129293829) (lf 3277149) (lf 22541129293829) (lf 22541129293829)) (lf 7315234853) (lf 7449747535) (lf 13429788191944845393964)) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (lf 29140480991253) (lf 990909030104334484) (lf 991351)) (node (node (lf 981871590655615122) (lf 16912449571) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298010295745849426076) (lf 139103322218715) (lf 211114689265784)) (node (node (lf 88255274414894044026257412) (lf 14227955796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 127007083520135) (lf 1859683) (lf 3211569)))) (node (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 15435874404) (lf 127005338443943) (lf 127005338443943)) (lf 114912455598217) (lf 108203214782563847118798918)) (node (node (lf 9887797121271134789636) (lf 3457381) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3154436111) (lf 53331750395977) (lf 16040960209)) (node (node (lf 12147925125) (lf 92369446043676) (lf 12147925125) (lf 12147925125)) (lf 1396180759832051734) (lf 122060220711062) (lf 8523833435)) (node (node (lf 990878240020267148) (lf 117659824472116) (lf 990878240020267148) (lf 990878240020267148)) (lf 12752224432) (lf 53332690034719) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 17047576702) (lf 97318121808009) (lf 97318121808009)) (lf 1925325) (lf 66527500754985)) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 14027399313) (lf 974931)) (node (node (lf 14429642899) (lf 92369580261406) (lf 14429642899) (lf 14429642899)) (lf 16845856923) (lf 6241869851) (lf 8389369917)) (node (node (lf 105014031999119) (lf 15033983072) (lf 105014031999119) (lf 105014031999119)) (lf 46734143692805) (lf 123710025162911) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 14027432133) (lf 893035)) (node (node (lf 936845489248256136) (lf 3219847) (lf 936845489248256136) (lf 936845489248256136)) (lf 1450129) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 50029859676187) (lf 12080021539) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 53332555816989) (lf 69826438225983)) (node (node (lf 319523) (lf 123158724870216) (lf 319523) (lf 319523)) (lf 47833655336967) (lf 1843297) (lf 3457321))) (node (node (node (lf 9731907719) (lf 3318163) (lf 9731907719) (lf 9731907719)) (lf 11879686309) (lf 7449862223) (lf 139104127393965)) (node (node (lf 46731190509587) (lf 85771570872336) (lf 46731190509587) (lf 46731190509587)) (lf 1387137825643986964) (lf 1098999269653250196) (lf 7986798679)) (node (node (lf 1286173) (lf 13087604776) (lf 1286173) (lf 1286173)) (lf 4228243487) (lf 139103053766813) (lf 3195139)) (node (node (lf 99517413499013) (lf 139652204838996) (lf 99517413499013) (lf 99517413499013)) (lf 7896134315035445444742) (lf 59930162520133) (lf 3424565)))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 126455515512999) (lf 16912449636) (lf 126455515512999) (lf 126455515512999)) (lf 1044949476249747592) (lf 131407277777095)) (node (node (lf 112710479126669) (lf 3408231) (lf 112710479126669) (lf 112710479126669)) (lf 7449468943) (lf 123709085573321) (lf 16040730801)) (node (node (lf 117110136283269) (lf 109961632350236) (lf 117110136283269) (lf 117110136283269)) (lf 1531963) (lf 66526426882133) (lf 17114833147)) (node (node (lf 1302559) (lf 12080472116) (lf 1302559) (lf 1302559)) (lf 565315) (lf 69825498701855) (lf 3522835))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792726454291169416) (lf 1794243) (lf 57731139051561)) (node (node (lf 113811198828687) (lf 3391859) (lf 113811198828687) (lf 113811198828687)) (lf 11879702697) (lf 5839167571) (lf 1007667)) (node (node (lf 118208171532423) (lf 109961766567966) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860085) (lf 104576584825608357357961242) (lf 139104127525053)) (node (node (lf 999886538786652302) (lf 15436636262) (lf 999886538786652302) (lf 999886538786652302)) (lf 97926090784102505085681668) (lf 140202699612375) (lf 3211553))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 14832738501) (lf 1941739)) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 12544200349672429731908) (lf 16712114389)) (node (node (lf 87421711769747) (lf 14227767331) (lf 87421711769747) (lf 87421711769747)) (lf 16980091061) (lf 68725987057749) (lf 140204511707326)) (node (node (lf 29140078370853) (lf 15772221512) (lf 29140078370853) (lf 29140078370853)) (lf 98530627489893313900199942) (lf 106389051217826615441096736) (lf 3195179))) (node (node (node (lf 9731907717) (lf 3440993) (lf 9731907717) (lf 9731907717)) (lf 12684992677) (lf 16040730831) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 13087408144) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 103367511432038939215151174) (lf 8121147481)) (node (node (lf 51131384569883) (lf 123156577386536) (lf 51131384569883) (lf 51131384569883)) (lf 12819325087) (lf 139103322218701) (lf 3293443)) (node (node (lf 98967322140804) (lf 14362173526) (lf 98967322140804) (lf 98967322140804)) (lf 44535120453701) (lf 59930162274341) (lf 3359031))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 2751782919) (lf 15033204832) (lf 2751782919) (lf 2751782919)) (lf 99135754491495030974873608) (lf 13134568226422339960868)) (node (node (lf 13490069641) (lf 3195235) (lf 13490069641) (lf 13490069641)) (lf 15906218125) (lf 16040845519) (lf 16040911023)) (node (node (lf 12147925139) (lf 126453501706256) (lf 12147925139) (lf 12147925139)) (lf 1098977826827436180) (lf 103367511432038389123694614) (lf 2040052)) (node (node (lf 85837127663781805736280084) (lf 136350717116456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866527) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 138553901154406) (lf 26940786647049) (lf 26940786647049)) (lf 745551) (lf 1071984270166769830)) (node (node (lf 17043571204103) (lf 3178861) (lf 17043571204103) (lf 17043571204103)) (lf 16040468655) (lf 123709085556937) (lf 130857723297968)) (node (node (lf 5838659603) (lf 126454307012636) (lf 5838659603) (lf 5838659603)) (lf 8254906427) (lf 66526963769429) (lf 2072701)) (node (node (lf 52231030431771) (lf 13422362691) (lf 52231030431771) (lf 52231030431771)) (lf 1630403) (lf 69825364418591) (lf 3244315))) (node (node (node (lf 2617434119) (lf 3178833) (lf 2617434119) (lf 2617434119)) (lf 1044931881915941000) (lf 6241787981) (lf 136904835915977)) (node (node (lf 26940249612297) (lf 3408249) (lf 26940249612297) (lf 26940249612297)) (lf 11879686313) (lf 6107586579) (lf 2056437)) (node (node (lf 1228948) (lf 126454441230366) (lf 1228948) (lf 1228948)) (lf 68723570745373) (lf 14967070931) (lf 1139544861982818492)) (node (node (lf 53328528793629) (lf 16644595832) (lf 53328528793629) (lf 53328528793629)) (lf 117111747289221) (lf 140202699579551) (lf 3309861))) (node (node (node (lf 22541129293831) (lf 3359067) (lf 22541129293831) (lf 22541129293831)) (lf 4094042157) (lf 1695823) (lf 68726792429645)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 134705007206597) (lf 8523817079)) (node (node (lf 120409073885339) (lf 876579) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971885) (lf 68725718556701) (lf 8523849825)) (node (node (lf 55528894341157) (lf 123159530176596) (lf 55528894341157) (lf 55528894341157)) (lf 113812943986823) (lf 123709958095056) (lf 3440943)))) (node (node (node (node (lf 1204357) (lf 3326269) (lf 1204357) (lf 1204357)) (node (lf 6912532487) (lf 136354475212896) (lf 6912532487) (lf 6912532487)) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 24740957921293) (lf 3375461) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 1712209) (lf 140203773452495)) (node (node (lf 10537312389) (lf 139647641436176) (lf 10537312389) (lf 10537312389)) (lf 4228177943) (lf 122060220809414) (lf 8523849851)) (node (node (lf 121506572230805) (lf 13087703092) (lf 121506572230805) (lf 121506572230805)) (lf 12752224432) (lf 9298154428528259072156) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331913224) (lf 16912449643) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1695949) (lf 57731273498697)) (node (node (lf 9961593105864873598982) (lf 3162479) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040583343) (lf 14027432081) (lf 129757943038128)) (node (node (lf 5838659591) (lf 138548935098396) (lf 5838659591) (lf 5838659591)) (lf 12685107355) (lf 1794139) (lf 68727731888189)) (node (node (lf 86441664369572614550798350) (lf 14362001475) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 46734412161093) (lf 123710025195679) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (lf 483375) (lf 5167947789) (lf 15638012073)) (node (node (lf 936828446616682632) (lf 3506553) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879653521) (lf 14698602707) (lf 2056419)) (node (node (lf 1269787) (lf 138549069316126) (lf 1269787) (lf 1269787)) (lf 12685107357) (lf 9224371956933029675162) (lf 8523735103)) (node (node (lf 1297089471455674396) (lf 17047249022) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 47834058006599) (lf 9371954918371161129118) (lf 3375401))) (node (node (node (lf 40134925950981) (lf 3342685) (lf 40134925950981) (lf 40134925950981)) (lf 4094009357) (lf 6375989319) (lf 16980484301)) (node (node (lf 7748434236364146507923) (lf 3178881) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661720085) (lf 1098999269653364884) (lf 8523800679)) (node (node (lf 981886983952629915) (lf 17046683683) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 123709890977949) (lf 211114689265760)) (node (node (lf 99517413531813) (lf 15772319828) (lf 99517413531813) (lf 99517413531813)) (lf 127008023109831) (lf 6913040483) (lf 3244337)))) (node (node (node (node (lf 1597587) (lf 3326271) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 876644) (lf 127004935774343) (lf 127004935774343)) (lf 1044949476249747652) (lf 108203214782563847118798886)) (node (node (lf 86321394720901) (lf 3506533) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 53331750363153) (lf 16040960177)) (node (node (lf 14295408773) (lf 98966515908636) (lf 14295408773) (lf 14295408773)) (lf 1396180759026647062) (lf 999917328870719638) (lf 8523833403)) (node (node (lf 990895282651873428) (lf 123157382692916) (lf 990895282651873428) (lf 990895282651873428)) (lf 1556656) (lf 53332690001999) (lf 3522833))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289445) (lf 138555109113976) (lf 128104984289445) (lf 128104984289445)) (lf 1695939) (lf 57731273269289)) (node (node (lf 96217938911367) (lf 3342703) (lf 96217938911367) (lf 96217938911367)) (lf 26941189333009) (lf 15101206673) (lf 974899)) (node (node (lf 10671546503) (lf 98966650126366) (lf 10671546503) (lf 10671546503)) (lf 9224227824150620029082) (lf 6376087635) (lf 68726792364093)) (node (node (lf 122606218043535) (lf 819267) (lf 122606218043535) (lf 122606218043535)) (lf 55530236715013) (lf 140202833862863) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3539285) (lf 10134610055) (lf 10134610055)) (lf 1532077) (lf 14832771277) (lf 909419)) (node (node (lf 936845489248239752) (lf 3277179) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466419) (lf 1744981) (lf 1728691)) (node (node (lf 10404368998033204142098) (lf 548899) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 68725718605909) (lf 115457101795695841518534718)) (node (node (lf 417827) (lf 13422592072) (lf 417827) (lf 417827)) (lf 56629748359175) (lf 6510338141) (lf 3506473))) (node (node (node (lf 11342520455) (lf 3342687) (lf 11342520455) (lf 11342520455)) (lf 12685025453) (lf 6375989263) (lf 1135037413930401964)) (node (node (lf 46732801122323) (lf 86871082516496) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 1761367) (lf 974951)) (node (node (lf 33537051025429) (lf 109962437656616) (lf 33537051025429) (lf 33537051025429)) (lf 8523341871) (lf 123709890928845) (lf 3227907)) (node (node (lf 810742502202318980) (lf 123159664394326) (lf 810742502202318980) (lf 810742502202318980)) (lf 8486430125394151096454) (lf 59930162520101) (lf 3473717)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 126455112851590) (lf 17046683748) (lf 126455112851590) (lf 126455112851590)) (lf 1044949476249731208) (lf 128108608413863)) (node (node (lf 95118293049477) (lf 3424615) (lf 95118293049477) (lf 95118293049477)) (lf 91277957943850287122137102) (lf 14027448521) (lf 15906709681)) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228358203) (lf 53332287348809) (lf 16980599003)) (node (node (lf 18144022454295) (lf 15772057652) (lf 18144022454295) (lf 18144022454295)) (lf 581699) (lf 69825364451415) (lf 3178773))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (lf 1044931881915957412) (lf 1925339) (lf 66527500509225)) (node (node (lf 927837190414786694) (lf 3506547) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702697) (lf 6107603027) (lf 811091)) (node (node (lf 963857191810515078) (lf 116558836432926) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723570860061) (lf 14967087323) (lf 1139548161054703836)) (node (node (lf 999903581552459926) (lf 1925187) (lf 999903581552459926) (lf 999903581552459926)) (lf 97926681079912863791333380) (lf 122610245099679) (lf 3244321))) (node (node (node (lf 13355901063) (lf 3473751) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 15906480325) (lf 1958123)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 12544200349672429731860) (lf 16712114357)) (node (node (lf 102815008792731) (lf 14362001443) (lf 102815008792731) (lf 102815008792731)) (lf 12684992669) (lf 53332555767837) (lf 140204511576254)) (node (node (lf 55528357437477) (lf 136352864600136) (lf 55528357437477) (lf 55528357437477)) (lf 98531217785703672605851654) (lf 123710025212113) (lf 3244331))) (node (node (node (lf 11342520453) (lf 3490145) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 14027448463) (lf 13503516619794991923246)) (node (node (lf 46732801122309) (lf 109960827043856) (lf 46732801122309) (lf 46732801122309)) (lf 134702859460757) (lf 103366625961301253300994070) (lf 8121032793)) (node (node (lf 33537319477269) (lf 11275108392) (lf 33537319477269) (lf 33537319477269)) (lf 17114325179) (lf 123709890863261) (lf 3326211)) (node (node (lf 98967590576260) (lf 15772336214) (lf 98967590576260) (lf 98967590576260)) (lf 48933166964805) (lf 13134568226422340206660) (lf 3408183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274238dc65b0e35 0x13f251ec52b0a4e 0x13f251fc3d30a3e 0x279a520c3d90b2e) (w 0x27da521c9e50a42 0x290e52185270a3a 0xc2a522c8cb10f9 0x1402180c3010d9a)) (q (w 0xe0c1304a47897a 0x237c448437f86fe 0x141435a84fe9493 0x1d1c363874489ff) (w 0x1d161ad83048a0b 0x21623a3c5c30a1d 0x29364188a4b91ce 0x2372527c8e70ff9))) (q (q (w 0x80c18948dd91be 0x1f7c0f5825306ee 0x1ddc3b987790f82 0x2946379800b0ee2) (w 0x1d6a529c2b1017d 0xe41e44a558da2 0x132c37084eb09de 0x2966073816a94af)) (q (w 0x6540cd832f02e5 0x16e42d78440832b 0x1adc361850094b7 0x13d436584ec94bb) (w 0x1cfc36884ee89db 0xb6418a44f58dc2 0x1cfa530c12d14bf 0x137a531c6e10e3a)))) (q (q (q (w 0x1442532c4bd0a36 0x239c4724a678272 0x29a6096850291cb 0x29ae2d883e30a29) (w 0x474536c3c509e1 0x1b7c3718a36823b 0xdf41c0826094df 0x29c62f7861486fb)) (q (w 0x13ba539c71d0e85 0x239c4264a758232 0x232c3d64a7790b2 0x1b6c38347ad8fea) (w 0x29ee1c281ba94f3 0x29f61ae86e314e5 0x138253fc8e710f1 0x12f428e84fd14ee))) (q (q (w 0x1e2445d86c49503 0x2a0e1c482609177 0x18a3fac8cb0fe9 0xe143af4a8587d6) (w 0x228445c885e950f 0x2a2e52787f09513 0x19443854a8d8626 0x2a4635f8602951f)) (q (w 0x1772549c8df109d 0x29fc42c4a9590f2 0x6343d682f694ff 0x21fe440887e8f5b) (w 0xca629d832902b5 0x144a0adc24f02b5 0x232c428453b87d2 0x2a5e2da851090a3))))) (q (q (q (q (w 0x1d0254cc3c109d5 0x1b9453a4a9b8e3a 0x2a063758a80953b 0x1c2a54fc62d140d) (w 0xb141304aa18c96 0x27bc1bf89f49547 0xa6414a8312954b 0x2a9e1e084ec852b)) (q (w 0xc4a554c2d10731 0x12c42f54aab8ffa 0x2abe16c82f4955b 0x2ac636f86db1345) (w 0x2ace4d0811913e1 0x2ad636686d30e81 0x27c23c2c7850f5d 0x264a3d7c6db0dc2))) (q (q (w 0x4644fa4ab78dc2 0x1b8c55b4ab9934a 0x1f8c43a8842956f 0x98255dc253085a) (w 0xd8455ec65f0d16 0x1b7c4c84abf86a2 0xdfc1cb4ac193be 0x2b1632887089587)) (q (w 0x62563c2d10721 0x1b843a14ac987d6 0x1b8c1ae87429597 0x2b3e1c28396959b) (w 0x1f9612987810fc9 0x512546ca8d155d 0x1b2c2894ad18226 0x1fcc46f88c695a7)))) (q (q (q (w 0x2b5e26484ee95ab 0x2b664978a7d1261 0x2a3616c86ed1519 0x180a56dc3850385) (w 0x1b8c3a14add8d82 0x1bc451c4adf86d2 0x2b8e390826095c3 0x13ba533c5c714cd)) (q (w 0x1072572c5870dc2 0x982573c41b08aa 0x237c3f94ae984ea 0x271e4e3801895d7) (w 0x1412576c6cb0e85 0x1fe2577c5890cde 0xbd4578c8551102 0x214a57ac4e115e7))) (q (q (w 0x180c27088951172 0xbdc36184e295ef 0x2bee440885495f3 0x91a564c3a71591) (w 0x19942824afd85a2 0x232646588c895ff 0x982580ca93118d 0x16d428a4b0384f6)) (q (w 0x2c1e473889a960b 0x2c2e30c8b09911e 0x1382586c71f0a9d 0x1f8c1294b0f8d86) (w 0x1b842bc8a728fc7 0x2c4e2dd85e89623 0x2c5619682a90715 0x91258bc5450bc9)))))) (q (q (q (q (q (w 0x110258cc649042e 0x17ac240853f08ba 0x5942a74b1b8bd2 0xb441cb44d389a6) (w 0x2c7e16386ae963b 0x6256dc5bb15b5 0x15840c6493b9276 0x2c8e14086a69643)) (q (w 0x912592c64f048e 0xe62593c64f05a2 0x1fd44704b2986c6 0x2cae46588e08feb) (w 0x264a596c585154d 0x1f42597c9910a4a 0x8a43f9c7f311be 0x2cce087814c9663))) (q (q (w 0x218a30fc61f0e15 0x2cd640285070f0e 0x20d259bc6c305e5 0x2ce643e88359196) (w 0x1dda59dc71d0eb5 0x2c3ef8b3d9186 0xd541b38260967f 0x2c59e883e9683)) (q (w 0xb641784b3d885a 0x2d16461883e9687 0x1bc45a3c59909f9 0x213c46f88329693) (w 0x5842ba854e9697 0x2d3e16c8312969b 0xd5e1ab836b04c1 0x1dfa1b5c1e30c05)))) (q (q (q (w 0x234c41d477f8f02 0x17fa3c0c42d0f1e 0x213c44884dd0d7e 0x220443047838f06) (w 0x8a2448c803109f 0x3f426f4b5183c6 0x18f43014b538abe 0x1be427e4b5583c6)) (q (w 0x19cc2204b57897a 0xe9c35686a708f2 0x1ab413d86a496b3 0x2d7644884fe96b7) (w 0x19da530c6f914c1 0x9825afc6a516b6 0x224418b4b618e4a 0x20e6440883896c7))) (q (q (w 0x199435347d78fae 0xe5c1af837c96cb 0xecc26e4b678732 0x2dae36f870496d3) (w 0x2a428c85111c1 0x2aaa3bbc7790eee 0x29dc5a347798f12 0x1e2625e86f109be)) (q (w 0x238615482a10721 0x2aae17a86c309bd 0x1a9c35684590ced 0x2db624786ac968f) (w 0x26445b7c3b31331 0x1f4e52287d296e3 0x20123ecc7870fb1 0x85413048058f0e))))) (q (q (q (q (w 0x1e1e3c387fa948b 0x1fee1dd83b513ad 0x94a59fcb3f04a5 0x1b0418947df8fbe) (w 0x20fe41f842c96e7 0x9825bac34d04c1 0x1f421a9c36506a6 0x9f418243659492)) (q (w 0x20de45c883696ef 0x2a5bcc0970335 0x28723b8c7730ee2 0x2dee558877383c6) (w 0x140a3eac8b90fa9 0x198c5b04b7d96c6 0x2dfe38e875c96c3 0xc425c0c4bd1691))) (q (q (w 0xc5a188c3190d6e 0x18f4115431985b2 0xe1c3b14b8383c6 0x2e1603e80ce870f) (w 0x1c225c3c1210285 0x239c3e74b898dba 0x13ba5c6c7fd1717 0x5840cb4b8f8b0e)) (q (w 0x2df637c8b7c9723 0x137a5c9c0f1028d 0xccc36c4b9581e2 0x1c941c34b97866a) (w 0x2e66044814c870f 0x1be418d88910a05 0x2dd61ac8b749737 0x26925cec76713e9)))) (q (q (q (w 0x2a2c1794b9f8ece 0x2e8e3ec82289743 0x223a5d2c4c909e1 0x1ff63fe8ba791ce) (w 0x2ea617a86c10c01 0x2eae35684590d4d 0xe625d6c27503f5 0xc1401b81fb04ea)) (q (w 0x185435c8756975f 0x140c35f86149763 0xe4c1608b749767 0x159c5324bb5872e) (w 0x2ee636f8706976f 0xe4c1cc82c906fd 0x1b4c13a83029777 0x137a5dec27b0e82))) (q (q (w 0x12c43554bbf8ace 0x54c0aa8aba9783 0x2f1625884189787 0x1c125e3c6dd0e0d) (w 0x2d2c2064bc98c82 0x224e59588929697 0x143a595c5b10a1d 0x13825e5c4cf0b56)) (q (w 0xc025e6c3b31522 0x28e25e7c39904ea 0x29dc26f4bd18b4e 0x28c45ba4bd3948e) (w 0xd7c1304bd586ba 0x16ec3af4bd7869e 0xb8c0fd830297b3 0x2ebc1814bdb84ae))))))) (q (q (q (q (q (q (w 0x19ec33e8aba975f 0x2f7635f86188cfb 0x1c225efc03b03f5 0x29dc2814be18c8e) (w 0xf4c28d8a6517c7 0xc1a5f2c4bd0dea 0x2f9e08a814d005e 0x18625f4c2c3072d)) (q (w 0x218436088811146 0xd142b38af890c3 0x21845cd4af981fa 0x17aa430c6f50a06) (w 0x2fae2be8b9b894e 0x138c428c8510e71 0x1ce4449860097db 0x27725f7c66903be))) (q (q (w 0x217c27e4bf18c96 0x267c52d893697e7 0xb2c1be4a5b931e 0x22825fac3930732) (w 0x146c27048a19172 0x2fde1fd84bd16e2 0x17a25fcc4a10bd1 0x82430c4bfb8b6a)) (q (w 0x2fbe1a38bee97fb 0x12845ffc5b10bd1 0x300e2bf85ea9803 0x15bc2f24c058956) (w 0x226a604c5ab180f 0x204599489b9716 0x302e0548bc29717 0x54405380a9167d)))) (q (q (q (w 0x7140d681b102a6 0x159c53b84dc814f 0x28ec2d3894e981b 0x1fdc57c4c0f9406) (w 0x2bc42714af990a6 0x304e320870a9823 0x51a60ac8b91129 0xe5a60bc14b005a)) (q (w 0x2dd41be8c198542 0xb241be4c1b86b2 0xaca60ec3930732 0x306c1be82c10166) (w 0x306e60e835916ea 0x220436087f905ed 0x137444a885516aa 0x2be42b380fd1172))) (q (q (w 0x140a42ac1e30766 0x292c462489597ba 0xcda60fc4ff1173 0xbc1804c2182be) (w 0x57c0cb4c23805a 0x2c0658084de984b 0x309e31f863513b1 0x86a614c2cb0731)) (q (w 0x30b61548c2b80ba 0x2162617c76513e5 0x140c3018ba7974e 0x30c62f783d30766) (w 0x2eba619c76513c1 0xa8c5744baf85c6 0xc2c171839915d3 0x154312430b860a))))) (q (q (q (q (w 0x30de08c84f0986b 0x1d7261cc38b071d 0x2fa261dc6290d9e 0xeb42064be986fe) (w 0x30fe341875a987b 0x310637284c9186d 0x310e1cb82a70eb9 0x2a622c4590bd5)) (q (w 0x23c5e1477f8efe 0x311e0e28187031a 0x1aaa624c5ab0a29 0x312e1618397055e) (w 0xe4a626c0710819 0x314619c8c4f86de 0x2182629c7651461 0x29bc383486187a6))) (q (q (w 0x19e43ae4c55946e 0x13740bc81ac98af 0x232c42687b509c2 0x140442c885d11ce) (w 0x5e625e851b0766 0xc1a3dac5ef0c2d 0x3409f485996ee 0x17bc30c485d801e)) (q (w 0x316637a83d316ef 0xc1a62dcb610eb9 0x190c20e4c5d83f6 0xdf41cb4c5f8962) (w 0x318e28d8a4698c3 0x2efa44fc8cb113d 0x13ba465c51d097a 0xa9c5b04c658af2)))) (q (q (q (w 0x31a62c885e498cf 0x982635c7651349 0x268a636c36106a2 0x3f45df4c6f8eca) (w 0x95412d836c98e3 0x31b41538b7e98e7 0x68c0d2818698eb 0x2f4e25e8bd28347)) (q (w 0x102a63bc3ad082d 0xc42784a4d949a 0x13f263dc14d18f3 0x206c3dc4c7d87a6) (w 0x31fe5e389928f73 0x2b82640c55118d1 0xfb462f4ae18dd6 0x1d7c3458b6098bf))) (q (q (w 0xdbc3af4c838ec2 0x321635e870d062a 0xefc2168b45103d 0x19c45ef8306968b) (w 0x29d427684f50dae 0x320a53ac1190af2 0x1a0c1c38a839506 0x2f7e096894e870f)) (q (w 0x1d02643c3591851 0xc1418586d30cba 0x251a185c35d0726 0xecc50e4c89825a) (w 0xb9409f4c8b93c2 0xcc13f81fa991b 0x294e2458a52991f 0xfe2349c65f0d25)))))) (q (q (q (q (q (w 0xe9c1fb43f9874e 0x17ce1d585f287ef 0x13521fac3a707e9 0xe941e544d58752) (w 0xf261d283c88797 0x2dea33bc65d0ced 0x4443a24b7b8db6 0x19b632a866c8e8b)) (q (w 0x842335c6550cd5 0xe741df421183aa 0xf761cf83dc877f 0xf7a1f0c39f07c1) (w 0x195c34043df873e 0xef61ce83bc8d03 0x17c233fc6570cfd 0x74c0f545f18cb2))) (q (q (w 0x7b60e981ec83d7 0x2e0258cc07b1631 0x1b9461b4b818a32 0x31663178c58986f) (w 0x290251fc6f5147d 0xd9c5de4a418dea 0x2c961638b24977b 0x1e2258dc3a51635)) (q (w 0x9645ac47898a32 0x295e21e8a5696b3 0x19f25d8c6ef1761 0x1ac4642467d8cae) (w 0x30c637a8c308d63 0x2a528c1d314a1 0x1dd4005477d8efa 0x2e3bd800a8eeb)))) (q (q (q (w 0x38a026c78b0099 0x1e6c071477b8f32 0x38e3ce80e28f17 0x94a3ccc7db04a5) (w 0x1f84129479b8fba 0x1e763f3829e84a7 0xcaa14fc7e9053d 0x20ec216432b900e)) (q (w 0x1f7641e842c8fb7 0x10b23f0c8410859 0x211421647e79086 0x14f6433853c885b) (w 0x17c23f4c8890be1 0x221c2f84807911a 0x20f644585f09077 0x1b122f8c8850be1))) (q (q (w 0x23043624841917a 0x1b1645f86c49087 0x1c6a422c8d70e35 0x236438d486791b6) (w 0x1ece47387b28e37 0xcaa3bdc8e70ef5 0x239c29e432b91ce 0x210646f88408a7b)) (q (w 0x1e2a3dbc8810f6d 0x206c3d8478b9102 0x1e5e40d87968f63 0x38a026c81b0099) (w 0x206c14f40e39036 0x206e4698826853f 0x1e62413c8d3115d 0x234c3ed479991a6))))) (q (q (q (q (w 0x17c646985f08fb7 0x22a23e1c8d50f85 0x23543ba488191aa 0x1e6e46a879a8eeb) (w 0x20ea3eec8d50fb9 0x230c3d0483b91aa 0x1f1646187c48f43 0x20aa40fc8c3103d)) (q (w 0x230c3f4482b9186 0x208645a88208fd3 0x2a416c8b51059 0x22d4129400b916a) (w 0x1f8645a87e084a7 0x1df2411c8751045 0x21d43f3477d90ea 0x205e40c88168fcf))) (q (q (w 0x1eaa3e4c8190f91 0x206440747ab9032 0x20664e18018901f 0x6221bc4370031) (w 0xe9400c43a98752 0x21d64ac8018874b 0x62442c9c10031 0xe9c00c439b8736)) (q (w 0xeae1d58018874f 0x62218c4310031 0x25d400c443d887a 0x22264dc8018910f) (w 0x62445c9a90031 0x272c00c488d935a 0x22be4e780189153 0x6245ac9b10031)))) (q (q (q (w 0x26d400c48bd937a 0x23064c78018917f 0x62461c8fd0031 0x5c22040199236) (w 0x460088440802f 0x201a00ac0150881 0x76441e444183b2 0x17c60ec85f0900f)) (q (w 0x1fa241dc1d91075 0x1b8c5de47e983b2 0x234e2198a56907b 0x215246ac38d18e9) (w 0x18bc6184855868a 0x23660f18ba891af 0xbc246dc1e30c0d 0x317a46fc1e315ba))) (q (q (w 0x18ec4eb48e780f2 0xbc0fd48fd8c7e 0x256618388591237 0x237e5758a4911bd) (w 0x4400a8017138d 0x201418a4975945a 0x16b42db8014931f 0x26b614287429353)) (q (w 0x2c64121827503fd 0x2982121c2170c92 0x193c20e49b186f2 0x148c4e849b58962) (w 0x113455d49b98a3a 0x1804301865504d2 0x191434186a6937b 0x16942d087e69383)))))))) (q (q (q (q (q (q (q (w 0x287c1d989e29387 0x278c31c8a1e9397 0x27a431c89d0939f 0x1bac28e8a4694af) (w 0x2c6625085e095bb 0x18e44cc4ba98b6e 0x18e44f04bbd9322 0x5443bd4c31943a)) (q (w 0x302c0d8477b85ba 0x2ae0d880ab035a 0x2e8616c8ba114c1 0xe5a605c27718cd) (w 0x31b446a8c5f8706 0xa8c15680cc91ab 0x31d601b830298cf 0xa8c1308bdb05c6))) (q (q (w 0xc2c1cc8393107a 0x321640e83bc97b7 0x32461808c8f0335 0x2cf626084bf1679) (w 0x180a649c7671471 0x3c435f830103b6 0x2a4c52484e509ba 0x2a4c58782f2992b)) (q (w 0x9ec5714b0f95d6 0x2cfa571c5050e86 0x1d7a64bc2050416 0x1b8c5ed4c998e3a) (w 0xa040fd4bdb86ba 0x1b4c1818305006e 0x98264dc5050e86 0x55a164c2c90582)))) (q (q (q (w 0x1b4428940df81be 0x327e10487b4993b 0x328633c85910eb5 0x328e0ea81d30451) (w 0x1c7c2df84cf1699 0x32961708314969b 0x1372653c7d51199 0x154457f4ca98aa6)) (q (w 0x32b62de89749957 0x1d0a657c5f51175 0xe1464c4cb18e42 0x1d1a65ac5c71967) (w 0x160c54c4cb787c6 0x32e610383169533 0x28d40088015115d 0x32f61c283949977))) (q (q (w 0x74c0ec860112c5 0xdec1298814997f 0x3c42774cc1863e 0x118401a83c89987) (w 0x33162e2851488c3 0x137208ec6e50239 0x2a6a663c3a1073a 0x332e1bf8cc98ce2)) (q (w 0x33363ed88a70cd9 0x112632a82690892 0x3332667c9cb09b9 0x1e643f54ccd8caa) (w 0x9c30347eb8576 0x334e1f4850e99a3 0x209266ac2690cd9 0xe7401383bd0efe))))) (q (q (q (q (w 0x336632c860099af 0xc4266dc6c10c31 0xc4a66ec28f051a 0x74c1154cdf851e) (w 0xee43c14ce183aa 0x12430c4ce38cce 0xa4414687b499cb 0xc261ae830899cf)) (q (w 0x1c043008c151199 0x1852674c6e90bde 0xd6c4974ceb88ea 0x11c6724ced86ba) (w 0x33be35a870099cb 0xef2678c5c7129d 0x33c451d4cf3888a 0x33d6193837a99e3))) (q (q (w 0x17fa67bc6830d59 0x7946684cf98bde 0x1b8c1ae8a9a99a3 0x112c228860699f7) (w 0x33543f288ac99fb 0x29f45194cff8caa 0x1a0c3b04d01945e 0x341637289f29a07)) (q (w 0x341e4e48a7d1399 0x190c684c3e90c41 0x1802686c6831a17 0x1ba45bb4d0f8bda) (w 0x3446334860696ef 0xe9266cc65519b1 0x1cdc3034d138076 0x345e012822a9a2b)))) (q (q (q (w 0x4400b80151111 0x346e264853a9a33 0x341268ec6e90f69 0x20e44674d058dc6) (w 0x348634186269a3f 0x243a359c6b30e01 0x19642ff4d2385aa 0x11742c64d258caa)) (q (w 0x22844664d2789e2 0x3322694c701119b 0x1232695c6e306ce 0x2d4252868507de) (w 0x5c1d340b58b8a 0x34b60088888894b 0x5c00880151169 0x1b543104d2f93fe))) (q (q (w 0x190c1f486830a2e 0x30b436787629a63 0x1a0c6908d310c42 0x216462e4d3187d2) (w 0x47437282e5021a 0x12a41e0841898bb 0x144c2de805112ea 0xfac2648cb70a1e)) (q (w 0x14f60bb853c9a67 0x25d269ac4bf09b9 0x327a69bc5890aea 0xdfc6414d398dee) (w 0x34f644d822c9a77 0x99c30086b90e71 0x2374524826904ca 0xb0c1bf8c5a9a7f)))))) (q (q (q (q (q (w 0xedc2044c5b8596 0x180c1b2822a9a83 0x34c21b2c5ef0412 0x29542874d318c86) (w 0x327c23886189a87 0x82437b85ef0c62 0x190c3418baa993f 0x351e3418c5b1a8b)) (q (w 0x10726a4c4c919a5 0x25d26a5c64307d2 0xf226a6c49f0952 0x353e27784f108ba) (w 0x1882086c00f021a 0x1d6c367872316b2 0x19041c38683059a 0x2d043388740859b))) (q (q (w 0x546894d5184c2 0x117400883c89aa7 0x188a6aac4ef09e2 0x1904341875b0d9e) (w 0x1d6c36786209aaf 0x19046ab86830c3e 0x356640288a49aaf 0x1f3a654c4bf1951)) (q (w 0x5c65d47798ef2 0x546964cbb946a 0x171c49c4d2d9432 0x34f430c4d5b939a) (w 0x18c42f786f70412 0x2ed41578b749a7b 0x98260dcc1d1836 0x28d26aec2cb0586)))) (q (q (q (w 0x357e32f86630eb6 0xc1a6b0cd2b06fd 0x35741c84d638da6 0x359e1e685169acb) (w 0x12961f183eb0949 0x17fa6b4c6f717f9 0xf2c20d4d6b888a 0xaac10d4d6d95ce)) (q (w 0x34f26b7c6250c42 0x19842f94d3d856a 0x107401884168be7 0x35ce1e584169ae3) (w 0x106263acc750609 0x4841884d7580a2 0x13441d44d778a2a 0x19bc2c18a629af3))) (q (q (w 0x35965d78d649af7 0x17fa675c3d119d5 0x26aa6bec3b10cce 0x117c1e44d7f998e) (w 0x360e10783169b03 0x11b623684690c29 0x269a6c2c8b10d01 0x361e1cf839d0806)) (q (w 0x143a6c4c45512e9 0x190c3104d8b8b7a 0x188a6c7c6831b1b 0xfda6c8c6210c3e) (w 0xfd230ec61d0906 0x364e02f84810a1a 0x17a26cac0eb02e5 0x36662dc8d97893a))))) (q (q (q (q (w 0x15e24480570185 0x221a6cdc48107f1 0x51c0a5810700f2 0x367e08a814c9b3b) (w 0xd645e74da18102 0x1b8c1854bcf86fe 0x368e2c884fc8617 0x52c08f80130115)) (q (w 0x2fb26d2cc17028e 0x138a5f6c6b90d7e 0x1aec44b8da795f6 0x225e5f687390bfe) (w 0x26225f6c68318b5 0xecc2044da98eca 0x36b602a83f69b57 0x36be28885130b62))) (q (q (w 0x22a54bc139152d 0x12dc25580150022 0x30d60298c349b63 0x76c6d9c78705ed) (w 0x36de3b589889b6b 0x36e61c886971535 0x1b846ddc68b18da 0x36ec5bf4dbd96fe)) (q (w 0x36fe03e814c9b77 0x262a6e0ca791311 0x1e41d44dc38ece 0x371e17288869b8b) (w 0x3726288848107ed 0x1d46e5c1370295 0x321c1bf83929b9b 0x37460968adc9b9f)))) (q (q (q (w 0x374e4bb86331301 0x37560a380510299 0x18526ebc76b130d 0x32861e98a3f1942) (w 0x37663b8881d077d 0x1d7a42cc85903f5 0x1b941824ddb8b22 0x2f765ee8a3e9bbb)) (q (w 0x318a6efc0fd17a5 0xe141c94de1825a 0x37961c4875e9bc7 0x379e51f8a7716d1) (w 0x36ea6f4c4c90a25 0x123c3554deb9ac2 0x37be1e984fe9bdb 0x37c61b1858714e5))) (q (q (w 0xe4c3b082a717ad 0x2eca6f9cb67070a 0x102a5d9ca4b160e 0x15e42824df59062) (w 0x37e625886ae9bef 0x37ee29283b309c9 0x137a6fec4b10bd1 0xc4a29bc5310a6e)) (q (w 0x2ba26ffc1d503ae 0x38061cc83930662 0x380e4e6870f1391 0x13ba702ca4f1189) (w 0x1b74703c4eb0072 0x15142a485e49c13 0x1d6c325861c9c17 0x1d9c4e64e0d8e16))))))) (q (q (q (q (q (q (w 0x29e44e48e0d1c1f 0x15342878e0b1366 0x26ca706c5490a96 0x15746634e118bca) (w 0xc141728d129c27 0x39c1cd4e158602 0x1b6c32587029c2f 0x26ec5fe89729c33)) (q (w 0xe7c31586410c9a 0x1c1470dc8a10746 0x387636d86f910be 0x4b44e68de51271) (w 0x147c70e85031692 0xcbc1308e19134e 0x1b6c39f8743050a 0x15341d089bf073e))) (q (q (w 0x379637c85450a92 0x4b44e68a871271 0x213452585031692 0x1b744d585191c26) (w 0xe7c6f289c90e0e 0x1be42a4854d0742 0x15247088e0d135e 0x159c6634de58a8a)) (q (w 0x386657882f29c1b 0x387629380fd16a6 0xe0c70fc68b0ec1 0x70a710c769139a) (w 0x385a158c7610562 0x38846364e17822e 0x15242a68743137e 0x34ea711c9c90a8a)))) (q (q (q (w 0x1da428289cd0ce2 0x215c3c382f30672 0xe741d089bf09c2 0x38841304e258a4e) (w 0x66c1cd809f137e 0x24640b2816706c6 0xb6471280f101fa 0x1b8437189ab131a)) (q (w 0x15142a489c91c46 0x3ac0a341678ed6 0x3842713c0e71c47 0x15146f289c502ce) (w 0xf1427641678a92 0x18e42ff4de58236 0xe8c1ce8665136e 0x38a625889a69c23))) (q (q (w 0x29a61d0839f14d1 0x1a3c715c3e50c41 0x38be31d86029c5b 0x26ea718c973136e) (w 0x38ce38e8635187e 0x65271ac4c914cd 0xd61cd816d006a 0x440cac0a10329)) (q (w 0x38de4df839b02da 0x29ac2f184a70021 0x178a71cc1390b6a 0x38da71dc5b1093a) (w 0xe6c71c816d021e 0x38da71ece3b137e 0x18fc4b94e3f802e 0xe7c032807f0812))))) (q (q (q (q (w 0x12ac71f4e41873a 0x17942f58ba90b76 0x18e44db4e3f937e 0x2a4c46387011c87) (w 0x1d82722c529198e 0x39263448e478b6e 0x14745348a77198d 0x16cc2f44e4b8dda)) (q (w 0x24e472589af1c9b 0x441cd4e4f9626 0x394e2508e51802e 0xcbc72ac3310725) (w 0x63c72cc1711caf 0x38041804e5b81ce 0x365a72ec1911c03 0x26bc4d38e5f8b62))) (q (q (w 0x393a730c51d0a52 0x22ec38789cd0942 0xb647308cc7109a 0x27240088e5d131a) (w 0xe6c72c85810afe 0x1bb41d183a1137e 0x24e272cce5b0aa2 0xbca72ec9af1c96)) (q (w 0x388c72c4e6181fa 0x26ea72cc9ab1cb6 0x2241f489730c6a 0x32f272dc1450a26) (w 0x5a47108d5d18da 0x392c27e89390b22 0x39144d38e5b135e 0x1c043b489c9139a)))) (q (q (q (w 0x39c07680eb0ed6 0x1bb41d089bf073e 0x2a4c463884d1496 0x39644d98527198e) (w 0x140a0b4c9ab0aa2 0x2e1e1d0839f170e 0x5b42e185890021 0x51409081390d62)) (q (w 0x1bb44df8b87135e 0xce45fa45898102 0x3c40c782f302da 0x273472289a70b12) (w 0x22ec3b587691392 0xe8c1d089bf05b2 0x215c3c388050dda 0x149c663884d1496))) (q (q (w 0x63e4d585511366 0x1626197835b02e1 0xc040ed81f31c61 0x63c4c681150b12) (w 0x214c60a81690736 0x39644d98527198e 0x15441d1839d1356 0x385436b8c3682d3)) (q (w 0x385c2c4818f860a 0x162670b8e230dca 0x1dac4e68dbd1391 0x2722358c9bf0ed2) (w 0x30de4d98b878ed6 0x20dc0408e41134d 0x484281885f029a 0xe6c37683a1073e)))))) (q (q (q (q (q (w 0x148c04089a69b7b 0xe6c0a38dbd029a 0x59c0b48e171c46 0x1b842bd8c369b7b) (w 0xc409c84f102da 0x26bc264814d182e 0x385c711839b1b7a 0x10220b4c16702d2)) (q (w 0x36f61ce839f0c7e 0xe8c1ce81e31c5d 0x25cc31d89b69c47 0x38c63b289cc9c5f) (w 0xd8c2824e599392 0x398e1688b289cb7 0x384c2af89c91232 0x399e1688ace9ccb))) (q (q (w 0x532734c121028d 0x18e42048e6b80ca 0x20e41ce839f136e 0x380a736ce17119e) (w 0x13bc2f286e10b66 0x14ac4d789b30992 0x380e70b8e6d0a46 0x25cc736c0890291)) (q (w 0x26dc1cd8e2301d6 0x210470189a7078a 0x13b42c4898d05b2 0x1bb41d183a11c2e) (w 0x5322c4c8c71492 0x3902701c39b0102 0xe6c70189a70a52 0x380e0a3814d01d6)))) (q (q (q (w 0x2ff61d1839f17f9 0x380a720c3630e85 0x16244d588cf1072 0x5b2737c16702d2) (w 0x26cc4d789a71c72 0x149c28e8529021e 0x3c407384e10736 0x2a4c2c489ab1cde)) (q (w 0xe741d089bf118e 0x5a2c4c16902ce 0x269c71e8e3b1736 0x26fc29385291366) (w 0x38da71cc16902ce 0x51c2d885b501d6 0x38bc73289b30bca 0x35fc270870101e2))) (q (q (w 0xe741d084d71c72 0x16240b486ed02ce 0x26cc71f89cc9c73 0x1b844e4876b0eca) (w 0x59c70b84c909de 0x4e40b64e3d82d2 0x39c1cd810f182e 0x38e442988371c06)) (q (w 0x38e60b38e3d1356 0x17ac1cd849d002d 0x385c27683c1078a 0x14844d589a71366) (w 0x26fc380851d0a46 0x115423d8e509c7b 0x26fc2f585e509da 0x38842e480169c7f))))) (q (q (q (q (w 0xcbc636817102de 0x298c5398df10cde 0x1da44e489cd0dc2 0x26fc71f89b30ed6) (w 0x20dc7014e3f9c2e 0x17942c884fd10be 0x380e28e83a1073e 0x2a02729c4ab1ca5)) (q (w 0x1794701859101e2 0x3892701c39d073e 0xe741cf8a810b22 0x1da44e68a7d131a) (w 0xe52712c76b1392 0x18b41bf89bb17da 0xd8c28289b70ce2 0xb6471280fd1232))) (q (q (w 0x27244e68a7d131a 0x380c4d9876b0ed2 0x26bc71e8e3f1356 0x59c4df85891c72) (w 0x341a0b4c1690dda 0xe6a2c4c76b0ed2 0xc1418082e503e6 0x341e2dd876083e7)) (q (w 0x380e34485c90ec1 0x35ca712c37f16fd 0xdbc18a4d739ae2 0xcbc2c187429c73) (w 0x263e4c788629c7b 0x214a71fc6e118c9 0x146426e8e6f9c36 0x39c61ce83a10df2)))) (q (q (q (w 0x2732739cba31131 0x1c3438e88bb0de6 0x51273ac3a30742 0xae087819b0056) (w 0x39de0b48a791389 0x226273cc4a30bd1 0x181417a8e7b8f0e 0x39f61d1839d03c6)) (q (w 0x39fe28884810a25 0xe4c1cc82a31605 0x1be42814b03937e 0x2c0a740c3a1073e) (w 0x1fc41794b039caa 0xbca741c8bb1cab 0xe741d080fd1822 0x3a1607381469823))) (q (q (w 0x13c2743c55f1821 0x13ba744c4ef08ba 0x1fc0a64d279a4e 0x5a45e389c49d17) (w 0x3a3e5fe89729d1b 0x2ff2748c3ef0e8d 0x1442749c6f70c6e 0x383a74ace0f0b86)) (q (w 0x3a5e73b89c9196e 0x1d8a74cc7471c1d 0x299c0b983350662 0x120c70780eb02ce) (w 0x3a5474b8e991b26 0x3a5673b89c91366 0x5cc74bc3310ebd 0x142c3b389cd0272))))))))) (q (q (q (q (q (q (q (q (w 0x26cc73b89c902ce 0x142e74a84d10da2 0x3a6642988371b0d 0x14542e1848314a9) (w 0x3a542858e0f0b86 0x26bc73b89c91366 0x383e3b389c88a17 0x3a5a74ac0ed0a21)) (q (w 0x3a6e0b88e97866a 0x2c7a541c9bf1505 0x18c44d389730952 0xb1c5d54b1f8c5e) (w 0x2ff430a89730cf2 0x2c7c37b83a3073e 0x19347474b1f8ce6 0x26dc5418b1f0c56))) (q (q (w 0x57c6ab89bb0dee 0x384c4268b071d36 0x444d589c91366 0x4e44df8e950736) (w 0x26cc4d78e0f139a 0x5cc6ca8e94963f 0x2c7c3b389cd1d2e 0x2c7e4e489b3135e)) (q (w 0x3a160b98d951d09 0x1d74385869b0721 0xcd619783350662 0x356a747c5cf1d0a) (w 0x3a3c6adc19d1c1e 0x2c7e4d789b3163e 0x5226adcd5b135d 0x18ac3824e0f81e2)))) (q (q (q (w 0x138c4268b0717fa 0x26ec4b986f71c1e 0xea41f48ac50102 0x144428a86cb09a2) (w 0xe741d081391ab6 0x2b164d789c90aba 0x3c0b6810f028d 0x524209870a9ab7)) (q (w 0xe6c07380ed0a26 0xcd46ca4d5b9ab6 0x27243b389cd1ab6 0x356e254841e866b) (w 0xcd2747c6df0609 0x2c7c29289a7158a 0x27140b389af0a16 0x3a344d589b302d2))) (q (q (w 0xd1474343359cee 0x24645b5898d05b2 0x2041cd815d1ce2 0x1be453489390aba) (w 0x1464709884d1496 0x2b1631789b68a17 0x2b1447d82cd1375 0x269c2048405092e)) (q (w 0xe744df80650a16 0x2d5c2c88853106e 0x273437c8a691272 0x384c4268a4b1702) (w 0x4840a5839f0a32 0x384c4268a4b1d02 0x26ac19a89c90a32 0x5a44e289b31d1a))))) (q (q (q (q (w 0x26fc72942cd9cee 0x366474c84dc866b 0x15ec1cd89ab0022 0xe741d089bf02ba) (w 0x2f1c2c744058aa2 0x17942478457080a 0x142e74b8e851626 0x5c4d586dd1d11)) (q (w 0x5b470680e701da 0x13ba58fc9bf1232 0x385c2bd8e3701da 0x129c6c34b6b8dba) (w 0x17ac71b848f002e 0x138426e80f10aa2 0x20dc58f8b6b1356 0x29a442d885f1526))) (q (q (w 0x16cc49c89af0df2 0x26fc28585bb0b6e 0x142e4e4839d0742 0xc542a881210055) (w 0x210442687ff09ba 0x3a3c4c682d91176 0x5cc0878333065e 0xe741d08e270736)) (q (w 0xde438786f30746 0x3b401a402b9272 0x385c2bd84ef09da 0xae01589ab0dba) (w 0xae0158e2702d9 0x51c0738c170735 0x163a01ac02b0366 0x17a42478457080a)))) (q (q (q (w 0xd401585e5178e 0xae4e4850b139a 0xac01ac62b0e15 0x6ce55089a68057) (w 0xcce2d989af0a36 0x1d7c74b83851d09 0x2f1c36389ab0666 0xdbc1cb43338e0e)) (q (w 0x25cc44e8bfc880b 0x304c32688411376 0x1c1c36f898d05b2 0xccc4e686f30e1e) (w 0xe84015870b0c56 0x5a44e281670746 0xae1668e771392 0xe8c1d082d90d89))) (q (q (w 0x14420b3c70f0de6 0x331a0b4c50f00be 0xb362ae85251cde 0x4ec28a80550295) (w 0x1e46d885ea8667 0x542bf814b00ee 0x26fc2da85b102da 0x142e2a4813b0026)) (q (w 0x26cc166864b134d 0x272419989ab0a16 0x5c42f98b96859b 0xfc400a8e890226) (w 0x5a4289854907e6 0x4ec16686dd0992 0xb360158013137e 0x4f4199c3f10a29)))))) (q (q (q (q (q (w 0x16042be816d002a 0x29e4166413d8026 0xfc63db8802859b 0x52c36580550a25) (w 0xb34015813b0e12 0x142e02e8512859b 0x1c0c36486cb0c4a 0x1bdc4dd864107e6)) (q (w 0x5ca166c02b059a 0x2e456d45f3962e 0x5c42f2857f002a 0x2c5c74b8013137e) (w 0xac0098e970be6 0x16ec72b81728e13 0x17ca58fc0130a92 0x2c7c74b8709026e))) (q (q (w 0x2fca2f9c02b0026 0x191c4d3851f1c36 0x1c2637c83a1073e 0x14645ab8a771c25) (w 0x1b7436d89ab1392 0x16443848703073e 0x26bc2f989b31aae 0x30d46b645f3859a)) (q (w 0xfb438186c90dba 0x2d5a384c00d0c8e 0x2bec42784dd1902 0x1d9c28d81671366) (w 0x1b6c4c689ab1392 0x190438186df0dba 0x17cc4e68709134e 0xac1ce83a1073e)))) (q (q (q (w 0x36420b3c2cd135e 0x190438286c90d06 0x11ec25580148be7 0x1c0e2f285eb0a92) (w 0x4844b980770295 0x292c5838e811d26 0x135c28d8d7f109a 0x1c2609b81c28e0b)) (q (w 0x16e458fc0b90662 0x15ec00a816d02e2 0x151438289ab0aee 0x26cc00989bf0aa2) (w 0x26ec4d989bf0e06 0xb340b381b3135e 0x16ec6fe41b38056 0x1c1603c8dca8e07))) (q (q (w 0xd45fe4b6b8056 0x166c283885f1142 0x1be4096839f0742 0xd45478972806b) (w 0xb344d78b6b1272 0xd60d981671376 0x35474b82791505 0x273447d80b1019e)) (q (w 0x125c03285911272 0x28fc5348b49091e 0x20e442784030812 0xe7c31b8e931146) (w 0x147c37c839d0742 0xb4c05880d49507 0x1dc247849711f6 0x3284363870696d7))))) (q (q (q (q (w 0x2b142018831160e 0x2d2449c89cd16d6 0xe741d0839f14d2 0x20c628f86f90746) (w 0x19e447d82d30d59 0x100c30a848f092e 0x2b141d1839d073e 0x217c41b88a11c36)) (q (w 0x147c54189731062 0x1be40158035134e 0x59c4dd82cd135e 0x1dc12240358366) (w 0x6ce3708a9882cf 0x15340b842cd8992 0x44c5c742d38e42 0x20c6264854d8dc2))) (q (q (w 0xbca47dc37d071d 0x1b8c6f54a83868a 0x263471189b69533 0x1544732858912e6) (w 0x2b165498a49198e 0x2dae6638e651c5d 0x384428983eb134d 0x4ec3a185050d96)) (q (w 0xf2c24f841e9703 0x2b9a5c7c00d002a 0x269c03c8b8f07d6 0x26fc2a885451c8a) (w 0x387448c4b8f89ae 0xce41b18b9785b2 0x2e3c2c48b81131a 0x18ac5b58853182a)))) (q (q (q (w 0x1c7456288c70e02 0x1bb41d0876b1392 0x1524568816c8b13 0x38d4289851100aa) (w 0x4c2c489ab0992 0x1da44e645898276 0x52a2c4c58916d7 0x14ac4d38b8180f2)) (q (w 0x26ea2c4c13b0b12 0x1b445764b8f8c5a 0x27142c4802a95db 0x2e5c4c64589806a) (w 0xe8419c835d06c6 0x13f42c88d3a972f 0x2734562867110b6 0xe844df839f0ed2))) (q (q (w 0x1bb4562c5050a42 0x6440b84bf3972e 0x2d244e68de3065e 0x35fc49c884d1496) (w 0x2fcc2a885451c96 0x148400983a1073e 0x27144d78b8709ae 0x31b46dc87608323)) (q (w 0x272471083850dc2 0x2d242c889cd0ed6 0xe7c4628a4b09fa 0x148437683a1137e) (w 0xb440b34b879356 0x38cc0e1897300b2 0x1661c2862b026e 0x17240b88e3d0029))))))) (q (q (q (q (q (q (w 0x1c746f880590a92 0x1dac4e689c90dc2 0x26fc5c387010ed2 0x26ac29086ed0026) (w 0x161c3688ade80b3 0x18fc3804adf8a9a 0x2fce08c830a970f 0x5b4197854514e5)) (q (w 0x27243708df102d6 0x1643b4876b139a 0x16244d781911356 0xd44e2802b0026) (w 0x2dc2a4870880b3 0x31b40b8816b0702 0x15e43708743065e 0xb4c02c89b3137e))) (q (q (w 0x520c8c02b0026 0x15142be8171163e 0x292c53489390bca 0x1384540884d0b22) (w 0xe741d089bf073e 0xb4e28e80130dda 0x3f44c6835d1c01 0x24644df82d301e2)) (q (w 0x271401581911356 0x64602c89b3006a 0x1412169cda30bc9 0x6442c083631606) (w 0x1d0a0c8c0591366 0x16d40b645898da2 0xfc418a47098a92 0x311428241ad835a)))) (q (q (q (w 0x542c0832f07e3 0x16d42d8870902e6 0x1c2600989bf0a92 0x2c5c4df813d0bc9) (w 0xac0c889af0e12 0x210209ec0591366 0xb64179419185b2 0x1c0468f8dbc8e13)) (q (w 0x37a44d54a698c7e 0x29a42918529135e 0x154028807712e6 0x52a534c6ed00ca) (w 0x148c4d78a818276 0x3a044d74b0394d2 0x2a0a58bc1210276 0x263448c8a8385b2))) (q (q (w 0x13844d581190226 0x218c42d87871526 0x52c0a68b1701e2 0xe741d08a691606) (w 0xdbc197839294d3 0x48409b831502d6 0x1fc452780130296 0x246416c834505e6)) (q (w 0x3c408c8113131a 0x29a44d380790dda 0x179425389a89607 0x5b42bd8b178bd6) (w 0x4dc3b289cd1c16 0x4c4df8b03028a 0x2c0e53489a700f2 0x15fc727849d0029))))) (q (q (q (q (w 0x26fc7058b170aa2 0x26ac53489a71c62 0x4dc72e4b179606 0x24642b3814b0276) (w 0x1e458189ab162e 0x37f2534ca69134e 0x1d944e68b038b66 0x15442bd8d7e962f)) (q (w 0x4f453489c8963f 0xd44e280591366 0x16ec2f3402b8056 0x1661ae8aa8806b) (w 0x2a7209ec0150669 0x148c4d589af0992 0x134407743358a52 0x29a609a810705ca))) (q (q (w 0xcd619a8aad134d 0x1c0254ec63b0e01 0x123c2f54c358dda 0x233c41c8d87188b) (w 0x2ab44d38639186a 0x394219ac9b7066a 0x118c2438ca1802a 0x14fc4df86af0d5a)) (q (w 0x361e1548396998f 0x17a26d1c2bf047e 0x26fc09e4cc7998e 0x36e622b813d8942) (w 0x396254ec6ed1539 0x321c1cb835d06fe 0x36f64df82d11552 0x13f44d78c011941)))) (q (q (q (w 0x15dc6dc85e90b22 0x2a4c5258d7f0ad6 0x25cc54e88c7118a 0x26fc1cf89b71b7a) (w 0xcd42a886ed0742 0x24e409685069b7b 0xe7c60085b9135e 0x32826e5c5910742)) (q (w 0x372c2f44ca1937e 0x38a26e5cdb91942 0x14fc4d585e90a52 0x190c3524de38ad6) (w 0x148c33289bb134e 0x22844d785ff17fa 0x217c60084871492 0xe746e58ca110b6))) (q (q (w 0x17a431d86ed0746 0x26ba5fecde31b72 0x14a428e89a7162e 0x15dc58bc9c91356) (w 0x36f419a8bfd0afa 0x378e15186aa97fb 0x2ff64db8bfd12e5 0x15dc0a6807f0791)) (q (w 0x26ac4d781191882 0x37ae4d385290a46 0x12c432782d1198d 0x36f419a8bfd1bd6) (w 0xcce09d8332866b 0x52a5fec51d0e01 0x2c6c20f4cc780ca 0x388c4b98089136a)))))) (q (q (q (q (q (w 0x18ac4df84b1136e 0x1c046dece43134e 0x214c5498c15118e 0xe741d080f109c2) (w 0x37ae4d5898d0dda 0x13844298c151b79 0x36f64d5839d0742 0x2464706c581032d)) (q (w 0x36f43804e1181fa 0x38442708a93118e 0x1bb4015839d0742 0xcd46f589ab131a) (w 0x37ae70c84e09b7b 0x2462708c39d0742 0xce470880fd06c6 0xcd44c682d91b7a))) (q (q (w 0x16b409e4dbd9356 0x372a709c5eb0bca 0x2c7c2b7884d1496 0x3f448c8c051c26) (w 0x1cac45d4b1f8dda 0x2c7c2708e11109a 0x36f44e48765139a 0x1bb41d1839d0742)) (q (w 0x26ac19a898d05b2 0x16ac2d88ca0963f 0x372e3708df09b7b 0x37c62d687230a9d) (w 0x1d944e48aad11a5 0xac2658df1139a 0x193c4b94e11963e 0xb0c3468e7d0d5a)))) (q (q (q (w 0x26dc1e4813d1942 0x1d0c332845f18da 0x1ab2709c9bf0e7e 0x4f465085e1090e) (w 0xce4315850508be 0x1fc446282f30e02 0x384c3908e751aba 0x319470384eb01e2)) (q (w 0x1b8416c86ed137e 0x19bc09e85ea9c27 0x1b8470986d10e7e 0x17aa709c7651392) (w 0x2ea46508e178956 0x26347088e13139a 0x17a2708cb1f066a 0x1d944e68e138b6e))) (q (q (w 0x36e470dc9c91942 0x38442bc856b0aee 0x11f43b04b1f963e 0x132c6f84e1188f6) (w 0x15ac2bb8e1a9c43 0xd146084e1b8af2 0x15fc4e489191823 0x2c5a713c5510afa)) (q (w 0x2ffc6504b179c36 0x26bc7138b170ada 0xb6470d89ab0a3a 0x14a424e89a6962f) (w 0x15e42b689ab1942 0x15bc6504bff88ae 0x30444d38919093a 0x272422b85510a52))))) (q (q (q (q (w 0x15ac6dc4bff97fe 0xb6458b8bff1356 0x2ffe264850e962f 0x11e44d38523135e) (w 0x2c5c2f1847b093a 0x2cd44d845e3931a 0x27344d78b35825a 0x16e42db85b11272)) (q (w 0xe841cf85e30b22 0x2cd22f1c98d0dda 0x2cd637683a1073e 0x16bc608cb9b1941) (w 0xcd42f1898d162e 0x36e658f8523134e 0x2cd44e685ad1821 0x148c4d38db91272))) (q (q (w 0x2c7c2f1898d162e 0x17aa59ac591066a 0x272437084eb08aa 0x16ac4e68ca10eca) (w 0x2cd44d784c90b66 0x2c7c2f1898d162e 0x1b4439f4b35866a 0x1b8422a845909d6)) (q (w 0x32842658b0c9823 0x388409e4db99822 0x27243b289cd0956 0x178c59a85e11b72) (w 0xcd44c68b1f162e 0xde418a413d8056 0x210449c81210ffe 0x27343868a970a22)))) (q (q (q (w 0xe842678df10a9e 0xb64376802b0746 0x26bc19a898d162e 0x2c7c09e89ab0a3a) (w 0x178471d8ca08bc3 0x269c19a898d162e 0x26ac28e89af0a52 0x26bc6de8b1f027a)) (q (w 0x2c7c09e89ab0a3a 0x178e1f486268bc3 0x14a44d38b9b0bc1 0x2c7c58b813d1356) (w 0x1c2a09ec335131a 0x2ee44c643358c9a 0x3a4c44e8a4916aa 0x19344d389b712e6))) (q (q (w 0x304c4dd870b1542 0x27142f0c3a3073a 0x133c0b4413d827a 0x2c5e268853a9273) (w 0x35a58fc111028d 0x1a245bf409d813a 0x19c4650837f166b 0x29cc54d85830ae2)) (q (w 0x1ab26dcc6e1137e 0x88c3294dbd893e 0x52409d81f29c37 0x1e40a241f386ba) (w 0x1dc03f839a9c43 0x38a61fb850e9c4f 0xb0c1c18e110d55 0x1a244df873d18da)))))))) (q (q (q (q (q (q (q (w 0x38be2648cb69c23 0x160c6508e111b71 0x1dac4e689c90ae2 0x271409e89b30ed2) (w 0x2e3c3804ca18bc2 0xe441bf86711382 0x26dc54e897305a2 0x2a4c46386ed137e)) (q (w 0x32844d5852709ba 0x27341ce83a10aa2 0x26cc3b589c90ed2 0x2e5c2f089c5027a) (w 0x4f44d9876b1392 0x32844d585e1138a 0x2e5e0888196971f 0x30da650c2d501ad))) (q (q (w 0x30de2f089c5027a 0x1bb45628db91355 0x1da44e68c37171e 0x17844e2813d1366) (w 0xe7431685fe958b 0xe0c6214db98746 0x1c745628c6d1c23 0x26cc4df8769139a)) (q (w 0x30dc2f089c5027a 0x352c3508246958b 0x18ac31c89a70112 0x17fc4b989bb03b6) (w 0x29247118db90c0a 0x2b144d783a3073a 0x181633285e1138a 0x26fc3b48e251399)))) (q (q (q (w 0x271461b813d1366 0x1a0c5b546a18bc2 0x4f44d986710d42 0x1a862f089c5186e) (w 0x27344d5837f0d61 0x18b438087690a4e 0x231c33886a11376 0x4f44d989bf0c0a)) (q (w 0x17844e28c370dda 0x141446a89cc8c0b 0x4f44d989bf0ed2 0x30dc5c785e1138a) (w 0x3c473a8e548d43 0x1b8426484ef0e7e 0xd8c48c8e1d1356 0x26cc1d085050672))) (q (q (w 0x26bc61b8b8f027a 0x17844e282d9158a 0x46456b46058c0a 0x25cc71381f28d63) (w 0x29a454988c7153a 0x1ac44d585270056 0x18144c68c370dc6 0x26cc5c78ac5135e)) (q (w 0x7ce2f089c5027a 0x2e3c0158369172d 0xda6302898d186e 0x18e42ff86650d41) (w 0x214c60a83a3073a 0xda448c855f1afe 0x1b8c35889ab0a4e 0x26bc302898d186e))))) (q (q (q (q (w 0x4f44d98b8f158a 0x35b2350c5e1138a 0x4541cd83eb0c9e 0x389c35089a703e6) (w 0x2a4c4638a9d12e6 0xda448c855f1afe 0x29a435889ab0a4e 0x26dc302898d0dc6)) (q (w 0x271409e89b30056 0x26bc61b8b8f0bc2 0x133c288402b958a 0x7ce258841e827b) (w 0x2c9a1b4c8c70e01 0x192c5c4439b8112 0x15e437084ea8bc3 0x1a862bc8a628c0b))) (q (q (w 0x1ac608c86e5060d 0x269e01880390291 0x1c2a4dbc4330b9d 0x2240a549bb8c8e) (w 0x29a65248368937f 0x27ca562c5b30eb5 0x2b5e4f08a030a36 0x105c6b8845f0795)) (q (w 0x2e3e52e831696d7 0x5400880171119 0xfcc6bc4c3793de 0xc0a6bcc5150a22) (w 0xaf45514d7f85c6 0x85415f82449547 0xe427483ca857f 0xf4c11284088797)))) (q (q (q (w 0xddc55d4db998b2 0x3fc3bf4e1d86e6 0xcc40b84e2381ee 0x127425380149c4b) (w 0x38c652e83149c4f 0x1cfc142832d04c1 0xb411e4e338e86 0x133c6c54e37806e)) (q (w 0x389671281bc9b17 0x7aa71dc4db0e11 0x1df43e2812f1972 0x140a71ec7e30fbe) (w 0x201452583170096 0x390e09788d1118a 0x318a722c46907bd 0x29840968803109e))) (q (q (w 0x12f446b4c638df2 0x392e3b2896a91af 0x74c727c3b30c05 0x1da44b74e5183b2) (w 0x32fe3328cbe9ca7 0x3956083811510e9 0x257a72bc5910ec1 0x1b9c375896f1a1a)) (q (w 0xfa45bb89649cb3 0x21d272ec1d5079a 0x16dc4d480170022 0x98403b8bae9ccb) (w 0x20f4151813b0296 0xc2c1cc83931caa 0x20f6371896906ba 0x254c737c63b12c5)))))) (q (q (q (q (q (w 0x33840908cc69ce3 0x234440287d9062e 0x254c53a895d17fa 0x1be437181d703aa) (w 0x29e44b5883d12be 0x1c047028316907b 0x2a8a663c1d703aa 0xd741cc82371afe)) (q (w 0x18ac41e86e312d2 0x20f602c883c846f 0x107c5a08e551c29 0x12c404482bf11ce) (w 0x18e4316895b12ca 0x29e44b586e312d2 0x39c44b1883d046e 0x8de53c896b107a))) (q (q (w 0x4400a801710e9 0x35fe3718706907b 0x2dfa70acbc712b9 0xb446b24e558d06) (w 0x1b8c4b4835d0722 0x1da44b789691ac2 0x8dc4b08d7f12d6 0x359633c8e56846f)) (q (w 0x7640eb84bd1081 0x395e1ac837e9aff 0x317273ac1191731 0x1a0c5a34c5d899a) (w 0x321c5f48b749cef 0x1d944b78be99b9e 0x25ac11b896d12d2 0xd1448942379772)))) (q (q (q (w 0x75c078811305ee 0x373e11b895503a6 0xef273ec2b50731 0x1430186010cce) (w 0x25aa740c1d903a6 0x3a16315863b1712 0x3a047428b9912a5 0xbd408187a31042)) (q (w 0x2400281d7068a 0x292411b895503a6 0x256c4ae8aeb1b9e 0x74c0eb896305e2) (w 0x16575823712aa 0x2616886450489 0x331c31f8aa912a5 0x2f1c4b585231cd2))) (q (q (w 0x373c00282f10672 0x2554575895d03a6 0x36f2002c1d7046e 0x18e44b147a38d12) (w 0x373e39582f09b7b 0x524740c121062d 0x259412188750212 0x107c4b183c50c5a)) (q (w 0x75473880890962 0x90e315823703ae 0x25726decdbd12b5 0x1dac4b087ff0486) (w 0x3992121c0051b7a 0x17ac2f485770ad6 0x148c4b7895b0962 0x1dac38089610eca))))) (q (q (q (q (w 0x231c4ae89690486 0x2f1c4b54005800a 0x3942002c95d000a 0x258c4b28c591612) (w 0x754325864112b6 0x1438582438c56 0x25bc38189609ccb 0x4b449987650ed6)) (q (w 0x754732896b062e 0x376c27e4e8583ae 0x20541d787e1079e 0x1cbc4b7837b09ba) (w 0xbc4386870f0e22 0x1e1c5498d7f1496 0x1c0446888c7118a 0x4b4742895b1b7a))) (q (q (w 0x14746ff831706de 0x75c0ea8e6512d6 0x255c128824d03a6 0x12f411b895512ce) (w 0x373c6bf424d800a 0x75c12687ff15d6 0x1411b895503a6 0x9361b78dfe800b)) (q (w 0xad407e8b291225 0x1f643c38ca305ea 0x74c7378bfd11a2 0x25540eb800512da) (w 0x31446ff4251846e 0x23443c3881585e2 0x25540e981d717fa 0x398c4894957846e)))) (q (q (q (w 0x259e11b895516a6 0x9361b1824d0725 0x18e46bfcaad12b5 0x3f426f855112c6) (w 0x259c4b0824d1226 0x255c4b6823712aa 0x1474002825112a6 0xbc2126c4bd149e)) (q (w 0x244a128c8d10f0e 0x15442c084df01fa 0x2bfa4abc23712aa 0x9344b54aff8672) (w 0x259e4b38e70849b 0x2a8a6bfc63f1afd 0x254c59483930662 0x25844ab81971afe))) (q (q (w 0x244c078896912ce 0xbc438080fd0672 0x9343f888c505ea 0x144b681d303ae) (w 0x147411b8955097a 0x75c40a424d92d6 0x205611b895503a6 0x20524abc3390721)) (q (w 0x93442b88050f0e 0xdbc15a8956849b 0x1e1c6ff8ca305e2 0x74c0eb88050fb2) (w 0x93240ac23712aa 0x90e126870b0486 0xce448985810e85 0x75c17a82f101fa))))))) (q (q (q (q (q (q (w 0x93611b895503a6 0x25b24abc6d109e5 0x328a4b3c00514f2 0xce415a82f10fe6) (w 0x74c0eb8393072e 0xe4a3f9c23712aa 0x20f26bfc2f10672 0x179460885b90b5e)) (q (w 0x30464b485790bd6 0x74c0eb87871afd 0x25ba6bfc23712aa 0x18b43b489651caa) (w 0x258c6bf88d10e02 0x25b460889610a42 0x25ac121895d000a 0x24cc6ff836f12ce))) (q (q (w 0x75c0ea8317025a 0x15e42c48c649267 0x39544b245898dc2 0x258c338862d06fe) (w 0x1c043b4896f1536 0xce42c489610a42 0x231455782f101e2 0x24cc3ff8a4f15d6)) (q (w 0x1b840e9896903ae 0x144b6824312ba 0x8dc4aa896712d6 0x179423d85ea800b) (w 0x181422f80150487 0x424368871f10ea 0x16246fb8743022e 0x15e437089690672)))) (q (q (q (w 0x24ce38a88408b13 0x3942002c6f90009 0x1bdc40a49678c7a 0x256c4b289671132) (w 0x18ac325864112c6 0x385419a89530e16 0x331c7458e70902b 0x4ec09a88750dda)) (q (w 0x144af81470242 0x2ab24b3c81512d6 0x25844ad8c118b02 0x244c4b385270a52) (w 0x75c17a80f101fa 0x255440a896b03a6 0x259e370895d046e 0x394241ec9691079))) (q (q (w 0x319640a896b0c72 0x331e40a8c3512d5 0x18b44b28d0d1ca5 0x144af8527198e) (w 0x3a02663c81512d6 0x75c0ea853b1cb2 0x20544b5800512be 0x31da6bfc6cb0d92)) (q (w 0x259431686031cba 0x7640e984b11afe 0x20544b5800512be 0x31944ad8cc712c2) (w 0x293c5838c15118e 0x259c3f887f715d6 0x1b844ae89630d92 0x258e19c8caa92b7))))) (q (q (q (q (w 0xc5a58bc135162d 0x75c0ea81210dda 0x25aa632c81512d6 0x1fca63bc8151cde) (w 0x19411547f386de 0x2004655c1490faa 0x1fcc5468b4f01e2 0x8dc4aa81d303aa)) (q (w 0x31dc40a896b0dda 0x144c24080168fe7 0x3a242b888751af2 0x1dc03f84c909de) (w 0x3c407e814912ba 0x2ca44898405151a 0x7543f9895305a2 0x8dc4aa81d312d2))) (q (q (w 0x20544b5800512be 0x101454647f392b6 0x74c0ea82d11726 0x20544b5823712aa) (w 0x1d3c5bf896e90eb 0xdbc58386170cf2 0x75417a8a8d0fe2 0x25540ec81d303ae)) (q (w 0x20544b586ed046e 0x331e3378a9a98ef 0x1a242de8c6d107a 0x25a45bf8c990d16) (w 0x185a6bfc00512be 0x33843e78b070e9e 0x7640ea814500ca 0x20544b586350dda)))) (q (q (q (w 0x33846bf896e99c3 0x18d463b80f106de 0x1a9a63bc81512d6 0x185c15a8679197e) (w 0x29243ea88a11946 0x31dc5a787ff1002 0x259443a89530c6a 0x7640ea86ed0fe6)) (q (w 0x8dc4aa881512d6 0x332c6bf41d592b6 0x25ac4b4876912de 0x365470641d9902a) (w 0x3f4390871f1226 0x25842c4895d049a 0xbc4078833903b2 0x31943ff8aeb05ea))) (q (q (w 0x75c4ad81d50272 0x2554002895f03a6 0x15f41f841d5846e 0x1b4465f8740849b) (w 0xbc44b385110672 0x20143c38a4918ca 0x74c0eb88d1118e 0x8dc4aa800512be)) (q (w 0x7621f8c1d50c56 0x25bc3708d3b06c2 0x1c04293876912ba 0x20544b5896907e2) (w 0x25ac37681d50c56 0x2d4a1f8c961102a 0x2bac57d88c719de 0x75c07e82f50ff2)))))) (q (q (q (q (q (w 0x255440a896b03a6 0x12dc2f441d3846e 0x15f42b6883c83af 0x257c1f885e51802) (w 0xd8c5774237800a 0x16264b488d487e3 0x1b844ae852703a5 0xfc4489858903b2)) (q (w 0x25bc2de85c3107a 0x25ac002895f0ed2 0x8dc0ea862b102a 0x15f470b41d392da) (w 0x16c42d5883d03ab 0x25b411b81d312c2 0x13b20e9c00512be 0x392a0ecc19b08c2))) (q (q (w 0x349a11bc1d3102a 0x1a0c1fb4461822e 0x1c8c6c589390eb6 0x17a460084ab107a) (w 0x1dac4b085b31bfa 0x25bc0e9881512d6 0x16002895f046e 0x201a0e9c3390731)) (q (w 0xe8c3f442378746 0x11061d184408b13 0x20ea2f8c3a30be1 0x6dc02b43a38746) (w 0x6de22e83ca80af 0x2dda1e5c6db1535 0x18b468e47e98c5a 0x201e16a8cbc8fe7)))) (q (q (q (w 0xafa40ac6eb17f9 0xd6c5cb42bf8c8a 0x20f62b888d29077 0x33a23bdc0f30ef5) (w 0x1b9408648758c5a 0x234e28d88d6821b 0x2f4a46ac4a11b61 0x1b8c64d48d78dd6)) (q (w 0x254e37a8bb29227 0x35424aac6f91c85 0x18c41b2495b8dc6 0x257637c8b8e86cb) (w 0x17362e684390ba1 0x4322e8c6311a71 0x10d46a3410d899a 0x25862b18ce292bf))) (q (q (w 0x235a46ac4b111a9 0x18ec50a48d78a3a 0x156c21649658c6a 0x17bc1b549678aa6) (w 0x25a600b8d5286d7 0xdaa4b5cc271ba5 0x25b6374862d14d2 0x237c5b4896311b5)) (q (w 0x1c044638a931492 0x2c3c46349638c72 0x36c6728b3e92df 0xbd4178828f063e) (w 0x1e1c5a783170452 0x1bdc16c88050fb2 0xbc2534c0050412 0x1e1c534822904ce))))) (q (q (q (w 0x29a610482d90fb2 0x339c14d87790451 0x174410486f70c62 0x339406d877c8ef3) (w 0xbd43018317004e 0x1f3c5758a49149e 0x17bc01582d90fa2 0x82431881e30dee)) (q (w 0x7417a4b0f800a 0xac16c878714d2 0x1c44260884294d3 0x113466a877d077a) (w 0x18044de801f0802 0x10c53488990c06 0x229c587822b0452 0xac3f187991046))) (w 0x8243188619193e 0xb643bc85ef0dee 0x142e8865703c6 0x114f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,35),(4,127004935766152),(5,14794586003383372529668),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(21,67),(26,1148541614803255455),(38,130868802688602808906743815),(43,122607224676495),(44,16980025513),(78,7674768869354344947848),(83,3189150858733221330172583010611119795462086660),(85,26125523834744210752942738446213621525698821931025),(90,1040449725315408017),(111,10404368998033204142103),(113,130869245464505973024653331),(134,117111411613843),(142,959382182841196677),(158,122060489285782),(173,10404369007379187195922),(179,1044931881915957383),(180,122060220809351),(188,160630060596891669320068071977207424327702),(199,9002970478057132032134),(200,15385134061506068627509),(202,544759511306613043529272934533),(209,703177749932507118923143110676),(214,292182261315732151377418469398),(217,1139527817807634633),(219,14832672917),(233,1441853),(234,16980385997),(235,15101313169),(236,8117526769116613157012),(245,10773348923201055662084),(246,10773348927599370608644),(249,1044958822098567304),(264,10847144907794660253702),(283,222108194734179),(289,15101296847),(294,139103322087612),(296,1697890048424689700),(297,14794766160564486242338),(330,1396180759026720783),(335,130870278536229392593764366),(344,9408839381174497566870),(351,127005338443912),(356,128655344148625),(358,1139528917520589001),(361,846818997065652296494661386310),(384,103366241058964),(388,9335151479123860553876),(389,16980025492),(392,170428463366166),(396,1396180759227973654),(404,1270082716897075218),(405,124826092160020613624643610),(409,122060220784775),(410,2039977),(425,1053946228801650845),(427,1139539361270186141),(434,3800484180132679155720),(436,1873563973359304792),(437,107598235332395619655786537),(446,128655679651999),(447,140203437580460),(451,9408893446913168605343),(461,13490266278),(465,216060880781411),(466,108311694327940),(467,109411205955716),(468,116008275722372),(469,124804368744580),(478,11953868503918762827780),(479,11953940561512800755716),(484,112163609419908),(485,1148557009912430780),(494,12027664488512367419398),(495,12027736546106405347334),(496,12027736550504854511622),(504,16980222109),(506,963883583378350214),(507,1035941177416278150),(508,1035945575865442438),(514,1441855),(534,15053020595190753755202),(536,112709740839044),(539,113809252466820),(542,120406322233476),(544,224307217989731),(548,37480722203630075017445425),(560,623995532539951397781544075397),(566,108203214755541699263078479),(594,70730204196258027646017668),(617,9224371956933029240979),(618,981902380739747986),(630,120960574849172),(634,1139540462862508180),(639,12617996333166656798742),(642,139104060407996),(645,968389381894496391),(667,12544213862120780636180),(669,1040449725517078678),(670,8376937252090876889603288491859989),(678,139102516822173),(708,218259904036963),(742,1144037465621446814),(744,1612349146651205673),(752,16711852233),(753,8781695141207319584934),(760,213861857525859),(761,17114800359),(770,1139534415078768836),(782,1076488417469587590),(783,136904701436071),(821,1639370194458083372),(822,1639378441399271468),(827,138554371571884),(830,2576140873485644109582156943425570),(831,1648378493358686254),(832,1648386740299874350),(841,1144045712428351662),(848,1148557009039925461),(856,117110136520868),(857,1693419987324919896),(866,15790962431127678763058),(897,140202833682591),(898,13490184327),(900,169328817643540),(909,14905536733288342437946),(930,134152566751389),(931,1148536116574019782),(952,14351864145614343290884),(953,1134975279375392805),(954,14499438098204019703812),(955,14647012050793696116740),(956,108202661339679548613402660),(957,124824616379946375282081811),(958,14942159955973048942596),(959,15089733908562725355524),(960,9924825742699498405954),(961,1032474637598514425730978979908),(962,3514653),(963,3547445),(964,38386973855493776128655380),(965,129660319644891343849947155),(971,3547409),(972,14352044302795457003554),(973,14499618255385133416482),(974,126941269622481847775969294),(976,3252501),(977,1148545462221480112),(981,3350811),(982,1866130252360779871084523250941964),(983,139104663568468),(984,3547421),(985,3383583),(986,108203214782563847118823462),(987,3514655),(988,3547423),(993,3219749),(994,3252517),(996,3350821),(1001,2892073),(1002,3481897),(1003,2695465),(1004,3547433),(1005,14352044320389790793794),(1006,14499618272979467206722),(1007,14610298719827390726178),(1008,14794766178158820032578),(1009,14905446625006743552034),(1010,15089914065743839068194),(1011,14942340130748496445506),(1012,13208413748962578186278),(1013,32038674262801896899362832),(1017,13208413752811003355174),(1018,3121461),(1021,109956867596293),(1022,2924855),(1026,3547447),(1027,140200350310545),(1031,3350845),(1034,1693419987324821589),(1035,3350847),(1036,129202415255684),(1037,3187015),(1039,3252549),(1040,3285317),(1041,3318085),(1043,3187055),(1045,3252551),(1046,3285319),(1048,139102651064477),(1050,3449161),(1051,3481929),(1052,3514697),(1053,120958427046042),(1054,139102919499976),(1055,14610298737421724516418),(1056,15385134061506068627506),(1057,15938536383717355175986),(1058,14757962780698666025018),(1063,3514711),(1064,12581242475300793319484),(1066,2535551290943898797158613677056029),(1068,73751153519580166237618308),(1070,117658348609669),(1072,2109625641027444646753116438708246),(1075,15053110685878018850874),(1082,4464598511229095051300),(1087,3514721),(1088,3219821),(1090,80273342496875),(1091,756685010740740136),(1092,80273342496868),(1093,900800198816596040),(1094,954843394345042004),(1096,2810167),(1097,3121509),(1098,59489889687644719326815724927050891286),(1099,63140865368410444705342629295335899156),(1101,2941225),(1103,3449191),(1104,3481959),(1107,108202661339683947062591529),(1108,1134987379439861884),(1111,1143994578694602878),(1114,963850593599782998),(1116,3088727),(1117,15237560108916392214578),(1118,1035908187637710950),(1119,1008886589873487968),(1120,810728206269186100),(1121,657604719426961424),(1124,3449209),(1125,102763306898245296610058260),(1126,3088743),(1129,31133566489239492302766102),(1130,8634089656273023074441),(1131,36573474445607390108893204),(1132,881506399244266231986032812052),(1133,107598382910851808959569961),(1134,3416445),(1135,126034354072493372836585513),(1136,12617900199),(1138,3383679),(1139,127008694149255),(1149,1053945678710276255),(1150,109959283810345),(1161,1139531664621740200),(1165,94569275629705),(1177,126035202699298451896287282),(1180,122060489285767),(1181,711649014467035166),(1193,1022571721747150195846537592854),(1194,13909241396178469666823),(1195,9261364524271848161428),(1196,9002826357370625622153),(1197,9335178529859219923118),(1198,103374594981763243682611222),(1199,140203236368585),(1200,126035128849273411341033549),(1201,344385862291000395595849876993720094990377),(1202,126451958226985),(1203,123314344747336099095494722),(1204,8634058124478226407589),(1205,1035937876733272169),(1206,36573806527533662142373929),(1207,113944505508479128345944084),(1210,1117012568181407864),(1223,1544799547535278102),(1235,13221675141),(1236,9408893443614701092999),(1238,9335178535360200933549),(1240,1396185709312122911),(1242,1013420430365892744),(1243,9371954918370355814558),(1244,954873080286224471),(1245,16711999689),(1247,13490266262),(1248,1148547662855143593),(1249,122407650373614628820762655),(1251,1116972980930379896),(1253,1144024264971296837),(1255,1144024264971591785),(1310,954873080286290009),(1311,103366958043230825345597513),(1312,103366958043227526810714191),(1313,1008923978503233625),(1314,8634116660276118233255),(1315,103367511432038939215175702),(1316,3416421),(1317,3383639),(1318,103669226351082535891025928),(1319,3383607),(1320,3456788386828941772213592664506104151971774468),(1321,131401304367238),(1322,140203706269907),(1323,954873080286355540),(1324,837756402579759253),(1325,8302039248048467902494),(1326,12617996333166656643094),(1327,1396180759832076310),(1328,1396163717401845791),(1329,1148557009039884501),(1330,12544200349122673844244),(1331,140202162667679),(1332,71951726636971403119211589978250575881),(1333,1013428127551529110),(1334,9002970490153102114949),(1335,134702322122872),(1336,108203214782563847118823494),(1337,1148557009576755388),(1338,9335151503315465314472),(1339,2810197),(1340,2072825),(1341,1148505326489878670),(1342,140204712886453),(1343,2892119),(1344,14429520007),(1345,1387177408263856148),(1346,64987179143083960426365063),(1347,140204511576223),(1348,2941271),(1349,2548021),(1350,4464391318154217029652),(1351,16711753897),(1352,13134550210373355077668),(1353,3416405),(1354,124522938512046053061689376),(1355,123709488251039),(1356,140204713001141),(1357,1148557009576886460),(1358,1693419987123503145),(1359,1008872844031746144),(1360,2040009),(1361,128655344148649),(1362,954868135906754644),(1363,990909029768831124),(1364,1540265),(1365,841892317396766186440424194068),(1366,15101296841),(1367,169328347742228),(1368,136905640345652),(1369,1116974629257904180),(1370,139104060145843),(1371,139104663273524),(1372,1143996227424780340),(1373,2150158270771006118241827568320546),(1374,140203773083820),(1375,140204713042109),(1376,1103491867922202676),(1377,140203437457580),(1378,1148555359906701527),(1379,12752224425),(1380,968384434159108228),(1381,1139548159443902652),(1382,139104999932085),(1383,17114202271),(1384,117108525678728),(1385,134704604430486),(1386,3088693),(1387,9298122900031526633561),(1388,8117382629735120470044),(1389,1148541610709139598),(1390,12618117933655130808342),(1391,139102516584605),(1392,139654620700759),(1393,76473561155696537263022254),(1394,1139527817807241364),(1395,1044947826982305928),(1396,1053947328648847525),(1397,3416373),(1398,139102986592444),(1399,139101979771037),(1400,2793781),(1401,1535756613347213332),(1402,217903139613466041255649902612),(1403,2109620692289638961272484285153300),(1404,128150748948012475185659933),(1405,3514709),(1406,127554691563656),(1407,139102985756733),(1408,13909259411126936551444),(1409,140202833797321),(1410,1013428126947205270),(1411,3383655),(1412,2941285),(1413,107900983300638041969311782),(1414,9335052421375286984858),(1416,1148557008301629628),(1417,140202833739935),(1418,1144019321397502110),(1419,127008023060627),(1420,123709958095055),(1421,1053966021823094981),(1422,1556649),(1423,12147990678),(1424,703187724824897537175839735820),(1425,1071984266475577509),(1426,1071967223843987592),(1427,110512261349512),(1428,16979984541),(1429,1013428127752904902),(1430,959379434061930644),(1431,7822320306140880773172),(1432,11400556238304780271652),(1433,10537205893),(1434,140204712779966),(1435,1387154318989631508),(1436,2892105),(1437,140204713033950),(1438,2150145892881844370974053398265860),(1440,1139539361270243502),(1441,169328817643556),(1442,2150183033198643116711202311913476),(1443,9298230998519359340716),(1444,103367843486943064869191750),(1445,103064763441275221303656456),(1446,1139531116677685405),(1447,1396180759832076326),(1448,89464348029142593159110694),(1449,102762273731957281459183645),(1450,107598124629397786098835497),(1451,12617996333166656921670),(1452,8781695134059420057773),(1453,130857454665901),(1454,11474298200596664598550),(1455,9298230998519359602892),(1456,140204578291884),(1457,1544799546729873430),(1458,130857454403693),(1459,128654672912541),(1460,102762421323925919114084425),(1461,8744801642614070255814),(1462,130857454403665),(1463,810694667070382132),(1464,900818887225417780),(1465,1396180762315178022),(1466,128655545508014),(1468,8117414155483744444549),(1469,1121531005711491109),(1470,26599578134324323012624406),(1471,140204713033918),(1472,13490110599),(1473,89464237222577360865640456),(1474,936828446616682629),(1475,13872496543861586862121),(1476,16712007893),(1477,13490167941),(1478,2548009),(1480,8117553784115361456276),(1481,1228821),(1482,12544457057050414456914),(1484,13490266260),(1485,123709823754441),(1486,1144030861974052948),(1487,1144013269788008500),(1488,3210012724991264808980),(1489,15975348768584749072420),(1490,1098996520874180756),(1491,2924887),(1492,140202833838287),(1493,130857454641328),(1494,97318054699140),(1495,1098981675722252456),(1496,7748766872050519959116362566647870),(1498,128655612616849),(1499,102763306745121808962527252),(1500,2039989),(1501,140203437555857),(1502,900818889641631796),(1503,102763306749625409193877524),(1504,1071986468787396784),(1505,17613853160286055090968586459025743899),(1506,1013420430366113928),(1507,2040021),(1508,16712106215),(1509,123709756727494),(1510,7221379649562506678158902086107156),(1511,1148546560659202196),(1512,9372062948129113825311),(1513,292182262422707962826025254932),(1514,103915996954748),(1515,128655545450653),(1516,1148555359033999519),(1517,139103925870760),(1518,487341176321185540725606491530273262977062),(1519,1134993975838171159),(1520,136905574113481),(1521,103065279950113134065795094),(1522,31133234447846165530722324),(1523,134152566751365),(1524,17114677429),(1525,139103322087625),(1526,140203437908145),(1527,2535603289261842429467073706270749),(1528,136904970149960),(1529,16980287669),(1530,15705014431),(1531,102765335886969917013393428),(1532,15101313231),(1533,123709488234655),(1534,13872496543862660718677),(1535,122060220833990),(1536,15101255887),(1537,123709018448029),(1538,15101173917),(1539,123709958086813),(1540,123709756727453),(1541,1148555909729329329),(1542,103670001114336381075226653),(1543,9372081014208897974367),(1544,139103322054813),(1545,2040039),(1546,3481957),(1547,1228933),(1548,12752117927),(1549,128655008456849),(1550,128655478218897),(1551,13909268418326325411862),(1552,75564874335441879278280861),(1553,103366240837765),(1554,8117414171977157157012),(1555,1035937873579024425),(1556,1540269),(1557,95668787273879),(1558,105014636109975),(1559,1135023662853726292),(1560,1135017065582633065),(1561,1135017065783959624),(1562,206716307046488),(1563,981901280825409620),(1564,9371792768440791842974),(1565,9408911461310067622054),(1566,99139185693987379016704008),(1567,140204511650014),(1568,118211795779765),(1569,140204511314095),(1570,15101296721),(1571,25942836127355921462632720756362311845709443399697),(1572,1013430327111630998),(1573,15839396015),(1574,812120101089506725772176728081),(1575,1540159),(1576,516157),(1577,138554236723321),(1578,138550612820088),(1579,140204511314031),(1580,13208332683068834390054),(1581,140203706368177),(1582,959377233696587923),(1583,17114202287),(1584,128654673019039),(1585,28412966877258715729666079),(1587,860283745827127432),(1588,15101296735),(1589,1144013269788205108),(1590,139103925936302),(1591,1135006070667681844),(1592,102763306749625409194074141),(1593,1135011022027219100),(1594,1098981675319574661),(1596,9002970490149545255045),(1597,1098995421160833157),(1598,846786653983331405525146026057),(1599,136901277941812),(1600,15100272733),(1601,140202632265900),(1602,14315051745353585434628),(1603,1482925),(1604,1035914782559625239),(1605,1135017065582338117),(1606,7896021713497137275014),(1607,11275640973),(1608,8117414168679226253460),(1609,1144050653183541345),(1610,8458230324885248585012813404741700),(1611,17614360195764927671581866039235985412),(1612,140204712902846),(1614,138003139313814),(1615,1612345298226110505),(1616,114358941221000),(1618,1396180759831822355),(1619,3088681),(1620,12544222869320035377220),(1621,128453903023866384885268516),(1622,77078171589914098054824056),(1623,1022575349041144902542183407666),(1624,1139544860908814523),(1625,140204712902815),(1626,140204712845471),(1627,1148536116574019785),(1628,11437512777946494058503),(1629,1144034165945630846),(1630,140200350449823),(1632,311992928758700115104102629406),(1633,1098999269653364757),(1634,968387732626989206),(1635,1148557009576632508),(1636,1148557009576493229),(1638,37480722203628425615786028),(1639,841876000882869249504308797522),(1640,107598382910851807147368453),(1641,1040453574143393993),(1643,207996898847158477818943389702),(1644,1603340298196131876),(1645,108203214755541697383784486),(1646,170427591024662),(1647,11437512777947031134246),(1650,108203214755541699262603271),(1651,108203214755541699464142895),(1653,886400735277397600364078424137),(1654,103915996545052),(1656,9298163434072474353694),(1657,11953868506667541897220),(1658,11732696752056516853790),(1659,1148545463832150192),(1660,13134568226422474448964),(1661,140204713017525),(1662,13134550210374026240036),(1663,307042075775525141743355133986),(1664,990891432280555627),(1665,140203236507838),(1666,134702322122836),(1667,1148548761964232863),(1668,8781695141208057897161),(1669,1071983720075550921),(1670,1148544913740849353),(1671,13135104156977221902372),(1672,107599010100150315084259364),(1673,108312969494662),(1674,881451090740431394915691765796),(1675,89464347758918367367462917),(1676,1053962173398220900),(1677,1040449725718405270),(1679,3088713),(1680,1148545463832068262),(1681,139649856028688),(1682,1603340298196131908),(1683,623995532539951397781544075412),(1684,1616858794599186520),(1685,140204712566957),(1686,981897982155833444),(1687,981902380337037398),(1688,9408879931166014644392),(1689,77078171553884201188122744),(1690,12544200351321898524740),(1691,9335169515514481582200),(1693,140203437834412),(1694,6530611328384835592200),(1695,126035128849273411609174061),(1696,812120101569158100485777981445),(1697,1148548761763111110),(1698,1148544912331448496),(1700,1040453574143418569),(1701,1040449725382860936),(1702,1117012568382709880),(1703,9002970490153035006084),(1706,604185469375452828278034333844),(1707,140204444541150),(1708,2941239),(1709,1044947826982289544),(1710,15704998065),(1711,15772401790),(1712,1148557008905429173),(1713,1130537659036631188),(1714,140200484135007),(1715,999917328870326343),(1716,13208337187768711561257),(1717,107598382910851810973065293),(1718,8560244123836441755780),(1719,8560329705973257404550),(1720,1044949476249747589),(1721,8560244127685135638726),(1722,7674750867053080666247),(1723,11437981243027986300966),(1724,1040453574142902404),(1725,140204712829133),(1726,107599010100150317097787465),(1728,130305551278212),(1729,11437512807084156174343),(1730,1765480330611507246),(1731,11812593831),(1732,9150566960191495512184),(1733,140202431144134),(1734,1071983720075436230),(1735,1148544913740734662),(1736,1121527164670107874),(1737,122608969900183),(1739,123709957988553),(1740,123708951306399),(1741,1035950524204638342),(1742,7416406361532837953576),(1743,12147818629),(1744,13490364549),(1745,127555094257828),(1746,64080447947945132453707920),(1747,15827720793143261036564),(1748,1134999473597915176),(1749,812120101569158107083049582600),(1750,1035941177416278153),(1751,69521536631063728872407177),(1753,15975150612950527803412),(1754,15975623494759893843988),(1755,1134999473195065384),(1756,487338849888236706186831970438570788069413),(1757,1148557009576870078),(1759,9933299845),(1760,136900472963112),(1761,1144006672718241832),(1762,950370032092782724),(1763,6678527591384127406120),(1764,69521167673658758919274630),(1765,140204712829085),(1766,10671497351),(1768,12618117933655130808351),(1770,1212551),(1771,1116985074954018856),(1772,2028429149014349121198275170451460),(1774,959370086871089300),(1775,2393557093766823631470800968851478),(1776,103367511432038389325045791),(1777,1071986467646464175),(1778,990909029500035205),(1779,17115859209289541455071325853751853129),(1780,118211795796118),(1781,217903139613466045104142041108),(1782,130857722839121),(1783,103366958029716727928528918),(1784,9408852908469007302810),(1785,1148546562739396765),(1786,124523196739434889154707464),(1788,1062977070509400240),(1789,102762421346446116274118676),(1790,15101313225),(1792,1053945679045681300),(1793,140201625632927),(1794,3088695),(1795,1098999269653364869),(1796,1121517267790217349),(1797,15101288603),(1799,10067443733),(1800,17114808495),(1801,140202833739983),(1803,15101296845),(1804,1535760461839351828),(1805,1117020816129196073),(1806,2576128490155799620174094440693794),(1807,140202632265903),(1808,110510986133639),(1809,123615801299355078483943430),(1810,549711270947250233615007760526),(1811,8634089656273023344775),(1812,69521425950599287018160262),(1813,8781695141208057831625),(1814,9408884439714182586569),(1815,1148536116775346377),(1816,846844682976075229936818307094),(1817,76473782561669116780339374),(1818,140202162692255),(1819,792726454291046533),(1820,1396220895764561942),(1821,11363613230904304435253),(1822,231980319633811849511895247522107096985206003071074308),(1823,1139534415078768788),(1824,1139548161054572701),(1826,12027736547755672788998),(1827,1148548761964372158),(1828,140202833731774),(1830,140202833797328),(1831,107598235323386772274618404),(1834,140204712976574),(1835,1148546560659267765),(1837,139104060407965),(1839,123709488226505),(1840,11363577188362316300317),(1841,16979927197),(1843,17114144927),(1844,1212439),(1845,1212425),(1846,110512261218452),(1849,13171443669380897226788),(1850,117111478722729),(1851,77078319213415631158640812),(1852,123709957988497),(1853,2924853),(1854,1540145),(1855,118211594543254),(1857,302093036513242585241462652948),(1860,1098995421161300116),(1861,11342610565),(1863,1121499673456427156),(1864,1148544913002610895),(1867,140202632241307)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131e38c84c71085 0x1c4c1de8b3d1085 0x113441f8ccd103e 0x12fc64243bd800a) (w 0x1c6426388430ee2 0x113413488a7077a 0x226430186010802 0x195c64f802b14d2)) (q (w 0x8ac02182290ba2 0x1bdc10486310c32 0x22ea1dec0050bde 0x7a417a44c78882) (w 0xecc5a584dc903f 0x37624dec4bd0a36 0x82418b4b0f800a 0x30546dc8602967f))) (q (q (w 0x21344298b07106e 0x17bc28d84bd16d2 0x293c525895c9697 0xbd473d860292bb) (w 0xc7c190831296ef 0x2dce5b986168643 0xea2148c291051e 0x1b5c017895900ee)) (q (w 0x1bac37a8a24971f 0x18561e98614972f 0x1da450f4bb38bde 0x286468c4c65940e) (w 0x19c41b3850498ef 0x12c42bd85ea86cf 0x326e3b58a3a990b 0x328e09d8135115d)))) (q (q (q (w 0x47a65fc63b1315 0x16a2665c013001a 0x28cc66ac7dd10e2 0xf4c2814ce1939a) (w 0x155c26e4ce38dea 0xb8418b4ce9885a 0x1e7c0804cef824e 0x102a68cc0050ee2)) (q (w 0x34761e78b5708d6 0x126a69cc26503d9 0x4546df449b8572 0x4d408381469a8f) (w 0x354e4ae88c49aa3 0x22e440a4d7f953a 0x216435848b995ba 0x3a2a42cc1190dca))) (q (q (w 0x1d9c5024add8232 0x32ea6d8ca031b2b 0x16342794db98eca 0x36f6218843d074a) (w 0x28126dfc2d10479 0x25426e7c59d0b36 0x373e6e789410b32 0x2fa46e9c7691475)) (q (w 0x1dac6e94dd99462 0x1b945c78dbc9bb7 0x1be45004b8f8232 0x29fc27f4df78dda) (w 0x37fe109823c94ff 0x2842706c7651425 0x2e641e44e158eca 0xc1436b8e8909e2))))) (q (q (q (q (w 0x532721c1190dca 0x2e3a11cc1190472 0xd7456e824502ce 0x8d40a6416786b6) (w 0x59c044810c971f 0x59e08c8b8f048a 0x8e40b382310299 0x59e56e8e430232)) (q (w 0x1dc5518dff04c1 0xb946938dbd087e 0xd6c0b383070dae 0x390c1ac835d069a) (w 0x59e56e81190dca 0x8e647b81cb1221 0x8e40e381c911e9 0x148429589d28473))) (q (q (w 0x4400b88c291ef 0x3462461c909002a 0x145a56ec127025e 0x15fc2f34b8f8b66) (w 0xe145ec4dbd8956 0x14402a851497b3 0x390e1f48bca9bff 0x392e1bc812d0621)) (q (w 0x2aea728c82f07bd 0x394e002859f0b46 0x396625684a30021 0x13ce36486d509e5) (w 0x2f0a053c005014d 0x146234bc3800a 0x19f6002867c988f 0x1dc264bc005192d)))) (q (q (q (w 0x140054771800a 0x1dd600287748017 0x1dfa59ec0051679 0x143bb477f800a) (w 0x1df6002877c8eef 0x2aa3f1c0050fc5 0x143f240ab800a 0x1f7e00287de8fcb)) (q (w 0x1e6a3ccc0050f31 0x14129479b800a 0x2aee0028aba84a7 0x335a3f5c0050fd5) (w 0x1467f4cd7800a 0x33060028cc099ff 0x388a70ec0051c39 0x1471e4e23800a))) (q (q (w 0x41408789c6800b 0x397629f85ce9c7b 0x25ea732c77d0fc5 0x2432737c9f903c6) (w 0x19b2738c9e1092e 0x17bc1b58601089a 0x9d43544e7b83c6 0x1dc43c646a98502)) (q (w 0x7ac3be87c68f1b 0x4400a88be9d03 0x1a92742ca0d002e 0x10b2743c66f0952) (w 0x2f5c1cc4e8d8efe 0xc5c36086169d27 0x23444628805160e 0x3a660f182f49d2b)))))) (q (q (q (q (q (w 0x3a6e122802f047d 0x28a274ec52309f9 0x66a74fc6e70dd2 0x189a143c287050a) (w 0x152c0b84ea1948a 0xfdc28a40ed81da 0x264066454b9af2 0x3a7204cc07d0592)) (q (w 0x33637385a3079e 0xf4c1ea8e230881 0x3a9606d8d189d47 0x3a9e2cb8593107d) (w 0x26e44e9852913c9 0x3aa629489dc9373 0x3d4755c3af1d19 0x148c46584dd01f6))) (q (q (w 0x3ab61ea83cf097a 0x3abe1e2811709d9 0x8bc03882d51211 0x78c31c82b50fb2) (w 0x23443598b549d63 0xecc2948eb11132 0xb444c246b38c72 0x304c51686b31d63)) (q (w 0x2c065808bfc8d67 0x34244ff8df7097a 0x28b4330865f0c92 0x1e1c5498aaa9d67) (w 0x30d4555c8d1118e 0x28b4759898503c6 0x3ad610d86289d67 0x64a75bc63b1d61)))) (q (q (q (w 0x206404380eb0146 0x2e2c6ea814d028e 0x96407880fd1256 0x15445564eb9886a) (w 0x304c5168eb71d66 0xe3435989dd1d72 0x14746858d2e9d77 0x197c35989dd1d76)) (q (w 0x198421f843b086a 0x1a92359cc13145a 0x342e32e865f0962 0x18a2359c6b31431) (w 0x1f5c1174ebb8402 0x31dc1d981e3081a 0xb54461849700e2 0x3a1429382b5130a))) (q (q (w 0x28b421f84350876 0x1f5e16889dd1826 0x1f5c75ec63f1d61 0x1f5e6098a2d13ba) (w 0x28b475bceb71431 0x14145184ebf9826 0x3b0632e85510aba 0x3afc7608eb31431)) (q (w 0x3a1429387d71d72 0x10fc21d84350d66 0x1ace6098a2d071a 0x197433186e10e81) (w 0x10d43b58e848faf 0x304c516843f0876 0x1acc4f787d71462 0x1541fa4eb3871a))))) (q (q (q (q (w 0x27743218d0a9d73 0x293c4628c350a46 0x357c2d989ff14c2 0x1d9451a83851296) (w 0x304c516836f1d66 0x1acc4f787d71462 0x304c5168eb7071a 0x1f5e0f1822e8d67)) (q (w 0x1b9408c8dd5031d 0x188c0308620831f 0x3ade330865f1d67 0x3afe02a805f0295) (w 0x8cc0298c2d0295 0x198432f8ebf0c52 0x190c4ee4eb79d6e 0x28d42d98d5e9d7f))) (q (q (w 0xfd43b58765141a 0x190c3718a310876 0x3a440c4d5f945a 0x198c63a83050db2) (w 0x8cc10d40e98cc2 0x97432f8d5f0c52 0xb4410d4c758cc2 0x97432f8c750c46)) (q (w 0x304c359899f0cc2 0x267c1c68eb701d2 0x20ac1ef40e98d66 0x308c6cf4c75907e) (w 0x3adc40c838d1abf 0x1acc4cf80e905ca 0x2a745d188d081d3 0x198c37187408d67)))) (q (q (q (w 0x2a4c1b44ba38cba 0x4444f7892b1196 0x7ea1b4c0f10232 0xda4180814d046a) (w 0x10d412c8c770c5a 0x28c46af843f0876 0x3a451186f51746 0xe340c789ef0a3a)) (q (w 0x1c04653822c86d3 0x25ac2948ca78412 0x1e403b89dd130a 0x206409d814b00ca) (w 0x1ba41b48d2f1aa2 0x63c4f78bb9145a 0x10ec21a82b51abe 0x3a4511838d087e))) (q (q (w 0x25ae0f18a1886d3 0x37540788209151a 0x3a45118eb106de 0x5326afc369133e) (w 0x1946cfc14b01ca 0x2d3c40087d5045a 0xb444c286350412 0xad43748d5f1032)) (q (w 0x267c0748a2306de 0x2e341164d5f86d2 0x8ec4c28209169e 0x1bdc31582b500ca) (w 0x6642a88be4971b 0xb3c32880a313ba 0x288c1c6843504b2 0x2a2c17a419981d2))))))) (q (q (q (q (q (q (w 0x26140f18259862a 0x27bc08f8c770332 0x4ec0b989ff178e 0x4840788819026e) (w 0x2e340a5814d1b3e 0x10d412f82d90dee 0x288c1b7843f0876 0x1c2c1b4899f01d2)) (q (w 0x8a20cccd5f145a 0xad431582cf92d6 0xc5440087d50412 0x305c09086f705b2) (w 0x28b431a82ce871b 0x20043ea838d0e16 0xb444c28209062a 0x305c09082d90dee))) (q (q (w 0x288c1b782b50332 0x3a61b4899f01d2 0xb641048b3105e9 0xb3e1048b4e8333) (w 0x20621b4c2090459 0xe366cf814b0276 0x194603c81091031 0x198c32f80e90eb9)) (q (w 0x53408b838c9663 0x8241bc8310971b 0x357e09081391296 0x662758c63106d1) (w 0x3c408a899f03c6 0xad4032814d071a 0x66650c89850c62 0x3c44cf81e305f1)))) (q (q (q (w 0xe4c0a3833917aa 0x293c3b2825d1abe 0x3ac43e887cf15d6 0x261407482b50332) (w 0x10fc6978b31146a 0x66650c84350876 0xbc41b98271114d 0x2bac37782d9059e)) (q (w 0x18043e78b07149e 0x17bc0f187d11492 0x2cc451a838d8c62 0x8a26afca19130a) (w 0xad40f18d5f0412 0x357e4c28a190c62 0x267a739ce730c01 0x6645168bb91abe))) (q (q (w 0x368409b88188333 0x252c032814b1b3e 0x20143ec8e4b06d2 0x8243188a9d11a2) (w 0x36846ea88189abf 0x14744f7811918ba 0xad462c89dd1abe 0x6645988a351432)) (q (w 0x26141048bb9145a 0x341453a8a0c9033 0x1d943b489ef1462 0x206458388c5102a) (w 0x2cc451a89850c62 0x28645dc8a2d0332 0x206608b814c8333 0x78c104838d0451))))) (q (q (q (q (w 0xad40cc899f14eb 0x28d44c28a190c62 0x2e8a0ccc2d11662 0x2cc612e8a3117aa) (w 0x2e8e0cc86411445 0x357e10083cd0c4d 0x2832728c77f1ca1 0x28d44ee87691a16)) (q (w 0x1c043ae862b1d7a 0x3a432f86630dd6 0x28b43208d909d63 0x198432f8eb11b23) (w 0x2772758c1991446 0x1c043158ebd1a12 0x3ac469786610dce 0x28d421a843b087e))) (q (q (w 0x3a40cc8a230eba 0x197c6c886630cbe 0x36460cc8a230cc2 0x31dc3ebc0710fad) (w 0x10d4315864313ba 0x102a758c43f0876 0x3af4038822d1abe 0x1a94685848f13ba)) (q (w 0x2614598899f1d62 0x283416a82d11186 0x304c51687650ed2 0x198c15a875d146a) (w 0x10fc21d84350cbe 0x66451180e90cba 0x233c41c88d10fb2 0x49c28040e99b22)))) (q (q (q (w 0x147408b89ee9abf 0x5346cf8a2d074e 0xfd44ff84130c8e 0x4240a34d918876) (w 0x288c6c88d0a9d63 0x342e21d83f50332 0x148451686471711 0x6645118d0b141a)) (q (w 0x191e21d83f513fe 0x27bc28e89bb1459 0x27fc0cc8a230c8e 0xfd6074843b07ea) (w 0x17a410d86a30c45 0x14ac1d38a0d00fe 0x51c5168d93026a 0x97432f8bc7029a))) (q (q (w 0xfd41f489dd0cc2 0x191e07481991446 0xb45c4c109074d 0x191e1fa8647171a) (w 0x27bc2948c131459 0xfa44ee80e90c8e 0xfd60cc8a2307ea 0xfcc4ff851b01d1)) (q (w 0x288c1fa83ed13ba 0x2f1c51646478332 0x27bc0748b8d8a46 0xfb44ff89dd0c8e) (w 0x66451183f507e6 0x2e346c689dc87eb 0x66451186610cbe 0x8cc615464787ea)))))) (q (q (q (q (q (w 0x132431486210a26 0x97432f864713fe 0xfd40cc8a230cc2 0x2e8c310423381d2) (w 0x66451183f50cbe 0x14a475f46478cc2 0x3a43108647145a 0x288c1fa823313de)) (q (w 0x3a6330865f0332 0x66609a81090291 0x39e01c80e7074d 0x197433186e10e7d) (w 0xfd626486048467 0xc42323c2ef09c9 0x2b125c6c7e909f6 0x29d2562c65f0cc6))) (q (q (w 0x1dfc4174a758c62 0xecc1b54ba387ba 0x2f761e98bdc9a17 0x2252039c78d00e5) (w 0xc4a3c6c3db025e 0x22564028b0719b6 0x51266dc1390a29 0x142a6c6c5131b5a)) (q (w 0x2c1c5ee450b80c2 0x18dc5a54bdd9496 0x2d4444d87b49697 0x197c07486a69137) (w 0x1ff41674d918cba 0x19341d9898506d6 0x1bdc6c8862b17e2 0x198c51a875d06de)))) (q (q (q (w 0x27bc6098a230cbe 0x1c1c36f899f0dba 0x1ff653c8a310ece 0x2424518c07106c9) (w 0xecc4c284b703c6 0x197c5f8864d0d56 0x288c6c880e90cba 0x1c1c36f899f1826)) (q (w 0x1ff45068bc713de 0x2a2c17847fd9432 0x28660f182f09213 0x242202dc05b07ed) (w 0xce4179490983c6 0x2fc616d82f09447 0x364e1d985571a69 0x3ade0f283bb0c05))) (q (q (w 0x82e10583db0fd1 0x1dda75ec5a30859 0x8ca75fc7df040e 0xce428242338af2) (w 0x3b0626f82f30aa2 0x3b0e32f86630eb9 0xc020acc32502b1 0x1d945984ec58672)) (q (w 0x13b2763c7fd145a 0x160472d40318062 0x1e1c5498ec09d93 0x12f428e88d1118e) (w 0x1ff4516865d17fa 0x12c47544ec185b2 0x2bac4638c350d56 0x3a432e865f05e6))))) (q (q (q (q (w 0x267c16c87fd145a 0x1b2c54b4ea99d8e 0xe543a0838b152f 0x3b044ff8ea90672) (w 0x27bc764892b01fa 0x97c12e86630466 0x1b9c3a480e90cba 0x3b1c4cf87fd145a)) (q (w 0x1ff45168a0d18a6 0xbec26a86d88467 0x198c083811905fe 0x31a212ec661087e) (w 0x10d426b88b90b1e 0x97e3fe8a2d087e 0x27bc42c8e750219 0xe641ad872704be))) (q (q (w 0x4fc646885d01d2 0x4b412e8dd5028e 0x2cc456783991296 0x8cc51a8a0d01d2) (w 0x29844a5425d89ee 0x198c3ae836f070a 0x2f044ee425f8cbe 0x293c4628c350a46)) (q (w 0x3a432e865f04be 0x9744cf87fd145a 0x9761198a35141a 0x28d412e8ac513fd) (w 0x3642119ca0d0466 0x8ce119825d8c56 0x2cc212fc6b90c2d 0x4bc3bb42fb8ed6)))) (q (q (q (w 0x10fe107878c85ff 0x1356149829b0c2d 0x28d2330c1170291 0x1ff451687691d86) (w 0x28b2331c36f0466 0xbee11987fd05f6 0x1e1c36cc96b05e1 0x19444f7485985b2)) (q (w 0x51c60b814b13ba 0x234461a852b0a4e 0xbec4cf823310b2 0x19464c287fd145a) (w 0xc543ff8aeb0db1 0x194409086ed05b2 0xbec4cf8663130a 0x8f2328c7fd145a))) (q (q (w 0x2d3c178820103b6 0x30d446888050f0e 0x277425c852b010a 0x1a9c37682d90c9e) (w 0xbec4cf86510d56 0x10ec21a865f0cc6 0x1ff451680e90cba 0x8aa119c2330baa)) (q (w 0xbee0f185ef14d2 0x8cc19c80e90731 0x8ce1d98a9081d3 0x3a221ac0ff0eed) (w 0x12c11640e984ba 0x3a9212ec3df0086 0x1bac45c84fd0092 0x2314525851d097a)))))))) (q (q (q (q (q (q (q (w 0x137221dc02b102a 0x14c469a44b9961e 0x1946412842d077e 0x197641283bf19d1) (w 0x15a232fc5331175 0x15a2331c7e110da 0x364c1ef46d9884e 0x13723fec82f085a)) (q (w 0x195c74648598772 0x24ae10485d119de 0x5842598e2714a5 0x2b6c0df85e70ec2) (w 0x1f6a259c0e90b76 0x12c11545e788de 0x25ae1ae89129297 0xcaa4c2c35d0731))) (q (q (w 0x1c6c45d40df81be 0xda469c822a8e37 0x39443e3899f8412 0x34e411649dd8efa) (w 0xa6c1bd49ef8456 0x7c2008b0e93ff 0xd24129880c941b 0x190c258841684a7)) (q (w 0x28b658f8930901b 0x41c51ac0791151 0x322c6d081470296 0x22e40908a5392d6) (w 0x265c5568b7094d3 0xe142594a6994d2 0x4441ad8c908967 0x17942dd89109523)))) (q (q (q (w 0x2b1654889311ba2 0x2b1458fca911245 0x16ec0968936958b 0x2b144cb89a50bca) (w 0x22e453488cb0eca 0x137c2a888c51496 0x20544638a9309c2 0x8aa534c51d097a)) (q (w 0xf4c1048b0f0052 0xf3c7464ac5941a 0x2ab44c84b31876a 0x2b3c4a74bc1932e) (w 0x32464c28a3b18a7 0x28b41cc8e57072d 0x12cc4c84a2d81d2 0x265c4d28917126e))) (q (q (w 0x1c8457444b3945a 0x2b344c283030726 0xc8c45d4ce986ba 0x3646548892e9a6b) (w 0x2dfa489cced1226 0xe1465e86978d2e 0x396c1b18dd1126e 0x244c4d189a5122e)) (q (w 0x2b665488ad89227 0x292c2a887691225 0x157c2ae8815118a 0x389e73e822e9227) (w 0x2a4c26f891314d1 0x147425e8815118e 0x29a60748bda9227 0x3ec2ac85651d19))))) (q (q (q (q (w 0x345e00e8d1697b7 0x395e00e8025045d 0x39f632d86591175 0x22e2752c6431a41) (w 0x3aa648980f11cd2 0x19fc3ab4ec185d2 0x10b2761c4270e2a 0xadc3ef4ec7875e)) (q (w 0x3b2e0328142856f 0x8ba766c765145d 0xdcc7614ecf84d2 0x2b145288b31049e) (w 0x78c0ee88b7161e 0xb640938aaf0efe 0x23443c387d9100a 0x292c27e804911ca))) (q (q (w 0x112c45c86eb118a 0x12f428e84df09c2 0x3b0e40a88c71526 0x22ea768c6870c51) (w 0xebc5988ea30e2a 0x3b4e07b84bd0766 0x19fa734c0f11cd1 0xc4c3ab820908e2)) (q (w 0x93c1b982df0e2e 0x3b56138866c849f 0x2abc761c1e11d85 0x2abc73e8ec29daf) (w 0xac25e86eb05b2 0x20544688787118a 0x32e06580729d87 0xac133826f045e)))) (q (q (q (w 0xdcc38b875684df 0x11c4239826f0692 0x1ddc4058e451ca2 0xecc4b14ed98056) (w 0xef41788ed912c7 0x3b6e16c872703c6 0x2bc0ee826f05e1 0xb3c1bb83730fbe)) (q (w 0xefc21084451ca2 0x1e5471188251da6 0xac07b80ff0eee 0x1e5625e82d91cfa) (w 0x3b4e16c81dd14a1 0x24141be82d50729 0x82476c8071128a 0x98c133822f0452))) (q (q (w 0x3b4c17883390692 0x73c73e8edb049e 0x1efc4058dd105b2 0x388c3bb882f116e) (w 0x3b0c07e80ff01ee 0x1e1c3ec88050056 0x239458388d10f2e 0x231452584fd0092)) (q (w 0x12f4375851d102a 0x3a475487271172 0x3b4e0f18ed29d87 0x3b067618ec118dd) (w 0x3b5a76dc715107d 0x3b5e40a88d10f0e 0x25c45480b100c5 0x15440cb819b02ba)))))) (q (q (q (q (q (w 0x100403884dd121a 0x19410082091db2 0xd24133822f0452 0x1d944a7892f039e) (w 0x93c76982f10672 0x20bc45b87bf1016 0x3f407f8e230eee 0xb640938ed701e2)) (q (w 0x3b0c7608ecd1ba2 0x239427e83cd0092 0x1e1c3cb8a931496 0x231409088050fb2) (w 0x205445c88d1118e 0xac28e84bd0dd6 0x290451f8b4480c7 0x18e3b48062812f))) (q (q (w 0x1f6c41083cf077d 0x112c2b4886910da 0xf4c3f382368163 0xf642f8415d879e) (w 0x5741df8b45103a 0x112c058872f1176 0x5743f3871a849f 0xf6411b45f1879e)) (q (w 0x158c394865d1176 0x20fa32ec76f097a 0x1dbc38dc5630aae 0xade15c82b68e53) (w 0x20fc45d87110edd 0x12f41e78ea3075e 0x1cc11542ed85da 0x1ddc3ef82b7051a)))) (q (q (q (w 0xcf45f8428d8056 0x1c4c19f87389043 0x1b6621086d8867f 0x8a2065c0cb0459) (w 0x21b60158c97051a 0x197a065c02b0195 0x78c2258b31046e 0x147455784df09c2)) (q (w 0x1bac25e82d91cfa 0x894206465f87a6 0x80c3ef4bf1969e 0x112c5874c978452) (w 0x12e2760c4df09c2 0x219a25cc4210db2 0x3b5e2998ec38646 0xb6473e802b0e51))) (q (q (w 0x1bac25e8815118a 0x1f7a394c3cf11e6 0x22ec10182670646 0x8dc115822f05e2) (w 0x13745b4840105da 0x14741e9865f0e52 0x2a4c46887870fb2 0x231416c8e7d118e)) (q (w 0x1ddc37584bd102a 0xac3bf88f30efa 0x2abc0f18ec085db 0xb6473e865c8e53) (w 0x23cc3be86eb118a 0x231c54982ed0efe 0x12f428e802b102a 0x23cc3b7465d83c6))))) (q (q (q (q (w 0xac76ec77f1db3 0x185c14d80049dbf 0x3b7c39c86b90e26 0x11347288209059e) (w 0x197426e8b0f0842 0x20140f181dd05de 0xb6473e8b0711ba 0xbb439486eb118a)) (q (w 0x23443c388c71526 0xac093812f102a 0x8da32ec4bd0a3a 0xcf41a188bb10da) (w 0xb6473e8edd0e56 0x325a395c02b0efa 0x9bc3b7833d051a 0xef47288e4508e6))) (q (q (w 0x73c32e82f10e56 0x1efc176872901fa 0x1dfc3bb882f11e6 0x4b4093802b0a3a) (w 0x1e5c3c387d9025e 0x2c1c4638a9311a2 0x205446282d91cfa 0x2aba176c6eb097a)) (q (w 0x2fc232ec0ff03c2 0x15a44338447064e 0x3f443784db0a66 0x2d3c147822c8a67) (w 0x10b438c80050406 0x14cc26e8401075e 0xf3c16c84bd03ba 0x99c200822e8a67)))) (q (q (q (w 0xc8c76b834909ba 0xb6425e853305e2 0x3b1c26e453381fa 0x22ec299871b0e22) (w 0x12f416c8e7d1d46 0x12e2299c3cf1016 0x2ba25cc77f10de 0xa3c3ef47198532)) (q (w 0x1e1c32e82ec8e53 0xe1a176c81511a2 0x287c50a89450b76 0x18c76e438781d2) (w 0xac45c8127025e 0x22ec3888eac8e57 0x10044f7830d1cfa 0x8dc395856709ba))) (q (q (w 0x231c54988d10fb2 0x18c17689130876 0xac093877d0f8e 0x13f41e988b9025e) (w 0x147440a88c51496 0x2f6a436c4bd0dd6 0x21b41d98b691a4a 0x4bc093802b079e)) (q (w 0x10ec4638a491526 0x292c27e82ed1226 0x1bac28e8815118a 0x21b603188b9097a) (w 0x92439c868104bd 0xadc11481ed04d6 0x277419f820900e6 0x1084212844d1ca2))))))) (q (q (q (q (q (q (w 0x1cac2b384dd161e 0x237454988d10fb2 0x244c21d8b07118e 0x231452584fd05da) (w 0x12f4375851d102a 0x1dfc45b877700c6 0xac093877d0f8e 0x97e43688b9025e)) (q (w 0x284c4cb8a7d1421 0x394434085d097e3 0x22ea64bc77f116e 0x3b1e1898ead864e) (w 0x26164cb89851421 0x1c442fe853d0e71 0x3944104892b0d66 0x1bac52584fd160e))) (q (q (w 0x80c19f87de8a7b 0x8bc11681df0bfa 0x14f42148edd9d96 0x23443ec88050242) (w 0x1ddc07888c511ba 0xac45c812f024e 0x10ec2b384dd12c2 0x12f440a88c71526)) (q (w 0x339c64b453d8a3a 0x56c0c44c979ca2 0x56e0e880930576 0xb7c19f8713195d) (w 0xe6419c815b056e 0x34fc64b84270852 0x258426e853d056a 0x21b412f872b0ace)))) (q (q (q (w 0x2a4c46887b1025a 0x10ec58388c711ba 0x292c27e82ed1226 0x1bac28e8815118a) (w 0x1e9c3c88063097a 0x49c3bb87ef0f7e 0x56e01588b9025e 0x62212fcd011339)) (q (w 0xb7c1908313064a 0x82403980c7056e 0x10842278e5113ba 0xac3bb84db161e) (w 0x269401a8936818f 0xad409689851922 0x154446887d91cae 0x244c0ad802709ba))) (q (q (w 0x231452584fd05da 0x2a4c03188b90dd6 0x147425e8815118e 0x1c4c24d87e4806b) (w 0x10b43ee88bb1092 0xd438d85570b12 0xf3c206848f088e 0x395c46788390056)) (q (w 0x231c549802709ba 0xc3473e82090406 0x23443ec801d0456 0xbb4489815b004a) (w 0x18c28e8a4b09fa 0x12f440a88c51172 0x4b409084b30dd6 0x1f6472b82b501f6))))) (q (q (q (q (w 0x9c26e855111a2 0x13f4176891302b6 0x22e437588c51496 0x20544638a9300c6) (w 0xcaa01ac51d097a 0x22b429a880f0696 0x9a43368cff0892 0x2aec3d580de864b)) (q (w 0xc946c987fd0e6e 0x12f426e83cf081a 0x28b45e040df84d2 0x334467e86b901be) (w 0x154473e80351d6e 0x80c1878209061a 0x3ec11584dd056a 0x7401380251cae))) (q (q (w 0x13f4176891302b6 0x2a4c5248a4b1072 0x484096812f0fb2 0x234446388c5119e) (w 0x12f437588151172 0xd6031802b0a3a 0xb742f88d3505e5 0x37e25e815d1662)) (q (w 0x13820adc2d91cf9 0x156c4b38e2301be 0xbb61e784bd0aa6 0xbb4192ce6909bd) (w 0x23443c3802b02b6 0x13f402488c71526 0x292c45c86eb0a3a 0x1dac25e8815118a)))) (q (q (q (w 0x22ec04b823682b7 0x203c1a483231cfa 0xbd4412882303ba 0xc16e83bf05e6) (w 0x197458740979496 0x1e1c01584db012e 0x231c5498b5311a2 0x231452584fd0092)) (q (w 0x12f4375851d102a 0x156c2a9815b1172 0x275c7528a14812f 0xc9c5a78201143e) (w 0x8dc16c88bb10ce 0x1df41e688051482 0x292c27e804901b6 0x285c4b3802b0dd6))) (q (q (w 0x25c27080ff1c46 0x2a4c468802b0aa6 0x292c27e8049118e 0x1bac28e8815118a) (w 0x25e0ad88b9097a 0xb9c2ba85c91a59 0x57c19b8197037e 0x1c741b183951aba)) (q (w 0x3a450f8925128a 0x2a4c19288b881b7 0x205428e84bd118e 0x1dac0318035012e) (w 0xd2204bcea9006a 0xb7416d87771016 0xbe42ae83bb04e2 0x137c27088d905ea)))))) (q (q (q (q (q (w 0x56e0f18b530056 0x136c46d8ed511bd 0xac71188ad0ab6 0x13f445c804902b6) (w 0x2a4c37588c51496 0x12f428e88d10f0e 0xb6e40a88c71492 0x64c05f800d0145)) (q (w 0xb0c130815f0376 0xe1465e83f10596 0x3a47528947124e 0x24f41c28e54864b) (w 0xc8415b434b93b2 0xc941a543218d66 0x32ec2ba8b90864b 0xc94498895107e2))) (q (q (w 0x322c7528a26864b 0xc8410083251476 0x119c2ee81cd018a 0xbc47288e450672) (w 0x18c16c812d077a 0x21fc58388050242 0x3c41e68b53119e 0x1ddc3df8e23105e)) (q (w 0x56c07f80f70056 0x292c27e88b90092 0x1f643c386eb118a 0x78c5248cd911a2) (w 0xd416d84dd16d2 0x12f440a88c71526 0xd43b580970a3a 0x18e0748ac2806b)))) (q (q (q (w 0x22e401a8e691225 0x25e0748a98806b 0x2cc206fc3d501bd 0x388a0adc3af07aa) (w 0x56c21685030256 0x168407b84bd075e 0x10c4a541cd8b4a 0x11c020822a85b7)) (q (w 0x8b216dc2db0a06 0xd0417c432180ca 0x49c3b8432583ba 0x15a405888690a06) (w 0x49c3c540b18896 0x11d430d82368697 0x197c21682031176 0x1dfc7698005108a))) (q (q (w 0xd2c005877d1d82 0x2014467833b02fa 0x231473e865d160e 0xbcc29b89550dd6) (w 0x137c270844b05b2 0x231c54984bd0a3a 0x23443c38aaf03ba 0x49c281417d902a)) (q (w 0x3a9c5a2877701be 0x5f405885970b32 0x137c27085370896 0x197452588c71526) (w 0x231473e88d10f0e 0x205416c89550dd6 0x3942058c4bd0a3a 0x5f618b80df8412))))) (q (q (q (q (w 0x4b42d281cd0a06 0x10ee07b82d9097a 0xb3c30d829b0d01 0x3a8c11b84498412) (w 0x108c29c86511176 0xb6473e8b07084e 0x219a213c8b7097a 0x186c22088bb064e)) (q (w 0xc9e16c8b07169e 0x11041788ec31175 0x102c1938209044a 0x11bc23584750972) (w 0xc9e43b82d90b52 0x1df471180fd084e 0xb6473e843b01ee 0xcaa259ca4b097a))) (q (q (w 0xbbc52883730e2e 0x186a195c2d903ba 0x12e610482cf0eaa 0xd2412480af04dd) (w 0x12e422088bb0646 0x111419582f1015f 0x168c0ab842d075e 0x73c25987950b3e)) (q (w 0x39f45838a4b0876 0x388c07e84bd05b2 0x1ea43b888090f76 0x3dc3ba87930016) (w 0x14cc06f42498056 0xc9c0968503062e 0x3f416c8a4b097a 0x37e07b87771c46)))) (q (q (q (w 0xc541048753098d 0x100c057426f862e 0xcac178826f09f6 0x37c2d381cf02ae) (w 0x14c42b486d9088e 0x1f64402824909ba 0x2c1c4638a930f2e 0x231473e88cf1072)) (q (w 0x388c43780fd0dd6 0x1ea43b888090f76 0x3dc3ba87930016 0x1e1c32e80350162) (w 0x205416c895511a2 0x2be01584bd0a3a 0x36a06fc4fb02f9 0x4844a28a1f070a))) (q (q (w 0x5f6341875c82af 0x28ec5ef8a27070a 0x110445d870d02ae 0x37c281844905b2) (w 0x259c22184dd075e 0x166c2cb85991d4e 0x388c3bb88b7015e 0x2c407880fd01ee)) (q (w 0x2a4c40280350056 0x19745838a4b118e 0x231473e88d10f0e 0x205416c89550dd6) (w 0x3b62057c4bd0a3a 0x15a2058c02b1c46 0x3af206fccfd0a62 0x13741dc80b10b3e))))))))) (q (q (q (q (q (q (q (q (w 0x12f416c8e7d01be 0x388c43780fd03c6 0x259c42c40b18056 0x1ddc05885971d4e) (w 0x78c55780f71c46 0x197473e8955015e 0x147425e86eb05b2 0x1e1c46280350056)) (q (w 0x231c5248a9311a2 0x19f430d40af902a 0x21c409282050b52 0x1f7455d877f0b12) (w 0x102a058c42d107e 0x11041df861b044a 0x20e44628b07104a 0x1ac20440df919e))) (q (q (w 0x1dfc06f415787aa 0x2c4093846b08ea 0x1cbc12788bb0a06 0x15742b181dd067a) (w 0x1384557853705e6 0x31c45838a4b09be 0x1e1c32e88c71526 0x1bac4628e7d11a2)) (q (w 0x147440a82d912aa 0x82430d40b1897a 0x2d3c14780ca81bf 0x77404a80050406) (w 0xac3b8878f05b2 0x25439782f0812b 0x37c22088bb0e26 0x11d42d28403039e)))) (q (q (q (w 0x1c6c237846b08ee 0x20142ae84db0ac6 0x20e458387970fb2 0x231c5498c71119e) (w 0x388c37588c51cfa 0x3dc3b887bb0eee 0x147416c89550162 0x1e1c32e802b097a)) (q (w 0x109a04ac81511a2 0x3dc3be8a93100a 0x1d9446887870cba 0x14744aa80b11c46) (w 0x1bac25e88c505b2 0x16a20e7c815118e 0xe52102c8770ed6 0x1d7c4988d2317ae))) (q (q (w 0xa7c145836f01d2 0x7741138225000a 0x164401586eb05e2 0x11dc16c8787100a) (w 0xa3c114422788ea 0xd0c3f18203169e 0x1c34389822705de 0x37c03884411176)) (q (w 0x11ac23a83bf0816 0x73c102842108de 0x1d9404a84dd0876 0x3dc711877d104a) (w 0x201401a802b0162 0x20e45838a4b0fb2 0x2a4c0578c71119e 0x23443c3865d118e))))) (q (q (q (q (w 0x255437588c51cfa 0x12f428e881505b2 0x2d441478b4e812b 0xd0c3be87e30406) (w 0x2abc17880f7067a 0x39f44aa809503c6 0x1e1c05782d90cba 0x234446288050fb2)) (q (w 0x147425e86eb102a 0x4943c540958056 0x208c3e340af82a2 0x11c20589ef077e) (w 0x11bc23585030082 0x11c28140b18002 0x1f1c1ea806b13de 0x405887e7168a))) (q (q (w 0x4962eb84de8003 0x73e40a88c71526 0x16842d280011d19 0x89e07a8bda840b) (w 0x20e410282e1015d 0x8163a988ba815f 0x1644124c5e5132d 0x12f428e84df0aa2)) (q (w 0x9be40a88c71526 0xc1da8ac507bd 0x198c3ee80af1052 0x1694281825f0002) (w 0x1f64375812d0b4e 0x20e44628a4b11a2 0x112c2a88537119e 0x12f428e84df09c2)))) (q (q (q (w 0xe40a88c71526 0x1d0c39f8285070d 0x287c50386e30e3a 0xa7e0938ca4815f) (w 0x11bc23a80df015d 0x2be015825f19aa 0x8161708205053d 0x8ac1ef830d0a05)) (q (w 0x1dfc01483b5003e 0x12f411b82051176 0x8aa12fc5a31496 0x33bc3bf8029003e) (w 0x97c3868acc85df 0x10b441482ef0412 0x12f400087e70fba 0xc9e2d18a4b0056))) (q (q (w 0xc9c73e82d719d1 0x1bac13786e3015e 0x2c1c46887d9100a 0x14dc4678839118a) (w 0x137c270844b0aa2 0x231c54984bd0a3a 0x3a40158003102a 0xe4c1528bd4815f)) (q (w 0x484648838515b6 0x28ec66a846f0a06 0x28bc4628a4b0dd6 0x612137ca11129e) (w 0x8bc13382b903a2 0x394c014801f0046 0x81438b83290efe 0x80c104823704be)))))) (q (q (q (q (q (w 0x1ef441487a905de 0x1f9c3ee87e1085a 0x413785a30cc6 0xc0578a2f1346) (w 0x137c27085370896 0xac28e84bd0dd6 0x23443d887d9100a 0x231452588c71526)) (q (w 0xe40a88cf1072 0x2be013815b1ca1 0xe4a0c2c01d0819 0x26620e8c0e9179e) (w 0x8de00180f10616 0x10c4f7425f943a 0x140a193c2070573 0x1dd409782070572))) (q (q (w 0x8241ef42b98f86 0x207419382ef1036 0x10ac32883bf0f92 0xc2c4d2432b8846) (w 0xefe7658d1c870f 0x9821bfc0e906fd 0x3a458d426181d2 0xdf6074837c884f)) (q (w 0x2d1a21dc0e916cd 0x3a41ab444981d2 0xd4e074835286af 0x2f5a23ac0e916e9) (w 0x3a45af44b381d2 0x131e0748bf48973 0x3072299c0e915d1 0x3a4630453581d2)))) (q (q (q (w 0x15a60748c6c8a7b 0x2ed2328c0e91681 0x3a4008465d81d2 0x197e0748bba8023) (w 0xb22386c0e915c5 0x3a400a42c981d2 0x5e0748016802b 0x316a38bc0e91351)) (q (w 0x3a44ad472b81d2 0x1d4e0748d548e7f 0x2f3a3aac0e91a75 0x3a446a478b81d2) (w 0x1e560748dba8f1f 0x35723d3c0e91835 0x3a45f447bb81d2 0x1efe0748d608f7b))) (q (q (w 0x12923e3c0e917d9 0x3a470044a581d2 0x1f960748df28fc3 0x2a8a3f7c0e91c65) (w 0x3a472c480981d2 0x207607488fa9017 0x39da411c0e912d1 0x3a4749484581d2)) (q (w 0x21660748ea09093 0x291204cc0e90131 0x9943f540e981d2 0xb7c3e28cdd056e) (w 0x255416d832704ba 0xae441480af02b6 0x23443ec8805097a 0x99601388c51496))))) (q (q (q (q (w 0xd404a8727046d 0x111c0c242378446 0xc9e16f88ba830b 0x89c33181851a31) (w 0xc220abc02b02ae 0xb5c186822903b6 0xb7c76341858dc6 0xadc0c288ba8613)) (q (w 0x27bc039830910ce 0x1f043bb877f0e4e 0x8ba0c2c02b0ee2 0x6240e580730576) (w 0xca4125832303da 0x80c18688bb10ce 0x1ea43bf8727030a 0xac3b887c10016))) (q (q (w 0x10b428183af089e 0x34643bf80af0882 0x165c2cd87b1100a 0xd411b85930b32) (w 0xae43f684db01e2 0x1f644628a4b004e 0xac04a881511a2 0x1bac25e851d0446)) (q (w 0x4bc1328502815f 0x147437584bd015e 0x2314525802b012a 0x8dc2c98597102a) (w 0x2be50b8223006a 0x61649b8cb31349 0x205c0c4ccf51175 0x7b6414882f0746)))) (q (q (q (w 0xebc0ae8ead0be1 0x39f410181ed07be 0x374677829f0a06 0x6140578007024e) (w 0x25428e86eb097a 0x234440285910056 0x1c9c40a88c51496 0x164c2cc85970b36)) (q (w 0x2be1118035046e 0x1a04360829b0625 0x57610480df0c32 0x31c18887190195) (w 0x1cc0e5815d09f6 0x10b422283af089e 0x165c2cd87970f62 0xd411b85930b32))) (q (q (w 0x1e4c17788b71a32 0x1f044f784bd0572 0x292c583878d0ee2 0x2014677851d118a) (w 0x82404a802b0dd6 0x205446887d9004e 0x2b1406f40738446 0x1e3403984250cae)) (q (w 0x1bac057820919de 0x1f64402802b0a3a 0x23145838a4b11a2 0x345c0804073902a) (w 0x175c26e40af99de 0x2a4c28e84bd00e6 0xd411b8815118e 0x147425e81250446))))))) (q (q (q (q (q (q (w 0x8dc40a88c71526 0xa7a039c223006a 0x1dfc10180dd0312 0x31e40b802705de) (w 0x1dac4d187bd1475 0xd42cc8073012a 0x1044f741258446 0x34e412e8503008e)) (q (w 0xf7c281404185b6 0x5dc0bf81aa82bb 0x140c1ea832a8313 0x1bac25e812f0002) (w 0xac04a80350a3a 0x23443ec88050446 0x231452588c71526 0x6ae40a88cf1072))) (q (q (w 0x27ba0f6c3851a05 0x254090830d1d96 0x88c40a88d10fb2 0x1ce41368ece846f) (w 0x27bc10187e3068e 0xb7c11b8503141a 0x10b43e085391176 0x1dfc3b8877d0882)) (q (w 0x231c46e80350356 0x23443ec88c51496 0x88c0158095102a 0x8de37584bd0a3a) (w 0x140c5878121077d 0x3d411b846f0162 0x25428e86eb097a 0x3c411180350056)))) (q (q (q (w 0x231452588d10fb2 0x136c40a88cf1072 0x19ac39c40b1804e 0x22ac1bd824b063e) (w 0x22ec2208589102e 0x80c3b28cd50a72 0x346406e8cef053e 0x2b74281846f0356)) (q (w 0x147437584bd0162 0x88c0158095006a 0x23744688805024a 0x20544628a4b118e) (w 0x742058c02709b6 0x3b3439c8ce10672 0x196c214842b133a 0x25401a80b10caa))) (q (q (w 0x49407880730446 0x136c40a88c711ba 0xe4c3488bd48163 0x81206ec3850ec2) (w 0x10b441f877f0b12 0x28ec2cf85a30002 0x268c513894f01ba 0x1bac25e80b1145e)) (q (w 0x164401580950a3a 0x20140398223006a 0x231452588d10fb2 0x9c40a88cf1072) (w 0x20b402080c68163 0x21cc43b87c30746 0x9c52585a910e2 0x81609988a88357))))) (q (q (q (q (w 0x27846d08dd5028e 0x1d243b28c0f1346 0x108421183af0356 0x1bac25e84f70162) (w 0xac04a80350a3a 0x49407880730446 0x23443ec8805118a 0xa9c23a40b1902a)) (q (w 0x6ae3b081d1072e 0x6ac498835b0725 0x3d411bc29f06de 0x20142c8802b04ca) (w 0x16842d285a711a2 0x140c0788035142e 0x292c28e80b1025a 0x12f43758815118a))) (q (q (w 0x2544cc8223012a 0x37451d40b18446 0x268c06eca27129e 0x16440158cd50ac6) (w 0x55c020424b8a62 0x20ac07a80fb044e 0x10b441f86630f92 0x1f6401580950dd6)) (q (w 0x20e44628a4b11a2 0x2a4c26e8531119e 0x147425e8815118e 0x2072020c223006a) (w 0xcc13f80a30592 0x20ec0cd830102be 0x159449789a319da 0x1d944a780410886)))) (q (q (q (w 0x88c04a80350496 0x154409280f100e6 0x231c54980b109ba 0x10628e84bd102a) (w 0x395c15a8a2d1331 0xac04a856715ba 0x2a4c26e88d10fb2 0x48405885a3118e)) (q (w 0xd4020846f0a06 0x2314525851d0446 0x28e25e86eb102a 0x168c051826f1345) (w 0xac04a80410842 0x1374298812500e6 0x20544638a930162 0x88c01a851d097a))) (q (q (w 0x1ce07882368083 0x1032051c713064d 0x55e00e8e570936 0x55c08080731331) (w 0x80c63a80a30fc6 0x162442380af040e 0x1c6c4e187db0f42 0x97c28185670ac6)) (q (w 0x10409685a70b4a 0x164401580950dd6 0x23443ec8805024a 0x233c41c88c51496) (w 0x2a4c05884dd0a62 0x147425e8815118e 0x10650b8223006a 0x27ba039c78b0355)))))) (q (q (q (q (q (w 0x345c3b887c11cd6 0x1bac1048cef0f1a 0x88c01580950a3a 0x1f64402804101e2) (w 0x23145838a4b11a2 0x1ef44984041902a 0x140c09081470222 0xac3758cd508de)) (q (w 0xd429b88c51496 0x147426f876b0ac6 0x2a4c4658223097a 0x2be0208815118e) (w 0x28cc49487e51291 0x88c01a8591015e 0x20544638a931196 0x69c14f40af8082))) (q (q (w 0x31d2058c2e10696 0x12f4000815b158a 0x25401a851d0dd6 0x23443ec82230056) (w 0x233c41c88c51496 0x4440394001902a 0x2c40008a331252 0x2bc09685a50a06)) (q (w 0x201446785910dd6 0x13844628a4b11a2 0x232c11180350a6e 0x231c54984df0ac6) (w 0x10425e851d102a 0x2be00888c08003 0x137c2a880010491 0x1dac40a88c71526)))) (q (q (q (w 0x164404a851d097a 0x60208223006a 0x12f400081cf0005 0x88c04a80350a3a) (w 0xc3b280018082 0xd402080010b32 0x972000c223012a 0x4ac0c48503051e)) (q (w 0x20ac3bb80ad0416 0x1bac41f8cd51576 0x1066fe8b708007 0x2472056cb1f132d) (w 0x2b40208dfd1522 0x64a056c0350b22 0xd6c1808c8f0fc2 0xc7c39c40b18222))) (q (q (w 0x205c063837b0bea 0x1ff42d085390b3e 0xa7c101820918ea 0xac375800719de) (w 0x23443ec8805118a 0x2da426f896111ba 0x2a744638a9309ba 0x11bc28e84bd0002)) (q (w 0x8b2063c223006a 0xb7c18881df0e52 0x255410382db0086 0x31c0808d190f42) (w 0x13741dd8add0a06 0x25437584bd09be 0x1f6440282230056 0x292c4638a9311a2))))) (q (q (q (q (w 0x428e8a9d118a 0x2aec1b88cd4818f 0x77c68841259c3a 0x11bc63a83b3024a) (w 0xa7c28182030412 0x12f4003812719de 0x2344402802b0dd6 0x292c46389611492)) (q (w 0x428e8a9d118a 0x88c01a85310aba 0x15742a880ac8257 0xecc0638223012a) (w 0x1cc430340ad8002 0x231c05680c71492 0x55e28e8001153a 0x40428185e70f3d))) (q (q (w 0x13840ab802515ba 0x31c298812b015a 0x25401a86eb097a 0x258454982230056) (w 0x2a744628a4b118e 0x1aca012c0010a3a 0x2b614687df0406 0x23142fa86690146)) (q (w 0x1ddc54e88d10fb2 0x1f6405640c78056 0xac3bb8a9d11a2 0x1ae41a38738815b) (w 0x31c19f8601015a 0x23443ec86eb05b6 0x292c46388dd1492 0x32a056ca9d118a)))) (q (q (q (w 0x80c66e83110532 0x284c65e8942818f 0x40418080408203 0x1941168101856a) (w 0x126406381210286 0x1ce419c817f0306 0x25441f85a10a72 0x1e5c3ec88050b22)) (q (w 0x1d940ed80f111a2 0x3a9c42588dd0bfa 0x1f7c101803512c2 0x17e4051802b0eee) (w 0x2b40ef86eb118a 0x13745df80f501f6 0x2a744638a9316d2 0x147411180250ace))) (q (q (w 0x3b72063c001097a 0x1ce435e8313051e 0x32a095c2030ace 0xce40bf81830202) (w 0x169428181210256 0x31c237846b08ee 0x1ddc75387df0406 0xd42c8802b012a)) (q (w 0x23443cb87d9100a 0x76c0788a4b12c2 0x23142fc80a303be 0x2b42fe87650dd6) (w 0x2da45df80f501f6 0x12f454984dd0446 0x231c46e80250ace 0x31e000851d153a)))))))) (q (q (q (q (q (w 0x337400185a11981 0x10c39c822d0ed6 0x140c18886bd08de 0x31c0978955040e) (w 0x17e42fe80a30eca 0x3d407d80ad03be 0x159c5df8b6909ba 0xd437584bd004a)) (q (w 0x1f6440282230056 0x237454988d10f72 0x2c1c52588c712c2 0x428e8a9d118a) (w 0x1ce40788ec48007 0x2c44948567177e 0x196c4ce8cd903b6 0x25425e80030caa))) (q (q (w 0x23745248a930446 0x428e8a9d118e 0x49c495815c8007 0xa3c3f14025800e) (w 0xb7c18881df04ba 0x81c16d820b0a06 0x943bb812f12aa 0x164c75387e71056)) (q (w 0x1f6440286eb0b2e 0x23145838a4b11a2 0x33b41c94025953a 0x2b60c289a28147) (w 0x31d42d0859f0146 0x140c104836f08de 0x49c677829f01ea 0x147437584bd000e)))) (q (q (q (w 0x2e32003c5910056 0x1744104830913fe 0x28e58386eb0bde 0x28c0568a6901b9) (w 0x23142c88223097a 0x147454e88d1100a 0x16942d0883e8147 0xee401588130146)) (q (w 0x168440880a28163 0x97414781250f36 0xb7c18881df08de 0x81c16d820b0a06) (w 0x20ac3bb812f12aa 0x2c1c3ec86eb0162 0xac1dd8025000e 0x137c5b484dd0772))) (q (q (w 0x292c25e88c71526 0x2a744688805118a 0x25400180010a3a 0x394a012c223006a) (w 0xb7c18881df06ee 0x4bc4aa820705b6 0x168c41f87770147 0xee400380250b3e)) (q (w 0x137c5b484dd0776 0x20143ec8a931496 0x2a7446888c7118a 0xd428e86eb097a) (w 0x4111802b012a 0x368445440078006 0x157c56c80ac804b 0x164404a859b0b32))))) (q (q (q (w 0xd400385510006 0x89c27040ad8446 0x2fc463480348163 0xc0038551015a) (w 0x92063c223012a 0x294c6458133026e 0x13840518226804b 0x2a444978565004a)) (q (w 0x1bac25e84f7181e 0x1c2a880030056 0x2a4c46887d9100a 0x2a744628a4b118e) (w 0x168c3a480010a3a 0x25ac1118035018e 0x92411180070aa2 0x1c2a88591012a))) (q (q (w 0x61118035015a 0x22f2003c0171151 0x960088017002a 0x88c04a8a691339) (w 0x60018001145e 0x38a001c4750725 0xd6c554403582a2 0x28e16c8954812b)) (w 0x25c407e87e51229 0x2a4c5b440ad926a 0x2e6461a893d118e 0x31e07882d1159e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,12752167086),(2,28317910111549298036120025332288463987451904540676),(3,76170370343991457789018236),(4,127004935766152),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(18,1035947774888738918),(21,67),(24,990909025943101573),(26,1072080858845255452864521863187),(32,8302034731248325795892),(38,130868802688602808906743815),(43,122607224676495),(44,16980025513),(45,1035941177416278159),(49,17114202284),(57,140202632192148),(74,12148088989),(75,17114833077),(76,837764648178663557),(78,7674768869354344947848),(81,13909241396178469691399),(83,389300641935207681905832873525591345864708),(85,3189150858733424164177580376726053472253952017),(86,631416522060117070122515152917),(87,65894058146388948185825332),(88,462801633169902456724724302063347186245638),(90,1040449725315408017),(99,347116096655197273179252215441799596195861),(102,103367843595028905834700873),(109,5131954766689412173929832876589084),(111,108203214782563847118569513),(115,896324638145159302),(116,1040433780048076967),(118,116010960257179),(134,117111411613843),(142,959382182841196677),(158,122060489285782),(172,10404369016175280226331),(173,2150158273491421285300415744196626),(179,123159597981865),(180,122060220809351),(188,160630060596891669320068071977207424327702),(190,140204511649982),(199,14295728309),(200,15385134061506068627509),(202,544759511306613043529272934533),(204,118211795378312),(209,703177749932507118923143110676),(214,292182261315732151377418469398),(217,1139527817807634633),(219,14832672917),(230,31240913386210273125364440671700057763868808830997),(232,140200350490772),(233,1441853),(234,16980385997),(235,15101313169),(236,8117526769116613157012),(245,10773348923201055662084),(246,140203236507807),(249,1044958822098567304),(258,9297875168512487489660),(261,108203325431501441642864647),(264,10847144907794660253702),(281,107598235323379625314820132),(284,711654512695975969),(289,15101296847),(294,139103322087612),(295,20740267550940634260273044239608326217690979229291307411406852),(296,1697890048424689700),(297,37480611392548597035008028),(300,35665599313614971095662612),(304,12483674284),(323,1067474069576982676),(328,886458764233252442973650935846),(330,1396180759026720783),(335,1396180761509871635),(344,9408839381174497566870),(351,127005338443912),(356,12483698833),(358,1139528917520589001),(359,11437512807084961734697),(361,846818997065652296494661386310),(374,1391947130046575228457241343839208021609442529366812187752602557390854),(375,556753465871377419681603029749066159669254),(381,71951727107389222547481934289145503782),(383,14647106643978392584196),(384,103366241058964),(388,124833028388014799813304358),(389,16980025492),(392,170428463366166),(396,1396180759227973654),(400,10921089541962830520358),(402,11363433064927097757716),(409,122060220784775),(410,2039977),(421,129660504256460463429287955),(425,103915996954781),(427,139100905914525),(434,3800484180132679155720),(435,139102986346669),(436,10920940922625371480072),(437,107598235332395619655786537),(446,12819202207),(447,17114325164),(451,1144053403506163764),(454,10957937993567776972841),(461,13490266278),(466,108311694327940),(467,109411205955716),(468,116008275722372),(469,124804368744580),(478,7261835529744121292993717613133828),(484,112163609419908),(485,1148557009912430780),(494,12027664488512367419398),(496,12027736550504854511622),(504,16980222109),(506,1139534415213011140),(507,1035941177416278150),(508,1035945575865442438),(514,1441855),(531,123709018398917),(534,15053020595190753755202),(536,112709740839044),(538,119989023840511190087385094),(539,113809252466820),(541,11812462749),(542,120406322233476),(543,886468435639809360009666158599),(544,224307217989731),(548,1135037963551768748),(560,623995532539951397781544075397),(566,108203214755541699263078479),(570,12685058222),(594,8043748802220925706372),(601,12685000861),(604,1135037963552030924),(611,1540255),(617,9224371956933029240979),(618,108203214755541699262930991),(630,120960574849172),(633,1022438075987951764),(634,1139540462862508180),(639,12617996333166656798742),(642,139104060407996),(645,118211594215559),(665,105015844151461),(666,12617769105),(669,1040449725517078678),(670,11812569247),(677,67103316016415098771914884),(678,139102516822173),(692,16980091054),(742,1144037465621446814),(744,1612349146651205673),(752,16711852233),(753,8781695141207319584934),(761,17114800359),(770,1139534415078768836),(778,886400735498763035597200875593),(782,1076488417469587590),(783,136904701436071),(803,841827035254919523731119710245),(808,139100905971886),(814,12752167057),(815,17114300561),(816,117108055801989),(817,2515281263158786803703400460992540),(822,1639378441399271468),(827,138554371571884),(830,314470321470415540720478142508),(831,1648378493358686254),(832,1648386740299874350),(841,1144045712428351662),(843,1148557009106747569),(848,1148557009039925461),(852,1071984268623061157),(856,117110136520868),(866,15790962431127678763058),(876,12839492374438441771036),(897,140202833682591),(898,13490184327),(900,169328817643540),(902,9335151500565008490670),(907,1148541615004549255),(909,119688268305299409180672066),(917,17114710193),(927,1139548157161939118),(930,134152566751389),(931,1148536116574019782),(937,73752518736290700198477972),(938,17114579116),(952,1751936540138848260),(953,1134975279375392805),(954,1769950938648330244),(955,1787965337157812228),(956,108202661339679548613402660),(957,124824616379946375282081811),(958,1823994134176776196),(959,1842008532686258180),(960,9924825742699498405954),(961,1032474637598514425730978979908),(962,3514653),(963,3547445),(964,38386973855493776128655380),(965,140200551817364),(967,1013429776952918153),(970,140204713083070),(971,3547409),(972,1751958533056086060),(973,1769972931565568044),(974,126941269622481847775969294),(977,1148545462221480112),(979,12148007057),(981,3350811),(982,1866130252360779871084523250941964),(983,139104663568468),(984,3547421),(985,3383583),(986,108203214782563847118823462),(987,3514655),(988,3547423),(989,1523889),(990,2089141),(991,140204712648885),(994,3252517),(995,17114652849),(1001,2892073),(1002,3481897),(1003,732891939054826197901231071249),(1004,3547433),(1006,14499618272979467206722),(1007,1783483730447679532),(1008,103366240985236),(1009,1819512527466643500),(1010,140202632011933),(1011,14942340130748496445506),(1012,13208413748962578186278),(1013,3910970979345934680080),(1015,9335178535359059845294),(1017,13208413752811003355174),(1018,3121461),(1021,109956867596293),(1026,3547447),(1027,140200350310545),(1028,12483698857),(1029,1013429776952729733),(1030,1040455222471213252),(1031,3350845),(1034,1693419987324821589),(1036,14295302277),(1037,3187015),(1039,11363649242107861958661),(1040,1387177408666705956),(1041,981897982156251301),(1043,3187055),(1045,3252551),(1048,139102651064477),(1050,3449161),(1051,3481929),(1052,3514697),(1053,120958427046042),(1054,139102919499976),(1055,14610298737421724516418),(1056,15385134061506068627506),(1057,15938536383717355175986),(1058,9408974512256821100716),(1060,11812585629),(1063,3514711),(1064,12581242475300793319484),(1066,2535551290943898797158613677056029),(1068,71939646596761015184359593),(1070,117658348609669),(1072,2109625641027444646753116438708246),(1082,4464598511229095051300),(1087,3514721),(1088,3219821),(1090,80273342496875),(1091,756685010740740136),(1092,80273342496868),(1093,900800198816596040),(1094,954843394345042004),(1096,2810167),(1097,3121509),(1098,1072180899965914560911177662502),(1099,63140865368410444705342629295335899156),(1101,2393596711475411687838498813190182),(1103,3449191),(1104,3481959),(1107,108202661339683947062591529),(1108,1134987379439861884),(1111,1143994578694602878),(1114,963850593599782998),(1116,4464580491881843695638),(1117,15237560108916392214578),(1118,1035908187637710950),(1119,1008886589873487968),(1120,810728206269186100),(1121,981897982155816976),(1124,3449209),(1126,3088743),(1129,31133566489239492302766102),(1131,36573474445607390108893204),(1132,881506399244266231986032812052),(1133,107598382910851808959569961),(1134,3416445),(1135,126034354072493372836585513),(1136,12617900199),(1138,3383679),(1139,127008694149255),(1147,963880279541031001),(1150,109959283810345),(1156,11474329710398611537961),(1165,94569275629705),(1177,126035202699298451896287282),(1180,122060489285767),(1181,711649014467035166),(1193,1022571721747150195846537592854),(1195,9261364524271848161428),(1196,9002826357370625622153),(1198,15237433991633412866070),(1199,140203236368585),(1200,126035128849273411341033549),(1201,42039289830444384228009018187709849641),(1202,126451958226985),(1206,36573806527533662142373929),(1207,113944505508479128345944084),(1210,1117012568181407864),(1223,1544799547535278102),(1231,6004316231099708897217022970101764),(1235,13221675141),(1238,9335178535360200933549),(1240,1396185709312122911),(1242,1013420430365892744),(1243,9371954918370355814558),(1244,963886881912594521),(1245,16711999689),(1246,257522056942897136030431387656),(1247,13490266262),(1248,1148547662855143593),(1251,1116972980930379896),(1253,1144024264971296837),(1255,1144024264971591785),(1286,247610980067397176060280905734),(1292,11363649245956354228265),(1297,1387212592636117012),(1304,31133566426179749523259409),(1306,9298064316948259307644),(1310,954873080286290009),(1311,103366958043230825345597513),(1312,103366958043227526810714191),(1313,1008923978503233625),(1315,103367511432038939215175702),(1316,3416421),(1317,3383639),(1318,103669226351082535891025928),(1319,3383607),(1320,3456788386828941772213592664506104151971774468),(1322,140203706269907),(1323,954873080286355540),(1324,837756402579759253),(1325,8302039248048467902494),(1326,12617996333166656643094),(1327,1396180759832076310),(1328,1396163717401845791),(1329,1148557009039884501),(1330,12544200349122673844244),(1331,140202162667679),(1332,16980025512),(1333,1013428127551529110),(1334,9002970490153102114949),(1335,134702322122872),(1336,108203214782563847118823494),(1337,1148557009576755388),(1338,4685936921012739637289),(1339,2810197),(1340,2072825),(1341,1148505326489878670),(1342,140204712886453),(1343,13023824702788266934294),(1344,14429520007),(1345,1387177408263856148),(1346,64987179143083960426365063),(1347,140204511576223),(1348,2941271),(1349,2548021),(1350,4464391318154217029652),(1351,16711753897),(1353,3416405),(1354,124522938512046053061689376),(1355,134705275658399),(1357,1148557009576886460),(1358,1693419987123503145),(1359,1008872844031746144),(1360,2040009),(1362,954868135906754644),(1363,990909029768831124),(1364,1540265),(1365,113944653095951862283403284),(1366,15101296841),(1367,169328347742228),(1368,136905640345652),(1369,1116974629257904180),(1370,139104060145843),(1371,139104663273524),(1372,1143996227424780340),(1373,262470492037476332793191841836),(1374,140203773083820),(1375,140204713042109),(1376,1103491867922202676),(1378,3300651863963010237463783144844848659146358790),(1379,12752224425),(1380,968384434159108228),(1381,1139548159443902652),(1382,139104999932085),(1383,17114202271),(1384,117108525678728),(1385,134704604430486),(1386,3088693),(1387,9298122900031526633561),(1389,1148541610709139598),(1391,139102516584605),(1392,139654620700759),(1394,1139527817807241364),(1395,1044947826982305928),(1397,3416373),(1398,139102986592444),(1399,139101979771037),(1400,2793781),(1401,1535756613347213332),(1402,217903139613466041255649902612),(1403,2109620692289638961272484285153300),(1404,128150748948012475185659933),(1405,3514709),(1406,127554691563656),(1407,139102985756733),(1408,2454463747326589378297016368119828),(1409,140202833797321),(1410,1013428126947205270),(1411,3383655),(1412,2941285),(1413,107900983300638041969311782),(1414,9335052421375286984858),(1415,247610980104290664207699984388),(1416,1148557008301629628),(1417,140202833739935),(1418,1144019321397502110),(1419,127008023060627),(1420,123709958095055),(1422,1556649),(1424,703187724824897537175839735820),(1425,1071984266475577509),(1426,1071967223843987592),(1427,110512261349512),(1428,16979984541),(1429,1013428127752904902),(1430,959379434061930644),(1431,7822320306140880773172),(1433,10537205893),(1434,140204712779966),(1435,1387154318989631508),(1436,2892105),(1437,140204713033950),(1438,262468981064678267941168398340),(1439,11437512807084156330006),(1441,169328817643556),(1444,103367843486943064869191750),(1445,255046176864326375480163336233),(1446,1139531116677685405),(1447,1396180759832076326),(1448,89464348029142593159110694),(1449,102762273731957281459183645),(1450,107598124629397786098835497),(1451,12617996333166656921670),(1452,8781695134059420057773),(1453,130857454665901),(1454,11474298200596664598550),(1456,140204578291884),(1457,1544799546729873430),(1458,130857454403693),(1460,102762421323925919114084425),(1461,8744801642614070255814),(1462,130857454403665),(1463,810694667070382132),(1464,900818887225417780),(1465,886458764233279465124794974246),(1467,257522057164172478927826354196),(1468,8117414155483744444549),(1469,1121531005711491109),(1470,26599578134324323012624406),(1471,140204713033918),(1472,13490110599),(1473,89464237222577360865640456),(1474,936828446616682629),(1475,13872496543861586862121),(1476,959376132037197956),(1477,13490167941),(1479,9408852905719624155286),(1481,1228821),(1482,12544457057050414456914),(1483,136354877857879),(1484,13490266260),(1485,123709823754441),(1486,1144030861974052948),(1487,1144013269788008500),(1488,3210012724991264808980),(1489,212949263467218831024366600196),(1490,1098996520874180756),(1491,2924887),(1492,140202833838287),(1493,130857454641328),(1494,97318054699140),(1495,1098981675722252456),(1496,7748766872050519959116362566647870),(1497,886400735498763035597402202185),(1499,102763306745121808962527252),(1500,2039989),(1502,900818889641631796),(1505,2150128559605231334346751075393563),(1506,1013420430366113928),(1507,2040021),(1508,16712106215),(1509,123709756727494),(1510,7221379649562506678158902086107156),(1512,9372062948129113825311),(1513,292182262422707962826025254932),(1514,103915996954748),(1516,140204511600799),(1518,8376927351593283010995480424947750),(1519,1134993975838171159),(1520,136905574113481),(1521,103065279950113134065795094),(1522,31133234447846165530722324),(1523,134152566751365),(1525,139103322087625),(1527,2535603289261842429467073706270749),(1529,16980287669),(1531,102765335886969917013393428),(1532,15101313231),(1533,123709488234655),(1534,13872496543862660718677),(1535,122060220833990),(1536,15101255887),(1537,123709018448029),(1538,15101173917),(1539,123709958086813),(1540,123709756727453),(1541,1148555909729329329),(1542,103670001114336381075226653),(1543,9372081014208897974367),(1544,139103322054813),(1545,2040039),(1546,3481957),(1547,1228933),(1548,12752117927),(1551,13909268418326325411862),(1552,75564874335441879278280861),(1553,103366240837765),(1554,8117414171977157157012),(1555,1035937873579024425),(1556,1540269),(1557,95668787273879),(1558,105014636109975),(1559,1135023662853726292),(1560,1135017065582633065),(1561,1135017065783959624),(1562,206716307046488),(1563,981901280825409620),(1564,9371792768440791842974),(1565,9408911461310067622054),(1566,99139185693987379016704008),(1567,140204511650014),(1568,118211795779765),(1569,140204511314095),(1570,15101296721),(1571,3166850113202627131669033295454382120826470417),(1572,1013430327111630998),(1573,15839396015),(1574,812120101089506725772176728081),(1575,1540159),(1576,516157),(1577,1148556455256752158),(1578,138550612820088),(1579,140204511314031),(1580,13208332683068834390054),(1582,959377233696587923),(1583,17114202287),(1585,28412966877258715729666079),(1586,139653010104420),(1587,860283745827127432),(1589,1144013269788205108),(1591,1135006070667681844),(1592,102763306749625409194074141),(1593,1135011022027219100),(1595,119860593524836),(1596,9002970490149545255045),(1597,1098995421160833157),(1598,846786653983331405525146026057),(1599,136901277941812),(1600,15100272733),(1601,140202632265900),(1602,123709353959581),(1603,1482925),(1604,1035914782559625239),(1605,1135017065582338117),(1606,7896021713497137275014),(1609,1144050653183541345),(1610,8458230324885248585012813404741700),(1612,140204712902846),(1613,1144052852273913953),(1614,138003139313814),(1615,1612345298226110505),(1616,114358941221000),(1617,1144032512986611838),(1619,299617156656127344561180975112),(1620,12544222869320035377220),(1621,128453903023866384885268516),(1622,77078171589914098054824056),(1624,1139544860908814523),(1626,140204712845471),(1627,1148536116574019785),(1628,11437512777946494058503),(1629,1144034165945630846),(1630,140200350449823),(1631,9371702663459204046949),(1632,38085074311364760144543774),(1633,1098999269653364757),(1634,968387732626989206),(1635,1148557009576632508),(1636,1148557009576493229),(1637,954862087519248519),(1638,37480722203628425615786028),(1639,841876000882869249504308797522),(1640,107598382910851807147368453),(1641,1040453574143393993),(1642,2555846082366163931527589801771038),(1643,25390246441303524251942918),(1644,1603340298196131876),(1645,122060220711071),(1647,11437512777947031134246),(1649,103366958002694580072947734),(1650,108203214755541699262603271),(1651,108203214755541699464142895),(1653,886400735277397600364078424137),(1654,103915996545052),(1655,1396180761509675027),(1656,9298163434072474353694),(1657,11953868506667541897220),(1659,1148545463832150192),(1660,13134568226422474448964),(1661,140204713017525),(1663,37480722140567033904218156),(1665,140203236507838),(1666,134702322122836),(1667,1148548761964232863),(1668,8781695141208057897161),(1669,881444743842984925567394422825),(1670,1148544913740849353),(1671,13135104156977221902372),(1673,108312969494662),(1674,881451090740431394915691765796),(1675,10920940888539839766533),(1677,1040449725718405270),(1679,3088713),(1680,1148545463832068262),(1681,139649856028688),(1682,1603340298196131908),(1683,623995532539951397781544075412),(1684,1616858794599186520),(1685,140204712566957),(1687,981902380337037398),(1688,9408879931166014644392),(1689,77078171553884201188122744),(1691,9335169515514481582200),(1694,6530611328384835592200),(1696,812120101569158100485777981445),(1697,1148548761763111110),(1698,1148544912331448496),(1699,12147892357),(1700,1040453574143418569),(1701,1040449725382860936),(1702,1117012568382709880),(1703,9002970490153035006084),(1704,14429888659),(1705,13909268418326325149718),(1707,140204444541150),(1708,2941239),(1709,1044947826982289544),(1711,103367511432038939215151123),(1713,1130537659036631188),(1714,140200484135007),(1715,999917328870326343),(1716,13208337187768711561257),(1717,107598382910851810973065293),(1718,8560244123836441755780),(1719,8560329705973257404550),(1720,1044949476249747589),(1721,8560244127685135638726),(1722,7674750867053080666247),(1723,11437981243027986300966),(1724,1040453574142902404),(1725,140204712829133),(1726,107599010100150317097787465),(1727,299612018352391546368361283606),(1728,130305551278212),(1729,11437512807084156174343),(1730,1765480330611507246),(1731,11812593831),(1732,9150566960191495512184),(1733,140202431144134),(1734,69521167673662057521266836),(1735,1148544913740734662),(1736,9298149904584713142300),(1737,102763306808175503287689289),(1738,1144031961485680726),(1739,123709957988553),(1740,123708951306399),(1741,1035950524204638342),(1742,7416406361532837953576),(1743,1204360),(1744,13490364549),(1745,127555094257828),(1746,64080447947945132453707920),(1747,15827720793143261036564),(1748,1134999473597915176),(1749,812120101569158107083049582600),(1750,1035941177416278153),(1751,69521536631063728872407177),(1752,1144052858179297366),(1753,15975150612950527803412),(1754,15975623494759893843988),(1755,1134999473195065384),(1756,9371927887426607882361),(1758,123709957972125),(1759,92919873962120),(1760,136900472963112),(1761,1144006672718241832),(1762,950370032092782724),(1763,6678527591384127406120),(1764,69521167673658758919274630),(1765,140204712829085),(1766,10671497351),(1767,1144031963700273247),(1768,12618117933655130808351),(1769,1144052852139696225),(1770,1212551),(1771,1116985074954018856),(1772,1135006620222169185),(1773,139654889152609),(1774,959370086871089300),(1775,2393557093766823631470800968851478),(1776,103367511432038389325045791),(1777,1071986467646464175),(1778,990909029500035205),(1779,17115859209289541455071325853751853129),(1780,118211795796118),(1781,217903139613466045104142041108),(1782,130857722839121),(1783,103366958029716727928528918),(1784,9408852908469007302810),(1786,124523196739434889154707464),(1787,16644751479),(1788,1062977070509400240),(1789,102762421346446116274118676),(1790,15101313225),(1791,122060220211335),(1793,140201625632927),(1794,3088695),(1795,1098999269653364869),(1796,1121517267790217349),(1797,15101288603),(1798,1144037459044016224),(1799,10067443733),(1800,17114808495),(1801,140202833739983),(1802,1135030259923492960),(1803,15101296845),(1804,1535760461839351828),(1805,1117020816129196073),(1807,140202632265903),(1808,110510986133639),(1809,15089819494550180372486),(1810,549711270947250233615007760526),(1811,10921319225543356612616),(1812,69521425950599287018160262),(1813,8781695141208057831625),(1814,9408884439714182586569),(1815,1148536116775346377),(1816,846844682976075229936818307094),(1818,140202162692255),(1819,792726454291046533),(1820,1396220895764561942),(1821,11363613230904304435253),(1822,1116979029250982008),(1823,1139534415078768788),(1824,1139548161054572701),(1825,1040455223679312073),(1827,1148548761964372158),(1828,140202833731774),(1829,1396185709312000031),(1830,140202833797328),(1831,107598235323386772274618404),(1834,140204712976574),(1837,139104060407965),(1838,9371954918371362455710),(1839,123709488226505),(1840,11363577188362316300317),(1841,16979927197),(1842,262463237744553761983627837444),(1843,17114144927),(1846,110512261218452),(1847,963862685005815845),(1848,9298059812248247607377),(1849,267426484283635801780595769380),(1850,117111478722729),(1852,123709957988497),(1853,7383678546517717019819654160678953),(1854,1860051524471373874),(1855,118211594543254),(1856,247607956756593339174915981316),(1857,302093036513242585241462652948),(1858,1008926177124515936),(1859,1139541563179376841),(1860,1098995421161300116),(1861,11342610565),(1862,262470492037476332790507159556),(1863,1121499673456427156),(1864,1148544913002610895),(1866,113945612425733335698161686),(1867,140202632241307),(1868,11363649242107862130708),(1869,1044931881915957381),(1870,846787561231098438158222172230),(1871,139653412757623),(1873,2028486098790218399601680219283477),(1874,1148544912062988454),(1875,119687567288493311217205314),(1877,17614096571487847391846150224063021060),(1879,120960574890117),(1880,14295416979),(1881,1071984270166999175),(1882,71939609680754868823064710),(1883,107598235323386772274356229),(1884,963883583378350217),(1885,1071983720075411495),(1887,2150098843603384418182525842767876),(1888,462800636147486141472262206144633223823364),(1892,139104060448925),(1893,10067542025),(1896,1040455772025512102),(1897,421971238626495623837709520239032994414596),(1899,15053110685878018875453),(1901,119688342168844044039979074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b2065cb9913c1 0x428e84bd018e 0x24da056c7bd0b22 0x231c40a40c79cce) (w 0x2b406ec4df1526 0x100a056c51d097a 0x388a071c46f08d6 0x321c29e40f58146)) (q (w 0x231c5fe40fb85a2 0x278c5b481019526 0x1bac25e80f11732 0x496000898b0a3a) (w 0x1bac25e80ad1602 0x2a4c5ca40ad8a3a 0x12f440a88c700e6 0xd641bf412b8a3a))) (q (q (w 0x5761cb839902af 0xb1423a837f0725 0x10b20aec15d057a 0x2a4c4b084df01ea) (w 0x26244b88815118e 0xac000851d097a 0xe641af837e8307 0x6261688185872e)) (q (w 0x265c58080fd1246 0x69e28e86eb097a 0x6ae54988c71869 0x4b40e7ca7719c5) (w 0x1044c8899b09ba 0x2da2020c51d097a 0x10407e891d0356 0x21241bf82851382)))) (q (q (q (w 0xe0c168851d097a 0x69c16883970732 0x12f458080f11732 0x166c2c8851d0dd6) (w 0x16842c8812b0306 0x28a2020c0ad0b4a 0x292c67184490c8a 0x11d4426812d055e)) (q (w 0x2aa46438b69072e 0x12f45cc89e305a2 0x2b6000898b0a3a 0x11d417e82a90479) (w 0x1dc1688aa9072e 0x2b40838115115e 0x372056c0011316 0x147425e8041024a))) (q (q (w 0x22432781f28083 0x60e00a80ae81bb 0xb141bf41a7802e 0x4aa0d5c3930732) (w 0x37f44bb412b8b22 0x24d42cd81cd12fa 0x245401585910fca 0x4ac0e6c97101fa)) (q (w 0x2a4c52584df09ba 0x262c40a88c7118a 0x428e86eb097a 0x164407880728257) (w 0xe0c259892480e7 0xe641cb899901fa 0x104095807305a2 0x4ae4028a6080e7))))) (q (q (q (q (w 0x1cc50f422791a2 0x1bac25e8b010082 0xd4440440418a3a 0x2b1a039cacf0356) (w 0x221a11bc35d0f7e 0xe5a124c011002e 0xd841a8837f1012 0xc2c0e6424b8356)) (q (w 0x292c26f84dd01e2 0x205446388c51526 0x428e86eb097a 0x262a0e6c0410496) (w 0x1dda12ec00100b2 0x13741dc8ea70146 0x147425e88c71526 0x287c07b80ff0056))) (q (q (w 0x2c0412e89a5102a 0x97e28e86eb097a 0xe4c0cb83311011 0x24c41b185811652) (w 0x284c078838701fa 0x262c12f8b0104cb 0x147437584bd039a 0x387a020c0410002)) (q (w 0x17bc30041cd8712 0x2e471281c284bf 0x12f407a40b9826e 0x5400340f58a3a) (w 0x2244da40078022 0x9be1ea850284db 0xac2146c5ef0c05 0x19e43b042998712)))) (q (q (q (w 0x9be097826e854f 0x2622158c5d70081 0xd6c3f040cb8196 0x22fa15bc1111076) (w 0x25f215cc105021e 0x159c49180010312 0xd2a15dc0410aba 0xa43bb829f02b2)) (q (w 0xb6407a82f509c2 0x147437584bd0146 0x23443c38805119e 0x5663d588c71526) (w 0x138216dc24b125d 0x16a422588771c46 0x21aa186c53119aa 0xc3436c886f02b2))) (q (q (w 0x12f428e80a30a62 0x28420acc8c71526 0xaec158897d0496 0x1f040f542bb8002) (w 0x100c021830c83d7 0x231c54980e3081a 0x1792071c8cf1072 0x1644020830d8aa2)) (q (w 0xd0c0f542bb8576 0xed471d8aaf0ee2 0x1e1c07184db0766 0x33542358c3511a2) (w 0x38e2b185310056 0xbca0f5c1891239 0x1694216873501ea 0x1e1c01582d90a62)))))) (q (q (q (q (q (w 0x158c28e8c3511a2 0xc8e4df89e2863f 0x140c090812701c6 0x231466a8a4b08de) (w 0x269461a80a3063e 0x147437584bd056e 0x44c585310aa2 0x159c498855d0ac6)) (q (w 0x38e15d89cd0082 0xaec071825d1475 0x994511839284bb 0xade16c8a6106de) (w 0xbcc18fc339098d 0xadc4a8815901fa 0xb6446888050f0e 0xac412e89a5186a))) (q (q (w 0x262c4e680e31476 0x428e80410576 0x38e241875a8083 0x172a0accb9309bd) (w 0x97664c8b7f090e 0x2fa158c64f0835 0x6fc2978489002a 0xee40af883f14f6)) (q (w 0xe5406d82c30f76 0x24541b183f1100e 0x25c44c08b531482 0x1dac4c4830b1caa) (w 0x137407880270eee 0xac28e84bd09be 0x36e49a83851496 0xd8c72d86970729)))) (q (q (q (w 0x15742af8989122a 0x24d41c280db0aa2 0x4b4093812f1526 0x22e446388c50242) (w 0x36e0208001102a 0x92c3b58e6717bd 0x3b5c45d42b79172 0xada15dc77f0bf2)) (q (w 0xaea06dc0db0082 0x138417a82f3103e 0x5c00a8018856f 0xa6400142bb8022) (w 0x4b449a85bb070a 0x25f44b888b90242 0x36c0ae80038002 0x2e645b843278082))) (q (q (w 0x235c54980f109ba 0x31c6e8812d10b6 0x6244d189170ace 0x12f400183270496) (w 0xe06d80410a3a 0x31e258864f0d59 0x12f41e7815b0161 0x3b02058c5590a3a)) (q (w 0xb7401a43278052 0xca609088b8806b 0x155c45d85f9049d 0x138427e80290e5e) (w 0x2abc1798c7109be 0x292c50880f1049f 0x92c0a387871526 0x30d446888c7118a))))) (q (q (q (q (w 0x1bac25e832905b2 0x44be89b30a3a 0xbd415b83268653 0xbc2193c4e109be) (w 0x104194432b83ce 0x52194c00301b6 0x9e405f819b0afe 0x5841ca82610592)) (q (w 0x1d8424584b302be 0xe1456d8299037e 0x57e49a89150b76 0x9e675187111081) (w 0x1c6c26e8b6902b6 0x57c73681eb079e 0x4840968a4b09fa 0x22e446388c50eee))) (q (q (w 0x12f416c8c350146 0x104000851d0dd6 0x3fc07b80f10056 0x404194800301fa) (w 0x62416d41018dd6 0x22e4090812d02be 0x407880fd0202 0x40619480030082)) (q (w 0x1e1c5498a4b049d 0x30d446888c7118a 0x147437584bd05b2 0xac00180db0082) (w 0xadc74040db8202 0x137c270802904d6 0x1e1c5498aaf05e6 0x234446388c5024e)))) (q (q (q (w 0xb6461a80a31172 0x1bac25e810101b6 0xc02080010a3a 0x1c6c26e40038056) (w 0x147425e83cf02b6 0x1a0c16386a681b7 0x5412441018c8a 0x159c0568a1e82bf)) (q (w 0x25407d893112a2 0x16451d80011316 0xc000898b134a 0x13f415b82ec815b) (w 0x2a4c52584df064e 0x234446388c50f0e 0xb6461a80a3024e 0x22e4090814701e2))) (q (q (w 0x1bac25e8a130ed6 0xc4e680410a3a 0x49413c41eb815a 0x3fc3bb871b01b6) (w 0x49c05182d9139a 0x13f41e788c71526 0x147461a88c51496 0x48419184bd0dd6)) (q (w 0x262c02080ad1172 0x56a06dc0030002 0x36c27084df0aae 0x23145498a4b09fa) (w 0x12f461a8127118e 0xc8c4e6851d0dd6 0x262c02088b90242 0x3a0206dc0030002))))))) (q (q (q (q (q (q (w 0x1384014826b0766 0x1e1c5498aaf05e6 0x28c09388d1118e 0x28ec13282d9186a) (w 0x22e4090832301b6 0x12f405681eb0baa 0x44c580410a3a 0x24d2001c003139a)) (q (w 0x221c45c81330b4e 0x51c6d08dd50242 0x106000897101e2 0x1d1404080791b8d) (w 0x48437181110286 0x157c45c8989122a 0x147426f85990ed6 0x20544638a93097a))) (q (q (w 0xc3426f40ad8002 0x231c54984bd0a3a 0x4846ce40db902a 0x368406d85911172) (w 0x25c402080ad12fa 0xa4c10840418002 0x36a2056ccef053e 0xc00080f10616)) (q (w 0x49c67180ac81b7 0x10b43e6826f0efe 0x2b64b9859f0fce 0x24544c481110615) (w 0x49c0ad80b10aae 0x2b445c84fd0092 0x138426f844b076a 0x1044bb80cd01b6)))) (q (q (q (w 0x23144028a931496 0x25c440a88d1118e 0x147437584bd12e6 0xa020c0030002) (w 0x3ec60740ad8eca 0xc3a484f700b2 0xdf206dc041015a 0x4961c98399058a)) (q (w 0xd440f5c8090a79 0x31bc092c12506c2 0xc2d380db126e 0x234c50e40db8082) (w 0x8f415f81db144e 0x7140bc8a1c8493 0x2f7c1248085121a 0x14f41b782a9129e))) (q (q (w 0x2f540658809072e 0xd746768359069a 0x36c37580ad1552 0x8f2065c0410002) (w 0x2024109c21300ee 0xd345ea82fd1152 0x4540568aa906ba 0x32e02080cb020e)) (q (w 0x8f2124c769132d 0x6045fb424f83fe 0x2a4c4cc8b6902f2 0xdbc0968dd110b6) (w 0x24dc5948397122e 0x1d944d1812505a2 0x1bac25e8b991322 0x10406d80cb0a3a))))) (q (q (q (q (w 0x92400141798006 0x2dc427041818196 0x216c2a88a93155a 0x24dc0968a4711ae) (w 0x2b44d18181024a 0x36c065817901e2 0x147437584bd0082 0x2b614b82108083)) (q (w 0xed4270801d0811 0x36e1da8eaa8197 0x20e44638a930195 0x110449940cb919e) (w 0x16bc2dc81a682f3 0x846168843a8303 0x92607b80ff1cc9 0xecc06d877f02f1))) (q (q (w 0x111c2164179876a 0x36c06584030efe 0x2c3a065c8cf1072 0xbd422580290bf2) (w 0x2ab44be426589c2 0x2e4c132426f92ee 0x1e1c01580a30196 0x21042d1859f1526)) (q (w 0xa7c46384bd0e9a 0x1d4418a84fb0242 0x201437582d90006 0x10428e8c3511a2) (w 0x1d4418a812102b2 0x2a4c25e82d90dd6 0x30d44688805118e 0x32e00180410a3a)))) (q (q (q (w 0x2b65a780ad0ead 0xe4c3ef83390655 0x11041b7837706e6 0x198c38a8841015a) (w 0x383c032840d088e 0x136c3bb87750f96 0x437580ff01ea 0x20e4472878705b2)) (q (w 0x3340908765119e 0x231c54980b107a6 0x28c4628a4b16ae 0x32c45c8127097a) (w 0x234440287690056 0x104001851d186a 0x2c63dd8394815b 0xf4c0bc80ad09c1))) (q (q (w 0x28c16c86eb019a 0x231c549802b097a 0x23145258b570006 0x22e4093851d186a) (w 0x2aa2051c0410196 0xb645c982f30672 0x42a880a304de 0xc3b488d10f0e)) (q (w 0x22e4090851d186a 0x4840ac80410196 0x231c54980cb1172 0xe28e84bd186a) (w 0x260c3b28059145d 0xc4ce80010006 0x28e0888b988083 0x2674000815d1305)))))) (q (q (q (q (q (w 0x600180411466 0xb6461a8e7d1189 0x159c1a288508083 0x1bac02040ad98e2) (w 0xc28e8001097a 0xe75c82448003 0x1060998137138d 0x16dc2d6857f12e9)) (q (w 0x4b42cd8a468197 0x277c6d08040819b 0x56625b85ea81eb 0x3d64ef80f5137d) (w 0x2c620bcc5b912e9 0x1a3435542658b72 0x9e62e0897484df 0x73e25e81cf16d1))) (q (q (w 0x22ba149c059146d 0x1dc454429f80ee 0xd4c18042b780fe 0x1ddc75342c78222) (w 0xb6e5448bb28593 0xbb62b7857f002d 0x2ec2186c16112e9 0x217c42788a111d6)) (q (w 0xf642d1867b09fa 0x4b45f184dc8647 0xeb41e6894d0ace 0x37413680f5125a) (w 0xfec37c84bd0146 0x2a4c5b48a1a8147 0x169c0968a4710b6 0x57407d8a39129a)))) (q (q (q (w 0x1be425e80a313be 0x25604a892d0ace 0x37413684b1084d 0x25428d89df0147) (w 0x269a04ac001141e 0x1a3c59d40dd90ba 0x404a829281eb 0x16b42db8974812b)) (q (w 0x1d9c0ae8a3881f7 0x172413c426d8002 0xc9e29f858a84f3 0x404a826d0525) (w 0x9b639885fe812b 0x268204ac3350129 0x1a2c2244293866a 0xa4a194c4b306be))) (q (q (w 0x60a04ac001012a 0x69a0c1c56f05da 0x812176c56d0afa 0x11e41fc4205826e) (w 0x3a32195c41b083e 0x4cc457433f87aa 0xb6c51f4137826e 0xd1e25e8de685b7)) (q (w 0x286a1a5cb6118ad 0x22ec3c382f70bee 0xb641a9c857109a 0x24b407e8c71015a) (w 0xb441cc83390422 0x1ab42508eb88423 0x289432282bf10b2 0x23ac18d87570c1e))))) (q (q (q (q (w 0x216c42788051082 0x9541578a4710c6 0x169c1c582d9025a 0x28e43878211129a) (w 0x425e84f715c2 0xdbc1cc832d07f6 0x2892108c2d1072e 0x3f42b3810117ca)) (q (w 0x25344968285025a 0x844567818906fe 0xb440008399072e 0x4b46ef892c8203) (w 0xe5c1c18df70966 0x2b3c4a6859b0732 0x283c2ae87671472 0xb4400084f70202))) (q (q (w 0x8460518a0e8203 0x101418d437b93be 0x4b45238863100a 0x25342cd8df705b2) (w 0xdec3b38a39159e 0x277c0448b270402 0x427b82d10202 0x4060008a37012a)) (q (w 0x25d218dc4a90d5d 0x146c1bd43878b5a 0xcd400081010a32 0xe26259892e8203) (w 0xbd4760802909c1 0x291a014caeb1526 0xc340df43a3931e 0x2bdc36082f6861b)))) (q (q (q (w 0x15b42be89748773 0x15b423e8974877f 0x277c5f585e50bd2 0x2f444a643df941e) (w 0xee21fcc1250496 0x25d21dcc4e115e2 0x2fac2f28d990ada 0xfe4080440593be)) (q (w 0xf6c5be44218002 0x2fac4ef43db841e 0x398c4964423941e 0xdea214c0fd084b) (w 0x2a4c21484e10766 0x92c5708a4710b6 0x10840808095097a 0x16bc4ba437b8002))) (q (q (w 0x4b44a644299b32 0xdec220c1250857 0x10921bdc0010202 0x291c42d8a9316a6) (w 0x92c212c4bd15c2 0x10840008101012a 0x4080844106f6 0xdee2028a0e8203)) (q (w 0x277c1bd84230851 0xaf4386437b941e 0x286a202cb2906c6 0x1092080c0010202) (w 0x24c2210c94d025a 0xdf41c9442581fa 0x110658383bc8853 0xbd45bb87f10776)))))))) (q (q (q (q (q (q (q (w 0xb640f185ef071a 0x2bec2ad84de888b 0xbcc6f587f9158a 0x3b4a223c2d9097a) (w 0xad4114846b83c2 0xdcc22383390722 0x216c1678b4906de 0x4bc01487ff0fa2)) (q (w 0xb6437884bd024e 0x1402014c4450412 0x4bc1ed444796c6 0xe4c151870c87b7) (w 0xecc57a44778732 0x320426f448b83c6 0x1fe45258afb0a02 0x137a24cc4bd0fe2))) (q (q (w 0x2d4a24dc1e315e6 0xf545be44db95f6 0x125c62644fd840e 0x14c63208a148a5f) (w 0x226444787d90881 0xb642f781e30c02 0x14de34d872a8883 0x15a429cc37f1885)) (q (w 0xecc0f183b88aaf 0x155e38e85568773 0x293c184455b86c2 0x162655089908613) (w 0x167e07e8af316a5 0x122c2d0c6c115ed 0x36a245c1e30766 0xde41d140db873a)))) (q (q (q (w 0x2bfc46c43a38b4e 0x1bd430a45a385f2 0x16a634286268b4b 0x1d0a2e4c67106fd) (w 0x19c41be45d78e3e 0x2a6a2f3c7410722 0x1ab22f8ce550b92 0x30843dd45f78d0a)) (q (w 0x126417a45f9872a 0xe8e09683a28933 0x1be41d184c71299 0xb642cf892d06c6) (w 0x17f653c84bd03c6 0x2ca42fe87c71471 0x12f416c859f125a 0x78c53c8001144a))) (q (q (w 0x29e40008101130e 0x183e53489a08b3f 0x29e400081010b3e 0x18562af892c8b3f) (w 0x126407e8c111259 0x253437c82d9025a 0x450789df06f6 0xcc43dd449983c6)) (q (w 0x2ca42c08393032e 0x3c407e892d06c6 0x29a44d084990916 0x261c25e859f141e) (w 0xcc653c80010202 0x286a245c2d90745 0xcc653c80010662 0x17f44c381250841))))) (q (q (q (q (w 0x286c2cc874914f2 0x1bc4245442194f2 0x108424cc37b129a 0x1724353442194f2) (w 0x167e3e386831caa 0x18ac21085c99472 0x108653c8a250662 0x261c2fec63d1435)) (q (w 0x368c6da88628cab 0xce42b48a4701fa 0x2ca41cc812d125a 0x4941fc82d1129a) (w 0x29e431582d90caa 0x18ac21085c90de2 0xfe653c8a250662 0x2684210c05914d1))) (q (q (w 0x261a1fcca7907f2 0x19e435345c99552 0x198e375848a8cab 0x281a335c8fd12ed) (w 0x1a5e4be867b8c76 0x1a6e31586ad0962 0x122e214848b1289 0x18ec21486631269)) (q (w 0xe6437582cb0916 0x1a6a245c33107f2 0x15a43dd86870ed2 0xcc4335848b06a2) (w 0x3a6c0ff448b87f2 0xd841a880e9047e 0xba434dc2d11552 0x1ae640482448d67)))) (q (q (q (w 0xcc431586b30915 0x1ace4b289808917 0x1acc0928663128d 0x122e1fc83310916) (w 0x167c35eccbf143d 0x18ec50f46d98c56 0x1a463488b7e8e1b 0xba4315869b0db1)) (q (w 0x259412589808d37 0xcc4245869b1452 0x18ec4b8448b87f2 0xcc4534869b9332) (w 0x2aa4388c48b07f2 0x264404486b88e27 0xd841a8835d01d2 0xcc431587110e26))) (q (q (w 0x1644c047118916 0xcc4388899b12ca 0x25fa245c48b07f2 0x18fc31c87119552) (w 0x216423c80028e27 0xb442b486870d5a 0x13dc1a8836101d2 0x18e44bf8713142a)) (q (w 0x18ac24583fb0c7e 0x29d2001c3f90662 0x1112198cb29056a 0x261c198892d01fa) (w 0x286c080860f0202 0x228475b83bc8663 0x1ffc4008a490faa 0xfe616c81e30bde)))))) (q (q (q (q (q (w 0x1bd41fc8c4f059d 0x122c04b89a08917 0x261c50d83311472 0xf7c3b043318202) (w 0x4b422385910b36 0x122e3188a1a87bf 0x29e400183310b92 0x18d431687108663)) (q (w 0x172600183310002 0x16642af802917a5 0x3f437a802b0932 0xa65158101130e) (w 0x25343fc84db06f5 0x82416c83df05e6 0xdfc07e86f5097a 0x4044c380291472))) (q (q (w 0x24b41b083390006 0x17241ae89a106c6 0x361c35c402994f2 0x122c4c388090112) (w 0xc014862b13be 0x29e42e4856906a2 0xdee1b189248053 0x1ae415580c7140d)) (q (w 0x198c49e42ab8112 0x1da44bf81250556 0x15a4000862b0f76 0x18b431a85c906a2) (w 0xf7e00180290002 0x122e12381db155d 0x24f40c68091188d 0x22411c88ff13b6)))) (q (q (q (w 0x292c520848b010a 0x215c42687870f62 0x18ac25e855f16a6 0x122e14580fd0002) (w 0x122c155824b13c5 0x18ac3dd897f024a 0x15a4000862d0c6a 0xdec1b183510672)) (q (w 0x18b42e4802b07be 0x266400180290002 0x431685c906ba 0x286a014c0030052) (w 0xee450d42ab8c5e 0x268407e84bd0c6e 0x261c155810086f7 0xd8c1ae892d06f6))) (q (q (w 0xa400183310672 0x18cc00042ab94f2 0xc01482ab0663 0xa6321859e8007) (w 0x15a41b0837f0d21 0x2c61be80b08557 0x5c00880151115 0xee60c8899c86f7)) (q (w 0x16a2063c687018d 0x127c2fb43df87ca 0x1a0c3428cba8917 0x136e33882608933) (w 0x16a6320864313bd 0xb3a2e4c6851c55 0x18c412f45f787f2 0x1112331cc1504bf))))) (q (q (q (q (w 0x293c53044458c62 0x1ae644885008d23 0x1c463fc8afb14c9 0x1792389c6f518f9) (w 0x7741784387870e 0x1c660878b788e2b 0x331a27ec12f09f9 0x190c1ef47298db6)) (q (w 0xdae318836a87bf 0x1722397c6f919dd 0xe8459e45c98c86 0x1d361348cfe8e6b) (w 0x2c3a3a8c6f51765 0x18d41b4439d873a 0x1e3631e8d0a86d3 0x3a72167c6f7059d))) (q (q (w 0xe7c50647938dd6 0x37e37b80de8f43 0x73a01ac0f30069 0x1bd45ee41cf8a36) (w 0x10fe37c843e8f53 0x2e20adc39f02b5 0x14641a340b98026 0xc8e3778322868f)) (q (w 0xa421cfc6f90745 0x18c473d4291841a 0x1eae318889a8747 0x111a220c6310881) (w 0x78c1de44478df2 0x2ae0e280aa877b 0x1d42002c6f90009 0x10c3d047518c5e)))) (q (q (q (w 0x1f061d98b4a8f43 0xfe205cc4390171 0x1bdc14843f98c62 0xca61b183288523) (w 0x136a3e1c3b309c1 0x136e3a185050e42 0x1a34356435786ae 0x198c3fb47c9893e)) (q (w 0x2c1c3ea83bc8cc7 0xc5c27c80de8f97 0x1f3610487ff113a 0x946cc89b1128d) (w 0xbd43f88a4f17d6 0x1f6e16c81e3088a 0x227418884f90c31 0x37a3f0c6f50ffe))) (q (q (w 0x27523f3c3111ab2 0x1fb628c851b1542 0x10720bcc5af02f1 0x127400847fd80f2) (w 0x2254426449d894e 0x356430c480990ae 0x204e456866c9023 0xf7c24582a10435)) (q (w 0x205e47388158c86 0xefc40b87db1435 0x261c4ef8aad0ada 0x146c28c8a0f1472) (w 0x10623edca790006 0x183a0dbc14d036e 0xe1a307ca790fb6 0x16dc6cb43878486))))))) (q (q (q (q (q (q (w 0x277c2118387077e 0x14643078387941e 0x84453c80030a36 0xc28d851913be) (w 0x1fb4001421194f2 0x146428d89d48847 0x283c28c80028c1f 0x19e42e844238846)) (q (w 0x1b8c1aa8bae8fb7 0x4b435c8e4a86ab 0x218235cc6f90b4e 0x26423f6c2090c6e) (w 0x249a40ec91d01fa 0x3f4492482d81fa 0x30444ef483b9332 0x3f449680030a36))) (q (q (w 0x29e421182111342 0x84610880f10616 0x16b438b8017015d 0x18b44c040af8b6e) (w 0x25fa211c96512fe 0x19ae47e866b0c72 0x1c5e4c586351451 0x21062b685af0bc9)) (q (w 0xe108851d0005 0x147650f862d1451 0x982423ca9f1411 0x194637186511962) (w 0x212e31c862d13b1 0x212c4eb86331429 0x5c00883aa9097 0x1b243a14851802a)))) (q (q (q (w 0x1dc1d248598d9e 0x25c431e899890bf 0x2bac52485a290c3 0x160c0af45a383c6) (w 0x133457248678ae2 0xdc27648698216 0x1c744d68a6290d7 0xb0c1ca486d8dc2)) (q (w 0x21c61b1835710df 0x21ce2b6857d186d 0x8fc74d828103fd 0x15c42c1897490ef) (w 0x225615182609123 0x1b4438f81b312e9 0x15c42c182ba8367 0x15e42c0891e9137))) (q (q (w 0xcec1a087e2916f 0x42e08589c69173 0xcfa45dc53f186d 0xcfe206840b0762) (w 0x78c002c1dd0009 0x69a1d8c02b05b2 0x40a465c5710b06 0x1dc601587710f3e)) (q (w 0x2d3a262c4c51abd 0x22fa1bbc3770406 0x32e2469c109022e 0xe9430248d5825e) (w 0x5400880170752 0x17ac121883d0956 0x13b2302c579155a 0x19c405848d781e2))))) (q (q (q (q (w 0x2c63a185050e42 0x236607980f90ef9 0x22e20b0c161186d 0x5840cb48b991b2) (w 0x22dc48f826507e2 0xce44f680f11172 0x99616c8a1882c3 0x1ffc0bb8aeb1d31)) (q (w 0x4b416c8a61035a 0x286c4848a60916f 0x15a43a148d985b2 0x122c15f88910366) (w 0x1b844c382d10112 0xafe1bc88d88367 0x53c0898587032d 0x4b445b81ad125a))) (q (q (w 0xce416c86f106f2 0xf943fe881491b3 0xf962b888911a9a 0xce446c80b11299) (w 0x86431347fd8dc2 0x13ac084840f074a 0x1ab44ba84cb09de 0x1eec34387c91d0e)) (q (w 0x253405883510ad2 0xf9475787fd057e 0x16a40d982231436 0x14843708bc913be) (w 0x6ce2ec85db0a3e 0x148451c802913bd 0x1b845e481b30a3e 0x21b40ff82468367)))) (q (q (q (w 0x193c3d188911d5e 0x198c50c42198112 0x298c50d866503c6 0x17bc0f18e72881f) (w 0xad43328a1b0c62 0x198e34487a30d4a 0x8664c382d10431 0x1f343bcc7790d01)) (q (w 0x28643f88aeb160e 0x198c3158a1b03c6 0x15c44488d4d08ce 0x82416c8a39081e) (w 0xe8c58488a6881f 0x103c1a0833b1436 0x28e46e5892d0e4e 0x23bc44088270432))) (q (q (w 0x1c9c51c876d11e2 0xaa42b4421985d2 0x9141d1c3970732 0x261c16880890c9e) (w 0x1f343a787e0881f 0x18c42f78a1915d6 0x3a62331c20905b2 0x1e1c1bb88d51172)) (q (w 0xcec45388a5100a 0x99c3fe8587125a 0x28ac16c8a750cc6 0x176c10c840f1436) (w 0x147c4ef802b0bb2 0x6cc5cb8521144a 0x9540fd41b394f2 0x1b4c36b873f023a)))))) (q (q (q (q (q (w 0xd74180830506aa 0x277c55986e102ce 0x14842ea80031342 0x6ce5e381b30a3e) (w 0x335a10cc0f9103d 0xbc416ec2f905ba 0x19942268a9b0672 0x25b40f188750416)) (q (w 0x2c1c46887870006 0x1bac31a8701118a 0x15c426584ea8417 0x232461a43558dc2) (w 0x37c6b287a88bb3 0x198e104895c8bb7 0xf640f187790ba1 0x228442784ff1436))) (q (q (w 0x82418b88011006 0xb64096824b130e 0x166c5cb8a250e92 0x3e41de473f929a) (w 0x2bac3ea88a11d32 0x1de616c87ff1002 0x2ddc3fb87d505dd 0x1cbc3ba80f9103e)) (q (w 0x18c42f7877911aa 0x1f3610482d903c6 0x1cfc03989871436 0x24b45cb8a25138a) (w 0x23bc47988271b96 0x6cc393876d11e2 0xaac2f840738e92 0x1ce37080730be3)))) (q (q (q (w 0x231c27f860b1869 0x1fc45758a4b12ba 0x8246a987008c17 0x35ac55d473f8c6a) (w 0x1844261898312fe 0x82410685dd07b2 0x257443f84ff0a02 0x23144678a491496)) (q (w 0x108c3328701118e 0xcec5398a9b0aa2 0xac37583390682 0x1f8c0f3897e87b3) (w 0x8341b8877d1306 0x2574530843f0412 0x23144028a4b160e 0xac375870111a2))) (q (q (w 0x3cc07c8423025a 0x92c1ec870905e2 0x166c0e3812d0c16 0x25121ecc2d90dc2) (w 0x130e1a0833b114e 0x2c1c2618a191289 0x1c0446888c50f0e 0xf6412589350c6a)) (q (w 0x28521ecc2d90dd6 0x130e51088b91d32 0x1c2417880f90009 0x80c1b884c31432) (w 0x257453088d5098a 0x231440287871496 0x2604359870111a2 0x32244a3859b0496))))) (q (q (q (q (w 0xb6437583d91442 0x1cfc48a40058056 0x24442cd812d0496 0x372c3758005124e) (w 0x29cc55f8760800b 0x57c43383d98b82 0xe147018d7b0dc2 0x29cc2b88c768987)) (q (w 0x31da308cd7b0dc2 0x18442b482990b82 0x380c6bd86e10416 0x201418b8121070a) (w 0x1bac31a870111a2 0x176a105c2d90412 0x2314583820b07a6 0x1bac31a82090e02))) (q (q (w 0x15c41ec420b870a 0x494261820b004a 0xe147018d7b0dc2 0x3c43844005800a) (w 0x1cf46f685dc8417 0x78c43a42998aa2 0x17c400243d98cca 0x160d986e100e6)) (q (w 0x277c14c83d314fd 0x1664448840f0d1a 0x330c5d04073944a 0x200c42785010976) (w 0x13ba207c12d14c2 0x1c7c265854f14b2 0x1eec1cb45db8dc2 0x24b239fc3510d67)))) (q (q (q (w 0x12ec2a68a1b0ef2 0x261c10482cf0d72 0x42442f454d86f2 0x13ac70384ef049e) (w 0xb6c3a586c48d73 0x12ec50d85ef0c5e 0xf4c27f884f0d72 0xaa4039839b13be)) (q (w 0x1b841b085690e7e 0x88c09682d905d2 0xb44594892d038e 0x28e42cc8a250a9a) (w 0x25340d9800515c2 0x6cc4a6854d1552 0x1ce0028a251472 0x2f4355847b0385))) (q (q (w 0xb6e448873d0d1a 0x70c0dd854902e1 0x13bc08483a5016e 0x1aca05bc4eb1c0e) (w 0xd841a881c386fa 0xad453a8a1a8977 0x1ace3bc8a1a8a9b 0xe541b786b9859e)) (q (w 0x2c42c3892d0a9a 0x1cc25d8125130e 0x28940028a390dc2 0xf9c6a6848c80e7) (w 0xe946c0868d0176 0x1c7c2758e0712ea 0x21a41ab87430da2 0x1b842c383f11cb6))))))))) (q (q (q (q (q (q (q (q (w 0x200c43f82988177 0x1b841bc8a61081e 0x25340e383390b32 0xd8c4968a3915c2) (w 0x15a434383510f76 0x11ec0b881c086af 0xb6c05e86ab0266 0x2f62b888910e7a)) (q (w 0x1046a684cb016d 0x1a1c3218eaf0d5a 0xf3c2aa833e8267 0x14bc20585dd076e) (w 0x5c631e8071092e 0x48405b80ed0375 0x2de1598201062e 0x2cc48581cb02e1))) (q (q (w 0x20dc43f84c5016e 0x1fdc3fc8a4f1496 0x277c50d8a190fe2 0x261c16c80bd0266) (w 0x1a1c1ab837d024a 0xd442b4892d0f76 0x1b8419c836306c2 0x166451589c515c2)) (q (w 0x2de55480b39472 0x1dd43cd80f90649 0x1d5c14e867f1162 0x140423980450d76) (w 0x213c47681b109fe 0x5440a98aeb0f6e 0x6b43ff8803100a 0xb641bc812d14c2)))) (q (q (q (w 0x24b40e380b7130e 0x13dc2e6894d0176 0x28ac4e28ae10baa 0x2cc3048a390b32) (w 0x1b842c380b0808b 0x11e405c8eb4816f 0x1d0435586cf08f6 0xe541be83810ce2)) (q (w 0x1f4c2ee40bb8d0a 0x18f424b8071045e 0x78c34f83e513be 0x1c8450d81cb0e82) (w 0xad416a87bb1216 0x2c42a888910176 0x2dc4968125130e 0x166403980b3008a))) (q (q (w 0x140d986e11472 0x21f431585d8808b 0x32ec34682990d4e 0x1ce2b885830e7a) (w 0x13b426680dd0751 0x76c109807309de 0x182c17982f101e2 0x373c37082d9025a)) (q (w 0x71c19c895109ee 0x25441b185691262 0x89c61a407385a2 0x1ce0398aa88163) (w 0x32ea059c12d0cc5 0x15c42c182990d1a 0x37605988c4817b 0x1cc4c587170e02))))) (q (q (q (q (w 0x13dc6e781b31452 0x1a9a039c76912a2 0x3a632280e910ee 0xbe41d680bd11ad) (w 0x78c46f878710fe 0x319446888c7119e 0x3a44c586d90e02 0x24c43dd8687038e)) (q (w 0xd8c1b083510ad2 0xba40d985d50672 0x1da44a884f71b9e 0x12645b640bd80e6) (w 0x15442b885830bba 0xff435f879281db 0x31940f188db0c02 0x1aac321866513c6))) (q (q (w 0x15c424c85d501da 0x177424787690b06 0xf7a076c1b30aa2 0x31944f18b510402) (w 0x3b415a8d23092e 0x15c42c185dd1976 0x1da40d985d50aa2 0x13bc07885a281db)) (q (w 0x1b843a186d118ca 0x3b40e3893081f3 0x292c43f80f90b0e 0x231446787d91492) (w 0x1b6438088d1118e 0x1cc05e8aa91316 0x175427b8dcf12a2 0x3192039c7690366)))) (q (q (q (w 0x262c2ea82d91432 0x1da40398339024a 0x1c5c38088d10f0e 0x1da40d98073024a) (w 0x4ce3c38b42817b 0x6ee46881b183c6 0x2f436c870118ca 0x4944c585d50672)) (q (w 0x2f60d9876900e6 0x287c1ca82b516a1 0x1f6410482cf06de 0x1c5c38088d1100a) (w 0x2ea0e0c98b1452 0x3b465d81cb1a46 0x292c43f85710b06 0x233c3ec8a4901f2))) (q (q (w 0x1c0446888c7118a 0x175437081c10db2 0x24c40d981251316 0x1da403980bd016e) (w 0x13ec3f48a1e81db 0x2c1c16c8209062e 0x1c0446888c5100a 0x7064c58a290e2e)) (q (w 0x205463287d713c5 0x2ec05c82b51a46 0x3e42b885831976 0x1c0446888c70fb2) (w 0x3b42c881c10db2 0x4944c580bd016e 0x1b84022876900e6 0x1457081b30baa)))))) (q (q (q (q (q (w 0x11610487a8800b 0x1ce0968c1f1869 0xde40968b5d14c1 0x2e606e8a9c816f) (w 0x29cc2b8837f04b9 0x17542ad8a9b0ce2 0x287a05dc6e109ee 0x3b4432840b98172)) (q (w 0x2f61ae836710b2 0x2e605c81671315 0x278c0b88d230729 0x15c42c18cbb07be) (w 0xf3418a80bd06de 0x13fc52e84c50402 0x292c4ae883910fe 0x234446288cf100a))) (q (q (w 0x273451986eb153a 0x269456f893106ba 0x3762ea8166817b 0x3744c580bd143d) (w 0x175409680b91452 0x269456f8931038e 0x13dc05d8dcf12a2 0x2e63b480050366)) (q (w 0x23144028a4b1c61 0x2ee375870111a2 0x2ea05ec3b70ee9 0x17040e640dd8c76) (w 0xd841a881a704c2 0x3b61c28e0306ba 0x1d8467985910bb9 0x31641778679104a)))) (q (q (q (w 0x21fc2ff843f0ba2 0x1f645248a4b160e 0x231446781e5100a 0x2a7443a88d1118e) (w 0x18b4375802b0412 0x72c11b84c30bde 0x19944618025034e 0x18442a885711136)) (q (w 0x3b45398a9b100e 0xc6bd85f11c06 0x3b61c28dcb0dc2 0xc0a07cce950e01) (w 0x179c1be86d303de 0x29a41ae82d1158e 0x6cc37080ed134a 0x2e605c8769000a))) (q (q (w 0x3b612a82570715 0x1405c8bf31341 0xdfc33883ca800b 0x29e400240b98ab6) (w 0x1e1c68b8e98800b 0x110412f88990fb2 0x82416c863103c6 0x1fac036877682e3)) (q (w 0xddc13483730fbe 0x2d3c115872f11aa 0x29d4318877902e2 0xb6437c8209071a) (w 0x3902036c1e30056 0x20420d9c6e10b0e 0x7065be83170d7e 0x90c255883d1975))))) (q (q (q (q (w 0x284c2bc85eb155a 0x28243e689228397 0x265c4d9897d140e 0x7365cb88f311e2) (w 0x15e453986710aad 0x17c46e581cd0d42 0x1c9c3b781cb0dc2 0x148c4ea41cb800a)) (q (w 0xbc454589b0839b 0xdf416c8943044f 0x1eec1b08339072e 0xb64113423786a2) (w 0x8de0f18236844f 0x1b8423b897d140e 0x26c44a1425d800a 0x5fc45b4299898e))) (q (q (w 0x89c2d38aeb1d32 0x250c1b787ff05b2 0x1bc426383930532 0x5dc74c417f83c6) (w 0x25f40bf8a0682ef 0x161c4918237132e 0x265c4be8a0704ba 0x5fe30281cb000a)) (q (w 0xd442b487bb04dd 0x89e2d68c3e8397 0x37211bc20918b1 0x29a40bf425d825a) (w 0x169c1bc80ba82ff 0xedc301426f825a 0x26c214cc63d03ca 0x17bc2ff8899100a)))) (q (q (q (w 0x1a340748a09108e 0x199433783ad1d0a 0x281c27a84ed0bb6 0x1b84202899705a2) (w 0x13dc2e6825b04aa 0x4944a1824b1426 0xace32787c8853b 0x84a16dc56909b5)) (q (w 0xa74469811703fe 0x1b8416d825505a2 0x2752109c167141e 0x211c13785230566) (w 0x1a3412580e91426 0x3a14168825504b6 0x4944a185830ae2 0xace2b48aa8853b))) (q (q (w 0xe14701429d853a 0x59c002829c85df 0x14507817f0426 0x15c42c18e84800b) (w 0x2de2d380b682cf 0x1692002c6050009 0x120bfc7130d7e 0xad41904005978e)) (q (w 0x8dc4668a9c8427 0xc4bc85f113d6 0x298449f429d800a 0x27ac72a836f070a) (w 0x23144028b07046e 0xa7455b8b8711a2 0x1bac002800312f2 0xe14039893e853b))))))) (q (q (q (q (q (q (w 0x19e459d8b7f0b22 0x30d44628b070ea2 0xf4c31c80050006 0x27ac322859e8643) (w 0x27d414e8321064b 0x147c00180050ed2 0x29cc39488ba8643 0x2e42ad8c99166a)) (q (w 0x131a19fc9f10f5e 0x29e44f843578976 0x27a44f3832106cf 0xc86001800513a2) (w 0x2abc17888d502c1 0x26ac0f1837705b2 0x264a0b0c6eb0006 0x24fc0b0838194d2))) (q (q (w 0x1e1c402897904de 0x18e4190870111a2 0x26e414e89f50dd6 0x27444f484f713e2) (w 0x3d20b0c0050006 0x2f420140f58b6e 0x1a04675846d098a 0x1d4462c843f052e)) (q (w 0x20e419283d30bde 0x23144678a4b160e 0x23c44778c35104e 0x144d587270ede) (w 0x1d2431c86eb0006 0x49449f40bd8baa 0x1405e89f504de 0x26e40b086390006)))) (q (q (q (w 0x27444f4832109ee 0x29e4002800313e2 0x1f6410482fa817b 0x49404b8992824b) (w 0x2a7446888c5160e 0x25e44f4863b13da 0xc05e802913d6 0x14843b489f5000a)) (q (w 0xd9c001800513ce 0x92c04bc0050006 0x279c4f8876913ea 0x2f45478003000a) (w 0x1f344c94097812e 0x26ac6088a69123e 0xcfc37589e912f2 0xc05e802913d6))) (q (q (w 0x1dbc47988f1000a 0x25c2ea87270e92 0x21cc40b89ea8053 0x304448f8aad00da) (w 0x27d404b80bd13da 0xc4bc89e90052 0x140018381000a 0xa61618568800b)) (q (w 0x1404b80a30179 0x1b629081cc800b 0x25e0f18cd90249 0x106205ec6430915) (w 0xb7446f4161810e 0x22ba0e6c1e31432 0x49c17f429d8212 0x195c3a88a2085bb))))) (q (q (q (q (w 0x1f7414b8d8485f7 0xbee17d875118b2 0x278a17fc0110751 0x105a190ca290c66) (w 0xa7a192c41f00aa 0x12a4008429f8212 0xc3c30d433f893e 0x277a187cb0712a6)) (q (w 0x28621b3ca0f0a3e 0x287a1c0ce991172 0x1e521e5ca2902e2 0x16cc28740b98172) (w 0xfa43248624879f 0x2ddc3618af687cb 0xff60f1863d0766 0x5400880171109))) (q (q (w 0x103e1d98d24880b 0x101221fc6cb0a1d 0xe92202c56d0afa 0x2cdc26f44419ae2) (w 0xe4419b87ba88ef 0x12361018ebe8917 0x86a229c4530125 0x1266311862100c2)) (q (w 0x159c17987f50e71 0x378225dc34501fa 0x1eea261c6f30b4e 0x321c263853d069a) (w 0x2da431e826c89b7 0x2d9439c426d8766 0x1b041368a1a89eb 0x84451b851b073e)))) (q (q (q (w 0x216c5248a93097a 0xa1422444fb8986 0x4041cc862b0d4e 0x19e427d898705a2) (w 0x130c42788eb0eae 0x146c4a683790b4e 0x28dc38784f71bee 0x386463841018422)) (q (w 0xed457a421181fa 0xaa460c44c383c2 0x15362b685e489f7 0x14122aac16907ed) (w 0x143a2abc67106c2 0xecc67c458387c6 0x168e24186aa8b0f 0x160a2d2c6e71409))) (q (q (w 0x129440645838b62 0x5c0088025074a 0x18ec4fc45c1802a 0x30da2e6c97b1402) (w 0x5322eccd2f0006 0x18a22edc11f0116 0x2d3a2f3c50f0daa 0x300400845ff9c0a)) (q (w 0x369409d81350bb6 0x176e2b685810afa 0x328c44480fd0889 0x221c4608019117a) (w 0x30da300c1350276 0x16ac12185eb0956 0x286441d46038bca 0xb6438480fd122a)))))) (q (q (q (q (q (w 0x14a4255837a8c17 0xd8c3054611986a 0xecc63b460b8672 0x57c4618529189a) (w 0x20e4305824d06f6 0x184446888cf0f0e 0x936335848f0486 0x29e412684ab12e9)) (q (w 0x17942d582430bd6 0x12ac0d3424d8c06 0x90c2d5824d0c17 0x176e2ed85eb0bca) (w 0x90c2f581a7095a 0x932256c5e50b56 0x56626b84ad02b2 0x9361d383a90a1d))) (q (q (w 0x177c4058015002e 0x128e2b6857d0946 0x81c091833b14a1 0x7745a783150e12) (w 0x20143c381e103c6 0xde461a88d11556 0x24ec31f82d901fa 0xaec65d86ed0a52)) (q (w 0x5400b801102be 0x16cc1df840506f6 0xac2f48bfb0b62 0x16042be855114f2) (w 0x128c2ed43bf8ada 0xbb2202c15909ae 0x10142f483bf0b62 0x39e42ed415982b2)))) (q (q (q (w 0x5642bc88730b62 0xefc3028602877f 0x5a0acca6902b2 0x47c0a083f71892) (w 0x181412780e91996 0x13ec12d825500b2 0xaf41cb82af1652 0x1c22074c1d502b2)) (q (w 0x1ffc0eac0fd15d6 0x38fc16c8315111a 0xea400c88c10de6 0x375409081351946) (w 0x92c02c80e9028e 0xdbc1cc83391652 0x1660ac82bd072e 0x13ec02c8e371d15))) (q (q (w 0x153202cc159057a 0x16415940e98b56 0x2d3a02ccc0102b2 0x24ec0d3877906f2) (w 0x16d45348c770412 0x37f42e082bb02be 0xf3c65d8c110146 0x541d484a50dda)) (q (w 0x397c008801712ea 0x29e4074805917d6 0x3a63b38a3680b3 0x151c2e74159800a) (w 0x1882127c5150a26 0x30212dc68f07de 0x2e9c38942b38912 0xaee25e851b0b0e))))) (q (q (q (q (w 0x143a1dfc3430e29 0x14a46d544058dae 0x128e35b8db28913 0x69a256cd571475) (w 0x34c427dc5c30b7a 0x105c28584408b83 0x2652220c3e9162e 0xc243cd45db800a)) (q (w 0xc261ee87351052 0x77c12f82690451 0x231c52488d10fb2 0xc5c16f879a84bf) (w 0xc243408ce51162 0x201446280010dda 0x3845d1426991a2 0xda418883130086))) (q (q (w 0x824376829109aa 0x8da148c7d9100a 0xf4420142379ab2 0x3dc21a430988da) (w 0x177e26084de886b 0xfda301c6350e01 0x15dc5cd461188f2 0x1fc43e587f68c37)) (q (w 0x15ec276465185b2 0x198e22b85e48caf 0x16ac335c56b0bc9 0x1a7e09c8b048d1b) (w 0x14ce1c985330731 0x1d841cb8c0b0725 0x1b4e2d881688d8b 0x13c236cc5ab02d1)))) (q (q (q (w 0x4646ee4715822e 0x185c44f879c8e43 0x1cfe16c8b768c2f 0x1372108c3450421) (w 0x1d0e5498a490466 0x28e43a5cbc713e9 0x1db610483188ea3 0x4f23c9c03b10d5)) (q (w 0xf4c0e047958b7e 0x51a3cdc6f90412 0xa7e09b814b053e 0x45c3cec02f0299) (w 0x9f461c429f853e 0x14523e4c25504ae 0x28a23e5c483090e 0x15cc00847cd859e))) (q (q (w 0x1b8464d47d38b0a 0xdc3eec4f10faf 0x1f862648ca30076 0x423fac3ef1655) (w 0x1e4e3c985770ad6 0x1f8450987f51946 0x194c35447e18992 0x160c0fc84790906)) (q (w 0x13c42d886e5087e 0x328c01d80370f26 0x7e63f084c90df6 0x7e450984c90fb9) (w 0x7e665180370076 0x14ec5148ecb06c9 0x2ae46208d4f075a 0x76c0fe82e90dca)))))))) (q (q (q (q (q (q (w 0x7e44c58a1f0992 0x512354c9f50ea2 0x7e43548037005e 0x208a0fcc9f50ea2) (w 0x16ac28846a994d6 0x66c0b747938992 0x5220b7c8af01de 0x9f413f816f00aa)) (q (w 0x14440ff85b504ae 0x1b3437284e70a26 0x5be3c984c90076 0x5bc74486a91a9d) (w 0x5be01d84c90f26 0x284c73687d71a9d 0x328c01d84c902de 0xfcc14e416f8076))) (q (q (w 0x5ba13fc4c90a26 0x27d43a881f91572 0x28a42f7873e853b 0x3c41d68a1f03b6) (w 0x27d43a881f902de 0xec13f851d053a 0x27d43a881f902de 0x9fe2f78b7682df)) (q (w 0x5be01d8ca302dd 0xf9429f80e509e5 0x1441188cbb115e 0x106c24f84a9005e) (w 0x346c1f48d49082e 0x14631589cf0a3a 0x284c65d83551935 0x107c0f983e30952)))) (q (q (q (w 0x5bc32780890836 0x3964fa875103f2 0x32ea118c5771c2d 0x284c60082310d1a) (w 0xa764fa87510ed6 0x3c40ed8aaf1571 0x14438088d10f0e 0x27d43a881f902de)) (q (w 0xfd42788a130a56 0x132414e8a3b0dc2 0x1d440b780e513c6 0x1463a886ed13ea) (w 0x1232072c54502e5 0xdc745416f867a 0x4343e481fe82e7 0x2e646ea8235027e))) (q (q (w 0x7e60b9829f029a 0x51a14ec2750f91 0x4640ff41f983f2 0xa7c0b9829d03f2) (w 0x246a028c05113ea 0x2ae40c7814d04fa 0x5ce4fa8051134a 0x51c1c781370715)) (q (w 0x95412b827504fa 0x4de3ce82e903ee 0xba409b803703f9 0x9fa028c05102e6) (w 0x16ac09e413783c6 0x7de1f4880c82e7 0x28e20d1c1a3062d 0x149429389e31542))))) (q (q (q (q (w 0x9d61e2871483f3 0x193c13fc08915f9 0xf1408b87dc853b 0x22bc1f58512853f) (w 0x27d42648ca30332 0x2d0c3998a3a8717 0x1f442788aeb0dc2 0x78c1b2822b075a)) (q (w 0x31744d28a1f0796 0x19403c88af0212 0x28a438b82090716 0x262c14f8ca30a76) (w 0x278c50284c9053a 0x1d2c51c852b0a42 0x7e60fc89f500a2 0x17bc1b582091615))) (q (q (w 0xedc328429d8c62 0x1bdc16c8a19053a 0xa7e0898656853b 0xc6a1c5c5b50a95) (w 0x34a4538431b8ce6 0xede09a8512871f 0xf2e25283e30021 0x14fc23d8457034d)) (q (w 0x12842b581a687cb 0x8c40c085e90bca 0x129654b87068303 0x17942f584ab14b5) (w 0x21844de899489cf 0x6044c984a51332 0x123c0ce84e70aa2 0x264425b88f900e2)))) (q (q (q (w 0x129619a89710962 0x304c4cc87c11335 0x2fec279c9950b12 0x25c44c98551094a) (w 0x67419a818109ce 0x10cc2bf81948303 0x12960878144832b 0x60a273cab10e0d)) (q (w 0x60e007810f032a 0x1f0430e843f1329 0x2f1c36389930eb6 0x1c2c00689990e0e) (w 0x266c19a89711322 0x1f044ca41959826 0x6545e385b31326 0xcd44b889911332))) (q (q (w 0x23e20cacc131336 0x30c3db8b85014e 0xc445f78c4b1006 0xde448b846508c6) (w 0x16c40c181a70412 0x6c006899d131a 0x305c090870b0c56 0xcd44b88181126e)) (q (w 0x2664609899b0bde 0x15440ca89a50e1e 0x14fc1f2859109ce 0x26543e08c7e814f) (w 0x38a20cac9990307 0x1c1c60080a70d96 0x304c4b8899b032a 0x26442a8800d066a)))))) (q (q (q (q (w 0x264a053c70b0c96 0x16ac70489950576 0x69a0cac5910a8e 0x26542d886579c2e) (w 0x266c0ca85910576 0x29c55089910c82 0x31fc4cc870b0c56 0x266439887c0832b)) (q (w 0xcd44b8899109ce 0x65438586411336 0x6565508bc71326 0x26542d885ab0cad) (w 0x29c2f280a7032a 0x266c3e08990814f 0x2520cac6410c96 0x13cc4b8870b0c56))) (q (q (w 0x385c2a885771326 0x16cc2db81a7132a 0x25c215dc9a50b5a 0x18ac4c98095032a) (w 0x392c11b8588832b 0x2f1c0ca42378412 0x65638585511332 0x192c3008daf0295)) (q (w 0x1d2405383350c82 0x1b2c38585771326 0x69c2bf82bb0e0e 0x6544ca853f0b62) (w 0x304c11b899a832b 0x12ac0d385ab132a 0xaec4cc85eb0486 0x60449b833512e2)))) (q (q (q (w 0x6562f28181832a 0x14440b481351181 0x60405387070d96 0x266c0ca85510306) (w 0x25c44cc85891826 0xabc13040a7866a 0x606250860a82d3 0x1abc356828502d1)) (q (w 0xf3434f4169865a 0x1c41b4418381be 0x1a2402780c2832b 0xa0c35580d301ae) (w 0xe5c1bf8383050a 0x13e16a8acf0732 0x123c24b80d391f2 0x313211bc0a7132e))) (q (q (w 0x13c45188f91072 0x13e33c86990ba2 0x23e42ee8b391899 0x1aac48b84af038e) (w 0xdfc1c186731092 0x1d6c3ae859109f6 0x299c49b8537009e 0x1c1c38586c70d96)) (q (w 0x15745b887c1132a 0x8dc5e38993165e 0x17cc4cc88611336 0x29c4cb83fb09ce) (w 0x29c4cb8b9f12e2 0x16244d0829309ce 0x4f9342 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,2072663),(3,1135026966690889852),(4,127004935766152),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(18,1035947774888738918),(20,16980091057),(21,67),(24,990909025943101573),(26,130869245478019521155612691),(32,1116980128896811128),(34,1022569908321500267456127115305),(38,130868802688602808906743815),(39,12080578612),(40,139649050722388),(43,122607224676495),(44,16980386007),(45,1035941177416278159),(49,17114202284),(54,1008916275814670423),(57,36573843389496613445091359),(74,761165517469425716),(75,1072164286016545038847852322857),(76,837764648178663557),(78,7674768869354344947848),(81,15101141161),(85,389300641935232441916208542080267184160785),(86,309521886043736398337828888605),(87,9408852910117267865652),(88,36573843362474464247193631),(89,124825391327876395779301407),(90,1040449725315408017),(91,4685869359322888577055),(92,140204713124084),(93,36573843389496613445025814),(94,127007486189744),(99,8523409182482702393513),(101,77078171598925696362324088),(102,103367511445549738097287199),(105,1148532266268786704),(109,262470492295739760873408970758),(110,299612018352391546369770594326),(111,13208364209916567142441),(113,1148555358832812231),(114,995397782834733202),(115,896324638145159302),(116,1135043454063018081),(118,139650795937950),(122,1148557008704381135),(124,299617156877492785294344503318),(125,9408956494009484279928),(128,74959230559257430262980681),(133,74961259836229473207877752),(134,117111411613843),(142,959382182841196677),(146,1072164276793173001993076514857),(149,1950106471568416799),(153,238048294379556),(155,257522661737762750684671057940),(158,122060489285782),(171,140200551882933),(172,1116962534630105175),(173,262470492369558262365773406226),(174,17114243241),(175,981897982156013608),(176,936859236700815505),(179,9335061429123894853728),(180,1044949475578585264),(183,20771337532983820851159295846537904132),(184,486445391383273513),(185,123709756727446),(187,762601591827481013987880181787),(188,9150598493085333971064),(190,140204511649982),(191,7261949422343466637973225424478281),(192,1013429776953016372),(193,886433078138501684234828963881),(194,17114202269),(196,17114144925),(199,14295728309),(200,15385134061506068627509),(202,89464975227459293654884369),(204,118211795378312),(209,421997324969366192448993711782518442926100),(211,981897982156111924),(213,17114300585),(214,292182261315732151377418469398),(216,1950114168015593513),(217,139104999874717),(219,995409880348672136),(221,1697912588882845737),(224,2393581855892155343008282643316758),(225,12483657887),(229,1139540462057152701),(230,567642165411583764375971453972632524103686),(231,31133566511758590756855830),(232,140200350490772),(233,1441853),(234,1878047777884643357),(235,15101313169),(236,8117526769116613157012),(245,102266125492383),(246,140203236507807),(249,1044958822098567304),(251,1040455223410761924),(252,139646433239129),(258,1134994527406293116),(261,169334790389813),(264,37782178872765186451062813),(265,10921269704093625294886),(268,11363649242107862032389),(275,1148555359436939483),(280,15101239501),(281,107598235323379625314820132),(284,711654512695975969),(289,15101296847),(292,2150145887743171664255145149112326),(293,17114833065),(294,999917324575228036),(295,76775054655261157344133270),(296,1697890048424689700),(297,37480611392548597035008028),(300,35665599313614971095662612),(301,9408884439714182652111),(302,299612018352391546369770594335),(303,113945095885372421279391782),(304,12483674284),(306,1387164214594281513),(308,1270634765675414508445753916787714979635707037749257705992849451171844),(310,59157542141209536726412096308383391785),(311,4686017987457648877599),(314,1098995421161267333),(316,9408956492908697215096),(319,127556839088292),(323,1067474069576982676),(326,13134550211474074664996),(328,324041769438183791398419065406926021047017667274547204),(330,1396180759026720783),(332,13134536697924534214661),(334,31133566426180850310094889),(335,123709353918621),(339,140202632265839),(341,140204712976573),(344,905332389907341448),(345,1004398385019617423),(347,1135000024628928636),(348,1008892638194090080),(351,614056647307931804673042096159),(355,99517480599709),(356,2150175607069896720337864199553028),(358,1139528917520589001),(359,1396172513494868009),(361,846818997065652296494661386310),(365,139104597278894),(366,1787976885251268612),(374,9335065932723052249140),(375,17114456223),(381,487322567291501352247799435107966036549698),(383,8043730788922128744582),(384,103366241058964),(388,59489605733910268203474826212166672452),(389,16980025492),(390,5030587289350263811487800436637816),(391,8376927353406708660923870835425343),(392,170428463366166),(396,1396180759227973654),(397,1044947826982125741),(399,1302589),(400,9371981927318366920809),(401,314468205850222213968555532350),(402,1044949476249731207),(403,8265145769249046364316),(404,1148545461013315741),(405,70126184003803232857030790),(408,544992185599828041),(409,122060220784775),(410,2039977),(415,119860794826885),(419,255046177048825345263880806473),(421,1148522370262466671),(425,464186357022780509478368703711128664293396),(426,139102919499972),(427,2072735),(434,3800484180132679155720),(435,9150593976835685163095),(437,13134545706772720951337),(443,11437553347727341248553),(445,981897982156275784),(446,12819202207),(447,17114325164),(448,51177428023221085351112044226535464966),(451,9408979024645091754056),(452,1135011021624147996),(453,557138005042184775737797558404),(454,10957937993567776972841),(455,299617156877492785295217328198),(461,13490266278),(462,30225949719762040749342724),(463,4685869359323895185439),(465,16979984551),(466,108311694327940),(467,109411205955716),(468,116008275722372),(469,124804368744580),(472,51509734987502575367690101888523583492),(475,118211594469523),(476,126037158072195659808391250),(478,886454532439467931273647169540),(479,11363757328498919055401),(484,112163609419908),(485,981902929958609095),(487,1148541614467727558),(492,71633319388158909175210025),(493,3800425643785635381255),(494,12027664488512367419398),(495,127007486189734),(496,12027736550504854511622),(498,1004424226965717044),(504,16980222109),(506,1139534415213011140),(507,1035941177416278150),(508,11474338740140002156585),(510,250093509865237177021342490644),(514,122060220711091),(519,13134563722822712729673),(528,2072757),(529,126455112474729),(530,9371648620261259255829),(531,123709018398917),(532,12617875615),(533,1116979577060253719),(534,15053020595190753755202),(536,112709740839044),(538,14647097636781151133702),(539,113809252466820),(541,11812462749),(542,120406322233476),(543,134705074331846),(544,70126220901799928511668391),(546,38387195256953955630260244),(547,28413003779759009400406038),(548,1135037963551768748),(553,9887945740058032709636),(560,623995532539951397781544075397),(565,51510160965148391581751650419803832326),(566,108203214755541699263078479),(570,12685058222),(571,841892317396766186440894095380),(580,812125239614630480494455209992),(581,1126004373065187482),(582,262463237744544753136515039236),(588,8781695141208057561256),(589,2048751177535551570127936144351252),(590,1013429776953188485),(593,15975416329177034686484),(594,86321730224261),(598,9298280536465321476220),(601,12685000861),(604,1135037963552030924),(605,37783433354946639397535773),(609,1785062519713698277407021433257989),(610,12618104422856315822099),(611,1540255),(617,9224371956933029240979),(618,108203214755541699262930991),(621,1482911),(627,16711122996),(630,120960574849172),(634,940906369503238031822543355964),(637,9408843898519966613556),(638,26599578134325972280090631),(639,12617996333166656798742),(642,139104060407996),(645,118211594215559),(654,1144040757646008425),(663,812120101421584147895967621137),(664,136904834859108),(665,12617990309),(666,12617769105),(667,17114669233),(668,140204511191212),(669,1040449725517078678),(670,11812569247),(677,67103316016415098771914884),(678,139103322226907),(682,69521425950599287018160327),(683,16980345005),(685,17114833085),(692,16980091054),(705,1013428127752904905),(707,107598382910852910686052425),(719,140204712984807),(720,2109620689267213718252972486721556),(721,1062963875161890992),(722,1144031961217425494),(724,128108607766600),(736,631419243434645481565482975284),(740,127008761307337),(742,1117010366607204438),(744,1612349146651205673),(747,1139544860909068476),(748,9335034403677772824780),(749,139102583685172),(751,12544200349672429223955),(752,16711852233),(753,8781695141207319584934),(755,8781690632659889864870),(760,140204713083111),(761,17114800359),(763,292185285143143914714673094697),(764,9224227824150015893661),(766,1116958685332578345),(767,1697921934865899558),(769,13872496543862593617961),(770,16980386005),(775,1008916273667170389),(776,1035942826683719814),(778,9150287688079015387221),(779,19608344260406572436133050232445648910),(781,123709353992393),(782,1076488417469587590),(783,136904701436071),(803,841827035254919523731119710245),(808,11400551763843016368132),(810,129757942775919),(814,12752167057),(815,17114300561),(816,117108055801989),(817,123709958004941),(821,123709958086869),(822,1639378441399271468),(827,138554371571884),(829,1008872844031688745),(830,314470321470415540720478142508),(831,1648378493358686254),(832,1648386740299874350),(838,123709756727509),(840,1860034479021006879),(841,1144045712428351662),(843,1008898683628757088),(845,810740300024455220),(847,123709488152735),(848,1148557009039925461),(856,117110136520868),(857,94003132600586561961402397),(860,74957828498589549160898589),(862,1144006672785547369),(866,140204578685118),(873,1013428127752904839),(876,1013430327111729287),(897,140202833682591),(898,13490184327),(900,169328817643540),(902,1143983582705688617),(904,11400502216552681644052),(905,103366958029716727928602697),(908,990895282651799685),(909,119688268305299409180672066),(912,117110606307506),(916,1148557009912176828),(917,17114710193),(919,170430141087763),(922,32039670540121858879045636),(929,8458022326779689468425633375223844),(930,134152566751389),(931,1148536116574019782),(934,4575283464424686755886),(937,73752518736290700198477972),(938,17114579116),(950,11437512807084357656598),(952,3099179116718851145732),(953,1134975279375392805),(954,1769950938648330244),(955,1787965337157812228),(956,11474338740137854574621),(957,124824616379946375282081811),(958,1823994134176776196),(959,1842008532686258180),(960,9924825742699498405954),(961,1032474637598514425730978979908),(962,3514653),(963,3547445),(964,38386973855493776128655380),(965,140200551817364),(966,107598198429891477224464425),(967,1013429776952918153),(970,120410952949910),(971,3547409),(972,1751958533056086060),(973,257522661258232984156259033110),(976,3689691127350883926025),(977,1148545462221480112),(979,12148007057),(980,1022569908321500267456127115302),(981,292187098531873319065309487142),(982,1866130252360779871084523250941964),(983,139104663568468),(984,3547421),(985,3383583),(986,108203214782563847118823462),(988,3547423),(989,1523889),(990,2089141),(991,140204712648885),(992,31133566511758590756855849),(993,102762421305909871135760404),(994,3252517),(995,17114652849),(997,131406069620886),(998,93701123002020393180897321),(1001,995412629462950021),(1002,3481897),(1004,3547433),(1005,1612420065151197225),(1007,1783483730447679532),(1009,1819512527466643500),(1010,140202632011933),(1011,272378244514438206082045493270),(1012,13208413748962578186278),(1013,3910970979345934680080),(1014,255042247670922662602304987158),(1015,9335178535359059845294),(1017,13208413752811003355174),(1021,109956867596293),(1026,3547447),(1027,140200350310545),(1028,103065280022179523391373350),(1031,3350845),(1033,1837536825003573292),(1036,14295302277),(1037,3187015),(1038,7379508363184359145493),(1040,1387177408666705956),(1043,3187055),(1045,3252551),(1046,8486204891529061244949),(1048,139102651064477),(1050,3449161),(1051,3481929),(1052,3514697),(1054,139102919499976),(1055,14610298737421724516418),(1056,139103322202271),(1057,15938536383717355175986),(1058,9408974512256821100716),(1059,1035951067718557792),(1060,11812585629),(1061,126457259958377),(1063,3514711),(1064,124809201172684),(1066,2535551290943898797158613677056029),(1068,139103456428220),(1070,117658348609669),(1075,9335047913926496157736),(1079,12752224431),(1080,1139544860908830877),(1082,4464598511229095051300),(1087,3514721),(1090,80273342496875),(1092,80273342496868),(1093,900800198816596040),(1094,954843394345042004),(1096,9335169515514951745656),(1097,3121509),(1098,105015844151468),(1099,63140865368410444705342629295335899156),(1104,3481959),(1107,108202661339683947062591529),(1108,1134987379439861884),(1111,1143994578694602878),(1114,963850593599782998),(1116,262463237855265752723526688774),(1118,1035908187637710950),(1119,1008886589873487968),(1125,9335047913926496256052),(1126,3088743),(1129,1008923424519667808),(1130,11437512798288063307783),(1133,107598382910851808959569961),(1134,3416445),(1135,126034354072493372836585513),(1136,12617900199),(1138,3383679),(1139,127008694149255),(1147,963880279541031001),(1180,122060489285767),(1181,711649014467035166),(1195,9261364524271848161428),(1196,9002826357370625622153),(1198,15237433991633412866070),(1199,140203236368585),(1201,42039289830444384228009018187709849641),(1202,126451958226985),(1207,113944505508479128345944084),(1210,1117012568181407864),(1231,6004316231099708897217022970101764),(1243,9371954918370355814558),(1244,963886881912594521),(1245,16711999689),(1246,257522056942897136030431387656),(1248,1148547662855143593),(1251,1116972980930379896),(1253,1144024264971296837),(1255,1144024264971591785),(1292,11363649245956354228265),(1304,31133566426179749523259409),(1306,9298064316948259307644),(1310,954873080286290009),(1311,103366958043230825345597513),(1313,1008923978503233625),(1315,103367511432038939215175702),(1316,3416421),(1317,3383639),(1318,103669226351082535891025928),(1319,3383607),(1320,3456788386828941772213592664506104151971774468),(1322,140203706269907),(1323,954873080286355540),(1327,1396180759832076310),(1328,1396163717401845791),(1330,12544200349122673844244),(1333,1013428127551529110),(1334,9002970490153102114949),(1335,134702322122872),(1336,108203214782563847118823494),(1337,1148557009576755388),(1338,4685936921012739637289),(1340,2072825),(1341,1148505326489878670),(1342,140204712886453),(1344,14429520007),(1345,1387177408263856148),(1346,64987179143083960426365063),(1347,140204511576223),(1349,2548021),(1350,4464391318154217029652),(1353,3416405),(1354,124522938512046053061689376),(1357,1148557009576886460),(1358,1693419987123503145),(1360,2040009),(1362,954868135906754644),(1363,990909029768831124),(1364,1540265),(1365,113944653095951862283403284),(1366,15101296841),(1367,169328347742228),(1369,1116974629257904180),(1370,139104060145843),(1374,140203773083820),(1376,1103491867922202676),(1379,12752224425),(1380,968384434159108228),(1381,1139548159443902652),(1382,139104999932085),(1383,17114202271),(1384,117108525678728),(1385,134704604430486),(1386,3088693),(1387,9298122900031526633561),(1392,139654620700759),(1395,1044947826982305928),(1397,3416373),(1398,139102986592444),(1399,139101979771037),(1402,217903139613466041255649902612),(1404,128150748948012475185659933),(1405,3514709),(1406,127554691563656),(1407,139102985756733),(1409,140202833797321),(1411,3383655),(1414,9335052421375286984858),(1416,1148557008301629628),(1417,140202833739935),(1418,1144019321397502110),(1419,127008023060627),(1422,1556649),(1424,703187724824897537175839735820),(1425,1071984266475577509),(1426,1071967223843987592),(1428,16979984541),(1430,959379434061930644),(1433,10537205893),(1437,140204713033950),(1439,11437512807084156330006),(1441,169328817643556),(1446,1139531116677685405),(1447,1396180759832076326),(1448,89464348029142593159110694),(1449,102762273731957281459183645),(1450,107598124629397786098835497),(1451,12617996333166656921670),(1452,8781695134059420057773),(1453,130857454665901),(1456,140204578291884),(1460,102762421323925919114084425),(1461,8744801642614070255814),(1463,810694667070382132),(1465,886458764233279465124794974246),(1467,257522057164172478927826354196),(1469,1121531005711491109),(1471,140204713033918),(1472,13490110599),(1473,89464237222577360865640456),(1475,13872496543861586862121),(1476,959376132037197956),(1477,13490167941),(1479,9408852905719624155286),(1483,136354877857879),(1484,13490266260),(1486,1144030861974052948),(1488,3210012724991264808980),(1490,1098996520874180756),(1492,140202833838287),(1493,130857454641328),(1494,97318054699140),(1495,1098981675722252456),(1499,102763306745121808962527252),(1500,2039989),(1502,900818889641631796),(1505,2150128559605231334346751075393563),(1506,1013420430366113928),(1507,2040021),(1508,16712106215),(1509,123709756727494),(1510,7221379649562506678158902086107156),(1513,292182262422707962826025254932),(1516,140204511600799),(1519,1134993975838171159),(1520,136905574113481),(1522,31133234447846165530722324),(1523,134152566751365),(1525,139103322087625),(1527,2535603289261842429467073706270749),(1532,15101313231),(1533,123709488234655),(1535,122060220833990),(1536,15101255887),(1537,123709018448029),(1538,15101173917),(1539,123709958086813),(1540,123709756727453),(1542,103670001114336381075226653),(1544,139103322054813),(1545,2040039),(1546,3481957),(1547,1228933),(1553,103366240837765),(1554,8117414171977157157012),(1555,1035937873579024425),(1556,1540269),(1557,95668787273879),(1558,105014636109975),(1559,1135023662853726292),(1560,1135017065582633065),(1561,1135017065783959624),(1562,206716307046488),(1563,981901280825409620),(1565,9408911461310067622054),(1566,99139185693987379016704008),(1567,140204511650014),(1568,118211795779765),(1570,15101296721),(1573,15839396015),(1574,812120101089506725772176728081),(1576,516157),(1577,1148556455256752158),(1578,138550612820088),(1582,959377233696587923),(1583,17114202287),(1585,28412966877258715729666079),(1586,139653010104420),(1587,860283745827127432),(1589,1144013269788205108),(1591,1135006070667681844),(1592,102763306749625409194074141),(1593,1135011022027219100),(1595,119860593524836),(1596,9002970490149545255045),(1597,1098995421160833157),(1601,140202632265900),(1602,123709353959581),(1603,1482925),(1605,1135017065582338117),(1606,7896021713497137275014),(1609,1144050653183541345),(1610,8458230324885248585012813404741700),(1612,140204712902846),(1614,138003139313814),(1615,1612345298226110505),(1616,114358941221000),(1619,299617156656127344561180975112),(1620,12544222869320035377220),(1621,128453903023866384885268516),(1622,77078171589914098054824056),(1626,140204712845471),(1627,1148536116574019785),(1630,140200350449823),(1632,38085074311364760144543774),(1634,968387732626989206),(1635,1148557009576632508),(1636,1148557009576493229),(1637,954862087519248519),(1638,37480722203628425615786028),(1639,841876000882869249504308797522),(1640,107598382910851807147368453),(1641,1040453574143393993),(1645,122060220711071),(1647,11437512777947031134246),(1650,108203214755541699262603271),(1651,108203214755541699464142895),(1656,9298163434072474353694),(1659,1148545463832150192),(1660,13134568226422474448964),(1661,140204713017525),(1665,140203236507838),(1666,134702322122836),(1667,1148548761964232863),(1668,8781695141208057897161),(1670,1148544913740849353),(1671,13135104156977221902372),(1673,108312969494662),(1674,881451090740431394915691765796),(1675,10920940888539839766533),(1677,1040449725718405270),(1679,3088713),(1680,1148545463832068262),(1681,139649856028688),(1683,623995532539951397781544075412),(1685,140204712566957),(1687,981902380337037398),(1689,77078171553884201188122744),(1691,9335169515514481582200),(1694,6530611328384835592200),(1696,812120101569158100485777981445),(1697,1148548761763111110),(1698,1148544912331448496),(1699,12147892357),(1700,1040453574143418569),(1701,1040449725382860936),(1702,1117012568382709880),(1703,9002970490153035006084),(1704,14429888659),(1708,2941239),(1709,1044947826982289544),(1713,1130537659036631188),(1714,140200484135007),(1715,999917328870326343),(1716,13208337187768711561257),(1718,8560244123836441755780),(1719,8560329705973257404550),(1720,1044949476249747589),(1721,8560244127685135638726),(1722,7674750867053080666247),(1723,11437981243027986300966),(1724,1040453574142902404),(1725,140204712829133),(1726,107599010100150317097787465),(1727,299612018352391546368361283606),(1729,11437512807084156174343),(1732,9150566960191495512184),(1733,140202431144134),(1734,69521167673662057521266836),(1735,1148544913740734662),(1736,9298149904584713142300),(1737,102763306808175503287689289),(1738,1144031961485680726),(1740,123708951306399),(1741,1035950524204638342),(1743,1204360),(1744,13490364549),(1745,127555094257828),(1746,64080447947945132453707920),(1747,15827720793143261036564),(1748,1134999473597915176),(1750,1035941177416278153),(1752,1144052858179297366),(1754,15975623494759893843988),(1755,1134999473195065384),(1756,9371927887426607882361),(1758,123709957972125),(1759,92919873962120),(1760,136900472963112),(1761,1144006672718241832),(1762,950370032092782724),(1764,69521167673658758919274630),(1765,140204712829085),(1766,10671497351),(1767,1144031963700273247),(1769,1144052852139696225),(1770,1212551),(1771,1116985074954018856),(1772,1135006620222169185),(1773,139654889152609),(1777,1071986467646464175),(1778,990909029500035205),(1780,118211795796118),(1783,103366958029716727928528918),(1784,9408852908469007302810),(1786,124523196739434889154707464),(1787,16644751479),(1788,1062977070509400240),(1789,102762421346446116274118676),(1790,15101313225),(1791,122060220211335),(1795,1098999269653364869),(1797,15101288603),(1798,1144037459044016224),(1800,17114808495),(1801,140202833739983),(1802,1135030259923492960),(1803,15101296845),(1804,1535760461839351828),(1805,1117020816129196073),(1808,110510986133639),(1809,15089819494550180372486),(1811,10921319225543356612616),(1814,9408884439714182586569),(1815,1148536116775346377),(1818,140202162692255),(1820,1396220895764561942),(1822,1116979029250982008),(1825,1040455223679312073),(1827,1148548761964372158),(1828,140202833731774),(1830,140202833797328),(1831,107598235323386772274618404),(1834,140204712976574),(1837,139104060407965),(1838,9371954918371362455710),(1839,123709488226505),(1840,11363577188362316300317),(1847,963862685005815845),(1848,9298059812248247607377),(1850,117111478722729),(1855,118211594543254),(1856,247607956756593339174915981316),(1857,302093036513242585241462652948),(1858,1008926177124515936),(1860,1098995421161300116),(1861,11342610565),(1863,1121499673456427156),(1864,1148544913002610895),(1867,140202632241307),(1868,11363649242107862130708),(1871,139653412757623),(1874,1148544912062988454),(1879,120960574890117),(1880,14295416979),(1881,1071984270166999175),(1883,107598235323386772274356229),(1885,1071983720075411495),(1892,139104060448925),(1901,119688342168844044039979074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f92053c2df0919 0x199432a42378b8e 0x131c16184b28527 0x38e41ca42bb8876) (w 0x13c34d800086d3 0x35142e044f38446 0x1dac4cb45898f8e 0x180672689968b83)) (q (w 0x186464f829104d1 0x29245838eb70ba2 0x234446388c504be 0x17bc30085270e02) (w 0x263422184a91332 0x8241fd86ed133a 0x26942c4899b0c6a 0x13c11184f3132a))) (q (q (w 0x19e41e68d4284bf 0x9a610485d10fd2 0x2662305c76b1345 0x1c044628b0704d2) (w 0x266c31a86ed0a4e 0x13ec02782230b12 0x1802134c4f3132a 0x9a22c4c9970962)) (q (w 0x26544d2858904be 0x65447c425f89e6 0xad43e382d51336 0x12ac3004195809e) (w 0x2dbc2974269932e 0x14a431f84af11f2 0x14bc0694589809e 0x9a42c489990766)))) (q (q (q (w 0x233c41c84f3132a 0x18fc37685290e02 0x269412f8991009e 0x1744149858681a7) (w 0x2644111899b0ca6 0x1a0c59d860a84d3 0x264431f86fb04d2 0x180439181808527)) (q (w 0x9a41498c3f132e 0x65406984fb1332 0x23143ec8a49160e 0x14a438088d1118e) (w 0x1bb412f89910c7e 0x26544d2804f0df6 0xb9c07740d389e6 0x362c49c83f681df))) (q (q (w 0x115420a83c8832b 0x2cec4d1425f89da 0x9a63b4876b134a 0x265a149c0590bb5) (w 0xf9423e829304d2 0x1a742ad839885cf 0xf943b48269134a 0x9a617382ed132e)) (q (w 0xbb64cb82e78c16 0xbb617684b11779 0xc5a20ac56b0301 0x13ce36184c1091a) (w 0x6042a18c3f18d5 0x170413489a307ca 0x265a1f2c2691346 0x1702173c2e7082a))))) (q (q (q (q (w 0x105613489a30962 0x362c2a086d90c21 0x1d944cb89a50302 0xf9413489a30ed6) (w 0x29543a34181882a 0x4173899284d3 0x6061768181132a 0xb9e23e847904d1)) (q (w 0x13a176c1390279 0xf2427641818302 0x10566728d8287cb 0x106a23ec3cb0a29) (w 0x2046e245419a26 0x161e21789b68a87 0x1c9c27387691341 0x162414989968b13))) (q (q (w 0x1a242e18b3a8b13 0x18062ad85048b83 0x19c430046198cde 0x1b2c5868e9704c2) (w 0x2cec3458c990fde 0x18640d346018e3a 0x186427d41a78c02 0x16244d285db034e)) (q (w 0x13ee3ac86aa834f 0x34c2ad81ab12e1 0x69c4658993134a 0x10c1f040d38b12) (w 0x182a021c403081a 0x170406941a78bb6 0x1dac3b489a3134a 0x6042f240d3809e)))) (q (q (q (w 0x13dc0d341818bd2 0x1d542ad8cc8834f 0x16261f985128357 0xc22edc11718f1) (w 0x9ac3034031822e 0x13ac073854e84d7 0x1806259819681cf 0x1d7c3f782af1675)) (q (w 0x30a157c6e10e3a 0xfa42a0460b855a 0x4e40a54541962e 0xcb413b88948c33) (w 0x144c2098dac84ef 0x2b842d244139cfe 0xbee30482fa8b4b 0x138426f844b0739))) (q (q (w 0x25e4001897a873b 0x192e25e82108897 0x194e4f880031401 0x19560848117086d) (w 0x195e2b5857702bd 0xe9c1d286430835 0x1a761e08d5a8d37 0x25d2354c58503b1)) (q (w 0x169238ac56b0aee 0x15e40b345a58df6 0xd9e036836682cf 0x1532229c27308a5) (w 0x16fc176454d8b5a 0x26612b809885db 0x1b62262c6f90989 0x13441db46d9899e)))))) (q (q (q (q (q (w 0xb9e2e182e6876f 0x122238bc6f911a9 0x1ba430144898c72 0x5a613b81688c07) (w 0xef2134c5c304d1 0x1bdc404427785b2 0x2e636d80b8877b 0x4da398c3b30e85)) (q (w 0x1bdc2fb41378c62 0x3e637b80f88bef 0x1e6a187c6f7061d 0x1bdc20a473f8c6e) (w 0x1d0e2948962882b 0x7023a5ce7f1b19 0x18c404b41c18dea 0x4963188124812f))) (q (q (w 0x732261c0ff0985 0xe8427941cd95d6 0x33c15280c28743 0x18cc51340c381ae) (w 0x18b450e40cf93c2 0x19641dc40d7944e 0xb6410842a58cb6 0x89e39182268773)) (q (w 0x13ce6fe853f1559 0x108a194c3290729 0x262232cc0010146 0x33da32dca1d0c76) (w 0x18ac35e87518f8e 0x196a35ec4b10146 0xc35e87650146 0x31da32cc6590002)))) (q (q (q (w 0x1284255837b0c72 0x18ac341822716b6 0x212c00046bd9096 0x11223cdc6590f27) (w 0xc3cd86830f8e 0x432c86bd0c56 0x1e763b289ce8f37 0x1e6c00180011862)) (q (w 0xdac50446598cb2 0x128463b479b940e 0x337c11447b78956 0x4d409d88be8f93) (w 0x1f7629487008faf 0x194400f801d16ed 0x8241c68b430456 0x760f185ef05b2))) (q (q (w 0x1f862da866317f5 0x305c0a580550715 0xb4a1c5c1390d3e 0x13842a8855902b6) (w 0x28bc4f08ad714ca 0xb4e4f984bd09ee 0x1872335c5af0cd5 0x1c8c3ad870b0822)) (q (w 0xb9c0038bcb1272 0x16cc2f285e908ae 0x179422b85e88823 0x1fbe19a89888c3b) (w 0x1f0a2aac555087d 0x27ca3fac4bd0a36 0x2cfc51347fd978e 0x2b5c3f889bb149e))))) (q (q (q (q (w 0x1be416c8bd31d32 0x15442bf892f01fa 0x104450187ef0bd6 0x1c2c884e70242) (w 0x27cc50e85b70b5a 0x16dc2d680070956 0x1c2c34c85e89013 0x1a6638386c70eb6)) (q (w 0x1ff63fe84d71012 0x292c57d8aa105a5 0xb6417a87f10ff2 0x24bc08f80d90df2) (w 0x2f1c17484111406 0x1c1c5bd8c1709ce 0x1ff40a380f10fde 0x15fc3c785ea823f))) (q (q (w 0x16dc2d68007023e 0x1fbc111814b0d32 0x11e4003411f8ffa 0x1a7c17687e117f6) (w 0x12ac250800685a7 0x1c44de8a1c85db 0x278424787ef121a 0x3f438882f28823)) (q (w 0x14d44d1833905b2 0x1c2c31584110f4e 0x24bc1698a0313c2 0x154433589f3180e) (w 0x12c417685af0bca 0x28742228a2685db 0x47c51d87ef1376 0x2f4c0908da48823)))) (q (q (q (w 0x268c07e841115ae 0x280c37887ef0446 0x164408f8a3b05a6 0x24bc2bb89f30aa2) (w 0x16bc2dc80070afe 0x136c17685eb0bd2 0x14d63208a268823 0x29944268a4b0e26)) (q (w 0x24bc2a8859101fa 0x280c4f984bd0afe 0xb4c56b89e10e16 0x16bc2dc80070aee) (w 0x139c17685eb0bd2 0x21c6cd81b68b5f 0x10446e685af1376 0xb4c17685e90bd6))) (q (q (w 0xbb635f8da685a7 0x287464583650a69 0x1fbc032870716f6 0x2a843858bc713e6) (w 0x48407882588823 0xde416c814b029a 0x1c1c2738b7b0de6 0x253c08f8a3b0fde)) (q (w 0x129208fc41105a6 0x228413b42598102 0x2a4c5248bcc85a7 0x129621381f28823) (w 0x1eaa273c5a115e9 0x278229ac2090dee 0x196451b45a19542 0x374c51b45af823e))))))) (q (q (q (q (q (q (w 0x22a234cc5af1422 0x2112378c115020e 0xb443418089164a 0x431580d71862) (w 0x432d8699146e 0x17ce2f98699946e 0x17cc51386311439 0x18f42d045f39312)) (q (w 0x1c4650e86991312 0xe723d5c3bb0ca1 0x2bec397822b003e 0x1fdc3fc8a4f0faa) (w 0x82457a82f50fe2 0xe7625e82d907b6 0x1fbe4d187731311 0x26243fec3f91439))) (q (q (w 0x32ac3fb48099346 0x202e078831f1686 0xed41d782c90f51 0xe7400f82768593) (w 0x2c1c3ea82c90456 0x2bd417a87f10fee 0xc5c0908bdf1016 0x1c444e48a2f1012)) (q (w 0xf6c4c482090df2 0x284428c89a305b2 0x7e3f784bd0b5e 0x3dc39f83f90739) (w 0x1fbc00f81270e5e 0x16bc50885190412 0x268c16c87111312 0xf346908a3a803f)))) (q (q (q (w 0x131428182010b32 0x1fc45278a4b0e5e 0x12f409380f705ea 0x1be42d78a110a32) (w 0xb2634c864105b2 0x28442c885990959 0x2f821cec6990b5e 0x56c31289e10d92)) (q (w 0x137c2a98b57079a 0x1fc43fc8a4b15f6 0x12f45178af505ea 0xb642d78a110a32) (w 0xb241ce86990c82 0x1b245e4415b944e 0x292c5ab83cd0c4a 0x19042d78a110a32))) (q (q (w 0xbc2164c39d0d32 0x2f7c16487f1063e 0xbc2164c20105b2 0x20143c3831518a2) (w 0x14641648a4710c6 0xb6437c85af1422 0xb264d18a27073a 0x194200841b13c1)) (q (w 0x292c3ea8b570456 0xeb43f887f70c3e 0x202c57a82f502b6 0xb24223812117be) (w 0x12f434c86410e22 0x7c513839d05b2 0x284428c89891346 0x26244d187730b5e))))) (q (q (q (q (w 0x7c5378bc8803f 0x56e51386990df6 0xb262a8855f1b21 0x168218fc0811469) (w 0x284450e82c90f82 0x1a644c4815b0b5e 0x1a6419a801f803e 0x43415b814c82b7)) (q (w 0x27cc73a815b13e6 0x32344ac42c982b6 0x51c68284f7033a 0x5340ad8dd50592) (w 0x176c36b8be68593 0xb244a78205073b 0x56c68289f3029a 0x22e45574205828e))) (q (q (w 0x1d445442c99686 0x4d4454407580fa 0x81450143db8276 0x51c0a6839d07b6) (w 0xe72102c6e50232 0x1b1c6b1439d8dca 0x5346a882b68803 0x8144f9815b1406)) (q (w 0x12fc26080da895b 0xf6c15b814a81b7 0x280c2568115020e 0xade10289f302b6) (w 0x36e27280db09bd 0x124c3ab84710815 0x137c06d83790d76 0x2a4c4728839129e)))) (q (q (q (w 0x233c2c885b5121a 0x1d407888c7118a 0x51c38080651bfe 0x14a46ec8a110296) (w 0xadc32d8a2f13c2 0xfc0098a3b0dce 0x27cc0ad8a030276 0x4ec5c04493840a)) (q (w 0xed44cf83e0895b 0x20ac626840b0766 0x6ba1f0c83f0f8a 0xf8423980c902f6) (w 0x15640e28c450816 0x16441bc892f0aca 0x51c6ff894f0222 0x1f643dc87971072))) (q (q (w 0x284446888cf0d3e 0x15448687690e02 0x15440a5806500ea 0x12b44f084930a52) (w 0x262417489c9145e 0x28ec37382b70cb6 0x280c09d803f0026 0x1d610289f302b6)) (q (w 0x123450e81df1c9d 0xc4436082e105be 0x231c4028a49062a 0x6c4f087dd11a2) (w 0x4841ed8379063e 0x51c4a7814d1aa2 0x280c4e48a2f09b6 0x262410289f302b6)))))) (q (q (q (q (q (w 0x28ec37382b70cb6 0x31543de80750de2 0x32616c813680eb 0x3adc39a417b81fa) (w 0x6be31e86bf1afa 0x35f42b186bf16d1 0x8c4057818083bf 0x13e37d804e815f)) (q (w 0x8aa102c6bf0531 0xa640f285ed1d76 0xf1c27642b78c7a 0xc7e365855485bf) (w 0xada1f0c06f1a81 0x1be1f0806f079a 0x13c4d081a7132d 0x26540698996834f))) (q (q (w 0x191467b40d3834e 0x2bc06941a785a2 0x26542d98180815f 0x268405789930cb2) (w 0x34a057c0d3009e 0x14c11040d38526 0x2692029c23f048e 0x268405780d318de)) (q (w 0x1154276404f809e 0x34e09c8144815f 0x29202dc48500b5 0xb0463380d508b6) (w 0x1f643e440a584aa 0x34ba06ac203100a 0x28120c0cbeb1082 0x60450187650e06)))) (q (q (q (w 0x12ac69741819b32 0x2fe2101c5eb0486 0x1d9450282558b6e 0x15e42bb8a031a5e) (w 0x20f450142038406 0x382c6f88a050eca 0x27dc101856b0996 0x80a149c8f71372)) (q (w 0x3c409b420389e6 0xd5427783ad13f2 0xade37085710996 0x27e20e5c1cb0e81) (w 0x127c0e5866502e2 0x27ec16c82b71a5e 0x35ec02785f112f6 0x1c7421086e10496))) (q (q (w 0x1da43b58a051406 0x80e149820313ee 0x293c3c281a30625 0xb6438487f10ff2) (w 0x13c07e83450412 0x280c4fd89210f7a 0x34bc2be895f0afe 0x15442798dfd0b6e)) (q (w 0x68e051897b155a 0x35cc2fb864313f5 0x1084027837913f2 0x1d9421784811406) (w 0x25ec0d18a050ba6 0x37f405184f30962 0x25044f286fd0dfe 0xa4c1018a430302))))) (q (q (q (q (w 0x11642a68d2e8147 0x15e435085eb0486 0x27e41d988da8303 0x29f4282804f0cca) (w 0x2c444f2856d0347 0x68a101c9fb0556 0x292410185d90afa 0x1bb44bd87dd118e)) (q (w 0xaac58889e501ea 0x190c32289d313f6 0x3d64fd859f0c56 0x231c524878d13f1) (w 0x25ec02789e50c06 0x274c12584210c0a 0xa4434041a381ea 0x3adc64f87e90ba2))) (q (q (w 0x231c4628a49160e 0x25ec104860311a2 0x27e412585ef135e 0x68c1fd818113ca) (w 0x27e20c0c0f50e92 0x209c07a81810c5a 0x1d24051876f11de 0x13a07ac7270baa)) (q (w 0x16b42f241818f7a 0x385c5d48d2f0347 0x180c68f8c4c8407 0xd144b7429192f6) (w 0x5740278c3501fa 0x27ec49083b30522 0x15ac113856f13ca 0x274c69789010c72)))) (q (q (q (w 0x12c42508457096e 0x384c6974291891e 0xaae2bb856b0527 0x2a0a15bc1890b1d) (w 0x15bc15b42c181fa 0x279416089210afe 0x30d446887870556 0x5744fd804f0c5a)) (q (w 0xade5018291034e 0xa4e2bf856f0525 0x1c0435b86b50421 0x248407e8aab06ab) (w 0xa4e14885510526 0x39bc14982ab13c9 0x80c15b85cd0522 0x28c07a8a0313f2))) (q (q (w 0x68a07ac1810df6 0x11d402742038ad6 0x167c32189d28523 0x17dc46389fb0e62) (w 0x25ec2e68e6f153a 0x1b842a889e50496 0x27e433887410a0a 0x1efc1bf8569009e)) (q (w 0x1c7437d836f0706 0xaae2ff8c348527 0x2924583809713f1 0x30d446888c7118a) (w 0x27ec31a8421009e 0x92c149897b1caa 0x3d44fb876b1406 0x18144f240978146)))))))) (q (q (q (q (q (q (q (w 0x274a07ac92101fa 0x18b431c89fb018e 0xd443dd856913f2 0x2bac46387010b9a) (w 0xce41b180f50e12 0x255c0d940c78df6 0x2ab44e941b38dc2 0xeb40d989e50766)) (q (w 0x1604764866511b6 0x292474c80f101ea 0x2a7446888c70f0e 0x1bec4bd89f90b9a) (w 0x31e0638aa905b2 0x31c07ac421009d 0x1da43b289f71406 0x28c04b8a050b4a))) (q (q (w 0x12c43218750812f 0x31e1ae804e8147 0x6ce2d685b71a5d 0x92e002876b13e5) (w 0xa4e36c86d30029 0x32b215bc55f13e5 0x4ec2c443518b86 0x29e17080a686bb)) (q (w 0x56a170caa113c5 0x721f0c0030ece 0x108653a82b503a6 0x2ee4027445b92ee) (w 0x304c4ec845b08e7 0x1c2c4eb864d0c56 0xbdc3fd865088b7 0x247440e834502f6)))) (q (q (q (w 0x27844e882d903c6 0x1b7c36e8ac1030a 0xb84383853714f2 0x19344bb89d708b6) (w 0x1bec609870b13b2 0x56c4f942e19542 0x1eac09b445b9406 0x137a23ac2d91d32)) (q (w 0x2e450244858aba 0x1b3436385f88927 0x137e2e38a86896f 0x330439680d51085) (w 0xc5c328812d1432 0xfe42fb866901fe 0x17bc318817108ea 0xb6425e81e30412))) (q (q (w 0x1540f9454d8df2 0x7ce25884271b36 0x2b22154c2a90441 0x109e39185bd09a6) (w 0x4f2269c7cb04d1 0x15dc55345538b7a 0xf9e1f384168aab 0x9841bf8b61066d)) (q (w 0x190c1f48d70866f 0x1bac37489fa8ab3 0xc6e165831a8ac7 0x15b62f4853f0bd5) (w 0x15be502865913e9 0x15f64908659123d 0x16066978659186d 0x16264fd865913d5))))) (q (q (q (q (w 0x30922d0c76513c5 0x16b616187bb0966 0x16be2ae8561123d 0x10da2e6c005012d) (w 0x144fb402d805a 0x47e08f8a108ba3 0x9a634783ef04d1 0x139a2eccc1515f1)) (q (w 0x64a1fec3fd0d7e 0xbb45aa40e581ca 0x2be417c8c150ff2 0x159c0f1834501fa) (w 0xbb625884a48327 0xff217ccb230891 0xff61d9863d03c6 0x112634283ef0c4d))) (q (q (w 0x56c25e85190909 0xa1433b44858006 0x443e982de894b 0x4bc1ea84fe85bf) (w 0xc540538310825f 0x1a3c72340a78056 0x35438b838087ab 0xb6401588050f0e)) (q (w 0xd0c0b7438183c6 0x139e178816f8056 0x17b629787311065 0x19722f8c1391989) (w 0x3320abc65f02ae 0x3fc0b740cd8df2 0x3a3c02745f981ee 0x25dc1d989788bff)))) (q (q (q (w 0x127624e8d708c3f 0xbfa312c3cd1875 0x139c18b42ff802a 0x139e16c88050f0e) (w 0x1b1c21f80e3063d 0x1372320c5b301c7 0x196e25e85190aba 0x56a33bc0fd0fe9)) (q (w 0x24d234cc003176e 0x61205bc0b70576 0x262a350c70b0a6e 0x26041e986a1016e) (w 0x2de239851b1826 0x2ee448a83b9009d 0xc08f84bd016e 0xcaa08fc51b0baa))) (q (q (w 0x39c277432b878a 0x39e38f85710dc2 0x13a2b8c8671595 0x16f40af435b86b6) (w 0x17042ad81ab0e52 0x386427246cd8db6 0x245416c80fd068a 0x25f4292855d030a)) (q (w 0xfec60985370c82 0x1b7c02786cd1312 0x25fc36e89790766 0xbea366c70b05c2) (w 0x30542cb85931afa 0x21344298347160e 0x187c4be865b0aba 0x25fc08f85ef0c5e)))))) (q (q (q (q (q (w 0x2e45e3898912f2 0x304c4c0897312f6 0x2e63a482e107f6 0x2e605c86cd0e0d) (w 0x47e6e0897d1b86 0x12f448a8c0d0e25 0x7c28d80b70b4e 0xecc60989810006)) (q (w 0x2de33e8756803f 0x12fc3f8831d11ca 0x3a0c17986690f76 0x3f41a284bb0d56) (w 0x15fc62589150d26 0x110c25585eb08c6 0x16ac1bc82d902be 0x262418f870f0b22))) (q (q (w 0x29e43838c01009e 0x25cc00f897b1772 0x2e44c586ef07f6 0x25fc60989810bde) (w 0xb845e38979023e 0x2e6600838a803f 0x1fe457d867712f6 0xce41fd82d905e6)) (q (w 0xaec48a80fd098e 0x7c49a84db009e 0x2f1c4bc811f12fe 0x300418f401f85c2) (w 0x47e60987070b6a 0x2dda0c7c18f009d 0x2cea17dc3bb03d2 0xc7e2e187470906)))) (q (q (q (w 0x132418f855b0ae1 0x36dc38e800512f6 0xeee4c5801f130e 0x4001876b0be5) (w 0x51a241c01f130e 0x7c6eb44bf8272 0x118c19381aa8ae3 0x175467d8a7d0dc6)) (q (w 0x108c1e6838e864f 0x30fc33c843f1302 0x7c4c38b3b0356 0x1cd20d5c71d12fe) (w 0x257c4c0846d082a 0x177435f85fb0c3e 0x21fc0f48b5309ca 0x2aac4028a93160e))) (q (q (w 0x234446388c5119e 0x261c29386ed1306 0x3f416c855f003e 0x108a1c7c44312f2) (w 0xe3c380862b0b3e 0x6ac2c885bd02be 0xc9c02785c112fe 0x262465a8935038e)) (q (w 0x149c241897b0ae2 0x1bb44c583bb12f2 0x6ae0ba801f130e 0x16f428286710ea9) (w 0x1704577815f0aea 0xc9e6e583630896 0x3aba04ec2d50139 0x132465b838f8fa6))))) (q (q (q (q (w 0x24541938db68777 0x7c4c3898b0356 0x17ac2db86568357 0x55c02743278bd2) (w 0x195c0d1815e82af 0xc9e11883270942 0x108e4c581ab12fa 0x89c49c86111b15)) (q (w 0x393460084ab02be 0x25e432c897b0b66 0x25f400f89870846 0x25e20afc98b0356) (w 0x3934193897b0cb2 0x12c44c5801f130e 0x57e0d5897d02be 0x178a0d5c3e30be1))) (q (q (w 0xa41c943278c86 0x1da40af4029872e 0x112e3b2815e8847 0x36a2236c01f130d) (w 0x7c4c3815f00b2 0x112c4c4800512f6 0x25f200fc01f130e 0x1d7200fc01f0846)) (q (w 0x11b20afc68b1bc6 0x444027401f803e 0x10e42de81948223 0xb96172804e832b) (w 0x346a173c2e71c99 0x7d402744238276 0x7be0f7804e83eb 0x13a225c745009d)))) (q (q (q (w 0xc1c02743038606 0xc16182804e860f 0x13a1a6c34d009d 0x464027435986b2) (w 0xc06180804e8233 0x13a083c107009d 0x1b7c0274115822a 0x120e371804e88db)) (q (w 0xdb22b8c6e5009d 0xb8c027436d85d2 0x7f617481fc85c7 0x13a0ffc2e903fd) (w 0x321c02742fd85fa 0x165e611804e8b27 0x13a2cfcc41009d 0xba463945e38cba))) (q (q (w 0x17ee5d7804e8be7 0x13a185c30b009d 0x32340274611992a 0x195e695804e8c3f) (w 0x13a32dcc5d009d 0x29f4027411d823a 0x19c63c5804e8cbb 0x13a33bc7a7009d)) (q (w 0x1ac4027467d959a 0x1ac66a8804e8d27 0x13a366cd47009d 0xba4665410d821a) (w 0x1b5e73a804e8da7 0x13a36dcda1009d 0x57402741d183a2 0xb1e163804e82bb))))))) (q (q (q (q (q (q (w 0x13a36ec721009d 0xba415244db89b6 0x1d603a804e854b 0x13a174c401009d) (w 0x33ec027439d873a 0x27c460989ea809f 0x6d60da860a8803 0x280451c810113bd)) (q (w 0x182e16c8e608203 0x6de25881b71559 0x50a36fc6d31ba9 0x1f8a109c3970426) (w 0x1e94098837106ea 0x11aa005c00b0efa 0x2eac428413186e6 0xd145d046238c46))) (q (q (w 0x171c66d46e381fa 0x179c61687628dcb 0x1454716868f0c92 0xfa428786d50da2) (w 0x14fc22b89748bcf 0x42e6f2810a8c93 0x1a3e67c8893112d 0x1b461f58d751bd1)) (q (w 0x10c2377ceaf1711 0x15543688eaf0212 0x2f12253c4a70782 0x1bbc1d28de90282) (w 0x3abc25384c90526 0xf141d241418212 0x13240a0829309da 0x3ac2a74293894e)))) (q (q (q (w 0xa4c00b85ab027a 0x50427786c70b06 0x35a2075c4c9094e 0x4d4535414187ba) (w 0x3ac2bb856b002e 0x10646ff802c8527 0x29b421b402d89d2 0xf8c21f84c9005a)) (q (w 0xa4c07585b10666 0xf3c6dc402d8962 0x540088007074e 0xa4c2f0802d0e2a) (w 0x3ac2bc856b0aee 0x12c45fd402d8992 0xc4c3608d6881d7 0x23444628805160e))) (q (q (w 0xf3e1f58d6c8527 0x5c4147831d0e99 0x14d41308779059e 0x19e4345804f13d2) (w 0x2dfc33789eb123e 0x27cc72a855b15de 0x279c61b876b0886 0x2a942d985bd0b86)) (q (w 0x1d6a027c9f50eaa 0xa621eec7230b7a 0x9943fb8651182a 0x14dc0c2891f068a) (w 0x11cc53c870b13e6 0x304c4f585ef05c2 0xa6421089f48533 0x27ac170862f08e6))))) (q (q (q (q (w 0xcd44bc89e91826 0x56e001815a8533 0xc1e21f8405060d 0xf8e1e686131aed) (w 0xa4e10486f70525 0x2c1c1b782a701bd 0x24b2153c8c50526 0x1dac0ad44058afa)) (q (w 0x15560ac8a38894f 0x66a2bbc63d0e61 0x39612b835f01ca 0x66e5758a9308ed) (w 0x12341d081a5169d 0x61c139802302a6 0x1fe43c280fd031a 0x8e26086b50c16))) (q (q (w 0x67e0cf81a10629 0x6861038129062d 0x9cc04987770f21 0x7140cf818b0342) (w 0x139401183b5075e 0x1ad435d84c10e72 0x3f40cd87ff0422 0x2bec3c282d90ace)) (q (w 0x182c3c388e30ff2 0x10e42c782428047 0x198c7264093885e 0x3454398418b8b66) (w 0x5120cfc3b31492 0x10c20d2c0790276 0x22b2087c10f020a 0x9ce3368349101e)))) (q (q (q (w 0x11cc19a842112f5 0x18ac4fc8c1313f6 0x9221a4ca010e16 0x11d4334837106ea) (w 0x5c41fc85f70342 0x2f644a0833512f6 0x1b1c50182d913ca 0x1c1c53c8473178e)) (q (w 0x18ac37b8349140a 0x26bc4fe89f90e16 0x9265008c1313f6 0x393a1a4cc150519) (w 0xcd4500435f83b6 0xb3c3bc89f88743 0x25ec60989fb01ea 0x9da210ca010742))) (q (q (w 0xb6474c836b004e 0x11de5498dfa804f 0x9244fb81811b29 0x14ca2bcc0f51406) (w 0x2f1c4f2457d85c6 0xdbc01445839402 0xecc2ec44218842 0x280c4fc8e6f0f1a)) (q (w 0x25ec60989fb0926 0x1d9c2108a028927 0x15e42c182e10926 0x28041d0824913ee) (w 0xb8c3dd83988843 0x112e236844b06b6 0xdbc3e78a4f059d 0xd3c0388393045a)))))) (q (q (q (q (q (w 0xad416a87bb1202 0x36c21a7c2090c6e 0x112c1a78b29030a 0x27dc60989fb05c2) (w 0x28041d0897b0492 0x25c124c4211242 0xa5c14d82aa869f 0x1450042978dda)) (q (w 0xe8600282488537 0xf9e00a849f07cd 0xc961f384a90649 0xf9e6ed8e0d1421) (w 0xbfa210c37f158d 0xfda17fc4cd0996 0x304c21c8bcb0db2 0x2d3c0238a5e87ef))) (q (q (w 0x112e21a80da808f 0x1cc2135c27104d5 0x22aa236ca930c8e 0x1222249c66d086a) (w 0x11aa206c40d08d2 0x297c023833b0246 0xde4373860b155e 0x30d456a8aae808f)) (q (w 0x277c6f78a0088d3 0x122602c85cc88d7 0xe8624480590741 0x132e4ba8c130049) (w 0x285a266c6050ca5 0x286a207c9db081e 0xdc453045798766 0x18bc1a488528b07)))) (q (q (q (w 0x6fa1a4cdfb0766 0xadc497458f8272 0x12c20442b78b5e 0x10260cd88c68097) (w 0xe943eb83eb1bd1 0x1b5c32d811d005a 0x353a08ec4c90b3e 0x4642b8859f98f6)) (q (w 0x4761a7811d0992 0x11cc2b8c765141d 0x17862398a0e8bb3 0x7a302c33f0831) (w 0x4540a64247848e 0x176429c8a128c27 0x31c1ac829100ea 0x184c017859705d2))) (q (q (w 0x19c43af4539822a 0x1b0c66745d98b66 0x137420681ae8c27 0x18fc29489cb143e) (w 0x254430981a11466 0x234440285290eca 0x20e44638a491526 0x18fc37687dd119e)) (q (w 0x13763b28930835f 0x286a0d7c1af0ace 0xc5405386c117de 0x101a053ca2b0036) (w 0x1e3c5e583cd0af2 0x1ce43328c4b091e 0x1ffc40088dd106e 0x159c37985fd014e))))) (q (q (q (q (w 0x2534496870f06f2 0x7c23981af1472 0xa441ad833900ca 0xbc17485d90b2e) (w 0x29c2d089de814f 0xbc17485d908e6 0x6be3b289f0814f 0x1764053840793ea)) (q (w 0x12fc090802f05d2 0x1b6c0a3814d00ea 0x14e42398e8b0616 0xbe08e834f022a) (w 0x1d2053c6391111 0x1d9445742e98eca 0x1d44e381810a73 0x15e623980590d62))) (q (q (w 0x165e24180c70609 0x1d942ecc1811425 0xb942cb861380ea 0xbc2bc88bf020e) (w 0xbc2bc85e1069e 0x118c54d402f869e 0xb9624180c70cba 0x18cc37682930fb9)) (q (w 0x165e31c8a068af3 0x283c1c980c70c25 0x15943d045e188e6 0x36c3e184e10456) (w 0xc1418180f103b6 0x1d41368a0681b7 0x14a450580db0906 0x292454988d10fb2)))) (q (q (q (w 0x281a06dc7dd118e 0x36c49182c706be 0x38416b86c10d86 0x201452483110626) (w 0x1f741e888d1118e 0x2aa400f82090af2 0xdbc25689d5007e 0x36e2398a0f0dda)) (q (w 0x19411782b51091 0x444163814303b6 0x19471340e18276 0x281a117c13b0286) (w 0x76c11780f10822 0x23443ec88c70a52 0x283c25689d50fba 0x894206422f88e6))) (q (q (w 0x7942b283130e6a 0x1f0c20886110d86 0xc040788a070766 0x20e40708923045e) (w 0x233c40287d91526 0xfc3ee88d1118e 0x1bb41b785291416 0x283c25689d50b2e)) (q (w 0x3864f385e108e6 0x7c03b82170011 0x178406d8a0901c2 0x283c25689d50b2e) (w 0xe62004c9e708e6 0xbc2f080090546 0x3832004c34f023a 0x31c1ac807506fe))))))))) (q (q (q (q (q (q (q (q (w 0x11cc50785e10012 0x17ac2318c4a8013 0xe6206dc2910f1e 0x2b4c2fd40e18586) (w 0x154070859304c2 0x16ac2d8801501b6 0x4ec0a580771bfe 0x261a7802f0012)) (q (w 0x3d403a402f8ed6 0x5b2017c02f01b7 0x1d2070c5c70b7a 0x1d9c06d411d8ed6) (w 0x242398a3901b7 0x35646b44009805e 0x4d409d89c6805f 0x14941d985ec83cb))) (q (q (w 0x60400442258c7a 0x8be29b84fa8013 0x434b81ef0841 0x476004811d13ce) (w 0x283a0f7c76b13cd 0x1d942b7426d9926 0x4044f842a389ee 0xa8e27b82a3058f)) (q (w 0x7442ff86dd0012 0x287a16bc30b00ea 0x2181ca0707c2 0x1d9402843058f3a) (w 0x13dc0c782c7060a 0x3d403a81d10012 0x17fa07ac301098e 0x3d618080f50afa)))) (q (q (q (w 0x28a20c7c00500e9 0x15c450942c78fda 0x3d45508767060b 0xf9c51c430b83a2) (w 0x74407a8aa10616 0x3d6004818f0e4e 0xb8c16b86db1759 0x136c29983991552)) (q (w 0x174a07ac30101ea 0x196c0c0818f8126 0x31c00484f7027e 0x136c2798dfd06b6) (w 0x2e646ea80f5028e 0x1443498aa483a3 0x1b340fd869285af 0xd640d782d683f7))) (q (q (w 0x40216bc0c700ea 0x7ec16b82e38cb2 0x13dc30f81570bc6 0x74407a83590012) (w 0x55e0a38dd508e6 0x75c16a81b9072d 0x27d20abc14702ae 0x1d40d781b98302)) (q (w 0x6be23980f5018e 0x5341ce8dd50115 0x19640c081008117 0x2427b8473035e) (w 0x136c0e881570116 0x55e27b82e28117 0x241a6835903d6 0x4fc0868406835f))))) (q (q (q (q (w 0xd6427b82350a7a 0x7ee6d1829083d7 0x13dc09f810d0545 0xdf406380750012) (w 0x7ac0fd823b072e 0x246ea814d028e 0x6bc063807506b2 0x3d40e8808b08e6)) (q (w 0x2a52045c08b02ba 0x3e2086ca4b092e 0x71448140f98412 0x4fe11c89431246) (w 0x5764f38bc70609 0x6be3b3876b1471 0x6ba0e8c0850299 0x1d40ae8b9d178e))) (q (q (w 0x60404580f5018e 0x304c16382e082bb 0x2544096876b1472 0x6be25e8a1303f2) (w 0xb84504860f0fd9 0x1d945078c131542 0x6bc3b38943025a 0xe5c1b781d1003e)) (q (w 0x3d4063807505aa 0x57425e81810116 0x70a0aec6770012 0x6be07a834d06b2) (w 0x31c03a876b1c19 0x9b407a808b0302 0x22c07a80c700ea 0x43406641c38302)))) (q (q (q (w 0x1d9c4fa890f12a2 0x13dc6e7851f0b5e 0x4b40e78302821b 0x279c4a18a090ace) (w 0xb845e3810d1246 0x6bc09f81c31826 0xd6c004818102ba 0x22c07a80c700ea)) (q (w 0x37f4279818e8117 0x3d61d082e8818f 0x13dc07a81810add 0x24045811901eb) (w 0x5762398ab2821b 0x159c00f87c1143d 0x28e4498833505c2 0x4340ae815b0222))) (q (q (w 0x5760c080090116 0x2acc26d80c702ad 0x2427b84730ca6 0x43404581190222) (w 0x324a063c15d0e92 0xfec1708a0f0302 0x436004815b018e 0x2408686350001)) (q (w 0x92c4f3415d803e 0xb840ae818f9566 0x31c04581190012 0x63c004415d87f6) (w 0x22c17080c70232 0x1d9428e418f87f6 0xc0868095023a 0x2bf417e818f02b6)))))) (q (q (q (q (q (w 0x22c08c80090c9e 0x57404480c70c12 0x31c06d89e68007 0x4640dc808b0232) (w 0x16bc3c440958116 0x136c4a140db82b6 0x213452587130b4e 0x3c406d89230d32)) (q (w 0x12f404581190222 0x31c00180950c1e 0x36e00482e107a6 0x2542086c0c70bb1) (w 0x1c4c2cd818109b6 0x434242884d1496 0x12f404580f101b6 0x2400180950c1e))) (q (q (w 0x206dc2e1018e 0x277a086ca390642 0xc30480090f26 0x43208ec0db012a) (w 0x25430483e10302 0xe06d80090006 0x4740018331141d 0x24063809501b6)) (q (w 0x91410b8a148007 0x7c03b800305a2 0x45431c863f014e 0x256315808b020e) (w 0x56c001876b1411 0xe6a053c0090cb2 0x129c34b40c7842e 0x29c0048659018e)))) (q (q (q (w 0x1de03b801e814f 0x56c053876b13a9 0x2560048659012a 0x254053c76b117d) (w 0x22c08381150cb2 0x28e204ac00902b6 0x25400481590302 0x31c4738a0e818f)) (q (w 0x22c0838115138e 0x31e0018095144a 0x2426d818102ad 0x3344a640db818e) (w 0xf8451c87c7159e 0x213452580db141e 0x31c4ef851b0d32 0x3c404a892d144a))) (q (q (w 0x24001808b0222 0x13dc26d8100812b 0x60400480950002 0x239c3b38a0e818f) (w 0x271c0018a2502b6 0x31c0458107022a 0x25400081811472 0x3d400440958012)) (q (w 0x22c08c80950802 0x1403a81ef0006 0x46400180090802 0xe23980950116) (w 0x285442a864d003d 0x12f460980030e16 0x14dc385408b8a36 0x22c3508926812b))))) (q (q (q (q (w 0x1d7a045c2e11826 0x36d402940c78d8a 0x215c1a280fd0c9a 0x1f045b48911003e) (w 0xe141658945030a 0x12f4609838306fe 0x1574170851b0116 0x1cfa029c00305b2)) (q (w 0x18dc10482130242 0x12140788b1d003e 0x218c42d87d91526 0x14c0638591147e) (w 0xb8428d808b097a 0x7a029c00305b2 0x2492066c2d90e7e 0x3f406dc0cd0312))) (q (q (w 0x166c096834717ca 0x146c045800300a6 0xa029c55d05c2 0xb8428d84bd0772) (w 0x6243e0801e81eb 0x36a080c911128a 0xc080812d039e 0x62406640db8a36)) (q (w 0xc4a18923025a 0x17942a880da8203 0x146c06383850202 0xb3c19a801e818f) (w 0x218c402800306de 0x3d406385910e26 0x146c25e808b00a6 0x2541cb405385c2)))) (q (q (q (w 0x153400f405380a6 0x304c5148335143e 0x14e02980031466 0x293c17a8131059d) (w 0x1f443e78aeb054a 0x52c0788065045a 0x3340908127028e 0x18ac37c802b0412)) (q (w 0xb6425e84fd0e16 0x2992045c01f0006 0xdbc19183bd0e36 0xad40a3839701e2) (w 0xf4c045812105ba 0x24a4045c209019a 0x14c609802b124e 0x130c385862b0422))) (q (q (w 0x12f419a82d9003e 0x252404540958006 0x130c04a82bb128e 0x7c25e8c130056) (w 0xc16c8335073e 0xb84385862b00a6 0x14c28d82e080a7 0x4d42098d9e80a7)) (q (w 0x287c0f182248117 0xb840018335003e 0xd1401140958aba 0xecc4a289250047) (w 0x292441a840f189a 0x4fc2ee887b10fa 0x14dc19a8185003e 0x14942ea80030056))))))) (q (q (q (q (q (q (w 0x1c2c31584970aba 0x38c2c886c709be 0x14c1248c130e0e 0x25417083fb0df6) (w 0x6140bd88f4812b 0x241400f85370766 0x241c48783350e16 0xb846098003012a)) (q (w 0xdbc1fc82ce812b 0xe5c4938925018f 0xcd416a801f030a 0x287a066cc130006) (w 0xcd41cb801f018e 0xc0668a291a46 0x254062c0c51826 0x22f40f18348818f))) (q (q (w 0x11fc0da40cd9112 0x305c03e80991942 0x98414180cd00fb 0x1b2c2f9832d0116) (w 0x1c2c00f8399072e 0x1b7c19a82d50e0e 0x254063817501fa 0x135c60980030aba)) (q (w 0x1bec02982490e4e 0x11d445e409585c2 0x984141807d1112 0x17cc19686df0116) (w 0xe5c0ba80fd0d96 0x1c1c385801f0732 0xc19a82d5018a 0x92439384d71826)))) (q (q (q (w 0x248a03ec6fb00a6 0x281c0c283b30326 0xfec00186410a6e 0xcd400f870b05c2) (w 0x92404a87071826 0x28c2045c6fb00a6 0x287c4e5890f03c6 0x1f400f808b1452)) (q (w 0xfec0018c13066a 0x2c1c13b407d85c2 0x11141c6888f01fe 0x3014265408b8f1a) (w 0x282449383f71802 0xc60981930116 0xcd400f807d07f6 0xecc37d80530492))) (q (q (w 0xd140ea409585c2 0x15fc16789250ffe 0x1edc4a285eb06f2 0xfdc08f8c0118ee) (w 0xc04a8531140e 0x1c2c03e82e107f6 0x14c1248335003e 0x14e03e87670df6)) (q (w 0x223c03ecb070249 0x7c50e836b1132 0xb841fd83351916 0x14c53c8a27145e) (w 0x2f1c14c8c130006 0x25614e8a0680a7 0x7a04cc6bf1ad1 0xffc2ee40c59b7e))))) (q (q (q (q (w 0x3363a68b50818f 0x1fdc1b883750faa 0x3a645468727089a 0x3c4089858d026e) (w 0x18b416c8ba509d6 0x36e104817103c6 0x61418c87790031 0x10fc6f485cf0242)) (q (w 0x1a8c00f820901b6 0x10f420d84190c9e 0xe9421b83a70862 0x222449d869b117a) (w 0x1bb401681991502 0xac207ac6190006 0x7a080c3a5074e 0x48c1b44107963a))) (q (q (w 0x1e7c65e81031286 0x20840cf83450f32 0xb6474c81e31416 0x1aaa081c2650672) (w 0x19d42ab810d88ae 0x2dfc2e0837f1d0a 0x44634183dd0f8e 0x1bc06a83bf0205)) (q (w 0x1f643c38a491072 0x234446388cf100a 0x18fc16c86ed170e 0x1be0f18c13141e) (w 0x19cc3558457015d 0x40e363875d06fe 0x13241ae88d30ea6 0x14a413489e71d0a)))) (q (q (q (w 0xf746098a0f07f6 0x30fa08ac6830f8e 0x4662e1825b0d9e 0x69c32284591d0a) (w 0x1a0c1ee87c71382 0x145c6158628823b 0x30fc52a83830d9e 0x1a0c2e183ef1a06)) (q (w 0x7c0378008823f 0x281c0888a1109ee 0x257c4ea81150f8e 0xf7408e811f1d0a) (w 0x2c400140098d06 0x304c50785230c72 0x27dc1c2894306de 0x78c687406f8012))) (q (q (w 0x9fc00f86970932 0xc52f87ff1492 0x190c35386650502 0x1f1c341806f13aa) (w 0x283c1bf836f0dd6 0x250c09683831826 0x281c00489f7070a 0x1aac252839080df)) (q (w 0x17443e3842f08f6 0x24341806f1a06 0x44456785ca8223 0x1d743918d030f8e) (w 0x1be004868300de 0x231c26c846d11bd 0x1f743a183b307fa 0x44600f863b0a52)))))) (q (q (q (q (q (w 0x150c2e48ae71d09 0x45632186d50a8e 0x4762f78c9f0281 0x47e2e285bf1d09) (w 0x132416680e70795 0xb2c14440e787d6 0x14c2568e3c824b 0x173c72e85d6824f)) (q (w 0x68c33580ec8263 0x22408041378ad6 0x5063218d6e8203 0xfe418c81210a25) (w 0xdec0a080250412 0x22d41d586ed0222 0x10dc1d483a7000a 0x7c4448431087a))) (q (q (w 0x36c65a893a8223 0x5043b4802503f2 0x3c4234852b06f6 0x1b841fa84f1117e) (w 0xeac0f18111111a 0xea41d38005116a 0x10c421e83a5086e 0x9600f88890c76)) (q (w 0xbca06dc4b502c1 0x30d4468878703a6 0xb44445852b0c72 0x22fc44480250202) (w 0x14c4e388a90742 0x2e94078800305b2 0x1b841d28005116a 0x193c00f41019152)))) (q (q (q (w 0x10842c585568223 0x22bc2ad80250312 0x10f408085d50ed2 0x22fa012c4311152) (w 0x9645480250742 0x10f40128a7912e9 0x9621b84311152 0x6ca080c76902b1)) (q (w 0x11ec32441418b66 0x47e2da811e82b3 0x297a0aec6f306ed 0x46c16f41618dda) (w 0x276257809c8237 0xc620bdc5c30bcd 0xe0c43741818dda 0x11631b80448313))) (q (q (w 0x2920c7c6ed0555 0x3fc17d40a5855a 0x68e371815a833f 0x720d3c27104e5) (w 0x7841d8401d8c62 0x6ce37c8380835f 0x92005c02b0015 0xb1400f41b58eca)) (q (w 0x70e0f8801e8373 0x7a0e8c2bd003d 0x191400f41d385a2 0x216042801e83ab) (w 0x7a044c089003d 0x1ec00f407f80fe 0x7ae10a801e80f7 0x7a0f7c217003d))))) (q (q (q (q (w 0x8fc00f40838106 0x7ee11e801e83e3 0x7a108c245003d 0x88c10f401f8482) (w 0x856111821c8427 0x7f210bc2230435 0x9400141fd8446 0x12da10dc76b004b)) (q (w 0x22420d421d86fa 0x2342111c111043f 0x74c0c241338266 0x8d6196836c845b) (w 0x8ee14f8399072e 0x14e211ec36f0161 0x148c11e893b070a 0x5045ff423d804a))) (q (q (w 0x8f445a869f01da 0x22fc0e9823b072e 0x88c44586390436 0xe9444483a70862) (w 0x93211dc0250e4e 0x29c45a818b0282 0x5060128539004a 0x234211ec63b1111)) (q (w 0x221429187010366 0x504375823b047a 0xe9414f80191112 0x4b410481808367) (w 0x2c4c051893b117a 0x222c2588765115e 0x8ec0a080250366 0x29e01280a7149e)))) (q (q (q (w 0xa7c00c83451685 0x29c3f8876b117e 0xe9411d888903c6 0x22ba00cc003004a) (w 0x582012c1b50b66 0x9412640a786f2 0x10dc10d88bf0b02 0x640018431087a)) (q (w 0x6402989c68033 0x1c0446687f28033 0x752012c6e9143a 0x1b3c3108629042e) (w 0x9820a0cc3f0d06 0x8aa0d9c1b903a2 0x20cc3e8806b0096 0x10bc23e89de8097))) (q (q (w 0x34195406b8872 0x224088841c836b 0x15ec19c81d88437 0x1fc40c423b8226) (w 0x8fe03b8a80847b 0x29a120c1090031 0x9940f540a78242 0x1b2442c82db0672)) (q (w 0x19e4122c3270c42 0x1b9c3a4875707ce 0x912124c64307d2 0x1412122c64307d2) (w 0x91434386950ad2 0x9243878a11048b 0x39741bc8aeb11da 0x281c3ff88050b22)))))))) (q (q (q (q (q (q (w 0x93c26780a70a1e 0x1d242ac849f067e 0x35e2053c3e9033a 0x29c3eb853b022a) (w 0x109a053c3e9162e 0x38bc1c78d8b0ae6 0x9247178e848493 0x59470886008497)) (q (w 0x375445f41658e46 0x2cb4742857302ca 0x5320b2c38f0226 0x602126c1130112) (w 0x1e6c1048899100a 0x2a2c132425b9412 0x82409687330302 0x2824177894302e2))) (q (q (w 0x27dc503824d00de 0x2cb412585d11422 0xc0b2c1650226 0x27e04f80e48497) (w 0x1aba072c16301dd 0x6426880e50366 0x43c1e1845f0fae 0x2b9c25483eb083e)) (q (w 0x532077c1110112 0x3a120b1c0890572 0xfac2a9821b093e 0x290c07781630276) (w 0x96c18341638496 0xae409083ad0076 0xccc28a8419117e 0x170c24f83b70a86)))) (q (q (q (w 0x3a141e58cb702f6 0x19e41b787e68077 0x18d410483dd0ebe 0xf341f481211412) (w 0x362c2a985bd0e46 0xdbc0fa8c8282f7 0x229440283110302 0x14342f782091ad2)) (q (w 0x281c4238a09079a 0x2842ac8605007a 0x1f5c08780810786 0x12a40bd81210276) (w 0x22843f48a06807b 0xca20d9c2090143 0x104c00c80e50f76 0xfa41b7814504b2))) (q (q (w 0x7d628483eb021e 0x28240fa82cf0005 0x150c0a241f587d2 0xf40fa851109a2) (w 0x6cc40083eb021e 0x43e1f48a09079a 0xaca04ec5430139 0x64542809d1c22)) (q (w 0x32742a184190786 0x1b941db85130a2a 0xec254803d021e 0x92c521816302f6) (w 0x4547088214813b 0xedc2898515193a 0x84a01ec0ef007a 0x3bc01e83eb07d2))))) (q (q (q (q (w 0xf2c24f821a807b 0x1d8a01dc03b1d0a 0xfa411082a90d16 0x362c2de87230a16) (w 0x27401e803b099e 0x65201dc24b1486 0x1fc0a6403d80de 0xc440508800813b)) (q (w 0x1d841b7809d0412 0xf3409087d71412 0x1d1c73f86891d22 0x27dc08984c90b86) (w 0xf4742409d93ce 0x1d2a01ec9f7013a 0x10bc08d87d700de 0xf408984c90866))) (q (q (w 0x275429489e713ee 0x283a01dc03b00da 0xee01d803d80a6 0x154c1e584d31d09) (w 0xc5c27c8d6880db 0x82437a8a4f160e 0x37a4090825a813b 0x283c04a83cd07fe)) (q (w 0x1824029836713ee 0xc7c0b3409587f6 0xd1450886e114e6 0x2822050c4c90672) (w 0x27dc050809500de 0x248c1fd805306ce 0x1941b240958076 0x281c20b841d075a)))) (q (q (q (w 0x2743f840ef9412 0x18c42f782d904ca 0x28244fb8a07013b 0x248c508834500de) (w 0x1aba087c5d10076 0x19427684631a7a 0x3bc20f88d3079a 0x3a141e084a9064a)) (q (w 0x283c0878e2f02f6 0x78c0378a0900a6 0x25604a89d5140e 0x6843f88b070239) (w 0x206c16c82650ef2 0x386c1fd852d10ca 0x13dc37d862b09ae 0x2545038a090dd2))) (q (q (w 0x250c01d89230142 0x282204ac06f1c6a 0xd14503806f013a 0x2544fb85d11422) (w 0xc01e803b1246 0x25622b8504807b 0xc07e8475140d 0x279c01d89231412)) (q (w 0x64a01ec06f007a 0x22412340ef8766 0xfb40f78626821f 0x47603f8660822b) (w 0x19e43da8d59169d 0xa041c886a706de 0x91c0ff820104fa 0x282442381b50422)))))) (q (q (q (q (q (w 0x281c03781d30222 0x290c1b386eb0112 0x283c01e800313ee 0x4ec036416380a6) (w 0xdfc1c182210636 0xfac110406d80de 0x1d542de8e8515ce 0xe442ad827d0be6)) (q (w 0x1e8c108824700da 0x1bc00180890222 0x142c110406d83a6 0x9f41a58a7082f7) (w 0x2c1c60a828d07fe 0x2d0c50387f10fee 0x17cc0bd81fb03b6 0x1ba40e983910ab6))) (q (q (w 0x248c0508a090c66 0x275429489e70992 0x58c01e803b00da 0x14c507800300de) (w 0x70c54088be8143 0xdfc1c1817b03f6 0x13240e981990142 0x1b44ea852913ce)) (q (w 0xf40298a0f0076 0x37a2050c06f02c6 0x1dc3eb81939b92 0x279c26480a100fe) (w 0x1bc03689d50a52 0x14c507803d0076 0x1f6c088403b82c6 0x85a01ec6af0d56)))) (q (q (q (w 0x1dc0a540a18542 0x6ce044814a82c7 0x152c2c38e5d07c9 0x7d6469803b0fae) (w 0x7d4018816707cd 0x275429489e70076 0xf9a0fac053141e 0x132401d85db0dc2)) (q (w 0x14c507852913ce 0x84c3eb8e7e8427 0x234c25f84c903ea 0x283c4ea852913ce) (w 0x234c0a641f580a6 0x14c507852913ce 0x1faa0fac9d503ea 0xe34115827100e2))) (q (q (w 0x78c00e8a7502e2 0xb3c1b98a070412 0xec5098a0b02ba 0xd7450486330006) (w 0x14a44f384c903ea 0x84e0298a0f13aa 0x2284125c027140d 0x20045758a490faa)) (q (w 0xc0b182130ffe 0x7d41ae8a090276 0x275429489e70992 0x12b40fac053141e) (w 0x4e43ca833e8427 0x190c4a180191ae2 0x284c0538b1707d2 0x14c50780030076))))) (q (q (q (w 0x250a126c21303ea 0x74c12340d381a6 0x211c06983790bee 0xe468989e7140e) (w 0x3c040841b078a 0x283c001803b1426 0x282410981f500a6 0xedc45f4039849a)) (q (w 0x279a01cc2130072 0x96e07888d3088a 0x2a344008d1705a5 0x96c0698379059e) (w 0x78c1c6822b00ca 0x18ac0888209140e 0x283c001803b1426 0x282410981f500a6))) (w 0x269849a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,52),(2,2072663),(3,1135026966690889852),(4,1148544913606631520),(5,262469282558110257122470051844),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,9798992004),(14,4685936921013209440297),(15,8560081975006121230376),(17,20771337587460436872602564454535913501),(18,623959260964847231031814324262),(19,886472673890805450350734516265),(20,2072766),(21,67),(22,123709488275657),(23,11474343244840013709353),(24,120960574365829),(26,130869245478019521155612691),(28,8560298174728551268441),(29,140202765713497),(30,108207568655571337268224101),(32,1116980128896811128),(33,54504960150234700260387877024921362500),(34,124825391341390493196558377),(35,3457034754752242050241584981622446871776829460),(37,1029997548003702126206439948295),(38,130868802688602808906743815),(39,64987584998461984251478057),(40,139649050722388),(41,249),(43,122607224676495),(44,16980386007),(45,126457260597391),(49,17114202284),(53,74961592138863465278144584),(54,77077286110162063039660072),(55,140203236524128),(57,36573843389496613445091359),(58,16912449588),(59,9195020328),(61,110510113611816),(62,130881457461326684380110889),(63,9195003944),(65,110510113595432),(66,9731907624),(68,13490004008),(69,38387195256953956972535849),(73,1135030815384264860),(74,1139540462124245180),(75,14362288214),(76,13208337187767704928297),(78,31133566498247790196858921),(79,6383285104566225485957),(80,97317987336233),(81,140203236532425),(82,7047444451863477420164),(83,4685791280568314685722598807347231),(85,389300641935232441916208542080267184160785),(86,309521886043736398337828888605),(87,990909030037299348),(88,36573843362474464247193631),(89,124825391327876395779301407),(90,1040449725315408017),(91,4259615216634865371870020713575019373090258988),(92,123709488169119),(93,36573843389496613445025814),(94,127007486189744),(97,62871743390167550533894278),(98,91270472073256),(99,7139648369266160675184218175217696),(100,3800484180133484503060),(101,77078171598925696362324088),(102,402914927679365975791050091122586361864230),(103,9298194951023394496617),(105,8265109700314751827998),(106,130870573873286855807803428),(107,1135033558257049705),(109,110514207752337),(110,299612018352391546369770594326),(111,13208364209916567142441),(112,9408843898516745183378),(113,9408942985959314219208),(114,7748474770410060284051),(115,9335052418626105188551),(116,1135043454063018081),(117,123709488177311),(118,139650795937950),(119,37782658488106155097006109),(122,64987622063128150203727993),(124,36574064795469740637495318),(125,9408956494009484279928),(128,136347965464663),(129,77078060977002550629105812),(131,1556520),(133,614084758264845706201608011896),(134,1071986468518994096),(135,1044945626281050152),(136,15638011944),(138,8781695141206379520040),(140,1148545463832207567),(141,981901830580838533),(142,117108055777320),(143,1004420928095117408),(146,1062952877763625100),(147,968384431340560504),(149,1950106471568416799),(151,12617996333166656823303),(152,628950013518083841840219914398),(153,207261968801828),(155,1013430326977355949),(158,122060489285782),(159,1008893188419747873),(160,9408879931164873572486),(171,76775940144009390456496213),(172,1117015317967151224),(173,8322211925),(174,1396185707030372393),(175,1148555359772344495),(176,1396182409099517974),(177,10067435560),(178,631417127740660644677491097653),(179,1139532216055480416),(180,127557309030589),(183,309517048606306346713332465668),(184,486445391383273513),(185,123709756727446),(187,762601591827481013987880181787),(188,9150598493085333971064),(189,1035946125889487015),(190,140204511649982),(191,7261949422343466637973225424478281),(192,1396182408495415318),(193,886433078138501684234828963881),(194,17114202269),(196,17114300591),(197,140202833797325),(199,4464580488581630828582),(200,15385134061506068627509),(201,69521167687175055426633862),(202,1148544363515273416),(204,118211795378312),(205,126033911292098154500366356),(207,31435797993682744155455493),(208,11437512777946494132231),(209,3210116308882205958173),(210,118210990080135),(211,4575283464424888156188),(213,118211393167519),(214,292182261315732151377418469398),(215,6287809446716622969688733140688914),(216,1950114168015593513),(217,13490110504),(218,70126184003809830262341765),(219,123708548628616),(220,11879686184),(221,1697912588882845737),(224,257522661258232982506991566870),(225,95118829854760),(229,9335178535360133726415),(230,69288118900976797830923147639467089926),(231,31133566511758590756855830),(232,11879702568),(233,1450024),(234,15638257704),(235,15101313169),(236,8117526769116613157012),(239,7221379655909477970148592739524681),(242,1117010915222388856),(245,127005338427432),(246,140203236507807),(247,127004801294376),(248,1044931881714614312),(249,70126184053354924594503879),(250,1008924527453536345),(251,1040455223410761924),(252,139646433239129),(253,792724804889280552),(254,90718568095785),(255,94569074032693),(257,140202833830101),(258,13134536689678197006341),(261,169334790389813),(264,1044931881714384936),(265,1008924523091460185),(266,126455515504681),(267,95668719894569),(268,11363649242107862032389),(269,114362699792424),(270,1103485274342809757),(271,1044945627757707304),(273,110514207752232),(274,250093207781356225952919879697),(275,140203236532443),(278,17114046504),(279,9408902455212002377919),(280,15101239501),(281,107598235323379625314820132),(282,9298019304593834606645),(283,140202162249885),(284,711654512695975969),(285,1013427027569778749),(286,14295277608),(287,14429511720),(288,117107988676740),(289,15101296847),(290,6247608625408176511520951734411317),(291,1044931881580167208),(292,9408825884122061283485),(293,7261984144513478794209874466480169),(294,1040454673654087769),(295,76775054655261157344133270),(296,1697890048424689700),(297,37480611392548597035008028),(298,17114603727),(300,110511455912069),(301,4543628697853382112297197205102633),(302,299612018352391546369770594335),(303,8117526774061730963588),(304,12483674284),(306,1387164214594281513),(308,1049461872908828761),(309,13134550210372348387373),(311,4686017987457648877599),(314,1098995421161267333),(315,108209781791927237704228868),(316,9408956492908697215096),(323,1067474069576982676),(326,13134550211474074664996),(329,13909313462567795408937),(330,1396180759026720783),(331,4464612022576860274735),(333,139104865665144),(334,31133566426180850310094889),(335,123709353918621),(339,113950667338012690381062185),(340,126456656355462),(343,1148557008100360405),(347,1135023664799686749),(349,1302685),(351,614056647307931804673042096159),(352,1387177410411536413),(356,762603103169222970812085280774),(359,1396172513494868009),(366,1787976885251268612),(370,140204712763444),(371,140202833797327),(374,1044958822098591880),(375,17114456223),(380,1135037963551768741),(383,117112150016204),(388,59489605733910268203474826212166672452),(390,5030587289350263811487800436637816),(391,1022571721747150195846537592895),(397,127557107785901),(400,9371981927318366920809),(403,1071983719337238694),(411,9408686252190030200986),(415,119860794826885),(420,255046177048816334215395442708),(423,1753174),(424,9408956492909435781240),(425,464186357022780509478368703711128664293396),(426,930968692939049412469025316893),(427,2072735),(430,127008023134343),(435,1117015866312695895),(437,13134545706772720951337),(438,9298010295745312423989),(446,12819202207),(447,17114325164),(451,9408979024645091754056),(452,1135011021624147996),(453,1013428127484412063),(454,10957937993567776972841),(464,2072801),(465,16979984551),(477,9408807868623234506885),(479,11363757328498919055401),(484,112163609419908),(487,70125630592473818289201284),(490,1148544913673674942),(492,71633319388158909175210025),(493,1135025313731870844),(494,140203706245335),(495,127007486189734),(497,93699942342837437773439038),(499,139654889996409),(504,16980222109),(508,11474338740140002156585),(510,30528623955072463600427028),(514,9150598488138068492316),(516,113944653095951862753304596),(521,8597218684474540343433),(522,108210298305266003730644999),(529,1040449725718405255),(530,9371648620261259255829),(532,12617875615),(533,1116979577060253719),(534,15053020595190753755202),(538,14647097636781151133702),(541,11812462749),(544,70126220901799928511668391),(546,38387195256953955630260244),(547,28413003779759009400406038),(548,1044962121573064870),(549,540424893010434364458247192645979915853830),(553,1207024624592855044),(557,138552828133500),(560,623995532539951397781544075397),(564,4464580488581026709524),(565,6937198167393267421107041015103510),(570,3800484189479333339156),(571,126034243374027727887212564),(580,16980385913),(581,1126004373065187482),(582,262463237744544753136515039236),(585,2515288687473849214646176400449542),(589,2048751177535551570127936144351252),(590,8560302679977648242821),(593,15975416329177034686484),(601,12685000861),(604,1135037963552030924),(605,37783433354946639397535773),(609,217903139613488559253786796037),(610,1540282755513507859),(611,1540255),(614,1139547060267827320),(618,108203214755541699262930991),(622,1144000075648671772),(627,71947000865244915840830622284027936772),(630,120960574849172),(633,15101288649),(634,940906369503238031822543355964),(638,26599578134325972280090631),(639,12617996333166656798742),(642,139104060407996),(645,118211594215559),(654,1144040757646008425),(663,812120101421584147895967621137),(666,4058747622506614882345),(669,1040449725517078678),(672,70126220901794977823129734),(673,116011966808201),(678,2555893127110266522464332565356585),(681,140202431144086),(682,1144050652847808599),(683,16980345005),(684,1040449725382860933),(685,17114833085),(689,126458199482487),(692,16980091054),(694,15101288656),(695,9371959417022582866041),(699,1032472521535549691716440498212),(704,68010121097625910757654649),(705,1396163717200519199),(708,8486515701484524347494),(711,999917327528222874),(715,1008872844031688777),(719,1098995421161259156),(720,1144024264904482888),(721,1062963875161890992),(722,139652339015799),(724,128108607766600),(726,990889235472162964),(736,140204712845519),(742,16980295801),(744,139103255052384),(751,12544200349672429223955),(760,118211393142943),(761,1135011021691519029),(763,31435871794169838479777833),(764,309517049491786097645614063637),(766,1116958685332578345),(769,1693419987257720873),(770,8043685748527271575685),(773,1387155418501259293),(778,9150287688079015387221),(779,19608344260406572436133050232445648910),(780,14429708424),(781,123709353992393),(782,15101313229),(785,71939646596772011642847398),(786,9408911461309530554439),(805,37782178881774034973245469),(810,117111881113734),(811,140204712501300),(812,123703179010133),(815,17114300561),(821,123709756711071),(829,1008872844031688745),(830,139104999931956),(831,1648378493358686254),(832,1648386740299874350),(838,123709756727509),(839,20771378191899166632398626289141383188),(840,1860034479021006879),(846,1044952225297277064),(847,123709488152735),(852,7859236323287660470420),(857,94003132600586561961402397),(860,74957828498589549160898589),(862,9408852897470803288169),(873,954848892909838389),(897,140202833682591),(898,13490184327),(900,169328817643540),(902,1143983582705688617),(905,103366958029716727928602697),(908,990895282651799685),(917,17114710193),(920,1032473428561973812063675949092),(927,31133086873886977241194518),(929,5131749246880417983070683349295145),(933,8486470663288422318228),(937,73752518736290700198477972),(938,17114579116),(950,11437512807084357656598),(952,3099179116718851145732),(954,1769950938648330244),(955,1787965337157812228),(956,11474338740137854574621),(957,124824616379946375282081811),(958,1823994134176776196),(959,1842008532686258180),(960,9924825742699498405954),(961,1032474637598514425730978979908),(962,3514653),(963,3547445),(970,120410952949910),(977,1148545462221480112),(982,1866130252360779871084523250941964),(983,139104663568468),(984,3547421),(985,3383583),(989,1523889),(995,17114652849),(998,93701123002020393180897321),(1002,3481897),(1003,1008924524165496928),(1004,3547433),(1007,1783483730447679532),(1008,123709488210079),(1009,1819512527466643500),(1010,140202632011933),(1012,13208413748962578186278),(1013,3910970979345934680080),(1022,94003280192553552294879273),(1026,3547447),(1027,140200350310545),(1033,1837536825003573292),(1046,8486204891529061244949),(1048,139102651064477),(1051,3481929),(1052,3514697),(1054,139102919499976),(1055,14610298737421724516418),(1058,9408974512256821100716),(1059,1035951067718557792),(1061,126457259958377),(1063,3514711),(1064,124809201172684),(1068,139103456428220),(1070,117658348609669),(1080,1139544860908830877),(1082,4464598511229095051300),(1087,3514721),(1096,9335169515514951745656),(1104,3481959),(1107,108202661339683947062591529),(1134,3416445),(1135,126034354072493372836585513),(1136,12617900199),(1138,3383679),(1139,127008694149255),(1180,122060489285767),(1198,15237433991633412866070),(1199,140203236368585),(1202,126451958226985),(1210,1117012568181407864),(1244,963886881912594521),(1251,1116972980930379896),(1255,1144024264971591785),(1292,11363649245956354228265),(1310,954873080286290009),(1316,3416421),(1317,3383639),(1318,103669226351082535891025928),(1319,3383607),(1320,3456788386828941772213592664506104151971774468),(1322,140203706269907),(1323,954873080286355540),(1328,1396163717401845791),(1336,108203214782563847118823494),(1337,1148557009576755388),(1338,4685936921012739637289),(1341,1148505326489878670),(1346,64987179143083960426365063),(1349,2548021),(1350,4464391318154217029652),(1353,3416405),(1358,1693419987123503145),(1365,113944653095951862283403284),(1366,15101296841),(1370,139104060145843),(1374,140203773083820),(1380,968384434159108228),(1383,17114202271),(1384,117108525678728),(1392,139654620700759),(1397,3416373),(1398,139102986592444),(1399,139101979771037),(1405,3514709),(1407,139102985756733),(1409,140202833797321),(1411,3383655),(1418,1144019321397502110),(1419,127008023060627),(1424,703187724824897537175839735820),(1428,16979984541),(1430,959379434061930644),(1433,10537205893),(1437,140204713033950),(1441,169328817643556),(1446,1139531116677685405),(1448,89464348029142593159110694),(1449,102762273731957281459183645),(1452,8781695134059420057773),(1461,8744801642614070255814),(1465,886458764233279465124794974246),(1471,140204713033918),(1473,89464237222577360865640456),(1475,13872496543861586862121),(1477,13490167941),(1479,9408852905719624155286),(1483,136354877857879),(1490,1098996520874180756),(1493,130857454641328),(1505,2150128559605231334346751075393563),(1513,292182262422707962826025254932),(1519,1134993975838171159),(1535,122060220833990),(1536,15101255887),(1537,123709018448029),(1538,15101173917),(1539,123709958086813),(1540,123709756727453),(1544,139103322054813),(1546,3481957),(1555,1035937873579024425),(1556,1540269),(1559,1135023662853726292),(1560,1135017065582633065),(1561,1135017065783959624),(1562,206716307046488),(1565,9408911461310067622054),(1566,99139185693987379016704008),(1567,140204511650014),(1577,1148556455256752158),(1583,17114202287),(1585,28412966877258715729666079),(1586,139653010104420),(1587,860283745827127432),(1592,102763306749625409194074141),(1602,123709353959581),(1605,1135017065582338117),(1609,1144050653183541345),(1612,140204712902846),(1616,114358941221000),(1619,299617156656127344561180975112),(1620,12544222869320035377220),(1626,140204712845471),(1627,1148536116574019785),(1630,140200350449823),(1635,1148557009576632508),(1636,1148557009576493229),(1638,37480722203628425615786028),(1640,107598382910851807147368453),(1641,1040453574143393993),(1651,108203214755541699464142895),(1656,9298163434072474353694),(1659,1148545463832150192),(1665,140203236507838),(1667,1148548761964232863),(1668,8781695141208057897161),(1670,1148544913740849353),(1675,10920940888539839766533),(1677,1040449725718405270),(1680,1148545463832068262),(1683,623995532539951397781544075412),(1689,77078171553884201188122744),(1691,9335169515514481582200),(1700,1040453574143418569),(1701,1040449725382860936),(1702,1117012568382709880),(1708,2941239),(1714,140200484135007),(1715,999917328870326343),(1716,13208337187768711561257),(1721,8560244127685135638726),(1725,140204712829133),(1727,299612018352391546368361283606),(1732,9150566960191495512184),(1733,140202431144134),(1735,1148544913740734662),(1737,102763306808175503287689289),(1758,123709957972125),(1780,118211795796118),(1786,124523196739434889154707464),(1787,16644751479),(1788,1062977070509400240),(1789,102762421346446116274118676),(1790,15101313225),(1795,1098999269653364869),(1800,17114808495),(1802,1135030259923492960),(1805,1117020816129196073),(1808,110510986133639),(1809,15089819494550180372486),(1815,1148536116775346377),(1818,140202162692255),(1822,1116979029250982008),(1825,1040455223679312073),(1828,140202833731774),(1834,140204712976574),(1837,139104060407965),(1839,123709488226505),(1848,9298059812248247607377),(1855,118211594543254),(1856,247607956756593339174915981316),(1857,302093036513242585241462652948),(1858,1008926177124515936),(1860,1098995421161300116),(1864,1148544913002610895),(1868,11363649242107862130708),(1871,139653412757623),(1874,1148544912062988454),(1879,120960574890117),(1880,14295416979),(1881,1071984270166999175),(1901,119688342168844044039979074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa2017c02f059d 0x84410083131ab2 0x18b42f7802f03a6 0x1b9c503800305b2) (w 0x14c507803b1426 0xe41e6824d1412 0x17bc503426d84d2 0x9b40448635005e)) (q (w 0x7d40298a0f0006 0xe41e6824d1412 0x194069403984d2 0x78c1c6825b0456) (w 0x6cc31a8209140e 0xe41bc89430272 0x7d4109824d1412 0x283c001803b1426))) (q (q (w 0x17441f3403980a6 0xec0298a0f0072 0xee26481928073 0x283c27b85d11c29) (w 0x1bc50940d380a6 0x11bc280419381a6 0x1f6412541b38a06 0x231c52488d10f0e)) (q (w 0xc30188c5160e 0x283c0c98a090072 0x359427f41f580a6 0x1bac18a836f061e) (w 0x201416c80d31426 0x30d44628a4b11a2 0xc01c8053141e 0x84e0c98a0907a6)))) (q (q (q (w 0x4b44a181d3159d 0x211c50742138426 0x942125c19300a6 0xb6461a834503b6) (w 0x74c0888923048e 0x92c00089e702ca 0x284401c89d50112 0x14c50784f70ba2)) (q (w 0x7d400180d31426 0x34c1098a128003 0x2824000863303ea 0x60298a0f0326) (w 0x2650980091411 0x27da069c06f108d 0x47c09841658002 0x15a46b98d490dc2))) (q (q (w 0xfa405e868707ce 0x404b884700de 0x18ac357845f0d5a 0xfa410f400183a6) (w 0x41f385d1108e 0x6069862b0cf6 0x281c1228a8b02c1 0x14fc4a1867d06f2)) (q (w 0x14ec6698121023e 0x1744267871f1426 0xf9c24f84a91d0a 0x60698001108e) (w 0x6000859713a9 0x29ca069c4790b45 0x47e37085c102ce 0x250a098c1d31651))))) (q (q (q (q (w 0xfbc4ea85f1014e 0x15442ba8e850e62 0x174441889e70072 0x190c1228b6a814f) (w 0x181c1d989d507d2 0x282405385050cca 0x279c098802703c6 0x1f642e8883115de)) (q (w 0x231c52488d10f0e 0x30d450388c5160e 0x9e00180390002 0x2d4411580670fd5) (w 0xcec16480f3091a 0x78c74c80d50682 0x1e1c10c87d904ca 0x74c1cc406785b2))) (q (q (w 0x9c4918067014f 0x1b9c61a88d1140e 0x401c8a0b1366 0xd449140278006) (w 0x1dd409881230982 0x1f64583841504ee 0x67c46888c5100a 0x279c2f782d9186a)) (q (w 0x47c4788943140e 0x284c004876f196a 0x401c89b3004e 0x2600185d10e4e) (w 0x34c0e5847b17fd 0x13bc39e873b02ce 0x3c44f384c90dc2 0x23443c387090c16)))) (q (q (q (w 0xc2e88039186a 0xb0c1b189230672 0x2600080090ad2 0x1db403f82010189) (w 0xb6409087d7062e 0x8fc01d40278006 0x12cc132803580da 0x3a243638e11140e)) (q (w 0x13242a98e7f1d0a 0x1b6001833900de 0x31616781a10015 0x248c25982c318bd) (w 0x9c03689e701fa 0x1c2417880f103b6 0x30d446888050f0e 0x2824374803905b2))) (q (q (w 0x9e001833900de 0x2c0f08d1708d1 0xb6410482cf077e 0x23443c387d9100a) (w 0x1b60918129186a 0x282c11b8943045a 0x13dc0378a090072 0x250c036803481a7)) (q (w 0x248c16089e71c6a 0x2824505812101a6 0x23443c384f700de 0xe4201ac039186a) (w 0x5843b6836f03a6 0x30d44688805006a 0x1bc50486e90072 0x59450880270006)))))) (q (q (q (q (q (w 0x6000800907ce 0x126a004c4090c05 0x2aac38086b70d6a 0x78c31d80fd0abe) (w 0x69c0dd40278a4e 0xc7449388750c06 0x4941bf82611caa 0xd649281fd03c6)) (q (w 0x32a40f383091999 0x1cc43c18b071072 0x231c46288cf1526 0x1ba461a83b30bde) (w 0x18ac0888927123a 0x74c35586af0d06 0x38444928919006a 0xb941f884430e3a))) (q (q (w 0x141423284570aa2 0x3e201ac5270cde 0x20140f082eb018a 0x180c1a088d11556) (w 0x251450a86e90012 0xd407e8027142e 0x19e42a880d90a4e 0xdfc72a896516fe)) (q (w 0x119417281fd024a 0x13c00c866f0a0a 0x119405381fd024a 0x35ec33782e50a0a) (w 0x154a004ccb50ab6 0x640048017026a 0x70c12340098b82 0x2594041875503a6)))) (q (q (q (w 0x293c4628c350c56 0x48464c836f02c2 0xf0c0408604806b 0x16f428680110073) (w 0x122a01ac5c1006a 0x156c1f88ab501c2 0x443378c990e3a 0xc541b78c990b7a)) (q (w 0x212c38088d1100a 0x1bb400785c1006a 0x28f2007c12105b2 0x14340088d7b0072) (w 0xf201ac5c10b7a 0x27a419f87550596 0x35ec3378a3d13d6 0xe629385c10022))) (q (q (w 0x39c4f58a7113d1 0xe40ca8d8b079a 0x19e40b088011142 0x1bb464c8b3b06de) (w 0x3c37f80350a4e 0x3e00280970242 0xd60888083083d 0x331a01cc55b014d)) (q (w 0x144400886cb0ab6 0x247a01ec5c1027a 0x27b44f483f100ce 0x2c1c4628c350a4e) (w 0x249a027c6ed114a 0x27ac50a83f1004e 0x2dfc33c804f01be 0x107c4b283cd045e))))) (q (q (q (q (w 0xcfc1e180350c0a 0x443378d7b0102 0xff201ac5c10b7a 0x276450a83f1105a) (w 0x48c005404f93d6 0x3e4114804903ba 0x1abc33c82b501be 0x231458387d90d4a)) (q (w 0x234440282cf0412 0x252024c6ed0e02 0x285c4a280490ab6 0x1bec70d804f04ee) (w 0x23443ec866f1af6 0x212c38088c5160e 0xd451e80390dda 0x16f42e380111af6))) (q (q (w 0x6c2e0800f007a 0x1dac00280970012 0x3e01580010ed2 0xb9400885bd0ea9) (w 0x242e0800f0cae 0x1da43b58005012e 0x434282400f8002 0x44337855b0f8e)) (q (w 0x24007868307ba 0x1404b85c10ed2 0xcda004c0010ed6 0xfc455a816d1852) (w 0x384465a84330cde 0x24e2007c55b0e3a 0x170400780150b7a 0x1404b80090026)))) (q (q (q (w 0x234403e88c4800b 0x83426a86168013 0x1f7c14a829719ce 0x2c1c2ef833b0eee) (w 0x79c4028a930336 0x67c46888c7118a 0x1ba416c8c3508d2 0x2a12007c0fd0bde)) (q (w 0x5200dc21500f2 0xd6341895f07ba 0x1ba42938071194d 0x6a01eca270c6a) (w 0x30401e89e10276 0x1cac16a8689121a 0xad40e982c30f8e 0x135c22d8237030a))) (q (q (w 0x6e00280010ed6 0x289c50e83d90d55 0x2eac01a84a90222 0x3a0201ec3dd002a) (w 0x13942ef8341076a 0x11a44638a930336 0x1d407e800f186a 0x28bc4e48a27019e)) (q (w 0x24bc15b8527007e 0x188a024c4d713c2 0x7540f783dd0892 0x116c0e980490d06) (w 0x9c03a404989ae 0x24bc024804f943a 0x27240078a1c8093 0x1d406b803f145e))))))) (q (q (q (q (q (q (w 0x4443d18035144e 0x24bc024804f03a6 0x149c22d801b056e 0x4002876b09ae) (w 0xd3c16e88b2801f 0xa5c238803d0d02 0x940c087e90cf2 0x2c1c10c82110402)) (q (w 0x234446288050f0e 0x1ec4e482d9186a 0x18b40e981110f46 0x8fc04b401b943a) (w 0x61449740258a42 0x45200dc1d30036 0x1d201ac1110d06 0x6e01a8a270036))) (q (q (w 0xd3c1e9859b00e5 0x6c4f08633047e 0x1da401281d318a6 0x15400f401b8ed6) (w 0x21143538d210502 0x289c34181d503de 0x6e3b581d30036 0x16f41a7852104b9)) (q (w 0x164423d894f10a2 0x1d7461f836f070a 0x33dc7598bab0d9e 0x7e50e87c70d06) (w 0x961b78bdf01b9 0x30ec5ef82011afd 0x340c39185cb0902 0xd3c2cd80250eba)))) (q (q (q (w 0x27842958a1d0d06 0xd60ce801f0c86 0x13aa01ec4c90a15 0x19cc355845708aa) (w 0xdfc61f85c310a2 0x18a461d86cf0d92 0x13241f983dd007a 0xd63e38683006a)) (q (w 0xc65e833904c9 0x2a744688787007b 0x27842958035129e 0x1f1c50e801f0c86) (w 0x2403a401f93e6 0x287401aca2f153a 0x14ac301403f8a42 0x144c564800913c2))) (q (q (w 0x4c51780030276 0x1264f984c9001a 0x1241a785210069 0x6c00f8a27143a) (w 0x4002876b001e 0x32f42c88024801f 0x1c8c142875d187e 0x287400388450d4e)) (q (w 0x1a0c05e895f0c86 0x941ca401b8f8e 0x28644a783390b36 0xc29082d9007a) (w 0x2e1c50e88d10f0e 0x289c3e3801b13c2 0xd3c29086eb007e 0x6e000876b000a))))) (q (q (q (q (w 0x1a0c4af83dd000d 0xc0048602803f 0x38bc50e801f144e 0x964f98a2f13c2) (w 0xec40281210ed9 0xfec0018b8711a2 0x7b201aca270dd2 0x287201ec94f19e2)) (q (w 0x3a4408d892f00ce 0xc61a83db11a2 0x18fc2648a2f1392 0x3c4354403f8dda) (w 0x99474c892f0672 0x1e1c0038a1d00ce 0x30d416c88d11cfe 0x132451789c90006))) (q (q (w 0x1a0c1ee803f0dda 0x941fd863f006a 0x1f64066402593e6 0xbc452837106ea) (w 0x1c1e684431ad2 0x8242f785530a26 0x1de4497402f82e2 0x4841ed81810776)) (q (w 0x38bc2648209005e 0x7c5138e35129e 0xc4f08e2f143a 0x6c012852b0dfe) (w 0x4002876b13e6 0x684249401b801e 0xff430388df04d6 0x322c4028a4903c6)))) (q (q (q (w 0x2e1c46888c7143a 0x1c4f084430c7e 0x340c36785c31a1a 0xb6437689c90eba) (w 0x135c22d868307ba 0x181c2288812804b 0x81c52485770efe 0x63c46380ff01ee)) (q (w 0x27840f18a9d07fa 0xc9c50e8c8b1862 0xdfc1c18263042e 0x1a0c01e802506de) (w 0x135c22d80031392 0x180c0048a1c804b 0x28bc0018025144e 0x1dac3b4801b0a4e))) (q (q (w 0x6e0078001000a 0x29a012c5f30311 0xf6c01d402f8036 0x20e420583d3012e) (w 0x2147388c35119e 0x14ac513806500fe 0x7ea01ac76b13c2 0x75408880350442)) (q (w 0x74c0c280250c56 0x1a0c06b8034807b 0xf412386a70112 0x18c0e9876b050a) (w 0x4cc61a403583a6 0xfe1bf8106807b 0x6c001803504fa 0x4002802f001e)))))) (q (q (q (q (q (w 0x7c1108210805f 0x74c08880890f46 0x2a4c6fd8a1c803f 0x149c0678c35118e) (w 0x7c4f0892f01fa 0x7e0e98185004a 0x2d6400385c30281 0x1a0c0ea8bab07ba)) (q (w 0x116c15b803f003e 0x614012802f13e6 0x3c00d81d30006 0x16000876b000a) (w 0x43a003c3610731 0x63c54689cf03b6 0x7c403f81fe801f 0x3e00782010422))) (q (q (w 0x231c19389cf0e01 0x15a40cd868703d6 0x3c1b783910672 0x24c40fc84250abe) (w 0xc37681d50262 0x7c2007c1d3000e 0x7540e980510746 0x37ec50f400f801e)) (q (w 0x278c61a88c71526 0x11a200dc1f90642 0x22412381db0a3a 0x10942af801b0222) (w 0x24c40e9800303f2 0x9d407a401b8262 0x60200fc4c90112 0x64100811d0242)))) (q (q (q (w 0x2e92017c19903f6 0x243c0848497187a 0x19403f80850032 0x233c4028839005e) (w 0xc844f18c3511a2 0x27d4370823f003e 0x74c007801b00a2 0x2342007c00303f2)) (q (w 0x6e31d8a9d00ce 0x27d44188931143e 0xc3768a33139a 0x78c1198742803f) (w 0x6945c58018805f 0x3c401789e3162e 0x2474c89311452 0x1e1c5248c65004e))) (q (q (w 0x28cc61a88d1118e 0x7c00182d90dda 0x7e41f385cd001e 0x1c340008769000a) (w 0x141f385cd001e 0x2dca000c0010ed2 0x2c1c46888050412 0x5c00c4005918a)) (q (w 0x2004c011002a 0xf8c002400f8912 0x234440283790526 0x843c08452800b) (w 0x460c3818d02aa 0x5617381950011 0x5e000818b0002 0x26e432c80b1127d))))) (q (q (q (q (w 0x5200fc001012e 0x1af400f80158316 0x41c1b7837f070a 0x16ec49f40218002) (w 0xf4c39f82a7025a 0x196438082d913a2 0x25c2b185891372 0x40108c27002e)) (q (w 0x1a2470d86ac802f 0x5c00140218942 0x9e12a8008802f 0x8c4196836d026e) (w 0xc0c28399072e 0x3c000802f83a6 0x80c0044035802e 0x5c724803f8462))) (q (q (w 0x8401f40498002 0x1bec024837f0596 0x5e01a80170002 0x33dc5d584a10011) (w 0x1a0c11381d503a6 0x3344262816e8043 0x11a45248a4b12ba 0x2314332812d007a)) (q (w 0x27b449f81e3118e 0x295c4f487010d56 0x37dc3dd84ab0cb2 0x2404b845b1372) (w 0x341c2c885b30e4a 0x1bec681817d07aa 0x5c0108683044e 0x2e3a01ac00f0002)))) (q (q (q (w 0x29540a0862900ba 0x16cc61f86cf0d06 0x12ac33986aa8093 0x1241f78009009f) (w 0xe0c35e82cb003e 0xd41b7837f070a 0x5c3418001044e 0x8c4004401f8006)) (q (w 0x12611383d5006b 0x400b8227004d 0x1241bf82cb009e 0x400b8683003e) (w 0x289c002894e802f 0x8c4a840059476 0x1d9451989f51262 0x1c04015800f000a))) (q (q (w 0x142d0801f9d3e 0x3a7c4258701001e 0x116a002c58f002e 0x3c000856f0eca) (w 0x3c61789f48047 0x3c61989e2804f 0x15140024049802e 0x179430e8009180e)) (q (w 0x14a401180011802 0x74c0248017004e 0xde41674005872e 0x13e51d8a27129e) (w 0x28a44a8806d0ed9 0x201402787651466 0x16d40838b8711a2 0x3a7c0078001000a)))))))) (q (q (q (q (q (q (q (w 0x14a401184f71096 0x160248017004e 0x240768c0706d9 0x300430e80b9065a) (w 0x8c00780010732 0x1402ac1d3002e 0x4e402d81bc80c7 0x301c2a2801f0d3e)) (q (w 0x30042f2861d0012 0x9c29480231096 0x40318049002e 0xcb42bf836c803f) (w 0x3c0e983990bd6 0x12ac00285b501da 0x7c2d885ab0012 0x16e00080170046))) (q (q (w 0x201402787650f99 0x16d402d8b8711a2 0x14a4002836f003e 0x3c0008023004e) (w 0x1600b8e9f0092 0x7e2d885ab0069 0x1794250856b0011 0x51a02dc5e90462)) (q (w 0x234409087870416 0x2031cc350176 0x5fa032c00500b6 0x28ec51382cf0e9e) (w 0xf4c04c871280cf 0x2c1c03387651452 0x234446288051496 0x5c0078523186a)))) (q (q (q (w 0x25a033c84b0092 0x40838067003e 0x1b60328591000a 0x74c1cc833900c5) (w 0x7c04b852300ce 0x1942c8806d06de 0x212c0248001000a 0x1a3401a40058006)) (q (w 0x16ac02a401f9802 0xe5c0b484ab0012 0x40ea81d30732 0xd600b8023000a) (w 0xce4161860b0711 0x23443c38393072e 0x1240138529170e 0x300401a8a3b0dce))) (q (q (w 0x5c000800f0046 0x24bc07e804680ab 0x1f842f5894f0afe 0x4840b980090956) (w 0xac02a836f02c2 0x23443c38805145e 0x8c6008035170e 0x12401385290002)) (q (w 0x5c0078a3b0dce 0xdbc6188062808f 0x74c1cc83970672 0x148c02d8591001e) (w 0x124000801f012e 0x19ac2dc800880ab 0x18c137894e80c7 0x25c29180550c7e))))) (q (q (q (q (w 0x11c02d801f0462 0x5c024800f1476 0x301400440478002 0xd5202acc011812) (w 0xd142b3819b118e 0x18fc02a8931084a 0x9c6008529006a 0x400b80490046)) (q (w 0xe5a01ac0470eca 0x74c1cc81f1162a 0x16c118806303aa 0xb2411d893080cb) (w 0x13141ba81af007a 0x28cc0588583025e 0x23443c388050c7e 0x148c5c388c51496))) (q (q (w 0x1694031895100ca 0x8c40288591012e 0xd426b805b003e 0x401580470eca) (w 0xc0028049002e 0x4440f9821a800b 0x2c0c2588dfd0146 0x27a200bc001000a)) (q (w 0x15fc0c084050ef2 0x24fc2c08209025a 0x1c0c27985b70b12 0x1bec5568dfd0146) (w 0x1458180970cb2 0xfa00bc001002e 0x401acdfd0b6e 0x2200bc017000a)))) (q (q (q (w 0x397c2b685eb08c6 0x15b42438008807b 0xf4011861b1bfa 0x4440e986ad1bf2) (w 0xf600280010962 0xfe02787fd144d 0x109450f84751451 0x11740fb803f0eca)) (q (w 0x15b42f580090afe 0x8c01380eb1cbe 0x14000800f0962 0x2872011c017007a) (w 0x24bc0278a270ef2 0xd1404e801a804f 0x13745198a1f1452 0x12e432180270eca))) (q (q (w 0x15b40318009090e 0x186c6fe8c85012e 0x1bb401e8023005a 0x400b84b10056) (w 0x60018005001e 0x1603b807f0031 0x3e13d8281048d 0x44404482ed036d)) (q (w 0xf7408c8008802f 0x1a0c0ea8bab0d06 0x112c41f401b83a6 0xb641df40238b2a) (w 0xae08b8018804f 0x117c363815f0965 0x44c2768e8903b2 0xf62c28113015e)))))) (q (q (q (q (q (w 0xfe08880890d39 0xd42023c1e30e61 0x62024c2af1af6 0x13e264810906ba) (w 0x9240858b2d12e9 0x1462648d33196e 0x21c2031c1b11131 0x72032c55706fa)) (q (w 0x192033c17115fe 0x1962ab8363043a 0x155c1f883510ea9 0x381c11f824080db) (w 0x27c43d784c909de 0x1544098861500df 0xeb40648a2480e7 0x381c27580f1009e))) (q (q (w 0x27c43d784c909de 0x15246b340758aa2 0x14442a4897480ef 0x72448540799cfe) (w 0x4840f281ad0e32 0x38f40cb814f00f2 0x1bcc5128aed06ba 0xde42ce82d902e2)) (q (w 0x1943328a39129a 0xd8c1f88e5b00da 0x286c03a855f125a 0x283c2a88a3700e6) (w 0x51c09a800480cb 0x1cdc0314073829a 0x346a031c17106d6 0x324a03aceaf03ca)))) (q (q (q (w 0x1d40ec84b31c22 0x286c0398063144a 0x13bc27686c7075a 0x27c449684c90226) (w 0x283c032855d0ac2 0x7c4f840638aa2 0x18c02c8a370ace 0x19402a892c80cb)) (q (w 0x342031c05300c6 0xd4402b84af0136 0x16142b9800880af 0x9242c2800880cb) (w 0x122028c0511c5e 0x13a024c5c11122 0x792027c7531c0e 0x132401d819508c2))) (q (q (w 0x66413a801880e7 0x27c43d784c9047e 0xb6474c40198112 0x1ae2e1806a80eb) (w 0x1bc44886550b3d 0x1ebc4f884c9047e 0x25341bc86b880f3 0x2894496807906ae)) (q (w 0x2da03cca0f01d2 0x54c227808f0d76 0x6342728b5302aa 0x1ec454988e5030e) (w 0x1774441887b10f2 0x71c29280fd092e 0xdc052407b8b3a 0xe640a181fb0ad2))))) (q (q (q (q (w 0x74c04283a30052 0x15a40198c66806f 0xa41cc81e503f6 0x74c04280370746) (w 0x48c1da8a508053 0xbd42728dfb041e 0x1e1c5498313062a 0xcec441887b100a)) (q (w 0x125c03d85dd0682 0x16741bc80291216 0x18c1ab894d038e 0x1bdc16c89c51456) (w 0x283c292892d01fa 0x286a019ca0f01d2 0x1e401980378116 0xa32019ca2513be))) (q (q (w 0x305443f8a71018e 0x1fc43fb87f9160e 0x1aac33c8b430c5e 0x76c24b845708c6) (w 0xf1c0fd890b09da 0xd44002811700ae 0x38c09a81e50b22 0x1cc01d8a1b0442)) (q (w 0x18c0e9823f004a 0xd1451286f713be 0x25340e38049146e 0x283c0198a391c6a) (w 0x4846f4403b925a 0xa743bc83cd0eda 0x28dc1a2803b1436 0x1bdc4ef892d0092)))) (q (q (q (w 0xee0198a39144a 0x4a41eb80690099 0x443bf80a9041a 0x5540a8842d1786) (w 0x20dc33381870612 0x214c34787b1160e 0x7a40f38857109a 0x17bc6fd83b30c5e)) (q (w 0x28dc1a28a1b0692 0x2b3c4a681c70072 0x2714515806303a6 0x24b407e8a250dee) (w 0x11d450d40118a4a 0x27c407e80110073 0x28940198a390076 0x4650789df125a))) (q (q (w 0xfbc356815917fd 0x27c403788910d0a 0x21ea019c1d503a6 0x14942ee8a1b08ee) (w 0x167424b803301fa 0xa44a6890b027e 0x283c496806306ae 0x28e4074801b1472)) (q (w 0x13a019ca0f0036 0x237a01dc4c91122 0xc543ff8aeb02ee 0xeb40e38379035a) (w 0x4845d28591129a 0x39fc32a8bff0be2 0x286c379803b07de 0x20f41ae8a390bfa))))))) (q (q (q (q (q (q (w 0x27c43d784c90092 0xee16c89df125a 0x3f429283fd1435 0xee4ef892d0076) (w 0x136047808d0919 0xdfa027c0711706 0xe5c1cc86ab050a 0x54c027890b095e)) (q (w 0x28ac590818702a2 0x1e143fb87d5138a 0x28e41a282650ff2 0x349a027c1c70ece) (w 0x2402780f10206 0x38d474883dd129a 0x1d9c51c86830f8e 0x24b403184c91436))) (q (q (w 0x286a004ca37141e 0x244f8804f81de 0x44019803b146e 0x2650789df125a) (w 0xe2c1cc80ed0469 0x300402c81d3072e 0x1d3c0c1894c8023 0x293c58382cf06f2)) (q (w 0x4431b860b0fe2 0x27c4496834513be 0x5451c8a25003e 0x560048059146e) (w 0x54027801b0021 0x16451b801f13e2 0x264ef892d0012 0x1b4c3f1828b0441)))) (q (q (q (w 0x48c0a981490efa 0x2ac0c381210252 0x24404687b30f0a 0x1eb43f887f9011e) (w 0xaa2008c2d905ee 0xce41c881ff001a 0x135c07e890b0022 0x28dc00c8029000e)) (q (w 0x271403183790ece 0x91c0ed82111456 0x24b40e3811103a6 0x18644a68a390b3a) (w 0x3322003c0090112 0x23841bf817b0d96 0xf3a008c55b0722 0x94110800d1a66))) (q (q (w 0x22410880070022 0x1e004811103a6 0x22441bc81ab1299 0x286c3bc8067059e) (w 0x286a006c009125a 0x344f880fd088a 0x1c5128a39125a 0x28e450780e9141e)) (q (w 0xdc444e88a6801b 0x19a416781a1039a 0x1de431883450cce 0x286c4a68a3702e2) (w 0x24b426b8e350092 0x1bdc16c800907f6 0x27c407e80388023 0x24b4003800d0022))))) (q (q (q (q (w 0x1502003ca25141e 0x224123821103de 0x352a006c64303a6 0x1e5429d8d4d0a86) (w 0x271a008cb170272 0x108c26486e104ea 0x11241274015962e 0xc4c18a82010242)) (q (w 0x286c03a87f1149e 0x28dc00a89f101fa 0xb6437983790ece 0x444a68643125a) (w 0x3450783e91472 0x1102006c009000e 0x3a946c586d51a9a 0xfa400680119b1e))) (q (q (w 0x1e00480070c86 0x27c407e8039002d 0x24b40048007005a 0x15644e3400d944a) (w 0x12c40068b1711ce 0x12003c009000e 0x260a58147020a 0x4d40f280051665)) (q (w 0x4c407440058012 0x140034009800e 0x240c28a38800b 0x3a2004c00703a6) (w 0xdc4f8400d9062 0x277c5128007001a 0x34dc036400d8012 0xf4401140158b82)))) (q (q (q (w 0x102c2ee83af07ae 0x2a4c41b887f0a5e 0x18dc3ff88011006 0x660e4849700e2) (w 0x8ac01381e10015 0x177444187d90f0e 0x1db40d081a90246 0x125c0e48019059e)) (q (w 0xb64104863700e2 0xb540c2400b8dee 0x1d52005c00b1216 0xd4409a81e5013e) (w 0x44c264803d0e96 0x14940054019846e 0x5451b801913e2 0x3451c8237129a))) (q (q (w 0x271403184f70012 0x277c51280071456 0xdcc129400b941e 0x17dc00e828f04ce) (w 0x27c450d8a750c62 0x5d45158a371062 0x283c3b38005000e 0x1a006ca251472)) (q (w 0xc6c55e4019824e 0x39420987bb1756 0x6940a289c709a2 0x154c12c89750032) (w 0x1c00683fb00d6 0xfe450d40198016 0x27c400c81210eda 0x1437b800d00a2)))))) (q (q (q (q (q (w 0x1540058a25000e 0x245074005800e 0x78c112890a8013 0x2d344ba8a1b016a) (w 0x14003806307e2 0x3a4003883113e2 0x277c00382371472 0x1d5a005c009141e)) (q (w 0x10c33f84951db6 0x2bb403b400d9166 0x34dc4ba8403032e 0x48400684670922) (w 0x388c0ae8315105e 0x20cc47480f1086a 0x11c1fe804b0ffe 0x16740f1863d0766))) (q (q (w 0x286c16c86f306f2 0x544f88a390a4a 0x13dc418836307e2 0x182451589c500c6) (w 0x612006c007000a 0x143b38a390f8e 0x25340068a37000e 0x277c50780090016)) (q (w 0x3422004c00700aa 0x15d472d88590d2a 0xd8c1f88d731a9a 0x28dc32183e91062) (w 0x140038a390ece 0x42003ca0f0012 0x271a005c64307d2 0x1c72188e7093a)))) (q (q (q (w 0x2c5c1f486430016 0x10a2002c0050012 0x12003c43b0372 0x36f4186400580a6) (w 0x1414d8a368013 0x53408b80408017 0x8240e0400d8296 0x744259401185b2)) (q (w 0x2802003c43b000e 0x2b3c00ac0050aaa 0xbe4123401983a6 0x74c0ea801b8d06) (w 0xe5c141837e803b 0x125c485865f1942 0x292c43c85dd091e 0x74c00e8a2508d6))) (q (q (w 0x1754500836713be 0x75434184f4803b 0x11ac2808a250d76 0x21ec43c88dd1496) (w 0x242c6fb84970bba 0x71c00a801d010a 0x277c0e987270ac2 0x25342cd85d506ce)) (q (w 0x760028a010032 0x74496822d0aa9 0x155200ec0051402 0x74c00d401f959e) (w 0x88c274854e8037 0x174030816b0292 0xe443ac82210026 0x95c007827d0d4e))))) (q (q (q (q (w 0x1c8c00d81b503fe 0x1401f897505fe 0x1e8c04482470422 0x8b4012811103a6) (w 0x215c2518bd2801f 0x12f428c8b5301fa 0x24b42b0800f13e2 0x25342cd8015045a)) (q (w 0x44412381db003e 0x28040e9801d0112 0x3e0058727000a 0x16442cc81ed1471) (w 0x8041b786248027 0x292c4ae8a6109fe 0x286c50c87f1149e 0xb6439f8a250d06))) (q (q (w 0x6e4ef80051402 0x461e986370021 0x145008013144a 0x18dc526846a803b) (w 0x2894038849707a6 0x2b3c16a87c71216 0x277c00e81011472 0x17540028a0106ce)) (q (w 0xd9c00889de803b 0x462ea80051402 0x166c080801b1471 0x28041b3801d129a) (w 0x286a00dc5d5000a 0x19e456782b50a6a 0xe140098761144a 0x16642cd8a39129a)))) (q (q (q (w 0x4e0028a010b22 0xe144af82791a05 0x1fc41328a1a803b 0x7e0028a010166) (w 0xaec49686b30ed9 0x6c00e8a25172e 0x1450081011472 0x253400f8a248047)) (q (w 0x220a00fc0130046 0x5f42ee836f0256 0x24b411c87230ac2 0x6144ba848f096a) (w 0x1f1c4af8cf70f46 0x8c4a6801f0b52 0x280400981011472 0x4e00d83fb000a))) (q (q (w 0x2040208eb1138d 0x2892006c00d0e0a 0x286c0028a01013a 0x1fc41b78690803f) (w 0x1a9c14282650722 0x16a434187c7108a 0x344a68015003e 0x4c28c89f11436)) (q (w 0x1c9c007801b07f6 0x360028a010016 0x2534002812d1401 0x37d2007c00d0032) (w 0x1c41e98637008a 0x6fc2c88013892e 0x1f1c485832f144a 0xe1426382d50f76))))))))) (q (q (q (q (q (q (w 0x4b44a68015159e 0x28041b389df0242 0x3c00685d5000a 0x29ec38280be801f) (w 0xb543dd82c3065e 0x10ac56782ef098e 0x34090800f002a 0x2532006c0051402)) (q (w 0x3e2c8859b0fca 0x1f1c48580131449 0x1dc2009ccbd100e 0x13140978501040a) (w 0x2bac524884f00ea 0xc5463187ff1006 0x1f1c1ca8a1b06de 0x25340968011144a))) (q (q (w 0x37dc16c800f0026 0x2c1a2892d045a 0x28044ef8367002a 0x3419c85d5000a) (w 0x2f4c2fc84468023 0x229c6ac876c8027 0xbbc03285ac8033 0x194143401b997a)) (q (w 0x1f1c42286a70f46 0x6451285a90d06 0x286c00d894d025a 0x8b41fd8a010226) (w 0x286a00cc0051bee 0x28ac00e8a250a9a 0x8b43a480051402 0x253409680128037)))) (q (q (q (w 0x12f428c855d0036 0x37dc16c801913e2 0x24b400a822d001e 0x1c9c1a2833d0686) (w 0x3419c80110016 0x2e0028a011456 0x58c0a381090055 0x17aa006c23d0082)) (q (w 0x44c0a6800f84be 0x46507857b047a 0x31c2009c22d02ad 0x3f428d80ad06a6) (w 0x1c3c00689f1097a 0x37dc5008a3901da 0x277c51b82d9000a 0xdb44968339002e))) (q (q (w 0xe641d08397065a 0x360058a0f03a6 0x159c09681cf1435 0x2b3c51289f1129a) (w 0x24b40068021005e 0xe8451b80051402 0x283c0e9801713be 0x4c4f8400d8016)) (q (w 0x5c0068011000e 0x2c50780051402 0x17ac1218d88800f 0xafc4a6400d8cd6) (w 0x28dc02d834502f2 0x1450083a10462 0x24b40058a0f000e 0x44c018800e8023))))) (q (q (q (q (w 0x283c0088ad10af6 0x21741e4400f8016 0xa7c2bd8231001a 0x283c002800f0022) (w 0x3ec02d400d8016 0x28e40058a0f0462 0xaec0ab400d801a 0x277c28d864b125a)) (q (w 0x56c16c800b141e 0x14500800d13e2 0xe141778008801f 0x77c41f40098b76) (w 0x218c44c8d930366 0x3dc21a84e710ae 0x286c0f1863d07fa 0x56c6fb8a2b138a))) (q (q (w 0x277c28d84fd0986 0x344f884bd05b2 0x4e00380051402 0x48409680091299) (w 0x146c325892d0026 0x27c40ad82d913be 0x283c0028a01001a 0x75a004c00f0016)) (q (w 0x286a006c23101f6 0x1fe457d84e30bea 0x3f416084bb1d06 0x2ab44f88551097a) (w 0x2b8400482d90022 0x1c3c49683451402 0x2c50784cd146e 0x283a007ca39000a)))) (q (q (q (w 0x46004800b1bfa 0x12c40088c0302f1 0x240058a0f001e 0xf7c05080bc8023) (w 0x1d5c3068a2511ce 0x64442788ed0a0e 0x12f43ff8803100a 0x27c4096837914c2)) (q (w 0x37f42798c850ba6 0x1c3c008894d0b4e 0x1c0078c11146e 0x28e4004800b141e) (w 0x3e0028a0115c2 0x1e1418b804d0319 0x1fe41b88a4f0ef6 0x159c16081a30fe2))) (q (q (w 0xd144f884bd01fa 0x4b41d08a37006a 0x28ac4e28df705b2 0x283c00380051402) (w 0x71400780090016 0x240078703129a 0x16496800b141e 0x36c369805f1c41)) (q (w 0x3ec232845d0186 0x2ab40eb83870126 0x144858087001a 0x2438184b107f6) (w 0x160058a0f001e 0x1455680cb1bf9 0x2c5078009001e 0x1800100a6)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h58 h64 h76 h80 h81 h92 h96 h108 h114 h120 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z4130,Z936,Z936⟩,Z1822,(R Z2563 u58 58)⟩,⟨⟨(R u76 Z182 76),Z3763,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R Z2830 u56 56)⟩,⟨⟨(R Z480 u12 12),Z3908,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1335 u92 92),Z2193,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z684,Z4027,Z684,Z684⟩,(R u96 Z1587 96),Z2371,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z988 u81 81) u91 91),Z4148,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,(R u37 Z1873 37),(R Z2641 u123 123)⟩,⟨⟨Z291,Z3789,Z291,Z291⟩,(R u85 Z1156 85),(R u120 Z2045 120),(R u120 Z2901 120)⟩,⟨⟨Z512,Z3951,Z512,Z512⟩,(R u21 Z1452 21),Z2229,(R u121 Z3138 121)⟩,⟨⟨Z727,Z4047,Z727,Z727⟩,(R u37 (R u1 Z1677 1) 37),Z2395,Z3415⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,(R u101 (R Z1904 u69 69) 101),(R u120 Z2678 120)⟩,⟨⟨(R Z350 u69 69),Z3841,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1216 96),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z593 76),Z3971,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1517,(R u101 Z2307 101),(R Z3206 u128 128)⟩,⟨⟨(R Z774 u80 80),Z4093,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1749,Z2424,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1938 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z420 1),Z3876,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2141 u58 58),(R u121 Z2978 121)⟩,⟨⟨Z648,Z3999,Z648,Z648⟩,(R u96 Z1541 96),Z2345,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z897,Z4112,Z897,Z897⟩,Z1791,(R (R Z2482 u108 108) u128 128),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3598,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),Z4134,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1842,Z2594⟩,⟨⟨(R u76 Z187 76),Z3769,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1128,(R u101 Z1999 101),(R u120 Z2840 120)⟩,⟨⟨(R u76 Z489 76),Z3913,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1339,Z2207,(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨Z695,Z4032,Z695,Z695⟩,Z1599,Z2375,Z3341⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1011 u28 28),Z4153,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u37 Z1880 37),(R Z2646 u123 123)⟩,⟨⟨Z308,Z3811,Z308,Z308⟩,(R u85 Z1166 85),(R u120 Z2049 120),(R u120 Z2908 120)⟩,⟨⟨(R u27 Z529 27),Z3955,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u21 Z1467 21),Z2237,(R u64 Z3161 64)⟩,⟨⟨Z743,Z4080,Z743,Z743⟩,(R u101 (R u65 Z1703 65) 101),Z2406,Z3446⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),(R u37 Z1908 37),Z2683⟩,⟨⟨Z375,Z3860,Z375,Z375⟩,(R u96 Z1222 96),(R u121 Z2093 121),(R u121 Z2932 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3975,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R Z1524 u32 32),(R u101 Z2317 101),Z3211⟩,⟨⟨Z786,Z4099,Z786,Z786⟩,(R Z1761 u114 114),Z2428,Z3496⟩⟩,⟨⟨⟨Z148,Z3742,Z148,Z148⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z2771⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,Z2161,(R u57 Z3001 57)⟩,⟨⟨Z656,Z4006,Z656,Z656⟩,Z1545,Z2353,(R u64 Z3270 64)⟩,⟨⟨Z903,(R Z4116 u114 114),Z903,Z903⟩,Z1799,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z959,Z4139,Z959,Z959⟩,Z1850,Z2610⟩,⟨⟨Z262,Z3776,Z262,Z262⟩,(R u21 Z1133 21),Z2016,Z2850⟩,⟨⟨(R u76 Z497 76),Z3940,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R u27 Z1362 27) u28 28),(R (R Z2219 u108 108) u123 123),(R u57 Z3111 57)⟩,⟨⟨Z707,Z4038,Z707,Z707⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2382,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z4159,Z1018,Z1018⟩,(R u101 Z1890 101),Z2651⟩,⟨⟨Z331,Z3820,Z331,Z331⟩,(R u85 Z1171 85),(R u120 Z2054 120),(R u57 Z2919 57)⟩,⟨⟨(R Z534 u12 12),Z3960,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1487 85),(R u37 Z2278 37),(R u64 Z3172 64)⟩,⟨⟨Z749,Z4084,Z749,Z749⟩,Z1724,Z2413,Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1053 21),(R u37 Z1913 37),Z2693⟩,⟨⟨Z402,Z3864,Z402,Z402⟩,(R u120 (R u96 Z1226 96) 120),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z619,Z3980,Z619,Z619⟩,(R u96 Z1530 96),Z2329,(R u64 Z3221 64)⟩,⟨⟨(R (R Z802 u12 12) u32 32),Z4103,(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,Z1771,Z2433,Z3509⟩⟩,⟨⟨⟨Z160,Z3752,Z160,Z160⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u120 Z2794 120)⟩,⟨⟨Z459,Z3888,Z459,Z459⟩,(R (R Z1310 u28 28) u58 58),(R Z2167 u108 108),(R u57 Z3011 57)⟩,⟨⟨(R Z669 u69 69),Z4017,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u27 Z1565 27),Z2361,Z3317⟩,⟨⟨Z921,Z4121,Z921,Z921⟩,Z1809,Z2511,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3613,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z981,(R Z4143 u114 114),Z981,Z981⟩,(R Z1866 u108 108),Z2618⟩,⟨⟨Z285,Z3783,Z285,Z285⟩,(R u21 Z1143 21),(R Z2032 u56 56),(R u120 Z2891 120)⟩,⟨⟨(R u76 Z501 76),Z3947,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R u27 Z1366 27) u28 28),Z2224,(R u57 Z3124 57)⟩,⟨⟨(R Z721 u80 80),(R Z4042 u114 114),(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2388,Z3401⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,Z4166,Z1031,Z1031⟩,(R u101 Z1895 101),Z2661⟩,⟨⟨Z344,Z3830,Z344,Z344⟩,Z1194,Z2059,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z545 76),Z3967,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1500,(R u37 Z2290 37),(R Z3183 u58 58)⟩,⟨⟨Z769,(R Z4088 u114 114),Z769,Z769⟩,Z1729,Z2417,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z406,Z3871,Z406,Z406⟩,(R u57 (R u27 Z1239 27) 57),Z2124,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z642 u5 5),Z3990,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 Z1537 96),Z2336,Z3257⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4107,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1782,(R u64 Z2441 64),Z3515⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3758,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1105 85),(R u101 Z1985 101),Z2806⟩,⟨⟨Z476,Z3901,Z476,Z476⟩,(R (R Z1314 u28 28) u58 58),Z2179,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z678,Z4023,Z678,Z678⟩,(R u27 Z1572 27),Z2367,Z3322⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z4125 u114 114),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1817,Z2551,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),Z4131,(R u27 Z941 27),(R u27 Z941 27)⟩,Z1839,(R Z2565 u58 58)⟩,⟨⟨Z183,Z3764,Z183,Z183⟩,(R u85 Z1110 85),(R u101 Z1996 101),(R u120 Z2837 120)⟩,⟨⟨(R Z481 u12 12),Z3909,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1336 u92 92),Z2194,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z688,Z4028,Z688,Z688⟩,(R u96 Z1588 96),Z2372,Z3331⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z4149,Z989,Z989⟩,(R u37 Z1875 37),(R Z2642 u123 123)⟩,⟨⟨(R Z296 u69 69),Z3791,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1157 85),Z2046,(R u120 Z2904 120)⟩,⟨⟨(R u27 Z524 27),Z3952,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u21 Z1456 21),Z2231,(R u121 Z3143 121)⟩,⟨⟨Z730,Z4048,Z730,Z730⟩,(R u37 (R u1 Z1678 1) 37),Z2399,Z3417⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1039 u92 92),Z1905,(R u120 Z2679 120)⟩,⟨⟨(R Z352 u69 69),Z3854,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 (R u96 Z1217 96) 120),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3972,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1518,(R u101 Z2310 101),(R Z3207 u128 128)⟩,⟨⟨(R Z775 u80 80),Z4094,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1751,Z2425,Z3489⟩⟩,⟨⟨⟨Z139,Z3724,Z139,Z139⟩,Z1076,(R u101 Z1939 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z429,Z3879,Z429,Z429⟩,(R u121 Z1268 121),(R Z2142 u58 58),(R u121 Z2979 121)⟩,⟨⟨Z650,(R Z4001 u114 114),Z650,Z650⟩,(R u96 Z1542 96),Z2346,(R Z3263 u123 123)⟩,⟨⟨Z898,Z4113,Z898,Z898⟩,Z1796,(R (R Z2483 u80 80) u108 108),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3601,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z946,Z4135,Z946,Z946⟩,Z1843,Z2604⟩,⟨⟨Z190,Z3773,Z190,Z190⟩,Z1129,(R u101 Z2000 101),(R u120 Z2841 120)⟩,⟨⟨Z492,Z3915,Z492,Z492⟩,(R Z1340 u92 92),Z2209,(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128)⟩,⟨⟨Z696,Z4033,Z696,Z696⟩,(R Z1605 u91 91),Z2377,Z3349⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1013 u28 28),Z4156,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u37 Z1885 37),Z2647⟩,⟨⟨Z309,Z3813,Z309,Z309⟩,(R u85 Z1168 85),(R u120 Z2051 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z530,Z3956,Z530,Z530⟩,Z1470,Z2240,(R u64 Z3162 64)⟩,⟨⟨Z745,Z4081,Z745,Z745⟩,(R u101 (R u65 Z1704 65) 101),Z2409,Z3449⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u120 Z2690 120)⟩,⟨⟨Z377,Z3861,Z377,Z377⟩,(R u120 (R u96 Z1223 96) 120),(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z3976,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R Z1526 u32 32),(R u101 Z2320 101),(R u64 Z3213 64)⟩,⟨⟨Z792,Z4100,Z792,Z792⟩,(R Z1763 u114 114),Z2430,Z3500⟩⟩,⟨⟨⟨Z151,Z3745,Z151,Z151⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z443 65),Z3885,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1293,(R Z2164 u108 108),(R u57 Z3002 57)⟩,⟨⟨(R Z665 u69 69),Z4011,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,Z2356,(R u64 Z3276 64)⟩,⟨⟨Z906,Z4117,Z906,Z906⟩,Z1800,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3609,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z4140,Z968,Z968⟩,Z1854,Z2613⟩,⟨⟨(R Z270 u5 5),Z3778,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),Z2018,Z2858⟩,⟨⟨(R u76 Z498 76),Z3941,(R u76 Z498 76),(R u76 Z498 76)⟩,(R (R u27 Z1363 27) u28 28),(R (R Z2220 u108 108) u123 123),(R u57 Z3112 57)⟩,⟨⟨(R Z718 u80 80),Z4039,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2383,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,Z4160,Z1022,Z1022⟩,(R u101 Z1891 101),Z2655⟩,⟨⟨Z334,Z3821,Z334,Z334⟩,Z1180,Z2055,(R u57 Z2920 57)⟩,⟨⟨(R u76 Z539 76),Z3961,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1490 85),(R u37 Z2284 37),(R u64 Z3173 64)⟩,⟨⟨Z763,Z4085,Z763,Z763⟩,Z1726,Z2414,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1915 37),(R Z2697 u114 114)⟩,⟨⟨(R Z403 u80 80),Z3866,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u120 Z1227 120),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨Z621,Z3981,Z621,Z621⟩,Z1532,Z2330,Z3227⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4104,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1773,Z2434,Z3510⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3754,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1086 21),(R u37 Z1971 37),(R u120 Z2795 120)⟩,⟨⟨Z465,Z3892,Z465,Z465⟩,(R (R Z1311 u28 28) u58 58),Z2168,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z670 u69 69),Z4020,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u27 Z1566 27),Z2362,Z3318⟩,⟨⟨Z923,Z4122,Z923,Z923⟩,Z1811,(R (R Z2537 u81 81) u114 114),Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R (R Z983 u81 81) u91 91),(R Z4145 u114 114),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,(R Z1868 u108 108),Z2619⟩,⟨⟨Z286,Z3784,Z286,Z286⟩,(R u21 Z1144 21),(R Z2035 u56 56),(R u120 Z2892 120)⟩,⟨⟨Z503,Z3948,Z503,Z503⟩,(R u27 Z1367 27),Z2225,Z3129⟩,⟨⟨(R Z723 u80 80),Z4043,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1659,Z2389,Z3408⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1034,Z4167,Z1034,Z1034⟩,(R u101 Z1896 101),Z2662⟩,⟨⟨Z345,Z3833,Z345,Z345⟩,(R (R Z1206 u32 32) u56 56),Z2064,(R u57 Z2924 57)⟩,⟨⟨(R u76 Z547 76),Z3968,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1506,(R u37 Z2296 37),Z3194⟩,⟨⟨(R Z771 u80 80),Z4089,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1732,Z2418,Z3469⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u101 Z1935 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3872,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),Z2135,(R u121 Z2973 121)⟩,⟨⟨(R Z644 u5 5),Z3993,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 Z1538 96),Z2340,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z883,Z4108,Z883,Z883⟩,Z1785,(R u64 Z2454 64),Z3517⟩⟩,⟨⟨⟨Z177,Z3759,Z177,Z177⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z2823⟩,⟨⟨Z477,Z3904,Z477,Z477⟩,Z1320,Z2188,Z3052⟩,⟨⟨Z680,Z4024,Z680,Z680⟩,(R Z1577 u32 32),Z2368,Z3323⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4126,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1818,Z2557,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,Z4132,Z943,Z943⟩,Z1840,(R Z2566 u58 58)⟩,⟨⟨(R u76 Z184 76),Z3765,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R u120 Z2838 120)⟩,⟨⟨(R u76 Z486 76),(R Z3910 u114 114),(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1337 u92 92),Z2195,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨Z692,Z4029,Z692,Z692⟩,(R u96 Z1589 96),Z2373,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z4151,Z992,Z992⟩,(R u37 Z1876 37),(R Z2644 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3792,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1158 85),(R u120 Z2047 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z525,(R Z3953 u114 114),Z525,Z525⟩,(R u21 Z1461 21),Z2234,(R u121 Z3144 121)⟩,⟨⟨Z736,Z4049,Z736,Z736⟩,(R u101 (R u65 Z1692 65) 101),Z2400,Z3427⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1040 u92 92),(R u37 Z1906 37),(R u120 Z2680 120)⟩,⟨⟨Z353,Z3858,Z353,Z353⟩,(R u96 Z1219 96),(R u57 Z2080 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z3973 u114 114),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1519,(R u101 Z2311 101),(R Z3208 u128 128)⟩,⟨⟨Z779,Z4097,Z779,Z779⟩,Z1753,Z2426,Z3491⟩⟩,⟨⟨⟨Z141,Z3725,Z141,Z141⟩,(R u21 Z1077 21),(R u101 Z1940 101),Z2753⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R Z2143 u58 58),(R u121 Z2982 121)⟩,⟨⟨Z651,Z4003,Z651,Z651⟩,Z1543,Z2347,(R u64 Z3265 64)⟩,⟨⟨Z899,Z4114,Z899,Z899⟩,Z1797,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z4136,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1844,Z2606⟩,⟨⟨Z258,Z3774,Z258,Z258⟩,(R u21 Z1130 21),Z2009,(R u120 Z2842 120)⟩,⟨⟨Z495,Z3916,Z495,Z495⟩,(R u27 Z1355 27),Z2214,Z3105⟩,⟨⟨Z697,Z4036,Z697,Z697⟩,(R u96 Z1634 96),Z2379,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1014 u28 28),Z4157,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u37 (R Z1888 u5 5) 37),Z2649⟩,⟨⟨Z317,Z3817,Z317,Z317⟩,(R u85 Z1169 85),Z2052,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u27 Z531 27),Z3958,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1475 85),(R Z2245 u12 12),Z3167⟩,⟨⟨Z747,Z4082,Z747,Z747⟩,Z1712,Z2411,Z3454⟩⟩,⟨⟨⟨Z113,Z3707,Z113,Z113⟩,(R u21 Z1049 21),(R u37 Z1911 37),(R u120 Z2691 120)⟩,⟨⟨(R Z400 u80 80),Z3862,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u120 Z1224 120),(R u121 Z2100 121),(R u121 Z2934 121)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z3978,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1527 96),(R u101 Z2322 101),(R u64 Z3214 64)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4101,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1765,Z2431,Z3505⟩⟩,⟨⟨⟨Z153,Z3746,Z153,Z153⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1296,(R Z2165 u108 108),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z666 u69 69),Z4013,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1551,Z2358,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨Z908,Z4118,Z908,Z908⟩,Z1801,Z2488,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z4141 u114 114),Z969,Z969⟩,Z1857,Z2615⟩,⟨⟨(R Z272 u5 5),Z3780,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1141 21),Z2022,(R u120 Z2888 120)⟩,⟨⟨(R u76 Z499 76),Z3943,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R u27 Z1364 27) u28 28),(R (R Z2221 u108 108) u123 123),(R u57 Z3117 57)⟩,⟨⟨(R Z719 u80 80),Z4040,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2386,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z4161,Z1027,Z1027⟩,(R u101 Z1892 101),Z2656⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,Z1182,(R u120 Z2056 120),(R u57 Z2921 57)⟩,⟨⟨(R u76 Z542 76),Z3963,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1493 85),(R u37 Z2285 37),(R u64 Z3174 64)⟩,⟨⟨Z767,Z4086,Z767,Z767⟩,Z1727,Z2415,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z404 u80 80),Z3868,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u120 (R u96 Z1228 96) 120),Z2112,(R u121 Z2942 121)⟩,⟨⟨Z622,Z3983,Z622,Z622⟩,Z1533,Z2333,Z3231⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4105,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1774,Z2435,Z3512⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3756,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1103 85),(R u37 Z1972 37),Z2799⟩,⟨⟨Z466,Z3896,Z466,Z466⟩,(R (R Z1312 u28 28) u58 58),(R Z2169 u108 108),(R u57 Z3013 57)⟩,⟨⟨Z671,Z4021,Z671,Z671⟩,(R u27 Z1570 27),Z2365,Z3319⟩,⟨⟨Z926,Z4123,Z926,Z926⟩,Z1813,Z2547,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z984 u81 81) u91 91),(R Z4146 u114 114),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,(R Z1869 u108 108),Z2626⟩,⟨⟨Z288,Z3786,Z288,Z288⟩,(R u21 Z1145 21),Z2042,(R u120 Z2895 120)⟩,⟨⟨Z505,Z3949,Z505,Z505⟩,Z1447,Z2226,(R u121 Z3132 121)⟩,⟨⟨Z724,Z4044,Z724,Z724⟩,(R u37 (R u1 Z1666 1) 37),Z2392,Z3410⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,(R Z1036 u92 92),(R u101 Z1898 101),Z2663⟩,⟨⟨Z346,Z3835,Z346,Z346⟩,(R u96 Z1213 96),(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨⟨Z556,Z3969,Z556,Z556⟩,Z1507,Z2299,Z3204⟩,⟨⟨(R Z772 u80 80),Z4090,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1734,Z2420,Z3470⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u101 Z1936 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),(R Z2138 u58 58),(R u121 Z2975 121)⟩,⟨⟨Z645,Z3995,Z645,Z645⟩,(R u96 Z1539 96),Z2341,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z894,Z4109,Z894,Z894⟩,Z1787,Z2457,Z3519⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3760,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z2824⟩,⟨⟨Z478,Z3905,Z478,Z478⟩,Z1331,Z2191,(R u64 Z3058 64)⟩,⟨⟨Z681,Z4025,Z681,Z681⟩,(R u96 Z1582 96),Z2369,Z3325⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4127,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1819,Z2560,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z944 27),(R Z4133 u114 114),(R u27 Z944 27),(R u27 Z944 27)⟩,Z1841,(R Z2567 u58 58)⟩,⟨⟨(R u76 Z185 76),Z3767,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u120 Z2839 120)⟩,⟨⟨(R u76 Z488 76),Z3911,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1338 u92 92),Z2196,(R (R (R (R Z3101 u92 92) u108 108) u123 123) u128 128)⟩,⟨⟨Z694,Z4031,Z694,Z694⟩,Z1595,Z2374,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1001,Z4152,Z1001,Z1001⟩,(R u37 Z1879 37),(R Z2645 u123 123)⟩,⟨⟨Z305,Z3810,Z305,Z305⟩,(R u85 Z1159 85),Z2048,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u27 Z528 27),Z3954,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u21 Z1462 21),Z2235,Z3158⟩,⟨⟨Z740,Z4079,Z740,Z740⟩,(R u101 (R u65 Z1698 65) 101),Z2401,Z3445⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1041 u92 92),(R u37 Z1907 37),Z2681⟩,⟨⟨Z370,Z3859,Z370,Z370⟩,(R u120 Z1221 120),(R u57 Z2083 57),(R u121 Z2931 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z3974,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1520,(R u101 Z2313 101),(R Z3210 u128 128)⟩,⟨⟨Z781,Z4098,Z781,Z781⟩,Z1756,Z2427,Z3495⟩⟩,⟨⟨⟨Z147,Z3733,Z147,Z147⟩,(R u21 Z1078 21),Z1958,Z2770⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1280 121),Z2160,(R u57 Z3000 57)⟩,⟨⟨Z654,Z4005,Z654,Z654⟩,Z1544,Z2348,(R u64 Z3267 64)⟩,⟨⟨Z901,Z4115,Z901,Z901⟩,Z1798,(R (R Z2485 u80 80) u128 128),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3604,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z956 27),Z4138,(R u27 Z956 27),(R u27 Z956 27)⟩,Z1845,Z2607⟩,⟨⟨Z261,Z3775,Z261,Z261⟩,(R u21 Z1131 21),Z2011,Z2849⟩,⟨⟨(R u76 Z496 76),Z3917,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u27 Z1358 27),(R (R Z2217 u108 108) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z704,Z4037,Z704,Z704⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2380,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1015 u28 28),Z4158,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u101 Z1889 101),Z2650⟩,⟨⟨(R Z326 u5 5),Z3818,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u27 Z532 27),Z3959,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1481 85),Z2276,Z3168⟩,⟨⟨Z748,Z4083,Z748,Z748⟩,Z1723,Z2412,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1050 21),(R u37 Z1912 37),(R u120 Z2692 120)⟩,⟨⟨(R Z401 u80 80),Z3863,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1225 96),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z618,Z3979,Z618,Z618⟩,(R u96 Z1529 96),Z2325,(R u64 Z3220 64)⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4102,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1770,Z2432,Z3508⟩⟩,⟨⟨⟨Z157,Z3749,Z157,Z157⟩,(R u21 Z1084 21),(R u37 Z1969 37),(R u120 Z2793 120)⟩,⟨⟨Z455,Z3887,Z455,Z455⟩,Z1305,(R Z2166 u108 108),(R u57 Z3010 57)⟩,⟨⟨(R Z668 u69 69),Z4015,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1553,Z2359,(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨⟨Z920,Z4119,Z920,Z920⟩,Z1808,(R u57 Z2490 57),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3612,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,(R Z4142 u114 114),Z972,Z972⟩,(R Z1865 u108 108),Z2616⟩,⟨⟨Z284,Z3782,Z284,Z284⟩,(R u21 Z1142 21),Z2029,(R u120 Z2889 120)⟩,⟨⟨(R u76 Z500 76),Z3944,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R u27 Z1365 27) u28 28),(R Z2222 u123 123),(R u57 Z3118 57)⟩,⟨⟨(R Z720 u80 80),Z4041,(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2387,Z3399⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,Z4165,Z1028,Z1028⟩,(R u101 Z1894 101),Z2657⟩,⟨⟨Z343,Z3825,Z343,Z343⟩,Z1188,(R u120 Z2057 120),(R u57 Z2922 57)⟩,⟨⟨(R u76 Z543 76),Z3964,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1496,(R u37 Z2287 37),Z3178⟩,⟨⟨Z768,(R Z4087 u114 114),Z768,Z768⟩,Z1728,Z2416,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z405 u80 80),Z3870,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1235,Z2117,(R u121 Z2944 121)⟩,⟨⟨(R Z640 u5 5),Z3989,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1536,Z2335,Z3237⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4106 u114 114),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1775,(R u64 Z2438 64),Z3514⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3757,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1104 85),(R u37 Z1973 37),(R Z2804 u114 114)⟩,⟨⟨Z469,Z3897,Z469,Z469⟩,(R Z1313 u58 58),Z2170,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z677,Z4022,Z677,Z677⟩,(R u27 Z1571 27),Z2366,Z3321⟩,⟨⟨(R Z930 u81 81),Z4124,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1814,Z2548,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z986 u81 81) u91 91),(R Z4147 u114 114),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,(R Z1870 u108 108),Z2630⟩,⟨⟨Z290,Z3787,Z290,Z290⟩,Z1154,(R u120 Z2043 120),(R u120 Z2898 120)⟩,⟨⟨Z510,Z3950,Z510,Z510⟩,(R u21 Z1449 21),Z2228,(R u121 Z3137 121)⟩,⟨⟨Z725,Z4045,Z725,Z725⟩,(R u37 (R u1 Z1672 1) 37),Z2394,Z3412⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,(R Z1037 u92 92),(R u101 Z1901 101),Z2667⟩,⟨⟨(R Z349 u69 69),Z3840,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1215 120),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨(R Z564 u91 91),Z3970,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1510,(R u101 Z2304 101),(R Z3205 u128 128)⟩,⟨⟨(R Z773 u80 80),Z4092,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1735,Z2421,Z3471⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),(R u101 Z1937 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2140 u58 58),(R u121 Z2976 121)⟩,⟨⟨Z647,Z3997,Z647,Z647⟩,(R u96 Z1540 96),Z2342,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z896,Z4111,Z896,Z896⟩,Z1788,Z2463,Z3521⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3762,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R Z2829 u56 56)⟩,⟨⟨Z479,Z3906,Z479,Z479⟩,Z1333,Z2192,(R u64 Z3069 64)⟩,⟨⟨Z683,(R Z4026 u114 114),Z683,Z683⟩,(R u96 Z1583 96),Z2370,Z3327⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4128,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1820,(R Z2562 u58 58),Z3574⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
