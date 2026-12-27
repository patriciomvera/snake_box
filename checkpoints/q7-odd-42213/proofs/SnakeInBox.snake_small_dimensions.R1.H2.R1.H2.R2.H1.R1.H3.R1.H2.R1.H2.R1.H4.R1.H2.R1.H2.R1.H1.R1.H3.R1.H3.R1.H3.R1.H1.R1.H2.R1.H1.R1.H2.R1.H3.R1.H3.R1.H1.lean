import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981419) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607919) (lf 6241755165) (lf 17249067249)) (node (lf 927837191354310790) (lf 12550824091) (lf 1908841) (lf 3211601)) (node (lf 121508719730837) (lf 35738356260913) (lf 140203907735759) (lf 86871887822876)) (node (lf 96218610196615) (lf 14832771277) (lf 8121147495) (lf 13087703092))) (node (node (lf 13221568645) (lf 3691405331) (lf 17114587355) (lf 3293443)) (node (lf 29139004465171) (lf 103916399665309) (lf 16175145189) (lf 3359079)) (node (lf 1318945) (lf 811075) (lf 13577312604388730732592) (lf 98966650126366)) (node (lf 1044931881915941000) (lf 14966989007) (lf 17181909224) (lf 12214689846))) (node (node (lf 13356032135) (lf 846776247694688404) (lf 140752388227232) (lf 3440927)) (node (lf 47832446984199) (lf 1564735) (lf 1941613) (lf 3424627)) (node (lf 1319057) (lf 15503843527) (lf 1007667) (lf 12214255651)) (node (lf 11611185293) (lf 14027448465) (lf 14020088513050675347516) (lf 1597526))) (node (node (lf 15944059559941) (lf 104465887019174) (lf 9003056068993060733092) (lf 3408183)) (node (lf 10738630792) (lf 140200686117047) (lf 139104127590573) (lf 3359103)) (node (lf 125905692598437) (lf 1695949) (lf 8121131109) (lf 12215189558)) (node (lf 11745419407) (lf 12544308438262308438036) (lf 69826438225983) (lf 16643981398)))) (node (node (node (node (lf 1597573) (lf 17046683755) (lf 1597573) (lf 1597573)) (lf 132503030833321) (lf 16980353243) (lf 17249050865)) (node (lf 1204243) (lf 68723839311931) (lf 66528037642341) (lf 3490133)) (node (lf 8117414157133615890572) (lf 11806208975238779568176) (lf 140203773452463) (lf 100066027552796)) (node (lf 127004935774343) (lf 13758931085) (lf 8523800663) (lf 12080472116))) (node (node (lf 13221666949) (lf 12550856883) (lf 17114587295) (lf 3449251)) (node (lf 3556941829) (lf 139101174472885) (lf 15638241449) (lf 3539303)) (node (lf 35736342732817) (lf 1859779) (lf 8892402629997261095088) (lf 13087522846)) (node (lf 1532079) (lf 16040714439) (lf 8389615707) (lf 138550679928886))) (node (node (lf 11342520455) (lf 9002857884217955877012) (lf 8634112179769926238370) (lf 3227943)) (node (lf 10671546503) (lf 69823350956087) (lf 68727060930637) (lf 3424633)) (node (lf 417827) (lf 14027382981) (lf 111830139851395718072385586) (lf 1335382)) (node (lf 15906218125) (lf 14027432081) (lf 14020088509751603462204) (lf 16107044931))) (node (node (lf 112710479126669) (lf 855784546461073558) (lf 56631493189671) (lf 3522871)) (node (lf 87421711769747) (lf 140200551866551) (lf 9298226494919463764140) (lf 3473791)) (node (lf 125906229502117) (lf 1794255) (lf 1024117) (lf 1376342)) (node (lf 16040452239) (lf 103367511432038389123694614) (lf 14093884496544365527102) (lf 15772450916)))) (node (node (node (node (lf 1335443) (lf 139654083887216) (lf 1335443) (lf 1335443)) (lf 106114751733905) (lf 16980353181) (lf 17249018049)) (node (lf 10403094675) (lf 68723839311925) (lf 128108608659625) (lf 3490135)) (node (lf 86441664369572614550798358) (lf 11806208974138999439392) (lf 9372022478413690945710) (lf 125354795368476)) (node (lf 8486285992611741450374) (lf 1695823) (lf 7986667575) (lf 138550545711156))) (node (node (lf 2617434119) (lf 1482805) (lf 14966988961) (lf 3293453)) (node (lf 12147990677) (lf 103915996946589) (lf 16712016041) (lf 3342703)) (node (lf 12953329823) (lf 15369609413) (lf 974965) (lf 131951999451166)) (node (lf 3288703013) (lf 16040714383) (lf 17114833147) (lf 125357211287616))) (node (node (lf 11342520453) (lf 34638307680295) (lf 59930430971941) (lf 3309867)) (node (lf 100615985488007) (lf 69823216705591) (lf 110016824868412175078228012) (lf 3219847)) (node (lf 1466531) (lf 114362498449544) (lf 2007219) (lf 16107044899)) (node (lf 7449485359) (lf 14698569875) (lf 139104127525053) (lf 16913031292))) (node (node (lf 17043571204103) (lf 66524816023605) (lf 131407277777095) (lf 3522881)) (node (lf 981871590655615122) (lf 140200551833759) (lf 62129856897071) (lf 86871082516496)) (node (lf 8412490009117514285188) (lf 1679437) (lf 958517) (lf 1925288)) (node (lf 62125695688721) (lf 14967087323) (lf 1153061709118554302) (lf 139653278580836)))) (node (node (node (lf 2483200005) (lf 8855301943827497320592) (lf 69825364418639) (lf 3187075)) (node (lf 14161207443) (lf 68723570745373) (lf 16712016103) (lf 3375461)) (node (lf 8191075032088930599054) (lf 1153027620231053472) (lf 13577312605488510992464) (lf 138548935098396)) (node (lf 1044931881915957412) (lf 7449731143) (lf 140754200461544) (lf 13087719478))) (node (node (lf 10134610055) (lf 93091568025196665124454420) (lf 140752388325584) (lf 3440925)) (node (lf 47830836371475) (lf 7084401006900703232156) (lf 1941739) (lf 3457393)) (node (lf 12953329821) (lf 1630279) (lf 1007735) (lf 1376291)) (node (lf 12685025453) (lf 1513254010252525584) (lf 17114816699) (lf 136352327729216))) (node (node (lf 1187977) (lf 93696104730988573316399126) (lf 130307497681061) (lf 3424565)) (node (lf 87970997764232) (lf 106115691405471) (lf 139104396091597) (lf 3441021)) (node (lf 55528894275589) (lf 127557309071496) (lf 1728691) (lf 16912769148)) (node (lf 12819243183) (lf 761925) (lf 9445872513899808129212) (lf 15435874390))) (node (node (lf 113809185431687) (lf 12685107379) (lf 1071984270166999238) (lf 3195211)) (node (lf 103914654638235) (lf 9371810785588751483038) (lf 110620845065368920025317422) (lf 9664380944)) (node (lf 56628540137479) (lf 7315497029) (lf 16980549861) (lf 17047027838)) (node (lf 106114751783081) (lf 1810525) (lf 141304359002353) (lf 136354877866086))))) (node (node (node (node (node (lf 1106053) (lf 16644923512) (lf 1106053) (lf 1106053)) (lf 132503030849681) (lf 8389369885) (lf 17249067201)) (node (lf 7674566190327676371080) (lf 9224227824150620029082) (lf 62129454243941) (lf 3375445)) (node (lf 8117288054694580748428) (lf 35738356228145) (lf 140203907735727) (lf 10940022812)) (node (lf 127005338443943) (lf 15906513101) (lf 8121147479) (lf 12080300084))) (node (node (lf 10000375941) (lf 12282405043) (lf 14967070879) (lf 3326211)) (node (lf 3556941843) (lf 139100906021045) (lf 132506789388457) (lf 3408231)) (node (lf 18144022470673) (lf 1614019) (lf 132507057660081) (lf 100066161770526)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 140754200461544) (lf 15772074038))) (node (node (lf 7305658333200028598407) (lf 1098981675319574692) (lf 140752254009504) (lf 3522847)) (node (lf 10256777031044682629126) (lf 69823350956091) (lf 68727060930661) (lf 3252619)) (node (lf 1581217) (lf 13893165191) (lf 811091) (lf 12215148598)) (node (lf 15906218149) (lf 1712333) (lf 14020088513050675216444) (lf 15301640259))) (node (node (lf 24740957921293) (lf 104465887019158) (lf 9003074085041038983332) (lf 3424567)) (node (lf 17044376608787) (lf 106115691307167) (lf 139104127393965) (lf 3383707)) (node (lf 99517145063557) (lf 1679555) (lf 991349) (lf 12886278208)) (node (lf 16040452263) (lf 6376054855) (lf 14093884496544902529118) (lf 16912449622)))) (node (node (node (node (lf 1204359) (lf 17047576702) (lf 1204359) (lf 1204359)) (lf 106114751766673) (lf 14832853149) (lf 17249050817)) (node (lf 1543675923) (lf 68723570860061) (lf 132506789404901) (lf 3539285)) (node (lf 1302559) (lf 11806208975238779568160) (lf 9372026984762366017742) (lf 105563585773596)) (node (lf 127005875364007) (lf 15906611405) (lf 8523800631) (lf 15772057652))) (node (node (lf 13221798021) (lf 12282388627) (lf 1144036915530023070) (lf 3514795)) (node (lf 10537312403) (lf 106115557073053) (lf 16712081641) (lf 3342701)) (node (lf 10805829789) (lf 1613893) (lf 9445818464107209818288) (lf 10603905054)) (node (lf 1532067) (lf 13893165199) (lf 8389615675) (lf 139650191573046))) (node (node (lf 1122439) (lf 1098981675319459988) (lf 1876069) (lf 3309863)) (node (lf 12282224791) (lf 35738356146207) (lf 68727060930605) (lf 3449251)) (node (lf 811043) (lf 15638077637) (lf 2056437) (lf 15301640227)) (node (lf 1433647) (lf 1974481) (lf 141304224653501) (lf 16643981379))) (node (node (lf 112710479093893) (lf 35737953558581) (lf 108203214782563847118798918) (lf 3375425)) (node (lf 120407194837147) (lf 140200551866527) (lf 1957999) (lf 3506559)) (node (lf 125905692565637) (lf 1925327) (lf 8389566517) (lf 15302197348)) (node (lf 8781505959783715618958) (lf 991319) (lf 14093884494345342271550) (lf 131956697071716)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 132504104607913) (lf 1135028616763637916) (lf 17248952513)) (node (lf 12013707411) (lf 68723839311917) (lf 136905372803303) (lf 3293533)) (node (lf 86441664369572614550765582) (lf 869299194305052832) (lf 1974385) (lf 126454307012636)) (node (lf 8486322024707295297670) (lf 6376005711) (lf 2039929) (lf 139650057355316))) (node (node (lf 4765048839) (lf 93091568025198314593337380) (lf 17248805025) (lf 3490067)) (node (lf 12147925125) (lf 139100905971885) (lf 893035) (lf 3375473)) (node (lf 1319071) (lf 13758931077) (lf 1007733) (lf 136350046027806)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 16980599003) (lf 126456722931776))) (node (node (lf 1122437) (lf 93696104730989123407855654) (lf 107598678076773038304280644) (lf 3326251)) (node (lf 819742003734659206) (lf 69823216672799) (lf 139104396091621) (lf 3375485)) (node (lf 1859747) (lf 1044949476048404616) (lf 2056419) (lf 16643981347)) (node (lf 4228243495) (lf 119860928987282) (lf 9445872513900345131228) (lf 17046683715))) (node (node (lf 25840603766799) (lf 4228358203) (lf 131407277777063) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 140200551768223) (lf 69826572574799) (lf 11275468816)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 16980582645) (lf 16107503728)) (node (lf 62126769446957) (lf 16846135515) (lf 1153061709118423230) (lf 15435915366)))) (node (node (node (lf 4630814725) (lf 1466419) (lf 52232641437727) (lf 3195139)) (node (lf 12013756563) (lf 106115557187765) (lf 136904835915945) (lf 3391845)) (node (lf 8191210140627843104918) (lf 1153027620096835744) (lf 13577312605488510992432) (lf 139648446742556)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 140754200461544) (lf 12214517814))) (node (node (lf 11208351879) (lf 99517816152213) (lf 122060556337312) (lf 3490077)) (node (lf 47832446984211) (lf 9298023808194401697964) (lf 1958123) (lf 3482023)) (node (lf 1319069) (lf 56630687948871) (lf 974899) (lf 1376419)) (node (lf 11879686285) (lf 1712335) (lf 16846119099) (lf 138551351017536))) (node (node (lf 11342585993) (lf 105015642841239) (lf 9003074085041039229124) (lf 3506485)) (node (lf 10738647188) (lf 140200686117051) (lf 139104396091565) (lf 3473789)) (node (lf 10773348923200854310916) (lf 647245) (lf 1126034062429536434) (lf 17046683683)) (node (lf 11879702671) (lf 761877) (lf 9335178535360133824700) (lf 876630))) (node (node (lf 96217938911367) (lf 12685107355) (lf 1071984270166999206) (lf 3244363)) (node (lf 121506572230805) (lf 9371810785588483047582) (lf 140203907735783) (lf 126453501706256)) (node (lf 10846928735012479320070) (lf 5167947789) (lf 16980549813) (lf 100067638165556)) (node (lf 97318524493969) (lf 8389369947) (lf 17249067261) (lf 138553901154406))))) (node (node (node (node (node (lf 1204357) (lf 16912449643) (lf 1204357) (lf 1204357)) (lf 106114751766697) (lf 68725718491165) (lf 17249050873)) (node (lf 7674638256168252850312) (lf 1548349) (lf 66527500755045) (lf 3391829)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 132507191861423) (lf 11275567132)) (node (lf 100616656707719) (lf 14832738501) (lf 8121147447) (lf 125356405981236))) (node (node (lf 13221601413) (lf 12550840499) (lf 17114587343) (lf 3350935)) (node (lf 29139004465157) (lf 139100906021021) (lf 16712016101) (lf 3424615)) (node (lf 35736342749213) (lf 1630403) (lf 9445818464107210014928) (lf 105563719991326)) (node (lf 1433773) (lf 14027448463) (lf 2056315) (lf 131953610063926))) (node (node (lf 9731907719) (lf 1098981675319574676) (lf 6913040483) (lf 3178789)) (node (lf 10671546515) (lf 35738356211759) (lf 62129722662989) (lf 3375481)) (node (lf 303139) (lf 15503777927) (lf 811059) (lf 12885426211)) (node (lf 12684992653) (lf 16174948557) (lf 14020088513050138345532) (lf 15302418532))) (node (node (lf 42333143965709) (lf 100617260679318) (lf 1892455) (lf 3473719)) (node (lf 32437673631771) (lf 140200686117039) (lf 8855504637150434525356) (lf 3408255)) (node (lf 125906229469349) (lf 1794253) (lf 8121131061) (lf 1376323)) (node (lf 12819226767) (lf 6376054807) (lf 14093884496544902529086) (lf 17046683734)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 132504104607917) (lf 16980353229) (lf 17249018097)) (node (lf 82814444134824463330082835) (lf 35738221977645) (lf 136904835916005) (lf 3359063)) (node (lf 52229017165847) (lf 11806208975238779502624) (lf 8855513644349823500462) (lf 13087506460)) (node (lf 127005875298439) (lf 14832738445) (lf 7986798679) (lf 131953475846196))) (node (node (lf 7231862348606289805445) (lf 12550824083) (lf 14967087265) (lf 3547567)) (node (lf 12147925139) (lf 139101174472877) (lf 136905372803241) (lf 3211631)) (node (lf 106113677910173) (lf 6778626117) (lf 9445818464106941382832) (lf 125354929586206)) (node (lf 1053944579064430754) (lf 16040845519) (lf 8523833435) (lf 12885450816))) (node (node (lf 11342520455) (lf 1499191) (lf 57731139264549) (lf 3195179)) (node (lf 12282159239) (lf 69823350956079) (lf 68726792429645) (lf 3473785)) (node (lf 1351843) (lf 15638077577) (lf 2007267) (lf 15302156388)) (node (lf 3288719399) (lf 1712273) (lf 141304224522429) (lf 16644595832))) (node (node (lf 918828891648401540) (lf 66524279136309) (lf 108203214782563847118798886) (lf 3408193)) (node (lf 120407060603027) (lf 105015642808479) (lf 69826572574823) (lf 3539327)) (node (lf 125906229436549) (lf 1794243) (lf 958565) (lf 15436415078)) (node (lf 1450033) (lf 1794139) (lf 141304358887615) (lf 136354743648356)))) (node (node (node (node (lf 873787397950718084) (lf 139654620758136) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030800529) (lf 1826911) (lf 9482770506747171700928)) (node (lf 14161191059) (lf 68723839311901) (lf 16175145191) (lf 3318163)) (node (lf 88521357615255) (lf 1153027620231151776) (lf 62129856946225) (lf 131951865233436)) (node (lf 128104984289445) (lf 7449747535) (lf 8121131065) (lf 105565330604086))) (node (node (lf 10134560903) (lf 93091568025198314593337364) (lf 14832771233) (lf 3277079)) (node (lf 810733704834072708) (lf 139100905971869) (lf 909419) (lf 3408241)) (node (lf 12953329823) (lf 15369543813) (lf 958563) (lf 138549069316126)) (node (lf 7315267629) (lf 1712209) (lf 16980598971) (lf 15772155968))) (node (node (lf 11342520453) (lf 93696104730989123407855638) (lf 107598678076773038304280612) (lf 3375413)) (node (lf 10134659209) (lf 69823216607263) (lf 132507057823949) (lf 3391869)) (node (lf 1351717) (lf 127556637982856) (lf 2056371) (lf 16644333688)) (node (lf 7449600047) (lf 761939) (lf 9445872513900345131196) (lf 17047249022))) (node (node (lf 43432789811215) (lf 4228341787) (lf 128108608413863) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 7084410014100092207262) (lf 69826572574767) (lf 98965710602256)) (node (lf 1368103) (lf 6241787981) (lf 16712114405) (lf 16644374648)) (node (lf 62125695672337) (lf 14698569883) (lf 1153061708313116862) (lf 15772467302)))) (node (node (node (lf 10000343173) (lf 3691421747) (lf 69825364418591) (lf 3227907)) (node (lf 14161240211) (lf 106115557187741) (lf 15638257833) (lf 3424613)) (node (lf 8191210140627843104910) (lf 581699) (lf 13577312605488510795824) (lf 10940039198)) (node (lf 1044928033423917192) (lf 7449862223) (lf 17181909236) (lf 125356540198966))) (node (node (lf 11208417415) (lf 103915996881045) (lf 140752388325536) (lf 3522845)) (node (lf 30238650327047) (lf 9298023808194401632412) (lf 1925347) (lf 3359091)) (node (lf 10805813393) (lf 56630687883271) (lf 1007715) (lf 12080021539)) (node (lf 15906250925) (lf 16174948559) (lf 2072701) (lf 139650862661696))) (node (node (lf 1384585) (lf 100617327796375) (lf 9003074085041039229092) (lf 3522869)) (node (lf 10067542152) (lf 106115691372719) (lf 132507057627309) (lf 3506557)) (node (lf 99517413531813) (lf 745551) (lf 2007157) (lf 17046986878)) (node (lf 16040468655) (lf 565269) (lf 9445872510601273245884) (lf 1925206))) (node (node (lf 783713206245908614) (lf 16845873339) (lf 1044962122311188646) (lf 3293515)) (node (lf 121508719763613) (lf 1581121) (lf 132507192058063) (lf 136349106503696)) (node (lf 10847144907794593103878) (lf 7315628109) (lf 16443547829) (lf 105565196386356)) (node (lf 132503030849705) (lf 68725718605853) (lf 17249067257) (lf 139653412798566))))) (node (node (node (node (node (lf 1335429) (lf 16913358972) (lf 1335429) (lf 1335429)) (lf 97318390276241) (lf 12839492372788972978204) (lf 141304224751809)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 66528037642343) (lf 3424597)) (node (lf 8117414157133615939724) (lf 96716463925156082222497824) (lf 140203773452495) (lf 98966515908636)) (node (lf 127005875314855) (lf 15906480325) (lf 8523800679) (lf 126455917625396))) (node (node (lf 11074183301) (lf 12148170899) (lf 14966972575) (lf 3416479)) (node (lf 3557007381) (lf 106115557138605) (lf 136904835899561) (lf 3457383)) (node (lf 35736342749201) (lf 1728707) (lf 9445818464107210014896) (lf 10603749406)) (node (lf 1532077) (lf 14966972615) (lf 8523849851) (lf 136351656640566))) (node (node (lf 9731907719) (lf 1098977826827436180) (lf 15504023779) (lf 3211559)) (node (lf 12282159251) (lf 35738356211743) (lf 62129722662957) (lf 3408249)) (node (lf 319523) (lf 1035941177349128326) (lf 679987) (lf 704547)) (node (lf 15906349229) (lf 16174948557) (lf 114852565098911132447113276) (lf 15435874371))) (node (node (lf 9887797121270329483268) (lf 104465886920854) (lf 57731273482279) (lf 3506487)) (node (lf 50029859676187) (lf 140200686117023) (lf 9298240007368015970476) (lf 3441023)) (node (lf 125905424130181) (lf 1695939) (lf 8389566565) (lf 1597608)) (node (lf 16040583343) (lf 5839052823) (lf 14093884496544902398014) (lf 126459138850916)))) (node (node (node (node (lf 1597575) (lf 138554572243056) (lf 1597575) (lf 1597575)) (lf 132503030833297) (lf 14832738461) (lf 141303956250817)) (node (lf 10134659219) (lf 35738221977629) (lf 15638257893) (lf 3424599)) (node (lf 52231030431771) (lf 11806208975238511067168) (lf 9372026984762365821102) (lf 10469687324)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 7986798647) (lf 136351522422836))) (node (node (lf 1105927) (lf 6863008549520194945170) (lf 17248805073) (lf 3383707)) (node (lf 10537312389) (lf 139101174472861) (lf 16175145129) (lf 3285391)) (node (lf 10805829777) (lf 6778560517) (lf 9445818463007429755056) (lf 126454441230366)) (node (lf 1417261) (lf 14966972559) (lf 8523833403) (lf 12885606464))) (node (node (lf 9731907717) (lf 31339772796967) (lf 55531981545509) (lf 3244331)) (node (lf 100615985488019) (lf 69823350956063) (lf 68726792429613) (lf 3539321)) (node (lf 1368227) (lf 127557309087940) (lf 2007251) (lf 15435874339)) (node (lf 4228259887) (lf 712787) (lf 139104664395965) (lf 16912449603))) (node (node (lf 918828892453707908) (lf 66524816023607) (lf 108203214755541699262988326) (lf 3440961)) (node (lf 837756402579759250) (lf 140200551833775) (lf 62129856897103) (lf 85771570872336)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 7852564533) (lf 1376363)) (node (lf 62126769446959) (lf 6376104027) (lf 1153061709118554334) (lf 138553766936676)))) (node (node (node (node (lf 4630618117) (lf 139654889193596) (lf 4630618117) (lf 4630618117)) (lf 8855234388183685070992) (lf 69825364451359) (lf 3162371)) (node (lf 10403111059) (lf 68723570810909) (lf 132506789404841) (lf 3514795)) (node (lf 7010483411371519295630) (lf 9445602264933595480224) (lf 62129856913457) (lf 136349911810076)) (node (lf 792726454291169416) (lf 6375989319) (lf 13872496543863466164280) (lf 12214362166))) (node (node (lf 11208302727) (lf 93091568007182266614972436) (lf 17248690337) (lf 3391773)) (node (lf 1237015) (lf 139100905906333) (lf 1007723) (lf 3441009)) (node (lf 10805813393) (lf 1026932878448541828) (lf 958515) (lf 139648580960286)) (node (lf 11879686309) (lf 62127843434513) (lf 17114816731) (lf 131954281152576))) (node (node (lf 11342585993) (lf 93696104703966975552176150) (lf 107598678058756990325784612) (lf 3391797)) (node (lf 87970997764232) (lf 106115691405495) (lf 132507057823917) (lf 3416479)) (node (lf 55528894341157) (lf 127557309087880) (lf 1859763) (lf 16912449571)) (node (lf 11879702695) (lf 679957) (lf 9445872513900345000124) (lf 15301640278))) (node (node (lf 87420906365063) (lf 12819341499) (lf 131407143297191) (lf 3227975)) (node (lf 88521223397525) (lf 9371810785588751548574) (lf 69826438291535) (lf 100065222246416)) (node (lf 56628540203047) (lf 6241755205) (lf 16712114357) (lf 16912810108)) (node (lf 62126769446929) (lf 9224371956933029675162) (lf 1148555359906676926) (lf 131956831289446)))) (node (node (node (lf 11074084997) (lf 3959857203) (lf 69825364353055) (lf 3260675)) (node (lf 1220629) (lf 139101174472891) (lf 136905372803301) (lf 3457381)) (node (lf 8191210140627843072142) (lf 680003) (lf 13577312605488242360368) (lf 11275583518)) (node (lf 1044931881915957384) (lf 14027448519) (lf 16712106216) (lf 126456051843126))) (node (node (lf 13355901063) (lf 134702322458773) (lf 1153043565163184288) (lf 3359007)) (node (lf 47832447049751) (lf 9298010295745849426076) (lf 2056427) (lf 3391859)) (node (lf 12953329821) (lf 12027664488512300269574) (lf 1007699) (lf 12080930868)) (node (lf 12684992677) (lf 16174948559) (lf 14020088513050675347548) (lf 704579))) (node (node (lf 1155085) (lf 105015642742935) (lf 8707908163813707907236) (lf 3359031)) (node (lf 10738647176) (lf 106115691372703) (lf 139104127590605) (lf 3539325)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 8389599349) (lf 12080971828)) (node (lf 12819226791) (lf 6241689621) (lf 2089087) (lf 16107044950))) (node (node (lf 927837190414786694) (lf 16845889723) (lf 1071984270166769830) (lf 3342667)) (node (lf 121506572181645) (lf 35738356260921) (lf 132507192058031) (lf 139647641436176)) (node (lf 100617059377319) (lf 14027432133) (lf 8523817079) (lf 12080144436)) (node (lf 106114751783057) (lf 8389369933) (lf 141304358969537) (lf 16108052592))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206609282c70615 0x90612085510495 0x179a40dc22304c5 0x162c169881d8b4e) (w 0xb6c17281ac903f 0xd4e24e835285b7 0x208602580530029 0x1ad434dc6d70d35)) (q (w 0x17742a585d89047 0x1776371868c8bb3 0x1b5232fc6e30cbd 0x78c13448258dae) (w 0xadc0d682ef0be2 0x118a134c5d9054a 0x56a152c45f0a9a 0x430b86190c8a))) (q (q (w 0xade2ab847a82b7 0x3ba22fc4ed0bc9 0x95207bc0f70122 0x199c2f384638a82) (w 0x1a44314862b0dce 0x87412a46178d1e 0x1b82314c0bf0c33 0x209e36986458dc6)) (q (w 0x162420e85c30bce 0x32400a48298b4e 0x209435a482b818a 0x20be28c85bf105b) (w 0x20c62bb857b1025 0x20ce30286110f75 0x37a41ac6050b39 0xb8c0d648378266)))) (q (q (q (w 0x111423542d985b2 0x18de36b863685c7 0x20e637086e30d89 0x181425885730b45) (w 0x20ee3af87910b47 0x1b8c341483d8f1e 0x1b5c336468d8d1a 0x21063688678907f)) (q (w 0x175a41ac5731069 0x1af42a448438b62 0x180c21e462f8c5e 0x16c415985d68d7b) (w 0x1b2c32c48458bf6 0x50c0998724908f 0xb9c2f9484981be 0x2136335830c9097))) (q (q (w 0x1682427c65f0ca9 0xbc413148518962 0x214e36b868485e3 0x11f242ac26d046d) (w 0x20fc32b4857830e 0x178a183c30710b3 0x15cc2ce485b8b4e 0x1a1e365868690bb)) (q (w 0x217e07a83e10c72 0x1752430c5a70bc9 0xb242f348638b62 0x219e371866a90cb) (w 0xd5a421c5fb1085 0x1b8c36948698796 0x21b625585a090d7 0xc6a437c2050359))))) (q (q (q (q (w 0x4ac08c48718426 0x21d61e5844290e7 0x1aca42ac21d10a9 0x15cc3c848778dc6) (w 0x12c42cf48798aee 0x21f626985d890f7 0x19f2315c62b0c75 0x68c1af86510d2a)) (q (w 0x15ec2b9878e8c77 0x21fe0c282648cfb 0x220609882e70631 0x194e0d186250ca5) (w 0x220e32b86d70d8d 0x99a442c0410339 0x8ac1314887830a 0xad42bd85d69113))) (q (q (w 0x222e2c48814856b 0xd5a446c5b50359 0x6b21bfc35506fe 0x1b5c32b488f836e) (w 0x1d543e680149123 0x224e11580148f9b 0x1b8244ac2e90359 0x225e187886790ce)) (q (w 0x1eba344c6970d11 0x10cc2eb48998286 0x5340a7819c8867 0x227636586c89137) (w 0x22862cb889f8cde 0x1b8c35048a3861e 0x229e2698524914b 0x1102328c6510345)))) (q (q (q (w 0x1b82454c1330852 0x22ae2f2887790ee 0x22b624e8189033d 0x144215ac4110569) (w 0xe1c29245118752 0x22c60db8218915f 0x61c1a2889304c9 0xfc41c2836e9127)) (q (w 0x22ce2208443074e 0x67c0ce82ef1161 0x15442e948b184ce 0x3b41fb426984d2) (w 0x82429740ed87a2 0x189c33048b589b6 0x9b410e865704aa 0x21562c2856510aa))) (q (q (w 0x1c7638e87290029 0x1d243e0882b0e55 0x33406380148e53 0x12bc109819e9057) (w 0x4e4157831a8427 0x211e42386d8916f 0x170a45cc6cb0db1 0x16406f48bb908e)) (q (w 0x22fe41385c0917b 0x94c460c65f0da5 0x169c164858b0b86 0x2bc05580149187) (w 0x231e41f86d4918b 0x2bc07048c98616 0x31c41588211197 0x36c05588209057)))))) (q (q (q (q (q (w 0x167a410c82b01be 0x16ec2ad482b8ae6 0x233645d82328b77 0x21061af88410d59) (w 0x1b2c34748cf89f2 0x23462d885ee8d1f 0x1b9c331c6cb0cc5 0x23562f3825311a7)) (q (w 0x432786c30c39 0x6f40e181a08c3b 0xacc0d648d789ce 0x1b542e148d98546) (w 0x87411948db8c4e 0x237e26f845a91bb 0x9ac470c21d04a5 0x188a472c58b11c7))) (q (q (w 0x8a42ad46238c4a 0x1a4634b86908c4b 0x16fa473c2290359 0xb2447248e98b4e) (w 0x23ae2d385c291cb 0x23b63ce84c30f49 0x23be11a88590615 0x23c629681bd0a49)) (q (w 0x13a2314c5910c51 0x6b2479c52511e2 0x231c2e048f58b72 0x23e626585c091ef) (w 0xb6247dc5150b81 0x4b418d83190556 0x23fe34386d891fb 0x90a480c3790b7d)))) (q (q (q (w 0x18b433449038446 0x24160c181ac8cd3 0xc4e18982c10bc9 0x68a316c62d0cb9) (w 0x193c0d1461d8c3a 0x15162a282528c9f 0x19763bc81870f55 0xd7a483c53d08a5)) (q (w 0xa6c0d6467b8cf6 0xac415081ac9213 0x242e46385c88563 0x6b235cc6bb0d71) (w 0x6fc1224207840e 0x26e04d822e837f 0x179a117c4e108b9 0xb842f8490d8a82))) (q (q (w 0x12fe25f88f4921f 0x1a1247ac5b10be1 0x1b542df4685907e 0x98a41fc4c30c4e) (w 0x15042e149118aa2 0x1b5448ac2351227 0x2452313c6270cae 0x1b562b586dd0cb6)) (q (w 0x20a36ec5730eed 0x4ac06d4917809e 0x246639b871b118a 0x16fa48dc2c711c5) (w 0x9ec15d491d8986 0x7860f0807e923f 0x63c490c05d01c1 0xc940a788c51042))))) (q (q (q (q (w 0x7dc186418f8082 0x23162bb859e9043 0x146a484c2a71211 0x8d2491c5e310ee) (w 0x11d42d0484f909e 0x246c05b8918924b 0x172429c840304ae 0x1b2c33086d90b82)) (q (w 0x5d432b86590dae 0x15ac0208325029e 0x63a32bc21d0522 0x8d4053871b0276) (w 0x60c3d5821d0cae 0x1fc42618779030e 0x15ac148859f0aea 0x205c30887bd08ea))) (q (q (w 0x249430688110c0a 0x63c4628792831f 0x9ac32e418f88ea 0x1ef40c788c50f26) (w 0x63e49284750c22 0x63a23ac6e30d31 0x179a0c7c9250bfa 0x98a32bc41d059e)) (q (w 0x22ac28d46598196 0x15540db82428cbb 0x178a455c1bd0baa 0x39c31d491989da) (w 0x11d4370492581ca 0x1b8643b851e88eb 0xbe2493c6cb0dcd 0x6b217cc1a5034e)))) (q (q (q (w 0x6e410b49298a12 0x24ae18c831503ba 0x24b62bb86110b39 0x6b2497c8b90d39) (w 0x17ca498c29d0556 0x21ac35049338852 0x1114261846d0b82 0x5c412146a18ace)) (q (w 0xc6a0b8c1a7044a 0x152c2f8486b827e 0xfc0208264926b 0x24e61d4850e926f) (w 0x1ada49dc4990b3d 0x11b4352851b0d96 0x24f601b80de8d6f 0x37c06e813b0169))) (q (q (w 0x6440058003006e 0x77e132826303be 0x1a862d384ed0d41 0x2cc070801f048d) (w 0x24fe20e881e803f 0x24c24a0c8230a35 0x250e18c831b05ba 0x110a4a2c53d08d5)) (q (w 0x171a4a3c40d0786 0x1a722e3c3e111fe 0x249c352469d8d96 0xc6c10682d891ff) (w 0x1aec3534927862a 0x252602988ca8d4f 0x20a24a5c0731249 0x18724a6c2970806))))))) (q (q (q (q (q (q (w 0x394071807100e6 0x1c609181110226 0x98230ec4c30b81 0x11ce17085f108e6) (w 0x1f8c40b841d0e69 0x1a7e35d869e929f 0x7606f801d01b5 0x123435dc5750b3d)) (q (w 0x183424985a092a3 0x254e0eb83188927 0xb5c16e820d0359 0x9824aac3150636) (w 0x22e436449578316 0x6b245cc5c30d93 0xb84130495985ae 0x2576275847892b7))) (q (q (w 0x223a4afc4d30ba9 0x92c112888f83b2 0x1482125c31b048a 0x90a4b0c5bf105a) (w 0x11744b1c54d0aae 0x15342ab824692cb 0x25a6169882892cf 0x2492311c6230001)) (q (w 0x48c07980f500c6 0x25b62d3896092d7 0x1cc492829912d5 0x1904089811100ea) (w 0xc52039c1230c72 0x242231cc2850582 0x254c13046418402 0x152c487495385ba)))) (q (q (q (w 0xc6416e8908921f 0x162432b496f8636 0x25ce167882892e3 0x170a44ac2ef1129) (w 0x100c2e449758806 0x91a4bbc7ed0986 0x25da4bcc57d02da 0x9824bbc55d0afa)) (q (w 0xbbc2f8897b83c6 0x219c2f5497d8b62 0x11b24bfc4ed061a 0x6fc1234981888a) (w 0x1400180d2837f 0x26162bb859c9307 0x261e20e82cf12fd 0xc324c4c4ed0a35))) (q (q (w 0x15a44b946858d0a 0x25ca4c5c2950806 0x19c24b9c403052a 0x1bb418686718ce6) (w 0x263e167830c931b 0x206a4c8c2c104c1 0x25f446c4993912a 0x12541ab49958446)) (q (w 0x16942ad49978796 0x4d416c83189333 0x1a9636586a49337 0x10f24cec1dd097d) (w 0xa7c0d6499f882a 0xce44ae49a1855a 0x6940d482be92bb 0x25362b5894c9347))))) (q (q (q (q (w 0x2696261890b0619 0xb3c2d3898d0cad 0x19cc321498d8b12 0x222e2c1888a8c87) (w 0x195a4cbc345132d 0xa5438446578b4e 0x140c25f49a78f52 0x1c4a4d4c5f50be6)) (q (w 0x225a4d5c7fb052a 0xbc244bc657059e 0x1ea2178c2230196 0x25524d6c735017e) (w 0xc6a320c96f0c82 0x17ca4aac2a7041a 0x25be25f81ad05d6 0x92c2aa84b90ba9))) (q (q (w 0x92e1548315048a 0x26be111822701a5 0x7824d8c41d1039 0x12ec28541e18076) (w 0xd1e19283468a17 0x1122286c4bb0a19 0xc9c1e944498652 0xcde1918336864f)) (q (w 0x6420c9c14f0325 0x12ec2874191829e 0x139625c84e487a7 0x13a2273c4b909cd) (w 0x5340b744e98972 0x5ce0a6817282df 0x26a287c4bb0a21 0x534447409b8502)))) (q (q (q (w 0x144625d89388503 0x1342436c60d10d9 0x51c0bd44d18966 0x51e0a3817c82f7) (w 0x13e20bec31d067d 0x15ec422433f896a 0x211602688ac89f3 0x117a117c579045d)) (q (w 0x15fc2f3488f8b0e 0x21962c58864915b 0x22aa32bc5890cad 0x16244d848ab8566) (w 0x185e2c586169273 0x235a459c3231165 0x6ac0b844b98972 0x1a8624186a082e3))) (q (q (w 0x2352449c3251125 0x15dc4bb48d58b16 0x25de2b389a491af 0x25fa4c3c58d130d) (w 0x162444b497f8b0e 0x9a62d88268912f 0x20a2c14502b5 0x186c000415b8c42)) (q (w 0x630f80008c37 0x68a046c6330119 0x19e41af41a38c9a 0xd7e33f835e8c3f) (w 0x1522310c6bf0a91 0x1b8c31f45498d82 0x188636b86208c67 0x2322a4c6cb0a91)))))) (q (q (q (q (q (w 0x19cc31e408d8d2e 0x186e368861a8c7b 0x187a0d1c6d10345 0x1b0c324461f8da2) (w 0x192636186768c7f 0x18c2000c6af0001 0x1a5434946318d2a 0x56e34a815a8c9b)) (q (w 0x521b3c3670029 0xc9400a43238646 0xca61948014864b 0x521b1c3630029) (w 0x1d9c00a436d86da 0x19de3e280148ce7 0x5233cc7d10029 0x1f0400a467f8faa))) (q (q (w 0x1a563cc80148d27 0x5234bc7810029 0x4c1b740158e1a 0x26004836e8027) (w 0x1122007c00f06dd 0x54404d436f82a6 0xca60a983288137 0x19da224c73b0ce5)) (q (w 0x1d6433c46738e9a 0x19e63ae867e8cef 0x1a5233fc7490d25 0x1cfc34b46938e86) (w 0x5638180148d2b 0x1a8234bc57b1155 0x235c41846a18b0e 0x1afe45083108d5f)))) (q (q (q (w 0x265a360c2cf1145 0xa4438c46c38096 0x4c3e646cb851e 0x1b464018009001e) (w 0x12841e5833506b1 0x33406383228daf 0xc44313866c8dc7 0x29c2b8828f0806)) (q (w 0x33406387cc8e07 0xb1c05f82548e1b 0x18762b3861c8e87 0x1d3626a83c70a49) (w 0x1d662108425001d 0x1d7627281c70bad 0x5ca3b3c1d90431 0x1274422819d036e))) (q (q (w 0xaf412247818312 0x6fe2aa85b9037e 0x8742cb88830469 0x225413142bd84da) (w 0x1f0644f830a8f33 0x1f16138828f0d7d 0xb3c3e0c7c10b2d 0xf2c25783568fa3)) (q (w 0x17cc0f382f48fab 0x1e1a441c5b111a2 0x1eaa44fc78d09da 0x228a455c2cf058e) (w 0x228440c48a383ee 0xc941aa48a184de 0x235e06380cd0dc6 0x15ec1118163048d))))) (q (q (q (q (w 0x6fe2a581be932f 0x269614882950e0d 0x217a3aec75d0ba5 0x1862b6832f00c2) (w 0x67413082e90501 0x13ec24b82b7033e 0x252c08942e9830e 0x252e08980750222)) (q (w 0x213e10e884f0c51 0x11224d8c2c704d6 0x1a524d9c0cd018e 0x11ea4dac0cd018e) (w 0x26e627d89b7830e 0x26762fa81b91339 0x25624ddc2e50631 0xc6c18a81ff0416))) (q (q (w 0x26f616e831892b3 0x5c411280270485 0xc5434b81d9035a 0x22320b8c24b0636) (w 0x92e2ec85d7037a 0x5c2446c5b10be5 0x6b20b8c2a90af6 0x176a105c20b03fe)) (q (w 0x88412a49bf8aaa 0x27061c584e48443 0x175a4e1c5b50bad 0x13b423549c58716) (w 0x130c22949c7888a 0x12dc2e088049393 0x169c30e44b78966 0xa2c2d585c2900b)))) (q (q (q (w 0x73c0e885e49397 0x27361118244839f 0x7360e881cd1301 0x14b24e7c69f0d99) (w 0x111422949d189f6 0x2756161830a93a7 0xc8a4ebc9070b81 0xe2419b49d98056)) (q (w 0x27660a689d893b7 0x23422d7c5af0bc9 0x1ac419f49dd8a02 0x1926324867a8d63) (w 0x19fa33dc28913a9 0x1f740098009001e 0x17ac29c85e893ab 0x17ae18788670bd3))) (q (q (w 0x1b42433c8ff0bd1 0x24bc22949df8b66 0x13341b985bf125f 0x232447543738ace) (w 0x27862da85d49193 0x1aa24f1c00f13b1 0x23dc18546a98cd2 0x27962c585e491ef)) (q (w 0x80610682010359 0x8360a8814d0485 0x9524f3c555048d 0xc424f4c66b0cbe) (w 0x242e14984cb1216 0xd52023c04706ad 0xdba1bfc37f066e 0x841a7436f897a)))))))) (q (q (q (q (q (q (q (w 0xcdc1a749eb86ae 0x27b619b8350869f 0x17c24f7c50111e5 0x255a4f8c50305e6) (w 0xe8c1e942ed85da 0x7360e6830e92af 0x94a0bec03302f9 0xb162c782c502ee)) (q (w 0x11ea187c4971371 0x26e62ef8479031e 0xc9a4f9c2910b81 0x183c2d049f58132) (w 0xd34221460f8956 0x100c38249f78b42 0x112430280ab0eee 0x36c06f804b13ee))) (q (q (w 0x1dda4fbc3f9003a 0x1c1420189f9906a 0x31406484491292 0xeec22049fb93ee) (w 0x20ba4ffc42713fb 0x1de2417c4ed0b4e 0x1ddc261882f1096 0x108c21e840907e6)) (q (w 0xd441da83c30012 0x1db43b589ff068e 0x16842408499094a 0x9ac2b887630c22) (w 0x38401480b30ebe 0x32c224876100a6 0x1dcc3b880c50192 0x1fa417c9fb10da)))) (q (q (q (w 0x212e08d811903ca 0xf0c00989fb8846 0xda44fd4a018776 0x10ec302841293f7) (w 0x280e009842713fe 0x1b72502c26b0ec1 0x1db4322893b103a 0xa3c186897f0cd6)) (q (w 0x21b43b981f70252 0x111431086e48dbb 0x1db43b585a7103a 0x12642528777043a) (w 0xb7c2d089470ec2 0xb0436e87630c22 0x1d8c308831885bf 0x1fc0ed876104d6))) (q (q (w 0x162416f81170cb2 0x10a43b48779079e 0x280c1b0884b082a 0x1c143af857113f6) (w 0x24c05580ad1402 0x16422486f30122 0x7406d80df0096 0x268a08bc771105e)) (q (w 0x248a16fc23110ba 0x1b762c384ed0b4e 0x1b743bc89350b39 0xb7c15787770986) (w 0x21b43b9821703ba 0xc640dc81ed0902 0x1dac24c876d062a 0x105430885a1094a))))) (q (q (q (q (w 0x109428685f085bf 0x1ddc26186dd0ef2 0x7fc10589a104fa 0x1cec3b8841505be) (w 0x120418a886d0ee6 0x12643b6831903da 0x18442d084a50ed6 0x102400480b48417)) (q (w 0x37c080808f1346 0xf0c1a6821701c2 0x110421e83cd0776 0x168418c81b90416) (w 0x21b43b88611062a 0x253438241018462 0x24444d987691292 0x1b94412861c8417))) (q (q (w 0x1294447876b05bf 0x82c49d859f0eda 0x17f43bc85a7059e 0x1dcc41a87770522) (w 0x78c2f8420b90da 0xf435081910ef2 0x1dac130826302ea 0x12942a585510eda)) (q (w 0x82c2d0859d0932 0x1d8441a87770522 0x1dcc080876304d6 0x40608b871f10da) (w 0x82e08089850ebd 0x130c30e83050a35 0x231424084a50ed6 0x1b9437488250d72)))) (q (q (q (w 0x169c27682cf111e 0x18443bb87790ec6 0x1db410586050bfa 0x4043af85771276) (w 0x45c38f886d0ee6 0x26cc502875e8203 0x38406f820b8162 0x1c14379894900b2)) (q (w 0x82a417c125024e 0x82e06f80e11292 0x20c24c83ab068d 0xa4011835906a2) (w 0x212e02c89b3019a 0xd4404184a513b5 0x112401f803906ae 0x1d84135875f0166))) (q (q (w 0x38406f808f1096 0x10aa425c3cd00b2 0xe14221843b0bfa 0xd4419b836106ca) (w 0x1ddc4b987789223 0xbea491c6050bfa 0x167217bc2f70352 0x15dc17b82fb8bfa)) (q (w 0xbf4126826b0ebe 0x1684252876a926b 0x100c491897712e7 0x1da43af856b0522) (w 0x82c38289b30166 0x21b43b980e101be 0x1ddc38f882f0582 0x40449a8761106a)))))) (q (q (q (q (q (w 0x25dc3b5420b822e 0x2ac0ef89a512a2 0x36c4fb822b015a 0x14c02589b30892) (w 0x21b43b9873b0416 0x1ddc38f882f0582 0x40449a8761106a 0x212c37981f7022e)) (q (w 0x1da2105c86d0ee6 0x1c143bc8777129a 0x250c17088350ebe 0xb0439d8771125a) (w 0x194492482f8c22 0x1c407a80f30836 0x1c609186430c7a 0x18403886df0b91))) (q (q (w 0x7c40fa80bf079e 0x100c26181230ade 0x1d9439c8769014e 0x1c7c43687730ede) (w 0x1684252876b0582 0x1c143af8761050a 0x7b4417831b13f2 0x18638f87630c22)) (q (w 0x13b42d388bf0bc9 0x1ddc17284c30ef2 0x15bc03088b71262 0xb0439d87710ebe) (w 0xc6c14284a50ed6 0x7b441787610b1e 0x1db443687730e3e 0x1d8c30885a10932)))) (q (q (q (w 0x1863b18611130a 0xebc0f280390101 0x21422080df00e3 0x18437983cd00b2) (w 0x1863b1861103da 0x8c1c680ff00dd 0x3fe04180850376 0x110c07080df00e2)) (q (w 0x1c61e680590882 0xd440ddc3a7068d 0x7c604784490052 0x7c4001803f1221) (w 0x18ea0f8c0e101be 0x16a42d5833b02ee 0x198c2a483e904b2 0x1c1405380730d1e))) (q (q (w 0x6bc0098371081e 0x1b743bc82db084a 0x1ddc3af84c3043a 0x1ce43b885730aee) (w 0xb0439d876f0eca 0xfc41fc8415088a 0x1ce1e7856d0b1e 0x24b44d9822b03bd)) (q (w 0x2fc03941df8e76 0x77c3b0859d0ed2 0x7c4029804b0892 0x1c7c3b984410886) (w 0x1dac24c876d0902 0x1c437985a1094a 0x34a038c86d0c22 0x16742a585ef0eb2))))) (q (q (q (q (w 0x1b72039c61105c2 0x1da43bb841d0986 0x23c0398779106a 0xd3428680e101be) (w 0x1dc403883bb0786 0x120438f886d0ee6 0x12943b584990eda 0x1972038c6110b42)) (q (w 0x2d2039c4c30b4e 0x1cc4fc41df9306 0xb943bc858709da 0x1db43b5806100e2) (w 0x16842408499094a 0xb0410587630c22 0x21b43b981170202 0x1c61f5876880c3))) (q (q (w 0x18603081018eea 0x45e02980b301c1 0x223c30285a70eed 0xc3433586450b3a) (w 0xbec3b68779059e 0x7c643687731276 0x168427584810a35 0x1ae43bc85fd0be2)) (q (w 0x25dc36d82c1059e 0x1dac26184030b92 0x7c42a5855d0aea 0x20d40fb8777052a) (w 0x1d8c080886d0ee6 0x1c140a086f30286 0x484099871f0276 0x7d6216843283e3)))) (q (q (q (w 0x174a030c1f100c1 0x150c2e341f189a6 0x18442d0420b8a7a 0xd3602580de85cb) (w 0x17fc2ce43718192 0x130c49785c8871b 0x1dca1d7c56f0522 0x1b92219c76b0912)) (q (w 0x3822a1c5a711b6 0x181c2ce458f809e 0x1aea2e3c7770ae6 0x32406f44a5894a) (w 0x17a2303c045025e 0xd4070465d89da 0x5a422e466381b6 0x130c4b644d789ae))) (q (q (w 0x212e0f3897a905f 0x166a45fc3ad0a19 0x161c48c448d891a 0x11142b389c88b37) (w 0x21de43b851891b7 0x14ba488c5ff0be5 0x15d42ce49198796 0x24b624c85a09247)) (q (w 0x24be222848308a9 0x1b1249ac3cb0881 0x144465494d8cbe 0x25ee25888c492db) (w 0x12c44d9c5fd0b41 0x91411389d89393 0x21443b249db8482 0xc2447d85e493ef))))))) (q (q (q (q (q (q (w 0x18bc33686e50da6 0x87413582910c42 0xb242d38321063e 0x27e6099843c91f7) (w 0x114a4fdc3eb0f7d 0x10ea4e7c597139e 0x280e09e8a01879a 0x2816283834108f1)) (q (w 0x17ba503c1650481 0x4cc0784a0989f6 0x10942fa40f18276 0x8d2506c5011417) (w 0xabc2ec4a0f814e 0x284e02e80dc9423 0x1d921a7c9eb069d 0x16c44f849eb90f6))) (q (q (w 0x18bc32a823493e3 0x285e23a8452942b 0x2866097805701ad 0xc2a50dc4b10ec9) (w 0x169c4324a1d93d2 0x223c47f846a943f 0xc76190831d09da 0x1f1c2cf849b0ec9)) (q (w 0x114c41185188f8f 0x23ee2b588fa9047 0x167a24fc49f0b41 0x9ac11a4a218902) (w 0x8d2511c21d0ad6 0x15e40f84a25851e 0x289e1f587ca83e3 0xd14223818908f9)))) (q (q (q (w 0x28ae10e86209453 0x10ea516c21d0469 0x134c4f04a2f8786 0x28c627d852493c3) (w 0x1b5a519c1d90a55 0x12a43b246d780a6 0x28de0e484e6946b 0x10ea51cc44708c1)) (q (w 0x15e44af4a3b884e 0x28f6164830892bf 0x28fe21085b707ed 0x20da520c05d06ad) (w 0x162c47d4a438192 0x1f3c3e487ad11f7 0x181430686110fa6 0xa4c47c4a458bfa))) (q (q (w 0x291e164825491f3 0x27de4fd89f70f95 0x169c3e48a210639 0x15dc3e385770f9e) (w 0x1eb43bf858b0592 0x18343088a450fa6 0x1e5c4fb85fd0c0a 0x168218ec9fb0f96)) (q (w 0x167a3cbc60d095a 0xef429647c78936 0x27c62fc89f093ef 0x672510c5050a4d) (w 0xf2c1ac4a458312 0x292e0c3819c9493 0x1f2a1a6c0cd0699 0x36a4fdc9fb0d76))))) (q (q (q (q (w 0x28d44fd4a4d8276 0x21f6304887c93f7 0x20da51ac2e104cd 0x29460658a4f80ba) (w 0x191432b87270eca 0xa442d3861d0da6 0x17f43d687c90fa6 0x286c2d082e50c1a)) (q (w 0x1efc4f585770efe 0x1f0c18e88350f9e 0x1c9e3df8a2713f6 0x3723bfc18704c9) (w 0x10ea010c0210052 0x15f412347ad882a 0x2b412347c38446 0x37a3e4c57d02ca))) (q (q (w 0x10944ee47cf80ba 0x27760b287c28fa7 0x18041b083bf13dd 0x27be0ee83d293d7) (w 0x27ee0b282250485 0xcda437c1f910dd 0xfbc1af4a1b8052 0x111c42b4a2786fa)) (q (w 0x14dc298825494a7 0x28c05486228a63 0xeec1e1800e8a6f 0x295e13b81ac94ab) (w 0x29662eb85d3038e 0x1432529c49114a5 0x254a1d8c1e90762 0x6a415d45558aaa)))) (q (q (q (w 0x126c46242bb834a 0x296e43d873892a7 0x15dc52d4a5d8ae6 0x2986258873894bf) (w 0x25e2531c4b1033d 0xb0432c49798166 0xa5409287c094cb 0x646239819094cf)) (q (w 0x11ce0c280cd04c9 0x1d4a4cbc0b3132d 0x1740d04a6987d6 0x29b6092830a94d7) (w 0x95a530ca610b41 0x2974534494d929a 0x103427285d494bb 0x29c6098831494df))) (q (q (w 0x2592539c4fb11e9 0x11b24b2c1650952 0x297c534486790ce 0xa6c4fd4a5f8e8e) (w 0x14044fb4a698afa 0x29d625882e493ef 0x29de39c83eb0ea6 0x29e61f58a610ea5)) (q (w 0x169c31786d30c39 0x17f4306875b0ea2 0x1cf42b5814b0292 0x1cf414883cf14be) (w 0x1d4c53b874514be 0x296a0a4ca7907d6 0x1d4c0a4874b0aea 0x29743ab414987d6)))))) (q (q (q (q (q (w 0x17406c41498292 0xe861d084428297 0x298239ec2cf0615 0x61c4dc82610bda) (w 0x15342a887390962 0x160c3a985910e82 0x16343a785890eb6 0x160c3a98a5b0292)) (q (w 0x21d20a4c7470292 0x1d0620887398276 0x1d1626c83c70a5d 0x28da3a3c8ff0b35) (w 0xe1450d438f871e 0x1d3e2fc8a728e97 0x20aa3a8c57913c1 0x12cc51347538932))) (q (q (w 0x1d6e2be89fa8eaf 0x1d0a4dcc483138d 0x16c40df47438b22 0xdae1b589ea837f) (w 0x1e024b2c57d12c9 0x161415e47818006 0xdce1ba8372857b 0x1f12105c5350415)) (q (w 0x15fc3e845358aca 0x1f462c288a08f8b 0x275a360c57f0d81 0x7cc48548a18ace) (w 0x1f2611387c89217 0x1e024dcc5871371 0x159415e4781809a 0xd54014837e857b)))) (q (q (q (w 0x1dd402d86fc938f 0x219e2c3886693af 0x23424f0c01313c5 0xf3422149e38bf6) (w 0x6840eb820693d7 0x81e0b2875b033a 0x1fe22a2c54508d9 0x255a4fdc5830b1a)) (q (w 0x16c42ad4a1b83ba 0x136c15985d8944f 0x296e1c184e4946f 0x297600580030169) (w 0x1eaa2c7c0b30b1d 0x1e6a52fc57f0b0a 0x1f82530c5830b0a 0x29ce53087a70b22))) (q (q (w 0x1dfa494c4bb1251 0xe8421e4a778aa2 0x29e620885da8743 0xc2253dc2e71265) (w 0xb242c5821d13d2 0x7940e28a5693d3 0x46c4398103020a 0x94c01880c2838b)) (q (w 0x20e42cb40c384aa 0x1b8637085e883cb 0x11541bc84c70c75 0x1821bcc14908ae) (w 0x13842e948398f9e 0x52449248738eba 0x25ae0a4896a924b 0x186a000c1490001))))) (q (q (q (q (w 0x524311461b8292 0x56e0a4815a8c47 0x252a328c1490ca1 0x524329494b8292) (w 0x193e0a4864e8ca7 0x18ea0d1c1490345 0x52429b463b8292 0x14de29d890c8293)) (q (w 0x1fe2253c4a70b3d 0x2bc3e6453b893a 0x192c0a3490d8156 0x56c328464b82b6) (w 0x29f653b87c694af 0x111c0c3849108f5 0x29ae2588a6a94ff 0x65a540c57510f5))) (q (q (w 0x120c4334a8382ea 0x5ea433c44509da 0xd7a0bdc64f0c7e 0x24c4435435f8c46) (w 0x7240e381088c47 0x18fe0a789048393 0x8cc11a80190289 0x5ae0b582a4828b)) (q (w 0x13cc2f183930a31 0x1b3435c86c50c8a 0x6940d482b88727 0x21ae0e8833e8c9f) (w 0x99c3cc817f11cd 0x100c053891491cf 0x283a482c8251122 0x275248ac571051e)))) (q (q (q (w 0x23c0704a8587d6 0x12c43b84a8781be 0x117e2d3845e9513 0x165a039c4ed00e5) (w 0x18ea45cc5a71172 0xce44dc44cb8996 0x2a3624c82e49517 0x1b0249ec03d1279)) (q (w 0x2ac1924a8f824a 0x4de09b80d9015e 0x26de25e84bb136d 0xd1a548c0cb106d) (w 0x9bc51e4a93807e 0x2a560a08218947b 0x8e08380230209 0x1ca42cc8590611))) (q (q (w 0x5243ab40738906 0x1704475817909ee 0x238c2f28865046a 0x197c3228891104a) (w 0x874184866b0cda 0x15c42c382c904d6 0x9820a4c2910b4e 0x1e8c2cf84f78aa2)) (q (w 0x1fa23abc2c10592 0x15842cb46bb8d76 0x16a41fd85be8fd3 0x200e1f58802952f) (w 0x2a6654089c701c1 0x51254dc5a70b81 0x87411a82550116 0x23e430e817904d6))))))))) (q (q (q (q (q (q (q (q (w 0x169c2b5829111ca 0x2094376862d0cd2 0x2a76164845f0dca 0x11ec3d1817511c9) (w 0x12ee25e84bb136e 0x1a8422f81750ead 0x19a425d87f50b0e 0x187436986450dbe)) (q (w 0xa442fe880b0b4e 0xb943da88c50f16 0x20ac403860d0ffe 0x2a2435d87710b42) (w 0x146c180888e8977 0x209435986e90c3a 0x130c35188a50d4e 0x2a7225ec5a709da))) (q (q (w 0x22c52b46b38b0e 0xb0c2d740198032 0x16a41f785be8117 0x6ce0d9863a8d77) (w 0x20723abc5a70b35 0x1dc62af857f03ca 0xa4c3c5c1f30611 0x1ed60f7863a8f47)) (q (w 0x14623fac1a30c8d 0x209426485bf06ea 0x146636686b90d8e 0x223a2dfc7f5028d) (w 0x12ec40147f5928a 0x104450844bb8fba 0x14f423647dd8c16 0x74c0ea846c8fff)))) (q (q (q (w 0x30c000863483a7 0x30e2bc845c8003 0x17020eac35d080d 0x16ac2e0435d899e) (w 0xd76149835c880f 0x101a267c60910e9 0x182c18d44078512 0xb8413146358552)) (q (w 0xb740a781ac9007 0x12ec131826505ae 0xb761118264829f 0x201e09981410de1) (w 0x1342405c1430c69 0xd6c0ea44d186fa 0xd6e099870083ab 0x17ca10fc21f0c5d))) (q (q (w 0x2e4046481d85c2 0xea4292408d81c6 0x38e28489e28173 0x8824a2c48b08b5) (w 0x13840b740bb8176 0x886223894482df 0x6b216dc4bb05b5 0x12ec13441ad8976)) (q (w 0x22ce25d88b284d3 0x23f216cc4bb05b1 0x12ec15848fd8976 0x242625d89088563) (w 0x23ca498c4bb1261 0x12ec4a148f38976 0x249e25d89269287 0xa02320c4bb0c81))))) (q (q (q (q (w 0x12ec44a42818976 0x251625d899a912b 0x23624cdc4bb1341 0x12ec4b748d98976) (w 0x265625d899492df 0x1e624c9c4bb1325 0x12ec17447998976 0x2625d800885d3)) (q (w 0x25620b8c4bb02e1 0x12ec12549598976 0x3e25d800e8497 0x1d62009c4bb0025) (w 0x12ec10047598976 0x268625d8a588403 0x2952437c4bb10dd 0x12ec10349b78976))) (q (q (w 0x71625d81c4840f 0x188a4f0c4bb13c1 0x12ec31f46238976 0x12ee25d88e68c7f) (w 0x5c2320c6130c81 0x5c6154857b041a 0x10e42e983cb14b5 0x15ec2fd85b109f2)) (q (w 0x284602c883691cf 0xb6a02dc05b06a1 0xa9e18c831b054e 0x81448482db0629) (w 0x2922153c2a703f2 0x10e2484c05d095e 0x12bc1e58a490e96 0xc6c10282da94ab)))) (q (q (q (w 0x4c2244a57862a 0x21bc18c4a598012 0x16d45374a8985b6 0x1a5c437824b14d2) (w 0xaa431a887103f2 0xb5c43746358af6 0x26f2537c31b062a 0x29bc14f899b10de)) (q (w 0xbce17981ac9337 0x26f62bd89951399 0x25ba441c2251105 0x5741c584e513e2) (w 0x90443185d71106 0x15ec2d88a07048a 0xa442e4496f937a 0x28e62488a3893e3))) (q (q (w 0x8cc0a281b10611 0x2a7614a870494df 0x1f5254fc13b1241 0x5341234aa180ba) (w 0x4ec1ad414d82a2 0xd6e0f681a082a3 0x2a22551c603054d 0x180c52b829d0556)) (q (w 0xaae2fd843c853b 0x6b2443c0cd110d 0x1c2a52bc1fd0412 0x240a544c1430276) (w 0x17ba552c57d02ca 0x2a9e1a383a70752 0xb8a25dc8950975 0x140c2954aa989d6)))))) (q (q (q (q (q (w 0xe0415188d914ae 0x16c426c85d30baa 0x1ec0214aab8af6 0x7d44b7407b8302) (w 0x12741a3496f8af6 0x10c41a88359007e 0x3a40e24aad884a 0x2abe111887e838b)) (q (w 0xd541a884a914b5 0x55c1194a5b80ba 0xa1c3284157851a 0x8ac3bf4145828a) (w 0x10c428688d09563 0xd541a8849d0776 0x13ec10485269567 0x3c52c4527892e))) (q (q (w 0x2ad6111877e94b3 0x12743bf855710ad 0x2ade0c382608eff 0x68231ac60b0c69) (w 0x59453484a910de 0x71606281c49573 0x29c418d820505b1 0xa7c437894494e3)) (q (w 0xa7e3058a71055a 0xab62bd820d0c69 0x65a0e2c0110389 0x29fa538c8d903b2) (w 0xa7a529ca530a22 0x21ac184429f8266 0xefc21f486b8bca 0x13d428d443f8c12)))) (q (q (q (w 0x1dfe449877e9577 0x36a449c0b1153d 0x1f3255ec0cb0266 0x2602067c0d1019e) (w 0x3463c6889f097a 0x26d2288c51108f5 0xb255fc13b12da 0x2252016c2a5071e)) (q (w 0x2b0613081970372 0x203435188250d5d 0x111430084eb08da 0x27ec3fc85f30bee) (w 0x2b040ba818704be 0x1440b182470482 0x27743f682230e1a 0xf0c19983508d47))) (q (q (w 0x264e38689929587 0x1972538c23d14e1 0x1824406845508ea 0x11142ed85d70982) (w 0xcb4032885e88eb 0x58c4c944018802 0x1f322edc75502ba 0x2b4386885f90fe)) (q (w 0x3443c349938166 0x284c056885e81a3 0x262c40989970e1a 0x1c5c52887330446) (w 0x1b4242fc3eb1126 0x109455684210666 0x2484509870d0d46 0x224c38b805d0eaa))))) (q (q (q (q (w 0x264e11189928d47 0x6fc12082850d45 0x217c40a85db1326 0x6fe44983eb05fa) (w 0x50c06f81170e19 0xfac02e81bf0f72 0x2afc06f41bf92f6 0x1df44c587070276)) (q (w 0x272439082e50f26 0x17441e8a510962 0x6fe1f581bf0f1e 0x18722edc161045d) (w 0x3243e646a3905a 0x13fc23d482d818a 0x217e20586d089ff 0x2ab625781fd0341))) (q (q (w 0x293c09981171059 0x2b16213843e957f 0x10e2563c92f0ff1 0x18240f84ac98bf6) (w 0x134c251845c9597 0x2b3e11781ac959b 0x1492568c1f712ed 0x6741a3838708ee)) (q (w 0x12bc1b58337007e 0x18044848aa10796 0x50437e8ad1101a 0x17450989211306) (w 0x1e9c163844b0b7a 0x12bc4424ad38e66 0x24f2442c05d1542 0x7b437e81970282)))) (q (q (q (w 0x2214406897715a2 0x2b4c05680b30f9a 0xb1c092898b102a 0x1ccc02e87a7052a) (w 0x224c38b8403157e 0x20fe41f880c95a7 0x169c49f88850dca 0x1f3c543881501a6)) (q (w 0x2b4c3dc81431546 0x1ccc02e87550f4e 0x224c38b8403157e 0xd1c1c38a3095a7) (w 0x12bc1b58337007e 0x18044848aa10796 0x50437e8ad1101a 0x112c2de8a131242))) (q (q (w 0xf8434683e89463 0x29541958339082a 0xf3c30089091542 0x2b1a346c09f00ba) (w 0x7b436c88450d3a 0x203426189770b92 0x28c405687cd0d1a 0xb1c092898b102a)) (q (w 0x1c5c20180bf052a 0x20fa346c44b1126 0x24fc49e86e50426 0x2a1c40a87cd0b4e) (w 0x1a343dc81431546 0x1e9c569815502c6 0x1ccc02e8a730eaa 0x224c38b8403157e))))))) (q (q (q (q (q (q (w 0x209448982588427 0xc34335866d0cbe 0x7b414a82c7024a 0x6740d087b902ea) (w 0x1fb40b284a91572 0x29cc3aa84030426 0x2fc449871700ba 0x84e3d38abf0e66)) (q (w 0x1a3640a85fb11e9 0x7640ee87f9130e 0x7dc0ce8197093a 0x2ab437e803d101a) (w 0xa1446c8141135e 0x9045098921048e 0x1c5c092805d0eaa 0x1fe241fc7331126))) (q (q (w 0x65c24e81ed12fe 0xa1446c8181033a 0x285c32e49138eaa 0x12745224a17888a) (w 0x90c26089be9463 0x1fe420e8913142e 0x17741f449bf9462 0x296c22983390d32)) (q (w 0x174c20a83870982 0x17ec27c88e70eba 0xf644df88150b62 0x49422583cf07f2) (w 0x203439988930e2e 0x28c43fc8445110a 0x20fc05680b30f9a 0x13e61f5805d157e)))) (q (q (q (w 0xcb4197839b06bd 0x44c1f085ad07d2 0x214c310868f011a 0x1b9c375821b0c86) (w 0x197412186ed0dca 0x4941e7841d1226 0x28c43fc8445005e 0x44c03a896a811b)) (q (w 0x105420086330c6e 0x17d437e866b0cda 0x7b40ee81fb061a 0x72c0c0819714e2) (w 0x4943aa828511b2 0x1d6444141fb813e 0x7ec4218243081a 0x27c04688150bf6))) (q (q (w 0x1f34442880d09f2 0xb1c41f80ad0166 0x29cc18e83cf05fa 0x2fc449871700ba) (w 0x20c43d38abf0e66 0x2361f582131026 0x10aa0fdc1430c69 0x10e419b83a706ca)) (q (w 0x18244848aa10796 0xd7e19c83e8865f 0x19ac24e85dd06fe 0xe6e4bf830d0ff2) (w 0x2424197840d066d 0xe8c1b089ec865f 0x65424e81eb0a16 0xf401f803906fe))))) (q (q (q (q (w 0x91411289af035a 0x1bf40fb839b050a 0x1d5450989210282 0x224c38b812500ba) (w 0x10742ef816302ba 0x2120cac80d0e66 0x5041e687cf0072 0x1740f681f70dfa)) (q (w 0x1694127862083d7 0x197423a85eb0dca 0x11d622284ed10ce 0x13e624e8345138d) (w 0x93c31083271331 0x11d42f586e50812 0x111427688670cba 0x7ac27c87f906de))) (q (q (w 0x2b411e823b0f9a 0xbdc197880d032a 0x17453985df083a 0x4943d382c7017e) (w 0x1c5c3aa81fb0f72 0x55422587331126 0x2aac19b41eb82c6 0x25aa11dc5fb1212)) (q (w 0x115c262824f87ba 0xfe43fc8445125e 0x105420d88e701c6 0x38e0e5844b07d6) (w 0xde41bf84450a75 0x1d407380e50672 0x38c089811107d2 0x18cc2ee86370d36)))) (q (q (q (w 0x72c186866b0cda 0x1bf414288d903ee 0xf3c490814112de 0x7ec3dc812500ba) (w 0x2afc39988930e2e 0x8ec40685fb0b62 0x1d61f587550896 0x210c431840d09c9)) (q (w 0x17ec11d8075047a 0x5740b181eb102a 0xf3c225808d02aa 0x20c405f8a73063a) (w 0x204c0fd87b9058e 0x1ccc3d387550426 0x86203ac3eb157e 0x22144b18207045e))) (q (q (w 0x2cc0eb87cd11b2 0x12a441f819d0342 0x1d43f681650f92 0x20c440981fb0f72) (w 0x6fc55f805d0426 0x2b3a03ac3eb0eaa 0x75c46c875b12c6 0x12a4046c19d0342)) (q (w 0x1fb4071c16500ba 0x1d42b4856d1026 0x1a4a03ac3eb0eaa 0x12452140e5818a) (w 0x446483891c81cf 0x44e05882b10481 0xd841cf833706b1 0xcac1ac41eb86fe)))))) (q (q (q (q (q (w 0x59444d808c840f 0x84e0fb8986811b 0x67203ac97b00e9 0x73c55d421982ea) (w 0x11b412885e4845f 0x1a6445286450c5e 0x130c22284ed125e 0x15042f2423d8b4e)) (q (w 0xde64db843a84a3 0xd4a20dc04d1461 0x27bc4ab8361066e 0x21141a2847f03ba) (w 0x6b21a9c04d0312 0x914120822502ba 0x132426544578562 0x1316062869488eb))) (q (q (w 0x4a10cc1550431 0x2442264c40b081e 0x86411e44cb85ce 0x3463c6878701a2) (w 0x4ec4a48a870d29 0x7b41da89608433 0x9c0148a6b06b2 0x4cc4908a87016a)) (q (w 0x1c1c201898b0e42 0x130c06887810432 0x1742c883cf0f0a 0x1df43cb878d0ad2) (w 0x1e4c2d384b105ca 0x3461f5878f1392 0x7b420e83b50dc1 0xfc0cf872106ae)))) (q (q (q (w 0x8643e7893d0192 0x25d211ec05d0276 0x209411e8707134a 0x1e1c44f845f0dca) (w 0x169c16480d112a2 0x1e3417287930efa 0x1e5c25889c90ad2 0x1e3c3bd8591107a)) (q (w 0x1d60df83eb00ea 0x34629083950a35 0x6fe3aa89931379 0x2b3402880490651) (w 0x5943e484a3011a 0xe564c18020847b 0x2b22285c50713c5 0x16c42e9875d0706))) (q (q (w 0x14ee207885e8a43 0x17ae21084250da1 0xd541ac839f068d 0x11ec4f7819e873f) (w 0xcd415246218682 0x29ba31ac4a902ce 0xe7a31bc6710c5a 0x3340b383351496)) (q (w 0x1a4e02e84a90e1a 0x3ec07583790f99 0x2460488133015e 0x19e2072c0c901c9) (w 0x64a07dc0c9018a 0x6840ce819383ae 0x245442389f086f3 0x982370c5710806))))) (q (q (q (q (w 0xfec31d46eb856e 0x27dc1a343fb87fe 0x2a84459890887ff 0x108436847598796) (w 0x20f624d85a08eb7 0x37c54380cd0ce5 0xa7609f829c8ce7 0x2074487817f117d)) (q (w 0x217e2a8854b12b6 0xada441c1550471 0xade13082291252 0x1b4245fc4a91451) (w 0x1b42473c409081a 0x251c21e89ff0812 0x8741358a46920f 0x244e24e8a4a9223))) (q (q (w 0x24a64ff84230da1 0x109421084e30da1 0x104409d82ab04d2 0x2342134c7550976) (w 0x4cc48342ab8a0e 0x2346167865c89c7 0x24a2483c1f712fd 0x138e09984e3128e)) (q (w 0x22dc15781f90495 0x92e0ec824a855f 0x16c42f883ad1119 0x255e2048a589253) (w 0x14da4b0c5711455 0x11824b7c21b1322 0x5be2bc845b02de 0x1182157c411055d)))) (q (q (q (w 0x1f320b6c33502da 0xd4e05980ad06a6 0xcc44f083bd0a5d 0x117422d85b30402) (w 0x25fe1148260877b 0x264644d886f033d 0x257c3a885530779 0x226a1dec4d30af2)) (q (w 0x59c51c475180ba 0x1944b5489b866a 0x144423e406581ea 0x25ae1a0847e8a23) (w 0xef24c9c3bb0da1 0x120c40643bd8942 0x26f61368a2c9333 0x237a26dc4db0a4d))) (q (q (w 0x13427c45278662 0x13e62828524809b 0x255a282c9b10e65 0xbac17948df928e) (w 0xbce28688f485d7 0x37a4a0c941125d 0xe0c3ae49578196 0xbce49482f28ebb)) (q (w 0x24523aec75d0ba5 0x4ec4cf49bf843a 0xd642388350933f 0x23d421086d10786) (w 0x11c62fd888d1252 0x27aa47ac75b0879 0x49c38b86fd0822 0x277a4f0c121024a)))))))) (q (q (q (q (q (q (q (w 0x10444a385d70742 0x24a43ad49df8276 0x193c26f89a10be6 0x15e43aa88430ba6) (w 0xc9a3adc5fb0b62 0x8d204ec09d07ea 0x216610e82c910b2 0x3924bcc22312f1)) (q (w 0x15d424640e58196 0x1f4e2fd87d2891b 0x1d124d0c60314f5 0x157c47447458c12) (w 0x1d06304874091d3 0x280205dc5910175 0x162c48849e38282 0x5b62be816c9223))) (q (q (w 0x26224dec5651379 0x161c0394989890e 0x12f624184bc80e7 0x55a22fc58708bd) (w 0x15ac4f941578ade 0x27b62b589f093d7 0x115a48ec5671239 0x9ac4f4414d829a)) (q (w 0x24162b5890488af 0x250223ac4b308e9 0x9ac42c44b38906 0x2506091894a90b3) (w 0xab24a5c7d51565 0x15e411e42ad8552 0x241614b8904847b 0xaba0e2c0ab0389)))) (q (q (q (w 0x17ec4a542af8c16 0x27a609989fe9297 0x18a4469841d11a1 0x1666302859893e3) (w 0x27c2237c3e708dd 0x41a4f8c2c904d6 0xe941e9410780da 0x10c03d835708fe)) (q (w 0x12ea03dc3450312 0xba445a8347007e 0x17ec02e83cb1542 0x12043aa82e98fa6) (w 0xac23843a58f4e 0x6dc44a817308e3 0x1fe40c38a4b033e 0x12043aa844b0906))) (q (q (w 0x27ce553835682e7 0x5843ad84351496 0x12ec13487cf14ba 0x5cc3f686931426) (w 0x16c4240875500ba 0xe9440687a70bf6 0x9a641a877482e7 0x218a1a9c3530ff1)) (q (w 0xaac36843a5938a 0x120c204840d0ff2 0x1d5407187ed0a42 0xaae2fd85130af6) (w 0x8ee11d83951211 0xe1e2e9838706b1 0x1486070874b06a1 0xa1414789df0e2d))))) (q (q (q (q (w 0x23d61d088f490c7 0x239c4e2c42513f9 0x23d62fd894711ea 0x261c43381ed1505) (w 0x277e14789130ff2 0xb3c4f08717004e 0x2a1c3dc890d016a 0x1d544cd834d01c2)) (q (w 0x203420e878f00ba 0x25742f449e18eb2 0x1bb41f4849d0a9a 0x19a430b87f910c6) (w 0x24444f8826b1362 0x2054169841d1116 0x25762718733017e 0x1f7445b820509c9))) (q (q (w 0x2a1c3e78983016a 0x1e9c4ae87b901c2 0x1d644a3880d13c2 0x2054134805d079e) (w 0x1ccc225878f0ae2 0x156a3eec83509c6 0xc9c21c82830b9e 0xda41d385b501e2)) (q (w 0xd1c12e825f035a 0x244c0ce8aad06de 0xac00280030042 0xf2c484832f116a) (w 0x3c602e84af0faa 0x1914448896f1105 0x19b424e81871496 0x261c18687f90cd6)))) (q (q (q (w 0x3c4406825d83ee 0xa3c16789b10f4e 0x50c38b86fd0f72 0x1f74090813b0282) (w 0x1d542718733083a 0x15c440a826900ba 0x3c622588350f1e 0x1c5c013812513bd)) (q (w 0x384543890d016a 0x10743c7805d069a 0xa0e5288733059e 0x1c5c37e828f04b9) (w 0xa0c090813b0282 0x2944399841d059e 0xd6212ec78f00ba 0x94075806b1326))) (q (q (w 0x52c0848105105a 0x134486406b80ba 0x26e2026c49d00d6 0x19a4352891107ce) (w 0x2442141c6ed0dce 0xf8c1f2846b0d52 0x13b424182830cba 0x52a141c2c9088a)) (q (w 0xce44e3837f1306 0x107405f861707d2 0x205402e83cf0e66 0x1320a5c7a71116) (w 0xa1414787170822 0xe240128336809b 0x1bf41e68359010e 0x13442c81ed03ee)))))) (q (q (q (q (q (w 0xb242b8805d0296 0x12743d3826b102a 0x1c5a012c83504d2 0x48409d88ef051e) (w 0x9ac14187f9004a 0x9743d3821d0592 0x1824305880d0f72 0x2054134844b01e2)) (q (w 0x20d43c785711116 0x13634987ce804b 0x3c627188630a09 0x1ac416807b1219) (w 0x3b41b6407b80ba 0x10bc23f86d10312 0xd5c2d284eb0776 0x1bb419c89710bd2))) (q (q (w 0x1d0c30b866907d2 0x1ec399841d017e 0x1d5444d84470a4e 0x12a42bc888b00ba) (w 0x205402687a70592 0x18ea03dc4110c12 0x119c1ba89610b5a 0x13440ea851b0a3a)) (q (w 0x6c35581ed07c2 0x194c0aa819b0c9a 0x8dc0ba814502b6 0x1ae447280bb058a) (w 0x1ba4334862d10a6 0x15c41e786ed0dca 0x13b413582c9043a 0x137c270810681db)))) (q (q (q (w 0x105453c89e30122 0x3b4447865d0b4a 0x1ac48680af005e 0x1ec3fc89f10e66) (w 0xa3414787170822 0xf3c2de8285050e 0x222c02e87cb1002 0x2054164821d0952)) (q (w 0x3c4304880d04d6 0x15e4134804d0f4e 0x1e3c2b880250fda 0x7040cd402f906a) (w 0xcd4198813700de 0x21c03b8175016e 0x2394488835906ae 0x1bf432f83cd010a))) (q (q (w 0x1ccc0f681f70caa 0xbc4d88859046a 0x9ac0788609101a 0x15c440a805d0eaa) (w 0x1e9c10e84a90af2 0x9a401287ed009a 0x1f3a017c8350f1e 0xabc0708a8703be)) (q (w 0x13401787b9053e 0x15e4134805d0eaa 0xbe41a80250fda 0xd1a026c89b0efd) (w 0x1f541e584d30172 0x241c40686090952 0x284c52e804d0ff2 0xa3c4d887a70d26))))) (q (q (q (q (w 0x1bf43dc841d059e 0x5040a187330e2e 0xbc09081330276 0x15c401287ed0af2) (w 0x9a402e87550f1e 0xcba012c835102a 0x20fa017c909072a 0x15ec44583cf032a)) (q (w 0x1e9c05f82f7059e 0x38c55f802f0e66 0x1d5401281fb0f72 0x13641a881504d2) (w 0x2034026848306a5 0x38c3f68abf005e 0x8c403a84810eaa 0x9441a880104d2))) (q (q (w 0x1fe41978998809b 0x1344cb870d156a 0x38c55f80750fda 0x1d5440080250462) (w 0xba2012c269106a 0x2254238404d895e 0x67c45881b70e1a 0x1d5424e81871496)) (q (w 0x97c0ce406b80ba 0x37421889d90be6 0x2a9c4e3835706aa 0x1de02e80050006) (w 0x1c3455381851161 0x50402e807706fe 0x6944a540778286 0x1ee02e84bb0042)))) (q (q (q (w 0x17cc4fa825b144d 0x16c442181f50812 0xb044a040b98bf6 0x190c452846b07c6) (w 0xecc345868309d6 0xfe4473842d07c2 0x6bc0cb81bd0bb2 0x97c195834b13b2)) (q (w 0xbcc4a5807d112a 0x200405c855112fa 0x27ec0b9805d0f96 0xf3c37e81210802) (w 0x1fb43fc844506de 0x1ec05b800500ee 0x1ac2d88003154e 0x26c43d38141009a))) (q (q (w 0x1ccc09d8717051e 0x50c3dc85fb09c6 0x9447a878f0ae2 0x1f641a875504d2) (w 0x97c12d89d91581 0x1f432782f31296 0x140018aa700f6 0x13403585b100ba)) (q (w 0xa3c4d887a70eaa 0x138c399813b0e2e 0x1e3c2b887b90bf6 0x9447a81410286) (w 0x2502002c83504d2 0x213431988a508de 0x1d2c0ba8439082a 0x252c13282c10696))))))) (q (q (q (q (q (q (w 0x6bc553809305e6 0x12ec52e80b5034a 0x1dc002870d1426 0xf3c3f68401088a) (w 0x16c402e87cb1002 0x20340fb81730242 0x1ac4fd87f90dfa 0x26c43d38755009a)) (q (w 0x1ccc09d8717051e 0x15c43dc85fb09c6 0x23d40a081430f1e 0x1641a8269004a) (w 0x284c21a8a5d13e5 0x1425486930eb6 0x26c43d3804d00d6 0x1d543c78571051e))) (q (q (w 0x5042d8826900ba 0x1c5c2fd84e30e66 0x23d40a187b90276 0x8ea002c835004a) (w 0xe1c368404d81c6 0x1094210842d0862 0x1204026880d0556 0x8c42bd81bf00ea)) (q (w 0x17ec47a84e3000a 0x9a402e80250b62 0x1641a88010eaa 0x9a2012c14302e1) (w 0x67a035c57310f6 0xa8c46c8a5702fe 0xba03bc57b139a 0x2afc02e8077009a)))) (q (q (q (w 0xe6a017c23d0eaa 0x77434683cf083a 0x236431f819f0502 0x26bc12282850546) (w 0xfc1a381f7058e 0xdfc40687a714e6 0x574017870d03d6 0x38c41f848102c6)) (q (w 0x29c3c7867d00ea 0x1c5c37e87b90e66 0x5040a18133016e 0x248450981210276) (w 0x1ac400875500ba 0x16002809f04d2 0x12017c3bb1475 0x136c44a400587d6))) (q (q (w 0xc3a026c5f90e9e 0x532026c04d02a6 0x270c0d6406b8162 0x131203bc57b11b2) (w 0x2dc488407b8192 0x24e318865080fb 0x2e618a824b0635 0x215a076c1d90359)) (q (w 0xd62078c329064a 0x7cc42c4107879a 0x7dc3794145851a 0x5360638ab08297) (w 0x1ac20a9c2f90ecd 0x69c17a415b8ca6 0xeb42954171834a 0x28220b9c3bf087e))))) (q (q (q (q (w 0x28840d641958842 0x154c2da85db14ae 0x11020d7c4a309a6 0x109428541bf884e) (w 0x1de51b80768383 0x6b20eac1430eb1 0x83439f41df8406 0x13bc19d82e283eb)) (q (w 0x236254808c8407 0x8364c882d712fd 0x197211bc28f14d9 0x229432289b907c6) (w 0x6ac0d480768477 0x68c143823280ef 0x51c325864702b2 0x95406081570ade))) (q (q (w 0x19a431688e30176 0x902060c26b043a 0x88c0c381631582 0x200c2a8838c828f) (w 0x566364859682af 0x27aa0d5c49908f1 0x1834407423d8982 0x179428a89ea8497)) (q (w 0x195431686450dbe 0x15ac10e823510b2 0x23ba12dc58b0b4e 0xa6c100425d814e) (w 0x8064aa8927128a 0x25c13d80f901dd 0x143f040f9822a 0xf2c491875c822b)))) (q (q (q (w 0x4542d984090ae6 0x27e2134c4090872 0x11644b342838812 0x1d74439855b0572) (w 0x16cc1b285d70ba6 0x1da453b87d8850f 0xaf429a879b0b02 0x1e0c24480a7051e)) (q (w 0x142bc857b0fae 0x3bc11382868537 0x21cc13d82b901ee 0xfd42d983650bae) (w 0x17640d384e481ef 0xa6c04b80f901de 0x10241b280f70af2 0x4ec38782fd0242))) (q (q (w 0x3be1e580050fbe 0x121c3ec8a530ed1 0x9c442c86c10f36 0x22343c187e5014e) (w 0x158c0d482770546 0x3de14280050fbe 0x3dc15c80e30ed1 0x153c2eb875d10e6)) (q (w 0x1f7c0fb80ef07ee 0x4ec3a4870f0e56 0x4842d9836505fa 0xf2c0028283087a) (w 0x10f2071c4090872 0x1407184091132 0x102421c83cd0df2 0x1f12071c269000a)))))) (q (q (q (q (q (w 0x24c03340ef851e 0x24e002876880cf 0x1da207bc4211039 0x50c30587491336) (w 0x1a6c4e940f9800a 0x6a62bf87e4834f 0x1722134c00513a9 0x1e0a141c5c50a66)) (q (w 0x1e6a143c78900ea 0xfac3d7429b800a 0x227429885968547 0xaae335866f0cbe) (w 0xabe2d585a908e9 0xae609f89310629 0xc22162c4f70b39 0x12c43a842d78522))) (q (q (w 0x1792174c7550e76 0x157c2d3857f03ca 0xba61f582e883cb 0x217ac40f145d) (w 0x2a610e80a30152 0x1c00882e90cfd 0xb4c22f4007801a 0x50c3098934801b)) (q (w 0xbde1f5867e85d3 0x1cfc154857b03e9 0xb4616885ae83eb 0x11aa17cc26d0c31) (w 0x7d20bec46d02fa 0x1a8c28d41f58462 0x130c24184ed0b4e 0x8741488a1c861f)))) (q (q (q (w 0x16e1e6805a8653 0x11f423c81e307a5 0x12c402e8354865f 0xc8c22482f70da2) (w 0xd8c1b3836d064a 0x8bc31d42f7800e 0x10141fe828b0532 0xa2e2a88472845f)) (q (w 0x225a14cc1430d79 0x6140cb4323824e 0x38e2fd80e2864b 0x23a41c9822f0c39) (w 0x1b1c41284c30b4e 0x1b3435c86c50c8a 0x2cc0288146845f 0x2ad40a680cd0cfe))) (q (q (w 0x16043f287d9028f 0x51a0a6c7490afe 0xcb412741478e92 0x114c37c84ef09e2) (w 0x229434e814108da 0x1b4c36c80e10c7a 0x1f6c26182830dbe 0x121422285610f7e)) (q (w 0x1804553424f8806 0x1c3c12787df1542 0x152c0ba817f0226 0x91c3f182851582) (w 0x58c02889970482 0x53411187490006 0x27743eb82f10e56 0x9c43c181470fb2))))) (q (q (q (w 0x51e030826f0f36 0x53605680b30cfd 0x51a127c0cd155d 0x51e13887830166) (w 0xd2e06380cd0cfd 0x284c056887f0cfd 0x88c03081630696 0x9bc3cd82710f06)) (q (w 0x904145814c86a7 0xc92121c2230486 0x19fc443888502a6 0x20e45098141015a) (w 0x54e02e8a510696 0x1f7c18684af06b5 0x1be436f8ad10ce2 0x1f8c0a0840311d6))) (q (q (w 0x25e44cb81170fae 0x494121828502a6 0x224c395870f059e 0x16541a98a5100ba) (w 0x9c43c1806105fa 0x54e3f2826f0f36 0x19fc1a580ad1425 0x1e0c0a9824f028e)) (q (w 0x18413782710f36 0x13c022867e828f 0x124028867e808b 0x11140e981cc82a7) (w 0x2600482f6839b 0x74e1e189b70026 0x10f41d084430842 0x2438bfa)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456776133339973017135969551267913723860271108),(2,2072663),(3,163),(4,981897982155833478),(6,115457101809203891151495199),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,2150098843603384418180325745795078),(14,10738647173),(15,1098977826827403397),(16,13221675141),(17,8117414157133615939717),(18,9445872501802294223016),(22,5111761501465224958596606862622853),(23,120960171901087),(34,80274080735318),(35,1044949476047986823),(38,9408979020804250853545),(45,108864805871761),(48,1376313),(50,3166850113202627106908418604445470220431294481),(51,262466260059102798556430442500),(53,1098977826559041693),(56,1376377),(57,38388006967746293205024816),(58,761166618121920564),(59,9445872508950931792053),(61,810735354235617332),(62,11437661439067005837365),(69,14093884494345342033979),(70,1139536611954204808),(72,74961591886634398690484344),(73,2072744),(77,100067639189659),(78,1728667),(84,421969742839352174943355658115408266960902),(92,633901773675207332047424340128),(93,11437373172956122243091),(96,4828271966373406593117130012688183737151037486),(97,9335115478367811158180),(103,9150409306713055330424),(104,13577312604388730724400),(113,140204712902875),(114,87421308928054),(115,11342700679),(118,860289795288826018),(119,21103948891881104918316399135075590173),(120,574474000446768720772995268740),(123,9445881521097921798327),(124,16980123831),(125,1144001726661034110),(127,66800826099900788803485832),(128,2031784),(131,127556503347336),(136,63145550647122476797166260155119796292),(137,815247201072857245),(138,16980574328),(139,12148015237),(155,60150036978055297937506438),(162,314471832996512338944708681748),(163,66526225375289),(164,314474552710676099483480530992),(165,756683909819277361),(166,99515802632278),(167,869295345343234198),(168,10804772892),(169,92918531563606),(171,1148554807130644630),(172,14056963984600561680440),(173,277332120402588641210264829996),(181,8707908163811694452869),(182,1044961022799421573),(183,626467786025566774630070681732),(184,864796144030818462),(185,633901773564598940043887116448),(189,32038674285319895036256262),(190,7261909810680282510471119617310798),(199,1121523314164293758),(200,348491517940585970088592106528330732593286),(201,1035927981732978822),(202,9445881521099398504667),(209,1769972931565568044),(211,126034796825896133352792132),(212,139646097875030),(213,1121527164602958022),(214,102266259734690),(215,633901773933556344464017268898),(217,2150158270771006118243477641109550),(221,126458804101254),(223,1153035867708981407),(224,140204712976591),(226,8191345248616664244371),(228,8744747577974843482260),(230,59489443474633438990124932787111059488),(231,14093884496544902029359),(233,14631444686),(234,140753663172777),(239,8892168410377017901201),(240,113260906021007),(242,38388007003778938716012600),(245,1044960471768170628),(248,9445872513900143747292),(250,139101174407331),(253,1139516820744904866),(256,77380144655274039942840479),(257,886400735609443500039659511887),(259,127557308579909),(261,37782916805584028181168148),(262,8560158545545971155080),(265,2576145825245690521095918101717009),(268,810734253717372980),(271,1022575349041176426090307477557),(272,9003096605238333579460),(279,513166913346809106055698241195081309110301),(283,96716463925153882997776413),(285,124826276857168574034927678),(286,14020592917858610585653),(288,103366241058964),(289,140204444450976),(293,1157563659410440304),(296,14093884494345342009395),(301,21104030014080092151882122247295901716),(302,2352920464969264934159934936055837),(308,139102852333772),(320,105015844151461),(321,1711436585126035516),(323,98967388749876),(325,134702456709255),(332,140202632511681),(333,16980033590),(334,1148524019194282141),(335,1139516819939541151),(337,12885893184),(338,1062977070777794724),(339,77380661164108104280064160),(341,794794079581157488863092334614),(342,1139516820744904864),(343,37783470270965980770877486),(344,851279847053607069),(346,1153060609606459549),(347,631419546256333135290557579426),(348,9445602264932655841437),(349,1135012671898681519),(350,4464580473187998277652),(354,1153058406556688550),(360,14093884494345341984823),(363,96718677547956825762471984),(364,869299742987010207),(365,1148524020670759074),(366,100617462005910),(367,14130768977492731273276),(369,108203214782563847118823494),(370,16712007873),(372,16175055041),(373,1148522919883980959),(374,1040432131183337631),(376,140200014946463),(377,77380661434356521609183406),(378,122059549311133),(379,9798992004),(380,93696215663658443332821014),(381,17114800372),(387,93391917921215851992055840),(391,38388006967746293205008432),(393,7748358370276109755181245582458990),(398,1491011),(401,314474552120375780576875241489),(403,14631461010),(404,2535593373953062369972965936988182),(407,76775645027646455489872070),(411,125358017388676),(415,13503521126143398363182),(419,126457663250566),(421,100615448461398),(422,12282232967),(423,1044960471835836614),(430,114852565098911131977130029),(431,103370499912668569754288150),(437,9408974517204690960591),(439,15436906723),(440,10738720903),(441,37783433336941040001228877),(444,70126183859670450447646854),(454,140204444647617),(455,138554573168781),(457,933445177517486532621052477519),(458,108314110443653),(463,1044961570541600902),(464,140752254001312),(466,77380661434362020106969276),(471,2535581006341135292622127065735221),(472,131957436235919),(478,77380587593330981445533858),(489,1144046262788145326),(509,309517049787010571166598676524),(511,633902378027490738456986255494),(515,14020088509751603241019),(525,127004935749767),(537,1080989266169765993),(548,92368775725188),(555,38385793119740276307787798),(559,14093884498193834369086),(561,93696289450634738238152726),(570,309519165997544756919495245870),(582,140754200355045),(585,16712081639),(591,140754200436965),(594,2040037),(595,136905574097065),(601,287236245327382478658266857508),(603,1711506404651393084),(604,76171182140357687318487176),(606,108505778346419773397311553),(607,1148555905367113890),(612,121509860581523),(613,9408965514402811355295),(615,139104395952288),(619,73753367372096930460377261),(627,1135039063399170220),(628,1135037413527748780),(635,134702926586022),(636,77380144848956864553672879),(639,8892375605650314879142),(646,1080995317645164718),(647,1144045712428294318),(648,76775645027646455489609894),(652,933444573054567718107344601165),(656,8412710707491702571144),(659,9335151507164830122189),(667,1720444882952634419),(669,1117014217448464504),(673,14130777986341454708796),(674,59489240650539215899052608955766726694),(676,127243944051482240049889330),(682,9445863475360914858144),(711,99516540919941),(716,139104933019880),(717,14093884496544566927454),(721,16980582569),(727,14093884494345342009403),(733,9003029041896664555698),(735,32040297616812779986280454),(739,136902151045244),(748,1153060608667254972),(750,3383639),(756,1720444884026638398),(757,1148554259388268664),(771,10671497351),(775,16712081601),(781,1769950938648330244),(782,14020088513050473963580),(783,14499618272979467206722),(784,5152326320672602221548027887534216),(785,9445602257236074447005),(786,9224471039422762541239),(787,1032479775975929095683020595220),(788,93694961032856553415680031),(789,3514653),(790,3547445),(791,124826092412252981700476978),(794,129757741392005),(795,4828269243116819972885765104556769432370823174),(796,1153027618216861757),(797,262470492037476332793191841836),(798,3547421),(800,8892199938873548357792),(802,3383679),(804,12064648055249806393410),(811,14093884498192089227295),(812,104465887019167),(815,3383607),(817,10738630791),(820,3547447),(824,3547457),(825,8412539544313422446692),(827,1134987379439861884),(828,1143994578694602878),(829,96718751605150747711701024),(831,80273342496854),(834,12580972226334580670496),(835,3449173),(836,3514709),(839,3449175),(840,3514711),(842,810728206269186100),(843,1153060604975915181),(845,3416421),(846,3449189),(847,3481957),(848,38388006967746293205008422),(850,3449191),(851,3481959),(855,114856992583203400112898077),(857,314474553079777614694311190581),(859,2393604140929220610521119093817382),(860,3481969),(861,14020088509751603486811),(863,2454463750953809455401036138545184),(864,2576165636215955190224169480749087),(865,16175128711),(869,1134992872366907445),(872,1117012568181407864),(874,129359674799147903906914324),(875,16175112325),(878,314474553079800153585719427120),(880,37782916652441848634556445),(881,887309742778802308),(885,8781695141205641715878),(897,37781330191917463363649565),(902,1116993323036344440),(910,711649014467035166),(915,67),(916,83021986971678),(924,140753663393949),(926,96718751334932021088878623),(928,16980517021),(930,1139543212446818480),(931,13245334269153927553118),(933,125359158239381),(934,9445818464106941554893),(935,1148557009375518910),(936,15570641059),(937,16980582631),(939,14093884498193834369118),(952,38388007003775639510040632),(960,1040456870329131143),(965,96718234826099057001693229),(971,16712081577),(972,9408663734191759048854),(977,96718677764131257546375213),(982,120960239009887),(986,18777495598732707710884520403124232236),(992,2454463750953809455402135918673952),(993,1031424932129833108),(994,2576165636215955190226369040875551),(995,136905574113449),(996,125906229469331),(998,1116972980930379896),(999,11342708886),(1000,299616552193046385068060434461),(1001,140204713058511),(1012,13872496543862660833336),(1018,63477898215840277688793395428265082942),(1023,108203399286036679835312166),(1025,1148524020133937302),(1026,14020097521898996146236),(1027,10804772880),(1029,139101174407344),(1036,96716463916146683877253149),(1037,104465887043734),(1039,14093884498192558907423),(1040,96718234826099057001496593),(1041,2353039321721917269672125079879748),(1042,3416445),(1043,3137917),(1044,314474553190408551085338230815),(1045,16980582632),(1046,1116980128896811128),(1047,2576175539736601690324822877929520),(1048,134702322122872),(1049,141303955292224),(1050,2072825),(1051,10671538312),(1052,10738647097),(1053,136901278269492),(1054,140754200354985),(1056,13540387581146570522690),(1058,127005405552775),(1059,3121461),(1060,82472499413022),(1061,131403921899695),(1063,2352974934330993490893130210467860),(1064,17181909161),(1066,36572293687334791498874900),(1067,8560329705973257527465),(1068,314471831225602389870454898708),(1069,14093884498194169970782),(1070,17181942009),(1071,633902378175100719843279036585),(1072,14093884498194169970750),(1074,14093884496543291547703),(1075,38387564200851427920691238),(1076,132506722025608),(1077,34897433063229171904128354538608574977789959569464),(1078,2040049),(1079,869296994543542434),(1080,9445818439364976648352),(1082,140753663393952),(1083,14130714927699797540944),(1084,136905640345652),(1086,1139543212245614780),(1088,1153061705292841119),(1090,132502493888647),(1091,104465886945415),(1092,104465886789779),(1093,139654620700759),(1094,1153061709319749822),(1095,14093884496544566927422),(1096,3416373),(1097,12148088989),(1098,1148522920622260386),(1100,10805231680),(1101,1099005318040723589),(1102,3449209),(1103,8855473082259450224692),(1104,940942028867007175288410374204),(1105,20106967047816328580607980009158869009),(1106,3383655),(1107,77380587593335931865440464),(1108,140754602819743),(1109,1144014365272825887),(1110,14093884496545103724606),(1111,77380144857964063808397509),(1113,1153035867172413600),(1116,2576175541247943486328691237552184),(1117,11400650854583918886972),(1118,10738647185),(1119,127008962322567),(1120,3121463),(1121,21104030021515892747557267085877198886),(1122,16712007861),(1123,3121473),(1124,2576175539735826751411898984890400),(1125,87971467427973),(1126,2535603292888287675761057946026020),(1127,2271904730338006202848682145497134),(1128,115457101755155197461012511),(1129,3137847),(1130,314473645684251975838515740710),(1131,8560113498003617153156),(1132,1139514621721690274),(1133,107599010140684363347304516),(1134,93091568025198314727579684),(1135,9445872497954875834528),(1136,93696104730989123407880230),(1137,93696104744503220824875046),(1138,11437553318590417379366),(1140,14020097521899533074524),(1141,14020097521899197399100),(1142,8855464076159572877366),(1143,2352920464969264934159934936055828),(1144,9445818464106941382829),(1145,633901471333153050184327495884),(1146,1148557009844699256),(1147,2535603292888877994092713793224736),(1148,114852565098911132782436397),(1149,38388006967726499579748405),(1150,9445602257235269116061),(1151,3137895),(1152,114852565098911131373248581),(1153,1098981675453816996),(1154,1878069767848763421),(1156,16174842025),(1157,309520072839492420532810653728),(1158,1116979029250982008),(1159,9445881518350417797303),(1160,11437553318590417379350),(1162,11363487114170745634845),(1163,7674566190327676371077),(1164,1153054011597586608),(1165,93696104744499372399837215),(1166,14020088513050473963612),(1167,9298023808193998979227),(1168,11342708884),(1169,17181909221),(1170,2150128559605231334346751075393563),(1172,1153061709319626942),(1173,633897844481704544924962390160),(1174,17181909223),(1175,107598678099293235598630948),(1176,869298643609600157),(1177,1153061709118161055),(1178,140753663410336),(1179,109413689344135),(1180,14093884498192089202719),(1181,16712106215),(1182,11208491143),(1183,14093884498192089145375),(1185,77378373722804218773110941),(1187,140754468577440),(1188,10738704517),(1190,113945612182512014228504598),(1191,1144052854421422175),(1192,16711999717),(1193,136904701288617),(1195,100616052662408),(1196,77378373745326065200660625),(1197,1148524020133937318),(1199,9445872513900143747260),(1200,126035018231857714196570165),(1201,124807187701924),(1202,1062975418758766761),(1203,124806717800596),(1204,314474553190408551085203972127),(1205,1071984270166843558),(1206,92919471251589),(1209,140754199838820),(1210,14020088513050674954269),(1211,2535581005434108737882547498123296),(1212,125906363785349),(1213,16711590057),(1214,9445881522744773197999),(1216,108203214782563847118823462),(1217,100066162565253),(1218,17181909173),(1220,111225861422538290866479152),(1221,4686035992508765560861),(1222,314474552120375782775898505247),(1223,96718751334932020552007711),(1226,77380661434328480908484770),(1230,633902378396380561943999946914),(1231,140752253591647),(1232,140204511338655),(1233,1135011022027219100),(1234,810733703222796349),(1235,9297978754048064987190),(1236,77380661380303427791585442),(1237,9298194926832661831741),(1238,9297978755151536250903),(1241,17114800360),(1242,824257697989820468),(1243,14631444615),(1244,13208440776058035019846),(1245,9445881489758954578080),(1246,11363739317949035880468),(1247,11363487114170879877149),(1248,1080994217999442092),(1250,140754602811552),(1251,1044960471164297352),(1252,17114800297),(1253,14020088509750529450013),(1254,1098981675453816980),(1255,2454463750953957205016554089513016),(1256,77380661380308928101482672),(1257,107598678076773038438522948),(1258,119860593524822),(1259,136348636741648),(1261,9002898420463094104198),(1265,14899970193),(1266,14093884496544365264951),(1267,1130537659036631188),(1268,17181565087),(1269,14020088513050138124341),(1270,14020088505352482988085),(1271,1144046262788145329),(1277,136354877857879),(1279,140751381201055),(1281,122060555919505),(1282,1148545463832297679),(1283,1031427680908943508),(1284,9445881521099398504670),(1285,1153061708312993982),(1286,1153061708514320574),(1287,93091568025198314593337373),(1288,10671538321),(1289,11342626964),(1290,20273120547284908781218140492195577876),(1292,761195758267564177),(1293,1144046262788169905),(1294,2393485284176568275008928950255638),(1295,14093884498192558989367),(1297,93091900089111838659616788),(1298,762606125446892033885715275796),(1305,77380144857966262831538351),(1306,1148524020133838998),(1308,9003051565391419875492),(1310,96718751587136349269319728),(1311,1148538865957093530),(1312,127557309087913),(1316,132506722009224),(1318,10537320596),(1319,11342700694),(1320,12282306719),(1323,1085469776657326242),(1324,119860593524904),(1326,98966516703367),(1327,139650191532151),(1328,12214804599),(1329,1121493075581255816),(1330,100617260621887),(1331,20771641897890264323577387452530417693),(1332,1031430430090764457),(1333,136901010202788),(1335,29233467219286267020100236437038176639956897906694),(1337,16644489335),(1338,16711688361),(1342,1121523313090568342),(1343,1071983720276615337),(1344,16711983273),(1346,119860593524857),(1347,10738622600),(1348,10805051420),(1349,13208765042928458195045),(1350,16711999681),(1351,2576165636215955190224169480740893),(1352,12282224776),(1353,126457663250583),(1354,8855301943827497320609),(1355,1711436585663037531),(1356,9187523492683900518536),(1357,14020097521899197530172),(1358,756690507694350397),(1359,11342684308),(1362,1031427681043259561),(1364,108207678930658481849278534),(1371,1040435979809603753),(1372,8449478080004202184840),(1374,12282224788),(1377,112713230516357),(1378,9335137989767401308319),(1381,1139548160853319900),(1384,2535581005434108737882547497992209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1264127c341069d 0x7fe0ff8930864b 0x6b21a9c5410c39 0x165a0a7c14f0452) (w 0x7a41e9435b8902 0xd8e223847c83d3 0x422095c12b0389 0xc42084c103123e)) (q (w 0x127a0e2c2950252 0xf0c25c43678c1a 0xdb619a863506b2 0xdd6163826b0c51) (w 0xc921bfc60113a1 0x6ac19783610746 0xb0432c87208357 0x21942f386570ef6))) (q (q (w 0x1ca192c5890b4e 0x117a1c3c30f0c72 0xa1416085c1104e 0xe1c0f6831b0632) (w 0xc6e2d385670986 0x1d7a1c3c7970ebd 0xe26240878900ea 0x1d7a1cdc7830b42)) (q (w 0x1d7a1d1c575094e 0x4a437a43b38f8e 0xb241ac830d079a 0x24843bd87070052) (w 0x1c8409980cb1292 0xc363c180510cae 0x1bd4013814101c1 0x1440f681f70342)))) (q (q (q (w 0x19c4322830c87cb 0x130c2e086df0da6 0x25b2186c3e50b4e 0x1d7c18689a50276) (w 0xb943be83a30f0a 0xc361d988790aba 0xc341f3c9b30f25 0xfd61c3878c861b)) (q (w 0x7dc4c6430d861a 0x1bd439089a50f06 0x4840a081330276 0x21e4172877d003a) (w 0xe1c3c6830d0766 0xece05780d8861b 0x12ca186c30d07cd 0x1441f2819d02aa))) (q (q (w 0x12f44c081750ebe 0x1e3444f84c30906 0x1e4c2c385a10c1a 0xe8c3c285671366) (w 0xc343c382e50efa 0x1e4443c8598861b 0xb3c464430d861a 0x207c413891c87cb)) (q (w 0x12c43af43e78b4e 0xe244d9430d861a 0x17c21fbc7830f26 0x150c19243fd9256) (w 0x167c3be8551134a 0x159c20a83f705ca 0xe243c183a30f0a 0x18443be43258f06))))) (q (q (q (q (w 0x191420a839b10ca 0xe1c3c6891d0da6 0xe8c3c283f70b4e 0x2ac1a68694870f) (w 0xe1c3bd89b5149a 0xc9618683250276 0xb7a1c3c4030e0d 0xb7e2d38a1f134a)) (q (w 0xfea192c3870649 0x1e0410c438789e6 0xa1c241878700ba 0xe8c3c283250ebe) (w 0x26e210cc83b07ea 0x26941094287897a 0x50409d87210dea 0x84e06f88370242))) (q (q (w 0x298a192c05d0ebd 0xb24039875f03da 0xc9410989b50ef6 0x120c25e898102ea) (w 0x1e0c2c48787113e 0x18443be86050f22 0x1e14186860d0f1a 0xe6c2fe87930746)) (q (w 0xcbc1e7835e8427 0x24ec24c83bb0a9a 0xfe421d87930b12 0xb7c1f3868f0276) (w 0x1c8449f841d0dce 0x2dc4da807b0ef6 0x1df430287910f06 0x1e342fe87930c22)))) (q (q (q (w 0xc3410c839b0c1a 0x1ee10983a30f0a 0x71210cc0ab1499 0x19c441c86f50296) (w 0x1b7c0998a11149e 0x26944c5861d0e42 0xd1434a82190e0e 0x24ec24c854d0356)) (q (w 0x1e443c185a700f6 0x1e4c308877d0c0a 0xe6c306878d0bfa 0x84c1d18785061a) (w 0x19a4352854480f7 0x86609e84428427 0x131c4c481b1125d 0x26ec31142df8ac2))) (q (q (w 0x84c373430d8272 0x84e2c585e50dda 0x2562192c0eb0239 0x8820ffc94303fe) (w 0xcd41cf422189aa 0xe261f5878286bf 0x1ee1c4807b0f1d 0x1fd21c4c2c913c9)) (q (w 0xe6e27688a50c8a 0xe8e2af857f1171 0x5ea1fac4630711 0x10741f340338066) (w 0x69e0d386b482f7 0x22821fbc55f1535 0xf4a200c69b104a 0x69c28d41e783ce)))))) (q (q (q (q (q (w 0x26e20d3c4ed0906 0x3b21e9c8d111fe 0x284a076c2770372 0x6a2202c03f14ba) (w 0xf442dd41a99116 0x109e0f3847a87a3 0x206a13bc2771399 0x15f404a82770132)) (q (w 0x2734047881a812b 0x2542ad827d04fe 0x2562be8223088e 0x5a422e81c71205) (w 0x15f4223818b035a 0x9920c5c0950022 0x9de0c58223011e 0x5a422e81c70491))) (q (q (w 0x212c0d641698afa 0x62c23d827702d2 0x88c2238011012a 0x63449b847c8023) (w 0x112204ac223088e 0x5b4008809501e2 0x135a008c007088e 0x123c00840958afa)) (q (w 0xc7c190821e8023 0xcfc356861f0346 0x74428b837d036a 0x27ac25b839d07de) (w 0x1794184859711d6 0x19b436386df115a 0x1954448862d0c8a 0x169c2af85bd0afe)))) (q (q (q (w 0x233a078c29104e2 0x74428a839d07de 0x15fc18488ad0bca 0x1b1432286cf0ce2) (w 0x27ac1be85bd096e 0x157c14888eb0b4e 0xa020b4c6c7104a 0xf141ac418b8452)) (q (w 0xaa41de8024831b 0x2102012c60903aa 0xe8c2e0886b06fa 0xfbc2d3857f0abe) (w 0x1b3c33885a70b86 0x1b1432286c7104a 0xe742af857f0b2e 0xb6a0dac1e50ee2))) (q (q (w 0x164c0d441c7800e 0x38e21080e28353 0x149a0e8c1f503f5 0x184c0ea41f58af2) (w 0x3de2db80f683ab 0x2a5a0fdc58b05a1 0x4c44ab421f8ad2 0x9f647d86b284ef)) (q (w 0x80a0d7c007035d 0x12d40ad42038b1a 0x5ce304817282b7 0x80213fc5850555) (w 0x161c1cd42018c26 0x5a613881688503 0x8ba02ac05506d9 0x48c032422f8912))))) (q (q (q (q (w 0x2a639380a880cb 0x202060c5910181 0x206043808303b6 0x1f943cd8a3d0f5d) (w 0x76e44d82f68247 0x76a155c3cb06fd 0x72408441db8836 0x9ec08e4109871e)) (q (w 0x7261988220823b 0x6520a8c1510875 0x21d20cac6010b6e 0x8860a182e907e2) (w 0x225213dc8951351 0x22bc47942d1800e 0x12fc0eb847a85b7 0x3a4004431f8aa6))) (q (q (w 0x180445440e981d6 0xc8615187b881d7 0x21c219fc5a71239 0xcd4230436d8c26) (w 0x143ec437d891e 0x95431c8234871f 0x164412a439b843a 0x2dc49987e30582)) (q (w 0x1cd41ba87e28747 0x17f417d854b0746 0x87405b8911102e 0xe0422043a384d6) (w 0x9ac12e43bd887a 0x4ec3dd87190d96 0x97610e81210286 0x27c0538a9f0e31)))) (q (q (q (w 0xf4a1e2c77710f2 0x290439a894f0672 0x203c21b8133102e 0x1e5c2d089211392) (w 0x15d43f78a750f76 0xe7a1e9c7770962 0xfc33b839f8052 0x15d406a808f138e)) (q (w 0xf4c23287770962 0x17f4306842687a7 0xfbe4288187156e 0x19da20dc8331079) (w 0x25b402e8781150e 0x97444882350d96 0x9ac1d182c90cc2 0x164c418855d043a))) (q (q (w 0x205c20d857510f2 0x97625885a10bfa 0x1ea442b834107dd 0x12c42a8854d04ba) (w 0x1ddc1e283d30ff6 0xb04433824a84bb 0x99413185a102ea 0x840f583468497)) (q (w 0x4ec4e38359080a 0x1f3c02e8a13086e 0x164c41884650b42 0x9743bb84b10aea) (w 0xfa4527894e83d7 0x244419c86670d22 0x21b420d88170356 0x21e42ba854d1392))))))) (q (q (q (q (q (q (w 0x1ea42c883cf0962 0x7ac3fd87e314fa 0x1fea0f5c77704ba 0x26b44a78a7d0496) (w 0x16842fe8817149e 0x1fbc25887e3016e 0x1ddc0f585510aea 0x7ae3bb84b10b3e)) (q (w 0x92e10e826b11dd 0x37c29083a71525 0xf3402c84410886 0x97649689230282) (w 0x412131c0530765 0x22cc52443a38156 0x29a443781988767 0xfac40943c582ca))) (q (q (w 0x155410b43d383d6 0xc6418a81b907fa 0x12541a343ef85c2 0x106e1e987e2880b) (w 0x273a213c54b13cd 0x10be2b08485088a 0x85a21fc415143d 0x202c18a869703b2)) (q (w 0x74401282a90c16 0x1d2c3d683e683a3 0x1d243b48ab90fae 0x14821f3c7e5076a) (w 0x184c43a84498942 0x1f8c20183e70fbe 0x1e6c1ab835103a2 0x37c1a68729007e)))) (q (q (q (w 0x1ebc1da87491132 0x19fc02580b10e1e 0x1f620e8c0ad0166 0x61c10640118022) (w 0x3ae1e580ea841b 0x11a0e2c1f70389 0xfc17b4047868a 0xf9e06f8949150e)) (q (w 0x156a0efc20f03bd 0x3da04dc09d0136 0x12fc312409d8c06 0x2aa416d420f835a) (w 0x7fc1f744538672 0x228a0ffc603053a 0xa762c282c7024e 0x1f7c0e8882f0fad))) (q (q (w 0x12c0ea82111572 0xbf43a4859700c2 0x158c05680b30cfe 0x177c058870f0806) (w 0xd5a1f7c1ed0afe 0xd14247804b136e 0x13b423a87d907da 0x11663df84f309ea)) (q (w 0x37c4f1803901fd 0x10541da81d1008a 0x1f5c22c85e30a3e 0xbf43df87db045e) (w 0x177c05680b30cfe 0x7b40a1857f0b4e 0x1b3435c86c50c8a 0xfbc363882511d2))))) (q (q (q (q (w 0x3fe058870f0806 0x1e6c40f841505d1 0x1d2410086410e56 0x3fc3ef41d18286) (w 0x209432281d11396 0x158c1f786c70d8a 0x3fe058870f0806 0x170c22c82850625)) (q (w 0x8bc41287d711d2 0x158c3df87db0d8e 0x169c20181430afe 0x1e6c00687d8845f) (w 0x20e41a688450e52 0x15fc2b1859700c2 0x8bc41289ca801b 0x19fc07f800d0d8e))) (q (q (w 0x50c2b180ad0166 0x36058870f0806 0x1f643eb81890789 0x120424384890ed2) (w 0x259403040ff8e92 0x165c26082850fae 0x227447485c3067e 0x3437286e7104a)) (q (w 0x2c438784030b4e 0x19fc07f857f0ac6 0x20a006c0ad0166 0x85c1e08079008a) (w 0x10240ec89d500de 0xab418a8697081a 0xaa4305880b0172 0x144c006841b0af6)))) (q (q (q (w 0x2cc33f80b10e92 0x1da2006c143015a 0x20942e1828506da 0x100c2d381d10dca) (w 0x343ef80250836 0x158c058870f0e92 0x1604008400d8286 0x229a008c7e114e6)) (q (w 0x3b429540258c12 0x14041df85f5008b 0x102420689d5084a 0x1d2456584d312be) (w 0x1142ec406f8b62 0xa5c4de404589b2 0xe5c2354079814e 0x10c421680448107))) (q (q (w 0x13ec0e08a0913aa 0x16c43a4874f032a 0xa3c1838234808b 0x275205cc0a7043a) (w 0x240207fc409081a 0x10944ea41d186ee 0x122c04a41d98842 0x16dc2f94095888e)) (q (w 0x243c0f18190842f 0x1684066854b0aa2 0x17fc0ab838d058a 0x21443b9415785c2) (w 0xbda0c8c6110c1e 0x78e1b880c5818a 0x1ec307897b0ee5 0xa5c20188ba845f)))))) (q (q (q (q (q (w 0x1f7a03cc56500f2 0x644154c80d07d6 0xab625480548323 0xfda106c49d0419) (w 0x56447442c582b2 0x160c2c087d882b3 0x29242028ac2860f 0xccc1b0800300a6)) (q (w 0xcce1f587e48627 0x1f621b6c3eb0e1d 0x231c4f5437787d6 0xf44009438d85ae) (w 0xf062a089ea872f 0xbda10bc421042d 0xf1600386e31112 0xea40f385ed0b41))) (q (q (w 0x153427b885708f6 0x126c2cf81870936 0xf46308883c83cf 0x2b421f7c5730f8d) (w 0x147437b85e10252 0x100c0f683b5079a 0xa43848a6b06b2 0x24841f383e9004e)) (q (w 0x293c09980b701ca 0x191435c86570e46 0xf3c36986db0bba 0xa443cd88050b12) (w 0x6ac03d87ab0672 0x231402e89c90a9a 0x1d4c3d484c30f8e 0x1e944a8879d0936)))) (q (q (q (w 0x3960f383d10f2a 0x1d820f3c3c90885 0x32c50843c981ca 0x1b4c32286570e3e) (w 0x17f44964405900a 0x3943b484050ef2 0x299438f44058792 0x1de42d38323071a)) (q (w 0x130c030892d0bfa 0x52c3b4893b0aa2 0xa4407284050de6 0x15dc49d43238792) (w 0xc8e191807b0793 0xc8c0728a8d0ec5 0xc8e07289510ed6 0x7fa1e0c3c10469))) (q (q (w 0x20d40f541ff827e 0x39607287730646 0x392191c3cb0765 0x63c31040e58926) (w 0x1744a8854d0356 0x168424d860d0f8e 0x8620c7c7790936 0x209408842198822)) (q (w 0x44626185670d36 0x191423d84eb0711 0x23ac46186d302ea 0x113c10543b38b4e) (w 0x1b4c316862f0472 0x29c14b85c30dbe 0xf9a105c5690806 0x6ac20187150276))))) (q (q (q (q (w 0x153413582910766 0x17f43db881100ba 0x168424987c712a2 0x3944a9807b043a) (w 0x10162b483d10936 0x17f42a683b3031d 0x87424d85a10f8e 0xece14880e504d6)) (q (w 0x63c16483db04b5 0x126c2d083b30bfa 0x39413584050ad2 0x96a1d9c07b0522) (w 0x254c1d9442d8592 0x1741f381aa8767 0x1f1c2a689510936 0x130c105870b1512))) (q (q (w 0x63c3d8821d0b4e 0x23142fe895100f6 0x1ebc2c883cf0b42 0x39420285130766) (w 0x7aa0d5c3d10936 0x2a20d5c1ab07de 0x87412a82530062 0x63c16487628153)) (q (w 0x141c505420b81ca 0xece214871e84a7 0x1c7c09983bd14b1 0x94c3b182c70766) (w 0xb0407285fd042e 0x82e54681ab0416 0x1dca10bc40d04d1 0x36a129c1ab0926)))) (q (q (q (w 0x1b7c090866900fa 0x169c261861d11ee 0xa4412d809f0ad6 0x25441e4807b0ed6) (w 0x7ac072825300c2 0x1f60d5820b0ea6 0x1b7c0f780c10ed1 0x93418e861d071a)) (q (w 0x130c3b7829100c2 0x7bc01880188183 0x238c12a8233046a 0x19a431683090f46) (w 0x874126831d0ce2 0x1c1200cc56b0522 0xfe4121813b0dc2 0x16ac00c86df13da))) (q (q (w 0x1dac26180c10a72 0x123403084650ede 0x17f44c2807b043a 0x94c03e818f01ca) (w 0x6ac105875303d6 0x660d58a8d0ec6 0x1f63b18a9d0eed 0x3063d782950e1d)) (q (w 0x102c004c00f0011 0x22007c40f0992 0x4f40f340098026 0x39646983888027) (w 0x14420c7c6db0c39 0x11940ba85bf0396 0x72e11683968357 0x3962d380e51221)))))))) (q (q (q (q (q (q (q (w 0xca20f3c2910859 0x1084004420b858e 0x4e009843d0742 0x17f412189c5001d) (w 0x90e14b8974845b 0x1d5c129c8271009 0x9a64bd807a84b7 0xa0a194c89300f5)) (q (w 0x2094200823507be 0x24621c6c56b1122 0x143c0ee81a509d2 0x6961e5834f11e6) (w 0xc6e30881430635 0xd541da832b1045 0x9a21aac05d1482 0xce41aa439784fa))) (q (q (w 0x11142618483050e 0x2524339435589da 0x1f5c4c587110276 0x1743ce8a510e5a) (w 0x12c42b583551502 0x7ac1cb826903d6 0x4ec1f38a9886ab 0xece02e84b1072f)) (q (w 0x2a1c52e839f0169 0x17425880191242 0x7dc4c743b58462 0x50409986fb0e5e) (w 0x1b7c33883b50242 0xecc389840311d6 0xd542b482690522 0x12c400c882b03d6)))) (q (q (q (w 0x3cc087872486ab 0x271a087c1210266 0x2d415687b11516 0x117c0878921150e) (w 0x18f445286450eae 0xa5c2e186df0da6 0x144c3858403014e 0x168c02e80190f66)) (q (w 0x20cc53a85690b4e 0xe5c11884b10b42 0xd5413484b100ba 0x9a63cb87b6821f) (w 0x1c54398898b0fbd 0x7ac3cb813b0266 0xdd43d243558b46 0xca44a4866911ae))) (q (q (w 0x262c32b87150dda 0x168c0f5805d0962 0x1e5c1aa87df0f9e 0x78c01383788653) (w 0xca439880cb01ce 0x1741aa89210f9e 0x9a425880190f2e 0x12c43a88a75021e)) (q (w 0x111424183ae804f 0x23143f8807b021f 0xd64201832b1502 0x12c409d84370e36) (w 0x29d43de80190ffa 0x21443cb881100ba 0x235a134c5a303d6 0x642cf828b073e))))) (q (q (q (q (w 0x92a145c05d0962 0x1bfc03d81270522 0x290445583cd12f6 0x19e407d803f0e6e) (w 0x15a453a87bd0962 0x2a1c3e785a303d6 0x9a4490809f00ba 0xc1cf40fb8f56)) (q (w 0x24843e7828b01f6 0x1d44013805d04d2 0xe25889c90032 0x130c41283530719) (w 0x3ee09d822c804f 0x25ca0b5c1bd02d5 0x132c3bc81eb8636 0x237c52c877707e6))) (q (q (w 0x1db421e84410702 0x27fc30787730032 0x25ca134c611026a 0x1b941fc8825067e) (w 0x1ddc1e187570886 0x108c3bc809314b2 0x1db413484150852 0x27fc30787730032)) (q (w 0x213a134c611026a 0xff414b80a70582 0x3ec12e81430e0a 0x184430780610ed2) (w 0x152c2b482690e3e 0x3ee17d857700f6 0x3ee07d81570ec1 0x184407d885d0eed)))) (q (q (q (w 0x640f5876c81f7 0x1de4308860f0ee6 0x236a07dc5c701f6 0x209c19f41578906) (w 0x40607d810083d7 0x9a63b680190ee9 0xfd2145c4950555 0x1b3c36286690c8a)) (q (w 0x36a155c58b0592 0x643b642fb8156 0x1de43b9861509da 0x140c51985f08653) (w 0xd562b5862686a7 0x1ea058c0b100f5 0x89c03d43799036 0x5760ae807a844f))) (q (q (w 0x1ea123c24700f5 0x92403d4245848a 0x906120807a8493 0x1ea05ac2310169) (w 0x2cc03d40ad815a 0xe362bb807a8167 0x1ea1cbc57b00f5 0x8fc03d439f8afa)) (q (w 0x58e0b1807a847f 0xafa111c22300f5 0x89403d42bf8462 0xa86150807a844b) (w 0x1ea0b2c16500f5 0x240c03d42b38566 0xac6158807a875f 0x1ea178c2f100f5)))))) (q (q (q (q (q (w 0x1abc03d43b391b2 0xef64ca807a876b 0x1ea00fc01f00f5 0x259c03d43c992c6) (w 0xf7e11889a287a3 0x1ea15ac2b500f5 0x281c03d4117822e 0xfce4ed807a87df)) (q (w 0x1ea15dc2310575 0x1f2403d43f58f86 0x10062c7807a87fb 0x1ea202c23114b9) (w 0xb7403d440d92f2 0x108655c807a85bb 0x1ea211caa500f5 0x44c03d42a7854e))) (q (q (w 0x5be118816e8227 0x1ea0b6c16d00f5 0x1dc03d408d811a 0x806100807a80ef) (w 0x1ea084c2310211 0x8c404d4427884e 0x36006807a8137 0x1ea008c01100f5)) (q (w 0x1ac03d414d829a 0x1ee04a807a80d7 0x283a04ac0bf0415 0x24843b4420b843a) (w 0x360a1800d0463 0xccc30182a70ed1 0x360a18749001a 0x143402984771585)))) (q (q (q (w 0x9e42f8834b12b6 0xf7c15f84bf029e 0xb8418c83150372 0xf0c221800f128e) (w 0x1da2029c6030286 0xaf4240835900ba 0xa5c05380530f36 0x110c007838506da)) (q (w 0x7644a383c30836 0x340a18749084a 0x2a1c17b40538c06 0x17445f8055029f) (w 0x12243ec87690fae 0x1e6c15e8481090e 0x106c07b8297014e 0x3c07f841306da))) (q (q (w 0xa6422083bb0786 0x50c3ef860300a6 0x19437c4053801a 0x117c02d841f05aa) (w 0x1f641a380290b36 0x2944106834b0e56 0x1da402e89210f9e 0x1b4c1a6863d0c8a)) (q (w 0x1e42e1879b0dbe 0x1f6c2018297014e 0x169c0a185630f7e 0xd2c17d867e80ab) (w 0x50c02dc949069a 0x2ac025867e81ef 0x8364a480db01be 0x252433f80ab0461))))) (q (q (q (q (w 0x11241ab42798286 0x50c1e5861310ea 0x1b141ad819c8533 0xbe442a865f02aa) (w 0x14c3b4833305a6 0x27c058826d0532 0x198c49e8035007e 0x83405b872904f2)) (q (w 0x252407b8a610f36 0x198a01ac1430ac6 0x182c1cd40f7880a 0xa5c334862d0fc6) (w 0x9b42cb82bd0d9e 0x1f5c14f82ac841b 0x260c10684890ed2 0x1f7c0a18749049a))) (q (q (w 0xd040dd420d816e 0xeec20983510876 0x106c02a836106d2 0xa4106879b01f2) (w 0x29c06a808f0cfe 0x8c401a80f706da 0x3402981a90666 0x362b181430fbe)) (q (w 0x50c00687cf0ed1 0xa60ea8100801b 0x111c1be400d801a 0x111c247816f006b) (w 0x29d43b440539472 0x27c2b8823480ab 0x9cc0e781b2811f 0xb141c9851b0d76)))) (q (q (q (w 0x1b3435c86c7104a 0x1b14322885b03ca 0x157c2bf85970a32 0xc6c3f240d58b4e) (w 0x1f8c256885f0fbe 0x1f5c00c87d901f2 0x1da4308859d0aea 0x3de00687e105ca)) (q (w 0xb8a077c56501dd 0x3e612d84ed07c6 0x4062dc82250ab5 0x4420b7c3bb03a5) (w 0x87c1fd863b065a 0x922088c4c3104a 0x213a0d9c2250542 0x6ee2b480a7052e))) (q (q (w 0x170a0e9c5390ffd 0xf020eac2950ad2 0x8362b58891104a 0x87e2cb83550d8d) (w 0x95a0c8c1910f6d 0xf4a112c21d04da 0x5042004231800a 0x90e2b482428493)) (q (w 0xe82139c36d0e2d 0x9e61b083690826 0xcc426a84a108b5 0x8741478a1c8533) (w 0x1f840018768853f 0x94e129845e8543 0x199410986a703a5 0x84e16488e509da))))))) (q (q (q (q (q (q (w 0xa8200ec9830039 0x89c12242ad801a 0xb8605880e0848b 0x23405880c10fc5) (w 0xa141f783fd02a6 0x1f7a046c2fd0ed2 0x7b40fb81a10946 0x2cc394883685c7)) (q (w 0xbee08583fd02a6 0x28642cb80b71299 0x68437c81750902 0x440f682e3032e) (w 0xa840a385630b26 0xfd43cd83fd02a6 0xe7c17d82470436 0x4bc20042e382ca))) (q (q (w 0x10a40ee85f6825f 0x5d4387819700d6 0x48c12b81290582 0x19c433483110612) (w 0x1e6c150814705fa 0x165c240816c80d7 0x4bc37c806b0d9e 0x164c00880b70e52)) (q (w 0x23415081470ac6 0x109c08583fd02a6 0x91c10d83f507a2 0xb8c0b2839f05f6) (w 0x1ae1fe8153106e 0x49406b80b10e1d 0x22143ef40d78242 0x3743ec814d090e)))) (q (q (q (w 0x164c00886bf03b6 0xa840a38563073e 0x1cac06b8165011a 0x48e1fe815300d6) (w 0xb0416383790f35 0x7b40d084810f82 0x164c00880d70246 0x23415081470ac6)) (q (w 0x1cac1fe815302ca 0xfd4069401180d6 0x9fc18440d7829a 0x1e6c0f68481058e) (w 0xf40668197033a 0x1cac00880b701ae 0x5941fe815300d6 0x1da404682a1028e))) (q (q (w 0xf600687ae8023 0x802008c2a10022 0xe0c273406b826a 0x35e44a85f0811b) (w 0x48e2e684f90765 0x2892097c6011419 0x2fc14f41358aca 0x12943ba4153858e)) (q (w 0x75620181d482db 0x5f20d8c1b111b9 0x17940d1853d0cea 0x5b20d1c5870b5e) (w 0x262c118416d80e2 0x238401882f883b7 0x10cc24182688063 0x7763b9816d0ed6))))) (q (q (q (q (w 0x1834255836b0349 0xc040c741a58032 0x69c34c869f0476 0x63e2d384c302ae) (w 0xd4436e80590295 0x77419c83e30656 0x130c3bc8287031e 0xeec0d28773045a)) (q (w 0x5b43b5856d14b2 0x643b682310126 0xfac3ba80fb0ec6 0x7aa0a5c7690276) (w 0x1dcc0c7885b07b2 0x17f430683290ef2 0xf0c17a8443082a 0x5b43b5856d081e))) (q (q (w 0x3ec3b182310126 0x1dd400c876d0b1a 0x24e3b4813b07d6 0xa4c14487b50db9) (w 0x3e410183e3065a 0x1de425e8287031e 0x1dcc0ee822d0986 0x1dac2b687650ede)) (q (w 0x3ec3b1823102da 0x1dd400c876d0b1a 0xfb43b4813b07d6 0x1ce207cc0930296) (w 0x52c20580f90c1a 0x1da41f587750126 0x7cc14481108127 0x1dd207cc6e503de)))) (q (q (q (w 0x9720a5c3eb10da 0xce414387790bfa 0xcac02c83cd06a2 0x1a740e281570de6) (w 0xa0c36f86d90ce2 0x3ec3b6876300fa 0x130c03887750032 0x8c4201814b0ee6)) (q (w 0x5b43b58061000a 0x1663b480930e0a 0x14fc48a88470485 0x1b5434483e10a8e) (w 0x1c6204821680c3 0x1f9203ec00301f5 0x140064093800a 0x162006c0050542))) (q (q (w 0x1543f040fb83f2 0x52e0b1824080ab 0xc7410e856514dd 0x54a0b6c26f049a) (w 0x54e1358591024a 0x175a0c7c7471371 0x223a0d2c5d51382 0x13b4452864503a6)) (q (w 0x5860b08058834f 0x9a0e9c4a300b1 0x108c02c40278522 0x7ae2af8a6683bb) (w 0x5a20c3c18700b1 0xfac3cd41698592 0x15e02b805883f3 0x1d242e8812301fd)))))) (q (q (q (q (q (w 0xe00180588247 0x162100c8770bc9 0x17ec2e9421794fe 0x29c030422d8b62) (w 0x941d6844080c3 0x1ebc0a387c50902 0x1f9400187e1001a 0xefc142860900de)) (q (w 0x6fc395423b81fe 0x182407f83bf0476 0x6fe00187e10ac6 0x275211dc6090741) (w 0x154c2d9823b0532 0x18242bc81bf03e2 0x154c2bc8298837f 0x1be211dc60903e2))) (q (q (w 0x2b140ef872b024e 0x16d411d89d502e6 0x18243a481f10b66 0x6fc269800d0f5e) (w 0x4944f4872a82e7 0x5cc20880ff0e1e 0x182400687af037e 0x29c12888ee82e7)) (q (w 0x94091864509d6 0xb3c39e84810cd6 0x158c099872b0f8a 0x51c07e84350e1e) (w 0x6a43f2800d0f5e 0xc3f0860900de 0x960b98121050a 0x128c52b874513a9)))) (q (q (q (w 0x16cc2da8769035e 0x18243a4802503e2 0x3fc0d78058804b 0x1824012887d12be) (w 0x2a3c3a0870e804b 0x1f843eb8561028e 0x343d7802503da 0x93c1c740fd8006)) (q (w 0x1f5c07e8481090a 0xd8400187e1004a 0x13f41c740fd877e 0x48e24084850a5a) (w 0x14b40b9c49700b1 0x18241df80fd09fa 0x6fe2578058835f 0x16b40be832d0c91))) (q (q (w 0x13ac26085e5085e 0x11140df852d0a5e 0x229432281af071e 0x3f409187e90d8a) (w 0x18243df87db059e 0x1f8400687af028e 0xe4401287d70006 0xd1c52040fd877e)) (q (w 0x24a40268887095e 0xb043f2879b00b2 0xa3c11b873d1032 0xf2c30482a1028e) (w 0x1cac09087410e1e 0x12143f4404d8266 0x2422091c38f060e 0x1cf43b4828507e6))))) (q (q (q (q (w 0xe5c02287e5029a 0x484099872b009a 0x48c361866d0c12 0x51c01287d70d8e) (w 0xe9c07f417d8542 0x24d443a8947069e 0x18241e5849502fa 0x943eb86c70246)) (q (w 0x1320bec2a1028e 0x48c1cb86cf0ce2 0x133c26c8045045a 0xa840a380ff13aa) (w 0x38c01287d70c12 0x3f439540458fa6 0x6a43f2860913d2 0x1da026c2a1008a))) (q (q (w 0x13ac2968a57122a 0x1da432285370bd2 0x1cf43e2866b0902 0x1f5c2b081470e92) (w 0x5f444882a1004a 0x105409087410e1e 0xb3c1e586090872 0x1f9426781330e56)) (q (w 0xe5c2eb4025808a 0x16cc0128285051e 0x133c21c81330856 0x1c3c1e5860901fe) (w 0x9602680450e82 0x162022c16300b1 0x52c02c404d8342 0x3f60ae805880ef)))) (q (q (q (w 0x162024c04900b1 0x59402c40ff8312 0x2b411382468247 0x57605682448297) (w 0x1620b1c4010df9 0x60c02c4165832e 0x1de059807682fb 0x1620c1c2790855)) (q (w 0x78a0c4c1431242 0x1d402c4197822e 0xba4110818280eb 0x6861f582ac8307) (w 0x1c30182a700b1 0x120403a41a98286 0x205440482ad05ca 0x60a03ac1a10352))) (q (q (w 0x454406861300d6 0x1c0c480b1045e 0x1d42ef81a10286 0x1fb4210805880d7) (w 0x1c399804b02f6 0x2b403582f700ea 0x45420d84030166 0x62405882ad04e6)) (q (w 0x162025c1a10f4e 0x2b417b804b01ce 0x50c1a681890166 0x62405980ad05ee) (w 0x1484221404b80fa 0x1d62d3824280d7 0x56a03ec19d00b1 0xe2c4ea40e7873a))))))))) (q (q (q (q (q (q (q (q (w 0x17542eb815b87e2 0x16c41cb888d1252 0x5ee14280c10fc6 0x1c720b1c1630f99) (w 0x2cc0568015024a 0x6261f5872a8307 0x1c74094804f0de1 0x13c377419d8e02)) (q (w 0x6740928127002a 0x36c33180e1018e 0x24f413240158242 0x88c00a8183019a) (w 0xfac37e40158242 0x4841a641838df2 0x2cc05682f6833b 0x5600a819d157a))) (q (q (w 0x67600a80b11579 0x48400a80b101b5 0x1ccc09381628353 0x7c17b41638242) (w 0xd2a00fc223071a 0x49c0c441af87d6 0x58c0d7804f0306 0x6a406680c7003e)) (q (w 0x2c4070819d0242 0x16200ac121002a 0x3f41d7401f830a 0x58e2d883a4809f) (w 0x80a0c2c19b00b1 0x161417c41898906 0x67613589be8337 0xd720d4c5850449)))) (q (q (q (w 0x17ec03741af8ace 0x77e2b8820a80df 0xc209ac2710269 0x15e402940318b0a) (w 0x5662bf815880a7 0xb120f1c26f0539 0x4f400941f18afe 0x4f60dd82308027)) (q (w 0x84a077c12501dd 0xa4410641bb84d6 0x2e613580b88407 0x18204ac5910129) (w 0x81402c4061852e 0x8261048058840b 0x1620afc15f00b1 0x124402c420b8422))) (q (q (w 0x8462548058841b 0x162109c49d00b1 0x7f402c4215842a 0x17602e805883fb) (w 0x162028c05100b1 0x60402c417f82fe 0x59e0b380588303 0x1620ccc19900b1)) (q (w 0x17403e4059833e 0x236291808c833f 0x88640080190fe5 0x362112c2911445) (w 0xcd4016422780ba 0x6fc1ab402d82ce 0x61c4ad422d80ba 0xb242c58254845f))))) (q (q (q (q (w 0x90600f82608477 0x90e3f181f10fc9 0x2a1c06f80cd05ed 0x93e02482f6848b) (w 0x1e6a0afc15f02c9 0x9c413687af01ee 0x946146878a81ef 0x97606680c705ed)) (q (w 0x372062c0c90189 0xb1c125426980ba 0x93e028824e8497 0x43e1ee83db021d) (w 0x29c2018565043d 0x7b40c2421f851e 0xd1407f847e84df 0xa6610d891484ff))) (q (q (w 0xa76066801f1469 0x63214fc05d1091 0x6120c6c3310942 0xbda0c2c17502aa) (w 0x64c03e42a780a2 0x62c02c4193809a 0x6b20c5c26704ca 0x2254114826702fe)) (q (w 0x82402642298f32 0xb161158802855b 0xbdc102805102bd 0x155c2ac822b041e) (w 0x8bc14e81870aa2 0x155c109847a82bf 0x57c11781870a12 0x31e06382c482bf)))) (q (q (q (w 0xd8a086c10d0f81 0x1f2107c187041a 0x7c024818b8316 0x9840768198845f) (w 0xecc1c08352858b 0x16c426c81630ba6 0x13ec13f4163872e 0x3f402642e3837e)) (q (w 0xde0c08037035a 0x5f60b9817d09fd 0xc7a0c0c48b0e99 0xb9627d837f11e2) (w 0x16e428482050359 0xba62f985f5062e 0x2201bc0370331 0x13742954199877e))) (q (q (w 0xa5c0ef42f9878e 0x6f40e1804c83bf 0x70e115824e837b 0x13e1cb82b3009d) (w 0xef402781dd0349 0x13e00385b1072e 0x1320b1c1630011 0x6cc0fe8037054e)) (q (w 0x52c0e980b10226 0x5b201bc123073e 0x160448d82c702f2 0x17ec20880128163) (w 0x44e09c88ca8027 0xa941e181bd09cd 0x4e619a816706b2 0x9120b6c13b06d9)))))) (q (q (q (q (q (w 0x1ca20bcc05d1292 0x28c01680d90162 0x7e410e82bd011e 0x5e609d81788163) (w 0x86c160897d05e5 0x5e41398915046e 0x18b433882710b26 0x38c0b788a90e56)) (q (w 0x60a0d9c3eb0bf6 0x6740f1836d0026 0x22a439581b303f2 0x18b42c980e302de) (w 0x9c42b285970d9e 0x17ec1f587df060e 0x5e410880b08027 0x9c1b687d70276))) (q (q (w 0x4c20d8291043e 0xfac1bb87df00ba 0x18b433486710d8e 0x9c42b285970d9e) (w 0x87c0b64013860e 0x94116841b0646 0xf2c1f5827100ba 0xc1c0098601037e)) (q (w 0x9cc1fc80608027 0xcac0ec813b0872 0x8b4524818d0646 0x9c42b2859300ba) (w 0x1bc20d86010796 0x12143ef87d707d6 0xfac0098481090e 0xb2009c2a306ee)))) (q (q (q (w 0x3f4156406f8422 0x63620182828163 0xa140d2817102f5 0x9cc454872b1032) (w 0x38c15a81f902de 0x17ec2d88397009e 0x4415181470b26 0x9cc060818c809f)) (q (w 0x4ec17041718b26 0x106c261817082f7 0x443eb8513009e 0x13e02e817b07d6) (w 0x94524845306ad 0x1f7c0df83cb0c02 0x17400887d7009e 0x1b1c41286cf0ce2))) (q (q (w 0x51c2cb86c5114a 0x1f642b183eb0546 0x5c600983eb060e 0x141c784870fbd) (w 0x121400887d6831b 0x4c0b883eb06ee 0x5c602e817a8027 0x5ee0998197106d)) (q (w 0x65e12f80ed02c9 0x10603e80410325 0xbda009c1a10025 0x174063829d06be) (w 0x3ec15c40c78422 0xd1a09fc13f0632 0x50c14e806b04f2 0x1c0ff860300ba))))) (q (q (q (q (w 0xada035c09d02de 0x67c02c81b705a2 0x2760c3821300ba 0x69607181f51509) (w 0x25c1988a3f1509 0x36417b82a50132 0x3c09d802d0212 0x8cc1b6809f02aa)) (q (w 0x9c42b18915044a 0x2740fc821d00ba 0x28140d2841b0522 0x1c0098213088e) (w 0x49c09b8182805b 0x164c40c824b06da 0xbda04bc271000e 0x4cc007812b04c6))) (q (q (w 0xf841e682068133 0x1e420181830a7e 0x10a404c870f038a 0x158c2c980970e56) (w 0x17413883eb0fbe 0x106c148809d03f2 0x84c2238a05034a 0x25e0098345000e)) (q (w 0x27c053816d01b1 0x1f204bc05d012e 0x66c163872902ce 0x1a243368097016e) (w 0x195432d88910cbe 0xfac23e8345005a 0x111c04e81f900ba 0x2660098213000e)))) (q (q (q (w 0xd5c08f83cd03c1 0x1cac04b84290266 0x238c48d80b70582 0x197c344866d0352) (w 0xb432a865b1122 0x281404c817501fe 0x29cc02e83eb088e 0x84c04e81f90b26)) (q (w 0x110a016c0070026 0x1c4071813b02de 0x106c1b685fb0382 0x1b1c3168027122a) (w 0x1f5c24487e90d9e 0x29cc0fc821d005a 0x4c3ef8593013a 0xc8413883eb000e))) (q (q (w 0x82417c40278b26 0x154c2f780d703b2 0x5cc27d818708f6 0x1ce41b6402d8c02) (w 0x1cac09380b902b6 0xbac37c82c1084a 0x7b410a85f10bde 0xa2c17288f10a4a)) (q (w 0x180427d85630796 0x5cc1f5802d0f36 0xc840038013004e 0xbda013c1a10b26) (w 0x5f450281ad0396 0x48c1cf81c9006a 0xb8c0b9844700f6 0x4c003809c80e3))))))) (q (q (q (q (q (q (w 0xfac013801080f7 0x19c4412804e812f 0x12243f486cf0d8e 0x1ec53980970fae) (w 0x164c19087df028e 0x58a027c3eb004e 0x1c203dc6010fa6 0x1741ac4071800e)) (q (w 0x241e3809785b6 0x180403d807106d6 0x13c27d8173032a 0x6840138013000e) (w 0x22044ce82e8804f 0x180c21482e71342 0x38400e80b4809f 0x123c0fa401d950e))) (q (q (w 0xa444664071888e 0x6540c0800880f7 0x13204cc4fb0c02 0x276028821102ce) (w 0x80205ac1411179 0xe1a05cc58709da 0x14403740d789ea 0x38e00381ac80df)) (q (w 0x23f207fc00705b1 0x1c1584109800e 0x4ae0038930823f 0x3b209bc00705d5) (w 0x1c13d40ed800e 0x57e003815e82b7 0x4fa01bc007006d 0x1c186413f800e)))) (q (q (q (w 0x59e003819682c7 0xb120b6c00705c9 0x1c016416f800e 0x5f60038228805b) (w 0x19a003c007009d 0x3d413a801706f6 0x19b4315830b01e6 0x241436a81f703de)) (q (w 0x2034485870300c2 0x204c14785711002 0x6f40b082a4802f 0x2840528000809f) (w 0x3fc18a4001843a 0x36c055824e80cf 0x2f412a40a181be 0x23ac36f86690c6e))) (q (q (w 0xb1c135821d0b16 0x81403340a58522 0xca033c109025a 0xe44157408b8116) (w 0x1d442381de817b 0x41e02b810681ff 0x169c19d8419031d 0x275c1058058825b)) (q (w 0x60637e8213030e 0x6fc10481bd1231 0x34a0adc60102b6 0x4aa0c7c047150e) (w 0x19e084806701f6 0xec4102811d057d 0x17d44408067062a 0x1b2033c2e70262))))) (q (q (q (q (w 0x62a036c4df09c2 0x5cc0c382650386 0x5ac046835881f7 0x1fb4108809d054a) (w 0x20b40aa832b089e 0x17414f823907c2 0x1b64316862f0d0e 0x1d439986df0da6)) (q (w 0x87453985a712d2 0xf3c14b856b0f4e 0x204c20180a70fc2 0x19a046c7b9001a) (w 0x180c0a180070852 0x1c02e801c800f 0x50c38b808d102a 0x44a003c7b9001a))) (q (q (w 0x50c050882d00a2 0x71a00ec0070f72 0x19e0b1813f040a 0x11fc1ab8a1b00b1) (w 0xfa423487f90426 0x19a44b0868f04b2 0x107437686e50dce 0x20542d3893f05a6)) (q (w 0x34409821d14e6 0x1e9c39980bf079e 0x384486893d07ce 0x1c00e87e100ba) (w 0x19a00ec7b90286 0x1ee4003801d0c06 0x8c2003c7b90052 0x9ac3f0881501fe)))) (q (q (q (w 0x7638b87a7000e 0x1fb437e8211020d 0x5c261832b0252 0x29c20186e100c2) (w 0x7447a88130ad6 0x1c5c0a987330266 0x1e9c135821d0fc2 0xb5a00bc007101a)) (q (w 0x2bc037401d83ee 0x1be13581e680cf 0xec16b816104dd 0x46c08c82c1026e) (w 0x1bc40a84290122 0x243411288910cda 0x19c4168227013e 0x4ec406826b0422))) (q (q (w 0x5c02e8231000a 0xee3f087a7000e 0x280c160801d0df9 0x27b404883f90236) (w 0x205433686df0852 0x89403782030c5a 0x1e9c1358227013e 0x230411d401d8276)) (q (w 0xaec03f408d900a 0x1b4407483250046 0x4ec17a802f1406 0x80c1ed89ec805f) (w 0x141c4b5407f904a 0x89408787f90426 0x3c4f686df0c5a 0x5d4160802f07f2)))))) (q (q (q (q (q (w 0x1fc330825704aa 0x32404688150852 0x130c00e80b7105a 0x874539803b0fda) (w 0x1417e880d04d6 0x1e9c00b82310522 0x170a00ec0070fc2 0xfe400789ed017a)) (q (w 0x21c03485eb1406 0xf340f681ef102a 0x1bb437e82d70cae 0x19a409388250cd6) (w 0xb1c04a86610cbe 0xa4400e873306ea 0x4ec02e85710462 0x1f843e5880d002e))) (q (q (w 0x3e3d3800704d6 0x5e2b5840300c1 0x14ec322843f02a1 0x243411283430caa) (w 0x14a200ec717013e 0x7b42758825047a 0x8ec22b80e50cc2 0x5c00e8227016e)) (q (w 0x182440982910b4e 0x4cc0758323102a 0x1c135821d0216 0xd64195822d0f4e) (w 0x3c0df805d0796 0x4ec3008322803b 0x4f432b8717102a 0xb1c33486ed0462)))) (q (q (q (w 0x8b400e873306ea 0x3c1e5805d037e 0x1f843d3800704d6 0x1fe40328180800f) (w 0xfa43ab885b0732 0xb5431e85dd0c8a 0x107441486df0da6 0x1f2c40a888b00ea)) (q (w 0xf3c2b8880d1002 0x8c414b8403014e 0x1ccc0bc87170fc2 0x50c06f80b704ee) (w 0x1aa007c00700ba 0x1c007815f018e 0xb04342400f822a 0xcac01083c507c2))) (q (q (w 0x86108804e803b 0x61c03281890ff1 0x1b4c133863d114a 0x27b416082cb0dbe) (w 0x843f684c315a2 0x1bf420281f7003a 0x1f2c0be80b501ba 0xf3c2b8880d1002)) (q (w 0x8c414b8403014e 0x1ccc0ed8815024a 0x5e438b805d1522 0x3c3dc87e1000e) (w 0x861088138803b 0x120427581870dd5 0x624068851d0ff2 0xb041658925076e))))) (q (q (q (q (w 0x1f2c0fb8ad100c6 0xbe26181251002 0x50404083ab122d 0xbc37e83cd06a2) (w 0xf8402f837b0656 0x1a1c35c80f501e6 0x1b6436d863d114a 0x130c4f686df0da6)) (q (w 0x1c3406680210fda 0x2a443998125003a 0x100c14b800f0f72 0x15c41e78231014e) (w 0x1740bc8717022a 0x3e00387e1101a 0x1c5c3f081db1029 0x1ee4548873302f2))) (q (q (w 0x3c02e80070052 0x8bc10483fe803b 0x3ec00e860102fa 0xf2c11681bf000e) (w 0x4bc1a3401d801e 0x76c0c3825f102a 0x1c34066802b00fa 0x1ccc01487b9003a)) (q (w 0x2a44524822d0e2e 0xf2c02e81bf02f2 0xc3f08007001e 0x3e01885be800f) (w 0x1eba00ec38f0ff5 0x5fc130400d801a 0x3600687e2805f 0x1cda01dc0270f55)))) (q (q (q (w 0xf1c0cc404f804e 0x18614d87a880bf 0x2444432810d0151 0x191436786690592) (w 0x15fc2b285970d8a 0x28f2031c00704e2 0x1c13885650362 0x3c4724069851a)) (q (w 0x1fc2007c0070592 0x111c061406b804e 0x9c3f24075841a 0x206013809280ff) (w 0x68c2f4853d0105 0x20e16487db0712 0x274a043c0270e35 0x20a046c1d1099a))) (q (q (w 0x1a6003857f00d2 0x2922041c3eb000d 0x62c3ef834b0056 0x12040c3805d033e) (w 0x1c4c19580168057 0xa402e8a490f5e 0x120401587f702f2 0x76015801c802f)) (q (w 0x1c00e80f7002d 0x1c24487d6802f 0x9c4f78058803b 0x85c10783a900ba) (w 0x1f64014c007030e 0x120400b8513003a 0x152436c83f6802f 0x8d4226845107ae)))))))) (q (q (q (q (q (q (w 0xa4416480f10466 0x1f9401e821d0b4e 0x297c2b287d70f36 0xae00b8007004e) (w 0x1663f180250019 0x1f7c00380f70056 0x36405287288057 0x23c09d83db0123)) (q (w 0x224078870f046a 0xa4417b82c900f2 0x1b5c01e821d0b4e 0x1e6c02c87e50d86) (w 0x17401380f70fbe 0x112c39380070aca 0x24e0b68a088113 0x6ac23d84eb03f5))) (q (q (w 0x5c044409582ea 0x242015c7d90056 0xf6c051813b00ce 0x3fc037870f013e) (w 0x144c39385650b7a 0x9c199803d00ba 0x7ec0074067800e 0x197c32281ef0a2e)) (q (w 0xa3c32a814510b2 0x1c2b2819d014e 0xc41288094801f 0x197c322866d11ca) (w 0x144c00386551122 0x26c1d1406f8592 0x241a285b305ee 0x2260038027065e)))) (q (q (q (w 0x2461a083bb06ad 0x1b41a485cb0431 0x40c0298075006a 0x23740478155020a) (w 0x15e410e80070aca 0x22201ac4110276 0x26c01a82850046 0x111c289806f065e)) (q (w 0xccc01e879b0fb6 0x4ec2bc8007004e 0x1c400485b30822 0x9fc0f480428013) (w 0x89c05582f7068a 0x24440ba80b704c6 0x22011c05d11ca 0x1f8c007870f0122))) (q (q (w 0x9c01e833300ce 0x1f6c07b879b00ba 0x1c24480170902 0x263ec802b003a) (w 0x1fa007c0ef0e55 0x1e6c539859702d2 0x6d4167872a802f 0xb407d87e50196)) (q (w 0x1f643ed8727000e 0x164c00b82910fbe 0xf439380070aca 0x1c07b87df00b2) (w 0x409a40178012 0x874316872701de 0x1b3c33482c90062 0x1c2b282710b2e))))) (q (q (q (q (w 0x130c4f5803c8003 0x99200ec0070b4e 0x3bc39580cb0532 0x15fc2cb86cf0c5a) (w 0x16a015c0070aca 0x61c015870f0276 0x1b1c412801d001a 0x1f5c2b2857f0b2e)) (q (w 0x8a015c00701ee 0x84c09d80238122 0x1e6c000870f00ba 0x209400e800d0056) (w 0x165c36786c70cd2 0x144c2b285df0afe 0x1fc3eb800701ee 0x5c00480070fb2))) (q (q (w 0x7601e8006801b 0xae1df84250125 0x8a014c20d0051 0x1c3c09d85df00ba) (w 0x1b3c334820d0002 0x3dc2b2857f0b2e 0xa43cd8009000e 0x3400b85130fb2)) (q (w 0x6003801d00fe 0x26300802b0131 0x119400383eb0001 0x1c03182bc8003) (w 0x1ec0c288c2801b 0x1c13685a70aca 0x235200bc291043a 0x10ec50a841508ce)))) (q (q (q (w 0x5c1fc83db07aa 0x1741e581bf001a 0x5243ef81ed0276 0x159414882c904fa) (w 0x9b43ec83070e4e 0x169c03c870f043a 0x1c00080130fca 0x1c041803d0106)) (q (w 0x100c09283e4801b 0x5e4548836d0e56 0x1594138829100ba 0x1c00080130fca) (w 0xf4041800d0f36 0x1a2006c083000e 0x19c431688a50c8a 0x165c0bb86cf0d8a))) (q (q (w 0x1f7c0c684ed0376 0x1f941838565004a 0x404187d90026 0x1c138800d0836) (w 0x2a44007836c802f 0x9402e8179031a 0x1f94138801700c2 0x20c00380010026)) (q (w 0x20c01e800d0836 0x1e0088001800e 0x64a006c3c908b9 0x1eba007c2f700a2) (w 0x32008c0010096 0x1341cf81b9037a 0x91a006c0010246 0x405640138002)))))) (q (q (q (q (q (w 0x7600080b2802f 0xe7a011c001072d 0x411f40258002 0xae00082228053) (w 0xbc2016c001023d 0x41da40318002 0x10e00083c8806b 0x1032029c001022d)) (q (w 0x416e405b8002 0x18e000814c80c3 0x402033c0010491 0x409140698002) (w 0x12e000804a80db 0x112037c00102b9 0x400a40458002 0x1c600080fc802b))) (q (q (w 0xda03ac0010295 0x40ee40378002 0x1de000807680f3 0x2c203dc00102e1) (w 0x40bd40838002 0x12402088688003 0x11940128075001e 0x1a007c1d300da)) (q (w 0x1294406808987d6 0x5c06d400f801e 0xdc402980c505ee 0xa2414980e680a7) (w 0x23e0da877103ca 0x1ccc029c13300a5 0x24e13981db0123 0x122c0048815006e)))) (q (q (q (w 0x3c3fc82a106ce 0xd9c3dc808906ce 0xaa2004c04b0112 0x3c00487f70032) (w 0x106c00181148013 0xde03f87e0801f 0xbdc0eb8a951279 0x84026800d00fa)) (q (w 0x24289821100ba 0x1b401280750096 0x3609488208013 0x1600380050011) (w 0x13b4140808b034d 0x1d417b40078c8a 0x14036802500b6 0x90407681648013))) (q (q (w 0xac0048049003e 0x16002807900da 0x2620d8081001d 0x3e2bf858b0f4d) (w 0x1f5a010c86d0fd9 0x841f58025800a 0x232010c0050fd6 0x1f7a024c4850ac2)) (q (w 0x1ec1b6404d80b2 0x166164857f03d6 0x16402dc0530e55 0x38409088c880b3) (w 0x9cc06080630806 0xddc03d805d0d86 0xbf41648059090a 0x16601085610b26))))) (q (q (q (w 0x105c04780490c75 0x7943b881cf073a 0x191434d82cf0d82 0x1b3c338867b0d8a) (w 0x165c3638825035e 0x842d3857f0ac2 0x12600a87db00b6 0x67c0c580450695)) (q (w 0x12141bb805d030e 0x1640fc80490902 0x1f7c02687270042 0xf2008c0110542) (w 0x21b400887e1028e 0x861f580118fbe 0x1ccc0ed807b0e2d 0x14c008804b0f72))) (q (q (w 0x1ee2010c86d0042 0x76c39840498096 0x1ec02e87150002 0x840c880210022) (w 0x8603d870e8023 0xaac37c80b70169 0x13b42b087e91146 0xb3c15080110906)) (w 0x26c025024a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1302664),(1,249),(2,229),(3,4605276766547374628054011181824168053354905644),(4,1032316),(6,96718234826099057001472017),(7,136351656697975),(8,1040496),(9,134152365310100),(10,12281454625),(11,1220755),(12,2040039),(14,1220741),(15,12282290311),(16,704540),(17,2072821),(18,819286),(19,2089081),(20,16443023509),(21,1499315),(22,12685000861),(23,104465887019183),(24,17114259615),(25,32039153918684608174850087),(26,14020628943906246459421),(27,16644030550),(29,100064014835766),(30,8120877120),(32,8560325187529149284488),(33,15235252388),(34,1351813),(35,1044962121102794887),(36,16643981376),(37,193),(38,2576158204646046481408322194104349),(39,86869875302430),(40,1122437),(41,159),(42,12952993878),(43,1187977),(46,137),(47,16175022289),(48,12282282134),(50,386578382959305066761281567924922548912145),(51,1187973),(52,1148552060566388923),(53,125352782274660),(55,16376103059),(56,1417381),(57,38388006967746293205024816),(59,1540229),(61,157),(65,132506721820808),(67,85770363674652),(72,16643981342),(73,9150287691928849539137),(75,77380550699847784446329040),(90,1228945),(92,314473646385435442613838282814),(93,11437373172956122243091),(96,864776898751414333),(103,9150409306713055330424),(106,21104030033901641661387213545088237624),(107,2576175538829833547640355621912620),(113,12483674284),(124,521333357602486625273169182695410842968113),(136,567611759503734256304188129306130849841196),(138,16980574328),(150,38388006967746293205229647),(163,66526225375289),(167,87970058125444),(171,13134644792563942072388),(172,314474553374984089761181564984),(173,1148550411030290568),(179,7047507517102942773384),(183,8560140531148065652900),(185,16175145191),(193,16644177936),(195,15503646887),(199,4706091019216195339509124987756680),(202,140203907670235),(223,1974505),(230,59489443474633438990124932787111059488),(234,1711436586065338397),(237,572004985794191389),(248,314474553374984089761181302840),(265,1908967),(272,8053940326),(278,16174940358),(280,1015895),(289,5152355997681610293754724268605496),(297,38388006967746293205024828),(301,38388006967746293205286972),(302,12282159236),(308,1228948),(313,16644276252),(323,38388006967746293205090369),(336,983126),(360,140200551833772),(365,633901471333153050184327495877),(367,911231467998003576728762228781),(374,1040432131183337631),(379,9798992004),(391,38388006967746293205008432),(393,16174915717),(398,1491011),(403,14631461010),(411,125358017388676),(415,14020097521898996146268),(419,126457663250566),(437,9408974517204690960591),(439,15436906723),(441,37783433336941040001228877),(452,14093884496544365289527),(458,108314110443653),(509,309517049787010571166598676524),(515,14020088509751603241019),(525,2064508),(559,14093884498193834369086),(635,134702926586022),(648,76775645027646455489609894),(717,14093884496544566927454),(757,1148554259388268664),(771,10671497351),(781,1769950938648330244),(798,3547421),(802,3383679),(820,3547447),(824,3547457),(845,3416421),(846,3449189),(848,38388006967746293205008422),(859,2393604140929220610521119093817382),(860,3481969),(878,314474553079800153585719427120),(902,1116993323036344440),(915,67),(952,38388007003775639510040632),(994,2576165636215955190226369040875551),(1000,299616552193046385068060434461),(1027,10804772880),(1042,3416445),(1043,3137917),(1072,14093884498194169970750),(1105,20106967047816328580607980009158869009),(1106,3383655),(1142,8855464076159572877366),(1148,114852565098911132782436397),(1180,14093884498192089202719),(1211,2535581005434108737882547498123296),(1231,140752253591647),(1235,9297978754048064987190),(1237,9298194926832661831741),(1257,107598678076773038438522948),(1277,136354877857879),(1316,132506722009224),(1347,10738622600),(1352,12282224776),(1384,2535581005434108737882547497992209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xf34037804705ed 0x84c37c828500ce 0x1f642b088a30f8a 0x9416780110542) (w 0x11c24482a0808f 0x1e6a012c0250022 0x4940078025009a 0x1cac20d80230042)) (q (w 0xfe44cf402180a6 0x90c0ac87710182 0xa842b084c30912 0x16f430a82c90fae) (w 0xbf400885130042 0x442023c0050bbe 0x13cc36382890526 0x3542cb81f109ea))) (q (q (w 0x1e9c47685610912 0x4428987db0f3a 0x1c9c0238005001e 0xa4c1fd400f8042) (w 0x8627a84f30512 0x9416f81cd000d 0x174548872b059e 0x3c12687db002a)) (q (w 0x1b1c34d86cf0ce2 0x1b3435c86c5114a 0x442bf84890b2e 0x8c00287d70ac2) (w 0x8406a40078542 0x130c244824302b2 0x177c3eb82a10ac2 0x106c3ed87270022)))) (q (q (q (w 0x1e0018005000e 0x1e00381470541 0xb2422f882703a9 0x443ce87110fce) (w 0x94a007c0050b4e 0x860088073060a 0x23e419f840701ad 0x19b4322882510c2)) (q (w 0x130c2b385a70cd6 0xc0c18740238022 0x8417f80110042 0x154003803c8043) (w 0xfac003c0070f5e 0x1a0400d861a804b 0xee405d815708aa 0x7dc1b986690d36))) (q (q (w 0x1cc05c86ed0dca 0x159c2d382c90712 0x84276812d0986 0x44143833d088a) (w 0x1a00dc483000e 0x1ec04940218462 0x4201ec025000e 0x181c0a7401b8036)) (q (w 0x1bec403805700ce 0x8c0ed800d0e5e 0x6c11087131356 0x4400385890592) (w 0x6401085bd004a 0xb0c0f98032801b 0x94c18786a1059a 0x1e843cf89a7050e))))) (q (q (q (q (w 0x6403d800f001a 0x4401085bd007a 0x94024400d863a 0x122006c003001a) (w 0x96c2cd86dd01f2 0x169c3e58801083a 0x84003812d0986 0x4401287ed0906)) (q (w 0x3e0128091000a 0xcfc201807b04e5 0x1c49c86e5104a 0xb0400880210fda) (w 0x1fe4015818704c2 0x140068025001e 0x1140b78042800f 0x1ccc17680cf0a22))) (q (q (w 0x61c1098265000e 0x144c2ef800f0ff2 0x3401580250022 0x1ac3f640078006) (w 0x22006c007000a 0x14c027400f800e 0x1ec04382950fa2 0x159c242803b000e)) (q (w 0x46003800d001e 0x38c193802900d1 0xfc281836501ba 0xe5416d83370016) (w 0x20c5248041068e 0xf2c0df822d06d6 0x1402e836f0c02 0x2a1c01c80d28017)))) (q (q (q (w 0x5041e680b5010a 0x2b444bb86fd03da 0xb1c092800b101a 0x1e9c40a85bd0e66) (w 0x1c201829500ba 0x119403d871700a6 0x2e008800f001a 0xda006c69d13a5)) (q (w 0x461f5800f800e 0x6601582ef005d 0x7c17b801704d1 0x37200bc70d00c2) (w 0x19200dc051003a 0x1b7c35b863d09de 0x2b4401a81f70596 0x17aa00fc4450986))) (q (q (w 0x14440a815b0626 0xf740064021800e 0x130c01a801f0db2 0x60c010880d0906) (w 0x200400a80e10282 0x27ec3f6856d0f96 0x100c14280310e66 0x8c400c802d0e2e)) (q (w 0x59c27b817508ca 0x1dc02888150036 0x5c022801d0026 0x2c0158011001e) (w 0x1f92005c005000e 0x3601383eb000e 0x18040ca805f012d 0x20543fc817309f6)))))) (q (q (w 0x1400681150016 0x63c05a400f800e 0x2b4437e8141079a 0x1c5c2018295024a) (w 0x24403d8001058e 0x1e9c3f6821300ba 0x203400580090ff2 0x14003800d001e)) (q (w 0x1440b380768003 0x2054168807104ba 0x1fe40c3826504c2 0x2c00680010056) (w 0x1ef2000c003000e 0x1600380010096 0x400280270091 0x6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h20 h42 h44 h64 h76 h92 h100 h106 h107 h112 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4156,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1217,(R u42 Z2347 42),(R u112 Z3298 112)⟩,⟨(R Z352 u69 69),(R u85 Z1490 85),Z2647,Z3690⟩,⟨Z716,Z1608,Z2840,Z3940⟩,⟨Z968,(R u101 Z1933 101),(R u57 Z3001 57),Z4037⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1251 57),(R u112 Z2411 112),Z3325⟩,⟨Z465,Z1532,(R u100 Z2685 100),Z3784⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R Z2885 u64 64),Z3964⟩,⟨(R Z1041 u92 92),(R u101 Z1986 101),(R (R (R Z3103 u92 92) u108 108) u123 123),Z4059⟩⟩,⟨⟨(R u65 Z130 65),(R Z1335 u92 92),(R u112 (R Z2486 u108 108) 112),Z3463⟩,⟨Z532,Z1553,Z2753,Z3837⟩,⟨(R u112 (R u76 Z821 76) 112),(R u100 Z1797 100),(R u57 Z2925 57),Z3985⟩,⟨(R u85 Z1108 85),(R u112 Z2046 112),(R Z3180 u64 64),(R Z4084 u107 107)⟩⟩,⟨⟨Z258,(R (R Z1389 u92 92) u123 123),Z2591,Z3574⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1586,Z2797,Z3880⟩,⟨Z922,(R u101 Z1889 101),(R u57 Z2948 57),(R Z4018 u20 20)⟩,⟨(R u85 Z1167 85),(R u42 Z2142 42),Z3231,(R Z4130 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1221,(R u112 Z2358 112),(R u112 Z3304 112)⟩,⟨Z406,Z1504,Z2658,Z3713⟩,⟨Z723,(R Z1628 u64 64),Z2850,Z3945⟩,⟨Z972,(R u101 Z1938 101),(R u57 Z3011 57),Z4044⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1274 121),(R u112 Z2418 112),Z3333⟩,⟨(R u42 Z479 42),Z1539,(R u100 Z2689 100),Z3792⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),Z2908,Z3968⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R u57 Z3111 57),Z4063⟩⟩,⟨⟨(R u76 Z175 76),Z1339,Z2537,Z3501⟩,⟨(R u76 Z543 76),Z1560,Z2767,Z3860⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),(R u57 Z2929 57),(R Z3998 u107 107)⟩,⟨(R u85 Z1112 85),(R u112 Z2052 112),(R Z3184 u64 64),Z4095⟩⟩,⟨⟨Z288,(R Z1393 u123 123),Z2610,Z3579⟩,⟨Z645,Z1592,Z2804,Z3884⟩,⟨Z927,(R u101 Z1895 101),(R u57 (R u42 Z2952 42) 57),(R (R Z4024 u20 20) u107 107)⟩,⟨(R u85 Z1171 85),Z2196,(R Z3235 u64 64),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1225,(R u112 Z2371 112),(R u112 Z3309 112)⟩,⟨(R u65 Z437 65),Z1513,Z2677,Z3722⟩,⟨Z747,(R Z1632 u64 64),Z2858,Z3953⟩,⟨Z985,Z1958,(R u57 Z3015 57),Z4048⟩⟩,⟨⟨(R u1 Z102 1),Z1288,(R u112 Z2470 112),Z3378⟩,⟨(R u76 Z497 76),Z1543,(R u100 Z2693 100),Z3825⟩,⟨(R u76 Z809 76),(R u100 Z1750 100),(R u57 Z2914 57),Z3977⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),(R u121 Z3132 121),Z4071⟩⟩,⟨⟨(R u76 Z181 76),Z1352,Z2554,Z3524⟩,⟨Z555,Z1566,Z2778,Z3868⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u100 Z1866 100) u108 108),(R u121 Z2934 121),Z4009⟩,⟨(R u21 Z1133 21),(R u121 Z2109 121),Z3204,Z4100⟩⟩,⟨⟨Z305,Z1407,Z2626,Z3619⟩,⟨(R Z666 u69 69),Z1598,Z2813,Z3897⟩,⟨Z932,Z1905,(R u57 (R u42 Z2956 42) 57),(R Z4029 u20 20)⟩,⟨Z1192,(R u101 Z2304 101),(R Z3259 u123 123),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1232,Z2399,Z3318⟩,⟨(R u65 Z447 65),Z1520,(R u100 Z2681 100),Z3775⟩,⟨Z772,(R Z1657 u92 92),(R Z2880 u64 64),Z3959⟩,⟨(R Z1037 u92 92),(R u37 Z1970 37),(R (R Z3099 u108 108) u123 123),Z4052⟩⟩,⟨⟨(R u65 Z125 65),Z1313,(R u112 (R Z2482 u108 108) 112),Z3454⟩,⟨Z525,Z1547,(R u101 (R u85 Z2736 85) 101),Z3829⟩,⟨(R u76 Z815 76),Z1765,(R u57 Z2919 57),(R Z3981 u20 20)⟩,⟨(R u85 Z1104 85),(R (R Z2033 u36 36) u48 48),(R u121 Z3144 121),Z4076⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1367,Z2574,Z3566⟩,⟨(R (R u76 Z613 76) u108 108),Z1582,Z2793,Z3876⟩,⟨Z903,(R (R u100 Z1870 100) u108 108),(R u121 Z2944 121),Z4014⟩,⟨(R u85 Z1157 85),(R u44 (R u42 Z2128 42) 44),Z3208,(R Z4126 u107 107)⟩⟩,⟨⟨Z333,(R u85 Z1478 85),(R Z2641 u123 123),Z3663⟩,⟨Z700,Z1603,Z2829,(R Z3908 u107 107)⟩,⟨Z956,(R u37 Z1911 37),(R u121 Z2977 121),(R Z4033 u20 20)⟩,⟨Z1213,Z2329,Z3292,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4157,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1218,(R u42 Z2348 42),(R u112 Z3300 112)⟩,⟨Z401,Z1496,Z2648,Z3707⟩,⟨Z719,Z1611,Z2841,Z3942⟩,⟨Z969,(R u101 Z1934 101),(R u57 Z3002 57),(R Z4040 u107 107)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1265 121),(R u112 Z2412 112),Z3327⟩,⟨(R u42 Z469 42),Z1533,Z2686,Z3786⟩,⟨Z779,(R u101 (R u65 Z1692 65) 101),Z2901,Z3965⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R (R Z3104 u92 92) u108 108),Z4060⟩⟩,⟨⟨Z139,(R Z1336 u92 92),(R u112 (R Z2487 u108 108) 112),Z3467⟩,⟨(R Z534 u12 12),Z1557,Z2764,Z3854⟩,⟨(R u112 (R u76 Z822 76) 112),(R u100 Z1798 100),(R u57 Z2926 57),Z3986⟩,⟨(R u85 Z1109 85),(R u112 (R u100 Z2048 100) 112),(R Z3181 u64 64),Z4087⟩⟩,⟨⟨Z261,(R (R Z1390 u92 92) u123 123),Z2593,Z3575⟩,⟨Z619,Z1587,Z2799,Z3881⟩,⟨Z923,(R u101 Z1890 101),(R u57 (R u42 Z2949 42) 57),(R Z4019 u20 20)⟩,⟨(R u85 Z1168 85),(R u44 Z2175 44),(R Z3232 u64 64),(R Z4131 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1222,(R u112 Z2359 112),(R u112 Z3306 112)⟩,⟨(R u1 Z408 1),Z1510,Z2674,Z3715⟩,⟨Z724,(R Z1629 u64 64),Z2853,Z3946⟩,⟨Z980,(R u101 Z1939 101),(R u57 Z3012 57),Z4045⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1277 121),(R Z2434 u107 107),Z3337⟩,⟨(R u76 Z486 76),Z1540,(R u100 Z2690 100),Z3817⟩,⟨(R u76 Z804 76),Z1712,Z2909,(R Z3971 u107 107)⟩,⟨(R u85 Z1069 85),(R u101 Z1997 101),(R u57 Z3112 57),Z4064⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z1340 u92 92),Z2541,Z3505⟩,⟨(R u76 Z544 76),Z1561,Z2768,Z3861⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1856 100),(R u121 Z2931 121),Z4001⟩,⟨Z1129,(R u112 (R u100 Z2054 100) 112),Z3199,Z4097⟩⟩,⟨⟨Z291,Z1395,Z2615,Z3614⟩,⟨Z648,Z1595,Z2806,Z3885⟩,⟨Z928,(R u101 Z1896 101),(R u57 Z2953 57),(R Z4026 u20 20)⟩,⟨Z1180,(R u44 (R u42 Z2226 42) 44),(R Z3236 u64 64),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1226,(R Z2380 u106 106),(R u112 Z3310 112)⟩,⟨(R u65 Z440 65),Z1515,Z2678,Z3747⟩,⟨Z749,(R Z1653 u92 92),Z2859,Z3954⟩,⟨Z988,(R u37 Z1960 37),Z3052,Z4049⟩⟩,⟨⟨(R u1 Z104 1),Z1310,(R u112 Z2471 112),Z3408⟩,⟨(R u76 Z499 76),Z1544,(R u37 (R u21 Z2710 21) 37),Z3826⟩,⟨(R u112 (R u76 Z810 76) 112),(R u100 Z1751 100),(R u57 Z2915 57),Z3978⟩,⟨(R u21 Z1078 21),Z2009,(R u121 Z3137 121),Z4072⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1363,Z2562,Z3525⟩,⟨(R Z564 u107 107),Z1572,Z2790,Z3873⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1867 100),(R u121 Z2939 121),Z4011⟩,⟨(R u21 Z1140 21),(R (R Z2112 u106 106) u107 107),Z3205,Z4101⟩⟩,⟨⟨Z308,(R u21 Z1449 21),Z2627,Z3620⟩,⟨Z694,Z1599,Z2814,(R Z3900 u20 20)⟩,⟨Z934,(R u37 Z1906 37),(R u121 Z2973 121),(R Z4030 u20 20)⟩,⟨Z1197,(R u101 Z2310 101),(R Z3260 u123 123),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1235,Z2400,Z3319⟩,⟨(R u65 Z449 65),Z1527,Z2682,Z3776⟩,⟨Z773,(R Z1658 u92 92),(R Z2881 u64 64),Z3960⟩,⟨Z1038,(R u37 Z1971 37),(R (R Z3100 u92 92) u123 123),(R Z4055 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),Z1322,(R u112 (R Z2483 u108 108) 112),Z3456⟩,⟨Z528,Z1548,(R u101 (R u85 Z2742 85) 101),Z3830⟩,⟨(R u112 (R u76 Z816 76) 112),Z1782,(R u57 Z2922 57),(R Z3982 u20 20)⟩,⟨(R u85 Z1105 85),(R u112 (R u100 Z2042 100) 112),(R u121 Z3150 121),Z4077⟩⟩,⟨⟨(R u100 Z186 100),Z1379,Z2588,Z3569⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1583,Z2794,Z3877⟩,⟨(R Z906 u20 20),(R u37 Z1873 37),(R (R u121 Z2945 121) u123 123),Z4015⟩,⟨(R u85 Z1158 85),(R u44 (R u42 Z2130 42) 44),Z3209,(R Z4127 u107 107)⟩⟩,⟨⟨Z343,(R u85 Z1481 85),(R Z2642 u123 123),Z3665⟩,⟨Z704,Z1604,Z2837,Z3911⟩,⟨(R Z957 u20 20),(R u37 Z1912 37),(R u121 Z2979 121),Z4034⟩,⟨Z1214,(R u42 Z2335 42),(R u112 Z3293 112),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4158,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1219,Z2349,(R u112 Z3302 112)⟩,⟨Z404,Z1500,Z2649,Z3708⟩,⟨Z720,Z1617,Z2842,(R Z3943 u20 20)⟩,⟨Z970,(R u101 Z1936 101),(R u57 Z3003 57),Z4042⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1268 121),(R u112 Z2416 112),Z3328⟩,⟨Z476,Z1536,(R u100 Z2687 100),Z3787⟩,⟨Z780,(R u101 (R u65 Z1698 65) 101),Z2906,Z3966⟩,⟨(R u85 Z1060 85),(R u101 Z1988 101),Z3105,Z4061⟩⟩,⟨⟨(R u76 Z172 76),(R Z1337 u92 92),(R u57 Z2490 57),Z3488⟩,⟨(R u76 Z539 76),Z1558,Z2765,Z3858⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1801 100),(R u57 Z2927 57),Z3987⟩,⟨(R u85 Z1110 85),(R u100 Z2049 100),(R Z3182 u64 64),Z4088⟩⟩,⟨⟨Z262,(R (R Z1391 u92 92) u123 123),Z2594,Z3577⟩,⟨Z621,Z1588,Z2802,Z3882⟩,⟨Z924,(R u101 Z1891 101),(R u57 Z2950 57),(R Z4020 u20 20)⟩,⟨(R u85 Z1169 85),(R u44 Z2177 44),(R Z3233 u64 64),(R Z4132 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1223,(R u112 Z2369 112),(R u112 Z3307 112)⟩,⟨Z429,Z1511,Z2675,Z3716⟩,⟨Z731,(R Z1630 u64 64),Z2855,Z3948⟩,⟨Z982,(R u101 Z1940 101),(R u57 Z3013 57),Z4046⟩⟩,⟨⟨Z87,(R u121 Z1280 121),(R u112 Z2465 112),Z3339⟩,⟨(R u76 Z488 76),Z1541,Z2691,Z3820⟩,⟨Z806,(R u42 Z1729 42),Z2910,Z3973⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u57 Z3117 57),Z4065⟩⟩,⟨⟨(R u100 Z177 100),Z1341,Z2545,Z3519⟩,⟨(R u76 Z546 76),Z1562,Z2770,Z3862⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1863 100),(R u121 Z2932 121),Z4002⟩,⟨(R u21 Z1130 21),(R u112 (R u100 Z2055 100) 112),Z3200,Z4098⟩⟩,⟨⟨(R Z296 u69 69),Z1398,Z2616,Z3615⟩,⟨Z651,Z1596,Z2811,Z3886⟩,⟨Z929,(R u101 Z1898 101),(R u57 (R u42 Z2954 42) 57),(R Z4027 u20 20)⟩,⟨Z1182,Z2276,Z3246,Z4145⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4166,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1227,Z2382,Z3312⟩,⟨(R u65 Z441 65),Z1516,(R u100 Z2679 100),Z3756⟩,⟨Z751,(R Z1655 u92 92),Z2863,Z3957⟩,⟨Z1028,(R u37 Z1961 37),(R u44 Z3068 44),Z4050⟩⟩,⟨⟨(R u65 Z116 65),Z1311,(R u112 Z2476 112),Z3427⟩,⟨(R Z510 u106 106),Z1545,(R u37 (R u21 Z2716 21) 37),Z3827⟩,⟨(R u112 Z813 112),(R u100 Z1754 100),(R u57 Z2916 57),Z3979⟩,⟨(R u21 Z1080 21),Z2011,(R u121 Z3138 121),Z4074⟩⟩,⟨⟨(R u100 Z183 100),Z1364,Z2563,Z3563⟩,⟨(R u76 Z593 76),Z1573,Z2791,Z3874⟩,⟨Z883,(R (R u100 Z1868 100) u108 108),(R u121 Z2941 121),Z4012⟩,⟨(R u21 Z1144 21),(R u44 (R u42 Z2118 42) 44),Z3206,Z4102⟩⟩,⟨⟨Z309,(R u21 Z1461 21),Z2630,Z3644⟩,⟨Z697,Z1600,Z2815,Z3901⟩,⟨Z936,(R u37 Z1907 37),(R u121 Z2974 121),(R Z4031 u20 20)⟩,⟨Z1198,(R u101 Z2320 101),(R Z3262 u123 123),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1239 57),Z2401,Z3321⟩,⟨(R u65 Z450 65),Z1529,(R u100 Z2683 100),Z3778⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),(R Z2883 u64 64),Z3962⟩,⟨(R Z1039 u92 92),(R u37 Z1972 37),(R (R (R Z3101 u92 92) u108 108) u123 123),Z4057⟩⟩,⟨⟨(R u65 Z128 65),Z1331,(R u112 (R Z2484 u108 108) 112),Z3458⟩,⟨Z529,Z1550,(R u101 (R u85 Z2745 85) 101),Z3833⟩,⟨(R u112 Z818 112),Z1785,(R u57 Z2923 57),Z3983⟩,⟨(R u85 Z1106 85),(R u100 Z2043 100),Z3158,Z4078⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1381,Z2589,Z3570⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1584,Z2795,Z3878⟩,⟨Z920,(R u37 Z1879 37),Z2946,Z4016⟩,⟨(R u85 Z1159 85),(R u44 (R u42 Z2132 42) 44),Z3210,(R Z4128 u107 107)⟩⟩,⟨⟨(R Z347 u69 69),(R u85 Z1482 85),(R Z2644 u123 123),Z3668⟩,⟨Z713,Z1606,Z2838,Z3915⟩,⟨(R Z959 u20 20),(R u37 Z1913 37),(R u121 Z2981 121),Z4035⟩,⟨Z1215,Z2339,(R u112 Z3296 112),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4159,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1220,(R Z2353 u48 48),Z3303⟩,⟨Z405,Z1501,Z2652,Z3710⟩,⟨Z721,Z1627,Z2849,Z3944⟩,⟨Z971,(R u101 Z1937 101),(R u57 Z3010 57),Z4043⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1271 121),(R u112 Z2417 112),Z3331⟩,⟨(R u42 Z478 42),Z1537,Z2688,Z3789⟩,⟨Z785,(R u101 (R u65 Z1703 65) 101),Z2907,Z3967⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R u57 Z3106 57),Z4062⟩⟩,⟨⟨(R u100 Z174 100),(R Z1338 u92 92),(R u121 Z2516 121),Z3500⟩,⟨(R u76 Z541 76),Z1559,Z2766,Z3859⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1817 u107 107),(R u57 Z2928 57),(R Z3997 u107 107)⟩,⟨(R u85 Z1111 85),(R u112 Z2051 112),Z3183,Z4089⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1392 u92 92) u123 123),Z2598,Z3578⟩,⟨Z622,Z1589,Z2803,Z3883⟩,⟨Z925,(R u101 Z1894 101),(R u57 Z2951 57),(R Z4021 u20 20)⟩,⟨(R u85 Z1170 85),(R u44 Z2179 44),(R Z3234 u64 64),Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4163,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1224,(R u112 Z2370 112),Z3308⟩,⟨(R u65 Z434 65),Z1512,(R u100 Z2676 100),Z3719⟩,⟨Z740,(R Z1631 u64 64),Z2856,(R Z3951 u107 107)⟩,⟨Z983,(R u101 Z1941 101),(R u57 Z3014 57),Z4047⟩⟩,⟨⟨Z88,Z1282,(R u112 Z2469 112),Z3341⟩,⟨(R u76 Z496 76),Z1542,(R u100 Z2692 100),Z3823⟩,⟨(R u76 Z808 76),(R u42 Z1732 42),Z2911,Z3974⟩,⟨Z1076,(R u101 Z1999 101),(R u57 Z3118 57),(R Z4069 u107 107)⟩⟩,⟨⟨(R u76 Z178 76),Z1343,Z2551,Z3521⟩,⟨Z550,Z1563,Z2771,Z3864⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1865 100) u108 108),(R u121 Z2933 121),Z4003⟩,⟨(R u21 Z1131 21),(R u57 (R u42 Z2067 42) 57),Z3203,Z4099⟩⟩,⟨⟨(R Z298 u69 69),Z1401,Z2618,Z3616⟩,⟨(R Z665 u69 69),Z1597,Z2812,Z3896⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R u57 Z2955 57),(R Z4028 u20 20)⟩,⟨Z1191,(R u37 Z2278 37),(R Z3258 u123 123),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4167,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1231,Z2398,Z3317⟩,⟨(R u65 Z443 65),Z1519,Z2680,Z3763⟩,⟨Z771,Z1656,Z2866,Z3958⟩,⟨(R Z1036 u92 92),(R u37 Z1969 37),(R Z3074 u64 64),Z4051⟩⟩,⟨⟨(R u65 Z117 65),Z1312,(R u112 Z2481 112),Z3452⟩,⟨Z512,Z1546,(R u37 (R u21 Z2720 21) 37),Z3828⟩,⟨(R u76 Z814 76),(R Z1763 u106 106),(R u57 Z2918 57),Z3980⟩,⟨(R u85 Z1103 85),Z2021,(R u121 Z3143 121),Z4075⟩⟩,⟨⟨(R u76 Z184 76),Z1365,Z2565,Z3564⟩,⟨(R (R u76 Z612 76) u92 92),Z1580,Z2792,Z3875⟩,⟨Z901,(R (R u100 Z1869 100) u108 108),(R u121 Z2943 121),Z4013⟩,⟨(R u85 Z1156 85),(R u44 (R u42 Z2121 42) 44),Z3207,(R Z4125 u107 107)⟩⟩,⟨⟨Z331,(R u85 Z1475 85),Z2639,Z3645⟩,⟨Z698,Z1602,Z2823,Z3902⟩,⟨Z954,(R u37 Z1910 37),(R u121 Z2976 121),(R Z4032 u20 20)⟩,⟨Z1202,Z2325,(R Z3263 u123 123),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2402,Z3323⟩,⟨Z459,Z1530,Z2684,Z3780⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),(R Z2884 u64 64),(R Z3963 u20 20)⟩,⟨(R Z1040 u92 92),(R u101 Z1985 101),(R (R (R Z3102 u92 92) u108 108) u123 123),Z4058⟩⟩,⟨⟨(R u65 Z129 65),Z1334,(R u112 Z2485 112),Z3460⟩,⟨Z531,Z1551,(R u101 (R u85 Z2746 85) 101),Z3835⟩,⟨(R u112 Z819 112),(R Z1787 u36 36),(R u57 Z2924 57),Z3984⟩,⟨(R u85 Z1107 85),(R u112 Z2045 112),(R Z3179 u64 64),(R Z4083 u107 107)⟩⟩,⟨⟨Z247,Z1384,Z2590,Z3572⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1585,Z2796,Z3879⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R u57 Z2947 57),(R Z4017 u20 20)⟩,⟨(R u85 Z1166 85),(R u42 Z2135 42),Z3211,(R Z4129 u107 107)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1488 85),(R Z2645 u123 123),Z3670⟩,⟨Z715,Z1607,Z2839,Z3917⟩,⟨Z967,(R u101 Z1932 101),(R u57 Z3000 57),Z4036⟩,⟨Z1216,(R u42 Z2346 42),Z3297,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
