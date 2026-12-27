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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (lf 11879686285) (lf 14832771277) (lf 1007735)) (node (node (lf 783713206245908614) (lf 126455917625396) (lf 783713206245908614) (lf 783713206245908614)) (lf 33538930286643) (lf 122059885166742) (lf 17114816699)) (node (node (lf 87421711769747) (lf 17047576702) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 1876069) (lf 3522847)) (node (lf 1368227) (lf 1153027620231151792) (lf 2056427) (lf 3342701))) (node (node (node (lf 4630814725) (lf 136350046027806) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 14966989007) (lf 1859795)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 31339772698647) (lf 68725718605853) (lf 9445872510601273245884)) (node (lf 103914654638235) (lf 35738356244511) (lf 61029808365607) (lf 3506485)) (node (lf 6641602578041397330052) (lf 6778560517) (lf 139104127590605) (lf 3473785))) (node (node (node (lf 11208302727) (lf 15302156388) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 14027448465) (lf 16712114405)) (node (node (lf 810733704834072708) (lf 876611) (lf 810733704834072708) (lf 810733704834072708)) (lf 66524279136309) (lf 1576312102422429726) (lf 141304359002305)) (node (lf 88521357615255) (lf 106115691372703) (lf 62129454243941) (lf 3211591)) (node (lf 8486285992611741450374) (lf 14027382981) (lf 132507192058063) (lf 3539327))) (node (node (node (lf 1122437) (lf 12886278208) (lf 1122437) (lf 1122437)) (lf 7084346957107568115856) (lf 761939) (lf 140754200461544)) (node (node (lf 10671546503) (lf 136354743648356) (lf 10671546503) (lf 10671546503)) (lf 68723839311931) (lf 17248805073) (lf 3187075)) (node (lf 1319071) (lf 1581121) (lf 16712016101) (lf 3211615)) (node (lf 1417379) (lf 1695949) (lf 13577312605488242360368) (lf 138548129792016)))) (node (node (node (node (lf 1106053) (lf 10940039198) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 13758931085) (lf 1007667)) (node (node (lf 6493974569610265067656) (lf 136351522422836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 93091568025198314593337364) (lf 8255168603) (lf 14020088513050675216444)) (node (node (lf 120407194820755) (lf 138555109113976) (lf 120407194820755) (lf 120407194820755)) (lf 106115557073053) (lf 107598678076773038304280644) (lf 3227943)) (node (lf 55528894341157) (lf 1153027620096835744) (lf 62129722662957) (lf 3408241))) (node (node (node (lf 13221568645) (lf 1376419) (lf 13221568645) (lf 13221568645)) (lf 11879702671) (lf 13893165199) (lf 2007157)) (node (node (lf 3556941843) (lf 125357211287616) (lf 3556941843) (lf 3556941843)) (lf 93696104703966975552176150) (lf 12839492372788972978204) (lf 14093884496544902398014)) (node (lf 121508719730837) (lf 69823350956087) (lf 108203214755541699262988326) (lf 3424567)) (node (lf 56628540203047) (lf 125907840311429) (lf 9298240007368015970476) (lf 3375485))) (node (node (node (lf 13355835527) (lf 1335403) (lf 13355835527) (lf 13355835527)) (lf 106114751783081) (lf 16174948557) (lf 16443547829)) (node (node (lf 1252017190627065862) (lf 16107044931) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 4228358203) (lf 1827023) (lf 141304358904001)) (node (lf 8191210140627843104918) (lf 105015911309471) (lf 136904835916005) (lf 3244363)) (node (lf 128104984289447) (lf 14027382921) (lf 140203773452495) (lf 10939924496))) (node (node (node (lf 11342585993) (lf 15436415078) (lf 11342585993) (lf 11342585993)) (lf 1466419) (lf 761925) (lf 17181909224)) (node (node (lf 10134659209) (lf 15772467302) (lf 10134659209) (lf 10134659209)) (lf 35738221977629) (lf 14832771233) (lf 3293443)) (node (lf 12953329821) (lf 11806208975238779568176) (lf 136905372803241) (lf 3391845)) (node (lf 1532079) (lf 1695939) (lf 132507192107185) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 105563719991326) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 8707854109071898083468) (lf 111830139851395718072385586)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 103915996881045) (lf 14832853147) (lf 141304224653501)) (node (lf 981886983952629915) (lf 139100905971885) (lf 9003074085041039229124) (lf 3309867)) (node (lf 99517413531813) (lf 680003) (lf 110016382146554406048989228) (lf 3359091))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 8781650092566125265038) (lf 8121131061)) (node (node (lf 10182836931262867980292) (lf 131954281152576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 100617327796375) (lf 16980353229) (lf 140203773386943)) (node (lf 1302559) (lf 69823216705591) (lf 128108608413863) (lf 3391803)) (node (lf 100617059377319) (lf 1695943) (lf 62129856897103) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 16643981347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 1712273) (lf 8121147447)) (node (node (lf 10671546503) (lf 16912449603) (lf 10671546503) (lf 10671546503)) (lf 12685107355) (lf 14966972575) (lf 17249050865)) (node (lf 18144022470673) (lf 140200551833759) (lf 16175145191) (lf 3211601)) (node (lf 792726454291169416) (lf 114362498449544) (lf 9372026984762365821102) (lf 105562780467216))) (node (node (node (lf 95118293082253) (lf 16644374648) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 12544308438262308438036) (lf 8389615707)) (node (node (lf 87970997764232) (lf 139653412798566) (lf 87970997764232) (lf 87970997764232)) (lf 68723839311901) (lf 122060556337312) (lf 3416479)) (node (lf 1319057) (lf 11806208974138999439392) (lf 1925227) (lf 3539301)) (node (lf 1053944579064430754) (lf 1925339) (lf 8892402629997261095088) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 126454441230366) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 7449747535) (lf 2007219)) (node (node (lf 14161191059) (lf 12214689846) (lf 14161191059) (lf 14161191059)) (lf 1098977826827436180) (lf 9224371956933029675162) (lf 9445872513900345131196)) (node (lf 51129505521685) (lf 9298023808194401632412) (lf 9003074083391570215076) (lf 3375413)) (node (lf 125906229469349) (lf 1728707) (lf 132507057823917) (lf 3375481))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 1513254010252525584) (lf 958565)) (node (node (lf 10537312389) (lf 15301640259) (lf 10537312389) (lf 10537312389)) (lf 100617260679318) (lf 1135028616763637916) (lf 1153061708313116862)) (node (lf 52229017165847) (lf 69823216607263) (lf 1044962122311188646) (lf 3440961)) (node (lf 127004935774343) (lf 15503777927) (lf 69826438291535) (lf 3383707))) (node (node (node (lf 1122439) (lf 17046683683) (lf 1122439) (lf 1122439)) (lf 132504104607917) (lf 745555) (lf 2039929)) (node (node (lf 1237127) (lf 126459138850916) (lf 1237127) (lf 1237127)) (lf 12550824091) (lf 17114587343) (lf 17249018049)) (node (lf 10805829789) (lf 9371810785588751548574) (lf 15638257833) (lf 3539285)) (node (lf 1044931881915957384) (lf 127557309071496) (lf 62129856913457) (lf 126453501706256))) (node (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550856883) (lf 14899888326) (lf 17114833147)) (node (node (lf 10738630792) (lf 16644923512) (lf 10738630792) (lf 10738630792)) (lf 106115557187765) (lf 140752254009504) (lf 3178773)) (node (lf 319523) (lf 106115557105825) (lf 1007723) (lf 3457383)) (node (lf 7315234853) (lf 6241787981) (lf 974965) (lf 126454307012636))))) (node (node (node (node (node (lf 548869) (lf 138548935098396) (lf 548869) (lf 548869)) (lf 15906250925) (lf 15906513101) (lf 974899)) (node (node (lf 927837190414786694) (lf 12080472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 31339638579237) (lf 2818168) (lf 2072701)) (node (node (lf 120407194837147) (lf 136355548954736) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 57731139264549) (lf 3178789)) (node (lf 1466531) (lf 1153027620231151776) (lf 1941613) (lf 3211631))) (node (node (node (lf 9463472261) (lf 138549069316126) (lf 9463472261) (lf 9463472261)) (lf 91277957943850287122137102) (lf 16040730831) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 139650191573046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93694038668630720082395158) (lf 8389369933) (lf 2089087)) (node (lf 121506572230805) (lf 69823350956091) (lf 108203214782563847118798918) (lf 3522869)) (node (lf 8412490009117514285188) (lf 15369609413) (lf 139104127590573) (lf 3539321))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 62125695672337) (lf 1712333) (lf 16712114357)) (node (node (lf 1237015) (lf 1925187) (lf 1237015) (lf 1237015)) (lf 66524816023607) (lf 1827035) (lf 17249067257)) (node (lf 105014166282391) (lf 140200686117047) (lf 66527500755045) (lf 3227975)) (node (lf 8486322024707295297670) (lf 15637995717) (lf 140203907735759) (lf 85771570872336))) (node (node (node (lf 11342520453) (lf 1376323) (lf 11342520453) (lf 11342520453)) (lf 8855301943827497320616) (lf 680005) (lf 140754200461544)) (node (node (lf 12282224791) (lf 138553766936676) (lf 12282224791) (lf 12282224791)) (lf 68723570860085) (lf 14966988961) (lf 3227907)) (node (lf 10805829777) (lf 35738356260913) (lf 136904835899561) (lf 3318163)) (node (lf 1532077) (lf 1679555) (lf 13577312604388730732592) (lf 139647641436176)))) (node (node (node (node (lf 1204357) (lf 11275583518) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 15906611405) (lf 811091)) (node (node (lf 7674566190327676371080) (lf 138550545711156) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 93091568007182266614972436) (lf 104576584825608357357961242) (lf 14020088513050138345532)) (node (node (lf 120409073868947) (lf 139654620758136) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472877) (lf 107598678076773038304280612) (lf 3162411)) (node (lf 55528894275589) (lf 1597507) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 10000375941) (lf 12080021539) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 16040845519) (lf 8389599349)) (node (node (lf 29139004465157) (lf 126456722931776) (lf 29139004465157) (lf 29139004465157)) (lf 93696104730989123407757334) (lf 16980353243) (lf 14093884496544365527102)) (node (lf 8117288054694580748428) (lf 35738356146207) (lf 108203214782563847118569510) (lf 3473719)) (node (lf 56628540137479) (lf 1026932878448541828) (lf 9298226494919463764140) (lf 3391869))) (node (node (node (lf 11208417415) (lf 1925283) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 14027432081) (lf 1135043461982748852)) (node (node (lf 10671546515) (lf 16107724912) (lf 10671546515) (lf 10671546515)) (lf 94905178124558541550665754) (lf 2089183) (lf 17249067201)) (node (lf 8191210140627843072142) (lf 140200551866551) (lf 15638257893) (lf 3260747)) (node (lf 128104984289445) (lf 15637995657) (lf 140203773452463) (lf 11275468816))) (node (node (node (lf 1384585) (lf 1376363) (lf 1384585) (lf 1384585)) (lf 3691421747) (lf 761877) (lf 140754200461544)) (node (node (lf 10805764233) (lf 131956831289446) (lf 10805764233) (lf 10805764233)) (lf 68723839311925) (lf 17248788641) (lf 3318163)) (node (lf 1319069) (lf 11806208975238779568160) (lf 16175145129) (lf 3424613)) (node (lf 1925295) (lf 1794255) (lf 141303419314353) (lf 11275567132)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 1695823) (lf 2056437)) (node (node (lf 82814444134824463330082835) (lf 13087719478) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846776247694688404) (lf 14967070875) (lf 139104664395965)) (node (lf 981886983818403986) (lf 139100905971869) (lf 9003074085041039229092) (lf 3326251)) (node (lf 95119098552453) (lf 811075) (lf 110016824868412175078228012) (lf 3391859))) (node (node (node (lf 13221666949) (lf 12885426211) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 1712209) (lf 8389566565)) (node (node (lf 10537312403) (lf 136352327729216) (lf 10537312403) (lf 10537312403)) (lf 105015642742935) (lf 14832738461) (lf 1153061709118554334)) (node (lf 18144022454295) (lf 69823216705567) (lf 131407143297191) (lf 3522875)) (node (lf 127005338443943) (lf 15503843527) (lf 62129856897071) (lf 3506557))) (node (node (node (lf 9731907719) (lf 16644333688) (lf 9731907719) (lf 9731907719)) (lf 106114751766697) (lf 16174948497) (lf 8523800679)) (node (node (lf 12282224791) (lf 16913031292) (lf 12282224791) (lf 12282224791)) (lf 16845873339) (lf 17114587295) (lf 17249050817)) (node (lf 35736342749213) (lf 140200551768223) (lf 132506789404841) (lf 3391829)) (node (lf 1044931881915957412) (lf 1044949476048404616) (lf 9372022478413690945710) (lf 9664225296))) (node (node (node (lf 112710479126669) (lf 16912810108) (lf 112710479126669) (lf 112710479126669)) (lf 12282405043) (lf 14967005383) (lf 8389615675)) (node (node (lf 10738647188) (lf 16107044971) (lf 10738647188) (lf 10738647188)) (lf 68723570810925) (lf 140752388325536) (lf 3547567)) (node (lf 1581217) (lf 106115691421873) (lf 893035) (lf 3359079)) (node (lf 3288703013) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 10469531676)))) (node (node (node (node (lf 873787397950718084) (lf 10604077086) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 6375989319) (lf 2056419)) (node (node (lf 10403111059) (lf 15772074038) (lf 10403111059) (lf 10403111059)) (lf 9002857884217955877012) (lf 1810525) (lf 9445872513900345000124)) (node (lf 85837127663781805736280084) (lf 9298010295745849426076) (lf 9003074085041038983332) (lf 3391797)) (node (lf 125905424130181) (lf 1859779) (lf 139104396091597) (lf 3408249))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 1712335) (lf 7852564533)) (node (node (lf 12147990677) (lf 15302418532) (lf 12147990677) (lf 12147990677)) (lf 104465886920854) (lf 1826911) (lf 1148555359906676926)) (node (lf 52231030431771) (lf 106115691405495) (lf 1071984270166769830) (lf 3473729)) (node (lf 127005338427527) (lf 15503843527) (lf 69826438291503) (lf 3408255))) (node (node (node (lf 11342520455) (lf 17046986878) (lf 11342520455) (lf 11342520455)) (lf 106114751733905) (lf 679955) (lf 8121147449)) (node (node (lf 1499287) (lf 15301697636) (lf 1499287) (lf 1499287)) (lf 16845856923) (lf 14966972575) (lf 17248952513)) (node (lf 10805829789) (lf 9371810785588751483038) (lf 136905372803301) (lf 3227993)) (node (lf 1044931881915941000) (lf 647245) (lf 13577312605488510992464) (lf 15771762704))) (node (node (node (lf 25840603766799) (lf 12080144436) (lf 25840603766799) (lf 25840603766799)) (lf 12282388627) (lf 14899888278) (lf 16980599003)) (node (node (lf 1269787) (lf 16912449643) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 6913040483) (lf 3277079)) (node (lf 417827) (lf 141300197728433) (lf 1941739) (lf 3539303)) (node (lf 7315365933) (lf 7315529805) (lf 1007733) (lf 10469859356))))) (node (node (node (node (node (lf 548883) (lf 139648446742556) (lf 548883) (lf 548883)) (lf 12684992677) (lf 14832738501) (lf 1007715)) (node (node (lf 927837191354310790) (lf 15772057652) (lf 927837191354310790) (lf 927837191354310790)) (lf 93089501971846011145191444) (lf 1794139) (lf 14020088513050675347548)) (node (node (lf 120407060603027) (lf 138554572243056) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138605) (lf 55531981545509) (lf 3227941)) (node (lf 1859747) (lf 9445602264933595480224) (lf 68727060930661) (lf 3285391))) (node (node (node (lf 10000343173) (lf 139648580960286) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 14966972615) (lf 1728691)) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (lf 93696104730989123407855654) (lf 8389369885) (lf 14093884496544902529118)) (node (lf 121508719730843) (lf 35738356211759) (lf 108203214782563847118798886) (lf 3359031)) (node (lf 8412526040113556504708) (lf 13758931077) (lf 139104127393965) (lf 3187075))) (node (node (node (lf 10134610055) (lf 15436374118) (lf 10134610055) (lf 10134610055)) (lf 62126769446929) (lf 16174948557) (lf 16980549861)) (node (node (lf 30238650327059) (lf 1597547) (lf 30238650327059) (lf 30238650327059)) (lf 66524816023605) (lf 17114587355) (lf 141304358969537)) (node (lf 122606352326799) (lf 140200686117039) (lf 66528037642343) (lf 3293511)) (node (lf 128104447402149) (lf 13356277897) (lf 140203907735727) (lf 86871082516496))) (node (node (node (lf 11342585993) (lf 1597608) (lf 11342585993) (lf 11342585993)) (lf 8855234388183685070992) (lf 679957) (lf 17181909236)) (node (node (lf 12282159239) (lf 139653278580836) (lf 12282159239) (lf 12282159239)) (lf 68723570860061) (lf 17248805025) (lf 3252619)) (node (lf 12953329823) (lf 35738222010417) (lf 15638241449) (lf 3514795)) (node (lf 1925293) (lf 1794253) (lf 132507192107241) (lf 86871887822876)))) (node (node (node (node (lf 1335429) (lf 98966650126366) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 14832738445) (lf 811059)) (node (node (lf 7674638256168252850312) (lf 139650057355316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 93091568025196665124454420) (lf 14967087323) (lf 114852565098911132447113276)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472861) (lf 107598678058756990325784612) (lf 3195179)) (node (lf 10773132750418740527108) (lf 565315) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 14966972559) (lf 8121131109)) (node (node (lf 3557007381) (lf 12885778496) (lf 3557007381) (lf 3557007381)) (lf 93696104730988573316399126) (lf 14832853149) (lf 14093884494345342271550)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 108203214782563297027211302) (lf 3522871)) (node (lf 10846928735012479320070) (lf 1630279) (lf 1957999) (lf 3416479))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 132505178579089) (lf 8523817079)) (node (node (lf 12282159251) (lf 16643981379) (lf 12282159251) (lf 12282159251)) (lf 12819341499) (lf 1826975) (lf 17249050873)) (node (lf 8191210140077751713934) (lf 140200551866527) (lf 128108608659625) (lf 3293515)) (node (lf 128104447385737) (lf 15638077577) (lf 9372026984762366017742) (lf 98965710602256))) (node (node (node (lf 24740957921293) (lf 1925288) (lf 24740957921293) (lf 24740957921293)) (lf 3959857203) (lf 565269) (lf 2056315)) (node (node (lf 10805747849) (lf 136354877866086) (lf 10805747849) (lf 10805747849)) (lf 35738221912093) (lf 17248690337) (lf 3326211)) (node (lf 10805813393) (lf 11806208975238779502624) (lf 16712016041) (lf 3457381)) (node (lf 1532067) (lf 1925327) (lf 9445818464107210014928) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 5436465223) (lf 2007267)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 1098981675319574692) (lf 14698569883) (lf 139104127525053)) (node (lf 981886983952621714) (lf 139100905906333) (lf 8707908163813707907236) (lf 3457327)) (node (lf 125905692598437) (lf 1614019) (lf 139104396091621) (lf 3424627))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 62127843434513) (lf 1024117)) (node (node (lf 12147925139) (lf 138551351017536) (lf 12147925139) (lf 12147925139)) (lf 104465887019174) (lf 16980353181) (lf 1153061709118554302)) (node (lf 52229017165851) (lf 69823216672815) (lf 1071984270166999238) (lf 3375425)) (node (lf 100616656707719) (lf 1892551) (lf 69826572574799) (lf 3539325))) (node (node (node (lf 9731907719) (lf 16912449571) (lf 9731907719) (lf 9731907719)) (lf 132503030833321) (lf 16174948497) (lf 8523800631)) (node (node (lf 1302679) (lf 17046683715) (lf 1302679) (lf 1302679)) (lf 12819325083) (lf 17114587355) (lf 17249018097)) (node (lf 35736342749201) (lf 7084410014100092207262) (lf 16712016103) (lf 3424597)) (node (lf 8560081976655523119240) (lf 127556637982856) (lf 1974385) (lf 13087408144))) (node (node (node (lf 112710479093893) (lf 17047027838) (lf 112710479093893) (lf 112710479093893)) (lf 12550840499) (lf 14161600663) (lf 8523833435)) (node (node (lf 10067542152) (lf 16108052592) (lf 10067542152) (lf 10067542152)) (lf 68723570810909) (lf 1153043565163184288) (lf 3383707)) (node (lf 1335331) (lf 106115691323553) (lf 909419) (lf 3408231)) (node (lf 4094042157) (lf 1679437) (lf 9445818464106941382832) (lf 13087506460)))) (node (node (node (node (lf 1089541) (lf 15771877406) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 7449862223) (lf 2056403)) (node (node (lf 12013723795) (lf 131953610063926) (lf 12013723795) (lf 12013723795)) (lf 1098981675319459988) (lf 8389369947) (lf 9445872513899808129212)) (node (lf 85837127663781805736230924) (lf 1564735) (lf 1892455) (lf 3424565)) (node (lf 125906229502117) (lf 1613893) (lf 139104396091565) (lf 3424633))) (node (node (node (lf 4765048839) (lf 1597603) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 16174948559) (lf 958517)) (node (node (lf 12147925125) (lf 15435874371) (lf 12147925125) (lf 12147925125)) (lf 855784546461073558) (lf 69825364451359) (lf 141304359002353)) (node (lf 86441664369572614550798358) (lf 140200686117051) (lf 1071983720075411622) (lf 3522881)) (node (lf 127005875298439) (lf 13893165191) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 9731907717) (lf 12080971828) (lf 9731907717) (lf 9731907717)) (lf 132504104607913) (lf 1794259) (lf 13872496543863466164280)) (node (node (lf 10671546515) (lf 15772450916) (lf 10671546515) (lf 10671546515)) (lf 1548349) (lf 17114587295) (lf 9482770506747171700928)) (node (lf 10805829777) (lf 9371810785588483047582) (lf 16175145189) (lf 3391835)) (node (lf 10994736881380318609442) (lf 745549) (lf 13577312605488510992432) (lf 131951059927056))) (node (node (node (lf 43432789811215) (lf 13087703092) (lf 43432789811215) (lf 43432789811215)) (lf 12550824083) (lf 14094483606) (lf 16980598971)) (node (node (lf 32437673631771) (lf 16913358972) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472891) (lf 15504023779) (lf 3293463)) (node (lf 811043) (lf 141300197630113) (lf 1958123) (lf 3178861)) (node (lf 11879686309) (lf 7315628109) (lf 958563) (lf 15771861020))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10603487262) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 15906480325) (lf 1007699)) (node (node (lf 1187857) (lf 131953475846196) (lf 1187857) (lf 1187857)) (lf 93091568025198314593337380) (lf 6376104027) (lf 14020088513050675347516)) (node (node (lf 120409073885339) (lf 139654083887216) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 59930430971941) (lf 3211559)) (node (lf 1351717) (lf 1153027620231053472) (lf 62129722662989) (lf 3375473))) (node (node (node (lf 11074084997) (lf 1376291) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 16040714439) (lf 1126034062429536434)) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (lf 93696104730989123407855638) (lf 68725718491165) (lf 14093884496544902529086)) (node (lf 121506572181645) (lf 35738356211743) (lf 108202919607636519910162470) (lf 3408183)) (node (lf 1368103) (lf 15369543813) (lf 8855504637150434525356) (lf 3219847))) (node (node (node (lf 11208351879) (lf 1925155) (lf 11208351879) (lf 11208351879)) (lf 11216124826914795126800) (lf 14027432081) (lf 16980549813)) (node (node (lf 30238650327047) (lf 1925315) (lf 30238650327047) (lf 30238650327047)) (lf 1531963) (lf 14967070879) (lf 17249067249)) (node (lf 8191075032088930599054) (lf 140200686117023) (lf 66528037642341) (lf 3195211)) (node (lf 97318121824393) (lf 15638077639) (lf 132507191861423) (lf 9663963152))) (node (node (node (lf 1187977) (lf 15302197348) (lf 1187977) (lf 1187977)) (lf 8855301943827497320592) (lf 6241804357) (lf 16712106216)) (node (node (lf 10805764245) (lf 15435915366) (lf 10805764245) (lf 10805764245)) (lf 35738221977645) (lf 17248788689) (lf 3260675)) (node (lf 10805813393) (lf 96716463925156082222497824) (lf 16712081641) (lf 3375461)) (node (lf 1433763) (lf 1925325) (lf 132507192107217) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 100066161770526) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 15906480269) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93091568025198314593222676) (lf 16846135515) (lf 14020088509751603462204)) (node (lf 981871590655615122) (lf 103915996946589) (lf 107598678076771388835266596) (lf 3244331)) (node (lf 10773348923200854310916) (lf 581699) (lf 68726792429613) (lf 3482023))) (node (node (node (lf 13221601413) (lf 12214255651) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 16040714383) (lf 991349)) (node (node (lf 3556941829) (lf 15772155968) (lf 3556941829) (lf 3556941829)) (lf 105015642841255) (lf 139103053766813) (lf 141304358756543)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 131407277777095) (lf 3359035)) (node (lf 10847144907794593103878) (lf 1468216364241534982) (lf 69826572574823) (lf 3441021))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 1974481) (lf 8121147495)) (node (node (lf 1237139) (lf 16644595832) (lf 1237139) (lf 1237139)) (lf 12685107379) (lf 17114587343) (lf 141304224751809)) (node (lf 1318945) (lf 140200551833775) (lf 136905372803303) (lf 3342667)) (node (lf 128104984289417) (lf 127557309087940) (lf 8855513644349823500462) (lf 100065222246416))) (node (node (node (lf 42333143965709) (lf 16107503728) (lf 42333143965709) (lf 42333143965709)) (lf 3959873587) (lf 6241689621) (lf 8523849851)) (node (node (lf 87970997764232) (lf 138553901154406) (lf 87970997764232) (lf 87970997764232)) (lf 68723839311917) (lf 140752388325584) (lf 3350935)) (node (lf 12953329821) (lf 11806208975238511067168) (lf 9150666052579048063144) (lf 3506533)) (node (lf 1925307) (lf 1794243) (lf 9445818464107210014896) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 125354929586206) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 6376005711) (lf 2007251)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 1098981675319574676) (lf 16846119067) (lf 9445872513900345131228)) (node (lf 1286173) (lf 7084401006900703232156) (lf 9003056068993060733092) (lf 3244337)) (node (lf 99517145063557) (lf 1630403) (lf 132507057823949) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 548899) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452239) (lf 62127843418129) (lf 8389566517)) (node (node (lf 99516339626131) (lf 139650862661696) (lf 99516339626131) (lf 99516339626131)) (lf 104465887019158) (lf 139103053652125) (lf 1153061709118423230)) (node (lf 34636831121431) (lf 69823216672799) (lf 1071984270166999206) (lf 3408193)) (node (lf 127005875314855) (lf 1630343) (lf 69826572574767) (lf 3359103))) (node (node (node (lf 11342520455) (lf 16912769148) (lf 11342520455) (lf 11342520455)) (lf 106114751766673) (lf 1728595) (lf 7986798647)) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (lf 16845889723) (lf 14967070879) (lf 141303956250817)) (node (lf 35736342732817) (lf 9371810785588751548590) (lf 136904835915945) (lf 3490133)) (node (lf 1044928033423917192) (lf 127557309087880) (lf 62129856946225) (lf 125353990062096))) (node (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 14966907031) (lf 8523833403)) (node (node (lf 10738647176) (lf 16643981419) (lf 10738647176) (lf 10738647176)) (lf 68723570745373) (lf 140752388227232) (lf 3391763)) (node (lf 303139) (lf 141300197744817) (lf 876643) (lf 3424615)) (node (lf 7315267629) (lf 5436448837) (lf 9445818463007429755056) (lf 125354795368476)))) (node (node (node (node (lf 2483200005) (lf 131951999451166) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 14027448519) (lf 2056371)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 6241869853) (lf 9335178535360133824700)) (node (lf 88521223397525) (lf 35738356244535) (lf 61029942616103) (lf 3473717)) (node (lf 125906229436549) (lf 6778626117) (lf 132507057627309) (lf 3449251))) (node (node (node (lf 10134560903) (lf 15301640227) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 16174948559) (lf 16980582645)) (node (node (lf 99516339626117) (lf 15436636262) (lf 99516339626117) (lf 99516339626117)) (lf 35737953558581) (lf 69825364353055) (lf 17249067261)) (node (lf 86441664369572614550765582) (lf 106115691372719) (lf 1908841) (lf 3547567)) (node (lf 6715398561535624495238) (lf 15503777927) (lf 140203907735783) (lf 3473791))) (node (node (node (lf 11342520453) (lf 12215189558) (lf 11342520453) (lf 11342520453)) (lf 132503030800529) (lf 1728659) (lf 141303956283625)) (node (node (lf 12282159251) (lf 131956697071716) (lf 12282159251) (lf 12282159251)) (lf 35738222026805) (lf 14967087265) (lf 3162371)) (node (lf 12953329823) (lf 9371806279240076607646) (lf 132506789388457) (lf 3277149)) (node (lf 1433773) (lf 12175328519692063703106) (lf 13577312605488510795824) (lf 136349106503696))) (node (node (node (lf 96217938927759) (lf 125356405981236) (lf 96217938927759) (lf 96217938927759)) (lf 1482805) (lf 14899789974) (lf 17114816731)) (node (node (lf 50029859676187) (lf 17046683755) (lf 50029859676187) (lf 50029859676187)) (lf 103916399665309) (lf 8634112179769926238370) (lf 3522845)) (node (lf 1351843) (lf 869299194305052832) (lf 1925347) (lf 3309933)) (node (lf 12685025453) (lf 14027432133) (lf 958515) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243e0a9832706d5 0x2272488c2c310bd 0xa72489c8970a8a 0xada149c2930c32) (w 0x65c149491584e6 0x19bc3544917817e 0x246e32a83371233 0xcf619e834503e1)) (q (w 0x247602c80610035 0x1e243b4c7ad0ed1 0x1a84309869c923f 0x1a8626c84788d3b) (w 0x1eaa392c7b90e49 0x185428d49218f5a 0x1c0c0c745158a2a 0x146e00386df0dc2))) (q (q (w 0x1a9a36fc1c706fd 0x187435946e18b5e 0x47c04b810c9247 0x4bc1688114823f) (w 0x1824153412b8256 0xa9a493c6a9124b 0x35423d492984d6 0x24b63dc87b69257)) (q (w 0x1a24354892f8f52 0x13241d8847e9263 0x1e2649087889267 0x242249ac5db0d0a) (w 0x22d249bc6430c8e 0x199249cc6cd0db2 0x58407b493b8d9a 0x24fe0af80f6927b)))) (q (q (q (w 0x1e624a0c4fb0a45 0x19aa4a1c7b70f72 0x19ae366856d0c7e 0x1cda4a2c85d1116) (w 0x1e9c3a349478f5a 0x252e31f893a9293 0x1a6a4a6c44f09dd 0x1e44308494f8cf2)) (q (w 0x1b2c27946f58dea 0x25463cf871c8f23 0x20424a9c5450bc1 0x255607b817302c2) (w 0x1c62028c3b700a1 0x19a24abc2a50e4a 0xd4415b49598ada 0x1d4e3d6875286a3))) (q (q (w 0x256e43085651151 0x14e24aec2c10515 0x25861da895f836e 0x258e43088ab111e) (w 0x1c6a4b2c3b50a71 0x25a61b38967928e 0x21844b185591155 0x25ae1da847c92c7)) (q (w 0x19924b6c66f0d49 0x1e7c3aa496f8c7e 0x25c6266847a8eab 0x1a624b9c66f0d4d) (w 0xedc23f49758cf2 0x7c24bcc4dd12ef 0x5fc0c8819911ba 0x25f619486a892f7))))) (q (q (q (q (w 0x1cd24bfc4cb12ed 0x1afc4a749818f72 0x260e3178470929f 0x1ea24c2c1690fc9) (w 0x1c9439a49878f72 0x262e2b386689313 0xa924c6c25303e1 0xe2210dc21f0436)) (q (w 0x113c27c421f84ba 0x2576135895c931f 0xa1614785ff0509 0x1dcc147c7b90f0d) (w 0x190c31f888a9323 0x26562b686669327 0x1bf24cbc5950d39 0x16bc4a946eb8dd6))) (q (q (w 0x1c443b1874c8dfb 0x22224ccc1dd07be 0xae24cdc6470c7e 0x9dc14b499d836a) (w 0x26861db801a933f 0x1c4e0ee86ef0e25 0x255e160895712b9 0x1e6a4d1c61708f9)) (q (w 0x255a4d2c71b0f5a 0xada4abc26b0ca2 0x191c34d49a784f6 0x19f40f849a98626) (w 0x24ae26e892a9357 0x26b61ea83ff07ad 0x1c6a4d7c1fd03e1 0x233c00d49b18f5a)))) (q (q (q (w 0x166c34e48cf90a6 0x1c824dac4b71367 0x11f24dbc7570eca 0x9ec00d49b9876e) (w 0x26f60d882ba9377 0x1eda1a5c34b03e1 0x26fe1b789819302 0x2706146860f08e1)) (q (w 0x21e23abc7650ead 0xe5c4d0476582e6 0x11fc27183d69343 0x2716272869a9387) (w 0x271e0bf818103ad 0x1ce44e4c79f0f39 0xdbc4e6c65d1397 0x27462618976939f))) (q (q (w 0x1dca4e9c4cd08fd 0x16542f649d58f72 0x276631282b893af 0xa524edc67b0931) (w 0x12c434d49dd8c4a 0x278625884ee93bf 0x3c2388c71103b9 0x134c27b49e38166)) (q (w 0xa3c3db49e582c2 0xed42ac89c2851f 0x270e14786a68f6f 0x279e2ac81b903b1) (w 0x174a4d4c4b51351 0x101c2f649e9884e 0xee44dd82b893d7 0x10141f949bb836e)))))) (q (q (q (q (q (w 0x13dc27c8425091a 0x27be30c869693db 0x27c62ce82550bed 0x27ce0b480bb01f1) (w 0x205640488150035 0x27d606a80d9019e 0x6040c182b91061 0x76c10485ee93ef)) (q (w 0x33400d49f98ad6 0x9740ec49fb81ae 0xc341c449fd8ad6 0x26241b549ff82d2) (w 0x25464a887ae9403 0x1a22501c79f0f5d 0x16143474a0592a2 0x282603380f0940f))) (q (q (w 0x1a1a505c06701ed 0x26241514a0d925e 0x1ea2507c327121e 0x195434482a50e4a) (w 0xa92508c66f0652 0x1cd41b54a138652 0x2e4059801a942b 0xca450082a4942f)) (q (w 0x251c3d54a018caa 0x3e250cc36b128f 0x27ec48e8a1b8172 0x2cc48e49fb819a) (w 0x24764fd80f701e6 0xa1a4fdc63f0ccd 0x25243c14a1d940a 0x1aca50fc5bd07be)))) (q (q (q (w 0x1e7c3944a218cf2 0x1ca635482a50f7a 0x144428b82090b51 0x80c10481da9447) (w 0xc440f84a258b52 0x1eac3444a278602 0x9ac1434a298de2 0x28b6302850a9457)) (q (w 0x12be08184af0931 0x1442517c27503e1 0x19f43134a318b42 0x9ac152427d84fa) (w 0x195451ac2bf1467 0xc0c18a81f0946f 0x51c16a8356862b 0x1bbc3764a398296))) (q (q (w 0xd2410281f08ddb 0x9cc48a8299052e 0x1bbe05b899e8693 0x1a124cfc27903e1) (w 0xca451b4a3b8cde 0x1ca61948728946f 0x1a2251ec67b0c4d 0xcec1c14a3f8cde)) (q (w 0x290e3d486889483 0x291644a85851139 0xa24523c96706d5 0x17d410185ec9493) (w 0x29362f685ab1497 0x1a1a527c68103e1 0x16343434a51928e 0x29562eb868694a7))))) (q (q (q (q (w 0x1a52bc7550f5d 0xe02371c6e50dc6 0xa52372c22d044a 0x1bcc3964a5984e6) (w 0x296e0d981f08e5b 0x1c8a52ec31d0d4d 0x1c3c0ee46f38de6 0x183630682a48e1f)) (q (w 0x1c8e43a81b71145 0xf7a52fc6050a11 0xbe40f847498e92 0xc3c17f81f094c3) (w 0xc3e4a3868e85ff 0x9f23c6c78f0f19 0x81414b427d88be 0x29962d1851294c7))) (q (q (w 0x293a533c6090d51 0x19e435a4a4f8b02 0xaac30182a294d3 0xaae19b881e8547) (w 0x11ea535c619056d 0x1a22536c0c30976 0x1eac537c2890c12 0x2922378c6f10e36)) (q (w 0x9a415b47ab863a 0x1ecc3908a6e94e3 0x195439447218c6e 0x1ece0ac80f28e53) (w 0x29ce4128805142e 0xa1a53ac3271469 0x16143424a77948e 0xb6c16c862694f3)))) (q (q (q (w 0x1634179868694f7 0xf7c4a4876094fb 0x29fe03580f89293 0x60450b891d037e) (w 0xdb248ec04f072e 0xbd43f84a17848a 0x2a0e32186669503 0xc62182c30514c1)) (q (w 0x18cc5034205840a 0x1a9414785dc940f 0xdbc4c482a2851f 0x2a16298866894c3) (w 0x29ca543c4cd09e1 0x12941548a750186 0x1ebc343868f0c02 0x1c743d6879f0e4e))) (q (q (w 0xe5c0c081a70e36 0x9ac1758637009e 0x20140b5891c8e37 0x9ac38d8289015a) (w 0x21d40db81b31146 0x199c32088e50b0a 0x22dc298863705d6 0x241c366890d0db2)) (q (w 0x22320d9ca850daa 0x6ce29881b31506 0x2a0c44682bf0e45 0x14c436c88b70366) (w 0x6ce54286c3150a 0x1c6e2fa84030bdd 0xa5238ec9c30bb9 0x80c34c861f03fa))))))) (q (q (q (q (q (q (w 0x1fe03f808c8e47 0x266248ec5af0d49 0x1ef24e1c0fd01fe 0x1b543314a738f3e) (w 0x77c0f1835a950b 0x190c15c88769513 0x1b643324a8b8c32 0x1daa547c643151b)) (q (w 0x130c23c4a919406 0x117c23e4a9388ba 0x132c35b4a9581be 0x23f41824a978686) (w 0xc240f84a99860e 0x261c3b942fb85f6 0x161429286870ee7 0xa524c3c63309f6))) (q (q (w 0x2a6e0f182750346 0xae254ec6130d69 0x13ba54fc04d009e 0x109c2e84aa18972) (w 0x16e42dd89989547 0x2a9e2aa8666954b 0x1ddc2ee879f0f15 0x2aae11681c09553)) (q (w 0x2ab631289d9056e 0x3da554caa90a49 0x2a7c5554aaf8082 0x36c23e82b9056e) (w 0x2ac60b580c09557 0x2402080f701ea 0xadc11681c10022 0x16bc4c34ab38572)))) (q (q (q (w 0x161455449878cde 0xa62554c4fb0b5e 0x2ad605e80f9004e 0x270255bc91f0bb9) (w 0x270605682f5094a 0xe1c1c4833f05f5 0x7c417d8a409573 0x290655c825904a2)) (q (w 0x13e255dc6050a45 0x1a3255ec4b10886 0x1daa346c47114ae 0x29cc3bb476b8f3e) (w 0x1de63c7877894af 0x133427b4a738a52 0x2b0606d89f6957f 0x132427b4aab9556))) (q (q (w 0x12b42794ac3887e 0x18450d4ac58986 0x1ee03d89c2958f 0x11c2564c5850d0d) (w 0x14c415c4acb936e 0x2b3e06d8acd88fa 0x3ca3b6c78f0ed9 0x199a568c0f7004a)) (q (w 0x2b562a48ad38c82 0x153e36a854f0cd1 0xa6414b82cd0409 0x2b5e05d8292840b) (w 0x7c256cc225070d 0xe2419d833f04b2 0x280c3ce4adb8706 0xa4a501c6890f3b))))) (q (q (q (q (w 0x2a5a56ec025004e 0x12c0df4a978d96 0x1a6256fc22d0566 0x89c4d74ae18b2a) (w 0x2b8e0218538935f 0xa5c14e8275135d 0x1e242f1429d8712 0x188c14a4ae58d0a)) (q (w 0x8ac35a4ae78c2a 0x13e2574c33d070e 0x103c03c4aeb8806 0x1bb6376800695db) (w 0x46c08e806d1385 0x130c23f49c382a2 0x2bc63378ae495df 0xe0a579c4cb08fd))) (q (q (w 0xad257ac2dd063a 0xd6a57bc33f15b2 0xd3c1a54af9859a 0x2bee25286888697) (w 0xa6257ec1e90631 0xad257fc649033e 0xd3c35a8b018462 0x8b415c4b038cf2)) (q (w 0x1ab2582c273122a 0x2c1e2d7836d1302 0x2c2633e8b0503e1 0x2be2585c4fb0a49) (w 0xf5a586c915160a 0x298c14c4b0f8772 0x2c46265847a94c7 0xaea589c6430cc9)))) (q (q (q (w 0x177258ac1a7063a 0x139407b4b178b5e 0x1cf639f873c9633 0xcbc1b64b1b86da) (w 0x2c7e1a58914963b 0x2c32590c4fb0a51 0x9cc14b8b050692 0x9cc5818a268693)) (q (w 0x2c8e52786b49607 0x2c96227855107ad 0x2b023bbc79f0eed 0x12ec2794b27853e) (w 0xc2c17e81f09653 0x77c0f4831a8617 0x2cb61ce83ce9657 0x2cbe2c2830f06d9))) (q (q (w 0x1aca380c73f0e01 0xee45924b318a5e 0x228417887ee8773 0x1adc2e28a4e9667) (w 0xbc43fc4b358d72 0xc7435b4b3791de 0x182433682a71673 0x7c41a686b69677)) (q (w 0x15ec34c4b3d949e 0xe0c14b829d0c3e 0x60456f429d860e 0x174e2be85d295bf) (w 0x173a2e6c57d0b99 0xe6c27f45cf8afa 0xeae1ca83aa89ff 0x70a0dfc181037d)))))) (q (q (q (q (q (w 0x6040e041c38302 0x17462be85d08383 0x16a22d3c57b0b4d 0x15ec2d545a98af6) (w 0x68e0bf81a28b57 0x6920d0c17f0341 0x15f44f441a582fe 0x26be0bf89ae93d3)) (q (w 0x262a551c57d1545 0x15cc2c9498b8daa 0x16462b985908b27 0x6ba0d6c1790359) (w 0xe3c1d741af82f2 0x6360bb818c875f 0x63a2dec5750b79 0x18c44ae418f82ee))) (q (q (w 0x25e6070897892bb 0x29924f3c05b13cd 0x194c3704a658c8a 0x2d0632686a8967f) (w 0x255a4bec65512f9 0x195450949578c62 0x1c8e18887229427 0x27b24fcc25513f1)) (q (w 0x15ec51249ed872a 0x2a6e0f68a9a944b 0x2aa24e0c6371381 0x15044c34aa98a82) (w 0x26ee1cb89ba930f 0x2c1a597c633165d 0x15d45524b078ca6 0x2cee3008b3a954b)))) (q (q (q (w 0x146a555c29f1555 0x1ba4003451b82ee 0x1e37380068dd3 0x772049c6f70125) (w 0x1c340ee46e78e16 0x88e38a822283bb 0xb2a37bc72f0595 0x1ccc165470b8e62)) (q (w 0x1c363a383de8597 0xf7a38ac74b07bd 0x1d3c1ef472f8e9a 0x122e3ae848a87bf) (w 0x1842398c7930c21 0x1ee437b46118f2a 0x24e3d680928def 0x122a385c7ad0e15))) (q (q (w 0x1eb4398448b8f5a 0x88e3c782228e63 0x1bfa308c79f0c21 0x1cfc16546ff8e7e) (w 0x1b9e3d286e68597 0x1c320eec7a703b9 0x1e5c382470d8f4e 0x1c263cb87088e0b)) (q (w 0x1d6a399c7970e85 0x1e14003473f8f2e 0x1c563c28714800f 0x1ba23a1c7630e89) (w 0x1d8c39746e98ec6 0x1d16463801a8e5f 0x6a1f4c3e90035 0xe5400d43998732))))) (q (q (q (q (w 0x1d1e41c801a872b 0x6a3a5c8c50035 0xe5c00d438b8716 0xe6e1cd801a872f) (w 0x6a1f1c3e30035 0x219400d43ef87de 0x1d3e45d801a8e9b 0x6a3adc8a70035)) (q (w 0x235c00d475d91a6 0x1e16465801a8ec7 0x6a3c7c8930035 0x21f400d4793917e) (w 0x1e5e3ea801a8f2b 0xfca00dc7f50035 0x20f41f940198032 0x3e00783f28f3f))) (q (q (w 0x1e7a00ac01507e5 0x212c3a243f39096 0x13fe0c284fe8e8b 0x1d2a3a3c1750e8d) (w 0x20ec1c5474b9092 0x6160c2839a8717 0x1d3a1cdc8290e99 0x20d43ad474d9082)) (q (w 0x1d6e42b875c8e9f 0x1e123aec85b0ec5 0x20c43c74763909e 0x1e3e42287928f0b) (w 0x1e5a3c9c82d0f29 0x1fa400d47958f92 0x1c8e32387228037 0x261a3cbc6531551)))) (q (q (q (w 0x27341b8479f8ca6 0x1e9e19789ce8f4b 0x200a1dcc0590771 0x68a3d6c2e905d6) (w 0x1ee614c8a63004e 0x3c00a8019119d 0xe9c1ec47c991f2 0xe523eac55d089e)) (q (w 0x1cda3fac0d7019a 0xba425283710de2 0x2b22418c0ad0c7a 0x11242f648398c66) (w 0x21961138266907b 0x279c0eb81fd0349 0xa5a0d2c1b90ab2 0x187c3408a630632))) (q (q (w 0x19744d2828890fb 0xada449c2c104d6 0x272c1b548a78696 0xb1417487a49177) (w 0x22ee45d865c917f 0x15ac1eb48c5865e 0xb1443b48c7889e 0x8d41aa48cb8586)) (q (w 0x234e33c8a210d6e 0x235e44385af1101 0x243a4c3c245139d 0xa624d2c2c3139a) (w 0x191c13989cb832e 0x221c2a3887e939b 0x22542a3889c939f 0x21f6309887c93cf)))))))) (q (q (q (q (q (q (q (w 0x2aa62a1854711d5 0x2b2617582f10fd9 0x2d0e4ec81b50731 0x2d16316863110fd) (w 0x1f409e807b027d 0x3341cd407b827e 0x3343c9407d81ae 0x6dc29b413d81ae)) (q (w 0x2d1e19f8386827f 0xa9a5a4c5ad0d4d 0xc414a4b4b84d2 0x2a6e54d8275169b) (w 0xe0c391822703e2 0x26aa5a7c29d0712 0x26ae34e869b0406 0x2d3a5a8c6790d6d))) (q (q (w 0xa5a5a7c3070c8e 0x7c254dc2751536 0x11f212bc257049e 0x11742574b538c3a) (w 0x28a257c67b09ae 0x40413b845f01ba 0x1dfc2c94b55816e 0xd0415b4b578e5e)) (q (w 0x2084139834181c6 0x160c4ba4b59913e 0x2d7620585a696b7 0x1e25afc67d0d35) (w 0x30c4934b618812 0x195423c847d0976 0x2d8e205869a924f 0x1d3a5b2c3b10d41)))) (q (q (q (w 0x2d9e00780150032 0x13ec5b4c5af0a45 0x2db619986a896d7 0x5dc0be850b107d) (w 0x2dc6070897696df 0x23445b9c5850a11 0x2dd61c683931172 0x15cc2bc868711f5)) (q (w 0x2de6337883896ef 0x11fa5bdc5790d09 0x19cc3444b7d89b6 0x85410b86a696ff) (w 0x1b0636089749703 0x2d425c1c3b508f1 0x8c45134b858d7a 0x1aea5c3c1810afa))) (q (q (w 0x15cc5bd4b898cf2 0x2e2e0fa868e96f7 0x14a25c6c2e116fd 0x84c585403b8076) (w 0x1db43d04b8f842e 0xee01c803a9723 0x14225c9c5bf0be9 0xc1c52c4b9589f6)) (q (w 0x19dc5a04b978c8e 0xed429a4b998646 0x2e762df85511737 0x2e7e32784fb0075) (w 0x1a1a590c64f1641 0x1a1a5d0c58f03ea 0xd41ca4ba394be 0xb84190836a974b))))) (q (q (q (q (w 0x163c5168ba08643 0x6400a874c8b1f 0x7dc5c54a2d801e 0x2e863278b0a9717) (w 0x2a6618388571531 0xeaa5d3c5bf0a75 0x5fc5d24ba98812 0xaf607182bc974b)) (q (w 0x2d9a5d5c4bb08fd 0x189423d4b67915e 0x2eae1d68baa975b 0x1a9a5d7c32b06dd) (w 0x170c5104bb18cee 0x2ed63bc87a09767 0x191c188859d12e9 0x29762d68a5c976f))) (q (q (w 0x16425dcc019072d 0x14d2397c72f0efe 0xed42df84810c42 0x186c35d477f8aa2) (w 0x2e9c3bf853515be 0x11f23bfc3b50b7e 0x1aaa5d3c3b701ca 0x2604355c6ad0c02)) (q (w 0x295c35546ad86de 0xa9c304897c9777 0x2cd25dec725125a 0x2c8a5dfc6c9067a) (w 0x1b2412c8251067a 0x2f0649686a8867b 0x14223bfc5510efd 0xeb423f4bc39522)))) (q (q (q (w 0x2f1e1da83d6978b 0x286451f4bc98aa2 0x2cf25e5c3291433 0x2edc5a88a21046a) (w 0x2946528836a967b 0xd425dbc6550d4d 0x82452c435181c6 0x96412881f0979b)) (q (w 0x60c0bf8294979f 0xec41db8bb897a3 0x6400a87629773 0x1c941534bd391ea) (w 0x19545de4bd58e6a 0x2f5e1d283d8977b 0xbbc2c6830f06e1 0x2f661da847e861f))) (q (q (w 0x2f6e4d683ab07a9 0x6fa5dec3291779 0x6fe29c85350462 0x2f7602a845307ad) (w 0xf3a27fc57f09fd 0xf3a5efc3d70052 0x27dc5564be18756 0xa5a23ac29f08ea)) (q (w 0x8d42e74b4d969a 0x2f965a88a2117c7 0x2f9e1db80e508fd 0xf425f4c45f0731) (w 0x8ec5d74beb8756 0x2e3e5c7836e8477 0xa9a5d7c7050319 0xf41d74bed864e)))))) (q (q (q (q (q (w 0xc940d482a4875f 0x6ac15443258cae 0x106420a852297df 0x2fc60d882b4882b) (w 0x1a1a5f9c4d508f1 0x26c08a4bf585d6 0x159c36b866897ef 0x2fee05d829697f3)) (q (w 0x2ff633483cd09f1 0x2cc43984a50fd5 0x1645fe839b0d9a 0x126c56880f301ee) (w 0x2ffe4a5887297fb 0x1344600c43b09ed 0x16bc33789349807 0x51c1198082980b))) (q (q (w 0x30262638c078292 0x302e21d84430032 0x12e2604c3eb1811 0x134460184f10d9a) (w 0xafc42f4c0d8032 0x304639887ba981f 0x30341f084cd180d 0x25c0598c0b1812)) (q (w 0x3dc02c80670736 0x21b406a8ad101e6 0x9fc4b78b2a9817 0x16bc337828e981b) (w 0x2a74332428f8ca6 0x21cc2c2828f10ea 0x9941158c0d061a 0x8e429f898b10de)))) (q (q (q (w 0x21a41c1838703fe 0x19a42b088670aaa 0x1ad254ec4bb0db2 0xa3c43a84cf0b9e) (w 0xc2c16988730b0a 0x12ec54e824f04ae 0x262c437882910da 0xe1c11c853f0706)) (q (w 0x1584433855510d2 0x302127c6d90cd2 0x25459584ab001e 0x99407c80f70252) (w 0x114421d8443079a 0x7fc12784f709e6 0x1b641c18669070e 0x4a613f898b10da))) (q (q (w 0x20e2127c0db14d5 0x2cfc43387bb1242 0x2a9c33388690ac2 0x21d4337832f049e) (w 0x252c43982eb0d86 0x1ad2127c98b10de 0x1e7c0e088750462 0xad415b81a70096)) (q (w 0x184c30c886910ce 0x19a433285550ac2 0x252c43982eb049e 0x4a443082bf10be) (w 0x302c405898b10de 0x4a4589885c8253 0x20e41b285dc849f 0x14fc2b088670b0a))))) (q (q (q (q (w 0x1efc490878d1506 0x16bc1978b3f0f76 0x21cc43a88610cde 0x93c36686c30db2) (w 0x21743218aa710d2 0x202c4c5886f0252 0x303c42e41299816 0x3e407b80bb00fa)) (q (w 0x1fac3e58ac700ce 0x2ea2127c15302aa 0xf5c1e8808b0ac2 0x2f41cd804d008a) (w 0x36c42f82bf10ba 0x19c07c80f7012a 0x7a41ae425788a2 0x1b0c332428f86b2))) (q (q (w 0x2174321828f05a7 0xa3e1b0829f057e 0xd66334856110cd 0x217c1aec0db01ed) (w 0xd966058129051e 0x2b2456a8b2f10cd 0x9ec05a80b31566 0x1f41cd80f317fa)) (q (w 0x20a41b2806100b2 0x93c18e898b10de 0x217c4a588731016 0x9146058129051e) (w 0x262c43782570f96 0x185c30c8aaa849f 0x13da12bc6d90cca 0x185c2658479078e)))) (q (q (q (w 0x1a0c595835f0cca 0xe245ff82cd0cd2 0x19a42aa823904ae 0x1a9a147c8610db2) (w 0x21d42d7866f141a 0xbec43983450b0a 0x217431d828f13fe 0x219c18e882910da)) (q (w 0x195c1c482dd0ac2 0x21bc11c825710be 0x19a42aa88691316 0x1b6458988610db2) (w 0x114042425790c2 0x1e2022c42d0466 0x804015840d024e 0x3dc022808b011a))) (q (q (w 0x19c27b84f901f2 0x11dc1e8404588a2 0x36404a839b0066 0xe2203cc0f901ee) (w 0x8060f182cd04ca 0x2a3c03e827b1565 0x132c1af407d9052 0x18402c839b00fa)) (q (w 0x19a42aa84f700f2 0x262c36c80450402 0x1f626586b280f3 0x8ce36c86650c26) (w 0x3dc11980db06bd 0x1e421d83cd0b9e 0x19a42aa898b0402 0x1c72022c6d9008a))))))) (q (q (q (q (q (q (w 0x2ffc03cc5850cde 0xd1443a86530b5e 0x21a44338257008a 0x19a429f85550ac2) (w 0xc7412788610db2 0x262c4378c0b0252 0x4a602c839a808b 0x80607980f7016a)) (q (w 0x26455583b51529 0x3dc02c839b04f6 0x217c06d8ad101e6 0x2f407c42338582) (w 0x806100824f80c2 0x80405a80d90735 0xe6a12bc85d049e 0x95c07c8059019e))) (q (q (w 0x8cc42e824f0402 0xa72022c04510e2 0x19bc43942018c8e 0x24b43328b3f0d9a) (w 0x2c4a119c36d0e6a 0x8cc17888730d9a 0x91443482d310ea 0x262c321886f154e)) (q (w 0xafc193887110ba 0x8ca12bc85f1222 0xb4c4348875065e 0x8ce4c5886f154e) (w 0x19a42d6853f0bb9 0x1e3443a86c30d6a 0x2cbc3d8831d065e 0x219c2c284a50d1e)))) (q (q (q (w 0x8cc30986290c82 0x252c122887305e2 0x2aaa119c98b10de 0x9cc30b80db12d6) (w 0x2f44bf839a851f 0x21b44538a63016a 0x36c14782731052 0x12ec5a0429d90ba)) (q (w 0x1ea45f3892d068b 0x2f4252839b147e 0xcbc3378349016a 0x18ac178829d10ea) (w 0x8cc438882910da 0x5c43e5817310c2 0x584405816b0fd6 0x217406d828f029e))) (q (q (w 0xd9626f89c4853b 0xe6c16b8a9f08fe 0x2c3405a80bd06b6 0x21b41a48b05056e) (w 0x36c14782731052 0x1a8c14e887310ba 0x1a5a1e6c17302c2 0x2f3434c440d8da2)) (q (w 0x1afc45386791606 0xa7443983cd10ea 0x2174139828f01b6 0x95c1198871058a) (w 0x202c3f587cb10c2 0x5840b5817102e6 0x20a44368045029e 0x8ce2ca8696808b))))) (q (q (q (q (w 0xbf41858bcf168d 0x2b34555425795b6 0x1814305868c851f 0x1dbc3ab8470853b) (w 0x10b636c8668879b 0x44a19ec5bf0679 0x3544b8460b85a2 0x1c760208ae28d1b)) (q (w 0x1faa3b7c64105a5 0x16407b4911815a 0x3d2506c0d1138b 0x1a3a547c2b90082) (w 0x18ec17585851786 0x2ace06d847a953b 0x2b36433854710dd 0xc2c1c085e90d81))) (q (q (w 0x1eea2f4ca690b8a 0x3e2360c66f1452 0x29a605c8a2980ba 0x21cc31f86cf0cc9) (w 0x36c4ec847c8d9f 0xc2457482fa95c7 0x2ba602c83988613 0x1aaa581c56115a5)) (q (w 0x185c4ee4ba98b5e 0x2f0e06c80f693bb 0x2f3605e8add01e9 0x2ff6079803f01f1) (w 0x2ffe434854510dd 0xe6a605c0db056d 0x2c02606c0b30172 0x12c0e04b01846a)))) (q (q (q (w 0x15262a48662981f 0x2dca48ec6531239 0x1ada5b9c4fb0c66 0x2eb415b46c58d8a) (w 0x17da60ac0e31827 0xbd44984c17889e 0x24c631e866f094a 0x142a60cca570d4d)) (q (w 0xdc260dc4fb0a82 0x13da5c5c2ef1716 0x5ec1524c1d889e 0x19bc4684c1f82f2) (w 0x13cc36586d311aa 0x308e39287989843 0x2352612c6d909e5 0x30a63618c279432))) (q (q (w 0xbc461486b7184d 0x5cc6124c27864e 0xb540a98c26984b 0x125c08b84a5021a) (w 0x309e31a88130926 0x1fcc614c16b158d 0x234461288a5184e 0x309e24884931296)) (q (w 0x3092615c05f1435 0x2a0a616c4910926 0xafc43d8c2f8ada 0x26c1c5868d184e) (w 0x224461688a508f6 0x309e4318493092a 0x15b4616c6c30cd1 0xa5c13b8ba49863)))))) (q (q (q (q (q (w 0x40c4094c338526 0x25644314c358fe6 0x30e62b48862986f 0x29543534c3b9192) (w 0x1cdc3dd87a906d2 0xafc17587310dea 0x19bc1c9839104d6 0x5842794a558652)) (q (w 0x30fe04d80f2987b 0x3106127838b012e 0x2e0e2a28b831179 0x1bd43cc8c438cba) (w 0x310443d826b0582 0x18ac32883930722 0x1b6c36988c911a2 0x12540b984f31842))) (q (q (w 0x309c46684910926 0x2e442844c219122 0x3106368894c9723 0x1972622c4910926) (w 0x18b42a38b919722 0xa6a623c393071a 0xba40cd887b017a 0x41c08587f30716)) (q (w 0x66414d410785b2 0x43443d8097013e 0x13c204fc11705d2 0x31260b6810b88a2) (w 0x42a625c4910926 0x312c3f9809f02c6 0x261c3e98863020e 0x253c46a832906d6)))) (q (q (q (w 0xb0c32884910926 0x1cf44688c451192 0x1f4c0b18812813f 0xdac2798245064e) (w 0x27c16e86910f4a 0x311c45c84910926 0x234462288c90b06 0x1e8c39e86510586)) (q (w 0x19441618b830cba 0x124c4688c451192 0x2724621409f892a 0x2354194836b0e72) (w 0x1a7c34b82dd0d7e 0x125424b862f013e 0xb0c32884910926 0x27e4688c451192))) (q (q (w 0x41e0aa81571869 0x125e24884930215 0x27c0a781070fa6 0x30c5f68812813f) (w 0xb0c328847b0d1a 0x19743d1872d0d23 0x194424984950a8e 0x23224a7c26b0586)) (q (w 0x22e443d894f1882 0x27c31486450c8e 0x1244249889111a2 0x30844528c27119a) (w 0x15143ea88c8813f 0xe2c32e8061129f 0xed404d8799117a 0x1a4423c847b0e4a))))) (q (q (q (q (w 0x233416186510c96 0x311a325c26b04fe 0x1bd450a46918b0a 0x1b1c46a866f0652) (w 0xe4427884ef029e 0x2856175826b0726 0x233431586830c95 0x27c4488493092a)) (q (w 0x192e6138c21114a 0x1fcc2a182f11349 0x204c1da816b117a 0x113c346847909e2) (w 0x192445c86911192 0x124c24a864b10f6 0x224416186510922 0x3084452809f0c56))) (q (q (w 0x13fa325cc27119a 0xbc453d89a5129e 0x18ac32887f3021a 0x261a4a7c8bd1026) (w 0x1f4c46481070a8a 0x5ac2788497089e 0xe2c45e8061129e 0x11ec23c809b076a)) (q (w 0x19442488493092a 0x204c193862b0586 0x3084452809f1122 0x1a343258c27119a) (w 0x129450c409f892a 0x53c0b587f305e2 0x17241d98534820f 0x44c16c82968923)))) (q (q (q (w 0x12560cc829285b3 0x290a24bc5bf0d65 0xe4413582eb0dea 0x1d4095464b8726) (w 0xe2c087800f129f 0x5840874a439186 0x110c0074a7b82d6 0x354266893309e2)) (q (w 0x132421d84f09707 0x43c05c8a429843 0x3084461838b1706 0x309e03588629487) (w 0x290c04b809b01e2 0x22e462388c89487 0x1a7432285830b36 0x11ec61ac4e506ca))) (q (q (w 0x235400c810711a2 0xb6c1938b111266 0x204c050809b05a2 0x5ac0b08a7b0222) (w 0x1944461862f1486 0x17c43141078586 0x229404f81069487 0x133c35c41079122)) (q (w 0x28404d847a9887 0x311626584f714f6 0x312e00c800f0715 0x230c2008c4d887e) (w 0x31163638c44989f 0x260a16cc60b05b1 0x2b41748289136e 0xb0c1c6839104d6))))))))) (q (q (q (q (q (q (q (q (w 0x185c346460b8c5e 0x182c43d82d9136f 0x2f7a16cc7f3021e 0x314632e853f0762) (w 0x314e31787690f36 0x22f2628c62f18a1 0x1843738b250b76 0x2c417786f90762)) (q (w 0x260c5c686890d4e 0x1e643a98921125a 0x19bc3258c510f36 0x12d425988d1001e) (w 0x230c1c582d9022e 0xc46088370722 0xb0c24d838d000a 0x311446a83290ca2))) (q (q (w 0x28fa001c62f189e 0x12cc46887f305e2 0x248449980190962 0x16317849b1186) (w 0x19c50c81570fa5 0x23443f983d905e2 0x6425884b3080a 0x1e6c32e853f1266)) (q (w 0x18bc001809b000a 0x313c62288d50652 0xb0c083849b1186 0x27c4488651114a) (w 0x1ac3db80f08007 0x19742a28863117a 0x1458888d48163 0x28404d80b10f36)))) (q (q (q (w 0x2861d383d0800b 0x1a4421d83b11172 0x12d425988d1001e 0x18407880d5021e) (w 0xe2c058ca7b1186 0x22941618107000a 0x232404f88910ca2 0x182c43d40038006)) (q (w 0x48c1c587f3017a 0x126c3178003012e 0xe44888a5020e 0xbd446886d30705) (w 0x9ac16080058512 0xb4416a86f310f6 0x44c3f98759017a 0x25c09189830716))) (q (q (w 0x126c1c68391014a 0x12083c1730c5e 0x2b44c187590de6 0xe341c8826b0582) (w 0x160b9862f0936 0x1443d8add01f1 0x1fcc08982d105aa 0x2b744f9400582e6)) (q (w 0x2c44644125824a 0x132421d84f70db6 0x49443d82c102e6 0xe2c00284b3001e) (w 0x1608386511186 0x12058c0ad0511 0xc0b98107187e 0x1972002c891013e))))) (q (q (q (q (w 0xc3434e41078f36 0xb6603580f4824b 0x3e404d8a430715 0x1be6001817301e6) (w 0xe2c05c8b83021d 0x230c0b986f9012e 0xe0028003013e 0x218a002c4491899)) (q (w 0x2f7c5f046f98332 0x305c227859b0eb3 0x18fc4ca88628f6f 0x1bd432a88d4906f) (w 0xe4c1c8866d0cf2 0x4bc01180f09183 0x20dc46640238172 0x110427b48378006))) (q (q (w 0x290e379877093e7 0x3ca592c3b108f9 0x5745044b8382e6 0x57403280ee97c3) (w 0x2b4565828882bb 0x2b2e1c683910c7a 0x218a61fc25f011d 0x9ac37a4c458ada)) (q (w 0x313e29f8bde989b 0x3ca5eacbd506d5 0x16b42914c51814a 0x16461800498ab) (w 0x4440f182d51669 0x1427b89e502d6 0xb5435b41119076 0x19bc4be49e585b6)))) (q (q (q (w 0x126c0028a1498af 0xafc52a864b1192 0x1633786550c6e 0x21ea50aca7f10c5) (w 0x14fc46880051506 0x316461688d498b3 0x316629f842d114a 0x19543378c1118ad)) (q (w 0xe4425d84cb11aa 0x316e31b826b0726 0x30f259cc66d1671 0x8d454e83550936) (w 0x232435986b710f6 0x279430986431172 0x1b0c169876f0222 0x23441b08393071a))) (q (q (w 0xc466883718b2 0x148a088c891013e 0x16bc59f876f94ae 0x218a62ec393071e) (w 0x22f43338c5f8aae 0x1b544648c5d18c3 0x1443d86431626 0x235432a866f0652)) (q (w 0x20dc4688c590222 0x224404f8003119a 0x22e43198b74800b 0x317445e8ad50223) (w 0x20e262cc8d10cde 0x2a0c45c887b05d6 0x2c0c45c4c6395aa 0x14fc63188bd0a82)))))) (q (q (q (q (q (w 0x195400188cd18b2 0x1eec49087690652 0x19bc00284bb12fa 0x3166448883711a2) (w 0x232436a8c390cd1 0x30e600188cd18b2 0xb4c3218c5b10f5 0x22440028c3911aa)) (q (w 0xc466883711a2 0x45404b8b82800b 0x1b144f2834717ee 0x1b6416986130996) (w 0x21ec6268766812f 0x18a4321864116ea 0x24721a3c3930722 0xe4c1c785af0ede))) (q (q (w 0xd1c61d476f8cde 0x235432a866f151a 0x2294216853f012e 0x233404f8891000a) (w 0xe41b88d10006 0x16219849b09e1 0xb4a04bc16f09e9 0x13423d409f8c86)) (q (w 0x3644bb434788f2 0xef61de847e89eb 0x23244528a5511a9 0x18d436a86d90d86) (w 0x19a4333864310f6 0x20dc4fd88d0906f 0x174241bcc451122 0x14e429a81bb0856)))) (q (q (q (w 0x14e40dc88628377 0x2a3630a866693cb 0x11fc30b8a850375 0x14e40258af308fa) (w 0x2a344f241bb877e 0x2a36025847c93cb 0x22f462f83bf13c9 0xc44888370cae)) (q (w 0x27960b584f2906f 0x247e284891f0bb5 0x19a252ac63714a9 0x19b4398455b8ab6) (w 0x108422480149707 0x2fde27984f90926 0x30e63598be30d6d 0xa2261dc53f0ccd))) (q (q (w 0x31161358637057e 0xa22626c05703b1 0x150c45c4c5985d2 0x19141194c5f917a) (w 0x124c266810e8467 0x168462388b8821f 0x2fde3688bf698c7 0x318a575caeb0d39)) (q (w 0x185c4dc4c638b06 0x19441618c630d3e 0x1b4c45249b981b2 0x2fdc4648aeb1372) (w 0x5425a82d105b6 0x13240878a7b022a 0x444618493099a 0x1b4c0b984f285b7))))) (q (q (q (q (w 0x36416d89769373 0x224441b88cd0006 0x20de135873085b7 0x2dc25fbc0d913a1) (w 0x2ec43d4b71899a 0x3c423f8c5b021e 0x16400880d9076e 0x2fdc468801114f6)) (q (w 0x43e448800305b6 0x2f0a16dc26b0511 0x316e0b98a7b80b2 0xe001810f114a) (w 0xf42087c44309e1 0xf62631c4430746 0x15ac4314c65984e 0x31a62278bc898cf))) (q (q (w 0x2d413b845f0145 0x9340e14c6b819e 0x31ac5d281db03ae 0xf641eb8c69076e) (w 0xc633886300d6 0x274400a4c6d889e 0x132c27749d19266 0xb0c0b988a498df)) (q (w 0x230c00a8c4a98e3 0x31ce3cc865c9897 0xef263ac2270be5 0x31de26483bd81b2) (w 0xf4263cc0610fa9 0x318c4e84c7b8886 0x318e02c80d9076e 0x318a63ec56510c5)))) (q (q (q (w 0x83c2d44c7f9186 0x2ed65da865c9903 0x320e6408c7d0a29 0x10ec642cc7d07b1) (w 0x186c2558498990f 0x67c01b85171906 0x1174261838b017a 0x312c324800318d6)) (q (w 0x31f46368c7f190e 0x186c2218c848c37 0x9dc37c82988c37 0x186c1d3838b016a) (w 0x186e6138c7f0c92 0x276a37cc4fd0a2d 0x2c6434b49db8986 0xedc06c847c9633))) (q (q (w 0x31fc05a838a98ff 0x31ec4e84c7f8066 0xe2c02c80d9076e 0x274646180bd016a) (w 0x101458c4c7b98fe 0xeac23f861d080e 0x27441db80d918f6 0x2f41c580590c8e)) (q (w 0xf3258cc61b016a 0x2c644688b75094a 0xe4405280bb0fe6 0x22e42a3862d071a) (w 0xf3663688c90c36 0x2c660228c7114fd 0x22943e98327130d 0x5840b981711026))))))) (q (q (q (q (q (q (w 0x151c3168651029e 0x23244488b19142a 0xf3430d88b918da 0x186e3228ae0879b) (w 0x1f4e26184c91895 0x126250ac32906d1 0x2292570c4c50cfe 0x5ac0b987f30c16)) (q (w 0x2344337864a9633 0x1b6c36888d5114a 0xbd4565464b8d8e 0x12cc46887f31597) (w 0x2dd2636c49b0962 0x232429f83d1074e 0x192c6298bdf00c2 0x36406784f70716))) (q (q (w 0x312c49984c90762 0x234456587f3095a 0x126c58c86310ca2 0x192e13582c118da) (w 0x132445286d309ed 0x12ac3f98c4b0c16 0x2c64636864b096a 0x182e24d82c104d6)) (q (w 0x1004255843b1895 0x10ec2568c4a8c97 0x100424d8acb0fe6 0x9ac305864b11a2) (w 0x1ac1eb460b8582 0x19bc608891a8c97 0x2b2e32883930722 0x1c9c5bac337054d)))) (q (q (q (w 0x11ec39888130186 0x126446a866d0d1a 0xe4c1c8845d15c2 0xb0413586510006) (w 0xf3443d860b0c62 0x14fc44940039122 0x22943f983d705d2 0x5cc0b580eb08d6)) (q (w 0x10ec1d88c211632 0x19440018c4b1266 0xf3443d860b0c62 0xf42001c7d31122) (w 0xe2c1d2849980c2 0x304606c80cf08ee 0x30d423582dd1125 0x19743cc88c11632))) (q (q (w 0x2b2c46886510582 0x133440984cb11aa 0x3dc318826b0976 0x182c00184431822) (w 0x230644883cd10f6 0xf5c1d183b518bd 0x110c460853f18ca 0x2922460cc270006)) (q (w 0x204c3f9832705d2 0x5840b5846b114a 0x13c40a78b1902e6 0x182c00184431182) (w 0x21ec13582c10c62 0x2952001c891079a 0x232445283cd8caa 0x1b5436c88d511a2))))) (q (q (q (q (w 0x294a305c6c30d9a 0x56c27848c185de 0xa9a52ac4b314a7 0x30dc4664acb8652) (w 0x30ec62e4b198006 0x190c468866f1192 0x1954194864318c2 0x182c46a88a510f6)) (q (w 0x1b0c36686d50db2 0xc46688911632 0x182e22e83468007 0x224636a85690cd1) (w 0x234258cc5570ccd 0xbac14341118222 0x30d622f896a9823 0x23a3dcc06b0f71))) (q (q (w 0x11362268c3780e6 0x2cf261dc43d0be9 0x1641f44b3d8d7a 0x31760dc81d698a7) (w 0x312c54a8c5307a9 0xc461883b1772 0x25ac0358aaa98a7 0x1f4c23d4c5f81b6)) (q (w 0x36c6298c6188ba 0x110c1ec4c538006 0x11ea629cc2718a6 0x31846254c6588ba) (w 0xf641ea841f0886 0xc06d8c5300c2 0x318613d82b898a7 0xf62636c44f09e1)))) (q (q (q (w 0xba41b54c71889e 0x271606b89c498f7 0x3ca547c0d7151d 0x14c44ec4c7f82d6) (w 0x314a641cb1115e6 0x36c0014c5398fa 0x32160b884f698fb 0x265a643c1b710c5)) (q (w 0x317c07b49978da2 0x185c23d866909ca 0x317e00180db0c32 0x186462f856d051d) (w 0xa3e00180db0c2e 0x21ec3f980bb0691 0x1ec441c82eb05e2 0x229433781110eda))) (q (q (w 0x1b6429f88d51192 0x199433382d30daa 0x230c41d80db051e 0x252c4688c531172) (w 0x1ac49e41118006 0xf6262fc0d3051f 0x218c2278c8980d6 0x22e42a38c8b9192)) (q (w 0x323608888cd18a6 0x322a63ecc7d01ed 0xb1462988b90d22 0x2762645c111119a) (w 0x22f406d8b11190e 0x322c326864f11aa 0x321e08888cd0006 0x22940b98c2718f9)))))) (q (q (q (q (q (w 0x319c4644c87990e 0x5cc45282c50d22 0x4444668c2718fa 0x1a466438c531172) (w 0x235445e80db1905 0x321c348864d0c9e 0x1a4608888cd0006 0x169625885a50d2d)) (q (w 0x11745a88c4b0696 0x132c35f83bb0c2e 0x36c33c8b1115e6 0x193432788d5117a) (w 0x233400188c31076 0x16946254c678222 0x2d44510834b084e 0xc461883b0d7e))) (q (q (w 0x11cc22e86170c3a 0x1a5c20184ee8b4b 0x276263ec6170c3a 0x218c5b588bd036e) (w 0x151c32e879913aa 0xe3c63e86d11192 0x314c45c862d0006 0x26e445282c518ce)) (q (w 0x444466869111a2 0x312e4998c4a9373 0x117400180db1372 0x23442d288d508e6) (w 0x12c462545a58d22 0xc06d869111a2 0xc2c57549b988ba 0x20ec0b986d315ee)))) (q (q (q (w 0x2b42625c0031186 0x160c5a1869709ca 0x1e6c3b4850910c6 0xe4c1c6883b0cba) (w 0x444466862d0006 0x23446338c531172 0xe3630b861d0d22 0xe3263ec53f1919)) (q (w 0x1f4c62588a5058a 0x117c4dc85a508fe 0x234408888cd0c4a 0xc06d8c7d0d22) (w 0x1fcc17488c4871b 0x53c0b9816b114a 0x22e408888cd0c5a 0x1a444688c6718a6))) (q (q (w 0x169461380f68b4b 0x36c58888d518fa 0xc1c6868d1026 0x5cc3698abc8b4b) (w 0x44446682c5114a 0x11ec3e9869111a2 0x169400180db071a 0xe360db82b88223)) (q (w 0x21ec06d89d105b1 0x25aa088c0030222 0x44443145a58c2e 0x2e941e28a948223) (w 0x1a4606d8a8f01ea 0x27140d181731511 0x318c4bf8b71036a 0xd434880b5174a))))) (q (q (q (q (w 0xae448a81111186 0xd600180db04e6 0x185c0b98b0d0529 0x2e9c4bf8b71138a) (w 0x3d20d1c0db04e6 0x3d2014c0290066 0x2a5405a8691878a 0xd40d180290716)) (q (w 0xd6088800301b6 0xa41c586911529 0x68e001811101b6 0x1394348c2cd0d39) (w 0xf1462580f706b6 0x2cc3f9893111a2 0x193420284070346 0x8b446a84bb0fa6))) (q (q (w 0x2c4423d868d063a 0x117c54a82b70572 0xd443d838b04f6 0x44400180db0052) (w 0xa455880f68347 0x44088800301b6 0x1040218ae28717 0xf141c580f4878b)) (q (w 0xd400180db0346 0x199c1e1847c806b 0x117c5a188628347 0x36c014883b0346) (w 0x4440018035119a 0x1504329876e8223 0xed44c588bd1192 0x11f445c88d50976)))) (q (q (q (w 0x185c3208b1108f6 0x252c46880db0222 0xd60018035119a 0x44613986490531) (w 0x3d20d1c06b01ed 0x133c5d9438b8f72 0xe4c1c78b688edf 0x81e10381a0871f)) (q (w 0x75a088c1990221 0x2fa23dcc55900c6 0x1f4e23f847b077e 0xa523f9c22b0ba1) (w 0x263214ac19904ea 0x121c1ef48138492 0x17e415348b987fa 0x2bc37645f98bfe))) (q (q (w 0x11744ed45ff8152 0x110c00a46ed8956 0xb340f848d18876 0x1a6c34b820d11ab) (w 0x23d40078bd2931b 0xc401281d09373 0x274622e8bf2804b 0x11fa4edc0bd14c5)) (q (w 0x7e43474a8f81b6 0x8dc21785ce9563 0xbcc5588286846f 0x2bda558c9211362) (w 0xe0c17d83090c3e 0x3042184c3430d96 0x209a57bc17702f6 0x2c3607c874700be)))))))) (q (q (q (q (q (q (q (w 0x18dc1758a4715ed 0x1ac4134a479056 0x209a5d3c0f516d3 0x2ece12287c700ca) (w 0xda25d3c0a5174d 0x284c19487250e6a 0x2a0a5e9c17b02f2 0xbac413882b0aae)) (q (w 0x5e43cb884317a6 0x1b5442686c310b2 0x2f4e06d882e8f2f 0x1e5e581883f0f2e) (w 0x1e5e3cb86cd10a9 0x1e5c5d986d51099 0x2bda3cbc6d91066 0x58407c4af78c6e))) (q (q (w 0x26544134bb38f2e 0x2f4a5f9c63f17d3 0x5ac3f382f1141e 0x1b64419817b02f2) (w 0x21545d988070186 0x2e9c3cb80f917e6 0x190c5f44797814a 0x2ece2b68826974f)) (q (w 0x210a57fc0bd15fd 0xcfc5f84bd38f3e 0x2fc606d847c97d3 0x14a25f9cacf1555) (w 0xeb4426891d14ae 0x11ec23e856b0976 0x14fc0be81791556 0x1aa2608c84301b6)))) (q (q (q (w 0x1dd43dd85291756 0x210c60884570e62 0x14fc0be817b02f2 0x2f41c546a981b6) (w 0x152c30b845f0e8e 0xc743548acf037a 0x9cc06d89150572 0xe2e5d388510c9a)) (q (w 0x1d1a354c56b104d 0x18ac1c5473180b2 0xe2e3378ba710a2 0x2672567c5af0a49) (w 0x132c5474c1181ca 0x275429483ad184f 0x16143278b6f0ece 0x15ac41f8843109a))) (q (q (w 0x5e441385650ab2 0x2164315853f02fa 0xe2e5d388510716 0x23124e6c0bd1399) (w 0x3343a34c4b82a6 0x73407a4c5381ae 0x314c32382730532 0xe2c42a8827139a)) (q (w 0x2d44ce874698cf 0x209c4e68c5318ce 0xe2e139838b10aa 0xa4c0ed81ff11a9) (w 0x211c0ba819700be 0x7fc03581da91ab 0xc1417f82cd0632 0x5d414c82930c8e))))) (q (q (q (q (w 0x2454582838b108e 0x28a17fc27301b6 0xcec16a83490c2e 0xbfc0c88b1f03e2) (w 0x211c0ba88d50e8e 0x6d448a8b050716 0x28e13980db0572 0xbfe05a80bd0e8d)) (q (w 0x36c15c81b50146 0x54c1b540a384e6 0x235622785f08717 0x2162051c0a3104d) (w 0x210a4cec64d173a 0x5e41d683b51642 0xb5c30d8264939b 0x7c402b80531536))) (q (q (w 0x1c8c11380d901ee 0x8041c4838305fe 0x5d418386d302e6 0x209a029c647108e) (w 0x166c4ba420180ae 0x7a418085cf002a 0x28843e9860b084e 0x1afc2658af311a6)) (q (w 0x191c051884702ea 0xedc46342d78012 0x1cd41b78245109a 0x5e41618a130e4a) (w 0x24ec428430182f6 0xb5c42c83010c17 0x201c3e38327104e 0x3dc49e814f02e2)))) (q (q (q (w 0x20cc10080d90c8e 0x806051882f00a6 0x201c3f382dd141d 0x30c06a816b1866) (w 0x113c07a80f907b2 0x20bc0bd817900d6 0x209c16bc2ff0146 0xb0c10086470a7e)) (q (w 0x28c41780531066 0xc742658b508603 0x5e45098c1f10b2 0x24ee161865102f6) (w 0x24ec507c72518e5 0x1944368862f0602 0x20bc02988330586 0x82451743018146))) (q (q (w 0x289c4ba8293052e 0x132c5108b51046a 0x191c42381750d7e 0x14e45c385349277) (w 0x20fc1da84fd092a 0x14fc2a285471086 0x1c943cc865d104e 0x5e449d88591426)) (q (w 0x20bc161865102f6 0xc04426862f0146 0x80417f80531066 0x1a62029c6470c16) (w 0x1d1a100c4b10b4e 0x3c180c0150032 0x24ee22f87468c17 0x1492517c4fd1735)))))) (q (q (q (q (q (w 0xeb45794a9b9776 0x284c29480c310b2 0x5e439289d50552 0x120258fc17d02f6) (w 0x209a5cec6bb0c3a 0x136c30545698ad2 0x198a26dc84709ae 0x5e456746638d86)) (q (w 0x19bc3944acf82fa 0x5e425d84cb10b2 0xb0c029885502f6 0x28c4178ba710a2) (w 0x197458f87988e53 0x14c42a862b0ca2 0x20bc5d388510586 0x318c16b4b1f8146))) (q (q (w 0x2e9c42882c3108e 0x20fc32480a3105e 0x15142a18827109a 0x2e9c4288b1f0a7e) (w 0x2b443e942d79086 0x5d458fc16101aa 0x1d1a5ddc72905ae 0x188417f81bf1396)) (q (w 0x36406786170c4a 0x1ca416b847f08f2 0x1c943cc865d0a7e 0x2eec4038327183e) (w 0x14c42a862b0ca2 0x20bc5d388510586 0x14e16b83b50146 0x28e067805f0e8d)))) (q (q (q (w 0xb5e0b980f301f2 0x209a394c42b0029 0x16145b749cb8ab2 0xbe414a4ba7907e) (w 0x36417f42f98c92 0x20cc0b980f701f2 0xbfc16b4bbb80a6 0x20cc4138bbb00ae)) (q (w 0x18dc5d3405380a6 0x20fc2a380531056 0x20ac1628af685af 0x170c61d42ff80a6) (w 0x17c0c981da95ef 0x204c3a381f1174f 0x9ec13c81b50362 0x211c0ba82b70576))) (q (q (w 0xaa44174bbb8686 0x30ce2b6842c983f 0x19bc37a87a91071 0x1b0c36a8859109a) (w 0x20ac31b817d02f6 0xbac4194c3b80a6 0x14c41586d91876 0x5ec3cb828a9877)) (q (w 0x14c415863d02ee 0x314e25a869a8f2f 0xa1c05682dd0fce 0x18f40bb817b0516) (w 0x1fa633c0531056 0x1ac078407f8496 0x31f621084f898e7 0x1d1a641c32f06d5))))) (q (q (q (q (w 0x313402f80eb18c2 0x9742a981b703b2 0x291e0298a4681d7 0x15a636a85690cd1) (w 0x119c3008c3b0cd1 0xbac347850f0d0e 0x18fc41f88550b0a 0x5f40bb86670c82)) (q (w 0x20ac31e8569109a 0x1ed438f876d00a6 0x119e413856d0de6 0x6dc1758bd310b1) (w 0x11ec15c88550d5e 0x30cc419450f94d6 0x10b2233c82708ce 0x143c41f46af9766))) (q (q (w 0x1864320863f01b6 0x199c41788270c2e 0x20ac0bc8797057e 0x119c2b4884d00a6) (w 0x19a435788331766 0x308c53a44679766 0x18c40bc86510cba 0x14c415846710a2)) (q (w 0x29406d8c7e8a1f 0x14c41580ad0fce 0x201c06a87b28ad3 0x151c2b4882f0a1e) (w 0x1f9c052846710a2 0x15a6029882b015a 0x150c02f8c691085 0x201c3a3850f104e)))) (q (q (q (w 0x20bc06c80d5019e 0x210a357c46710a2 0x201c287854312d6 0x2144357847b09b6) (w 0xc0226dc82f08ce 0x12d40b584c30046 0x11f42128023908e 0x26d426d80db08f6)) (q (w 0x20fc30b8569109a 0x1f9c14382dd0c8a 0x2144318828b015a 0x20ac0bb817b08ce) (w 0x17c07c430180a6 0x3640678b0c89b7 0xc04419816901e6 0xa2c05280ad0fce))) (q (q (w 0x2144318817702f6 0xc06029882b08ce 0x307a2b4c8470c15 0x25ac4ce80c301b6) (w 0x119c428817b02f2 0x2cb2305c6170c2a 0x210c2a1850d139a 0x5f40bb844f0c16)) (q (w 0x20ac23388510c62 0x110c2b4460b80a6 0x11e41e784c90986 0x151c28689cd073a) (w 0x27543b6860b109a 0xc0438c871f0e4a 0x2144318817d02ee 0x185c029882b08ce))))))) (q (q (q (q (q (q (w 0x2ea2180c645107e 0x27e43bc884d0f7e 0x7c42a18b2100d6 0xcec42c884313d2) (w 0xeb40db81b1063a 0xae415b8bbb0976 0x20cc06d847b08fa 0xb041628827105e)) (q (w 0x1864322883f0602 0x211c0ba81790c2e 0x119c42880531056 0x1ac0b980f68603) (w 0x13f44b0460b81b6 0xb1430588328d5f 0x1e5e160882f104e 0x119c42880531056))) (q (q (w 0xe9c03083d48f67 0x26760678c3492c3 0x11fc4d6845d0e51 0x1d1c06c871d12d6) (w 0xed429a8961133a 0x2b3a394c84709fa 0x27443cc885913aa 0x26b421080150cba)) (q (w 0xedc02c847f07ae 0x20ac318884701b2 0x210c2a2864f00a6 0x27e623388510e52) (w 0x20ac3188bb5159d 0x21442a2864f00a6 0x18c45da4acf88ce 0x14c415846710a2)))) (q (q (q (w 0x258449d847c961b 0x5e45868529075a 0x21442a2864f02fa 0x1ca442189f908ce) (w 0xeb453945298f66 0x1d1c15489610e56 0x30c06d80cf105e 0x193c2a289f90a52)) (q (w 0x5ec0bc87291086 0x1ecc233885102fa 0x15a45b489ac8a53 0x16b44e88a2109b2) (w 0x151c0bc8ba1139a 0x119c4288529107e 0x1cae3d98acf10b2 0xa1c5b782dd16b5))) (q (q (w 0x1dec3ba86f30ed2 0x5ec56788590e56 0x14c415863102ee 0x20fc2a387b30602) (w 0x1cae23388510a52 0x36c41786510551 0x21440bd81790186 0x10842b4474788ce)) (q (w 0x1d1c4b5847f08ba 0x1cb45b483d7135a 0x184398493b876a 0x1dc4286839d07aa) (w 0x210c1da899d1276 0x14a441f85470e56 0x18c40be81770f66 0x14c415846710a2))))) (q (q (q (q (w 0x132457580228a53 0x1f9c23d84b502d6 0xa2c63380ad0c3a 0x18c40bb828705ba) (w 0x14c415846710a2 0x14a4426402382f6 0x17dc21185d28a53 0xcec0f8859d0bde)) (q (w 0x1cae4238175067e 0xe0415d81b10615 0x974075872b8e56 0x20cc06d82571776) (w 0xb041628827105e 0x14c415884702ea 0x1caa398c46710a2 0x211c0ba825d1776))) (q (q (w 0x209a395c529104e 0x5d412b872b01d6 0x1a32075c529108e 0x95e37a880708ae) (w 0x2162395c0a505b1 0x57c40383370bd2 0x1cac4ab831d070e 0x211c0ba817904ba)) (q (w 0x2144029882b02ee 0x20bc294830108ce 0x2afa075c82701d6 0x54c3e3880708aa) (w 0xba41b5814f02ae 0x263a2f4c0531056 0x1f9c395c4b502d6 0x8c4d887370bd2)))) (q (q (q (w 0x14a439880eb1066 0x133440340238602 0x8c2658859065e 0x20ba2f4c0eb1066) (w 0x2e1442c83291826 0x20cc011831d0bd2 0x319a011c52901d6 0xa2c0be84651706)) (q (w 0x214431881771362 0x5ec029882b08ce 0x1d1c41787270ca2 0x14a4398802301b6) (w 0x8e23388510602 0x166c075c4490bed 0x14a64e580228603 0x102c26a84d90ad1))) (q (q (w 0x16b434d89750d66 0x2754143852505ba 0x5e43d187990de6 0x18c40be817702f6) (w 0x8c29f80531056 0x19e423388510c9e 0x14c41586310cba 0x214432780230a7e)) (q (w 0x210c567885908ce 0x2f922f4c84d0a52 0x17a430b8b650996 0x210c4268acf10b2) (w 0x182c41345298a52 0x21443cb85288bd3 0x14a6029882b08ce 0x2d0a305c4b115d5)))))) (q (q (q (w 0x5cc23d8ad108be 0x20bc41980db02ea 0x20ac16082c5104e 0x1cc6233885100a6) (w 0x8e29486a90045 0x14a60b8845509ed 0x1a22011c02310a9 0x53c24d8a471672)) (q (w 0x18c42658c1d09de 0x14c41582eb058a 0x214417f86f30f6a 0x1aa6227802308ce) (w 0x19bc51f84610de9 0x18c40be817b0c9a 0x1c64029882b05d6 0x214417f86f30f6a))) (q (q (w 0x2162230c02308ce 0x3072230c4610d52 0x11242b446a98996 0x2b0c27984f90986) (w 0x1f9c17a8a1c8f2f 0x307426185690966 0x216433787970936 0x5dc0bd86a91586)) (w 0x20ac23388510c62 0x20cc0b9802300a6 0x56988c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,122056528863313),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(17,17180885027),(18,792726454291046533),(20,13221675141),(26,67),(29,108203214755541699262603271),(34,1376313),(40,747680011046158471),(41,1482787),(60,2576175540341064627155385100779568),(61,26125523834744210752942738446213621525698821931025),(62,140754603163886),(63,62870599741582824055120008),(73,126033542186047456325828627),(75,9445732885816805957789),(79,17114800309),(80,1031438677165801605),(81,761191359348523043),(88,93091568025198314593337373),(117,9445818463007429730480),(131,15348236069760230293560),(133,122060555944081),(135,122060556312736),(136,1031424932129874068),(143,837758051981418645),(146,9445872506202152771741),(148,92368775749764),(149,544759509646406076895413289100),(158,824257697989820468),(159,8781695141208057634985),(174,761195758267564177),(194,124804368744580),(198,1315079681447600132),(199,1315106069726666756),(208,810742502202318980),(209,11342708886),(210,69823878608783297181966468),(214,1324087980348203014),(215,1324114368627269638),(217,1121523314164293758),(221,1121523866068074631),(223,70126220951332925597876358),(224,1035923583082487942),(225,1035927981531652230),(238,14499618255385133416482),(256,5192923331761572848961158693486764),(258,623995531359238162279860240532),(259,810740302977540228),(269,93696104703966975552249871),(271,9445818439364976648352),(273,128452426897000134244352014),(281,9445872513900143747292),(283,131957436235919),(285,96716463898127336021942289),(295,12148015237),(299,1022575349041176426088159797278),(318,1139544861311459475),(322,11363464596172608667668),(327,11342700694),(329,103366241058964),(330,9003042535651572883625),(334,309520072655056519837319135252),(337,11437260579666835849238),(341,8855148793948214386743),(350,855784546461073567),(357,130870721258093759498174490),(361,17114800372),(363,13135108669923839057955),(364,11342626964),(365,93091568025198314727579668),(380,1031430430090764457),(381,8633945525139679756445),(383,1387177412827553827),(384,9445872508951737245872),(386,8633945525140149616802),(388,77077654945954450227069085),(389,9335106449725394895010),(391,2535588436701121909004785076772896),(394,9335106447525364908189),(400,96718677547955176494858271),(402,93695551342177711003418671),(414,77077913385045457242562722),(416,106115154460831),(418,14094316844858177691710),(419,14899888263),(420,5152336224795940374695112271380628),(421,9408893424920318804130),(424,140200014921887),(428,140754199838820),(430,12282232968),(434,9335178535359261147297),(453,96716463925156082222358557),(454,1040432131183288470),(455,108203546859990918779166787),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,92368775725188),(469,125358017388676),(471,179225630400551),(476,16175128711),(478,14899863687),(482,12282044551),(486,38388006967726499579748405),(495,15053020595190753755202),(497,923326993851793540),(500,932334193106534532),(503,986377388634980484),(505,119860593524899),(518,9335178535360469500124),(522,108203214755541699263078479),(534,16712007873),(550,72845344589573134576918664),(560,140753662124067),(563,2039843),(570,8486452642841458180230),(581,126035018123768025208995866),(584,1148545463832297679),(586,1031427680908943508),(587,9445881521099398504670),(588,114362498449541),(599,139102919057565),(621,92919471177861),(634,1818759),(639,15436906723),(647,3837215532097382670367),(650,1062977070777794724),(653,30225580658762184805892100),(660,140753663410321),(676,1153058410180960485),(679,16712081639),(685,140754200436965),(692,140753662050339),(711,7708197100478817927867835863113764),(712,13429734148748914294828),(713,13429788191944442740780),(722,16443564182),(723,1080994217999302828),(724,1135039063399170220),(725,1135037413527748780),(734,13503521126143398363182),(742,1144046262788341966),(743,1080995317645164718),(744,1144046262788145326),(745,1144045712428351662),(756,12953509923),(764,11437508280944943357974),(767,15089733919009159684102),(773,1153060606586618016),(774,93696104897625608222597158),(776,127243944051482240049889330),(781,9445872513900143747260),(805,127557309087913),(817,140204444647656),(821,16980582569),(838,1720479),(840,9445872506202152755387),(846,1153060608667254972),(848,140201827098822),(853,1720444884026638398),(854,314470018906806646048475709472),(855,1044962122512392361),(864,14130777986341454708796),(866,9408965514402811355326),(871,136902151045244),(879,58337681405923517195878537),(880,115457101795695841719935038),(881,14647012050793696116740),(882,1153027620096827559),(883,14352044302795457003554),(884,14942159955973048942596),(885,3318039),(886,16980336794),(887,1098981675319402643),(888,1032479775975929095683020595220),(889,3547445),(890,124826092412252981700476978),(891,124826092160020613624643610),(892,9003056070092773687460),(894,111225861422538290530746416),(895,3547421),(896,3547423),(898,3252517),(900,3252519),(901,126035017979635242799349786),(902,14499618272979467206722),(903,14610298719827390726178),(904,14905446625006743552034),(905,15089914065743839068194),(906,14794766178158820032578),(909,9445818464106941358256),(910,1044962122310688903),(912,129359674799147903906914324),(913,1153060604975915181),(914,3383607),(916,127558852845603),(917,140754468872349),(918,3547447),(919,2271899778577775274351287710793772),(920,14898634787),(921,3252551),(926,3547457),(927,3252569),(929,3318087),(930,129202415255684),(931,170434436202531),(932,14610298737421724516418),(933,80273342496875),(934,1026900988382969956),(935,864771401797632064),(937,3416405),(938,3449173),(939,3514709),(940,1044960471835836614),(941,1134987379439861884),(942,1143994578694602878),(945,1080944183911415920),(946,98966851551284),(948,3416421),(949,3449189),(950,3481957),(951,1153061709319905487),(953,3121511),(955,3449191),(956,3481959),(959,1148550411634589864),(962,819735405523927094),(964,3121521),(966,3481969),(967,1035908187637710950),(968,1148539965535690912),(969,810728206269186100),(970,657604719426961424),(974,3121529),(975,38388006967746293205008422),(978,2454463750953809455401036138545184),(979,21103948896836493291803335918528757791),(981,3874227456033841689454990374207508),(982,1134992872366907445),(985,466979),(987,77380587593332633061867696),(988,1040424433796546693),(996,1117012568181407864),(1001,1040453570586132612),(1002,132506520191109),(1017,1144046262788145329),(1018,887309742778802308),(1033,8633945523490613698722),(1034,711649014467035166),(1048,37781330191917463363649565),(1051,1032478869355459468289500438581),(1052,14020088513050473963580),(1054,9445818464107210014925),(1074,8855301951524280041616),(1086,77078319289954831235776660),(1096,16712081577),(1097,299617157098853690537144655892),(1107,77077654900915705845399702),(1116,123314455468334038047637570),(1117,2454463750953809455402135918673952),(1119,2454463750953809455397187310845981),(1120,114852565098911132782436397),(1122,21103948896836493291803338118088884255),(1123,132504440086664),(1125,819754096348635193),(1127,1116972980930379896),(1128,128657491894407),(1129,633902378470167539338148495518),(1130,1085498367919587504),(1131,8855473082259450224692),(1159,96716463916146683877253149),(1160,92369446150165),(1161,8855473083358559150134),(1162,104465887043734),(1163,846776247090651269),(1164,14093884498194169839678),(1165,14093884498192558907423),(1166,14093884496544566927454),(1167,2353039321721917269672125079879748),(1168,3416445),(1169,1153061708313116883),(1170,93696289450634738238152726),(1171,945879889513574957291351244855),(1172,93696104730989123407880214),(1173,17114480799),(1174,3383679),(1175,3137917),(1176,38388006990259340922232861),(1177,1695894),(1178,2535603292889062664220725840937040),(1179,134702322122872),(1180,141303955292224),(1182,10671538312),(1183,106113543618696),(1184,108203214782563847118823494),(1185,3137913),(1186,136901278269492),(1187,3121473),(1188,12950091770787864870978),(1189,2072825),(1190,140753663410396),(1191,4462669916623847844076646281920645),(1192,3121461),(1193,111225640025578959729721392),(1194,82472499413022),(1195,36572293687334791633207316),(1196,17181909161),(1197,128105990357056),(1198,11363739315200122454036),(1199,8560329705973257527465),(1201,1017919075747627062),(1202,127558852821158),(1203,2629941),(1204,93391917921215851992055840),(1205,15503868054),(1206,14093884498194169970782),(1207,17181942009),(1208,14094164118),(1209,14093884498194169970750),(1210,9445881522748867313852),(1211,14899396743),(1212,17114062983),(1213,6863004042621361627236),(1214,14093884496543291547703),(1215,17113989255),(1216,3137857),(1217,12544330956260445290516),(1218,869283249371987996),(1219,20106967047816328580607980009158869009),(1220,2629943),(1221,2040049),(1222,5192923331761572821935160869372066),(1224,3023207),(1225,136905640345652),(1226,16712106153),(1227,1139543212245614780),(1228,2150158270771006118241827568320546),(1229,139104663568436),(1230,1892499),(1231,8633900483645847994530),(1232,109412279795844),(1233,16443293846),(1234,2454463750953809455401036071297053),(1235,104465886789779),(1236,1153060609606459549),(1237,5192923329947815094563755007525026),(1238,127557107761288),(1239,1053947328648847525),(1240,3416373),(1241,9445872508950931939516),(1242,9445872508949925167261),(1243,2007199),(1244,1080983771162443888),(1245,69822808711137822655037572),(1246,855784546259771542),(1247,14130498728525914570784),(1248,102770058424580225307541533),(1249,25942836127355921462632720756362311845709443399697),(1250,12282232967),(1251,127554691555464),(1252,3449209),(1255,8855464075059792781364),(1256,17114554566),(1257,13288857750),(1258,3383655),(1259,77380587593335931865440464),(1260,116010759012502),(1261,1098977826827509893),(1262,116011094679716),(1263,9445872513900344877244),(1264,1153060607727632589),(1265,720662262109593736),(1266,140752388325533),(1267,8855464076159304409142),(1268,1144045712428294318),(1269,77380144857964063808397509),(1270,9445786922414660690080),(1271,9445872513899808129203),(1272,77380587593332631719485609),(1273,1153043564290375825),(1274,10134519838),(1275,10939973686),(1277,16980582632),(1278,1085473624411127944),(1279,1153060605781213341),(1280,314456417236916848212670988320),(1281,13909408048608417906748),(1282,11400650854583918886972),(1283,14020088508101866258492),(1284,87970997764241),(1285,10738647185),(1286,10738720903),(1287,11474419814281224454200),(1288,21104030021515892747557267085877198886),(1289,93696436785893249061896230),(1290,96718751334932021089067056),(1291,96718234826099057001496593),(1292,2576175539735826751411898984890400),(1293,87971467427973),(1294,2535603292888287675761057946026020),(1295,2271904730338006202848682145497134),(1296,1153061709319880926),(1297,5111771407403575510474127448834244),(1298,76171182140357687318487176),(1299,9335106447525834768546),(1300,87970863521925),(1301,93091568025198314727579684),(1302,8634103167071704154212),(1303,130857454854373),(1304,76473561146694288360972484),(1305,93696104730989123407880230),(1306,93696104744503220824875046),(1307,11437553318590417379366),(1308,5152281742740121736583994464714894),(1309,14020097521899197530204),(1310,9335151503865624019122),(1311,14020097521899197399100),(1312,633898146528692003996467200157),(1313,2924853),(1314,8855464076159572877366),(1315,4611978786491785830432),(1316,2352920464969264934159934936055828),(1317,9445818464106941382829),(1318,5192920853161189796119410466488524),(1319,1148555905367113890),(1320,2535603292888877994092713793224736),(1321,999920077515251869),(1322,999913480244158621),(1323,3137895),(1324,1098981675453816996),(1325,70730683680981960566825122),(1326,14094388937636923261046),(1327,107598936367221066481573956),(1328,160950945523586523114898718742),(1329,1098977826827509908),(1330,9335097462319832473764),(1331,14093884494344268267571),(1332,87971467501701),(1333,134702926586006),(1334,14093639703),(1335,7708078258235046477295710500200468),(1336,104465886789683),(1338,93696104744499372399837215),(1339,2352920464969264934159934936088608),(1340,114852565098911132782731356),(1341,1310855),(1342,114852565098911132782338093),(1343,11342708884),(1344,7084252354570109820981),(1345,16712007861),(1346,136905574195432),(1347,120960239009951),(1348,1144019871287582878),(1349,9187582021885594353716),(1350,115462009839751),(1351,14899790007),(1352,3121509),(1353,1794246),(1354,13289054355),(1355,140204511338679),(1356,869298644079460476),(1357,2576158206762330919680454995460134),(1358,2535581006341135292622127065735221),(1359,109413689344135),(1360,77380550614268394799202460),(1361,1144046262788087982),(1362,2576140873485644109582156943425570),(1363,16712106215),(1364,1080990362527146085),(1365,1035943375298511016),(1366,69521019978091384634785926),(1367,91819959566471),(1368,1032479775975929093483795988525),(1369,14899888311),(1370,1098977826827403397),(1371,13171484235866900856880),(1372,633896029395829624506663829661),(1373,108203399286036679835312198),(1374,140754468577440),(1375,140751448309919),(1376,12282257462),(1377,140753663287456),(1378,140752186507421),(1379,10738704517),(1380,810733703222796349),(1381,767561212105432901075004178454),(1382,1080989266169765993),(1383,572019281995694115),(1384,10738647173),(1385,16712007909),(1386,16711999717),(1387,103366241058973),(1388,9445602264932722991264),(1389,633898146528692006746655572128),(1390,103366240837765),(1391,105014636109975),(1392,1148538865957093530),(1393,13289054374),(1394,2535603292889062655211326757535792),(1395,124807187701924),(1396,950348591616041092),(1398,1067447680156934276),(1399,14698463382),(1400,2576175539736601708340870654853168),(1401,17114382486),(1402,1153027618216861757),(1403,9445881516150992003248),(1404,9371810785588952809630),(1405,14020088513050674954269),(1406,9298023808193663434908),(1407,125906229543045),(1408,131403921899695),(1409,2040037),(1410,100617462079638),(1411,2576145825245948775514051426254880),(1412,626473528607483721824894992534),(1413,108203214782563847118823462),(1415,1044962121102721159),(1416,17114480790),(1417,17181909173),(1418,100615380787239),(1419,111225861386506744800010288),(1420,136905574113449),(1421,15975173135897138167840),(1422,96718751334932020552007711),(1423,127008492503199),(1424,108203325436006141721624614),(1425,77380661366775035649687714),(1426,14094557334),(1427,1499299),(1428,140752253616223),(1429,1135011022027219100),(1431,2535581005434108737882547498123296),(1432,77380661420841874503745735),(1433,9297978754048064987190),(1434,77380661380303427791585442),(1435,9298194926832661831741),(1437,767600205018230451037509443606),(1438,631425893486019173392600809631),(1439,14093884496544566927422),(1440,14093884496545103724606),(1441,63777589254200074196631684),(1442,125356406153333),(1443,9445602261084499468448),(1444,14094388902452215595070),(1445,93698355485970993707933718),(1446,1098981675319574661),(1447,5192923326925279062997258722361504),(1448,1153061709319749822),(1449,16845947030),(1450,99516473909395),(1451,2515288693821595319438654726225964),(1452,9150454354801875927070),(1454,1080994217999442092),(1455,9445872510600199241915),(1456,887303695062114436),(1457,77380587633871627382005948),(1458,17114480847),(1459,981897982156210240),(1461,886403455877045606638934597702),(1462,115457101795695840444506143),(1464,1302663),(1465,107599010140684363347304516),(1466,767561212105392368128266330134),(1467,1711506404651393084),(1468,14020097521898996146236),(1469,1711436585663029340),(1470,113812742332566),(1471,14020088509750529458235),(1472,14093884496544902029359),(1474,1148557009375445182),(1475,1139542110049312935),(1476,1148557009174118590),(1477,7708107968795989326425056858185760),(1478,14020088509750529499195),(1479,487337520944197132207103449395312938311712),(1480,2454463750953957205016554089513016),(1481,77380661380308928101482672),(1482,107598678076773038438522948),(1483,1139516820879220900),(1484,14093884495993535733819),(1485,130857454854370),(1486,9408911456362265297046),(1487,108203325436006141721239559),(1488,108203325463028289376133158),(1489,7708197100478817945883887129886780),(1490,108312969494662),(1491,1044931882184417413),(1492,14093884491596093440062),(1493,10067107911),(1494,14899634326),(1495,1787957642321502212),(1496,14093884494345342009403),(1499,14093884496544365264951),(1500,8634058123378378948740),(1502,124826276771579287373799446),(1503,77077913385040509440196770),(1504,15237582629114894598206),(1505,10738532487),(1506,14899396679),(1507,127558852673672),(1508,132506654998664),(1509,2576175539735826751410799204818976),(1510,103366240944261),(1511,8892384591956164354210),(1512,134153036538019),(1514,2393485284176568275008928950255638),(1515,1044949476517675141),(1516,15503966358),(1517,1044960471164190852),(1518,1085495066833854599),(1519,127557309087877),(1520,87421241950353),(1521,1080995317645164735),(1522,77380661434356521609445582),(1523,14899667079),(1524,869295345343258793),(1525,8412652158497523302532),(1526,767558490066943363399410769942),(1527,767558491468895913001336619015),(1528,14094483639),(1529,1049454174180622504),(1530,114852565098911132446892085),(1531,1794183),(1532,16712081601),(1533,1098981675319574685),(1534,10738630791),(1535,1080990365681393769),(1536,140752388219040),(1537,140751381201055),(1538,2576175539736601708340871393149008),(1539,549707643026093256057979797638),(1540,66194592298161547586437254),(1541,12752183474),(1542,92369514045574),(1543,1035923583082487959),(1544,100617260703879),(1546,122058542866591),(1547,1153054011597586608),(1548,13245334269154263154750),(1549,107598678099293235598630948),(1550,140753663410336),(1552,14765645984),(1553,3088695),(1554,136904097628353),(1555,17114382519),(1556,1286277),(1557,92919471251589),(1558,17114800360),(1559,16711590057),(1560,17114800297),(1561,16711688361),(1563,62871706577752443885592712),(1564,77380661420845722727334094),(1566,140752388325535),(1567,72845455238512378637287560),(1568,139104395968732),(1569,1153061708312993982),(1570,93091900089111838659616788),(1571,36574359983910066288353336),(1572,122060555919505),(1573,21103948896836493291803338118088876061),(1575,114362497933417),(1576,10738647061),(1577,9445872513900344737949),(1578,108207678930658481849253958),(1579,14093884498192558989367),(1580,762606125446892033885715275796),(1581,1581191),(1582,8560329674634894049415),(1583,12282306719),(1585,15705350279),(1586,14899962006),(1589,12147966099),(1590,132506051117216),(1591,140754602918096),(1592,132506722009224),(1593,92919471194260),(1594,77380144857966262831538351),(1595,1695879),(1596,16175112325),(1597,96716463925153882997784605),(1598,1153044114918989984),(1599,10537320596),(1600,1135039063399170189),(1601,96718751334932021088878623),(1602,140752388227217),(1604,127557309071529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21643f3831d1261 0x12ec2658ab9070e 0x211c0ba873102e6 0xb04417865b0046) (w 0x21442b4882704ba 0x20cc029882b08ce 0x151432e446188c2 0x196e421864f0ad3)) (q (w 0x209a354c4cb08f1 0x210a398c1730346 0x197429f85450e52 0x1da43cc865105ae) (w 0x36c3938725105e 0x14c41586310e8e 0x1ecc0118461109a 0x196a3cbc46710a2))) (q (q (w 0xb5c41385650e52 0x1c7c4d8876d0f36 0x1e5c398883305fe 0x14c41586310f66) (w 0x21440118461109a 0x295c48e402388ce 0x3e406c80a285af 0xcdc12b40a381e6)) (q (w 0x2944ae89570e32 0x215433781730146 0x5dc0bd81790da6 0x1934011863102fa) (w 0x119c42885e9105e 0x20fa051c0531056 0x2b3c2a388430e52 0x14fc42a86d1109a)))) (q (q (q (w 0x20bc4d8850f05fe 0x1d1c06d88070e4e 0x20ac162802301aa 0x5f6233885100a6) (w 0xb6212bc16b18e5 0x1186051883302fa 0x13940d1450f814a 0x20cc0be802308f6)) (q (w 0x31ec3f345e98146 0x2b4405c831d029e 0x189422f8b43056e 0x20bc0be84610bd2) (w 0x26c439287371426 0xb14287828b0e32 0x5ec0bc80a31066 0x2144318817702ea))) (q (q (w 0x28e029882b08ce 0xb1452386bf10a9 0xd0c5688833029e 0x36c15b8b43063a) (w 0x20ac233885102ea 0x28c42c802300a6 0x2c420bac45f0c4a 0x28c42c817501b6)) (q (w 0x15141da884282eb 0x1e6c3a3865d15e6 0xbfc38c89b10e4a 0x1b2c42a884d1066) (w 0x8c31886bf0d8e 0x20ac16080a310b2 0x5d4417865100a6 0x8e413846710a2))))) (q (q (q (q (w 0x2c82029c40f1901 0x150c5d040a38a86 0x5de2a18b9e82eb 0xe3a0bcc55513f5) (w 0x15cc45c417b8ca6 0xa56324829482fb 0x2daa17fc54d0d5d 0x19e443e438f8a82)) (q (w 0x8ee0aa823a88c3 0x224a0d2c0090349 0x15cc5ab44678ca2 0xa762fe829c8a1f) (w 0x22fa184c1690611 0x193446245e98c62 0x196e32889a48bfb 0x2e8a357c64d0f4d))) (q (q (w 0x7cc2c7471f8c66 0xc3e120830e8b1f 0xe3a394c6d10f6d 0x16c0d2438f8ca6) (w 0x119e3188466834b 0x2f6a2c7c6330b1d 0x1f62398c3d50066 0x2d0a3a3c7d70a86)) (q (w 0x1e5e54a847d13ee 0x28823d3c6531535 0x13fc31347b38d7e 0xa2c521850c8f6f) (w 0x1834292450d8c76 0x28b210ac217042a 0xc4434e460d91ba 0x6d40eb459d8b3a)))) (q (q (q (w 0x100c2d347c780ae 0x364067875c8faf 0x4400480c08fcf 0x209e2c38508900f) (w 0x44a415c45d0901 0x5360a5814d02b2 0x3ca417c0bd1451 0xe32419c0cf016a)) (q (w 0x31f4279483f8c32 0x211e25a869e9087 0x876109821d0bc1 0xa9c15280390191) (w 0x12c027847e909b 0xfc021847e90a3 0x21564a1865c8087 0x216632682c11236))) (q (q (w 0x2faa43ec3b51525 0x11202ac00900aa 0x8c4e148938346 0x22fe0118aa49173) (w 0x1b8a003c023000d 0x8c37446e38046 0x1c4601187108dd3 0x1c4a03dc02300f5)) (q (w 0x8c38747138046 0x1b9e01186e68e1f 0x26620eec02303b9 0x8c2ff48c58046) (w 0x17fe3018a668047 0x23aa2b1c5630ccd 0x233a49dc5b50b72 0x225a4abc0b30172)))))) (q (q (q (q (q (w 0x28ba4aec8950a86 0x1ba438849618a96 0x20fe41f8b18931f 0x17c24ccc6411329) (w 0x1e9a0fec20903fa 0x269627d85af0a82 0x6b638787090359 0x11ea384c59b1079)) (q (w 0x27ba41ec45f01be 0x193c47849c38c3e 0x5cc27c49cb8c9a 0x188c2ac8536939b) (w 0x27de0c08a5a93df 0x27e606c804301e1 0x364428804300a1 0x284e3128c0a90a3))) (q (q (w 0xa1c144801f0a35 0x1a9420b85da8a37 0x1e343cc892d0b6a 0x7a418b46a58f42) (w 0xefc29c4a2983be 0x6c44cf4a2d8372 0x29ba4cfc2bb114e 0x24844d884a5015a)) (q (w 0x290e1a586ba945f 0x2c2523c989121d 0x21b252dc63d05d2 0x282a533c8f504ba) (w 0x156429e826515be 0x7945cd83b50aa2 0xdd42bf81eb0afa 0x15f422785ec84cb)))) (q (q (q (w 0xbd43fe4a6f8af6 0x2a6e0e4886c94e7 0x2f4149819710d9 0x2b3e06d82b8954b) (w 0x191c34c4aeb84e6 0x21b2586c57b0b02 0x1d1406c80f700ae 0xdcc1ba8aa51066)) (q (w 0x283e50782a6954b 0x35c44d82c104d6 0x23d407b85450186 0xc74436825d00ae) (w 0x994474864f06ea 0x2c8655288850c62 0x1d141ba80cf0345 0x25407c4b219642))) (q (q (w 0x2c844364b2d81ee 0x2ce62b6886c9643 0xddc59088f90cd2 0x33406b87449643) (w 0x2c8406d8ad096af 0xb045074b5b86ea 0x14fc31e895911f2 0x17c07c803103ae)) (q (w 0x2b440618377063a 0x240f581c306ea 0x2a94442826b1642 0x23a45ad889b0cae) (w 0x299a132c86d04ca 0x19bc37043758a8a 0x1e62d7807886ef 0x1a9c48c84bd117d))))) (q (q (q (q (w 0x221418386988dc3 0x1604315863111fa 0x280c32e4a0f8af6 0xad444d4a038cde) (w 0x3dc06c874494cf 0x2f142954aa5965a 0x2d6e2c688c49643 0xada5b4c3ad071d)) (q (w 0x1ad25b5c2b5181e 0x16042be82650d96 0x283e3148a0e96df 0x5cc1c1869309f1) (w 0xb045334b838866 0x2724585865d034e 0x254c3c3878b13aa 0x1914442860d1706))) (q (q (w 0xfb41f386190c8e 0x3da507ca0f07e2 0x226c06d82bb038e 0x226a533c65d0582) (w 0x29407b846701b6 0x2a644428a7f00d6 0x283c34c82dd06f2 0x15ec0f585810472)) (q (w 0x23f42d7865304ca 0x21b412e88f506ea 0x3da1bacb6f1202 0x1b7e06d82bb0dbe) (w 0xdd647e86d306e9 0x21b41ba8c3311f1 0x93c615831a86eb 0x1ac0b98aa50706)))) (q (q (q (w 0x21b434181ef03ca 0x2a92507c37504ca 0x1ac5338885049e 0xcdc06a881c94cf) (w 0x299c3cc892d0d4e 0x1b7c44d806b01ee 0x19bc2d7865304ca 0x21b412e88f506ea)) (q (w 0xdf41bd8b6f1202 0x1b6447c4265941e 0x23e2132ca0f04ca 0x15042a288dd1606) (w 0x18d412e88f504ca 0x2c32132c86d06ea 0xdd647e81eb1532 0xdee3a28b57134d))) (q (q (w 0x1b7e05a80bd0e89 0x283e05d80b50225 0x23a2533c5550859 0x14d254cc265076a) (w 0x2bea54dc53d1536 0x12c5574b6f8cde 0x2a642be8a9a955f 0x9962bf826511d2)) (q (w 0x2e6c2a8855904c5 0x15fc0f5857d03ca 0x54c3574a9984ca 0x1340248a389537) (w 0x2e405983968093 0x144a5c1c16701e2 0x7bc0f588dd12f6 0x4fa4bdc57f0af6))))))) (q (q (q (q (q (q (w 0xa9209fc57f0afa 0x1e64396892d0bfe 0x211c3fe4b9f8f46 0x221417582e911fa) (w 0x2e8e4ec847a9743 0x7ec20a83251189 0x1824302867507f6 0x2cfc58b85e11762)) (q (w 0x230c2b885450b5e 0x2a64474864f0472 0xb0c49689d50e4a 0x2ece13288af0652) (w 0x99c228806907b1 0x79425a869d0da2 0x2ed6132857b03d6 0x2eee48084dd0d75))) (q (q (w 0x15f42c084cb0d75 0x2f4e1618a14978b 0x25ee46e864912f5 0xc9c1948bbb1039) (w 0x22bc2be8581063a 0x20cc3a24bbb84ca 0x5c41334beb80ae 0x79455283ab18e2)) (q (w 0x65c13283e703d6 0x25ec280806b03ae 0x226c06d82ba92f7 0x8e41b4831d1776) (w 0x4aa5ddc265115e 0xeac005802f0066 0x12d430b86450d1a 0x23f40b58bb5108e)))) (q (q (q (w 0xb7417482eb0ffa 0x15ec1f883e70b02 0x278a095c265115e 0x28fc25287fd02d6) (w 0xe5c48088fd019e 0x1b1c3ea86d1076e 0x23d446e8a6f118e 0x272432e85450a86)) (q (w 0x2eec39b87391242 0x18c4162806b0256 0x22bc425897b110a 0x2a64474864f04ca) (w 0x15f42c0807c8257 0x4ac61688f880fb 0x278e07182ba92f7 0x1e24b3c96706d1))) (q (q (w 0x8c0be40798a82 0x28fc0d585b9176b 0x1a9c4be82890d0e 0x24b44d88921146a) (w 0xda439a87370e4a 0x194c19482bf04d6 0x2eee175866f0c7a 0x302e02f819703ad)) (q (w 0x8e403c89fb11f9 0x240454c88e90ca6 0x303e09588f912f6 0x303c47a86d50cd1) (w 0xad2607c12b11f2 0xca444d86670c32 0x2b4c46e4c13863a 0x24046098c0f183f))))) (q (q (q (q (w 0x22bc09588f912f6 0xcbc40e412b84ca 0x4ae095886c92f7 0x1972607c2f10ff9) (w 0x27143a24c358c5a 0x226c0b880b5017a 0x22143d282930586 0x45c2f482f10632)) (q (w 0x22bc11c81ef03ca 0x2a64474864f04ca 0x29fa18cc8fd0c56 0x17a616288850176) (w 0x8840c687050e1d 0x142c28485dd0042 0x1cf43b4878d06de 0x1e8417582ef05c2))) (q (q (w 0x19743d287a30f36 0xc643fe816d0bd2 0x99445782390ae2 0x23a427d862b0c9e) (w 0xc6647e85851532 0x17a6338849d0d09 0x105421c87510e1a 0x1e3428485e307ee)) (q (w 0x1e843b4892113aa 0x230c2b8879b0f32 0x2a6447484fb0472 0x93c5ab43f78b0a) (w 0xb1444d88851126 0x53c1fb865d0586 0x22bc2b288dd0632 0x23a4327853f04ca)))) (q (q (q (w 0x18ac0e580871532 0x23d4133826311fa 0x1b0c2f586bf11f2 0x4ac13281eb03ca) (w 0x278c44d41cb80fa 0xc741978329103a 0xfde06a847e8633 0x24f2284cb390255)) (q (w 0x19720e7c12b039e 0x73c43645eb8c5e 0x97c43641cf81aa 0x2ecc0aa88f50fb6) (w 0x1cf43c68bd306de 0x8e43d187990f42 0xb0c0e589010652 0x994457850911f2))) (q (q (w 0x194c095853f0bd6 0x72c4808a9911d2 0x22bc28488f90586 0x73c40e49e384ca) (w 0x9cc5d041cf93c6 0x22bc2bd85810c32 0xd6a4f1c2dd04ca 0x278c15c82b501c6)) (q (w 0x1e8c39e831906d2 0x22bc11c81ef03d6 0x226c0e5890104ca 0x4ac29f865d039e) (w 0x240454c88e90ca6 0x142447c862f0396 0xb1457588848257 0x22bc0e7889b0256)))))) (q (q (q (q (q (w 0x4ae28488f904ca 0x3dc55780db0385 0x2a640f581710397 0x99c131812b038e) (w 0x73e13281eb03ca 0x114c5ee855d00a9 0x79413081cf07ce 0x7ac0e0804f04ca)) (q (w 0x1d1202ac12b1532 0x70c06d883d0052 0x231c53783b709ca 0x7240e381cb18e2) (w 0x2a640f581cf00aa 0x13c54640558256 0x13344bd89188257 0x16cc46241c78976))) (q (q (w 0x266439880f88393 0x73e33786868397 0xa2415380910a35 0x20e40d582bf04d6) (w 0x18dc1758a371182 0x1f04379872d0cde 0xca41bb87bb1242 0x226c0d38a3683cb)) (q (w 0x15fc2be813f0a6e 0xddc0d38c12827f 0x4fc47486530f3e 0x1ea449687b50e5a) (w 0x1b0c480866f1072 0x22bc541888505d6 0x23f436a88f5085a 0x307c436866913f6)))) (q (q (q (w 0xd8c59f413f9672 0x1e1c3df88390bba 0x1dd44ea87791242 0x98633785af0b0a) (w 0x2312131c0650fb5 0x1d12132c5890b0e 0xc6607b8ad1078a 0x263a0f2c65303c9)) (q (w 0x1df2048c01f0122 0xc8c5d843e78dce 0x191c189884688a7 0x2214284c57b0b02) (w 0x121c34247758ffa 0xbb43ba46718ce2 0x1afc03e42ed85ce 0x1df60fa88c48eeb))) (q (q (w 0x24623cfc66f1239 0x25ee315864d10aa 0xbbc4f1c24106d1 0x1c1e0ee870694df) (w 0x162c34283f90bb5 0x1e843c6879b1242 0x6be38381ae87f3 0xc8c38847078b6e)) (q (w 0x2aec59f4323865a 0x2ad45578744951b 0x245422f835b02c2 0x160406d86270572) (w 0x1a8c2bf81ef03d6 0xdd254cc2730c8e 0x20a1bac8fd0da6 0x44c02480b51412))))) (q (q (q (q (w 0x133451c814908fe 0xfc41f680d502c2 0x7bc1ab88fd0a12 0x2a92024c37503d6) (w 0x21b40b88065105e 0x4fc47c89870fb6 0x282436888f49413 0x54c48782dd161a)) (q (w 0x1e8c39e8049103a 0x226c194862f0cba 0x23e432686a31532 0x23f428487fd027e) (w 0x44a024c375115e 0x1040a380ef0176 0x7ac0e08011008e 0x2b445f583f103de))) (q (q (w 0x5842668b1f127a 0x36c48a82b906b6 0x7bc0f5884b04e6 0x15c04140418d46) (w 0xfb40f5815d01de 0xfc451c8149141e 0x21b40f581ef06ae 0x12ec35180d502c2)) (q (w 0x22bc020889b18ae 0x18ac32e8799125a 0x12409f88f90c9a 0x3dc5688bea8083) (w 0x21b2089c86d008f 0x57636f874509b6 0x44e08980d9019e 0x53c0b58c0f1905)))) (q (q (q (w 0x22bc020881d0226 0x18ac32e87a30e7a 0x4fc47c864d0092 0x36c41983188083) (w 0x246c40e411382e6 0x1d120e0c4bb099a 0x10e07b8ad10086 0x70402180d902b9)) (q (w 0x5cc089889b1066 0x19743cc892d0082 0x23e432680490c56 0x9143574041827e) (w 0x5840b8881d0fb6 0x1044428631029e 0x3c2024c13f11f2 0x2854052824504c6))) (q (q (w 0xa9c061873d08ce 0x19743d1872d0652 0x4fc47c864d0c62 0x1a341ad411384d6) (w 0xf143a2837b0132 0x12407b8ad101e6 0x22bc35181ef03d6 0x113c2f9409981b6)) (q (w 0x2640aec8f50da2 0x26602a857b0afa 0x12ec1c787070d55 0x249c23d88dd075a) (w 0x1ff442386170c8a 0xb7417682e905be 0x15ec2b885810226 0x30c3cc892d13aa)))))))) (q (q (q (q (q (q (q (w 0x9ac19482a70072 0x19743d1872d146e 0x4fc47c864d0c62 0x21b40248041110a) (w 0x57404c889b115e 0x1542bd857d11fa 0x2cc51787fc8093 0x26609f88f90c62)) (q (w 0x4fc47c864d038d 0x44c41e80428227 0x36c51787fd02d6 0x1e6c1758799125a) (w 0x10444286310cba 0x22bc09f88f90c9a 0xe401141138092 0xa9c353841d02fa))) (q (q (w 0xca451b8c5708ce 0x28fc089889b04d6 0x12433782eb0d0e 0x1e643968921125a) (w 0x22bc32e87a30f36 0x2214318864d1186 0x8e09f88f90082 0x189c34983c91399)) (q (w 0x30422f827b152a 0x36c07b8ad101e6 0x15fc2c089ff0712 0x1b4c0b9804100aa) (w 0x1b4c25a81248093 0x4fc23388f88227 0xd7a092c041110a 0xb741c28699136e)))) (q (q (q (w 0x44c3fe80ad024a 0x160436980491136 0x1542bd81ef03d6 0x5cc02088850d46) (w 0x2640598a728093 0x2b4407983c50e8a 0x1e6c0b980db01ee 0x18c402488fd0cba)) (q (w 0x23e43268041110a 0xcdc40e4099827e 0x193406180d5054e 0x3c2092c13f11f2) (w 0x126c05284f10792 0x23e4318868908ce 0x57623f8173027e 0x1ff407980b30085))) (q (q (w 0x704092815d05ea 0x24b404c889b04d6 0x1e6c3cc872d1242 0x23f4337865d0f46) (w 0x18c401181730092 0x23e43268041110a 0xd6c1bd4023827e 0x3d40b0805700be)) (q (w 0x1b7c0f781eb008e 0x226c13980db1822 0x4fc47c88af0586 0x1d12020c0450d46) (w 0x20cc06c86df09b6 0x1140208173008e 0x11e0d3852a8083 0x226c0b980db1125))))) (q (q (q (q (w 0x221416282c1115e 0x4fc47c80230082 0x106178890e8047 0x5840b5881d0ffa) (w 0x7cc00285e28093 0x20e2002c1f91562 0x1428d870f0ce6 0xa1c49088c30ae2)) (q (w 0x1b8c09f88f90c62 0x28cc15382130072 0x1cb43cd88c306d2 0x1cf402487a10f1a) (w 0x1e8c3798287003e 0xb14318826b0cba 0x4fc47c82eb08ce 0x185c0b58204800b))) (q (q (w 0x2a7c23d80430dbe 0x309c13980db107a 0x1b2c5e284cb0eea 0x117c021404980fa) (w 0xd5406a81611256 0x132c0f781eb0092 0x26603e86cb178a 0x5c432789870fb5)) (q (w 0xe3402188e9029e 0x36c41e847b0c4a 0x4fc47c862b0996 0x22bc36388f510da) (w 0x1f45e2831d0d96 0x12021c77511fa 0x226c32884670152 0x26444282eb0086)))) (q (q (q (w 0x23f4265813f11f2 0x22bc5e2831d0eea 0x1f436586c711ea 0x226c0248884800b) (w 0x22bc00282c3058a 0x8c480807d0d96 0x23d2002c13f11f2 0x15ec2be854511aa)) (q (w 0x14fc09f88f900aa 0x15f45cd4023800a 0x14fc01188e90afe 0x18142924005800a) (w 0x10e2d7891d0047 0x12610c82210a49 0x1e42680070df5 0x314a02ac6bf16a1))) (q (q (w 0x12a203ec6d10626 0x2d9a04cc7150ebe 0xf3a092c4ad0966 0x17da09fc551089e) (w 0xe220aec5950aba 0x2c220bec3070da6 0x6f429c41c1800a 0xcfc0c081f0838f)) (q (w 0x1415b82b90676 0x7be13982b883d7 0x8162bc85770de9 0x2db2110c17302f9) (w 0x20d41a542638cee 0x1d22176c0050686 0x1bda18cc4a3093a 0x1f92099c1370266)))))) (q (q (q (q (q (w 0xb4103413782c2 0x9b437a402d8a32 0xd7e1a186b6840f 0x22721bac6d1110d) (w 0x140f8437b8da2 0xe1600289ec83e3 0x288a18ac0050629 0x1418243ed800a)) (q (w 0xbee00282fa860b 0x2ae21f8c0051499 0x144d744a9800a 0xd2e002834a8a13) (w 0xc2a2b8c00515b5 0x14513430b800a 0xd2600283488af7 0x3a2bec005114d))) (q (q (w 0x145a7400f800a 0x160600289aa8aff 0x6200ac0050029 0x1459e4019800a) (w 0x1b7e0028bbe8d27 0xcf237bc005179d 0x14520433d800a 0x1c1e0028bb88df7)) (q (w 0xc2238ac00518c5 0x144c64309800a 0x1d7e00288128e8b 0x290a3bac00511a1) (w 0x144fb47db800a 0x16002899e8ffb 0x15fa409c00f0f25 0x15fe183864717a2)))) (q (q (q (w 0x207600780190f09 0x1e3a423c0190eb5 0x212e0078019002a 0x2136035856b18e1) (w 0x204e00c80151025 0x157c0ca85990a25 0xbb61768b348a27 0x21b600780190735)) (q (w 0x802442c15f1309 0x1d7c2c082f90cfa 0x5f410f82490e46 0x1d7a0bec647060e) (w 0x8061c483830676 0xbf4185875f168d 0xd4c0f8421f8402 0xbf613a88d285f3))) (q (q (w 0x1be21a9c2eb0d1d 0x5442345818a9a 0x7cc1b446f9801e 0x1c42391c2870a36) (w 0x1faa388c2df05ce 0x5ac53f484785e2 0x229e03588c69137 0x22be0c1817f0531)) (q (w 0x230e0b88455187d 0x1a7c03880730b4d 0x5ac09b4071825e 0x23462b58c16826f) (w 0x7c246ac6bf09e5 0x1fc246ec24d04aa 0x2962474c17302d6 0x1da47ac6490332))))) (q (q (q (q (w 0x1f4038869f081e 0x4bc149861f0322 0x2ec48b8bfb092a 0x12038c6470626) (w 0x16b44a040058696 0x6400a801a80ef 0x92c18a407d801e 0x111c039808f025e)) (q (w 0x113c2b585f4825f 0xf442b287d68497 0xa1a18ac06b07aa 0xe320c4c2e70312) (w 0x5c43e1440f84f6 0x54436449582d6 0x2072436cabd0faf 0xcec0f8481d802a))) (q (q (w 0xe34311895e8677 0x6dc15a48f98ab2 0x5f6369817c91fb 0x5f219dc33f0675) (w 0x1a9a0bec64717a2 0x7e414349018b6e 0x1bee36d86fa922f 0x249e36d86d11169)) (q (w 0x23e24c2c5b70bb9 0x2ec44d498d9376 0x12a412482fa933f 0x58407942018402) (w 0x14c01b42fb81a6 0x155c44040538a2a 0xaec11a8aa28953 0x6dc47c838d13de)))) (q (q (q (w 0x110c1d283d091f3 0x298c0f583489357 0x2fa418249af84e6 0x14ae52b852a860b) (w 0x17ba182c2730609 0x29922f7c38114ba 0x1e2441c49bb832a 0x273625687c88f13)) (q (w 0x27b6368845509f1 0x17ca4f7c1091811 0x91458d45c78b8e 0x8ce368823293ef) (w 0x2b5a504c5af1575 0x29940f84a0f8626 0x288e1228b2e942b 0x2852513c55918b9))) (q (q (w 0x8942bd829515ce 0x1ac2b281d703b6 0x297c53c42958332 0x28e65c08984942b) (w 0x289a520c1f30bb9 0x6a4292405b80b6 0x162c5ad45b38b66 0x12b42598018944f)) (q (w 0x2b1c59687929487 0x10642ee4a4d82d6 0x5bc10044198bc6 0x273625989cc8403) (w 0x165e2cb83a30a29 0x297625584b11025 0x297e144846b0d11 0x7624c2c23d1309))))))) (q (q (q (q (q (q (w 0x1fce1d985370fe6 0x8de0a582370d75 0x15940cd83a70a29 0x29ce22187c894cb) (w 0x2a6639e86f30e45 0x70a551ca9f072d 0x76c0eb8225844a 0x296c4a88352954b)) (q (w 0x231255cc63d094a 0x164255dc4a3093a 0xe1442643e787ce 0x13e21c2c44f114e) (w 0x26c452d45918892 0x2b6e2ab866895af 0x1c9a573c1ab131d 0x12c43e44ad795ae))) (q (q (w 0xafc5654aeb8956 0x12dc0974acb84d6 0x2c261978ba8825f 0x1f5a583c245160d) (w 0x1b945b54b0d8956 0x8c415d4b1b856a 0x2ce62b6886a965f 0xf4a41bc63d106d)) (q (w 0x59440543d38756 0x2d1e0258538967b 0x2d3e4e3875f03b1 0x14da4e3c06b138d) (w 0x66c2c045cb8b96 0x1ff45a74581874e 0x24b40214b4f80d6 0x271c4144b5193aa)))) (q (q (q (w 0x47403788b896af 0x576227815c9173 0x23625adc54310d1 0xb6a5b6c8df0a8a) (w 0x1ff42e542db8582 0xe8c51845cb83e2 0x2e6e4c085fe9463 0xbe2586cabd1619)) (q (w 0x2adc60d42f9869a 0x10ec26884ee869b 0x168425b869689a3 0x2e861fd850e956f) (w 0x296a18bc2cd062d 0x16c40e44bb384d6 0x111c03984108393 0x111e2d083a3096e))) (q (q (w 0x45225bcb9b1491 0x259c14441158926 0x2d82249c26b0652 0x135441545b1805e) (w 0x259e1398afe9057 0x15222cbc55d0b2d 0x1afc3b745498c82 0xc0636883008edf)) (q (w 0x1caa51dc62b1475 0x5c4085472b8da2 0x230e03288c295ff 0x572565c6551595) (w 0x18c416d415d8da2 0x2ade3228ab685b7 0x2c5a349c4dd0d25 0x194c03c4b178a8a))))) (q (q (q (q (w 0x9862a0826080f3 0x29f21bbc65306ed 0x18ec0c44a7d8c6e 0x5be0b786fa8313) (w 0x2fd2038c16b00e1 0x18dc1a9463b8c6e 0x1bee3198a7886a7 0x16ca4f7c01113dd)) (q (w 0x15645a745b38cae 0x2ac631b8ab094f3 0x28ba3cbc29f0f2d 0x19545cf4a2f8c6e) (w 0x2c7e2668b1e969f 0xc5217ec27305f9 0x15cc5134315914e 0x9962b98264944f))) (q (q (w 0x7225a8c65316a1 0x22bc1a441c98aea 0x1ca60ae87288693 0x85242cc63110b1) (w 0x194c02142158352 0x1a6034812e8087 0x124a097c5410699 0x54403d434d857e)) (q (w 0x191c18986ee80f7 0x5f6183817c8927 0x28ba038c4b500e1 0x195c10a46ef85ea) (w 0x28be0a78b28842b 0x21b2331c66310e9 0x1982436c1611806 0x10ec00746618d9a)))) (q (q (q (w 0x2d8c4ba4b298886 0x12de25b836a92eb 0x23c204802f0755 0xeae05687ee805f) (w 0x219a204c0ad0ff1 0x17142f64b5b96b6 0x1af430d844f0af6 0x217a30dc5950cf2)) (q (w 0x150c4784b618652 0x150c4404b6391ca 0x2d7c0f84b9b90fe 0x21125afc6470af6) (w 0x2db25cfc8410a86 0x9e42e54aa99552 0x6dc1a582b50c46 0x221c2a288808b97))) (q (q (w 0x2ee60618aca96db 0xae25dfc4c51371 0x29c20c1c1830302 0x7c2538c289063a) (w 0xe5c4af4bc5844e 0x9b41444bcf830a 0xb9c120834c97bb 0x2fae46e830097d3)) (q (w 0x103a5fac2450f95 0x23e442e440f819a 0x2196544886497f7 0x300e1ff84230029) (w 0xd52607c06b13f9 0x125a609c1df03c6 0x10f41eb4c1f898a 0x30fe21d84ee9877)))))) (q (q (q (q (q (w 0xe122cec59d16bd 0x2f444164b5f82e6 0x303e0c08c0e97a3 0x144620183ff0a21) (w 0x313645585431151 0x22aa629c00f0731 0x22a262ec8b10a8a 0x1a9a630c8b10a8e)) (q (w 0x2182631c32d0b76 0x134440f4b3d967a 0xba41c544d19372 0x319e1208b168717) (w 0x2efa0bdc17b1191 0x245c58b48c9899e 0x2f4a48bc24105ce 0x188c0df4bbf8472))) (q (q (w 0x2d865b0887498d3 0x25aa63dc4270b9d 0x156429c496b81b6 0xed46134c7d876a) (w 0x321e30b82d29903 0x23fc44c8c8111cd 0xb141c587fa9903 0x1dec441816b0e7a)) (q (w 0x193c29689db15a2 0x69c40d831d0e96 0xadc2be8a9f11ee 0x21241698ba306a2) (w 0xeb441e85770aea 0x189430b84cb184e 0x2c4430e8a97115a 0x19721a8c89901b6)))) (q (q (q (w 0x159c2e7477b8f3a 0x1adc359834f084e 0x321c334861308f2 0x276e26586c305a6) (w 0xd46640835111fd 0x2a7e441863b1159 0x2cc640c3c50e95 0x23a40798ad101ee)) (q (w 0x15cc31d82f50ff6 0xf52643c0db0af2 0xb6403587970066 0x14941d6853f10d6) (w 0x36c2bb85750a5a 0xc7425d86aa8a5b 0x199a645c2bb1746 0x18fe31f8b399672))) (q (q (w 0x36c15b86191671 0x1e9c55388e69673 0x15d42bb853f0cbe 0x15e464388388cbf) (w 0x1e9c36b88f28f4f 0x236c441863b115a 0x248432f8ad31506 0x15e42b986ab0f76)) (q (w 0x2ce418e81a70aea 0x149a32fc63f11f6 0x14c447386531832 0xeb430b86670a7e) (w 0x197c25d847f08f6 0x36c2bb85750af2 0x149e59c831d034e 0x185c298c56d17e5))))) (q (q (q (q (w 0xabc29386650cd2 0x321c5bb42af9672 0x18dc64587bb1242 0xabc15c82731106) (w 0x36c2ba863f11f6 0x2b4464080f6855f 0x2f343a5452781b6 0x15de16682d518d6)) (q (w 0xd6a293c8330a4d 0x15dc2938b1f02e6 0x1ddc29688e7037a 0xc740d386a70f7a) (w 0x9cc58289150572 0x1a8c2ba85791092 0xabc47b864d01b6 0xe2c4c086a68a4f))) (q (q (w 0x5ac40d87fb065e 0x14b62ba857902c2 0x14b22bbc0db0345 0x15dc0b988ad058a) (w 0x21ac15788f70c9a 0xabe44c85271106 0xd42293c61708f1 0x155429a42af855e)) (q (w 0x11142e981fc86a3 0xc620fec1df07c2 0x241218cc0350dc6 0x175c31d452d8daa) (w 0x1bcc49687b50d4e 0x9ac144834d0e32 0x18fe32a866f0c6e 0x2b6232fc0ad1491)))) (q (q (q (w 0x1afc5f246d7845a 0xb44090810c8e97 0xda090c1410136 0x78c1078209023e) (w 0x169c1e083c9072e 0x1a743228479068e 0x26c0a081210d36 0x4862558c3c823f)) (q (w 0x26c08f81ed0219 0xf9422e86ed08f6 0x13bc22781210cf6 0x26e25584f302d6) (w 0x9ac15f8ad71595 0xba42fe410d913e 0x48630b8744823f 0x1b4c0a0c4c30135))) (q (q (w 0xb46262835e83c7 0xc1c0ce833b0705 0xec423c419d972e 0xf062648c3e86bf) (w 0xe621afc4c906bd 0xd7c5f3883d17be 0x169e264843b0762 0x300233dc3391201)) (q (w 0x2af43eb87a78992 0x2b4400c80c08ff7 0x5cc06d87a701e6 0x2af40f1857f1037) (w 0x15fe25a81730da6 0x15fc593819d1035 0x5cc3698abd03c6 0x34060419d896a))))))))) (q (q (q (q (q (q (q (q (w 0x29fc10f817d165a 0x1b4c25a819d00d6 0xe645f8419d82e6 0xfcc00c800f072e) (w 0x271455e819d1086 0x6760b981e30da6 0x78e23c86210a79 0x27ca10fc62108f1)) (q (w 0x2b4233457f8992 0x1ac12481d09037 0x50455e86d70fae 0x1b5e36981730f4e) (w 0x5cc36981410ff5 0x30418a81128ff7 0x1fec53f817d04a6 0xe54383830b0712))) (q (q (w 0x3c00a801907e6 0x5cc3d38141157a 0x27fc06041138da6 0x1b4c53f817d0492) (w 0x14241c1417d82e6 0x5f40d08221060e 0x44c0ef81e90dae 0x1e9c0a0800f0032)) (q (w 0x44e0b986d3157a 0x11f440a80c316e9 0x268c34b417d8d1a 0x17ec34741e996a6) (w 0x161428d42218d16 0x2e3438742498b1a 0x1d7c1ad42539716 0xaec15c822704f2)))) (q (q (q (w 0x15626580548617 0x11ea18ac0670f99 0xd1630e866d068a 0x11e228dc62508f1) (w 0x2b322fdc3970732 0x17e432e468b8746 0x1cd439c87251392 0x1c4c3c085928bf3)) (q (w 0x1b5e5e087348b27 0xe1c3afc2790ded 0x17c5e7478196d6 0x103c0db81d70f8e) (w 0x136426a88128f8f 0x236e25683f28ff7 0x29e442785af0f1d 0x3400b81e1181e))) (q (q (w 0x1e1247dc1ed0026 0xbac1b449a39582 0x20a42b689c693e7 0x5c1cd485390a6) (w 0x236a4ffc013001a 0xb0c4d148db8966 0x2b06009800d002e 0x19bc32688550d4d)) (q (w 0x25242604ad38c56 0x2b5e26587b29293 0x3400b85590735 0x271c1cd4ad98026) (w 0x5c0098ad995b2 0xe6a59cc845001a 0x22bc4164b758ad6 0x1d3c32d89f49717))))) (q (q (q (q (w 0x4c00687850c5e 0xa3c4044b97802e 0x18bc3c28b970cb6 0x4c00680170e9e) (w 0x6c4148bd105ba 0x5c009882d0176 0x14fc5ab4b97801a 0x28fc495875c96af)) (q (w 0x196c3cd88091242 0x215c25282f10cba 0x2e5c00d86170c8e 0x1d3c560864f0176) (w 0x2ce44168b570c5e 0x5c009800d0f0a 0x126c0a78c6c972f 0x28fc1b584bb0ec6))) (q (q (w 0x5c1948c5706ee 0x1e525e0c013001a 0x53c0aa80f900ce 0x24ac40a832706d6) (w 0x3400b8bc10eba 0x5fc14982dd0026 0x1e6c49087a30e7a 0x215c32e8799125a)) (q (w 0x18bc59c864f16ae 0x3400b874f1582 0x2e2c30b86470026 0x3400b8785172e) (w 0x2c9c429882d0026 0x2e5e2d085189717 0x2f0626a84d907e5 0x304087c4b3021d)))) (q (q (q (w 0x9fc006801718e6 0x2a40578006979b 0x2f344ff4bcf84d6 0xd541ab84dd01aa) (w 0x79c5c58b2703da 0x7b40f3835502c2 0x165c3b14357964e 0x3400b8545173e)) (q (w 0x2e7e28e817f0026 0x23124dac6d11369 0x19d42918bcd8836 0x2cfc2d78ba90c0a) (w 0x2f96424883b0652 0x213c5f280550eb9 0xb9c42b87e9136a 0xb7417582e905be))) (q (q (w 0x24b44ea83f508ce 0x1e8c39683250f32 0x18bc3278b9f0cba 0x343c2826b1582) (w 0x2e225f2c0170026 0x28dc404875d09ba 0x26d40d585cf14ea 0xbac38888570dd2)) (q (w 0x4c006801705ba 0x1474424883b03ce 0x5dc15449b587c2 0x1c14371818f0356) (w 0x193c424883b0e1e 0x53c4fa8c7282ef 0x341b48371064e 0x2140988bce8e0b)))))) (q (q (q (q (q (w 0x1cc51a80890356 0x1e5418f816700ca 0x8e40f9824502ee 0x27fc1f0883b03ce) (w 0x296c3f489b51456 0xc945f280a9015e 0x1cb43cc89d504d6 0x2e7c32e87a30de6)) (q (w 0x2b0459c864f06ae 0x2c9c3c2862f0e9e 0x4c00688531716 0x27fc4278705002e) (w 0x1fa44da80a50e7a 0x2a405786f314b6 0x1cb4135832517ca 0x2b04317865d0f46))) (q (q (w 0x2c9c3c28357173e 0x214c59c864f1716 0x4c00680170e9e 0x5dc33b81328113) (w 0xdac0d581f3179e 0xca45658a3717a6 0x26d4515873d1076 0x2a40578a5b0fd2)) (q (w 0x2754135832517ca 0x1e8c379872d0f32 0x193c1ab8b9f0cba 0x18bc3a78ac11672) (w 0x214c5c58b270f0a 0x4ce00b8013001a 0x59e0aa8717048d 0xdac0d58bcf0dc6)))) (q (q (q (w 0x7cc0bb831f146a 0x26d4515873d1076 0x2a40578a5b0fd2 0x2754135832517ca) (w 0x1e8c379872d0f32 0x193c1ab8b9f0cba 0x18bc3a78ac11672 0x214c5c58b270f0a)) (q (w 0x175400b8013001a 0x1940ea42478112 0x2104041855f04be 0x27d40c484dd029a) (w 0xc7c19381771012 0x4cc3ae824706d2 0x1fa44da8a2b0112 0x2f9452d80a9015e))) (q (q (w 0x1cb437989d5064a 0x19743d187990e7a 0xf944ff8357173e 0x79c0c0817f07c2) (w 0x2b0459c864f03da 0x1e14135862f0e9e 0x4c0068853164e 0x2e72044cb8b002e)) (q (w 0xfca099c429085e 0x52c099817798ca 0x1d7440489f51782 0x2f4c18e8327029e) (w 0x34560836906e2 0x5da0c4c013002e 0x4cc0a641779782 0x1d745e0817707d6))))) (q (q (q (q (w 0x3400b831d0652 0x752099c1ed0026 0x119c29f882900d6 0xdac0a780f3014a) (w 0x5fc40489f50266 0x62411c8ac10302 0x2e2c59387850112 0x3400b874f10a6)) (q (w 0x49c07c41338026 0x23c04680851842 0x79c009845100ce 0x53c0aa808d8f2a) (w 0xc9c487836b0fd2 0x62411c81330262 0x2c9c3c2874f1582 0x5c009800d10a6))) (q (q (w 0x2fb44fa41278112 0x29441482570186 0x26c452d82db0fd2 0x49c39a87370e4a) (w 0x1d3c5608b390c9e 0x214c593878504d6 0x2e2c00b8013001a 0x8e4122808c824f)) (q (w 0x19743d0878d12a6 0x216c42785af0a8a 0x13c435f86d10866 0xfcc25784c30282) (w 0x1d3c5608b390c9e 0x12d400b8013001a 0x12d40b58c2102d6 0xba442b87e90c5e)))) (q (q (q (w 0x2e2c044812705d6 0x3400b874f10a6 0x48c06040898026 0x10a40418be115fe) (w 0x13340a5814908fe 0x79c009800d002e 0x301c21481468107 0xdf40e8408d88fe)) (q (w 0x20a4061806b0346 0x2240c0817f054e 0x222091c26b0cae 0x48c27941278226) (w 0x20c3f4831d11b6 0xb0413f89330dde 0x2240af800d13ea 0x1cb43cd8809099a))) (q (q (w 0x2d5c32e40838f46 0xb0431886570106 0xe6a041c12710ae 0x5c5ab8ad311f6) (w 0xb040448013001a 0x49c42b8083066e 0xfcc24786b28107 0x100460e87a70b9e)) (q (w 0x1b2c26584f309ee 0x2240f3812382e6 0x3400b80830eba 0x20e429851d0026) (w 0x4c00b800d1345 0x1b6c60e40838106 0xddc25d876302e6 0x1e144fa83371236))))))) (q (q (q (q (q (q (w 0x4c0068089164e 0x1bec3a64133802e 0x6c2b2884f094a 0x20a44cf89c7181e) (w 0x3400b87bb1242 0x51e33780890026 0x2240b981a30735 0x4cc0098017001a)) (q (w 0x1d72099c82d028e 0x79c42b81330246 0x3404180890a3a 0x2f42091c013002e) (w 0x48c41683070c8e 0x13da041c0890106 0x2ec2091c6cb0996 0xb0449441338662))) (q (q (w 0x211453c839a828f 0x148a041c0890106 0x20a0a5c525075e 0x4c00681ed03c2) (w 0x30cc1cd4083802e 0x57e0b28abe829b 0x17720b2c40109e5 0x15042d7866f0f12)) (q (w 0x114454341778b0a 0x60606a89d282ff 0xf3a0c4c4b515fd 0x1e6432e853f08a2) (w 0x195431782c3177a 0x7844a587c883c3 0xfbc06180db0f0a 0xe541f183e9072e)))) (q (q (q (w 0x62423e84bb0106 0x54c0aa807d0f2a 0xe5c1f78181102a 0x20c1cc83e307d2) (w 0x79e26585fa8313 0x62604181890eba 0x7b62a285af15a5 0x20c2fd42478586)) (q (w 0x3e4032839a860f 0x1cb456587930176 0x36c3c28c570f82 0x1f43ca847d0186) (w 0x1d7440a815302aa 0xc1c25d84cb099a 0xe5c1f781890eb6 0x20c1cc83e307d2))) (q (q (w 0xe5c23e4189829e 0x79a18fc0830732 0xbac5ea41e78106 0x7843ca435784d6) (w 0x2ef439a836f048a 0x20c1cb83950586 0x7860f3875d0312 0xbc43c980bb00f9)) (q (w 0x252c07c875b05d6 0x1e541cd806502e2 0x1cd41b5836f048a 0xf8c1f483ef177a) (w 0x30bc3c9437d8106 0x1f241be8045057e 0x30c06d878503c2 0x6241cc839708fa))))) (q (q (q (q (w 0xfa41f181e70eba 0x17ec25d808307de 0x27d423e41898106 0x79c3ae8189065e) (w 0x6260418399072e 0x36c4fa83370f09 0x8c42e841e1863e 0xe6a0f3c5390a6a)) (q (w 0x1ccc0a5431f836e 0x6240a68b6686fb 0x20c1f183ef07d2 0x25ec4cf8044829b) (w 0x1d3425d854707e7 0x7841cb86490a4e 0x129403e814d119e 0x20c1f483ef07c6))) (q (q (w 0x151c1f6860c8853 0x11e21f6c5d50a7e 0x10a41f683f30976 0xe540c284a500fa) (w 0xfbc1f48399072e 0x233c0f0808307c6 0x25ea1f9c75b029a 0x14640cc83ed008a)) (q (w 0x1bec2c1860d0c92 0x24643dd89210d0a 0x6141f983070976 0xf8c1f4839507de) (w 0x19bc32681e10106 0x534467875b0c56 0x6240898b6687db 0x20c1f183ef07d2)))) (q (q (q (w 0x79c3c743ed87da 0x6142ea853f0a8a 0x1a8c04183e9072e 0x5f21f9c14d119e) (w 0xc7c29e417d84d6 0x2b4c1bb85ad0f1e 0x5f43c2819d0eb6 0x2d9c1cc8397030a)) (q (w 0xf8c1f783e90312 0x1e8c39681e10106 0x1e6449683ed0f26 0x19341f9862f0cba) (w 0x1e120bec14d119e 0x1e4c160818597e2 0x534467817d07da 0x5360418399072e))) (q (q (w 0x1d720bec30511e9 0xe5c23c814d0996 0x23120a6c0830732 0x128417282f71472) (w 0x5cc3c84189894e 0xb9635f809a83c3 0x28ec35281891071 0x1e6c49085850cde)) (q (w 0x1e843c68799125a 0x13ec0248b8e8313 0x26e4007814c863f 0x110c3ba801907d3) (w 0x210c27c84c507db 0x8821f9c6c309e6 0x1d62214c7371242 0x29da250c5550766)))))) (q (q (q (q (q (w 0x20e2253c63705d6 0x9e40f845258c12 0x2d1c0df453583d6 0xbdc2c68220837f) (w 0x14f601884da85ef 0xdc6178815706e1 0x31922adc6d50ab5 0x1494146455f8986)) (q (w 0x1dc43b686f30f62 0x1c162c286371836 0x4fa38bc25d03a5 0x4ac552413f876a) (w 0x110c512412b83ae 0x1db61d38a6507b2 0xc6462b841d0d4d 0x7c0538039125a))) (q (q (w 0x129c5248bd50e6a 0xafc5008bcb06d6 0xca432a866f04d6 0x21ca00fc2f10c6e) (w 0x2e4a18cc9051122 0x2cc429344a78d8e 0x1b0c4ed82d30c26 0x167c07547718996)) (q (w 0x1e26067847c8f0b 0x1c1e38383b1001d 0x31f43c9827d0ff9 0x13f42c08a2d1376) (w 0x273c42e8b6d0c8a 0x108c250427d8a7e 0xd461a881e707c2 0x9f4444899b0ccd)))) (q (q (q (w 0x204a250c53f0baa 0x108624684210802 0x1e60bb8af500f1 0x1a1c0bbc92f06ed) (w 0xe241c382dd063a 0x18cc2c280790472 0x26dc33240798cde 0x2b243608c568713)) (q (w 0x1e46448885c8f1f 0x1e5622584411025 0x158e320856310b9 0x20343f4c6250d19) (w 0x36c18e832f056e 0xf94259894e8ffb 0x202658c885c87cb 0x53c0a98c2b0fd9))) (q (q (w 0x203443b832706da 0x20ee4168b1f01b6 0x1f34018817101f1 0x17c11c824503b6) (w 0x1ed439e883a9083 0x210433785850d0e 0x2b240b58c2a9077 0x158c43f885d1076)) (q (w 0x264c314842d10f2 0x30b4446483b9012 0x1e44443483b9076 0x11ea41dc83b1087) (w 0x185c3348ad109ca 0x3c2404c83b1012 0x61c097483b8172 0x217402f884103ae))))) (q (q (q (q (w 0x15041308b0b034e 0x1b5444388d70b0a 0x30b444686530cd2 0x21e42b1887f0c66) (w 0x4be4048881085a 0x4bc44589930cc1 0x10a62148370825f 0x1bea330c32f1431)) (q (w 0x2026337891b125e 0x4be097856d10b9 0x210625282f10cc1 0x2a52424c4cb1119) (w 0xf2e1e287930796 0x199430b86190a61 0x4f41e580f709ca 0x20fc44043cb825e))) (q (q (w 0x69c50c89a5008a 0xcbc5648153110e 0x199c43c86d51516 0x20341e5842d0cd2) (w 0x12ec42487ed099a 0x4f42b1887f0c66 0x210a1e5c12f10ee 0x1b641c4880d1012)) (q (w 0x12ec1e5878f10f2 0x158c43f86331092 0x25f436c88788797 0x12ec404880d0712) (w 0x221c37d87a9125a 0x21fc424866f0f22 0x27143c943898ac6 0x21dc09e8c7f0166)))) (q (q (q (w 0x4bc1e5816b0712 0x1e4c02b885c8713 0x5ac63f80f70166 0xf2e0978877027a) (w 0xf2c298c4a50fd9 0x14c41c443cb8712 0x1b6403c84a88a63 0x10b62b1887f085a)) (q (w 0x10cc3e68315186d 0x17742ed8239048a 0x26141708abb0b6a 0x24843c688391182) (w 0x204c48d87bb0f7e 0x132426684c3101a 0x18cc25d888310f6 0x12a60b585850cde))) (q (q (w 0x220403581a51499 0x10b443c84a90a82 0xf2c298816b10ba 0xe24424856310fe) (w 0x178a1c4c9451086 0x1ec43c686690a7e 0x161456484a50442 0x1fb4122896f1116)) (q (w 0x5c40b584330f9a 0x309427984ef10f2 0x221c1c4856310fe 0x10a44ac80448797) (w 0x1f343f68ac9048a 0x16143b2817102d6 0x2f8a214c56310fe 0x1adc254c4230aaa)))))))) (q (q (q (q (q (q (w 0x2b94446866d0d66 0x161431c824515e2 0x10cc29f888710fe 0x1acc25486c48a63) (w 0x12a633482d30c26 0x12a4446842d10b9 0x158c3e6853110f2 0x126c21484f70cd2)) (q (w 0x11441e58389110e 0xf2c24d842909ee 0x25bc4458389110e 0x10a606787928797) (w 0x10a21e5c7910795 0x9841c7442981b2 0x1f4c1d68881085b 0x222c416842908fe))) (q (q (w 0x221c36c88790d9a 0x21fc09783890daa 0xf2c361888d0ac6 0xe260598c7e825f) (w 0x69c15b831d1349 0x11f457184bb0c4a 0x1c3a1e5c0db08fe 0x3742fd437d86fa)) (q (w 0x21da070c7d301c2 0x164440944a98652 0x14c60a08ac314ba 0x158e21f84491025) (w 0x13cc27c84c30f29 0x15fc25988128d8b 0x1b160b686c5095a 0x13cc27c84c30ac5)))) (q (q (q (w 0x17b412885d28f1f 0x2c5c0f98c1a8f23 0x2e523cac62d0b12 0xe3c44048098a82) (w 0xe0241fc3ad076a 0x1e442fb475f8ebe 0xd843b281228f23 0x213e0aa86ae9087)) (q (w 0x20323fdc7fb08f5 0x113c5b648539236 0x216e21d8a5c90af 0x230621d887d1025) (w 0x21fa46dc40110ae 0x100446048fb94ca 0x18ac564865a9253 0x161447d885c929f))) (q (q (w 0x30e44468c050b06 0x221c440862b0852 0x10ec409848f18ca 0x10cc27384e9183a) (w 0x222c20084210936 0x108649488db10b6 0x1a82247c80713f1 0x4bc44444e99246)) (q (w 0x288c3e644218842 0x107c274485b90fe 0xf1c33444e98846 0x23ee1948bb691b7) (w 0x2a32494c0d518c9 0x25be2d789d5125a 0x266e315864d1405 0x5c418e856510b5))))) (q (q (q (q (w 0xf6407b82b7155a 0x1843838443074a 0x36c0a6862508ba 0x253c43b883d1566) (w 0xbc408b882d02a6 0x216e26583b7094a 0x35422f8ad10731 0x216c40681611256)) (q (w 0x25ba42dc3b7105a 0x266c3d488cb0ffa 0xeb442d888d147e 0x193c25282f10c56) (w 0x1b043cf47fd9102 0x2a3c61384bb111a 0x604406894f10ee 0xbc408b862b0ffa))) (q (q (w 0x266a360c881094a 0x309c47c888d008a 0x20344a7887701b6 0x175436083b50302) (w 0x1b0608b82f1094a 0x21723fec56b1911 0xec5f7485b8ad6 0xed4453885c8077)) (q (w 0x25144448b9b04fa 0x9f40ae899f8d06 0x268e34189451112 0x5024d2c3a31025) (w 0x1c1c45349b586ea 0x26d411984b1105a 0x217446e867d0942 0x222413e882d133e)))) (q (q (q (w 0x9f64d18683128a 0x19f4119893314b9 0x20b453288dd0852 0x8ce0ae885d0b2a) (w 0x12862d6896111ad 0x21e233ec0d5127d 0x16040a648dd8226 0x12c04e82b118d2)) (q (w 0x204c22e882b0c4e 0x152c29c85c91462 0x19141da896109fa 0x27633c8233110e) (w 0xac631282b10901 0x188428a83a30ff5 0x142d189bb032a 0x232c02280db0aca))) (q (q (w 0x1a0c4a28889105a 0x2b5c446458191ba 0x168e11985ad0942 0x1f32313c3ad0a45) (w 0x1e9c0a78171130e 0x15435f831d17c6 0x2204317864f15ae 0x2514444809d0b02)) (q (w 0x8cc443827d0d06 0x604406409d91ba 0x2224317884f0b03 0x232a49fc683128a) (w 0xec4264893f151e 0x222404e888d04fa 0x221c1228683128a 0x14e249fc8dd0466)))))) (q (q (q (q (q (w 0xed427e854b0462 0x282118c5cd0ba2 0x24cc49f8429062a 0x197229cc3b10876) (w 0xf444e484771126 0x204c58483a30f7a 0x12ec26684c3101a 0xc542288aff02e2)) (q (w 0x221c46e827d0f9a 0x2974317888d0c9a 0x27411889611102 0x1a0c4a288890466) (w 0x17360b08a86862b 0x36c1ec855f1349 0x114465856500d6 0x9f42e6880d109e))) (q (q (w 0x2224317809d111a 0x91452e8683128a 0x23741198887062a 0x25bc55984a8927f) (w 0xeb4383845d0986 0x130c54744a9905a 0x197425488131196 0x17843c3878b1392)) (q (w 0x91449f84330886 0x8c44b08881062a 0x237413e862f0a72 0x19342d18233110e) (w 0x2514444809d111a 0x1641e8409d8d06 0x8ce49288fa80b3 0x2a3c43b88cb0652)))) (q (q (q (w 0x30c3268725125a 0x1a0c4a2888908fe 0x197406d88ca862b 0x9f423f83150f32) (w 0x2224326809d168a 0xc5625d8683128a 0x1f342c182450bb9 0x110c2588aff0822)) (q (w 0x117401580330e0e 0x20f406d82d91686 0x197446580451566 0x20fc4ea87870f32) (w 0x9f441684bb062a 0x193404e8b4510fe 0xc5634189451112 0x232c0228c5f1019))) (q (q (w 0x1e643df865d1612 0x20fc44089d50ef2 0x2d1443f827d076a 0x2514444864d013a) (w 0x2202254c3150d06 0x11406d88f90796 0x1a8c2ea809d10fe 0x1aac19785808797)) (q (w 0xf2c32e8799125a 0x2d1413e864d0952 0x25144448315013a 0xf40d643cb8d06) (w 0x19744a186aa8953 0xf2c43b88cb0652 0x2745a2827d062a 0x1a0c4a288890c9a))))) (q (q (q (q (w 0x14ec2ac885c862b 0x16b45a783cb834e 0xca418a88d7076a 0x1934465865d10ee) (w 0x2745a285d504fa 0x14e634189451112 0x175418a8bd911ad 0xa8a29cc5390976)) (q (w 0x1cb429c80c30796 0x232c194865d0f46 0x2745a2827d10ee 0x235c1da85ad0c9a) (w 0x251444485d5062a 0x235c5fd83cb8d06 0x36c2ea86a3062a 0x1afc36243158796))) (q (q (w 0x54c0aa87ed0f9a 0x7545d283d48797 0xdbc11c885d0ab2 0x1cb415181a70796) (w 0xc9c32e85f90f46 0x232c40680610ca2 0x267421480d910ee 0x9f41da80db01aa)) (q (w 0x2514444809d168a 0x30c18a888d0d06 0x9bc138898e8a73 0x8f415182a70356) (w 0x1e8c1b7872d0482 0xc9c32e83cb0bf2 0x21dc465880d003a 0x21ec06d80d50852)))) (q (q (q (w 0x2745a2827d1106 0x193c0618315111a 0x251444485391102 0x132c3a543cb8d06) (w 0x168e0308ae88a73 0x4822fcc2b71195 0x24cc5888a5d046a 0x20b456b80550d7e)) (q (w 0xf2c18a888d0cf2 0x1d4208412191ba 0x29742774075874a 0x4844438375089e) (w 0xf2e26683b1062b 0x15ac4f8872b062d 0xb742fe80450bf2 0x44c34e89c310f2))) (q (w 0x13e4383814f0b36 0xdd44da844f14ba 0x2745a2827d105a 0x20341d88121110e) (w 0x251444484770796 0xec418a88490d06 0x797 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,9408663730893022838934),(3,421969742433694077536582321153529541083140),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,314474552821352054828417941533),(17,108203399286036679835312166),(18,792726454291046533),(20,13221675141),(22,604186074244249544311061151885),(23,68916446450874420485562504),(26,67),(29,59489240650537402473407177567846678535),(32,96718677547953527160299549),(33,945894393560867997995703713830),(34,1376313),(35,108205022599515166275854406),(36,108203214755541699262930991),(40,747680011046158471),(41,5111761501465224958596606862622853),(42,17114833086),(44,114362498449543),(45,127004935749767),(52,626459623562386836869090541713),(56,139100369002653),(58,8707854109071897763973),(59,108207678930658481849278534),(60,633883636688441236072824627301),(61,389300641935232441916208542080267184160785),(62,981897982155915292),(63,62870599741582824055120008),(65,163),(68,1573027),(70,67101286662872519467466886),(72,2150098843603384418180325745795078),(73,126033542186047456325828627),(75,9445732885816805957789),(76,307041169708493860410606764060),(77,140754468716763),(78,139103590318132),(79,17114800309),(80,1031438677165801605),(81,13208413748962578186278),(88,93091568025198314593337373),(112,1040453570586206340),(117,9445818463007429730480),(131,15348236069760230293560),(133,122060555944081),(134,614073270296354544392610226198),(135,122059549311133),(136,1031424932129874068),(137,2072769),(138,1004404982089474194),(143,21103948891881104918316399135075590173),(144,139100301434932),(145,140201692766368),(146,995408780232728640),(147,2072739),(148,92368775749764),(149,70126183985778387175374984),(151,16711581748),(153,14093884494345341984823),(155,10804772892),(158,824257697989820468),(159,16175128772),(160,17181941979),(163,93696215663658443332821014),(165,886463599936557923641494093902),(166,80273342496881),(174,139104396026032),(175,140751448580255),(178,1153043564424962208),(179,980482363435267818592701521951),(183,1085473625350619293),(186,13208413752811003355174),(187,14056991010046415265854),(188,16980582631),(189,13208949690512576405571),(190,8449478081104519176354),(191,120957017776273),(192,1622175),(193,12282257558),(194,7748524303957573533750),(196,513166913346809106055698241195081309110301),(198,1315079681447600132),(199,1315106069726666756),(206,16980123831),(208,810742502202318980),(209,11342708886),(210,1040456870329131143),(214,32038674285319895036256262),(215,32040297616812779986280454),(217,1121523314164293758),(221,1121523866068074631),(223,70126220951332925597876375),(224,76473819180408546650243222),(225,1035927981531652230),(227,8560329705973257527431),(228,279808000370424893023302664236),(229,9187523492683900518536),(231,14020097521899197530172),(238,1769972931565568044),(240,140202632511681),(241,1071983719806976166),(242,314474553079777614694311190581),(243,76775645027646455489872070),(244,9445872506202152812694),(245,869295345343234198),(246,38388007003780587916345400),(247,100617462005910),(248,102266259734690),(254,76775681921134051743604901),(256,9445602261084029599901),(258,15237542093418975084594),(259,1022575349041176426090307477557),(266,886458763716739079472035536943),(269,93696104703966975552249871),(270,13577312602188096593959),(271,15235530950),(272,1711436585126035516),(273,128452426897000134244352014),(274,1035927981732978822),(280,1144046262788333774),(281,63476924660179302297729896441815949334),(283,5172633491494854327299237135769750),(285,11806208971939372064785),(291,314474553374970576210902892599),(292,3434484921033274554085603151252732843571429382),(293,1153054011731345577),(295,12148015237),(297,539070414023246902871064082673905451778080),(299,92919269867668),(304,108505778346419773397311553),(305,14093884494344268242975),(306,279807395833728110513388732462),(318,139100301369396),(322,11363464596172608667668),(327,11342700694),(329,103366241058964),(330,1139536611954204834),(334,37782916805584028181168148),(337,11437260579666835849238),(341,8855148793948214386743),(343,876598),(344,999907981209788583),(350,855784546461073567),(357,130870721258093759498174490),(360,9445881521097921798327),(361,17114800372),(363,13245334269153927553118),(364,11342626964),(365,11363739317949035880468),(370,140204712902875),(374,633902378027445676620377243712),(379,14020088508101261893661),(380,1148522919883980959),(381,12282224788),(382,633902378470167539337812926622),(383,127008962437289),(384,1139543212446818480),(386,7121294493398921978018),(387,122055589675140),(388,1148524020133806237),(389,628928854844129150634042835094),(391,309520072839492420532810653728),(394,1139532765341319220),(395,7084410015749225414812),(396,138555176222832),(399,59489443474633438990124932787111059488),(400,96718677547955176494858271),(401,14905541226988472623148),(402,93695551342177711003418671),(413,869299743725289634),(414,9408924972108614082722),(416,106115154460831),(418,14094442958292463329342),(419,14899888263),(420,76775792421428668772040852),(421,1148522920622260386),(422,314471831225602389870454898708),(424,628948804444726307817910976710),(425,14020088505352482988085),(427,2535593373953062369972965936988182),(428,140754199838820),(430,12282232968),(431,1720527),(434,9335178535359261147297),(440,96718677547953526690521105),(442,1157564204535644212),(443,14093884498193834369086),(445,1157564204669861942),(446,487303957775049238314561796904098508161068),(450,140753662976160),(452,10537320595),(453,96716463925153882997776413),(454,1040432131183288470),(455,13208440776058035019846),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,92368775725188),(469,819740897712709653),(471,179225630400551),(476,16175128711),(478,14899863687),(480,17181671631),(482,12282044551),(485,139101577052212),(486,38388006967726499579748405),(489,70126110189806989656260740),(495,15053020595190753755202),(497,923326993851793540),(498,61963351925008394980835461),(499,277331515939669825596911108140),(500,8855419053362740609158),(502,131956026777806),(503,986377388634980484),(504,633901471333153050184327495884),(505,1148554810285064352),(507,14899789983),(508,933444573054567718107344601165),(516,1035913683047718933),(518,9335178535360469500124),(519,127005875314835),(522,108203214755541699263078479),(524,13577312604388730724400),(528,121510062096436),(532,98966181019700),(534,38388006967746293205090369),(547,1139536613564719249),(550,72845344589573134576918664),(553,14093884494345342033979),(560,9408969986663605567636),(563,4464580473187998277652),(570,8486452642841458180230),(581,126035018123768025208995866),(583,999898084061446279),(584,1148545463832297679),(585,139100368904339),(586,10804756496),(587,9445881521099398504670),(588,114362498449541),(592,8855468578659822854196),(595,9408924972660920287408),(596,32039153918684608174850087),(599,139102919057565),(603,21103847425351937794003856275733217300),(616,77380107883403426246033438),(621,92919471177861),(628,1153061707239268559),(634,1818759),(639,15436906723),(644,105015844151461),(646,2109620692288900960889202582781972),(647,307042076661112988414421516332),(648,9003056068993060839629),(649,9003096601389706879145),(650,1062977070777794724),(653,14899790003),(658,14020088508101865996339),(659,16443490502),(660,140753663410321),(661,115759001155155279460483110),(662,1157563659410440304),(664,9445872508948247216180),(666,7121267466852751392918),(668,1148557009308401870),(670,92919806820485),(676,140754200355045),(679,16712081639),(685,16712081637),(687,1794198),(689,1085487370990944308),(692,113643491687329515422146616),(696,77380144655277889642840224),(699,12282306720),(701,1139514621721690274),(702,9408663734191759048854),(703,140751381201041),(704,108863731171358),(711,114861087508177387602190381),(712,1153054010523623584),(713,307042076882518952194490089516),(715,132506520756388),(718,77380587593326032837787810),(721,116009349562505),(722,16443564182),(723,127557241856162),(724,1135039063399170220),(725,1135037413527748780),(728,108313439338637),(729,108203030288100962167349295),(734,13503521126143398363182),(739,77380144848943670346776751),(741,77077581330114941900103842),(742,14765654175),(743,1080995317645164718),(744,1144046262788145326),(745,1144045712428351662),(756,1711436585663037531),(757,1693419988264484920),(759,519993996839704181783383421277150257299574),(765,999888187517091972),(766,2576165636215955190226369040875551),(767,1720444882952634419),(773,1153060606586618016),(774,1026940575633997924),(776,127243944051482240049889330),(781,77078356138428975835160738),(787,108206203191135883687157858),(797,14020088513050138124341),(799,21104030014080092151882122247295901716),(805,127557309087913),(813,299616552193046385068060434461),(815,2352920464969264934159934936055837),(816,2576175539735826751410799204630559),(817,1121530463204475006),(821,16980582569),(824,14020088509751603486811),(829,115457101795695841719476255),(830,12953313416),(837,8855360501617366343785),(838,1720479),(840,9445872506202152755387),(841,9408979020800895238303),(846,1153060608667254972),(848,140201827098822),(850,933445177517486532621052477519),(852,17114480838),(853,1720444884026638398),(854,314470018906806646048475709472),(855,2576165636215955190224169480749087),(864,445696197539220885899965792285),(871,136902151045244),(875,11843381719552337100862),(879,9408924967160811716770),(880,4259615217133407037068699517697311712884391967),(881,1787965337157812228),(882,1153027620096827559),(883,1751958533056086060),(884,1823994134176776196),(885,3318039),(886,16980336794),(887,1878069767848763421),(888,1032479775975929095683020595220),(889,3547445),(890,124826092412252981700476978),(891,1085473625552068770),(892,1135026966690889852),(893,14020088513050473963612),(894,111225861422538290530746416),(895,3547421),(896,3547423),(898,309519165776233357734404456468),(899,119860459266210),(900,9445872508952140120269),(901,126035017979635242799349786),(902,14499618272979467206722),(903,1783483730447679532),(904,14905446628856040955950),(905,1842030525603495980),(906,1876103),(907,8892375584755768672420),(909,9445818464106941358256),(910,1044962122310688903),(911,940942028867007175288410374204),(912,129359674799147903906914324),(913,29233467219286267020100236437038176639956897906694),(914,3383607),(916,1139543212446761136),(917,16980517021),(918,3547447),(919,2271899778577775274351287710793772),(920,1044960471164297352),(921,3252551),(926,3547457),(927,3252569),(929,3318087),(930,633901773896676362166604251298),(931,8486529173794392449040),(932,14610298737421724516418),(934,1026900988382969956),(935,864771401797632064),(937,3416405),(938,3449173),(939,3514709),(940,1044960471835836614),(941,1134987379439861884),(942,1143994578694602878),(943,633898145016045481903590367394),(945,1080944183911415920),(946,98966851551284),(948,3416421),(949,3449189),(950,76171182117838037565112453),(951,140204713058511),(952,140204444557495),(953,3121511),(954,14631444615),(955,3449191),(957,14056963984600561680440),(958,2150158270771006118243477641109550),(959,1148550411634589864),(960,42540184495342543738152331938033320096),(962,9445818460806594298029),(964,14094483603),(966,3481969),(967,9445818454207846678580),(968,5192925804921273141655915116216513),(969,810728206269186100),(970,911231467998003576728762228781),(971,891813342875926660),(974,3121529),(975,14093884498193834369118),(978,2454463750953809455401036138545184),(979,17181565088),(981,3874227456033841689454990374207508),(982,1134992872366907445),(985,140204713033950),(987,9224471041622993944754),(988,1040424433796546693),(995,8560329682331811217570),(996,1117012568181407864),(1001,1040453570586132612),(1002,132506520191109),(1003,119860593524904),(1005,77078245444448234050519202),(1011,139648111247486),(1012,1466527),(1017,5152326320672602221548027887534216),(1018,887309742778802308),(1021,9408785345675885985844),(1022,132505111396521),(1027,98966516703367),(1028,107598678099293235598630980),(1033,981897982156111924),(1034,711649014467035166),(1037,4464580473187998277661),(1038,981897982156128310),(1043,881448370989392170525762625604),(1045,140202431004822),(1047,99516540919941),(1048,37781330191917463363649565),(1049,12148015251),(1051,126035018231857714196570165),(1052,14020088513050473963580),(1053,720662262109503621),(1054,14899667091),(1055,108206203470368407036928052),(1056,314474553190286936850955493405),(1057,1148532267142250548),(1059,756690507694350397),(1061,1035947774888738918),(1062,16174842025),(1063,2576165636215955190224169480740881),(1064,14899331207),(1065,945840597505656341506472468532),(1066,14130750960895399886904),(1067,8486443625192681709620),(1068,314474553374930038865783070751),(1069,132506788986932),(1074,76775644847480476873769104),(1078,1153060607458869407),(1086,1892571),(1090,106113676853276),(1096,16712081577),(1097,10738647097),(1101,11342684308),(1107,16174858409),(1111,134152566628500),(1116,3166850113202627106908418604445470220431294481),(1117,2454463750953809455402135918673952),(1119,314470321470415540720478142508),(1120,1040446426579370036),(1121,132502493733004),(1122,262470492037476332793191841836),(1123,132504440086664),(1124,1148549861341757552),(1125,819754096348635193),(1127,1116972980930379896),(1128,1153054011597127849),(1129,633902378470167539338148495518),(1130,1148557008100360352),(1131,8855473082259450224692),(1133,140754200174791),(1140,10805051420),(1146,1031427681043259561),(1149,14093884496544365289527),(1150,1040435979809603753),(1152,115457101795695841719599151),(1159,96716463916146683877253149),(1160,92369446150165),(1161,8855473083358559150134),(1162,104465887043734),(1163,4103756365509630146113385443087270155504730157),(1164,14093884498194169839678),(1165,14093884498192558907423),(1166,14093884496544566927454),(1167,2353039321721917269672125079879748),(1168,3416445),(1169,1153061708313116883),(1171,141303418421312),(1172,14899962015),(1173,17114480799),(1174,3383679),(1175,3137917),(1176,38388006990259340922232861),(1177,1695894),(1178,2535603292889062664220725840937040),(1179,134702322122872),(1180,141303955292224),(1181,1080990362929848399),(1182,10671538312),(1184,108203214782563847118823494),(1186,136901278269492),(1187,3121473),(1188,32040039506528530462162974),(1189,2072825),(1190,140753663410396),(1191,3651220003732954158389372244975645),(1192,3121461),(1193,111225640025578959729721392),(1194,82472499413022),(1195,1116979029250982008),(1196,17181909161),(1197,128105990357056),(1198,8486529194685113376822),(1199,8560329705973257527465),(1200,15973802213),(1201,1017919075747627062),(1202,127558852821158),(1203,125906363785349),(1204,93391917921215851992055840),(1205,15503868087),(1206,14093884498194169970782),(1207,1022576860198437436877838008382),(1208,14094164118),(1209,14093884498194169970750),(1210,77380661434362020106969276),(1211,14899396743),(1212,17114062983),(1213,38388007003775639510040632),(1214,14093884496543291547703),(1215,17113989255),(1216,3137857),(1217,12544330956260445290516),(1218,111225861386506744799698991),(1219,20106967047816328580607980009158869009),(1220,2629943),(1221,2040049),(1222,8523220013705227059332),(1224,3023207),(1225,136905640345652),(1226,16712106153),(1227,1139543212245614780),(1228,16711983273),(1229,38388007003775639375806520),(1230,1892499),(1232,109412279795844),(1235,104465886789779),(1236,1153060609606459549),(1237,112713230516357),(1238,127557107761288),(1239,76775792380895171339010196),(1240,3416373),(1241,9445872508950931939516),(1244,1080983771162443888),(1246,855784546259771542),(1247,14130498728525914570784),(1248,102770058424580225307541533),(1249,1153060608667254963),(1250,12282232967),(1251,15570641059),(1252,3449209),(1253,139653412757623),(1254,1117014217448464504),(1255,8855464075059792781364),(1256,17114554566),(1258,3383655),(1259,77380587593335931865440464),(1260,116010759012502),(1262,116011094679716),(1263,9445872513900344877244),(1264,1153060607727632589),(1265,96718234826099057001693229),(1266,140752388325533),(1267,8855464076159304409142),(1268,1144045712428294318),(1269,77380144857964063808397509),(1270,1139543211641143441),(1271,8080394567646404829328),(1273,96718677547956825762471984),(1274,10134519838),(1275,130870389230212331186946065),(1276,122056529313927),(1277,16980582632),(1278,1085473624411127944),(1280,314456417236916848212670988320),(1282,11400650854583918886972),(1283,14020088508101866258492),(1284,886403456061535570322036416582),(1285,10738647185),(1286,10738720903),(1287,139100368961693),(1288,21104030021515892747557267085877198886),(1289,14161526967),(1290,63145550647122476797166260155119796292),(1291,96718234826099057001496593),(1292,2576175539735826751411898984890400),(1293,87971467427973),(1294,2535603292888287675761057946026020),(1295,2271904730338006202848682145497134),(1296,1153061709319880926),(1297,2535581005434108737882547497992209),(1299,309519165997544756919495245870),(1300,864795044384989340),(1301,93091568025198314727579684),(1302,1044962122310951047),(1303,140752253083681),(1305,93696104730989123407880230),(1306,93696104744503220824875046),(1307,11437553318590417379366),(1309,14020097521899533074524),(1310,9335151503865624019122),(1311,14020097521899197399100),(1312,111225344864161882049978405),(1313,121509860581523),(1314,8855464076159572877366),(1315,93996380822013768234164253),(1316,2352920464969264934159934936055828),(1317,9445818464106941382829),(1319,1148555905367113890),(1320,2535603292888877994092713793224736),(1321,999920077515251869),(1322,999913480244158621),(1323,3137895),(1324,1098981675453816996),(1325,11363487114170745634845),(1327,7708078258235267946310986071711794),(1328,160950945523586523114898718742),(1329,1098977826827509908),(1331,16711999681),(1332,87971467501701),(1333,134702926586006),(1334,14093639703),(1335,96718677764131257546375213),(1336,6247435289318091103689826774720532),(1337,1117012568382750840),(1338,93696104744499372399837215),(1341,1310855),(1342,14020088513050473570349),(1343,11342708884),(1344,7084252354570109820981),(1345,16712007861),(1346,136905574195432),(1347,120960239009951),(1348,1144019871287582878),(1351,14899790007),(1352,3121509),(1353,1794246),(1354,13289054355),(1355,140204511338679),(1356,4828269243116819972885765104556769432370823174),(1357,2576165636215955190224169480740893),(1358,2535581006341135292622127065735221),(1359,114855037223830736656498795),(1360,77380550614268394799202460),(1361,7342628397935618048132),(1362,70126183859670450447646854),(1363,16712106215),(1364,1080990369707925609),(1365,1035943375298511016),(1366,69521019978091384634785926),(1367,11208491143),(1368,126035128795205474451865645),(1369,14899888311),(1370,1098977826827403397),(1371,9445872513899338244253),(1372,37782916652441848634556445),(1373,309517049787010571166598676524),(1374,140754468577440),(1375,140751448309919),(1377,140753663287456),(1378,140752186507421),(1379,10738704517),(1380,810733703222796349),(1381,11437553318590417379350),(1382,1080989266169765993),(1383,12282380454),(1384,10738647173),(1385,38388007003778938716012600),(1386,16711999717),(1387,17114833134),(1388,1040421133919240324),(1389,140754200354985),(1390,103366240837765),(1391,105014636109975),(1392,1148538865957093530),(1393,13289054374),(1395,17614360195764928077432756408097587204),(1397,1139547059999326328),(1398,1067447680156934276),(1399,14698463382),(1401,17114382486),(1403,9445881516150992003248),(1404,9371810785588952809630),(1405,14020088513050674954269),(1406,9298023808193663434908),(1407,14899970193),(1408,131403921899695),(1409,2040037),(1410,100617462079638),(1411,2576145825245948775514051426123793),(1412,115457101755155197461012511),(1413,108203214782563847118823462),(1414,9445872497954875834528),(1415,1044962121102721159),(1416,17114480790),(1417,17181909173),(1418,100615380787239),(1419,111225861422538290866479152),(1420,136905574113449),(1421,633894820470041541673359917224),(1422,96718751334932020552007711),(1423,15503474847),(1424,886432169045875596095984033830),(1425,77380661366775035649687714),(1426,14094557334),(1428,14631444613),(1429,1135011022027219100),(1430,10738622600),(1431,1076464776828543126),(1433,9297978754048064987190),(1434,77380661380303427791585442),(1435,9298194926832661831741),(1437,767600205018230451037509443606),(1438,92369781784606),(1439,14093884496544566927422),(1440,14093884496545103724606),(1441,63777589254200074196631684),(1442,125356406153333),(1444,14094388902452215595070),(1445,93698355485970993707933718),(1446,1098981675319574661),(1448,124826276857169123925016614),(1449,16845947030),(1450,99516473909395),(1452,9150454354801875927070),(1453,1035953269896061033),(1454,1080994217999442092),(1455,140753663172777),(1456,1144014372185055295),(1457,9371981942711529709673),(1458,17114480847),(1459,981897982156210240),(1460,13208765042928458195045),(1461,8486358058452854882472),(1462,8855473082259047522356),(1463,14020097521899197136925),(1464,1302663),(1465,107599010140684363347304516),(1466,1085495613099917444),(1467,1711506404651393084),(1468,14020097521898996146236),(1469,1711436585663029340),(1470,113812742332566),(1471,14020088509750529458235),(1472,14093884496544902029359),(1473,60150036978055297937506438),(1474,1148557009375445182),(1475,1139542110049312935),(1478,14020088509750529499195),(1480,2454463750953957205016554089513016),(1481,77380661380308928101482672),(1483,76473561133181838802059428),(1484,14093884495993535733819),(1485,8486529193585601749044),(1488,307042076661112990063823175724),(1489,122058072965270),(1490,108312969494662),(1491,1044931882184417413),(1492,14093884491596093440062),(1493,10067107911),(1494,14899634326),(1495,1787957642321502212),(1496,14093884494345342009403),(1497,11363487114170879877149),(1498,269899643983874462139260510214),(1500,11437661439067005837365),(1501,314474552710676099483480530992),(1503,96720596288596104649867319),(1505,10738532487),(1506,860289795288826018),(1507,127558852673672),(1508,132506654998664),(1509,2576175539735826751410799204818976),(1510,2150170653798176453410861072367660),(1511,51509978324425546574289835774454177798),(1513,96718751587136349269319728),(1514,2393485284176568275008928950255638),(1515,1044949476517675141),(1516,15503966358),(1517,1044960471164190852),(1518,93091568025199964062130196),(1519,127557309087877),(1521,1080995317645164735),(1524,314471832996512338944708681748),(1525,76473450466216649279479970),(1529,1049454174180622504),(1530,756683909819277361),(1531,1794183),(1532,16712081601),(1534,10738630791),(1535,1080990365681393769),(1536,140752388219040),(1537,1076480171736342663),(1540,66194592298161547586437254),(1541,1044934630695026821),(1542,92369514045574),(1544,100617260703879),(1545,864796144030818462),(1546,122058542866591),(1547,1153054011597586608),(1549,107598678099293235598630948),(1550,140753663410336),(1551,9445881521099398504667),(1552,14765645984),(1553,3088695),(1555,17114382519),(1556,1286277),(1557,92919471251589),(1559,16711590057),(1560,17114800297),(1561,16711688361),(1562,13872496543862660833336),(1564,77380661420845722727334094),(1565,1085495067438268552),(1568,139104395968732),(1569,1153061708312993982),(1570,93091900089111838659616788),(1571,36574359983910066288353336),(1572,122060555919505),(1573,21103948896836493291803338118088876061),(1574,8486529200182671515712),(1575,114362497933417),(1576,10738647061),(1577,65894242622850079749456006),(1578,108207678930658481849253958),(1579,14093884498192558989367),(1580,762606125446892033885715275796),(1581,1581191),(1582,8855473088856117289024),(1584,8855464081656862548032),(1585,115457101795695841048535087),(1586,14899962006),(1587,911162256773433678778197352493),(1589,12147966099),(1591,140754602918096),(1592,132506722009224),(1594,77380144857966262831538351),(1595,1695879),(1596,16175112325),(1597,1080995317645107374),(1601,96718751334932021088878623),(1602,140752388227217),(1604,127557309071529),(1605,14094136722315438710894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20342fe88a70089 0x1a7443c84cd05ba 0x166c08984b1062a 0x2745a2827d07c2) (w 0xdd4298814f0796 0x25144448121110e 0x216c3ac427d8d06 0x113c1e5809d04fa)) (q (w 0xc5204ec121110e 0x223413ec76f0996 0x2760908887013a 0x13ca090c0571785) (w 0x1d9218ac4f70842 0x11f2090c12106c2 0x37c15c4375877e 0x253c3f643cb84f6))) (q (q (w 0x1a7636583148bf3 0x132440946c58996 0x2c54021474b8986 0x18ac0e740439752) (w 0x1de633f8c38839f 0x1adc3a282351441 0x248438f47458cf2 0x8d42e8471f8ed2)) (q (w 0x2c05c83e48ba3 0x295c1c7400b82d6 0xec12443e59612 0x2754344868f0c0a) (w 0x29c39686f31242 0x119c3d1879b0f32 0x194431585450cba 0x1a3e17a82c104d6)))) (q (q (q (w 0x212616681ff1789 0xaf2016c02d0821 0x11fc31283ad008e 0x14da023c0e308f6) (w 0x5343b145378ba2 0x71e1df81c68ba3 0x2e5a3b1c45d1479 0x19240cf800f0752)) (q (w 0x298c2be83488753 0xe4c103434984e6 0x1e0c38681dd0722 0x17641fe81f70b7a) (w 0x2ddc20e8487042e 0xda432e8a3f0c76 0x1e6c3da8b410d4e 0x26c4379892d0e6e))) (q (q (w 0x18ac341864d0e32 0x81e17582c50cde 0x175c20e8487143d 0xda45a086a7042e) (w 0x24b43d1873d0c9a 0xff43418b770f32 0xbac51f866f0c76 0x85e3cd89210c56)) (q (w 0x7641c8c2790a11 0x1f1c035838d0576 0x15441ea438d8ab2 0xe4e1cb83950ba2) (w 0xe3220ec44507b1 0x308c151438d836e 0x194431583370cba 0x125c1138a4e8a13))))) (q (q (q (q (w 0x117c3c94227894e 0xda40fb8686892f 0x1314172457d85de 0x135e26b892885cb) (w 0xa522dec33f1379 0x1b6c5af42958106 0x1a1e0b981228baf 0x5fa168c67f05a1)) (q (w 0x117c3c4416382c6 0x4ce32a813282ff 0x17a2274c4d909d1 0xf340f245e98c6a) (w 0xf362b9859283cb 0x26ba2c9c4431181 0x157430d4783915e 0x1e26329896e8c37))) (q (q (w 0xc2a1a4c8af0691 0x195c01d41838306 0x85e16282168077 0x622185c0630ed9) (w 0x54445c41898a8e 0x94e5bd82528edb 0x9223e3c035179d 0x8a404242498c6e)) (q (w 0xf62042c08f0116 0x150c40b408b8746 0x150c47142299032 0x151447748af91de) (w 0x15cc54f48b9920a 0x237609b84f09183 0x23e6363867f183d 0x305a1a5c34b1669)))) (q (q (q (w 0xfc2492c59904aa 0xcf425343f193d6 0x10c621f8430867b 0xfa204bc6cb012d) (w 0x73a081c1030202 0x77c57e41f583ea 0xe5c1cc8184894f 0x1afc2938744830b)) (q (w 0x19bc37d49298996 0x13f42a589648df7 0x235626588d4927f 0x160c4968b490be1) (w 0x22ec52887350a7e 0x250e315866f06d6 0x5962668165157d 0x42a225c44b1095))) (q (q (w 0x42e0b684b50986 0x224a220c4410895 0x2724042865d01b2 0x10e42f1878b00ce) (w 0x231413287510482 0x19d42db893b0e1a 0x22f45cc8b410d56 0xcbc475808711ce)) (q (w 0x2164e588f11032 0xb1403480bb1101 0x1ef44e4865d008a 0x111c46c8aa9010a) (w 0x1b34476862f1396 0xfd403986d31156 0x12ec26484cd1096 0x42c22084f109f2)))))) (q (q (q (q (q (w 0x12d442289ed11aa 0x5ac305406982da 0x21622184ee80e7 0xcbc64189811681) (w 0x22ac44082c502aa 0x1cc16e830d0626 0x21425d84cd1032 0x12d4336867911e2)) (q (w 0x252c47680690fb2 0x2aa45f58b5a810f 0x55419788bb0a7e 0xc3418188ab058a) (w 0x23c44e5807305ba 0x211426684cb1032 0x2d1444080690fb2 0x26a44a588ed156e))) (q (q (w 0x1ce25a89e5010e 0x50403983c11095 0x30c12b4073896a 0xfbc44081470172) (w 0x1cd438a82950e4a 0x1abc1b78aa917fe 0x2acc44b862f0586 0x252c47689cb108a)) (q (w 0xcbc36888eb048a 0x22ac0aa86bf11e2 0x41403487d90da6 0x23b2043c45d0dda) (w 0x212a082c94b0c5e 0x5ac278843b010e 0x212a043c073096a 0x56c25784f10876)))) (q (q (q (w 0x21e25a80871032 0x21c26484c31095 0xb140388880810f 0x1c64a588ed008a) (w 0x2aa45ff83a31911 0x55403886af0a7e 0x23b427084cd1032 0x1afc47881051296)) (q (w 0x22ac36888eb048a 0x1a43ec80730da6 0x5ac0874069810e 0x1a6034808700e3) (w 0x188c13c851303e1 0x1acc29788ee80e7 0xa9c26585270cae 0x184c06a8823064e))) (q (q (w 0x243436182d30cd2 0xafc13580c31596 0x4164c98664810f 0x2a4a085c5671509) (w 0x100427486f911b6 0x132c36184f309ee 0xd9c122831882db 0xc9c52d89b10e6e)) (q (w 0x208c3f082bf0f5a 0x5840b88803116a 0x5b40a7816b02e6 0x1dc4334416d84d6) (w 0x1b0c082816d1142 0x13cc20084f682db 0x1eb415f865e84af 0x5cc0b588b51006))))) (q (q (q (q (w 0x200a132c26b029e 0x264c05280ad1136 0x61c286427990e6 0x147414f826b0256) (w 0x1ac45082bf09f6 0x22d44c9861701b6 0x19a429685411866 0xa5632088e30ada)) (q (w 0x1ac53f84ed07b1 0x15b43348295073a 0x2a9214ac87304f2 0x1343ad803101b6) (w 0x190407480950e62 0xa5428e88730ada 0x1b0c36a8536812b 0x3a64ac81b711fa))) (q (q (w 0x1d6a14ac93915b5 0x30ac03581a5165a 0x9944d882890f5a 0xafc04383290e4e) (w 0x196449b862904d6 0x243414a86411326 0x21e2b686690d86 0x22844af83b301d1)) (q (w 0x15b430c8615010e 0x21cc13c809511de 0x14b204ac5a5010f 0x23bc334893907ca) (w 0xeb425d8823012a 0x11f423d8971121a 0x1904471861702da 0x199c04388730ada)))) (q (q (q (w 0x2922043c8730ada 0x1eb204ac26b057e 0x18841ba40e982d6 0x18441d416d8376) (w 0x6ee0878706834b 0x7440ff856b04cd 0x65c14984a71816 0xa8a132c361017a)) (q (w 0xa4c0d382dd148e 0x200c05e819704ca 0x22d445083270586 0x5c406180db10e6) (w 0x5ac0b981611046 0x76a132c0bd01f2 0x2cac37242798336 0xa8e3648b92852b))) (q (q (w 0xc0e1d18445079d 0xc3606c80cf0eb5 0x9cc05e80b51545 0xd9e0a787a48633) (w 0x22d419782c3130d 0x5c40b9890d0fc2 0x1440a2882312fe 0x1cc42b581c5120a)) (q (w 0x53c035862f0332 0x2284328847f0346 0x2d43ad83b70f2e 0x11f2028c0bd061a) (w 0x1d6c1db805113ba 0x51605e80b5061a 0xb6414981970619 0x9941864145828a))))))) (q (q (q (q (q (q (w 0x22d20e2c06b05b2 0x200c31781730cb6 0x1e5c45081a30176 0xc3405a875b076e) (w 0x24240a282dd017a 0x5844114145985e 0x30bc48488b9028a 0x231c05e830d0346)) (q (w 0x1d6c1db806b00b6 0x1cc202dc0bd016a 0x16c0cc80510a7e 0x2f405a875b076e) (w 0x714617890900d6 0x2c42028cc2f1212 0x21ca02dc0cf08be 0x114c1be405180a2))) (q (q (w 0x150c27d8b90828b 0x134c18a41c58c5a 0x292c113426582c2 0x16fc47c86b90ac6) (w 0x1fea113c6c7105a 0xedc02d84290732 0x21743fe88a70746 0x89c42b8b9b18f2)) (q (w 0x4bc444882d0a7e 0x2fdc1de8812844f 0x21e43b2869c85b3 0xdc61228370861b) (w 0x2b1c596804d0ba1 0x2c045b5404d81ee 0xece2528bca86fb 0xf961d3806307b1)))) (q (q (q (w 0x2e0a21cc06317ad 0x11fc220c3b700ce 0x64e0c987b8888b 0x2a3a039c61900e5) (w 0x112e1dd84478992 0x133448c832f1019 0x4bc444864d0976 0x144e0598792895f)) (q (w 0x1e4c02f802501e9 0x2c7c5718183077e 0x6dc207882d01b6 0x64c4c6402590ba) (w 0x944168005036e 0x172c0c9813c800b 0x9441680050ab2 0x222a002c85d036e))) (q (q (w 0xa44264025813a 0x20f4416885d1686 0x920c1c0db08f6 0x64e265888d095e) (w 0x31e40fe884d0341 0x6862ae85970746 0x13941d6807707e1 0x224c453856b0ffa)) (q (w 0x21fc5cd897b008a 0x1ddc04e888b0342 0xcbc06d81930f7a 0x130c3a5888d0ac6) (w 0x193c0c184bb0996 0x4bc44480051102 0x5ac2af81ba80ef 0x1fb426580db184e))))) (q (q (q (q (w 0x2db4443882d0d82 0x4bc444800500ee 0x12ec5474183804a 0x24b43c48ba9075a) (w 0x64e19780051102 0x5ac44586c10fd9 0x197402281a3013a 0x223406d81930f32)) (q (w 0x1dc4438b6d0306 0x18bc00288810c9e 0x6ea03bc12f1112 0x5840c0855f105a) (w 0x123c56887928307 0x34c0b0883d0306 0x20342668077101a 0x284c559407780ee))) (q (q (w 0x16f403982b681a7 0x18e031827880e7 0xcec031813d00e5 0x1b6c12e853f124a) (w 0x21745cd807710f2 0x20b40978889000a 0xb742c185ee80e7 0x1fb425286890d0a)) (q (w 0x20b442e825d0402 0x18ac00288810c9e 0x19bc36d812f1112 0x1dc43c819d1116) (w 0x1e64496879b1242 0x2204327865d10b6 0x674445862b000a 0x4bc444807710f2)))) (q (q (q (w 0x175c022407380e6 0x1dc43c8073027b 0x167c42d85f680e7 0xd0c35c85c31026) (w 0x1a0437b84cb05da 0xb442b1882d152e 0x21e436d8073111a 0x173c591407380ee)) (q (w 0xe1c2678b2b03fe 0x1b2c184830d0706 0x674002882d0686 0x1dc3b2887900e6) (w 0x23140fa85dc8307 0x12fc1998339144e 0xc74023880d097a 0x19bc46b837707f2))) (q (q (w 0x2204327887b1106 0x21e40ce888b0c56 0x1cc5b6888700ee 0x24840978889000a) (w 0x1e6449689d50f36 0x64e25d87a10f1a 0x64c0c1c1831119 0x2db4440864f0cba)) (q (w 0x222c315800500e6 0x222403b8879033a 0x1e7c0c14193825e 0x19743cc892d0326) (w 0x222c31588810c9e 0x221c03b8879033a 0x2224002807316da 0x1d942bb4005825e)))))) (q (q (q (q (q (w 0x16002804500ee 0x2bb2039c1a7127d 0x132c18a4077841e 0x9f444541838d8e) (w 0x5ac40682270bf2 0x22240c181610996 0x64e0028877025e 0x940facac90765)) (q (w 0x1446588770c5e 0x222443c8193111a 0x5ac3f6814f025e 0x21dc46581f483fb) (w 0x1fb40c9888d000a 0x7d609788890c56 0x2f2403b89e90be1 0x35429f80f10056))) (q (q (w 0x1fc252899b0302 0x1154461806504be 0x54c0ab880d0f9a 0x144658ac903ea) (w 0x4bc4448193111a 0x1b4429840778fda 0x1d2c0dd88a680ff 0x1dc41684b3095a)) (q (w 0x144a0c9c07f1116 0x11dc1db80f1034a 0x113c453806b09e2 0x1fc44580770326) (w 0x1de42e887903fa 0x25ec29f813f0f21 0x10144068337027f 0x1d2c26684210816)))) (q (q (q (w 0x1443b878f1586 0x222c36d83150976 0x2234097888900fe 0x1dc1b087650306) (w 0x10a203bc077027a 0x1d9402280f309b6 0x222400288770586 0x10a4449407f825e)) (q (w 0x1443b82c30eca 0x20fa09ec12f1112 0x159443f86fb0ee6 0x1dc44383d907a2) (w 0x1294019804500be 0x1fc09e80b90fda 0xb0c43c81131116 0x4bc444800510ee))) (q (q (w 0xf1c22e847880ff 0x10ec552874b1026 0x14f403f85930886 0x4843b2813d00be) (w 0x21dc1618879008a 0x1fe002812f1112 0x21e403f86c51119 0x4bc44482c30eca)) (q (w 0x261a03fc00510ee 0x486328832702aa 0xc54406816b0bf1 0x4bc444830d04ca) (w 0x2234265800510ee 0x21740ca8518827b 0x204c11b83ff05f2 0x319430e86170c42))))) (q (q (q (q (w 0x354346887f083e 0x20342c185850302 0x1f3412281210bc6 0xc3409e84ed08a2) (w 0x10cc44684cb105a 0x2db432e87a10f1a 0x1443b86510b26 0x222403b88870c56)) (q (w 0x1de209ec07f025e 0x132c642418387d6 0x273a0c9c13d111a 0x1e4c29f885d07ca) (w 0x22243f6848f0d82 0x132c03b8887025e 0x1e4a0fac88d00b6 0x7d425982d914d2))) (q (q (w 0x132c02d817109e2 0x64c3658879111a 0x294a0c9c13d111a 0x7f644684cb027a) (w 0x2db44e7807314c1 0x4840aa8073864e 0x21e412281fd101a 0x1fc0028877012e)) (q (w 0x221c315888d0996 0x4f4097888900ee 0x253a04bc1930f9a 0x1443b824500e6) (w 0x222403b888700fe 0x1ce3f68151025e 0x223426586cb09dd 0xf940704151827a)))) (q (q (q (w 0x14fc42e8b6d139e 0x55c03987a5101a 0x54443c82451592 0x194441680970fda) (w 0x132c03f800510ee 0x1dc443862b111a 0x1f3409e812f1112 0x58440640978326)) (q (w 0x1f3409e807303ea 0x14fc09040738326 0x1e4c0c08bdf101a 0x12cc25682d90e0e) (w 0x21dc416805b00e6 0x1fc03b8887000a 0x2224315888d0996 0x64c3e6813d025e))) (q (q (w 0x210c43c4073812e 0x94446813d00e6 0x31940dd8af280e7 0x2234265882d02d6) (w 0x21e204bc0730186 0x222c3628b6d0d82 0x4bc444809d076a 0x1fb44468077110e)) (q (w 0xed45b640e1812e 0x1d9404e888b0d82 0x221c097888901c2 0x11fc04b87ed00ee) (w 0x223426580730186 0x69c061850880e7 0x6040f1847f101a 0x1443b812f1112)))))))) (q (q (q (q (q (q (q (w 0x16b4012807300fe 0x222425089ce812f 0x3860398077025e 0x12ec266892d10a5) (w 0x38432e80970f32 0x1fc00288770ca2 0x2224012862b00e6 0x125c1af4097825e)) (q (w 0x28b42c981e707ca 0x14fc42e89cf09fa 0x1a8c03b812f1112 0xcdc2c040e180e6) (w 0x1fc070813d95a6 0x21dc04b802500e6 0x25e0978889000a 0x25c46b8b6d0279))) (q (q (w 0x1dc03f800510ee 0x1cc012812f1112 0xa3c42e4025876a 0x2b4c19b880d01aa) (w 0x1443b809d1116 0x2db403988d700fe 0x4bc4448077004a 0x9636889d6800b)) (q (w 0x1ce05682f505b5 0xcf203bc41b0a45 0xa2203fc44f0aa2 0x2b413582e912d2) (w 0x27633f86b6812f 0x19dc13783310e15 0x4be36889e081c3 0x2b3209ec6170691)))) (q (q (q (w 0x17420a8caa9071a 0x282448e419386ea 0x7d6230800483cf 0x1b645fc895910dd) (w 0x232460089b883fb 0x83e26a818283ff 0x88a113c22d0385 0x86c2dd81a9042a)) (q (w 0x1642e841a9866a 0x2b9a02cc99d076a 0x19440a382a90432 0x51a10ac26b0582) (w 0x194406180d50556 0x88e26a8c648437 0x1b2c221820f1371 0xbd4502422d8d0e))) (q (q (w 0x126c25687ff00e6 0x129450242378c62 0x1ce318807305ea 0x13c41e4804d0ffe) (w 0x24140b984c3046e 0x19bc03942378226 0x207c5ff885884cb 0x13425d84cd00d6)) (q (w 0x1c1c13287ff021e 0x8b4483866f046e 0x44c1da83b1120a 0x1ffa116c1730106) (w 0x241c13285d1158e 0x274448280d9019e 0x8de0b9811315de 0x1e6421d8c4f0cb9))))) (q (q (q (q (w 0x1744392800b001e 0x194406c80cf0436 0x86e0c082c10c62 0x14fc325868b079d) (w 0x26e425d844310b2 0x1ffc10d893308fe 0x2414483866f00e6 0x7fa10dc181103e)) (q (w 0x86c36586870886 0x8b411b81730226 0x17420fec1fd1206 0x7fe127883314f6) (w 0x7f60fe800502e6 0x9ec4ce845f1555 0x29ec0d18ad10ba2 0x20c0a8421b81b6))) (q (q (w 0x39406f85d082a3 0x8de5d68340845b 0x86a137c5650615 0x7f60fe889d02e6) (w 0x18c21c8ba70b55 0x67412e856b182e 0xd2a031c44f0db6 0xa5429a42798996)) (q (w 0x9f619d89150576 0x2cac18d82cf16d5 0xa563af8b1a851f 0x9f2154c77b039d) (w 0x1b6c006816f01b6 0x9cc14742ab833a 0x305c2f9855106fa 0x113c36d819d06f2)))) (q (q (q (w 0x15441da8bde851f 0xfac25c83c0859f 0x15c216cc5d307c2 0xbb600686db02e6) (w 0xdcc10682d90be5 0x1b6c0ce833b067e 0xde43c042f9889e 0x77c16c425184a2)) (q (w 0x113c0ce85f3051e 0xaaa147c6db070e 0x944147420d841a 0x9460b786db05f2) (w 0x2a5c35c861f06f9 0x942147c3430996 0xa3c0068295041a 0x1b6c031844f059e))) (q (q (w 0x83417c82ec841b 0x3436d816f051e 0x18e22782cf00c6 0x12106c2590f09) (w 0x123427c425195ba 0x18c0fe429589ee 0x174c0db871680c7 0x23442d581df0412)) (q (w 0x67412e856b0496 0x2cac2e942ab8db6 0x249419d82790702 0x1c1a0bec17d05fe) (w 0x1b6c3ac82ab05a2 0x5f404185a7089e 0x20c100824b0b4e 0x5f636d819d04ba)))))) (q (q (q (q (q (w 0x37c3fa8397079d 0xe541e7424b81ca 0x157c38380150032 0x20a413cc5a70496) (w 0x1c1a0bec44f02fa 0xaae06f8a950abe 0x3945fb89330029 0x9e41558b7485a3)) (q (w 0x20a2155c2d1089e 0x7f4155817d0ad6 0x92c13e417d80c6 0x6742b58201041a) (w 0x174a100c44f0db6 0x167c2a885f3051e 0x9f40ef82590f0a 0x113c36d819d02de))) (q (q (w 0x5be041820107c2 0x5bc07280df07c5 0x7f4031817d0106 0x73c0fc828480c7) (w 0xce446240e585e6 0x1c1c240416f8666 0x27cc4a3863a82fb 0x806366814083f3)) (q (w 0xd4204ec4c50139 0x30c430a824b876a 0x96656a85571632 0x54c3f5427d90be) (w 0xc741c4866f14a2 0x2b4415b818510ea 0x2fcc405816d1622 0x1140418b1f01b6)))) (q (q (q (w 0x186430b827d04b2 0x5b4272866882db 0x185c30c8bf31566 0x18cc2c28259154e) (w 0x2a9a0b6c27d05d6 0x5b4002827d8c86 0x964533886082db 0x96456a886702da)) (q (w 0x5b44a5808682db 0x64a0b6c25910de 0x15541254193845a 0x5340de89d88497) (w 0x12b4007414d8326 0x153c0b641bd8966 0x966541800482db 0x18541a881b30fe5))) (q (q (w 0x1b5458c806b15aa 0x21d42ab86690aae 0x1da44908a148367 0xf5a142c5850c66) (w 0xa3e1ea853b1806 0x1bd414685050539 0x1a243da87a90de6 0x18d425280ad05ea)) (q (w 0xaae194863e853b 0xa9c15280390f8d 0x1b0c12542d984d6 0x18543348ad50a9e) (w 0x1bea125cb190aae 0x3642e842ed9522 0x6cc194886085f3 0x172462142ff82da))))) (q (q (q (q (w 0xc2e269880a8613 0x202c0b082570fad 0xc2443083270616 0xc740b686c3013a) (w 0x276533824b05fe 0xbfe125854f10dd 0x3ca17cc2f90fa5 0x1ed40a7872d1772)) (q (w 0x19bc2c2883914a2 0xbac31f80a50c6e 0x2b5413e800510ce 0x21c0b682ff008a) (w 0x9f6125809d02f2 0x13cc1cd81bd1221 0x132c02d89f90afe 0x53c3798289014a))) (q (q (w 0x7e452887b517ea 0xbac13580451072 0x2420fcc5850c6e 0xa1c144823d0072) (w 0xda45378a35054e 0xc39e872d0de6 0x18dc175826b053e 0x5ac55c87ea8123)) (q (w 0x1ed41a9849b07e6 0x7e430086730122 0x11443588670b0a 0x1413585490baa) (w 0x6cc0b686c31626 0x5e404382ff04fa 0x299c430824b013a 0x33c3e940918496)))) (q (q (q (w 0x3545be409d85f2 0x5e638e8b0e82db 0x6ce0de8a43072d 0x314a0decb2917bd) (w 0x7e6221843b0eea 0xa3a125c84710e5 0x2182025c03f0096 0x541f4427d8496)) (q (w 0x12cc52184ad051f 0xa3e00c828e85f3 0x6fe10f81bf08fd 0x87e2e484d91441) (w 0xd5a155c2eb0555 0x108c55042ff857e 0x60c61c86b307c2 0x1eec4908afa8613))) (q (q (w 0xc3617a8afa8617 0x199c5418629000a 0xd4a18ac56d0cde 0x2a0c2c28005094a) (w 0x15b418a88b711ca 0x20241ce8c88862b 0x2564319858509c2 0x15b404888f111ca)) (q (w 0x2564272821a8637 0x1dac18d879f112e 0xc543d487af125a 0x12ec04389991866) (w 0x207a18ac0911862 0xc741978a6b01c6 0x199c54180051262 0x227445889070ca6))))))) (q (q (q (q (q (q (w 0x30c4048831511d6 0x21c619856d0976 0xc6e4978b78862b 0x20145418ac90f3e) (w 0x1ffc3f887f90fee 0x30c40488999062a 0x21c619856d0976 0xca449887f8862b)) (q (w 0x1432a809103ca 0x1e7c17a830a8663 0x18dc19888ab0fe2 0x19bc6198091000a) (w 0xc5425d8c2f010e 0x131c48788248617 0xafc55c43318e6e 0x1614617800504d6))) (q (q (w 0x20c219dcc33116e 0x11443f1824502ae 0xa3c3778330867b 0xf641eb83a3084a) (w 0x1415f806b067a 0xbc419d88e5185e 0x30c418588b7100a 0xc540438c330ada)) (q (w 0x28fc08c82888617 0x18dc13582bf003e 0x30bc002401f85e2 0x1bcc490801f0233) (w 0x1ffc62b87c10f76 0xc2c47988b1120e 0x12ec6188c33062a 0x1384325401f810e)))) (q (q (q (w 0x1ac4ac816b009a 0x88200fc01f0ada 0x248438f828908de 0x7a185c6371362) (w 0x8ac4f4401f8cd6 0x7e448801e8457 0x17743a181f30645 0x1e340a583771836)) (q (w 0x1ec420a892d0ed6 0x1bec49a87a90f5e 0x16bc13084fb0ca6 0xc5633785410b0a) (w 0x1e636c817300f1 0xf54219839d123d 0x462191c06b0c96 0xeb4191433183ca))) (q (q (w 0x13ec2c28541085a 0x185c55943238b5e 0x26642b688950cce 0x21c2b686370646) (w 0x21c00f83310232 0x5ac02681ca8647 0x72e035856d009b 0x2b2c198c21b112d)) (q (w 0x68e04881a30186 0x206419dc2451639 0x53c0b881610fb2 0x1ed439e872d0346) (w 0x72c3fc84a5147e 0xc8c31a811905d6 0x15b404889fb010e 0x4ec40841a38baa))))) (q (q (q (q (w 0x4ee0a781610236 0x9bc4548b690e61 0x4ec53f8b2d0182 0x2754496879f06ee) (w 0x1a243da87a90dfe 0x1fc425280ad05ea 0x1ac04888ab0baa 0x30cc31a866f0cd6)) (q (w 0x9fc2b686691272 0x15b403585d5009a 0x22c2026c1a30232 0x2acc09541199122) (w 0x144e08617030e 0x30bc3798755132a 0xe7451f87b50f5e 0x1ffc1ec82f1094a))) (q (q (w 0x15b4048816b09da 0x224431a895900d6 0x17ea095c66b010e 0x86c53d8aa50062) (w 0x2cb453f856d0122 0x7c095813b80d6 0x30cc02681191122 0x2a72026c56d138e)) (q (w 0x239400284fb0a82 0x12941ce89991506 0x5ac276880507b2 0x22dc04888f10ada) (w 0x2244483806b1866 0x4ec335808712b2 0x30c44e3804d1122 0xc2a00fc56d003e)))) (q (q (q (w 0x1362c289210a4a 0x37622f80dd08f5 0x292208cc32906ad 0xd62095c26b0652) (w 0x132c61c407980f2 0xb4c30b861316ca 0x4ee5fc86d90122 0x21bc048807910d1)) (q (w 0x4ec43a86d917f2 0x15045b940798d9e 0x68e49786fa8277 0x62e1d0818b0a19) (w 0x136435084271441 0x9be5a680048397 0x83a091c12310e9 0x100427487d710fa))) (q (q (w 0x21d409185d50d96 0x21d436584cb09e6 0x1a1c43a412382e6 0x48e091886f089e) (w 0x21cc2058405027d 0x13e458684bb0fae 0x1a8c02284f7052a 0x113c0af880b066e)) (q (w 0x18c42f81230db6 0x5cc03c88710baa 0x4fc0b98ac2827f 0xec40b6413f8db6) (w 0xed429f81be82bf 0x2ffc4b082310856 0x4fc03c8871159a 0xe6a0b6c1230d46)))))) (q (q (q (q (q (w 0x20a4116817d08be 0xfac0b681c717be 0x8c4215842307c2 0x2ffc1da896109fa) (w 0x4fc351853f159a 0x5b603c88710246 0x5f62c48a410a15 0x6fe434809110e1)) (q (w 0x1e64396892d0465 0x8ce32a83290f46 0x1144338b5b1869 0x9f40ab8bca852b) (w 0x11424d81b30fd6 0x6ce34188611052 0x1143f5827d0765 0x18bc1c4868310c2))) (q (q (w 0x202a169c0cf10e2 0xb4c0a78155150e 0x2184438862f0366 0x2cb20d9c0cf1266) (w 0x92169c17100ce 0x6cc439815d0456 0xb4c3e5844f0d46 0x4fc63c87150736)) (q (w 0xc0c57787d6804b 0xe6c0678933004a 0x14fc5ff871518f2 0xa54022862f0cba) (w 0x196a012c65510e2 0x21cc315886104fa 0x12c42c8415d8fd6 0x4ba0d9cac30fae)))) (q (q (q (w 0x132c3b787d70892 0x171463a86b4825f 0x11fc02784748457 0xa5606d8ab31746) (w 0x12169c6370de1 0x57c3eb40bb8176 0x2454002430389ae 0x9de13b80048617)) (q (w 0xc8e2db8b810bc1 0xcf634386cb09d1 0x174414781f900e9 0x25fc588822305f2) (w 0x1203ac0831266 0xa6400241918322 0xa5e14b80048533 0x1214dc29b0009))) (q (q (w 0x2fc00242938526 0x30613f80c0817f 0x1205bc0b70009 0x2f400240b5816a) (w 0xbe63218004817b 0x1219fc6470009 0x65c00243418c92 0x9ce1398004832f)) (q (w 0x1213ac2750009 0x67c00241998332 0xa461488004833f 0x12189c3130009) (w 0x24dc00243118622 0xd2e52c80048687 0x121a8c57b0009 0x2ad40024357960a))))) (q (q (q (q (w 0xdce5ac800486b3 0x121bacb550009 0x2e1c00243798d26 0x93e127800486fb) (w 0x121c0cc6b0009 0x20cc00241118222 0xe1e41780048707 0x121c4c27f100d)) (q (w 0x9fc514438d92ce 0x7060e080048767 0x120f7c1ef0009 0xbf400243bf8f06) (w 0xc16182800485fb 0x121e3c8f50009 0x124c00243c9941e 0xfa630d800487cb))) (q (q (w 0x1218bc27f062d 0x27c00243eb8b3a 0xfc613f88c0813f 0x121a4c3490009) (w 0x9fc01643a98752 0x68613f81a0805b 0x12028c0510009 0x7fc002427f8632)) (q (w 0x1609e800483ff 0x2ff2058c26b0161 0x175c09f413d8712 0x13ec2d7814a8633) (w 0x12fc25e816e87e7 0x2aec199894882df 0xb245c0877c87ff 0xaa435285dd0ce2)))) (q (q (q (w 0x1e843c6879b1242 0x1e64496896d15a6 0x18ac326865d07f2 0x18c408f44058cde) (w 0xfb621d83ec823f 0x2aec462839f0509 0xa162c289210bd2 0x30741f6887d0305)) (q (w 0x13e20c1c4cb09ee 0x1e9c4e68ac514e6 0x8e30080228817 0x1661da849900b1) (w 0x1aea1fbc4dd07ed 0x17242ac81e315be 0x188430e847f0922 0x93a207c3b508f2))) (q (q (w 0x2240c2441582e6 0x1974169879a8113 0xb4e33786e0830b 0x227445082ed0275) (w 0x22c2176c8a3112a 0x21545d4441f83fa 0x12ac25887068843 0xeb462a8922884b)) (q (w 0x1b1c2658af31622 0x19fc26a86b28853 0x133407182368857 0x38e45a88231142) (w 0x1e9c55e809b051d 0x38e08980e28137 0x204444784cd1829 0xcb419c833501c6))))))))) (q (q (q (q (q (q (q (q (w 0x8c44b040e3863a 0x149c28d8298846f 0x2acc06d8004885b 0xe1e0b88386800b) (w 0x19ea186c6350619 0x30ec5b344398c9a 0x2aaa230c8350e0e 0x10040f0446f84e6)) (q (w 0x4aa0f0c4cb0d0e 0x2bac27c412b857e 0x2cc1f144759586 0xba45ea43e38172) (w 0x5dc31d448184d6 0xae415d8273063a 0x19bc1308b0b034e 0x5de2c286530b5e))) (q (q (w 0x29d2130c31b06ed 0x28ba18dc90f1312 0xc840e4448d8936 0xc4c05d82968393) (w 0x123e13b82968643 0x243a248c0bb01f1 0x18c462c44938e6e 0x12861f684ee892f)) (q (w 0x21c2257c6530ad1 0x272425784c59606 0x11431a879f0f7a 0x6b448b8272899f) (w 0x2d84194803d057a 0x8644058609063a 0x247435581e7034e 0x2d443c68b991612)))) (q (q (q (w 0x1e8437989d5125a 0x151425787a30f32 0x1a8c022886b0c5e 0x2f7201ec5af0ca6) (w 0x7ec1b441ad85be 0x13120f3c2410bba 0x21cc0898861007a 0x156c4374219899e)) (q (w 0x68413c42418432 0x9422f885f08de 0x1c5463c89c90736 0x246429f87bd089e) (w 0x1a8c022882912f6 0x20f40fc427990e2 0x584266868d09e2 0xcbc06d880b0abe))) (q (q (w 0x1a8c414827916c2 0xcbc36b8c8283f3 0x6cc346814f1016 0x50416e861d0cda) (w 0x16543688997081a 0x9040fc88730c8a 0x21bc329851d008a 0x4fc43041f98432)) (q (w 0x86443781f90483 0x1afc265874483f3 0x21210cc8290c8a 0x132c4a640858996) (w 0x83c1e087d684f3 0x21628e808504f2 0x1f2c13cc4cb15fd 0x218402287eb06e2))))) (q (q (q (q (w 0x132c03842bd90e6 0x19743d1873d057a 0x193c02288730c6a 0x21c4363886f17fe) (w 0x48c10c80850d86 0x1c628e81f910ea 0x202c24281550391 0x218c022830307da)) (q (w 0x178c2c6858b10de 0x1f2c5fa843312a6 0x1c40b5827909e2 0x1e8439e878d057a) (w 0x2ffc327865d0f46 0x1b0c363887110de 0x218428e8045010a 0x86443986350246))) (q (q (w 0x1c60fc88750996 0x19bc042c11310e5 0x7ce0f98a2a8393 0xe6a0fcc1811015) (w 0x1c544ce887d037a 0x21a410cc3b50a96 0x11c5b0407180e2 0x27543c4831d04f3)) (q (w 0xc0e2d786530d46 0x194c191821d0045 0x1e6449689d50b5e 0x13c210ec7a10f1a) (w 0x1fac25d844f02d6 0x3546044323894a 0x56c08787d70206 0x104c25f880b16e2)))) (q (q (q (w 0x40e03884bb1892 0x40c4a4843907fd 0x16bc20283770b1a 0x12943f5832310de) (w 0x218c43584a3090e 0x19743cc892d00e2 0x21a432980450c5e 0x217a081c66f0432)) (q (w 0xce419a880b008e 0xdfa023c31d0ca6 0x2a1c21985e10472 0x1e843c68861167a) (w 0xc74022862f0cba 0x12ec40582791016 0x18bc32e879913aa 0xf7a0adc31d008a))) (q (q (w 0x56c191c4bd097e 0xddc16480470e26 0x218c43585af07f2 0x24b44ea86a30976) (w 0x1a240fd82dd0f32 0x1e6c4908a3b0cde 0x194c022862f0cba 0x1f2c11c884e808f)) (q (w 0x113c2d68c490be2 0x12ec022832f15a6 0x56e09f88610c5e 0xb261ee87610981) (w 0x21ac1f381dd07b6 0x21bc09f8861171a 0x318c317879b1242 0x4fc430827d02b6)))))) (q (q (q (q (q (w 0x160c023886f0aba 0x40c3448a3b03f6 0x1c428086830cde 0x1e64496879b1242) (w 0x194c022862f0cba 0x21ca023c21910d2 0xc0a081c047132e 0x1a7c30e8479075a)) (q (w 0xebc011415b90de 0x77435387890e82 0x26146338363082e 0x56c2c18b170bb6) (w 0x275425d886b08a6 0x1e843c68799125a 0x194c022862f0cba 0x56e43785af05ba))) (q (q (w 0x77430287410295 0x52e3298bb10d4e 0x194c5c082130045 0x56c042886083f7) (w 0x21a403882dd0206 0x11c43986450432 0xb241e641039016 0x34c42f415b83ba)) (q (w 0x34e3cc892d0266 0x10cc0eecb3d150d 0x12ec069815b0bb6 0xc7440587a10f1a) (w 0x275449685af0296 0x114317865d0f32 0xc7413c886b0ca6 0x1a8c25d886b0296)))) (q (q (q (w 0x19743cc892d13aa 0x202c32980450c5e 0xc74069415b8b5e 0x176c30283cd0d4e) (w 0xf6c20d84170a46 0x24b44ea84bb02b6 0x19743d0878d0f32 0x16bc32980450c5e)) (q (w 0x56e0ee880a81a7 0x254c2198a8706ce 0x1e342d7880b03ee 0x114317865d0f42) (w 0x10cc0ad41dd8ca6 0x1e340ee85db18ce 0x114317865d0f42 0x1a9a0adc5af0ca6))) (q (q (w 0xfec287848901c6 0x8740fd8417162e 0x218c2d7815b01a6 0x1e343cc892d13aa) (w 0x114317865d0f42 0x310443740d38ca6 0x12ec280810301a6 0x21cc10c886900e2)) (q (w 0x2e844c240d3808e 0xcbc0f3814b043a 0x24b44ea87a30e7a 0x16bc3d0878d0f32) (w 0x1a9c19b885e81c7 0x38c43081c9033a 0x12fc620886f0b5e 0x11c43980d3097a))))) (q (q (q (q (w 0x21ac32e8799125a 0x12ec2808863008a 0x864434865300e2 0x5ac13e40478c5e) (w 0x12940b587ea81a7 0x13c40a780d31432 0xcbc620844f10e6 0x18bc03884bb008a)) (q (w 0x5b4430821917fe 0x113c2e640d3808e 0x11c5ff80d31016 0x198a023c4c50432) (w 0x144438340d38ac2 0x145c01383d507b2 0xe9c22e86210c2e 0x168401683a881c7))) (q (q (w 0xaf452a800a805b 0x18841d88707005a 0x1cf41f6886f074e 0x18bc29f865d0f46) (w 0x38c2ae864f008a 0x185c06988711052 0x11c43a812308ba 0x1c425d821910d2)) (q (w 0x38c2ae83ed0932 0xb622e8829074e 0x117c01684f50731 0xb603884bb1052) (w 0x38e0678c290735 0x1c425d834708f6 0x1f545ff4103805a 0x18431780450cba)))) (q (q (q (w 0x21a432780cf0736 0xb41a3847b0432 0xa6a0adc0710976 0xdac15382dd04d2) (w 0x56c3d1873d0e5a 0x12041a0819f017a 0xc9c08187eb02a6 0x24ac559880b10be)) (q (w 0x11432780cf0736 0x48c430821910d2 0xb423d80c3068e 0x1c425d804710ea) (w 0x21c432080d2805b 0x51a016c047005a 0x1f5a023ca330072 0x1c601684b3095a))) (q (q (w 0x126c51f879d0049 0x21c43178219005a 0x202c5ff815c804b 0x60c1cd816118f2) (w 0x864012887500b6 0x21cc58188710e2a 0x68410d40d384fa 0x137c26584b908de)) (q (w 0x36c14a855f155a 0x1c5410c802d1052 0x7fc5ff881a8207 0x34c43a84eb0d8e) (w 0x9f4081885f004a 0x1fac10c802d10e6 0x1262012cb0310e2 0x24cc067839b074e))))))) (q (q (q (q (q (q (w 0x10943eb80d38876 0xb441484b10956 0x1bbc3cd41038e2a 0x5cc0b681ff0cba) (w 0x18bc3278025027e 0x1143f58b0310e2 0x40c439821910d2 0x1c438380d2804b)) (q (w 0x1c5401284b3095a 0x3ca012c829005a 0x29ec0b58c0d01c6 0x4a45ed402d82d6) (w 0x1d62038c02502fe 0xf84012840f0ade 0x15040df40d38762 0x21bc0128867159a))) (q (q (w 0x40e0a081b281c7 0x1ed404f86f30161 0x161418a822110ea 0x114435887304fa) (w 0x1fac01288670c72 0x21840488869005a 0x26c4249409f80f2 0x21b417480b11016)) (q (w 0x1a0c3668201020a 0x944338639008a 0x1e4430802d0fd6 0x21cc252809e8163) (w 0x27e01687eb0162 0x21cc265817710e9 0x217c4a5829501b6 0x21a40128867013e)))) (q (q (q (w 0x21bc03c88610122 0x2544186409f81c6 0x11c4307860714b6 0x27a058c7210eae) (w 0x277c3eb409f9316 0x27c4388933068a 0x2d2c14b41058282 0x30c06d80e710be)) (q (w 0xcfc396892d020a 0x47c3d1879905ba 0x18e40228c350bfa 0xb43f5802510ce) (w 0x53c04f88710c9a 0x504436880b065e 0xed41678070820b 0x21c4012853f16b6))) (q (q (w 0x4140814071813e 0x113c038813f10c2 0x21cc13e8b6e8207 0x30d43cd89210206) (w 0x18e4022864d00e2 0xb43f5802510ce 0x4fc227809f10e2 0x36c59d885e8207)) (q (w 0x114439827d0d12 0xb401288670c72 0x50409741058186 0x24844ea8429020a) (w 0x1e8c3cd87990e5a 0x126c27d864f186a 0x1dfc4a6886916b6 0x4fc08188750996))))) (q (q (q (q (w 0x21c40128867008a 0x113c0384103813e 0x92c43a84a51336 0x11436886c710e6) (w 0x27c438802d0fd6 0x512038c2410206 0xc7c1c785af0836 0x21ac27d803d0f2a)) (q (w 0x21bc0128867008a 0x1e8c39e807101c6 0x24b44ea879b0ed2 0x19343d0878d0f32) (w 0x26aa01ec09f10e2 0x103c04e87d700c2 0x1c4414887d076a 0x92c50341038996))) (q (q (w 0xb4012886710e6 0x34a082c07110de 0x34e038809f0846 0x132c35f82e50941) (w 0x5c4033802e8253 0x202c54d823917ea 0xed41f6818100b2 0x219c31c804510fa)) (q (w 0x21bc01687eb004a 0x27c438807101c6 0xeb40a981f8805f 0xbc434838f007a) (w 0x193432e879913aa 0x944338639008a 0x38c437802d0fd6 0xbe04f887100e2)))) (q (q (q (w 0x1fac43984a50209 0x34c29c403d805a 0x1e6c490803d15ae 0x40c434864f186a) (w 0x11401788750996 0x27c438802510ce 0x212017c07101c6 0x38c0228c350312)) (q (w 0x21ac431802510ce 0xbc43081230c9a 0x1c4437809f10e2 0x26ca012c02d0fd6) (w 0x7c03c402d8962 0xf622f835e805f 0xa4a022c4c30f91 0x18c43914059832e))) (q (q (w 0xb0c14f800304d6 0x1c616b838e80cf 0x1e634c8b5d0d35 0x92042c39d1305) (w 0x8c59f409f8222 0x8e2d789d5125a 0x132069c1950049 0xf1c01240e385d6)) (q (w 0x4160db80248207 0x92088c3b50d51 0x7c012406580ca 0x2c605680b0803f) (w 0x92091c5530049 0x65c012412f8ad6 0x5160ed8024827f 0x9202cc0590049)))))) (q (q (q (q (q (w 0xe0c2e886db070a 0x644012415b82e6 0x56e20a815a82bb 0x231202bc0570049) (w 0x920b6c4bf097a 0x66401241778372 0x56e62d815a82ff 0x64605a82770531)) (q (w 0x33c2168ba507a1 0x2b641c9419581b2 0x66605a848e832f 0x233a0cfc0db06ad) (w 0x3d20d9c0cf01b2 0x92030c0bd00c2 0x2f402c41b783a2 0x3e401385d080b3))) (q (q (w 0x29fc012402797fa 0x6fe18280248373 0x920e4c66f0619 0x27f401241d183ae) (w 0x65e4ce819683af 0x76e17582bf06d5 0x20520eeca7b12ad 0x2f405a801b02a6)) (q (w 0x55c02e87c483cf 0x1f0a0fbc7e5102a 0x54c0aa801b00ba 0x2ff407c80cd03ee) (w 0xae200dc14f01e6 0x6c0f380d7155e 0x271200dc14f04e6 0x2d4044405d829e)))) (q (q (q (w 0x17417d829f017a 0x3ca00dc3610036 0x36c0a7801b0176 0x9cc60880248037) (w 0x6d60da802480bb 0xb20f3c15d0695 0x19e44ba402d8da2 0x7e63638c6e83ef)) (q (w 0xe520eac1d50049 0x49c3ad41fb8106 0x80622783ec824f 0xfc200bc017024d) (w 0x19440a341278af2 0x84e15f8bb2828f 0xc8210cc4d9081d 0x193c0e2421d867e))) (q (q (w 0x276041809c838b 0x11a120c2c5092d 0x307404d40478ca2 0x160ad80048137) (w 0x482125c5730e5d 0x193415441218586 0x46615f811884f3 0x47a0c5c0af0315)) (q (w 0x55419d411f82a6 0x626326818884fb 0x25a0a6c22d0299 0xafc18d4097857e) (w 0xa5e3268420852b 0xfca0d4c6530351 0xbd405842998a82 0xa6e32689428163))))) (q (q (q (q (w 0x9212ac2550049 0x974012425b84b6 0xaa62a6802484bb 0x9215ec5650049) (w 0x97c01242c98ab2 0x936126802484bf 0x92035c06b0049 0x6c4012405f80be)) (q (w 0x66e0cd80248363 0x920e6c1cd0049 0x76401241d383a6 0x76632982d2804b) (w 0xf52169c201079d 0xfbc16942d780d6 0x7ec1cb85d1025e 0x223c0da874e83f7))) (q (q (w 0x3b6076814485a7 0xaea172c08303f5 0x34c0ea42fb820a 0xf2c17240d384aa) (w 0x113c5e3425580be 0x42426381488607 0xc160da82e48213 0x3243818001031d)) (q (w 0xb7c17386eb0dce 0x6ac144828b0e22 0x195c15282d9054e 0x1bcc396826b057e) (w 0x6d457140018c7a 0x63e1758c448193 0x14a145c06b01e1 0xf5a029c19b074e)))) (q (q (q (w 0x112152c06b025e 0x195415340458992 0x6d415a42df8652 0x3dc06b82e4862b) (w 0x15c17240d7965a 0xb92190c0d70637 0x30c56843358166 0x189c23f4339828e)) (q (w 0x1a9c06184bb0c0a 0x1cb419b8147052e 0x1e6449689d50f46 0x16bc32686310cba) (w 0xd1e17389e28677 0x3dc07983c50669 0x2f7c172433581b6 0x13f4118842302f2))) (q (q (w 0x5e61da89610a96 0x32e06880cb05c9 0x34606d806b01e9 0x22ea118c327028d) (w 0xc9c04a434b864e 0xd8e02f831a812b 0x2b425286310309 0x1dcc110418585d2)) (q (w 0xa0438240a38146 0x69c59042818506 0x24b40218c8b0976 0x2762021c5af13aa) (w 0xa0e06d896b020a 0x1072134c2690481 0x1e221b3c3a30aba 0xdc64968ba91756)))))))) (q (q (q (q (q (q (w 0x75216fc0c305bd 0x26820eac1a7030e 0x26fc353437f88be 0x97e12f844c870b) (w 0xe3e45d831d056d 0xb9212ac10504a9 0x8940e8439380be 0xe440124225828a)) (q (w 0xb92012c2bb0572 0x15c02f81cd0322 0x4e609c88ba839b 0x15c012c02503a1) (w 0x16ec4b942b9836a 0x1245e6432d865a 0x22fc353894112da 0xe46337865309f6))) (q (q (w 0x1a5c1a884010455 0xcfc33c859b03ee 0x34009801683ef 0x135422e8ab2801b) (w 0xfc2cc83d28027 0x5426a882b0dbe 0x179400880091342 0x4bc07540098bce)) (q (w 0x304c16680788023 0x284172401786aa 0xfe22f88510b46 0x3c00a801905c9) (w 0x6625884ab002b 0x202002c27f0009 0xef40c081e3045e 0x13241dd84310a52)))) (q (q (q (w 0x17b412685d280f3 0x166c008c12f0022 0x234c20186908103 0x2acc0a084ef001e) (w 0x154089809d0d1a 0x87c00c87450c2e 0x3e2658683001a 0xcf4613803f002d)) (q (w 0x72c27482350cf2 0x149c56b8019085e 0x109457981430996 0x154341800d0252) (w 0x1c54172400d8306 0x4c112401798f2 0x31c45d283a50972 0xa9403583b71342))) (q (q (w 0x5ac02d844f025e 0x83c0f0828e8027 0x10fc00a403f867a 0x48c12e82a30e36) (w 0x74a050c5bf11f2 0x83410480090386 0x20c03f84cb0dbe 0x17d42e28af7182e)) (q (w 0x26097844f04ba 0x1fe10182090289 0x33606680b50691 0x3ae13983590641) (w 0xd240f780bd0609 0xc440f34129819a 0x39c0754143867e 0xd0404f8129019a))))) (q (q (q (q (w 0xc9c0d58066813f 0x2252033c64f14ea 0x1fe2075c89d009a 0xe4c07c406980d2) (w 0x4a605d816b13f2 0xd74312814f071d 0xb1431880db1566 0x516265805b06c6)) (q (w 0x286a0d5c1571175 0xf8c14741cb82d2 0x25e406a828b0446 0x8520afc08302be) (w 0x1afc00641d38186 0x22405c8052801b 0x1fbc0758715057a 0x30c22240eb80d6))) (q (q (w 0xc9c09081470fc2 0x24140b5815f1046 0x18c416d818f0f5a 0x78600684cb0106) (w 0x3cc41180c30461 0x34401816b02be 0x79e02981fa83c7 0x62101c201150d)) (q (w 0x116c04942098ede 0x268407d801d042a 0x157c5498ae10186 0x20c610828f08ba) (w 0x3a41ae401d84d6 0x2940f14093828a 0x24c45081e10426 0x19743d1872d0de6)))) (q (q (q (w 0xb1431888ef0c9e 0x41a049c00d00d6 0xd7444b80eb0c9e 0x1ac318811702d6) (w 0x1fbc327818481d3 0xada075c2c5112e 0x180c0a780a50f56 0x5141ae80d10c4a)) (q (w 0x132c31880db1566 0x3aa083c06b058a 0x3a617582c501d2 0x51c10a83271031) (w 0x5ac03a815f0186 0xec124407580b6 0x160c03a84090ffe 0x1a245c683530c0a))) (q (q (w 0x1cb4379892113aa 0x1e6c3cc82051562 0x2bc232846b0f46 0x119c32e81850152) (w 0x41c074865104d6 0xd4318809305d6 0xee006805b058a 0x1454221807f0b51)) (q (w 0x1d61d3819b07b2 0x14fc554871503f6 0x1ac02d800d0076 0x4c27b403b8106) (w 0x1b1c4a68209089e 0x20c01d80138996 0x256c2c280a28077 0x69c25282f507b2)))))) (q (q (q (q (q (w 0x268447480330402 0x3442af8ba3075a 0x223c06d8c2706ba 0x1ac26580830582) (w 0x1c540f3407f80b6 0x119c454895b014a 0x223c4588083009a 0x22d437788e906ba)) (q (w 0x2141e8404d80d6 0x4941af83b108ae 0x22b400e849b09ce 0x132c08781830ea6) (w 0x2bc0e980f2803b 0xb8c00e80a50152 0xd74447804d05e6 0x1cb437787f111d2))) (q (q (w 0x1fc32e87a30f36 0x3174458800d116a 0x193c035805b0026 0xd401d88ad1156) (w 0x35a00ec0830c62 0x5ac01dc06b158e 0x14e15e8052809b 0x5426a82fd0ec5)) (q (w 0x1af41f481f709fe 0x1fe1bc833f0ede 0x33c112813f05c9 0x2d4169408581b2) (w 0x9cc0688acf017a 0x1841bf4093911e 0x18606a83f71256 0x309a051c39f104d)))) (q (q (q (w 0x12941104005800a 0x4a40028b330fde 0x34604184cb00b6 0x27c0bf87150449) (w 0x1204fc06b057a 0x1db2002c0830996 0x1e3409d841908da 0x1ec419586ff0ed6)) (q (w 0x34451187b50f5e 0x225452284a5048a 0x203c59987ef0f9e 0x5c404f8005112e) (w 0x7fc0308129029e 0x175404184cb00b6 0x3461578051006a 0x35e3fb8041102d))) (q (q (w 0xe84129830f175d 0x4ec18f8c1b08d2 0xd2c40c40e98b0a 0x53c06b80e9166e) (w 0x7fc030809f0252 0x175404184cb00b6 0x24843b487a30e7a 0x19743cc89d50f36)) (q (w 0x144068862f0586 0x34600e85d5001a 0x193c3288005112d 0xb92068c01d01a2) (w 0x16c05e80e712fe 0x82c13381b681af 0xf0c25380370386 0x7ec0ca813f00b2))))) (q (w 0xc2406c808509da 0x5c406b81f501ea 0x1ac02d81ff0252 0x7400680830996) (w 0x17540688093053e 0x37803a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,71946615462322432334618180904162803742),(1,1491011),(2,17114259508),(3,421969742433694077536582321153529541083140),(4,1153061708514205878),(5,112710546333829),(6,17114833136),(7,1153061709319897319),(8,633902075796053849198806286541),(9,140203907661986),(10,14631420108),(11,16175112338),(12,16980353230),(13,100609676443681),(14,1148544361702563893),(15,249),(17,124826276857169123924754470),(18,1044935730005196936),(19,1080954631016841362),(20,13221675141),(22,139104395829436),(23,2040001),(26,67),(27,9408875411067403903080),(29,12282232989),(30,1695891),(31,1153061708447400129),(32,96718677547953527160299549),(33,1022593786340566720495731146855),(34,136354408792184),(35,93696215411453565665189895),(36,108203214755541699262930991),(37,8560329701575210754183),(38,1499293),(40,16912449588),(41,9298240002964197539973),(42,17114833086),(43,1122439),(44,12617556020),(45,2089107),(46,12282028084),(47,1122437),(48,140198605479988),(49,12953510000),(50,1187977),(51,3568541233077613930667586103680500830335918098),(52,139103656787996),(53,137),(56,38387896287281850947977286),(57,4612235524106072006685),(58,9298240004618900799621),(59,886400735498763035597200941135),(60,1153054011731796175),(61,389300641935232441916208542080267184160785),(62,981897982155915292),(63,77078356138427873840349236),(64,633902076238798224965972377805),(65,163),(67,16913473660),(68,864771401797632054),(69,1044961021591658632),(70,67101286662872519467466886),(72,2040039),(74,287221736372633977464543240212),(75,287221736446420953760455196701),(76,307041169708493860410606764060),(77,140754468716704),(78,131956899299460),(79,126459206697012),(80,1153061708514517185),(81,107598678099291036441133133),(88,309520072064621083045952659485),(90,10000425012),(91,86321663205428),(93,10537312308),(94,10000310324),(95,86321663090740),(96,702643465285042229),(100,13289054343),(101,10671546500),(102,1098983874476793908),(105,8892375604547246407816),(110,14899470483),(112,15385156547615750807578),(113,1032479775865302696976884105269),(114,7708078258839841559098541828579348),(118,1044931881580372117),(129,125906699345972),(130,15503646887),(132,8080529676185585762451),(133,16712106225),(134,614073270296354544392610226198),(136,17114652882),(137,2072769),(138,1004404982089474194),(140,314474553264073912597447180310),(143,314473343821745464454160834589),(144,299616552525263421529078882321),(145,16175145191),(146,995408780232728640),(147,1711473419906539573),(148,122056327970868),(149,314471831225602389870454767636),(151,1974505),(153,1720444884026351671),(155,10804772892),(156,164716274055689078091550341259366261579799),(157,13134644792563942072388),(158,87971400310837),(159,11074052148),(160,17181941979),(161,139100503253044),(163,11437526295343385714710),(165,520010942184143745670125379492119543398444),(166,8855477587509620277361),(168,8855464076711006511209),(173,1581108),(174,11611185204),(177,14765252753),(178,140751246983327),(179,980482363435267818592701521951),(182,2576128491666883062675690609803295),(183,314468810017930061362114166815),(186,13208413752811003355174),(187,15503515783),(188,1144046262251462802),(189,13208949690512576405571),(190,7464808182514804135206361469042733),(191,15369281588),(192,1622175),(193,17181958304),(194,309521584181288422751903064093),(196,7646782895130054720405976321114141),(197,31435797993666801236852741),(198,1315079681447600132),(199,11363757335096324431892),(200,134151425646644),(201,8855477602355510395012),(203,127002720911492),(204,134153036259380),(205,15369281669),(206,16980123831),(207,12282355764),(208,9372031483413855313973),(209,14130777986341253455964),(210,87971467542661),(212,70622499146272974635121726990330511407),(213,20106967047813607058654297445776990225),(214,93091568047717962198982676),(215,32040297616812779986280454),(216,12282355879),(217,136349576364152),(218,12282290311),(219,96768164659336),(220,1310868),(221,8191336262858087596189),(222,127557980176517),(223,869298644213579828),(224,76473819180403598176731188),(226,4464598511229094887480),(227,1044962122311065735),(228,1711437685778194461),(229,106113409286277),(230,134156056076340),(231,14020097521899533074492),(232,127554490237064),(234,1044931879700324389),(235,132504104517768),(236,63473212974265539158703144723340951583),(237,96718677547956825695363104),(238,1116980679055417464),(242,38388006967746290789048373),(244,9445872506202152812694),(245,869295345343234198),(246,38388007003780587916345400),(247,100616455241780),(248,102266259734690),(249,762606125262424594248332877869),(251,77380661434357069687046196),(252,140203907580112),(254,16107708528),(255,16107438132),(256,1786065),(257,120960910098591),(259,765085332285368784425711026229),(265,1387144423049437213),(267,7646782895130054670844387771531317),(268,17114652879),(269,16107626656),(270,139100167577652),(274,8560325178182092259462),(275,1035932929870848134),(276,8486529181490973843486),(278,131953677492356),(281,113945944467105218839371798),(283,1144046262251462862),(285,11806208971939372064785),(288,93091752515155400356765716),(291,314474553374970576210902892599),(293,277331515718263861816842534956),(294,16174686383),(295,10738507828),(296,103363288014900),(298,127005875052678),(299,140752388202656),(300,16712007732),(301,12953460881),(303,8892253969423082332296),(304,38388006967746293205024828),(305,14093884494344268242975),(306,4686036011199792324637),(308,93093892589676127068594196),(311,1098981675117879348),(313,12282388532),(314,12550823988),(315,12013690932),(316,314474553374984089761181302840),(318,96718751551107552250159121),(319,896316942033526836),(320,309519165776233356085137137684),(321,1892535),(322,567611759503734256304188129306130849841196),(327,131956026753228),(328,103914923008052),(329,103365100077108),(330,292173496529775498564542390301),(331,2576165636216287407283723330633784),(332,886463600268635350713087336526),(333,328066765209693651387457369543396536287264),(334,2535603293493341066040609612382237),(338,16174940358),(340,15638257893),(341,314474553079606472410241867796),(343,876598),(344,999907981209788583),(348,127555630973063),(350,1908965),(356,1908967),(357,130870721258093759498174490),(359,132506654998661),(360,13691707527),(363,15570878660),(364,767558489956262898957354778645),(367,93697322508836911886819378),(370,9798992004),(374,5152356033651285831228276227997750),(379,14020088508101261893661),(380,16712114228),(381,127006345191574),(382,633902378470167539337678536756),(383,309520675531379683284700364822),(384,1139543212446818480),(385,132506722295944),(387,122055589675140),(389,104465886789684),(390,1711436586065240093),(393,139100905775156),(394,104465887019143),(395,7084410015748688412725),(396,1974465),(397,9799016580),(401,123315119551120690450546719),(402,93695551342177711003418671),(406,115457101809206639930646575),(408,1080990365144367158),(410,100616052646020),(412,93697654577282623151202357),(413,2576165635309260996649983909732383),(415,16980549684),(416,16443547700),(417,134698496884788),(418,14094442958292463329342),(419,96718234826099056733233197),(422,314471831225602389870454898708),(424,1139514621251829812),(427,100617059221556),(430,12282232968),(431,1720527),(433,1196169),(434,9335178535359261147297),(435,132506520756360),(440,124827125470451857217085502),(441,9150454321262342078494),(442,87421711704116),(443,14093884498193834369086),(445,1157564204669861942),(446,1139542110049198132),(448,10335969332),(449,10738622516),(450,2576168112700718031724217452855328),(451,9731874868),(452,85771907293237),(453,96716463925153882997776413),(454,125906363392052),(456,34897343597550057887119129673395410492580658888748),(460,950348591616016516),(469,819740897712709653),(473,864795044049289269),(476,16175128711),(478,14899863687),(479,9372044968368912105524),(484,139099228053556),(485,12282282131),(498,139098758209588),(501,77380587593326032367927348),(508,933444573054567718107344601165),(514,21104030033901641661387213545088237624),(517,1153057854787395704),(527,16107044928),(530,139103053602978),(533,140754603065563),(544,896305396825899153),(547,13893157047),(549,15503843511),(553,14093884494345342033979),(560,72846340902928490846814272),(563,4464580473187998277652),(570,77380587624862776913297528),(581,126035018123768025208995866),(582,140743864459297),(584,87971467427892),(586,10804756496),(596,32039153918684608174850087),(603,21103847425351937794003856275733217300),(616,77380107883403426246033438),(634,1818759),(639,15436906723),(661,115759001155155279460483110),(687,1794198),(702,7708107968796210795440332832440365),(711,114861087508177387602190381),(721,116009349562505),(723,127557241856162),(728,108313439338637),(729,108203030288100962167349295),(739,77380144848943670346776751),(745,1144045712428351662),(757,1693419988264484920),(766,2576165636215955190226369040875551),(767,1720444882952634419),(774,1026940575633997924),(776,127243944051482240049889330),(797,14020088513050138124341),(813,299616552193046385068060434461),(816,2576175539735826751410799204630559),(830,12953313416),(838,1720479),(839,2535600816101920712779843645120541),(850,933445177517486532621052477519),(853,1720444884026638398),(854,314470018906806646048475709472),(855,2576165636215955190224169480749087),(875,11843381719552337100862),(881,1787965337157812228),(883,1751958533056086060),(884,1823994134176776196),(887,1878069767848763421),(889,3547445),(890,124826092412252981700476978),(893,14020097521898996146268),(894,111225861422538290530746416),(895,3547421),(896,3547423),(899,119860459266210),(900,9445872508952140120269),(903,1783483730447679532),(904,14905446628856040955950),(905,1842030525603495980),(906,1876103),(914,3383607),(916,1139543212446761136),(917,16980517021),(918,3547447),(920,1044960471164297352),(921,3252551),(926,3547457),(927,3252569),(931,8486529173794392449040),(932,14610298737421724516418),(934,1026900988382969956),(937,3416405),(942,1143994578694602878),(945,1139544861311721650),(948,3416421),(949,3449189),(950,386578382959305066761281567924922548912145),(951,140204713058511),(955,3449191),(964,124826276857169123924820030),(966,3481969),(970,911231467998003576728762228781),(985,140204713033950),(987,9224471041622993944754),(996,1117012568181407864),(1005,77078245444448234050519202),(1011,139648111247486),(1012,1466527),(1028,107598678099293235598630980),(1038,981897982156128310),(1051,126035018231857714196570165),(1054,14899667091),(1056,314474553190286936850955493405),(1060,105016045478050),(1068,314474553374930038865783070751),(1074,76775644847480476873769104),(1086,1892571),(1090,106113676853276),(1111,9298194966416557285481),(1116,9298240003512342618217),(1117,2454463750953809455402135918673952),(1122,262470492037476332793191841836),(1127,1116972980930379896),(1130,140204712886432),(1134,999920077514194972),(1140,10805051420),(1149,14093884496544365289527),(1152,115457101795695841719599151),(1159,96716463916146683877253149),(1161,8855473083358559150134),(1164,14093884498194169839678),(1165,14093884498192558907423),(1166,14093884496544566927454),(1167,2353039321721917269672125079879748),(1168,3416445),(1171,141303418421312),(1172,1148557007965962402),(1174,3383679),(1177,1695894),(1182,10671538312),(1183,15504023718),(1189,2072825),(1194,82472499413022),(1197,128105990357056),(1198,8486529194685113376822),(1201,1017919075747627062),(1209,14093884498194169970750),(1211,14899396743),(1213,38388007003775639510040632),(1214,14093884496543291547703),(1215,17113989255),(1219,20106967047816328580607980009158869009),(1221,2040049),(1224,3023207),(1229,38388007003775639375806520),(1230,1892499),(1232,109412279795844),(1235,104465886789779),(1237,112713230516357),(1238,127557107761288),(1240,3416373),(1249,1153060608667254963),(1250,12282232967),(1252,3449209),(1253,139653412757623),(1256,17114554566),(1258,3383655),(1260,116010759012502),(1267,8855464076159304409142),(1268,1144045712428294318),(1270,1139543211641143441),(1271,8080394567646404829328),(1274,10134519838),(1275,130870389230212331186946065),(1280,314456417236916848212670988320),(1285,10738647185),(1286,10738720903),(1288,21104030021515892747557267085877198886),(1291,96718234826099057001496593),(1294,2535603292888287675761057946026020),(1297,2535581005434108737882547497992209),(1305,93696104730989123407880230),(1307,11437553318590417379366),(1311,14020097521899197399100),(1314,8855464076159572877366),(1320,2535603292888877994092713793224736),(1327,7708078258235267946310986071711794),(1334,14093639703),(1336,6247435289318091103689826774720532),(1341,1310855),(1342,14020088513050473570349),(1344,7084252354570109820981),(1347,120960239009951),(1348,1144019871287582878),(1351,14899790007),(1354,13289054355),(1356,4828269243116819972885765104556769432370823174),(1361,7342628397935618048132),(1364,1080990369707925609),(1367,11208491143),(1369,14899888311),(1377,140753663287456),(1378,140752186507421),(1379,10738704517),(1381,11437553318590417379350),(1383,12282380454),(1384,10738647173),(1385,38388007003778938716012600),(1397,1139547059999326328),(1401,17114382486),(1404,9371810785588952809630),(1407,14899970193),(1409,2040037),(1411,2576145825245948775514051426123793),(1412,115457101755155197461012511),(1416,17114480790),(1419,111225861422538290866479152),(1423,15503474847),(1426,14094557334),(1430,10738622600),(1431,1076464776828543126),(1433,9297978754048064987190),(1439,14093884496544566927422),(1449,16845947030),(1457,9371981942711529709673),(1468,14020097521898996146236),(1471,14020088509750529458235),(1474,1148557009375445182),(1489,122058072965270),(1492,14093884491596093440062),(1496,14093884494345342009403),(1498,269899643983874462139260510214),(1500,11437661439067005837365),(1501,314474552710676099483480530992),(1503,96720596288596104649867319),(1507,127558852673672),(1509,2576175539735826751410799204818976),(1513,96718751587136349269319728),(1516,15503966358),(1517,1044960471164190852),(1521,1080995317645164735),(1524,314471832996512338944708681748),(1549,107598678099293235598630948),(1552,14765645984),(1562,13872496543862660833336),(1568,139104395968732),(1571,36574359983910066288353336),(1572,122060555919505),(1573,21103948896836493291803338118088876061),(1574,8486529200182671515712),(1576,10738647061),(1582,8855473088856117289024),(1584,8855464081656862548032),(1592,132506722009224),(1595,1695879),(1596,16175112325),(1597,1080995317645107374),(1601,96718751334932021088878623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c00e807f0019 0x4c002889c80ff 0x1043ff40058106 0x16c0308129103e) (w 0x1cf400980830996 0x20c161865d0f46 0x1fc002865100a2 0x4c4584005803a)) (q (w 0x18bc01b8083000a 0xde0b58490800b 0x74009809f1551 0x6da002c083000a) (w 0x89200ec2b31092 0xfa020c1d1009e 0x5201fc0050d96 0x194444b404f89aa))) (q (q (w 0x18c00440618c9e 0x1401f86c90baa 0x36c12a8024800b 0xaa427e81c7020a) (w 0x3e35f800e8013 0x1ac16b83a7032d 0x24fc0bb83b50592 0x8644d6828e807f)) (q (w 0xed4164806b13a2 0x117c025839880c7 0xed40888af3037a 0x80427c404b90fa) (w 0x12e164804a80ff 0x1600280858106 0x18e36580a100c5 0x1af40fb842b0029)))) (q (q (q (w 0x8fc46240938ede 0x2861c3809c813f 0x77c1a78b2f0fb5 0x1aec63d82b081a3) (w 0x187c06882bb056e 0x9d413b811481a3 0x9c422d86f481af 0x3a60ad888e81cf)) (q (w 0x13a075c0db0615 0x1af45c2876f03ee 0x180c3008a5e809f 0x26c449089c90cba) (w 0xbac1b487370e72 0xb8c5bf41078c5e 0x4460ad88a8821f 0x223a08ac2eb1439))) (q (q (w 0x196a094c2c50582 0x18c440f87ff05d2 0x20c06882b6828b 0x8b44d382e481a3) (w 0x5de1758a8082bf 0x65605980b90eb9 0x15e42ba88fb055d 0x5240808362832f)) (q (w 0x52627d818a8203 0xca43928bb906e1 0x71e1fe80988387 0x8020e8c6d706d5) (w 0x2cb417241d38abe 0x1ac5638a7b03bf 0x113c54341e182d6 0x79e496897283c7))))) (q (q (q (q (w 0x133406a81d309e1 0x1120fac16b03a7 0x1b4423a84f30892 0x196032825e83f7) (w 0x227a102cc51096d 0x55410282bf066a 0xcbc0d980650fbe 0x132c022890b0016)) (q (w 0xbac410816b0976 0xe425f8bb480cb 0x280408c8a5103a2 0x9ac15f86550256) (w 0x11740aa8ab3113e 0x1f243ef866f065e 0x10fc22484551216 0x19427984f10d8e))) (q (q (w 0x18f40fd890905d6 0x7d4410816b119a 0x282a01cc01f0936 0x11400581b302d6) (w 0x19600f849b03ea 0x25f433a891b0131 0x1ab439a85b5125a 0xcd444f82bf06de)) (q (w 0x1943ef8155048a 0x242c1fa800b065e 0x23dc25d84cb008a 0x20840b58117119a) (w 0xe4481849b03ea 0x12fc0e34065803e 0x16bc58485df090e 0x2645ec88ec8133)))) (q (q (q (w 0x24b43c68acb0186 0xdbc39a873b0e4a 0x31243ef8155048a 0x1a8c19786dd0d06) (w 0x45c46688f706c2 0xe448181f51042 0x194278843309e6 0xec44f82bf0936)) (q (w 0x23b201cc01f02d6 0x30c17f86570096 0x55404a80a501e2 0xbac31b8c490fbe) (w 0x16c46a83631212 0x227c01c83271216 0x7d441080650076 0x20c00f849b02d6))) (q (q (w 0xee54483168073 0x25a025c4a51211 0x174c44f85f30472 0x227a032c63d056e) (w 0x8e42998097159e 0x19409185f70bda 0x18f42cd89c303d2 0x30c06d810c80cb)) (q (w 0xecc01d8065012b 0x138c410802d065e 0x13242668045029e 0xd8462081fb0da2) (w 0x282a01dc6a31002 0x21940db406582e2 0xaec1e5818706c6 0x26c408285ff051a)))))) (q (q (q (q (q (w 0x1cd439b88ed125a 0x1943ef827d160e 0x18f404a812b113e 0x240c35182e906c2) (w 0x208419781530976 0x14fc0114097899a 0xc4432873501da 0x3d449e88ed142e)) (q (w 0x41456887df063a 0x19415b8363034e 0x20f43128ba31546 0xd84095889f1566) (w 0x11fc48186a305d2 0x11443ef40998106 0x2640a7815709e2 0x2b404b863d012a))) (q (q (w 0xe4400849b0076 0xe4400804b003e 0x113c0fc40ed803e 0x3c2138be2821b) (w 0x132c3d980551252 0x242c0258083021a 0x7c01c880101da 0xbec068400f8936)) (q (w 0x12e25f88c48073 0x200202ac05f0365 0x5cc0dc84a503ba 0x3c45981131212) (w 0x157c00a400f803e 0x17c02940d19266 0x3b604181f080a7 0x1c1a086c08306a1)))) (q (q (q (w 0x20c0e041198106 0x6e60418b1e830f 0x169a0e0c08307d5 0x20c2d141c78106) (w 0x7a6041884883bb 0x6ea0f8c0830881 0x20c13f41bb8106 0x7e6041842483eb)) (q (w 0x4a102c0831341 0x20c0fb40138106 0x76041801c83ef 0x24a0dfc083037d) (w 0x20c02740938106 0xc0408c8728809f 0x6da041c6d10282 0x1db40d387df04b6))) (q (q (w 0x30c0568031055a 0x27402f8ad101f2 0x246c48084bb097e 0x23dc13583370caa) (w 0x6e44108173119a 0x24b43da86ff0e5a 0x242c33786890f52 0xbd4007890300c6)) (q (w 0xc608989090c6e 0x19f41bb83371041 0x7243d4806b125a 0x60a031c89f1166) (w 0xc447641838d96 0x242c10d889f00c6 0x44c0b989090306 0x1f7a018c9031166))))) (q (q (q (q (w 0x55c04b8aeb15fe 0x25409589091266 0x2b431e890303ca 0x1c3a031c03105d2) (w 0x43c17b84830e7e 0x18c485800d1212 0x240c47b800f064a 0x1c9415f826b0c7a)) (q (w 0x84c37987b50e32 0x2082031c8010062 0x23b41da8181121e 0x84c4d8873700c6) (w 0x200401882e9057e 0x13c40a7809880c7 0x95a04bc09715d6 0xcbc25d882102c2))) (q (q (w 0x1ea44968b3f123a 0x242436e81c90cde 0x18f448186a3012e 0x288a04bc361015a) (w 0xe447087df063a 0xd7415e814f02e2 0x3448484cb1206 0x110c58881dd07b2)) (q (w 0x25fc02d82e5074a 0x25c48580db01a2 0xc4174800f11da 0x36c06884431266) (w 0x2004031889f0506 0x29c05580068063 0x66c28b400784d6 0xb9430b86210052)))) (q (q (q (w 0x13241de8b25107a 0x3f40ec403981b6 0x4f4046405b865e 0x16c41084cd02c2) (w 0x47407d806d00de 0x1ea437f892d0236 0x23340078a3f0f6a 0x18dc3ef815705d2)) (q (w 0xea007c801015a 0x170403c403b95d6 0x18e18c803080b7 0x254499803b0061) (w 0x194007403b9002 0xec4848801012a 0x23b448580631166 0x233a007c0310026))) (q (q (w 0x3c4ce83b9059e 0xd8a007c031089e 0x4e07b80f30166 0xc621e83b10549) (w 0xee06380c50dc5 0xa9a007c1e1001d 0x1ed43968a99018e 0xafc1358655147e)) (q (w 0x4a031c2eb064e 0x114c254406f82d6 0x2360f8847c80f3 0x3a04ac6530085) (w 0x404078400f803e 0x14e05c8052812f 0x2c204cc2bf0555 0x1d2053c637094a))))))) (q (q (q (q (q (q (w 0x44c4594075857a 0x11c0d740ab9212 0xccc09a82ca8163 0x1e8c171826d04c6) (w 0x3c3268799125a 0x1445140c78cde 0x3ee00288f081e3 0x2092080c0051219)) (q (w 0x1445b410f800a 0xb1431881ac826b 0x4e416c413d801e 0x1cb41948acb12fa) (w 0x19743cc892d0f46 0x3c162864d0c62 0x18c40f98bd28273 0x60e173800f058a))) (q (q (w 0xbac3378139031d 0x37c13d81ea8273 0x6b60ce88e28337 0x4020d7c06911dd) (w 0x2c451b41c98226 0x2f1a058c00f0652 0x77643e81d98402 0x241a0f2c00511c9)) (q (w 0x72409a41eb800a 0x1aac30280768393 0xca40cb88fb0296 0x7c6002880480ef) (w 0x24720f9c3911151 0x24b453e817b02de 0x1e641fc892113aa 0x15140f6865d0f36)))) (q (q (q (w 0x193431885d50b5e 0x92a0b7c66f001e 0x12fc4d8892101ca 0x1cdc1fe849d08d6) (w 0x320c528866103a2 0xb14337864d0c62 0x5e2072c32f001e 0x29a01ec237007a)) (q (w 0x31c44b187f9073a 0x13fc026831900d6 0xa7c29f828311d6 0x157c0d08014809b) (w 0x23ac35180db0072 0x3c026800901f6 0x20406840398a7e 0x36c0e386d1089e))) (q (q (w 0xa0c00288ef11d6 0x22aa026c53f001e 0xa0c0a880818632 0x13401c80db058a) (w 0x20447540a7801e 0xe416280a70012 0x2aa2004c00f009a 0xe600785d50506)) (q (w 0x157c06882010115 0x2401c80db00d6 0x1ebc0e740098a7e 0x140c28384650c22) (w 0x2f6a01cc2870512 0x1ac1da887d037a 0xbac01c404d8a7e 0x9ac318866f040e))))) (q (q (q (q (w 0xe6194800f0582 0x2b417482390699 0xe445781af0106 0x18444b83191156) (w 0x13407d88d911d6 0x2429f800f0c62 0x342026c03f0073 0x1ac00b8367019e)) (q (w 0xe402688eb0117 0x14fc03581dc8073 0x176409980b0809b 0xd34392892d047a) (w 0x2b4174871917d2 0x29e00786310426 0x26423580a900c5 0x18e00780350c62))) (q (q (w 0x3641b181cb05c9 0x3ca009c013019e 0x14c0b580a513ea 0x1a43fc809900c6) (w 0x3ec47380a7035e 0x175400488970582 0x3c01c854711b2 0x1d40ef4009809a)) (q (w 0x2462e811302e6 0x13446c806b0e2a 0x3c01c85d50a8e 0x48c03583028013) (w 0x47c00382408073 0x11c13586f3006a 0x19743d1872d0652 0x1e0078631058a)))) (q (q (q (w 0xb418082dd177d 0x246c5368146809b 0x3c3468811066e 0x2284089888e80a7) (w 0xe2c00587fe80c7 0x207c18e8193002a 0x276415d83cb0abe 0x112c08280db0372)) (q (w 0x762005c00f058a 0x157c034c06b0592 0x2c44e8acb0186 0x19743d1873d0e5a) (w 0x7ac3268631058a 0x9541ae400b801e 0x1cb419c4099938a 0x197425d87a3013a))) (q (q (w 0x2274160833710b2 0x24140dc881f0132 0x2c458811302e6 0x18c401c81eb0c9a) (w 0x2062005c009001e 0xc7419782b70fd2 0xba40d5409981b6 0x1f6404c8217035e)) (q (w 0x197401a80db00ca 0x144e58631058a 0x1c0d74099801e 0x1bcc04c88970272) (w 0x18c4162865d0f46 0x144e580fb0012 0x23ac0408099801e 0x21f4034400b8016)))))) (q (q (q (q (q (w 0xa12040c09900d3 0x1a9417182f30b6e 0x197413c84050f36 0x3c32680350c62) (w 0x23bc2c2866f11ce 0xb04198409d8226 0x23644558173013a 0x24007808100d2)) (q (w 0x3ea004c00b0baa 0x26007800900d2 0x22040c265001d 0x5cc198409d807e) (w 0x4c33787f900e6 0x22ac089817311de 0x1754007809d0132 0xfc07d400b8016))) (q (q (w 0x26004800f0016 0x22005c1690025 0x754508403f8a3a 0xb043378631022a) (w 0x266175826b001e 0xc8c063857d0e25 0xd4318832f0bfa 0xbac00782c50cde)) (q (w 0x1e6c49087a30e7a 0x1a241fe832f12f6 0x19bc31d863105d6 0x2763cd8921001e) (w 0x69415280b30409 0x24140b5844f01e6 0x62c46f40a79006 0xb9438887150dd2)))) (q (q (q (w 0x69405280b308ce 0xd40b5872b01e6 0x2c6135800f0252 0x4bc0a0870900f9) (w 0x29c05881450da2 0x24cc03b85ad0a42 0x60c003892d032e 0x6a451b86f30e7a)) (q (w 0x11c3d089d504d6 0x31409880c30652 0x70c3d1872d1596 0x4a4318865d0f32) (w 0x3c01f80051396 0xff40e2407d8012 0x19d4462839f08e2 0x62c374845b01ce))) (q (q (w 0x119c09e80010e22 0x1dc05285b90a42 0x1e6c3a9803501e6 0x1cf40c1892d032e) (w 0x9ac0d48a370de6 0x1e843cc89d50012 0x2b2c0618329008e 0x18c432e87a30e5a)) (q (w 0x1c03e81370252 0x3c01f80051396 0x312411d87ce8003 0xd1c22984bb0952) (w 0x16bc58487890046 0x1fbc25a872b113a 0x1e8c39e811f065e 0x19743cc892d032e))))) (q (q (q (q (w 0xfc00289cb0c62 0x91437e4007801e 0x13c43e7837b0866 0x13340fc8aff0136) (w 0x1c407818102c2 0x18c432e87a10f1a 0x3c01f80051396 0x4a400088a10012)) (q (w 0x101c0084001801e 0x4bc01883d908c2 0x504003c06b089e 0x22d419d88b1124e) (w 0x3c01f80050012 0x7e42af82028023 0x20440c0816101aa 0x444788b50022))) (q (q (w 0x1ba2000c00f0252 0x1c5438881e50292 0x3cc052819508ce 0x1447f8129006a) (w 0x3c078826b026a 0x11c06180c502d6 0x9ac1928327054e 0x84c0f8872d0012)) (q (w 0x19743d186f3026a 0x144e581290c62 0x3c00080f1007e 0x440e9810e8023) (w 0x84c0f884b502d6 0x407881350202 0x18c432e87a30de6 0xfc00289cb0252)))) (q (q (q (w 0x4dc0e94001801e 0x2740c2849b101e 0x4e4175832d1336 0x1e6449687a30de6) (w 0x144e586310cba 0x46004800f007e 0x148441b845700a5 0x1cb419b8a3312e6)) (q (w 0x1e6c3cc892d0f46 0x144e586310cba 0x11e337800f007e 0x354266855f0375) (w 0x23a402388110302 0x4444786ef0fe2 0x248400081270012 0x4a4318865d0f36))) (q (q (w 0x3c01f80051396 0x163c01d81668023 0xa9c0ed810701c6 0x1cf401a832700ce) (w 0xbac3cd89210ed2 0x2a4396826b064a 0x1e8c379818f015e 0x144e586310cba)) (q (w 0x25a01dc00f007e 0xb6406a84cd063a 0x2940b5803b021e 0x4d4109818f03e2) (w 0x24000801101e2 0x19743d1872d0de6 0xfc00289cb0c62 0x5a000c00f0252)))))))) (q (q (q (q (q (q (q (w 0x22bc45c80a7019e 0x40048545007e 0x4641524011801e 0x1b4422783670282) (w 0x7843ff87f70077 0x15142a1806b0022 0x11e00780010012 0xba40a980ad0255)) (q (w 0x11e0078631008e 0x12d439581d3103d 0x6040fc81e280a7 0x4402987e50ffe) (w 0x3c00080090a8a 0x34c2d84011826e 0x27bc11c8227011e 0x58400a834d0212))) (q (q (w 0xc463880ad01aa 0x68400b8715089e 0x18c445788b91046 0x3c29f8005007e) (w 0x14e03582e9022e 0x1f74499801902c5 0x2b2c04180c3103e 0xd3439281570472)) (q (w 0x84c05687190256 0x151429f863100a6 0x44174800f0012 0x502008c001008e) (w 0xd9c018881d06f6 0x2574489854500d6 0x3c00888971142 0xea008c001007e)))) (q (q (q (w 0x22d46268c5d00d6 0x4007803f0022 0x3440d087468023 0x11cc0aa8477011a) (w 0x113c152829b09e2 0xbac0078005007e 0x2b1403f403b82d6 0x19640b5803b0dba)) (q (w 0xee341800f000a 0x540a784c309e1 0xc4227836701ca 0x126c01d87ff0fee) (w 0x1ac5dd82390132 0xca4175853f006a 0x3c00485450a86 0x1cd428f81e68077))) (q (q (w 0x272c01d838b052a 0xbac007803f000a 0x5201dc0090652 0x237411484c306ce) (w 0xfc007844f03c6 0x1ffa023cc2100d6 0x207c0b284d1158a 0x26424d80470dba)) (q (w 0x196409b8bbb0472 0x1a0c29f8005006a 0x1ac00780090a8a 0xec007866f00e6) (w 0x44000800f0252 0x130c067847a8077 0xc440e845d002e 0x2574489806b06ce))))) (q (q (q (q (w 0x4007803f0076 0x130c09284f0802f 0x11843f8816b089e 0x1ac018836700e6) (w 0x5c4478c4d18ba 0xfc00780110cde 0x11ea008c0010a7e 0x117463c84c30fce)) (q (w 0x7ac1b38031002a 0x23c45b1854500d6 0x1401f80010022 0x69c0eb4001801e) (w 0xcdc19d8a33083e 0x19743d1872d06c2 0x144e582c10c62 0x46035800f007e))) (q (q (w 0x19f444280130fc9 0x204411401380d6 0x4433e80130226 0x107a008c00900d6) (w 0x442a280138632 0x460048361001e 0x7c4252868f0025 0x2400881c90016)) (q (w 0x41b0800f006a 0xa04231829c8023 0x1d444a82ed148a 0x129440780c102de) (w 0x3e459681fd0756 0x272c03583190cfa 0x5cc44c803f112e 0xd84031866f0226)))) (q (q (q (w 0x1fbc00780051146 0x600880010016 0x2e404482050191 0x1ac07a829f0166) (w 0xb43ff400b81b6 0x1abc2fe824505ba 0x200c24a80d1058a 0x36c00786310fe2)) (q (w 0x2c035835d029e 0xb1408f40118002 0x1b440034013801e 0x69c2958ba8800f) (w 0x2a541e5831d075a 0x144e5808902be 0xe2414f800f007e 0x16bc06d806b01ea))) (q (q (w 0x5e000800b0012 0x19d433b8435013d 0x1c43ca85db162e 0x10441d6895b0b06) (w 0xa401589ab07b2 0xa7c1578035002e 0xd740b887d101ea 0xfd42af820100d6)) (q (w 0x1e1c3b385af01a2 0x2400788b1012a 0x1c4a00bc00101b6 0x160c3ca8b17047e) (w 0xf6420882c712b6 0xa401582b706b6 0x20f418386250362 0x12ec1918ab31746)))))) (q (q (q (q (q (w 0x2543b38787002e 0x643e8820107ea 0x34400388b11266 0x4c45a81710abe) (w 0x1401f80350022 0xd7414f82af001e 0x36c03580f50712 0x4c4000800b0012)) (q (w 0x18c416285fc800f 0x6840f94011801e 0x22c407f80fd00da 0x24b4021811b023a) (w 0x1f441fa86ff13aa 0x5c406887b50f52 0x443f884a5061a 0xd4003866f02ee))) (q (q (w 0x3c01f80051396 0xd740a7829f055e 0x36c03580f5014a 0x1e000800b0012) (w 0x1e8c15b86f304d1 0xba445d865d063a 0x1c09b8955058a 0xd7407a814f014a)) (q (w 0x144e5863100d6 0x406d800f007e 0x29453888ba800f 0x18c41ae80f5029e) (w 0x36c01f80051396 0xd8c00782c50002 0x1e8c379800104f6 0x272c31882c50cba)))) (q (q (q (w 0xba4007803f000a 0x55c03287e28017 0x2c15b831d1176 0xb140f081f105d2) (w 0x272c3188007026a 0x36c007803f000a 0x139441e40078002 0x101c554874d0bda)) (q (w 0x6c44f483a30066 0x9407a89ad07b2 0x34415c820106ba 0x14fc002803f00d6) (w 0x150c00080db0abe 0x1e003800f0012 0x40b9806b06b9 0x30c1b84001800e))) (q (q (w 0x16bc19487990466 0xb9402f8224800f 0xf2405d80268013 0x4149400b8002) (w 0x4600080b4801f 0x632009c0010179 0x417c40178002 0xa6000833e804b)) (q (w 0x9ca015c0010681 0x414840338002 0xfe00083128077 0x962021c0010685) (w 0x412840478002 0x17e000810c80a7 0xdca031c00106ad 0x41ba40658002))))) (q (q (q (q (w 0x1b6000837c80cf 0x9ba038c001049d 0x41c040738002 0x1de000838280eb) (w 0x61a03ec0010719 0x40f7407f8002 0x22600083be8103 0xf22046c00105f9)) (q (w 0x41f2408f8002 0x25e00081c0812b 0x14204cc00103e9 0x40ff40518002) (w 0x27600080b68137 0x2fa04fc0010175 0x410e40a58002 0x2a6000817e814f))) (q (q (w 0x662056c00102b5 0x409f40af8002 0x6e000801a8163 0x67a059c00102b9) (w 0x40c840b58002 0x2e600081cc816f 0x40a05dc00103ed 0x402c40bd8002)) (q (w 0xde000803680b3 0x50a05fc0010199 0x402e40c18002 0x30e00081be80bb) (w 0x442027c001009d 0x404940c58002 0x31e00080e88127 0x3aa050c0010141)))) (q (q (q (w 0x406b40c98002 0xaf438a80088003 0x26054802b016e 0x4407940cd8a3a) (w 0x283403880cb05ca 0xbc40a98bca8197 0x32a068c635094a 0x1401e40cb82c2)) (q (w 0x22c47580911206 0x294172408b819a 0x208c08988108123 0x3361948246814b) (w 0x175401ec03d0011 0xdc2069c6a30116 0x35e194872505be 0x382043c0871211))) (q (q (w 0x3fc24540e181fa 0x19d425e849f08b2 0x1754002803c81c7 0x214004403d8116) (w 0x26069803d1216 0x5ac01b805501e5 0x55c50b403d813e 0x26581800880ab)) (q (w 0x22e193815306dd 0x16bc3c480790045 0x2dc1724023925a 0x24054802b00fa) (w 0xc540f481b68057 0xcc0158057036a 0x2600480bd0152 0xae4ea892d0295))))))) (q (q (q (q (q (q (w 0x227a03cc3331761 0x3ba03ec64d0caa 0x27c0ac80b10636 0x19e06a808f00ce) (w 0x164057820517b5 0x23e097800900d6 0x4400982050e61 0x24097806b01ea)) (q (w 0x2de00982e48153 0x36c03580f50022 0x2cc07640bd80ba 0x4403a800f05aa) (w 0xb92008c05905ca 0x66c17240758162 0x2ce02e80b30162 0x42048c09d0121))) (q (q (w 0x17406480b500be 0x22606d8088813b 0x4bc39e804d0c19 0x18bc32e87a30062) (w 0x44c45482c30caa 0xc600486d10282 0x20c047824d00bd 0x237c01480310a7e)) (q (w 0x252c47040318012 0xb92018c0090062 0x17c009802d05a2 0x1a8c05f80b50112) (w 0x111c00c408f8052 0x2d404480970132 0x25e36880290d46 0xc444a81ad011d)))) (q (q (q (w 0xc600488df11c6 0xedc02080cf00e9 0xa94097806b0152 0xa7c28e8041889e) (w 0x1fda03ac00911be 0x6e440b80d103c2 0xb0c03a88d90012 0x237c062898b11c2)) (q (w 0x2252018c0090062 0xc60048031017a 0x2c62080010259 0x29c04f809502d6) (w 0x625a8067007e 0x2bc00a8c7705c9 0x504014802d00b2 0x644f6400b8da2))) (q (q (w 0x53c0aa8ac30f86 0x2c16e890f1176 0x19743d1873d0da2 0xd944bb402d8002) (w 0x36402b834501ee 0xb7402c80af05ca 0xa401687ff0cb6 0x19743cc892d0652)) (q (w 0x432680310c5a 0x15e14f8040807f 0x19e07b8ad10635 0x16c091804d0029) (w 0x207c36880570282 0x1e8c39e80cb007e 0x1934018862d0cba 0x934041403f80a2))))) (q (q (q (q (w 0x13629f800b00be 0x150c026806911d5 0xfe0288031007e 0x1fbc40782dd1895) (w 0x193404b800b009a 0x2272026c0cb0002 0xc4316804d013a 0x10201fc051007e)) (q (w 0x10614f80398072 0x1ffa026c0bd0071 0x32c40f80d103c2 0x15c05e889c80af) (w 0x171a01fc03f009a 0x1b4400c8695087e 0x6cc07a401980be 0x1b40db80b10076))) (q (q (w 0x166c18085f30172 0x7ec620804509c6 0x2c02f824d0032 0x10c4a589030da2) (w 0x344400400b80a2 0x66065803d1042 0x2e401b80d10ffd 0x940858047103e)) (q (w 0x2102012c0cb0032 0x208444f88010036 0x7c00dc0cb007a 0xc40058633004a) (w 0x104458400b807e 0x223a012c00b015a 0x2c0568025017a 0x1fc08287b68017)))) (q (q (q (w 0xb9422f80df0796 0xcc02e80c100e6 0x240a012c0090052 0x2be40084031803e) (w 0x4602e80c9016a 0x4201bc2a100f5 0x1a8c01c8011815a 0xb0c44e403b8196)) (q (w 0x2b406580111162 0xc401d800b0d46 0x2b43f8400b8076 0xee05688ac8063) (w 0x6ba01fc0ad1165 0x18b432e800700d2 0x1fdc40087ef0a8e 0x2403e800b03c2))) (q (q (w 0x151400385ea8083 0x10e004800b11c2 0x2c2a080071869 0x1cd430480d6808b) (w 0x1f7c122808b070a 0x1754022809b02e2 0x15042d78153065e 0x2362021c0430016)) (q (w 0x261a022c00900d2 0x5c447687d90c5a 0x2c2ea809b00d2 0x23b2023c045065e) (w 0x2c023854700d2 0x5c43e74045808a 0x257404d8639130e 0x14740218895113e)))))) (q (q (q (q (q (w 0x1f400585d5008a 0x1040048153065e 0x1c03488188083 0x20844078547186a) (w 0x10403e800b102e 0x1fe2003c0cb0012 0x2c06681e100d2 0x20040b5840a8083)) (q (w 0x175434186dd0082 0x10635183610016 0x25ec4cd848d1175 0x10c0348aa88087) (w 0x2431a800b0baa 0x1b7402082f10032 0xd8400585d50d06 0x1c03e83290d46))) (q (q (w 0xb8417782848033 0x9e42db85b50f36 0x18b42a384050cba 0xabc44a889f148a) (w 0x2403e800b0baa 0x1e00380350032 0x2a3c5a98365155d 0x17c009809905ca)) (q (w 0x2d404480bf0102 0x4e01486a301b6 0x1fda00cc00706c2 0x16dc2da879b050a) (w 0x17ac17882e105de 0x19340a8804315a6 0x18d4037831d0036 0x2c2ea80db0192)))) (q (q (q (w 0x1b740288009053e 0x1c14f82af0032 0xd8400585d50d46 0xd92003c01f006a) (w 0x81406c847f16a6 0xa4057805905ca 0x1da43c687948033 0x1cd439b873b0046)) (q (w 0xb7402f836d0422 0x225c3e782450032 0x225404d806902e2 0xcbc00585d513ce) (w 0x2406582c3101e 0xabc3f7880f02a6 0x14400380cb0586 0x1e340be802a8037))) (q (q (w 0x1cdc39d84bf0ed2 0x285c58382110e6a 0x17c2d7854109f6 0x6447687df05ba) (w 0x175404d806902e2 0x32c41088f70016 0x8e00488e10c72 0x1dc03380710365)) (q (w 0xca40a980228057 0x6c44f88011042 0x32c0f0807d00a2 0x1f3c25d80a08037) (w 0x24b444b80551232 0x1ed43d482610e7a 0x2ccc4078b79065e 0x2c2ea88950fde))))) (q (q (q (q (w 0x8e00486830196 0x2de43ef89f70f69 0xac178815302e2 0xca447088011042) (w 0x32c00d80230586 0x1f4003800b03c2 0x32c00840078012 0x1e00f86a3000e)) (q (w 0xa5c03c80a30095 0x16bc27d85b30f2a 0x24b44ea879b0ed2 0x19743d0878d0f32) (w 0x18b4326800b0a8e 0x1a44554011866e 0xc407180110037 0x44c06580011022))) (q (q (w 0x1e6c028803b006a 0x193400585470cba 0x600480c50c5a 0x4063819d0025) (w 0x22a2000c051007e 0x4600488e30226 0x1c028894b0001 0x1b9c38180168003)) (q (w 0x2c2d781748027 0x26ac1af828e802f 0x53403980530c2e 0x175443e83b5152a) (w 0x3a011c0330016 0x23a404f8077004e 0x9e3f8800b0baa 0x197413c818905ba)))) (q (q (q (w 0x22a44568c610b0a 0xc00580070baa 0x24000862b0c9a 0x7c01f4003815a) (w 0xbc4544035800e 0x22ca01dc00911c2 0xc01a4041803e 0x2400380c48007)) (q (w 0xb740568026806b 0x18ac2a3858504f2 0x311c32e81890016 0x18ac01a85850a8e) (w 0x2c00080070c9a 0x9e001829f055e 0x1241d0817d0025 0x16bc27d85410666))) (q (q (w 0xddc09d8c1b0ca6 0x24b43b5878d11da 0x1ebc3d8802313aa 0x200425286fb0f52) (w 0x2cc061800f0122 0x174020802f00ca 0x1614319829f055e 0x9c00580070076)) (q (w 0xa62000c0010006 0x90c3998b171322 0x4cc25f88c50e92 0x22b4452864d1752) (w 0xcdc00585af000e 0x1e5401080128007 0x3843c68c1b1012 0x2c3dd87bf0ed2))))))))) (q (q (q (q (w 0xe7c48f400f8c5a 0x2ea425e8003086e 0x22b43168547001e 0x13ec00585af000e) (w 0x4cc0b64003866e 0xcdc00585af1752 0x5c1918036801f 0x1c0407087770e26)) (q (w 0x3c3e087bb0f7a 0x84400185890b0e 0xcdc3e882dd00be 0xc405281710032) (w 0x223c0f080cb0136 0x44000800b0baa 0x1c45a88ad114a 0xd8c058801c8003))) (q (q (w 0x18c1e582b5045a 0xcc012805f0362 0x22d400585d50002 0x2b4003801b000e) (w 0x21c4a580aa8003 0xdda000c0070002 0x1a445584a50346 0x32c0188811066e)) (q (w 0x22a4000888f03c2 0x2f4004800b000e 0x7944704001815a 0x7aa001c0010012) (w 0xb0c31c8051005a 0x147403080030a86 0x1e00080f1064e 0x4843f181710135)))) (q (q (q (w 0x1431c80070baa 0x4001854301e2 0x1c0658824800f 0x1d8a003c001000a) (w 0x2ec3588015011a 0x24c02786bd0ede 0x34485400b8052 0x13fc1b0800b0002)) (q (w 0x4004890b0a3a 0x3d406e80b68013 0x137406a84f500d6 0x144003890b0012) (w 0x32c08740078002 0x7840f882f10cb6 0x18cc2a180f10002 0x260008003000e))) (q (q (w 0xe448184a51445 0x54c44f832705e2 0xf440080cb1042 0x2401581710fbe) (w 0xe05e8003000e 0x4001806911e1 0x2144854007800a 0x4003800311da)) (q (w 0x2b445b4003803e 0xfa000c0010006 0x7c0018001000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h20 h42 h44 h64 h76 h92 h100 h106 h107 h112 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3958,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1105 85),(R u101 Z1933 101),(R u57 Z2919 57)⟩,⟨⟨(R Z347 u69 69),Z4043,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1289,(R (R u107 Z2222 107) u123 123),(R u121 Z3144 121)⟩,⟨⟨Z645,Z4161,Z645,Z645⟩,Z1533,Z2541,Z3467⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1654 u92 92),(R u101 (R u85 Z2746 85) 101),Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3978,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),Z4063,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1349,Z2339,Z3210⟩,⟨Z700,Z1556,Z2607,Z3569⟩,⟨Z930,(R u42 Z1732 42),Z2796,Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,(R u112 Z2046 112),(R u121 Z2974 121)⟩,⟨⟨(R Z510 u106 106),Z4091,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1398,(R (R Z2404 u43 43) u48 48),Z3294⟩,⟨Z751,Z1585,Z2648,Z3644⟩,⟨Z985,(R u100 Z1845 100),Z2838,Z3886⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4019 u20 20),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1229,(R u44 (R u42 Z2118 42) 44),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u107 Z556 107),Z4145,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1504,(R u112 Z2469 112),Z3318⟩,⟨(R u112 (R u76 Z810 76) 112),Z1606,(R u100 Z2687 100),Z3752⟩,⟨(R u85 Z1061 85),(R u101 Z1889 101),(R Z2884 u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3962,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z400,Z4047,Z400,Z400⟩,Z1311,(R u37 Z2290 37),(R Z3181 u64 64)⟩,⟨⟨Z657,Z4165,Z657,Z657⟩,Z1540,Z2562,Z3501⟩,⟨Z901,(R Z1658 u92 92),Z2766,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3982 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1158 85),(R u101 Z1997 101),Z2946⟩,⟨⟨(R u42 Z469 42),Z4071,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1365,(R Z2353 u48 48),(R Z3234 u64 64)⟩,⟨Z716,Z1560,Z2618,Z3575⟩,⟨Z954,Z1757,Z2803,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1213,(R u112 Z2051 112),(R u121 Z2981 121)⟩,⟨⟨(R (R Z534 u12 12) u43 43),Z4095,(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,(R u21 Z1449 21),(R u112 (R u107 Z2413 107) 112),Z3299⟩,⟨Z773,Z1591,Z2675,Z3665⟩,⟨Z1022,(R u100 Z1851 100),Z2849,Z3899⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4027 u20 20),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1235,(R u44 (R u42 Z2128 42) 44),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R u76 Z593 76),Z4149,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1512,(R u112 Z2476 112),Z3325⟩,⟨(R u76 Z815 76),(R Z1628 u64 64),Z2691,Z3776⟩,⟨(R u85 Z1066 85),(R u101 Z1894 101),Z2889,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z1957,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1331,(R u101 Z2311 101),Z3199⟩,⟨(R Z668 u69 69),Z1544,Z2588,Z3524⟩,⟨Z920,(R u37 (R u1 Z1677 1) 37),Z2776,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),Z2009,(R u57 Z2950 57)⟩,⟨⟨(R Z480 u12 12),Z4075,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1381,(R u112 Z2369 112),Z3257⟩,⟨Z724,Z1566,Z2630,Z3591⟩,⟨Z967,(R u107 (R u100 Z1796 100) 107),Z2812,Z3877⟩⟩,⟨⟨⟨Z139,Z4011,Z139,Z139⟩,Z1217,(R u112 (R u100 Z2055 100) 112),(R u57 Z3003 57)⟩,⟨⟨(R u76 Z543 76),Z4099,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u85 Z1481 85),(R u112 Z2417 112),(R u112 Z3304 112)⟩,⟨Z779,Z1598,(R u100 Z2679 100),Z3690⟩,⟨(R Z1036 u92 92),(R (R u100 Z1866 100) u108 108),Z2856,Z3903⟩⟩,⟨⟨⟨Z287,(R Z4031 u20 20),Z287,Z287⟩,(R u57 Z1251 57),(R u42 Z2142 42),(R u57 Z3111 57)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4153,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1516,(R u112 (R Z2483 u108 108) 112),Z3331⟩,⟨(R u112 (R u76 Z821 76) 112),(R Z1632 u64 64),Z2700,Z3783⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1901 101),Z2908,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1338 u92 92),Z2325,Z3206⟩,⟨Z684,Z1550,Z2592,Z3563⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),Z2792,Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R (R Z2033 u36 36) u48 48),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u76 Z496 76),Z4087,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1391 u92 92) u123 123),(R Z2380 u106 106),(R Z3262 u123 123)⟩,⟨Z731,Z1573,(R Z2644 u123 123),Z3616⟩,⟨Z972,(R u100 Z1801 100),Z2823,Z3881⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4015,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1223,(R u57 (R u42 Z2070 42) 57),Z3052⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4141,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,(R u85 Z1490 85),(R u107 Z2425 107),(R u112 Z3309 112)⟩,⟨(R u76 Z804 76),Z1602,(R u100 Z2683 100),Z3715⟩,⟨(R Z1040 u92 92),(R (R u100 Z1870 100) u108 108),Z2866,Z3911⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1274 121),(R (R (R u107 Z2217 107) u108 108) u123 123),(R u121 Z3132 121)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4157,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1527,(R u112 (R Z2487 u108 108) 112),Z3412⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨(R u21 Z1083 21),(R u37 Z1907 37),(R u57 Z2914 57),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3959,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u57 Z2922 57)⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1290,(R (R u44 (R (R (R Z2248 u12 12) u36 36) u43 43) 44) u48 48),Z3158⟩,⟨⟨Z648,Z4162,Z648,Z648⟩,Z1536,Z2545,Z3488⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1655 u92 92),Z2753,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3979,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1154,(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,Z1362,(R u42 Z2346 42),Z3211⟩,⟨Z704,Z1557,Z2615,Z3570⟩,⟨Z932,(R u100 Z1750 100),Z2797,Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1198,(R u112 (R u100 Z2048 100) 112),(R u121 Z2976 121)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1401,(R u112 (R u107 Z2409 107) 112),(R u112 Z3296 112)⟩,⟨Z756,Z1586,Z2649,Z3645⟩,⟨Z988,(R u100 Z1847 100),Z2840,Z3896⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4020 u20 20),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1230,(R u44 (R u42 Z2119 42) 44),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨(R u107 Z557 107),Z4146,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1507,(R u112 Z2470 112),Z3321⟩,⟨(R u112 Z812 112),Z1608,Z2688,Z3756⟩,⟨(R u85 Z1062 85),(R u101 Z1890 101),(R Z2885 u64 64),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3963 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z401,Z4048,Z401,Z401⟩,Z1312,Z2299,(R Z3182 u64 64)⟩,⟨⟨Z663,Z4166,Z663,Z663⟩,Z1541,Z2563,Z3517⟩,⟨Z903,Z1659,Z2767,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R u57 Z2947 57)⟩,⟨⟨Z476,Z4072,Z476,Z476⟩,Z1366,(R u112 Z2358 112),(R Z3235 u64 64)⟩,⟨Z719,Z1561,Z2619,Z3577⟩,⟨Z956,(R Z1763 u106 106),Z2804,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R u112 Z2052 112),(R Z2998 u106 106)⟩,⟨⟨(R u76 Z539 76),Z4096,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1470,(R u112 (R u107 Z2414 107) 112),(R u112 Z3300 112)⟩,⟨Z775,Z1592,(R u100 Z2676 100),Z3666⟩,⟨Z1028,(R u100 Z1854 100),Z2850,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4028 u20 20),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 Z1239 57),(R u44 (R u42 Z2130 42) 44),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u76 Z596 76),Z4150,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1513,(R u112 Z2477 112),Z3326⟩,⟨(R u112 (R u76 Z816 76) 112),(R Z1629 u64 64),(R u100 Z2692 100),Z3778⟩,⟨(R u85 Z1068 85),(R u101 Z1895 101),Z2903,(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),Z1958,(R u121 Z2931 121)⟩,⟨⟨Z429,Z4052,Z429,Z429⟩,(R Z1335 u92 92),(R u101 Z2317 101),Z3203⟩,⟨(R Z669 u69 69),Z1545,Z2589,Z3525⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),Z2778,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),Z2011,(R u57 Z2951 57)⟩,⟨⟨(R u76 Z486 76),Z4076,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1384,(R u112 Z2370 112),(R Z3258 u123 123)⟩,⟨Z725,Z1569,Z2639,Z3596⟩,⟨Z969,(R u100 Z1797 100),Z2813,Z3878⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4012,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1219,(R u100 Z2056 100),(R u57 Z3010 57)⟩,⟨⟨(R u76 Z544 76),Z4100,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u85 Z1482 85),(R u112 Z2418 112),(R u112 Z3306 112)⟩,⟨Z780,Z1599,Z2680,Z3708⟩,⟨(R Z1037 u92 92),(R u100 Z1867 100),Z2858,Z3904⟩⟩,⟨⟨⟨Z288,(R Z4032 u20 20),Z288,Z288⟩,(R u121 Z1265 121),(R u107 Z2207 107),(R u57 Z3112 57)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4154,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,Z1518,(R u112 (R Z2484 u108 108) 112),Z3339⟩,⟨(R u112 (R u76 Z822 76) 112),Z1634,(R u37 (R u21 Z2710 21) 37),Z3784⟩,⟨(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),Z2909,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1339,Z2329,Z3207⟩,⟨Z694,Z1551,Z2593,Z3564⟩,⟨Z925,(R u101 (R u65 Z1704 65) 101),Z2793,Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R u112 (R u100 Z2042 100) 112),(R u57 Z2955 57)⟩,⟨⟨(R u76 Z497 76),Z4088,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1392 u92 92) u123 123),Z2382,(R Z3263 u123 123)⟩,⟨Z740,Z1580,(R Z2645 u123 123),Z3617⟩,⟨Z981,(R u107 Z1808 107),Z2824,Z3882⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4016,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1225,(R u57 (R u42 Z2074 42) 57),(R u44 Z3062 44)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4142,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,(R u85 Z1493 85),(R u107 Z2426 107),(R u112 Z3310 112)⟩,⟨(R u112 Z807 112),Z1603,Z2684,Z3727⟩,⟨(R Z1041 u92 92),(R u37 Z1873 37),(R Z2880 u64 64),Z3913⟩⟩,⟨⟨⟨Z308,Z4036,Z308,Z308⟩,(R u121 Z1277 121),(R (R (R u107 Z2219 107) u108 108) u123 123),(R u121 Z3137 121)⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,Z1529,(R u57 Z2490 57),Z3427⟩,⟨(R u21 (R u1 Z847 1) 21),Z1647,(R u101 (R u85 Z2736 85) 101),Z3792⟩,⟨(R u21 Z1085 21),(R u37 Z1908 37),(R u57 Z2915 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3960,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨(R Z352 u69 69),Z4045,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1309,Z2276,(R Z3179 u64 64)⟩,⟨⟨Z651,Z4163,Z651,Z651⟩,Z1537,Z2551,Z3491⟩,⟨(R u85 (R u65 Z875 65) 85),Z1656,Z2764,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z459,Z4065,Z459,Z459⟩,Z1363,(R u42 Z2348 42),(R Z3232 u64 64)⟩,⟨Z707,Z1558,Z2616,Z3572⟩,⟨Z934,(R u100 Z1751 100),Z2799,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4004,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,(R u100 Z2049 100),(R u121 Z2977 121)⟩,⟨⟨Z524,Z4093,Z524,Z524⟩,Z1407,(R u112 Z2411 112),Z3297⟩,⟨Z759,Z1588,Z2652,Z3649⟩,⟨Z1019,(R u100 Z1848 100),Z2841,Z3897⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4021 u20 20),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1231,(R u44 (R u42 Z2121 42) 44),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨(R u107 Z558 107),Z4147,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1510,(R u112 Z2471 112),Z3322⟩,⟨(R u112 Z813 112),Z1617,(R u100 Z2689 100),Z3763⟩,⟨(R u85 Z1064 85),(R u101 Z1891 101),Z2886,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨Z404,Z4049,Z404,Z404⟩,Z1313,(R u101 Z2304 101),Z3183⟩,⟨⟨(R Z665 u69 69),Z4167,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1542,Z2565,Z3519⟩,⟨(R Z904 u20 20),(R u37 (R u1 Z1666 1) 37),Z2768,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u101 Z1999 101),(R u57 Z2948 57)⟩,⟨⟨(R u42 Z478 42),Z4073,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1367,(R u112 Z2359 112),(R Z3236 u64 64)⟩,⟨Z720,Z1562,Z2620,Z3579⟩,⟨(R Z957 u20 20),Z1765,Z2806,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,Z2053,(R u57 Z3000 57)⟩,⟨⟨(R u76 Z541 76),Z4097,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u85 Z1475 85),(R u112 (R u107 Z2415 107) 112),(R u112 Z3302 112)⟩,⟨Z776,Z1595,Z2677,Z3668⟩,⟨Z1031,(R u100 Z1863 100),Z2853,Z3901⟩⟩,⟨⟨⟨Z261,(R Z4029 u20 20),Z261,Z261⟩,(R u57 Z1242 57),(R u44 (R u42 Z2132 42) 44),Z3105⟩,⟨⟨(R u76 Z602 76),Z4151,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1514,(R u112 Z2481 112),Z3327⟩,⟨(R u112 Z818 112),(R Z1630 u64 64),(R u100 Z2693 100),Z3780⟩,⟨(R u85 Z1069 85),(R u101 Z1896 101),Z2906,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3968,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1336 u92 92),(R u101 Z2320 101),Z3204⟩,⟨(R Z670 u69 69),Z1546,Z2590,Z3540⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),Z2790,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),Z2021,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u76 Z488 76),Z4077,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1389 u92 92) u123 123),(R u112 Z2371 112),(R Z3259 u123 123)⟩,⟨Z728,Z1571,(R Z2641 u123 123),Z3614⟩,⟨Z970,(R u107 (R u100 Z1799 100) 107),Z2814,Z3879⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4013,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1221,(R u112 Z2057 112),(R u57 Z3012 57)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4101,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,(R u85 Z1487 85),(R u107 Z2420 107),(R u112 Z3307 112)⟩,⟨Z785,Z1600,(R u100 Z2681 100),Z3710⟩,⟨Z1038,(R (R u100 Z1868 100) u108 108),Z2859,Z3905⟩⟩,⟨⟨⟨Z291,(R Z4033 u20 20),Z291,Z291⟩,(R u121 Z1268 121),(R u107 Z2211 107),(R u57 Z3117 57)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4155,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1519,(R u112 Z2485 112),Z3341⟩,⟨Z830,Z1640,(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨(R u21 Z1078 21),Z1905,Z2910,Z3948⟩⟩⟩,⟨⟨⟨⟨Z35,Z3976,Z35,Z35⟩,(R u21 Z1142 21),(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1340 u92 92),(R u42 Z2335 42),Z3208⟩,⟨Z697,Z1553,Z2594,Z3566⟩,⟨Z927,Z1712,Z2794,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R u100 Z2043 100),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u76 Z499 76),Z4089,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1393 u123 123),Z2398,Z3292⟩,⟨Z747,Z1583,(R Z2646 u123 123),Z3619⟩,⟨Z982,(R u107 Z1809 107),Z2829,Z3883⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4017 u20 20),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1226,(R u121 (R u107 Z2102 107) 121),(R Z3074 u64 64)⟩,⟨⟨(R u107 Z551 107),Z4143,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1500,(R u107 Z2427 107),Z3312⟩,⟨(R u76 Z808 76),Z1604,(R u100 Z2685 100),Z3735⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R Z2881 u64 64),Z3914⟩⟩,⟨⟨⟨Z309,Z4037,Z309,Z309⟩,(R u121 Z1280 121),(R (R (R u107 Z2220 107) u108 108) u123 123),(R u121 Z3138 121)⟩,⟨⟨Z621,Z4159,Z621,Z621⟩,Z1530,(R u121 Z2516 121),Z3428⟩,⟨(R u21 (R u1 Z849 1) 21),Z1652,(R u101 (R u85 Z2742 85) 101),Z3810⟩,⟨(R u85 Z1103 85),(R u37 Z1913 37),(R u57 Z2916 57),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,Z1310,(R u37 Z2278 37),(R Z3180 u64 64)⟩,⟨⟨Z654,Z4164,Z654,Z654⟩,Z1539,Z2554,Z3500⟩,⟨Z883,(R Z1657 u92 92),Z2765,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3981 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z465,Z4066,Z465,Z465⟩,Z1364,Z2349,(R Z3233 u64 64)⟩,⟨Z715,Z1559,Z2617,Z3574⟩,⟨Z936,(R u100 Z1754 100),Z2802,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1205 u20 20),(R u100 Z2050 100),(R u121 Z2979 121)⟩,⟨⟨Z529,Z4094,Z529,Z529⟩,Z1447,(R u112 Z2412 112),(R u112 Z3298 112)⟩,⟨Z772,Z1589,Z2658,Z3663⟩,⟨Z1021,(R u100 Z1850 100),Z2842,Z3898⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4026 u20 20),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1232,(R u42 Z2122 42),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨(R u76 Z592 76),Z4148,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1511,(R u112 Z2475 112),Z3323⟩,⟨(R u76 Z814 76),Z1627,(R u100 Z2690 100),Z3775⟩,⟨(R u85 Z1065 85),(R u101 Z1892 101),Z2888,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z405,Z4050,Z405,Z405⟩,Z1314,(R u101 Z2310 101),(R Z3184 u64 64)⟩,⟨(R Z666 u69 69),Z1543,Z2566,Z3521⟩,⟨(R Z906 u20 20),(R u37 (R u1 Z1672 1) 37),Z2771,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3985,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u42 Z479 42),Z4074,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1378,Z2365,Z3247⟩,⟨Z723,Z1563,Z2626,Z3589⟩,⟨(R Z959 u20 20),(R (R Z1787 u36 36) u43 43),Z2811,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,(R u112 (R u100 Z2054 100) 112),(R u57 Z3001 57)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4098,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,(R u85 Z1478 85),(R u112 Z2416 112),Z3303⟩,⟨Z777,Z1597,Z2678,Z3670⟩,⟨Z1034,(R (R u100 Z1865 100) u108 108),Z2855,Z3902⟩⟩,⟨⟨⟨Z262,(R Z4030 u20 20),Z262,Z262⟩,(R u57 Z1248 57),(R u42 Z2135 42),(R u57 Z3106 57)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4152,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1515,(R u112 (R Z2482 u108 108) 112),Z3328⟩,⟨(R u112 Z819 112),(R Z1631 u64 64),Z2695,Z3782⟩,⟨(R u85 Z1073 85),(R u101 Z1898 101),Z2907,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z437 65),Z4058,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1337 u92 92),(R u101 Z2322 101),Z3205⟩,⟨Z671,Z1547,Z2591,Z3547⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),Z2791,Z3854⟩⟩,⟨⟨⟨Z87,Z3989,Z87,Z87⟩,(R u85 Z1171 85),Z2027,(R u57 Z2953 57)⟩,⟨⟨Z491,Z4078,Z491,Z491⟩,(R (R Z1390 u92 92) u123 123),Z2375,(R Z3260 u123 123)⟩,⟨Z730,Z1572,(R Z2642 u123 123),Z3615⟩,⟨Z971,(R u107 (R u100 Z1800 100) 107),Z2815,Z3880⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4014,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1222,Z2064,(R u57 Z3014 57)⟩,⟨⟨(R u76 Z546 76),Z4102,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1488 85),(R u107 Z2421 107),Z3308⟩,⟨Z791,Z1601,Z2682,Z3713⟩,⟨(R Z1039 u92 92),(R (R u100 Z1869 100) u108 108),Z2863,Z3910⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4034,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),(R u107 Z2214 107),(R u57 Z3118 57)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4156,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1520,(R u112 (R Z2486 u108 108) 112),Z3403⟩,⟨(R u21 (R u1 Z836 1) 21),Z1641,(R u37 (R u21 Z2719 21) 37),Z3787⟩,⟨(R u21 Z1080 21),(R u37 Z1906 37),Z2911,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3977,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R u42 Z2336 42),Z3209⟩,⟨Z698,Z1554,Z2601,Z3568⟩,⟨Z929,(R u42 Z1729 42),Z2795,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4001,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R u112 Z2045 112),(R u121 Z2973 121)⟩,⟨⟨Z502,Z4090,Z502,Z502⟩,Z1395,Z2402,(R u112 Z3293 112)⟩,⟨Z749,Z1584,Z2647,Z3620⟩,⟨Z983,(R u107 Z1811 107),Z2837,Z3884⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4018 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1227,(R u121 (R u107 Z2106 107) 121),Z3089⟩,⟨⟨(R u107 Z554 107),Z4144,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1501,(R u112 Z2465 112),Z3317⟩,⟨(R u76 Z809 76),Z1605,Z2686,Z3746⟩,⟨(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64),Z3915⟩⟩,⟨⟨⟨Z334,Z4042,Z334,Z334⟩,Z1288,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u121 Z3143 121)⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,Z1532,Z2537,Z3458⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1653 u92 92),(R u101 (R u85 Z2745 85) 101),Z3816⟩,⟨(R u85 Z1104 85),(R u101 Z1932 101),(R u57 Z2918 57),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
