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
private def s2653418 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 14027432077) (lf 139105067180221)) (node (node (lf 95118293082253) (lf 14362173526) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 14967038103) (lf 3227941)) (node (lf 47830836387863) (lf 12819341499) (lf 17248821471) (lf 3539303)) (node (lf 8117414157133615890572) (lf 141300197744801) (lf 139104127590605) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 1474667) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 14966989007) (lf 141304224751857)) (node (node (lf 113811198828687) (lf 2031844) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 9224371956933029675162) (lf 3506487)) (node (lf 118207768879239) (lf 103916399665309) (lf 61029942616103) (lf 3219847)) (node (lf 88521357631633) (lf 630853) (lf 1080995317913600174) (lf 92369580261406))) (node (node (node (lf 9597689991) (lf 16912924726) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 7584096337) (lf 3252619)) (node (lf 7674638256168252833928) (lf 12282405043) (lf 1135030266232406172) (lf 3408201)) (node (lf 153933305790472) (lf 35738356244535) (lf 9076870067985174806694) (lf 105562780467216)) (node (lf 123708011454609) (lf 127007486173319) (lf 8892402629997261095088) (lf 1474595))) (node (node (node (lf 22541666230281) (lf 1867843) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 14430134419) (lf 3522833)) (node (lf 1677893637) (lf 34638307581975) (lf 123710025162911) (lf 3473751)) (node (lf 981871590655615122) (lf 105015911309471) (lf 1117024664621465828) (lf 100065759117336)) (node (lf 125905424130181) (lf 1695949) (lf 16712130743) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 15771959336) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 15906611405) (lf 139104127525053)) (node (node (lf 112711552966797) (lf 16913186902) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 15101255833) (lf 3375401)) (node (lf 47832446984211) (lf 16845889723) (lf 17248821409) (lf 3285391)) (node (lf 105014166282395) (lf 1153027620231151776) (lf 9298240007368015970476) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 2064564) (lf 11074117765) (lf 11074117765)) (lf 97318121808009) (lf 16040714439) (lf 141304224686273)) (node (node (lf 10035389090457605750792) (lf 131956831289446) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751766697) (lf 6241869853) (lf 3309885)) (node (lf 118209782145171) (lf 106115557138589) (lf 1612345848116068390) (lf 3441023)) (node (lf 106113677910169) (lf 125357547602052) (lf 13577312605488510992464) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 123158187999296) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 132506252353743) (lf 3350935)) (node (lf 10403094675) (lf 12282388627) (lf 53332690034719) (lf 3539273)) (node (lf 10268893321) (lf 4362592311) (lf 7047274537) (lf 123154966773776)) (node (lf 319523) (lf 1035941177349128326) (lf 2056439) (lf 12885426211))) (node (node (node (lf 79790579942186610048679940) (lf 1925187) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 761877) (lf 3375385)) (node (lf 99516339626131) (lf 1396149973036613654) (lf 1008928926708973774) (lf 3375457)) (node (lf 33537050976269) (lf 864796144299262110) (lf 1941739) (lf 117657945423896)) (node (lf 6641602578041397330052) (lf 1695939) (lf 17249018103) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 12215287862) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 5436465223) (lf 1139548160517701820)) (node (node (lf 9961593105864873598982) (lf 15772418144) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 35737416605713) (lf 15034138776) (lf 3522857)) (node (lf 84023517546408279781031942) (lf 1548349) (lf 130307497681061) (lf 3441009)) (node (lf 105014031999119) (lf 1597507) (lf 7584211023) (lf 15302098972))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 1044928033423917192) (lf 8781650092566125265038) (lf 141303956119745)) (node (node (lf 97317584773263) (lf 16108052592) (lf 97317584773263) (lf 97317584773263)) (lf 132504104607917) (lf 6241755165) (lf 3473729)) (node (lf 118209782145159) (lf 139101174472861) (lf 131407143526567) (lf 83572547584016)) (node (lf 123708011454623) (lf 6912925767) (lf 13577312604388730732592) (lf 15302115358))) (node (node (node (lf 13356032135) (lf 15772155968) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 123709085556881) (lf 3514795)) (node (lf 14161240211) (lf 103915996995733) (lf 6510338127) (lf 3342667)) (node (lf 1269787) (lf 4228341791) (lf 128108608659625) (lf 16644177936)) (node (lf 1859747) (lf 7046995977) (lf 2056403) (lf 1597603))) (node (node (node (lf 84122371432581) (lf 16107724912) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 188022797295686) (lf 3490073)) (node (lf 702645114753925252) (lf 855784546461073558) (lf 1585320401457348688) (lf 3490145)) (node (lf 121506840682645) (lf 1441187619047702576) (lf 1941613) (lf 10201423896)) (node (lf 56628003282983) (lf 1925339) (lf 16980599003) (lf 2064419)))) (node (node (node (node (lf 1409359877) (lf 14362771542) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 5302181903) (lf 25636487230)) (node (node (lf 113810124972175) (lf 15436906598) (lf 113810124972175) (lf 113810124972175)) (lf 62125695639569) (lf 14967087323) (lf 3326251)) (node (lf 87421443301511) (lf 1423172670715166748) (lf 1044961022799544484) (lf 3539313)) (node (lf 8191210140627843104910) (lf 1630403) (lf 132507192058063) (lf 16644276252))) (node (node (node (lf 4764852231) (lf 12214689846) (lf 4764852231) (lf 4764852231)) (lf 1433773) (lf 62128917192783) (lf 3162371)) (node (node (lf 7674566190327676371080) (lf 2064619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 139103322218653) (lf 3211591)) (node (lf 13745439023113) (lf 139100905906333) (lf 9076870068535266394278) (lf 10939924496)) (node (lf 106113677893777) (lf 56630687883271) (lf 141303419314385) (lf 16644292638))) (node (node (node (lf 1677795335) (lf 14362001475) (lf 1677795335) (lf 1677795335)) (lf 15906250925) (lf 1008921229322190992) (lf 3211535)) (node (lf 1677893651) (lf 99517749035156) (lf 6376054863) (lf 3391829)) (node (lf 102815008792731) (lf 106115691405471) (lf 136905372803301) (lf 10200834072)) (node (lf 95119098552453) (lf 1477237857751449608) (lf 1728691) (lf 15033720928))) (node (node (node (lf 684626317392527492) (lf 2064579) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452263) (lf 14967038163) (lf 3522845)) (node (lf 30238247673875) (lf 1107989974220062870) (lf 193520556818512) (lf 3408231)) (node (lf 8117288054694580748428) (lf 175926223028272) (lf 132507057823949) (lf 16912678936)) (node (lf 56628540137479) (lf 100344827939109294114897932) (lf 141304224768237) (lf 105564391079976))))) (node (node (node (node (node (lf 1106053) (lf 15302197288) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 14832738501) (lf 141304224653533)) (node (node (lf 112710479126669) (lf 15772336214) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 14430036119) (lf 3309861)) (node (lf 30238247673863) (lf 16845873339) (lf 15101305041) (lf 3178861)) (node (lf 1302559) (lf 141300197728433) (lf 139104127590573) (lf 12080873500))) (node (node (node (lf 11074084997) (lf 1925300) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 16040730831) (lf 141304224751841)) (node (node (lf 927837190414786694) (lf 2064612) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783057) (lf 1810525) (lf 3522871)) (node (lf 118209782161559) (lf 139100906021045) (lf 61029808136231) (lf 3416479)) (node (lf 106113677910173) (lf 565253) (lf 1076488969238724782) (lf 12080889886))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 6510223377) (lf 3260675)) (node (lf 1543675923) (lf 12550840499) (lf 1826911) (lf 3424585)) (node (lf 153933305774088) (lf 4362592315) (lf 1908841) (lf 9664225296)) (node (lf 8265006124671624773784) (lf 127008023044231) (lf 9445818464107209818288) (lf 1474723))) (node (node (node (lf 1677860873) (lf 1867971) (lf 1677860873) (lf 1677860873)) (lf 15906218125) (lf 14698569875) (lf 3178773)) (node (lf 1946329093) (lf 170428463505446) (lf 123710025097375) (lf 3490135)) (node (lf 981886983818403986) (lf 105015642808479) (lf 1080992019110461608) (lf 105563317338136)) (node (lf 125906229502117) (lf 1679555) (lf 16577781975) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 14832738445) (lf 1153060609606910172)) (node (node (lf 918828891648401540) (lf 15302656096) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446959) (lf 16711868569) (lf 3424553)) (node (lf 47832447049751) (lf 12550824091) (lf 9445746397716005126304) (lf 3309935)) (node (lf 105014166282391) (lf 9445602264933595480224) (lf 1957999) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 13893165199) (lf 141304224555201)) (node (node (lf 10035389090457605734408) (lf 16644882534) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 97318390276241) (lf 6510321741) (lf 3350935)) (node (lf 100615985488007) (lf 139101174472885) (lf 13208364209916567142438) (lf 3473791)) (node (lf 123705863954585) (lf 1630279) (lf 13577312605488510992432) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 15302393920) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 123709085573265) (lf 3416479)) (node (lf 14161191059) (lf 12550824083) (lf 53332690001999) (lf 3195211)) (node (lf 10805780629) (lf 4362592303) (lf 7584161833) (lf 15302000656)) (node (lf 1351843) (lf 5436399625) (lf 2023651) (lf 12886237248))) (node (node (node (lf 84122371432583) (lf 1597547) (lf 84122371432583) (lf 84122371432583)) (lf 4228243471) (lf 186923151294484) (lf 3408153)) (node (lf 99516339658901) (lf 1396149973036613654) (lf 1008928926708908190) (lf 3408225)) (node (lf 10478164998020038606868) (lf 864796144030826654) (lf 1958123) (lf 123155503644696)) (node (lf 8412490009117514285188) (lf 1794255) (lf 16712130793) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 12886376512) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 7449747535) (lf 1153060608667254972)) (node (node (lf 87420906365063) (lf 131956428636256) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446957) (lf 136354475983000) (lf 3162411)) (node (lf 87421443301523) (lf 35738222026781) (lf 130307766132901) (lf 3457393)) (node (lf 7010483411371519295630) (lf 565315) (lf 7584210991) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 1044931881915957384) (lf 1712209) (lf 141303419248833)) (node (node (lf 114910844559503) (lf 2031723) (lf 114910844559503) (lf 114910844559503)) (lf 132503030833297) (lf 139103322218715) (lf 3506497)) (node (lf 6715326495144419672198) (lf 103915996946589) (lf 127008828350631) (lf 85771570872336)) (node (lf 88521223381137) (lf 5839052807) (lf 141303419363565) (lf 126454441230366))) (node (node (node (lf 7305658333200028598407) (lf 131954281152576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 132505178579089) (lf 3547567)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 53332689936415) (lf 3391821)) (node (lf 10404368998033204142098) (lf 4228309039) (lf 136905372803303) (lf 16912613392)) (node (lf 1351717) (lf 1477237857751449668) (lf 2056371) (lf 14362001443))) (node (node (node (lf 92918464454789) (lf 2031683) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 188022797295638) (lf 3522841)) (node (lf 810733705035423876) (lf 1107989974220161190) (lf 1585320401457348688) (lf 3514795)) (node (lf 121506572181645) (lf 1441187619047702576) (lf 1639371844329750572) (lf 15771828248)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 16980598971) (lf 2064547)))) (node (node (node (node (lf 2483200005) (lf 15033860192) (lf 2483200005) (lf 2483200005)) (lf 57727649128487) (lf 7449862223) (lf 25636356158)) (node (node (lf 113811198713999) (lf 1867883) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 14967070931) (lf 3359031)) (node (lf 100615985504407) (lf 106115557187765) (lf 1062975421309026468) (lf 3252619)) (node (lf 8191210140627843072142) (lf 1728707) (lf 132507192058031) (lf 16912711708))) (node (node (node (lf 2617434119) (lf 15772074038) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 6510223437) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 16644964464) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855234388183685070992) (lf 139103053652125) (lf 3227975)) (node (lf 1261021641035644936) (lf 7084401006900703232156) (lf 8781695141208057757862) (lf 92368640737296)) (node (lf 123708011454621) (lf 98531217821735768159698950) (lf 141303419314353) (lf 16912728094))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 1080987069898670224) (lf 3326223)) (node (lf 1946329107) (lf 846776247694688404) (lf 6376054815) (lf 3539285)) (node (lf 120407194837147) (lf 106115691372719) (lf 132506789388457) (lf 10939990040)) (node (lf 125905692598437) (lf 1477237857751433224) (lf 1126035161941164210) (lf 1867811))) (node (node (node (lf 756688309476966532) (lf 123159664394326) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819226767) (lf 14430134471) (lf 3490079)) (node (lf 47830433718291) (lf 9076653868811560468630) (lf 193520556802128) (lf 3424615)) (node (lf 8117414157133615939732) (lf 175926223011888) (lf 132507057823917) (lf 86871887822876)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 141304224768221) (lf 11274838056))))) (node (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 15906480325) (lf 141304224653501)) (node (node (lf 112711552868493) (lf 131955757547606) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 9076798001593970114710) (lf 3309863)) (node (lf 47830433718279) (lf 12819325107) (lf 15101304993) (lf 3309933)) (node (lf 10551960982613777399830) (lf 869299194305052832) (lf 139104127393965) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 16107602032) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 14027448463) (lf 141304224751809)) (node (node (lf 927837191354310790) (lf 15435915366) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607919) (lf 6510321755) (lf 3391803)) (node (lf 100615985488019) (lf 139100906021021) (lf 1612349146718330950) (lf 3359103)) (node (lf 123705863954589) (lf 125907840311429) (lf 1974385) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 7583965201) (lf 3293443)) (node (lf 1812127763) (lf 12148170899) (lf 53332690034775) (lf 3457353)) (node (lf 10268893333) (lf 35738356211759) (lf 7584161895) (lf 13087408144)) (node (lf 1335331) (lf 1035945575865442498) (lf 9445818464106941382832) (lf 12214255651))) (node (node (node (lf 2751602697) (lf 15435874371) (lf 2751602697) (lf 2751602697)) (lf 8707709976289488437388) (lf 981902380672499858) (lf 3211543)) (node (lf 10182728842672787832836) (lf 170428463505430) (lf 122610245099679) (lf 3539287)) (node (lf 981886983952621714) (lf 864796144299327662) (lf 893035) (lf 10201096216)) (node (lf 125905692565637) (lf 1794253) (lf 16577781943) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 16644374568) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 15906480269) (lf 1153060609606910140)) (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 16711950489) (lf 3457321)) (node (lf 47832446984199) (lf 16845856923) (lf 15504023779) (lf 3375473)) (node (lf 122608365609119) (lf 1153027620231053472) (lf 7584211047) (lf 117658213859356))) (node (node (node (lf 11074183301) (lf 12214362166) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957412) (lf 16040845519) (lf 141303956250849)) (node (node (lf 114908697059469) (lf 16913317990) (lf 114908697059469) (lf 114908697059469)) (lf 132503030833321) (lf 6510321693) (lf 3375425)) (node (lf 118208171532423) (lf 106115557073053) (lf 128108608413863) (lf 3506559)) (node (lf 106113677910161) (lf 5839118407) (lf 111225344864161882050265136) (lf 117658348077086))) (node (node (node (lf 11208417415) (lf 126456722931776) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 132505178595473) (lf 3449251)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 6510338135) (lf 3244363)) (node (lf 10268876937) (lf 4362592287) (lf 132506789404901) (lf 126453501706256)) (node (lf 1368227) (lf 7047094341) (lf 2023603) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 1925315) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 1761367) (lf 3424537)) (node (lf 99516071190661) (lf 105015642841255) (lf 1843297) (lf 3440993)) (node (lf 86322065875085) (lf 1581121) (lf 1925347) (lf 15302066200)) (node (lf 8412526040113556504708) (lf 1925327) (lf 17249018089) (lf 2031651)))) (node (node (node (node (lf 873787397950718084) (lf 1474627) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 6375989319) (lf 7449862207)) (node (node (lf 113809185431687) (lf 16644833376) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 16644751512) (lf 3260715)) (node (lf 100615582834835) (lf 35738221912093) (lf 1062977070778040516) (lf 3482023)) (node (lf 8191075032088930599054) (lf 581699) (lf 7449927759) (lf 10469859356))) (node (node (node (lf 1543577607) (lf 15302311990) (lf 1543577607) (lf 1543577607)) (lf 1044931881915941000) (lf 6510223439) (lf 1157563658807279808)) (node (node (lf 114908697043081) (lf 2031851) (lf 114908697043081) (lf 114908697043081)) (lf 106114751733905) (lf 139103053766813) (lf 3522881)) (node (lf 7895918115861830975622) (lf 139100905971885) (lf 131407143297191) (lf 86871082516496)) (node (lf 106113677893785) (lf 6912794631) (lf 141303419363505) (lf 10604077086))) (node (node (node (lf 1122313) (lf 16644571200) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 132506252353681) (lf 3383707)) (node (lf 1220629) (lf 103366241173668) (lf 6510338079) (lf 3359055)) (node (lf 10404369013426501148690) (lf 4228309023) (lf 132506789404841) (lf 85772107743256)) (node (lf 1315075282931302404) (lf 1477224662940811272) (lf 1859795) (lf 14362632278))) (node (node (node (lf 92919001325701) (lf 2031811) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 188022327394326) (lf 3244315)) (node (lf 1237015) (lf 1107989974220161174) (lf 193520556818524) (lf 3539297)) (node (lf 121508719730829) (lf 175926223028284) (lf 1639370194860736556) (lf 131951596797976)) (node (lf 56628540153895) (lf 1679437) (lf 16846119099) (lf 12080971816)))) (node (node (node (node (lf 4630683653) (lf 1867956) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 100949364644900102929432590) (lf 210014103650366)) (node (node (lf 96217938911367) (lf 1925348) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783081) (lf 14967070875) (lf 3424567)) (node (lf 118208171548823) (lf 106115557187741) (lf 1062977070777794724) (lf 3449251)) (node (lf 8191210140077751713934) (lf 1859779) (lf 132507191861423) (lf 10603487262))) (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 7583965261) (lf 3195139)) (node (node (lf 7674638256168252850316) (lf 16913399920) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320592) (lf 1008927827197264028) (lf 3342663)) (node (lf 153933305790484) (lf 9298023808194401632412) (lf 9076843046387410583718) (lf 12080775184)) (node (lf 106113677861009) (lf 127008023109831) (lf 9445818464107210014928) (lf 11274616867))) (node (node (node (lf 1677795333) (lf 15033172035) (lf 1677795333) (lf 1677795333)) (lf 11611185293) (lf 1080987069898653840) (lf 3457297)) (node (lf 15944596496389) (lf 103366241058964) (lf 123710025195679) (lf 3359063)) (node (lf 120407060603027) (lf 106115691372703) (lf 136904835899561) (lf 92369177608216)) (node (lf 99517145063557) (lf 647245) (lf 16712130791) (lf 1867939))) (node (node (node (lf 24740957921293) (lf 15302574166) (lf 24740957921293) (lf 24740957921293)) (lf 16040583343) (lf 14967038151) (lf 3522847)) (node (lf 17044108140551) (lf 4228358203) (lf 15101321437) (lf 3457383)) (node (lf 8117414157133615939724) (lf 141300197744829) (lf 139104396091597) (lf 10469269532)) (node (lf 88859811120685952352403462) (lf 14832771277) (lf 141304224768189) (lf 13087604776))))) (node (node (node (node (node (lf 1335429) (lf 11275165736) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 13758931085) (lf 141304224522429)) (node (node (lf 95118293049477) (lf 16644751446) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688745) (lf 16711950551) (lf 3326247)) (node (lf 47832447000599) (lf 12819325083) (lf 17248821457) (lf 3342701)) (node (lf 10551960982613777367054) (lf 1153027620231151792) (lf 8855504637150434525356) (lf 105563585773596))) (node (node (node (lf 10000375941) (lf 2031796) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 14966972615) (lf 141304224686305)) (node (node (lf 26939175854089) (lf 15772467302) (lf 26939175854089) (lf 26939175854089)) (lf 132503030849681) (lf 53332555816989) (lf 3277117)) (node (lf 118208171532435) (lf 106115557138605) (lf 1612349146718330918) (lf 3383707)) (node (lf 88521357598865) (lf 112163408068740) (lf 62129856913457) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 117660629778496) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 62128917192721) (lf 3326211)) (node (lf 10134659219) (lf 12550856883) (lf 6510338139) (lf 3490121)) (node (lf 10805780631) (lf 35738356211743) (lf 62129454243881) (lf 117657408552976)) (node (lf 303139) (lf 963883583311200390) (lf 9445818463007429755056) (lf 12215148598))) (node (node (node (lf 2751668233) (lf 15436636262) (lf 2751668233) (lf 2751668233)) (lf 4228259887) (lf 6241689621) (lf 3277079)) (node (lf 99516071190675) (lf 170427993604118) (lf 122609976598687) (lf 3318163)) (node (lf 1286173) (lf 864796144299327646) (lf 909419) (lf 13087473688)) (node (lf 125906229436549) (lf 1925325) (lf 16577650871) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 16912810024) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 8707854109071898083468) (lf 1153060609606779068)) (node (node (lf 1171471) (lf 15033262176) (lf 1171471) (lf 1171471)) (lf 62125695672361) (lf 16644833494) (lf 3506473)) (node (lf 84022336846697872777953286) (lf 9224227824150620029082) (lf 8634112179769926238370) (lf 3408241)) (node (lf 105014032031887) (lf 1153027620096835744) (lf 62129856897071) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 13087719478) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 16040714383) (lf 141303956250817)) (node (node (lf 88520417992841) (lf 16107044971) (lf 88520417992841) (lf 88520417992841)) (lf 106114751766673) (lf 53332555702301) (lf 3440961)) (node (lf 118209782210711) (lf 139101174472877) (lf 131407143526599) (lf 3539327)) (node (lf 123705863954577) (lf 6912860231) (lf 13577312605488242360368) (lf 123155906297886))) (node (node (node (lf 13355901063) (lf 12885778496) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 132506252353741) (lf 3482023)) (node (lf 12013756563) (lf 103915996995749) (lf 53332690001951) (lf 3293515)) (node (lf 720660063086346376) (lf 4228341815) (lf 136904835916005) (lf 131951059927056)) (node (lf 1466531) (lf 5436383241) (lf 2056419) (lf 1335363))) (node (node (node (lf 92919001325703) (lf 16107044931) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 52232641372183) (lf 3473689)) (node (lf 99516339626117) (lf 105015642742935) (lf 53332690051153) (lf 3473761)) (node (lf 88521223348365) (lf 35738356260913) (lf 2056427) (lf 126454038577176)) (node (lf 1368103) (lf 1794243) (lf 140754200477928) (lf 2031779)))) (node (node (node (node (lf 1089541) (lf 1597620) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 7449731143) (lf 25636487262)) (node (node (lf 96217938927759) (lf 16913268832) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 16644833432) (lf 3309867)) (node (lf 118207768879251) (lf 1423171021246398492) (lf 1062977070778040484) (lf 3506545)) (node (lf 8191210140627843104918) (lf 1614019) (lf 110620845065368920025317422) (lf 131951865233436))) (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 7583965263) (lf 1157561459784024256)) (node (node (lf 6493974569610265067656) (lf 2064491) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607913) (lf 139103322218701) (lf 3547567)) (node (lf 1253401) (lf 139100905971869) (lf 9076870068535266394310) (lf 9663963152)) (node (lf 123705863938201) (lf 56630687948871) (lf 141303419347121) (lf 131951999451166))) (node (node (node (lf 22541666164743) (lf 16913006656) (lf 22541666164743) (lf 22541666164743)) (lf 11879686285) (lf 1080987069898670284) (lf 3293449)) (node (lf 15944596496403) (lf 103366241173652) (lf 6376087639) (lf 3375445)) (node (lf 87421711769747) (lf 106115691405495) (lf 136904835915945) (lf 86871619387416)) (node (lf 99517413531813) (lf 1477237857080344584) (lf 1859763) (lf 15033172003))) (node (node (node (lf 92919001391241) (lf 2064451) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 1540282755446259734) (lf 3293467)) (node (lf 17044108140563) (lf 1107986125593821334) (lf 1585320401457348688) (lf 3359079)) (node (lf 6936696433977169445004) (lf 1441187619047702576) (lf 139104396091621) (lf 16644243480)) (node (lf 56627600613383) (lf 7315496973) (lf 1135045110511911098) (lf 100066832859176)))) (node (node (node (node (lf 9463472261) (lf 15436513382) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929636) (lf 14027448519) (lf 210014103650366)) (node (node (lf 113810124955783) (lf 16107995248) (lf 113810124955783) (lf 113810124955783)) (lf 97318524493969) (lf 14698569883) (lf 3473719)) (node (lf 100615582834823) (lf 139101174472891) (lf 1892455) (lf 3187075)) (node (lf 88521357631641) (lf 1613893) (lf 131407143362735) (lf 10940039198))) (node (node (node (lf 4765048839) (lf 16644489270) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 62128917192781) (lf 3227907)) (node (node (lf 7674638256168252850312) (lf 2064632) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497287824) (lf 1135030266232520860) (lf 3375433)) (node (lf 1261021641035644936) (lf 1564735) (lf 9076870068535266164902) (lf 100065222246416)) (node (lf 123708011454617) (lf 118211393151111) (lf 9445818464107210014896) (lf 11275624488))) (node (node (node (lf 2751537157) (lf 15033983072) (lf 2751537157) (lf 2751537157)) (lf 15906218149) (lf 14698602707) (lf 3490065)) (node (lf 1946361877) (lf 1499191) (lf 123710025162959) (lf 3424599)) (node (lf 102815008776339) (lf 106115691307167) (lf 136905372803241) (lf 12080840728)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 16712130775) (lf 15435874339))) (node (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 16577716439) (lf 3178789)) (node (lf 30238650343447) (lf 1414164371881811994) (lf 15101321425) (lf 3506535)) (node (lf 8117414155484147122316) (lf 141300197744817) (lf 139104396091565) (lf 10940022812)) (node (lf 100617059377319) (lf 15906513101) (lf 139105067180253) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11c2460c3b108e1 0xbe21dbc3b70996 0x1bb2178c2f10b9a 0x230e33682f98e3a) (w 0xb72462c2c105e9 0x186a463c0ef03ba 0x13c21848c986aa 0x9cc0b284e30336)) (q (w 0x11da465c24104de 0x50433486550dba 0x233e19482d6919b 0x1afc468c7270db9) (w 0x193c37e852891a7 0x7d423b88d58dc2 0x1a6a23bc3b10a92 0x236633488d78e4e))) (q (q (w 0x237609e88db85ca 0x5fa464c4d51191 0x14e246fc4070806 0x4f2470c5cd0bae) (w 0x163430c48e3820e 0x239e468866891cb 0x1ca430d48e988e6 0xb92475c6df0c9a)) (q (w 0x3b400a48ed8216 0x1c9c39248ef81ce 0x44c08c801491e3 0x23d6475847291e7) (w 0x187247bc10b09b6 0x207247cc6550e4a 0x23ee41288290aee 0x23f631286231091)))) (q (q (q (w 0x23f444b863110ad 0x24062e4860a91ff 0x240e1ac835f048d 0x24161b888f90d59) (w 0x11ac36e87270dad 0x6c442a490788e2 0x1eba484c8950f72 0x1ba2485c1bf0352)) (q (w 0x243e392890d8e4e 0x1c9430d491189f2 0x1c5437049138caa 0x1ca430f49158dfa) (w 0x1b6248bc6fb0c9a 0x246e37589198e46 0x1fe442a855d1095 0x243648686dc923b))) (q (q (w 0x23e4374491f88e2 0x248e37986f09243 0x249e27c89258d66 0x13ea494c6510e59) (w 0x24ae36c864b0dd6 0x186a496c9110c35 0x1c9c356492f8692 0x195435683789263)) (q (w 0x199408749338e4a 0x199646b86ac821f 0x24de1bc893585c6 0xb5a49cc4cd09ed) (w 0xaa4123493b8b9a 0x24fe1a48378927b 0x6524a0c2b7071d 0x10343084943833e))))) (q (q (q (q (w 0x251e34d82e2928b 0x1c324a4c33f06f1 0x253637b894b8e4e 0x18324a7c5770c25) (w 0x247c27c49518ba6 0x25560ef82d492a7 0xf7c34b86e70d9d 0x81417b4957846e)) (q (w 0x256e16282d692b3 0x183a20cc41908e1 0x192434c495d8656 0xeac2384699846e) (w 0x258619b860e92bf 0x18724b1c5f3048d 0x1acc1bc49658b1a 0x91a4b3c6f10ca2))) (q (q (w 0x24a4497496984a6 0x21d400a46f18de2 0x15f430948758fde 0x14fa4b6c4bb12d7) (w 0xb5a4b7c2070bca 0x7fc1784971866e 0x25c6160897092e7 0x186a4bac9330c39)) (q (w 0x67c3d749779266 0x7341184979836e 0x1c9c37b497b8396 0x25fe2bb85bc92fb) (w 0x8da4c0c4b507e5 0x252c39246978d2e 0x252e25c89608e4b 0x576231815d0941)))) (q (q (q (w 0x14924c1c58b0c39 0x26162c686550dee 0x261e15481d70469 0x11ca499c93311c9) (w 0x262637486550dba 0x1eae3cf87ab0029 0x262e08e8121022e 0x1f5442d88f30f59)) (q (w 0x179c17b48f39316 0x7340e787c71317 0x6d4198838e931b 0x264612082cc931f) (w 0xdd2332c66506e9 0xa5c49b49938692 0x265631088850692 0x24da4a3c655128d))) (q (q (w 0xd2417149978692 0x19544cdc69b1333 0xd2433282e2933b 0x1a2c38e86ae8ccb) (w 0x26862028588933f 0x64c213849d09d1 0x267435649a38336 0x269e2fa85da934b)) (q (w 0x1b744d4c4cd08e1 0x1b8c23849ab8caa 0x133417186a10ca2 0x1c7436f49ad8692) (w 0x11c44d8c729135f 0x26d61a683789367 0x1bb44dbc71d0d85 0x13e44ddc3d91373)))))) (q (q (q (q (q (w 0x1a724dfc065137b 0x2706394869d8e3a 0x1cc24e1c61b05c6 0x1c6c31f49c580ca) (w 0x13341d58952938f 0x14543b649c98882 0x146412f85889397 0x97c11a49cd8a2a)) (q (w 0x91a4e7c58904b2 0x1c7434549d1866a 0x87c4eac71113a7 0x14642b881d30b62) (w 0xc8c4e849d78a2a 0x1b324ecc2d713a3 0x271e1ef8001138e 0x276e32686df08e1))) (q (q (w 0x176c17a83090bed 0xb0416c49dd8592 0xe7c2b889ca93bf 0x1b6439186c093c3) (w 0x2796236849093c7 0x145c3b649e789da 0xafc15e822704b2 0xb0c3af422784da)) (q (w 0x1dcc0e682ab048e 0x117c2ee85f10bb6 0x1d7a15fc26d0a66 0xafc10989e98582) (w 0x1440e6826d044e 0x176c31086250a5a 0x1da422f85dd0be2 0x1d82113c53313ce)))) (q (q (q (w 0xa5c4f482bf932e 0x57404649e983de 0x7840ed8603002a 0x1db405d85190a2a) (w 0xf4c1ec839f00aa 0x27ae2f883ab0732 0xd244f589470d7d 0x27a43ae82070ec2)) (q (w 0x14b402881ef039a 0xafa4f4c4410a66 0x1d5215fc1ef040e 0x128c25684a102b6) (w 0x1d5c32686ed09f6 0x26fc1ec84d50d86 0xa6c15f875d00ca 0xeac11389e90e62))) (q (q (w 0x1dd422086250ec6 0x17742f885db0c42 0x1dcc1de83f308be 0x14cc4f387690732) (w 0x56c25a84a0844f 0x1d540ad8756857f 0x128c25684d50942 0x1ba24dfc4fb09f2)) (q (w 0x1d841a489bf128e 0x89c2a5875d040e 0xe641f9845f0be2 0x1da41de877303de) (w 0x1104312876313ce 0x1d82113c6210eea 0x1d8c0f782071332 0xf4c4f085b0937f))))) (q (q (q (q (w 0x26fc3ae854b052e 0x193c34d86c30e26 0x1bb437786550c9a 0x14cc29683ab0dd2) (w 0x26fe3ba84410ec6 0xe7c3b685810a29 0x27a62c0851693c3 0xb2c4f5c5f30bb5)) (q (w 0x76c00a824713db 0x160428a8517074a 0xe64101876d13df 0x1dcc02881cd0bba) (w 0x13e24f8c52d0a66 0x16bc1bc86158c2a 0x193435786ed0e22 0x152c14b83d30d86))) (q (q (w 0x278423d89f10eba 0x14cc29683ab044e 0x18943b189e70ed2 0x89e31087750882) (w 0x272a4f0c1a10335 0x272e22b83fb07fe 0x14cc29684ed044e 0x18844f38769077a)) (q (w 0xc9419c8246844f 0x272e27689ca8673 0x103a4c0c4bb1301 0x91c00a8585005e) (w 0x56c0ac80c907e6 0x260419c818102fa 0x542f8815c93e3 0x27c4041807f07e6)))) (q (q (q (w 0x26fc27d49f39302 0x26fe3ba8441095a 0x26fc3aa81a113e5 0x9dc05180a51396) (w 0x1440e68399044e 0xef43b985330a5a 0x188431289e70ed2 0x540168264844f)) (q (w 0x5f42f980c9048e 0x100405986110302 0xce44f9845707fe 0x73413b80a3014a) (w 0x243c30d40b39302 0xd3426a892c8193 0x6541838364925b 0x192432349bf8336))) (q (q (w 0x192618882dc8c8f 0x146412c85b71341 0x16de0ef8517046a 0xb5c1b0825b048d) (w 0x268616088c505b2 0x66a4e5c2c70bb5 0x248c27849f38906 0x89c3bc49f58e5a)) (q (w 0x27de2768634844f 0x1a84371c6f30dc5 0x256e074895a93f3 0x25c24fdc8c7002a) (w 0xcfc30d49fd81d2 0xb1c12349ff85ea 0x280e07789709403 0x1ca4160892f0ec1))))))) (q (q (q (q (q (q (w 0x126c2f8864d0bb6 0x11b423884e90dbe 0x11f43b4449b8986 0x1de431287630936) (w 0x89c21383ab0ebe 0x89e29984ed0bba 0x91a24dc5f10bb5 0x17c42f983f30b0a)) (q (w 0x260419c86130c1e 0x1b7e2ee85ee89d3 0x89e1138a058a5a 0xdd2503c44109f1) (w 0x282e27a8a09924a 0x13ea48fc91f09e9 0x27e41734a0d8882 0x254e2208952941f))) (q (q (w 0x1a3c508c6f30d8d 0x110411183d91427 0x19ca50ac2970a96 0x285e0a186738ca6) (w 0xe3c1c6832d1205 0x111c27c4a198346 0x287606f87829437 0x18fe320863f0001)) (q (w 0x190623589e307a9 0x287e13a826d070d 0x288613a826d0715 0x227c511c0671429) (w 0x65a512c8031096 0x13543d64a2782b2 0xfec1d34a29899a 0x28ae28b85c10062)))) (q (q (q (w 0xfcc516c45f134d 0x15a42bd8579048e 0x83450082f4945f 0xbb45174a31839a) (w 0x15ec0e6820d1462 0x28ac28a42ed8ad2 0xf941f389dc9457 0x145c0188015074e)) (q (w 0xb52176c2ed0a2a 0xbe434549dd8582 0x176a345c4fb05f3 0x91c51882c70612) (w 0x1a42517c20d039a 0x194c35146918ca6 0x1a8e16280148ca7 0xf62519c203048d))) (q (q (w 0x19c51ac4410a96 0x19062208640946f 0xe9a51cc1e313b9 0x145c28c8025080a) (w 0x13ea51dc1df0b6e 0x1a2c10e4a3d9372 0x28543a782950886 0x2854412468b80ce)) (q (w 0x146250ac0671026 0x11041e94a3f873e 0x290e03383d69483 0x91a366c6cd07bd) (w 0xc841234a458636 0x7743514a478666 0x1c4a351c2dd05ae 0x292637787138e2a))))) (q (q (q (q (w 0x54123846113d9 0x8824f6c1e103b6 0x152c51a86c90d22 0x292e3fc885300ce) (w 0xfec203807b0175 0xb416b4a4d8062 0x1e044f087a0949f 0xa6c25684d50e76)) (q (w 0x1ba41bc84fb09f2 0xb8c34d86550d5a 0x1fdc13b82750692 0x27860f781cd0426) (w 0x200a03dc02300f5 0x37c3204a5183ca 0x103c3c0839f095a 0x17c41b483f313e2))) (q (q (w 0xb242ed82f50bf6 0x1cec0318a51002a 0xeac1cc80b708b6 0x94c11e880909da) (w 0x200a207c25f04ba 0x1fd2079c0f303c6 0x62406980f313fa 0x5416482f506d2)) (q (w 0x29420c4c23d0732 0x7bc0e98a4b1446 0x63c07980d28bf7 0x103c17a80b3014a) (w 0x17ec00a81890592 0x20244f0820d145e 0x13b41d58a4b1446 0x18940e981ef039a)))) (q (q (q (w 0x110403d847d0c42 0x28142ee848308f6 0x1442998227077a 0x96c16b407b8732) (w 0x84c4c885da81e7 0x14540f38a2f0bf2 0x1774002803103ca 0x12b43454189839a)) (q (w 0x9b40748a4d0f2e 0x145416b83f304ee 0x17e42fe85f10426 0xb140f185db145e) (w 0x28940c48015142a 0x1ec429880b1162 0x7bc0e683ab0732 0xef4113853300a2))) (q (q (w 0x2814310862503a6 0x14b42ee847b0906 0xb144f5824680f7 0xe9c28a418983ae) (w 0x7964f683e70ad2 0xb140c4856f0bb5 0xe6400a81e5103a 0x14b402881cd0bba)) (q (w 0x20720c4c2030a66 0x6240f2c1dd03c2 0x17ba03dc47b00f6 0x14b441281898c42) (w 0x18942f7440f8bba 0x19064ce86688bf7 0x37c35183370f2d 0xb0c2ed468b81aa)))))) (q (q (q (q (q (w 0x1d3c15582470be6 0x50c02a8063046a 0x20f423d86410d16 0x17bc31088531162) (w 0x7bc0e68399081e 0x1ec113853300a2 0x14b42fd8203040e 0x17f42ed440f8bba)) (q (w 0x20ec123468b85aa 0x73418883350cca 0x265c41a499183de 0x2644351802f0a32) (w 0x1440f781cd0732 0x91c155874093c3 0xa0c4f0885100c6 0x27ae0e68055046a))) (q (q (w 0x11041ea8a3f1095 0xa0c010823493db 0x27b44c889e10d46 0x50c337864f0d8a) (w 0x7341d5839913d6 0x146442549e180a2 0x91c19a86a3005e 0x1a8a4f5c39910a2)) (q (w 0x27ac4c889e101aa 0x5402881cd0732 0xe6434582c50586 0x26fa4c8c051039a) (w 0x1c5436240b38166 0x27b44f5c66f13c3 0x68405949ed8286 0x2c405782348167)))) (q (q (q (w 0xe7c28c8790815f 0x110427d83d5095a 0x1b14336864d0dda 0x28740a1866f0c9e) (w 0xc2c18281968163 0xaac12385f30bb6 0x2bc0588055046a 0x169427680a30166)) (q (w 0xeac0e6839900a2 0xc2c182819c8147 0xb32057c5f30bb6 0x21413240b3819e) (w 0x145c1f9874b0556 0x176c2fc85fd0be2 0xd94123819d0166 0x26441cc80a3015e))) (q (q (w 0x2041324085839a 0x8d402a80b10672 0xa0c49b40a38556 0x1cc41a82350692) (w 0x17cc2ed82cb002a 0xeac1cc80a3048e 0x2be4cb88108147 0xffc03980bb0506)) (q (w 0xb2c2c38015081a 0x81c0f781cd047a 0x12841f940b18b4a 0x2c412380b30b0a) (w 0x28c30185f90bb6 0x14b40f781cd0732 0x80c05282070a66 0xc2c12340a380a2))))) (q (q (q (q (w 0x17e42c184a10bb6 0x27bc28b83f30c06 0x294051874a814b 0xe640288813010a) (w 0x14cc10382031322 0x264441181cd0a5a 0x14b429982070406 0x28e4f58142810b)) (q (w 0x204c042829b015d 0x11f4241847b1322 0x81c1de853303de 0x177429685fb0406) (w 0x29614d8996810b 0x2be27c899d0dd1 0x89c207807b0109 0x2c6495846a810b))) (q (q (w 0x17ba067c3110cc9 0x21629685dd010a 0x66c0d080a50e75 0x68403f8180814b) (w 0x5414d80ef0e76 0xcdc0528127132e 0x2bc26a87a10fea 0x11041d583991446)) (q (w 0x27b406a82dc814b 0x19c50a83ab066e 0x16941d580a50ff2 0x20ac51187f6814b) (w 0xe644c080a4832f 0x192c36c846a814b 0x1464375839f0557 0x12b406f880309f6)))) (q (q (q (w 0xb362208a230f02 0x1e1c03380df13d9 0x292207c2cd0ff2 0x84c121827704ea) (w 0x103c02881cd05be 0x2892207c3ab03de 0x16941d586110b06 0x16161cc88091302)) (q (w 0x2892301c6af06f1 0x28bc2c285f90a2e 0x16942ee848308f6 0xce41cc83bd09d2) (w 0x14b429982cd041a 0x7bc51181cd1012 0x130c05244e98756 0x65c13b8275015e))) (q (q (w 0xb3440484e90426 0x7bc0e683ab1446 0xef4299852d00a2 0x11f420740a58882) (w 0x65e1d581ef032e 0xb042f7847b0d15 0x177405281971026 0x89c1de85330a5a)) (q (w 0x1cea052c08500f6 0x28d20cbc06700c6 0x292051c0670146 0x29629685dd0bf6) (w 0x145a166c8c309f5 0x3fc174440f8b06 0x28bc2078a2489d3 0x17bc31286211162)))))))) (q (q (q (q (q (q (q (w 0x14b40f785dd0756 0x161623d84830a66 0x50c06a86490cc9 0x202c03388250c82) (w 0x18943108853107a 0x16140f785dd0bde 0x89c03d8085014a 0x12944e3407b8a5a)) (q (w 0x13d406c80e10206 0x19a437481430282 0x10ec21a899b0caa 0x23640a04085815e) (w 0x246433540a585d2 0x21040f7899a8b0b 0x18ec31c80008bf3 0xf3423384fa8c73))) (q (q (w 0x203c03382210286 0x14640e988291476 0x18ee45c839f1146 0x3d43dd815b0339) (w 0x2140a084c309aa 0xfcc033827704ea 0x28ec2bc880f0426 0x22dc0f781cd1456)) (q (w 0x210443b87f11172 0xe6406f879b1146 0x27ec3cd408580a2 0x11ac03384ad101e) (w 0x7341cc80850286 0xe6431d882900a2 0xdd4141831103de 0x1ab436b86e906f2)))) (q (q (q (w 0x17e432a86690d12 0xef429985350a5a 0x2164208349117a 0x5f405684830329) (w 0x1eec3cd81a102b6 0x130c26a84a3095a 0x2bc27d845907e6 0x16fc2e2843307fe)) (q (w 0xde41ba82830622 0x13b41cc86ad0dd2 0x2144ce83491172 0x14d429681ef1082) (w 0xbb2042c8bd077a 0x11ec45181cd0bba 0x1441cc80850906 0x22f41de85330a5a))) (q (q (w 0x215c3178a04810b 0x27ca042c8bd010a 0x28ec45140ad835a 0x14cc41488b90732) (w 0xbb629685dd0bde 0x1eec22cc35509d1 0x88c14c8753015a 0x1954328869b0d1e)) (q (w 0x9dc13a86bf0d8e 0x84c2a58067146a 0xeac23e82ed101e 0x21402881ef039a) (w 0x18d42f740ad9082 0x14b427685dd015a 0x2772056c0850b4a 0x11ec5178829064e))))) (q (q (q (q (w 0x1a3c11081d30906 0x28d442b86c70ca2 0x203c511854b00ce 0x22e404280ad040e) (w 0x7bc2ee83ab00f6 0x11d203dc2270a66 0x2b60838085941e 0x1ee03d84ed0921)) (q (w 0x19bc113c7150d19 0x238c473847485db 0x12b427a44e9820e 0x17e64d586e88a6b) (w 0xb9a31dc1030281 0x1c743364641820e 0x4f4325c6af0c93 0x247a327c3790c9b))) (q (q (w 0x12b43c24651899a 0x19b608087a48ccb 0x1b72345c05d0285 0x254c41e468d9262) (w 0x80c4e886a28d8b 0xb044ec46a3839a 0x50236cc1cd0426 0x19c0a0492b8c96)) (q (w 0xcf249bc6691263 0xb9a4a9c2610606 0x268a32ac6550d36 0x243427c498181ea) (w 0x264650b86f4921b 0x275a4cbc92509f5 0x152c40e83d3073e 0x81c35f87f5052e)))) (q (q (q (w 0x26b436e88110e4e 0x209440989a90882 0x20a440c86210c4a 0x122c29983ab03de) (w 0x243236ec07b0a5a 0x1334362490d8882 0x265441846c5935a 0x188424586c50ffe)) (q (w 0x26a4266890c8d8b 0x834362884710a6 0x188431286a30db2 0xf1c1f683ab03de) (w 0x1440e688ef0916 0x215a351c39900f6 0x272445e862f135a 0x1b161d581ef1082))) (q (q (w 0x23142ed811508c9 0x96c12383010606 0xb0410689df05ae 0x23bc35188890d8a) (w 0xf1c1f683eb0dba 0xe642ee81cd0916 0x17bc03d853300a2 0x1afa03dc52d0bba)) (q (w 0x12b432843ed8e4e 0x1a8e256879a8a67 0x1a22362c0710171 0x171234dc69b0e4e) (w 0xd5447b45c58c42 0xc3418585da8dbb 0x23de14a837a91df 0x243617589f908e9)))))) (q (q (q (q (q (w 0x29124cac1a7017d 0x334232499b864e 0x272620285169357 0x284c1eb49d78a32) (w 0x27ae06f84e893b3 0xdea4eac9d50445 0xd3430d464d8c9a 0x46c17a49ed89b6)) (q (w 0xd54085890c93df 0x88c176814293e3 0x12424f9c0670a96 0x19c11149f9877a) (w 0x176a502c54b13f7 0xfc42b6886d1356 0xa8c4cd486d8ade 0x1e124d5c38d0712))) (q (q (w 0x144c16a4a0f81be 0x31c0784a158c1a 0x174c12982d4942f 0x4ea511c2590c1a) (w 0x11141ec413b91ce 0x28ae04b80be944b 0x16ba517c58d0c2d 0x1c7439447258e4a)) (q (w 0x187e4d8861e946b 0x24a430d4a3b88e6 0x18b42f749298ce2 0x29162ee8553147f) (w 0x292e11c823d06d1 0x17742a7850d0a79 0x29464f183da949b 0x293e1608a4f13b9)))) (q (q (q (w 0x1bfa529c12910e9 0xcb41234a558de6 0x1634295431d863a 0x14ac48a8474865b) (w 0x1b1e52a86c694af 0x8f416181eb05a9 0x13c02882f694ab 0x31c016887494b3)) (q (w 0x296e16082d713ba 0xf5a52ec4290b41 0x143429c4a5f91a6 0x298e38e871094c3) (w 0x1492532c70d0b5d 0xd6c18e4a678b1a 0x149a534c38d071e 0x28d437d4917922e))) (q (q (w 0xe3c1588902946b 0x1c5437e4a6b8712 0x29b607582dc8dfb 0xe32361ca630d85) (w 0x266c4818a6384da 0xabc4814a6f864e 0xa02538c389071e 0x240c1518a73812e)) (q (w 0x29c4193899b14de 0x29d62e982d694df 0x3c253bc20d05e5 0x2c315860f0972) (w 0xd5c1234a798006 0x29f60ac830e94f7 0xb7253fc9b108e5 0x1832540c0210046))))) (q (q (q (q (w 0x16342934a838aee 0x2a1e315894a950b 0x14f24b4c26f12d1 0xb0c4b44a89808e) (w 0x2a2e1c782d705ba 0xf6a546c5d705a9 0x175c16c4a8f888a 0x191e32380009523)) (q (w 0xf6a549c1f51155 0x298c1794a9580ca 0x84417b4a6386b6 0x2a661d8890c952f) (w 0x2a6e41e810b0f6d 0xda254ec6dd0f71 0x79c16c4a9f8602 0x2a8e13c82f29543))) (q (q (w 0xb04462827505ed 0x24162c68904954b 0x17242f98aa5048d 0x16bc36183d8954f) (w 0x2312554c4450b1a 0x2a9454f4aab8bca 0x3cc16c4a9f918a 0x136c1a6890481e7)) (q (w 0x1ad635b86b4955b 0xd8c17882770335 0x2ac613682f0955f 0x27b2559c3b10a51) (w 0x1ee455ac4db14fe 0x2a7a55bc0f50236 0xb0416b8aa51342 0x1cc414c87749573)))) (q (q (q (w 0x16341d88a568e63 0x11402480b694af 0x6c4481838c9577 0x1bdc1f683d6957b) (w 0x2c00180f087db 0x2afe02682f28def 0x91a37dc71d0df5 0x14da38ec32f063e)) (q (w 0x2ac41c64ac18a1a 0x1945124ac386b6 0x1ca426d89da944b 0x2b1614c885293b7) (w 0xde233ec6b70cf9 0x42c4204ac78d6a 0xac41c74ac98f76 0x173c28d4acb864e))) (q (q (w 0x174c2b4860c959b 0xcac1c482d71516 0xa412e81ea9517 0x15bc2fb4acf8396) (w 0x168e2b585a28bef 0xf221e2c3990789 0xe7428743c98732 0xf1e1cc83c68a1f)) (q (w 0xe9a232c39b08c9 0xe5c1d443a7872e 0x84e0e682128753 0x85210bc1cd042d) (w 0x15ac2d04215839a 0x161e2b485868b43 0x7aa2c4c5690b11 0x72c0f441eb8396))))))) (q (q (q (q (q (q (w 0x7b60e581ec83d3 0x2ca568c5e11189 0x17842f740b38616 0x254e30089528617) (w 0x29724b4c1cb12d1 0x3ac4674a5d8ad6 0x15d62b28574919f 0x7f22b9c5650ae5)) (q (w 0x7240fd41fd8392 0xeee1ca83ba83f7 0x7522cbc5670b2d 0x17844f741d5838e) (w 0x288e19a8a2293df 0x273a518c5e51461 0x91452a49cf8ad2 0x29c60d68a7094ab))) (q (q (w 0x295a20cc4d90831 0x6b45374a578a8a 0x232e13888ca94df 0x2aa24d0caa51341) (w 0x19140004aa98a8a 0x18f631e80008c8b 0x8da000c6430001 0x1a5411b46438d26)) (q (w 0xbfe35282fe846f 0xf7a349c6cb07bd 0x1b441ef46958d9e 0xfe636983f887bf) (w 0x107639386d50839 0xfe217fc72305fd 0x1c5432e43f98e46 0x197e379865e8cbb)))) (q (q (q (w 0x19ea338c6f30ce1 0x1adc33c467b8de6 0x198635b86608cf3 0x18f2321c71f0c85) (w 0x1c84349463d8e42 0x1a0638d86808d27 0x2352c71b0d75 0x1c2411b40018e12)) (q (w 0x195e3738656846f 0x191233bc6e70ced 0x1b9c34a46458dce 0x196e355865a8d2b) (w 0x52343c6ab0d0d 0xe6c00a43e987d2 0xe5e1cb80148737 0x52355c7cd0029))) (q (q (w 0xe4400a46b790d6 0xe661cc80148723 0x521cec39d0029 0xfbc00a43e387c6) (w 0x1aee3fe801487df 0x52365c8630029 0x21e400a46cf908a 0x1b4e43880148da3)) (q (w 0x5236ac85b0029 0x219c00a46e7905e 0x1c263b380148de7 0x5238ac85f0029) (w 0x1d1400a471b902e 0x563c580148e3f 0xfca009c01307e5 0x241f947218fa2))))) (q (q (q (q (w 0x3e00783f28013 0x143a1f9c7e70e41 0x73c059450f83a2 0x1aae0e286aa8167) (w 0xe4235bc7e50d6d 0x7441ce43918f9e 0x1aee3df86ba873b 0x1b3a365c7dd0d95)) (q (w 0x1fcc36846cf8f96 0x1b4e3f586d28da3 0x1b9a36ac7d50da9 0x1f8437946e78f8e) (w 0x1c263ad87088de7 0x1c6a38ac7d90e29 0x1ce438f471b8f86 0x563bf80148e3f))) (q (q (w 0x232a390ca3105e1 0x15742db47238016 0x47c08a86ce8b6f 0x3c00988748e4f) (w 0xe5a39cc8b50012 0x21d23a2c11f022a 0x14f23b3c11f022a 0x1f36103878b8bca)) (q (w 0x1cbc3e8c65305c9 0x17cc156833a8fcf 0x15dc309860b0b8e 0x15ec19e47fd8ab6) (w 0xb7416c85170586 0x205e2ad81df1522 0xb6215ec26f0579 0x207a417c1df058a)))) (q (q (q (w 0x163440f48458762 0x77416c485b904a 0xabc53d485f8582 0x218e1c783890546) (w 0x1c74151835b0719 0x128c27b486390c6 0x196e32d809089ef 0xb0c433c02d05a9)) (q (w 0x9bc123886b94aa 0x2a2c1c783891446 0x21e622083da90e3 0x16160a1858508d5) (w 0xf6a465c4ad01be 0x97c2c34a31947a 0x183c16a84098812 0x28f62e485cd0c1a))) (q (q (w 0x184c307825912c5 0x15c42c585aa92c7 0x21c6195887094ab 0xb5c016825f03d5) (w 0x184c30785d305aa 0x2b4e0f7821e94f7 0x2b56161886b05ad 0xabe15782a3048d)) (q (w 0x149a56bc0f90c7d 0x186a56cc58d03ea 0x174c3084adb898e 0x132626484f495bb) (w 0xb860a082e10445 0x16aa30ac6150b5d 0x87a2d5c5650ace 0xafa56fc1c9038e)))))) (q (q (q (q (q (w 0xafe2f884e508be 0xb14230812701a5 0xb82570c0e902ae 0x1d2a170c6910ce6) (w 0x1852571c7b1035a 0xb8430ac6f50e32 0x444000866685c3 0x1a5438285748003)) (q (w 0x36408186468223 0x199e0a1814101c2 0x1c1607c80d90279 0x199c02d80570c8d) (w 0x13441ef46678e0a 0x1c1627d84f90956 0x2b6c572c90f09e9 0xb9256dc4a5098e))) (q (q (w 0xd7417a4ae781f2 0xb04575c12f15d3 0x20fc3dc8aed8bce 0x2bc626384f495df) (w 0x12942644af3894a 0x36407b813c8993 0x2bde2f9860e95eb 0x8de18b82370d4d)) (q (w 0x50218bc4a715e1 0x6843c344a781fe 0x7d429446a78e82 0xd5426a861c95e3) (w 0x139c272873895f3 0x35e06b864495f7 0x2400780130d9d 0x2bfe2b885a895fb)))) (q (q (q (w 0x20d255dcabb00a5 0x13ea580c84b15da 0xd4430d4b03887e 0x15c07e814086a3) (w 0x2b5e0818ad6960b 0x1cd2583c1d313b9 0x19a20dcc1b90346 0x4b443a4b0991e2)) (q (w 0x4c45294b0b824e 0x99c134861894a7 0x2c362b3861884cf 0x29ca587c2c105ad) (w 0x9e44e84a7386c6 0x1b422b5c1cd0ad6 0x882588c1310252 0x50a589c1c9038e))) (q (q (w 0x16e02d8b1581c2 0x105620a841b0a49 0x1e6a20dc0670285 0x2c3a58bc32b0652) (w 0x19c1104b198656 0x2c7621a86cc9637 0x2c140a080f70c79 0x2c7e19589dc81ef)) (q (w 0x2c8636680d90c7d 0x2c8e16d85d30c1d 0x159c30b4b258656 0x2ca61a1861a964f) (w 0x185a595c06707b1 0x2cb626884f90826 0x7aa597c031072d 0x15c31d4b318afe))))) (q (q (q (q (w 0x2cce07a89308c77 0x1b2a59ac01b0441 0x2cde0048013001e 0x89259cc5e71189) (w 0x2cba59dc14305da 0x4bc17d4b2f8396 0x2bf64288afc967b 0x11342cc83bd0861)) (q (w 0x271a59fc4e70132 0x16c2648b0515ea 0x2d0600486ca938f 0x2d0e142828d0d2d) (w 0x2d162cd820d0a71 0x4c004800f0da9 0x26e41ed4b479106 0x14da5a4c4f91373))) (q (q (w 0x88a5a5c4850baa 0xdd25a6c379133e 0x26ec27d4b4f8d6a 0x2d460f782209377) (w 0xdd2594cb2912ad 0x199a5a9c6490d5e 0x2ca41ef872f0ce6 0x50a5aac28d050a)) (q (w 0x12d439c4b578c96 0x17cc3084b598976 0x1ab446b82e496b7 0x15045494b5d86f2) (w 0x24a649481409527 0x11625afc1f50441 0x91a5b0c14111b2 0x17cc29e853704f2)))) (q (q (q (w 0x184c307857f0b9e 0x2d8607f8b6096c7 0x232622c89c11191 0x186a5b2c5f30c19) (w 0x23645734ae595ca 0xf7c31f866716cf 0x13543dd46678d9a 0x2a7c435836896d3)) (q (w 0xda65688aa51572 0x21ae4ee8a4f03d5 0x24a25b5c59b0a7d 0xd341b4892981ea) (w 0x1f7444e87b109aa 0x8821b4c5df0432 0x15fc30642ed85da 0x12125b6c24713a2))) (q (q (w 0x84403d86cb08c2 0x74c11085491132 0xdd418889dd149e 0x19bc32482270d5e) (w 0x22744d080d50286 0x263417b833f03de 0xb041b4812f15a2 0x26dc1eb43698bbe)) (q (w 0x271c35c86ed0776 0x3de582805b01ee 0xde42c582830b89 0x192447886af0c3a) (w 0x147c2a980f70cd2 0x2d2421d84350866 0x16c31f40f789aa 0x20d235ccb0515ea))))))))) (q (q (q (q (q (q (q (q (w 0xda6450806706d2 0x212a4e3c39f07ad 0x292c435436986d2 0x8642408ad1153e) (w 0x10ec59444818bbe 0x13e45798413050a 0x1abc376861d06f2 0x50c334864911e2)) (q (w 0x268412380d50492 0x227444d87db10c2 0x2634552833f06c2 0x177c240812f15a2) (w 0xda441a884b0986 0xb921b4c0671142 0x263646b84818692 0x1a5254fc6530e01))) (q (q (w 0x1b32582c4d1098e 0x1862594c4d1098e 0x2d9c0a04b498e5e 0x18625b3cad70c7e) (w 0x251c3444b6f91e2 0x10ec0708666928f 0x2b6c5188585086a 0x16641de853e9463)) (q (w 0x754176814096e3 0x1a22340c68115ae 0x7541108b73933a 0x21843ed86390cfe) (w 0x2d525bac10301f2 0x12ac1ed843509de 0x19bc2c289e1094a 0x2dd41d1805b01c2)))) (q (q (q (w 0xd240528b4d051a 0x13be43087db1136 0xe8405784d10ccd 0x2be1a483cd0746) (w 0xf3644e800f1681 0xf342cc83bd1695 0x188415f833712da 0x232c3c88ae11146)) (q (w 0x1ec407a8103015e 0xd245b08adb014a 0x13bc2a185491132 0x21843ed889b0bbe) (w 0x13e420b8920815f 0x199c5948435137a 0x2b6c1d183a116ce 0x2b841de83cc882f))) (q (q (w 0x1ec44b68b630be2 0x188407b833712c2 0x28c43c884a31146 0x1f742ef84171196) (w 0x21843ed889b113a 0x3de1a488a10aa6 0xafc4b68b710799 0x2b844518621066e)) (q (w 0x3fc06f87b10f22 0x1abc32481410286 0xd2407b821b06f2 0x7d40f988990aa6) (w 0x22842ef80af03de 0x2be1b480671096 0xf36255843b09e5 0x1ba40a1846909e9))))) (q (q (q (q (w 0x105e261899d0cd2 0x13e41e684350ccd 0x1acc324892300b6 0x3dc10d83790d5e) (w 0x7cc44d88611132 0x2b6c20b81c903ea 0x25b207bc4c30692 0x212a0f9c621066e)) (q (w 0x19c1b480af01ee 0x3de2a5889e815f 0x50c1ed84671419 0x1acc32489b71246) (w 0xa5c49f84410d5e 0x19c42580f7113e 0x266a057c0af06d2 0x29c453789ab04fa))) (q (q (w 0xa94123421b835a 0x2d4417b42b18562 0xcfc3378929044e 0x74c06a83870286) (w 0x2b544ee8b0f0562 0x228a1b4c2c10432 0x1f741b484178656 0x2c043d884d5113a)) (q (w 0x17bc2a1836d106a 0xda603385df0c5e 0x11a60e781cb05a9 0x1a043768b2909e5) (w 0x50c1d183a10c92 0x92425680df1196 0x68c48184430f22 0xe3c5b087b115c6)))) (q (q (q (w 0x226415881f5070e 0x227444d87db10c2 0x19c10c8ad508d2 0x154c2a18369082e) (w 0x177c057862f0bde 0x5c407843699142 0x50c46184f889df 0x12142ea853c89e7)) (q (w 0x1a0631288a28ccf 0xb5a494c0af1142 0x3d406a84850bb2 0x1bd433981410286) (w 0x11044dd84fb0756 0x228c53d84a3113e 0x150c20b80670432 0x2bc2ef89290bde))) (q (q (w 0x183220bc3691142 0xb5c16e85d30812 0x19cc0a180d50813 0x29ec25184f50dea) (w 0x1a0403388a30656 0x2bc1b484170986 0x13c2057c8a10432 0xcfc48943699372)) (q (w 0x1dfc1948468882f 0x22c410d874e8d03 0x4c00786d29253 0x126c1f949b99162) (w 0x26f61ce8399039e 0x14f429b82790425 0x180e32486029463 0x2d72287c56d0a1d)))))) (q (q (q (q (q (w 0xd244bb4a6f8692 0x2b8e17c822292ef 0x25d2562c2951589 0xb5a580c34d09aa) (w 0x194c4cc486790ce 0x2b660fa8ad90e02 0x2d0627a890f0c2d 0xd8c53b4b4b8b1a)) (q (w 0x2d4609b849094ef 0x2da057c0af09da 0xd344ba4b558126 0x2dc626a8ae496cf) (w 0xb525bac0ff0f59 0x173430688671662 0x1a6c1104b318b92 0x2de621185a096ef))) (q (q (w 0xeea5bdc6bd0775 0xf525bec3d300b2 0x2df41ed4b7f8756 0x105620a84f896fb) (w 0x105420984110a49 0xe541c983d28827 0x134e26984f8882b 0x11925c0c1ff05e5)) (q (w 0xf9425f4b83819a 0x110c27c44bf8982 0x2fc00f808c8983 0x3ac16b4b85817a) (w 0xd9c120836a970f 0x102c0b9808c86cf 0x2e405f8257004e 0x95e2bb860a804f)))) (q (q (q (w 0x2aa21b5c5e5152d 0x114544440b8762 0x26264c484f49513 0x16c248fc3b1123d) (w 0x11044964a97888e 0xd3426a89649553 0x2e2e37488f11713 0x2e362d78a4909f5)) (q (w 0x2622598cb311479 0xcc43c04b8f8946 0x15ec0f185169723 0x17742a985ee9727) (w 0x14dc03d8538972b 0x23042c6861e80f7 0x2e5e26784f88c3f 0x19425ccc36313dd))) (q (q (w 0x143428b4b9b8762 0x2e7e2ac85ee973b 0x2e862a7850d0a29 0x9f45514ba38ae2) (w 0x2e961088a4c9547 0xb042f08abf15a1 0x2e9e51a8526957f 0x8525d4c621173d)) (q (w 0x13435d4bab809a 0x2eb617a82f3018e 0x17742a7850d00f5 0x2ec62a785ee975f) (w 0x106420e4bb38bba 0x10664688591075a 0x2ea220ec9150a49 0x102a480c5771202))))) (q (q (q (q (w 0x234423a440b80c6 0x27741ab8968922b 0x2ede35f83d8976b 0x2ee617880490335) (w 0x218a51aca350c31 0xccc51c48638382 0x2eee0e482e28667 0x1d0a5dec10708e9)) (q (w 0x10cc22a83d500c6 0x176a5dfc393072a 0xad43a14bc18a1a 0xad602a80630466) (w 0x1d0e06f84ad08d5 0x2f0e266834911d5 0x157c4328af10ff5 0xf4c220886f0aa6))) (q (q (w 0x27841c983950a86 0x162c5d74bc58dfa 0x18745e4c861178f 0x2f2e30f872d10ca) (w 0x14d25e6c3951779 0x1f443724535899a 0x2f46312895c979f 0x42c5e9c4cf1311)) (q (w 0x2f5e0ef82dc97ab 0x5860db81ab02c1 0x2bc25ecc3310c25 0x35446e4af1872a) (w 0x2f6e2c0861091bb 0xdea5eec33710cd 0x188c4a54bdf8d6a 0x246e48d874297c3)))) (q (q (q (w 0x2bc25f1c48b10b1 0xa541bc4af18a92 0x290e52187fa97cb 0x29061c983951481) (w 0x21da5f3c12d0909 0x15dc28b4be98312 0x2fb61d3851897d7 0x234c5de4bef93d2)) (q (w 0x2ec44304bf187ae 0x15145334bf38bba 0x58408c819a94cf 0x18c0a041618016) (w 0x2fde0fa89ac97eb 0x26a25fcc3951351 0x24ba5fdc6ff0dc6 0x26c43178843099a))) (q (q (w 0x8ca4d8c3951352 0xefc2424bfd80de 0x2ffe4818384877f 0x14625b2c57716c9) (w 0x2bc44324c018a1a 0x41c2404c038aa6 0x301613085888903 0x10524c2c9850d7d)) (q (w 0x1494508c6ff1422 0x94c2074c078a8a 0x2d9430682470b9e 0x16f42e3827313a2) (w 0x1f3c5df85770ab2 0x21925dfc62310d2 0x299e1ca85dd14ce 0x17bc2a1855d1485))))))) (q (q (q (q (q (q (w 0x21845df886f14ce 0x1bf440a88770c46 0x1d945de86e113c2 0x21cc243848d10b2) (w 0x290e4168393072a 0x153c4328a1115e1 0x11042a1882d10c2 0x1052508ca4310ba)) (q (w 0x11042a18395130a 0x155c4328a4310ba 0x17ba4c2ca110ff6 0x28464c2897d14ce) (w 0x10542a286df10c9 0x21742208a110d7e 0x16ba4c2c9851486 0x1b8c5e54a11852e))) (q (q (w 0x299e266839508e2 0x23042a288d30829 0x163460348d38882 0xd2430c4bbf872a) (w 0x23c45e4882d1797 0x2efc43284150d7e 0x210c521885d0882 0x10564c288770c4a)) (q (w 0xb725e4c0f505c9 0x27a41d38605005e 0x301e0ef85190a2e 0x2052604c9110c39) (w 0x1fec430850d180e 0x219420a85430a96 0x217443b8441177e 0x17ba20ac9851486)))) (q (q (q (w 0x21bc24588591362 0x20b4521885d082a 0x26142ac8860930b 0x20524c2c41510de) (w 0x21842bb851703be 0x1bf457888770ff6 0x17ac43289a90dc2 0x21644c285cb0bba)) (q (w 0x217441683950916 0x261620a886f1486 0x2f0c42182b51199 0xe5405681ef099a) (w 0x21745e686e1178a 0x1d9441681071486 0x2fcc43240ad930a 0x1bf405687fb15e2))) (q (q (w 0x20b44d88bcd0dc2 0x26143b2841510de 0x253a056ca4310ba 0xcdc43b42b5866e) (w 0x14545ee83a69087 0x7cc54185cf0ba6 0x2bc42188770aee 0x1e2420a886f102a)) (q (w 0x21741c980ad1196 0x26143b280671486 0x21bc31088768f13 0x300a3c4c789082a) (w 0x19c3c4854307da 0x21bc4168393072a 0xfb64c28765082a 0x21642ef855f17d1))))) (q (q (q (q (w 0x1fec20a886f015a 0x108c2df40ad87da 0x16742df43ed8b8e 0x2b60568872882b) (w 0x88a3c4c2090461 0x81c118482d83de 0x233626688d29087 0x14624c2c94905f5)) (q (w 0x21943fd850d03c2 0x290446985430a96 0x133c43b8ba910de 0x21cc2f0848d10ba) (w 0xe5423a86e113c2 0xe44091885901ea 0x46c3d4811f022a 0xcfc53347a9815a))) (q (q (w 0x97c2d9872110de 0x217442c85ef00f6 0x122c2a78ba10a32 0x17943d48869091a) (w 0x1ea6439850d015a 0xbea469c627129d 0x2ea443b49b18bce 0x1514533c86f1487)) (q (w 0x290a578c0ad0bc2 0x21ba521c0ad0bc2 0x217442c8a43119a 0x2194439848d0916) (w 0x21723d4c8610f52 0x81c17b48cd891a 0x2efe1f284ea9487 0x23325e2c33f158d)))) (q (q (q (w 0x154c0c44bcd97f2 0x21bc5d4886097bb 0x2b42f08a4110ee 0x2f3437089e1119a) (w 0x2bc443048cd97c6 0x152c42187fa9483 0xc428b85b310de 0x14342a180ad004a)) (q (w 0xb1c13e824695e3 0x81c0ed82f705e2 0x21a605688690f9e 0x21a43fd854b14cd) (w 0x1d141d384050a2e 0x2ebc28685ef15e2 0x2174520886510c2 0x17844668543091a))) (q (q (w 0x1d163d480ad0f9e 0x1ea60ef80e705b1 0xc3a3a2c74510e5 0x77c4ef415f82be) (w 0x217613985a08f9f 0x21860ef82c305a9 0x8ca432c29d1279 0xbca434c2030542)) (q (w 0x17944e548cd8bca 0xd3c1a98956927b 0x7a601881e886a7 0x96e28b851504b6) (w 0x15dc4a7860b0b9e 0xcdc3c349cb8c42 0x299e28687cc9483 0x2bc6123833916b5)))))) (q (q (q (q (q (w 0x2400780130e11 0xc1c0b14bcd8ee6 0x235c08382e482c7 0x22c400489b897c7) (w 0xa400f822a9373 0xb4010822a803f 0x58e0b1819497d3 0x3ca5f9c6251515)) (q (w 0x15445334bf981da 0x1f7c1d889ac94cf 0x2ef24d6c1c90bba 0x123435087590dc6) (w 0x1f7c3eb89990762 0x26b60e485dd135a 0x42c35086e308e5 0x1f5a476c8ed1807))) (q (q (w 0x7743de80af090e 0x4c409486ab1542 0x302e16089df0fa6 0x293c16b80c70d55) (w 0x2afc17981ff13a2 0xb043f181c515a2 0x2fa442f4c0d8bc2 0x30462ae87da981f)) (q (w 0x1f6a609c0430466 0x304c35580c7105e 0x3b4550482f981e 0x47c08a86ab181f) (w 0x29843ef4c138582 0x274c56f85430a8e 0x1fa414b83790d5e 0x1ef43ed85e11752)))) (q (q (q (w 0x9d413787c9105e 0xb041ad8aa51546 0x1f7a417c33f0bc2 0x29645d28b010b1a) (w 0x27f45f086ab0fae 0xd843ce8309149e 0x91c1ab87c9052e 0xb540ef87bd03c6)) (q (w 0x7143f1882f13a2 0x1f6c5d487e90582 0x274c50249fd8bc2 0x7243ac83790d5e) (w 0x2e2c3ef4c15852e 0x1354256821109ea 0x304c3eb86ab05ee 0x1df460a848d01ce))) (q (q (w 0xd5c3ce87c913fa 0x1fa412387bd06c2 0x1f6c5d481e303be 0x274452782d705aa) (w 0x1f8c0e2833f105e 0x19320e2c5e10582 0xc4419587c9052e 0x35406386ab149e)) (q (w 0x30343de80f5157e 0x1d642f08ba90fd2 0x1df60e28ad11826 0x4946058aad0f39) (w 0x83435582970fbe 0x1b6455083110f92 0x1f8c3be82d71632 0x1ef416082f3157e))))) (q (q (q (q (w 0x17845d487e9181a 0x7145688c130eb2 0x2d4c09e41c58fb6 0x7160e287f08d57) (w 0x2ea3bec35b1701 0x2aca05dc0bf02de 0x4c44ac416f8392 0x7160e287ec8fc7)) (q (w 0x20be0ee80210461 0x2a124fec20d14c1 0x5bc3ef4a6192fa 0x2ace2668616950b) (w 0x26625a9c0610285 0x1bf42934b8b8392 0x161c3064c0b8d3e 0x12343f64c0d896e))) (q (q (w 0x305631187ec9827 0x41c1c4833f1531 0x25743e987df0a0a 0x17bc2e485df0bba) (w 0x7143e281c90656 0x1fb460a8c130eb2 0x17bc4d687d2982f 0x26b660b87c9090e)) (q (w 0x30540e287c50a86 0x26b43e24c178fda 0x26b63f68c15038a 0x235c24386410fa5) (w 0x72403382210d12 0x1d640e287c5038e 0x190660b87ed1826 0x26b43208c110f79)))) (q (q (q (w 0x4dc4f246418fda 0x17ba609c641135b 0x304c3e985df1822 0x77c5f587e89827) (w 0x1bf40b787db0a8a 0x13341d884710dc2 0x17bc2e585dd0fbe 0x1d6424587d31822)) (q (w 0x304632087d71826 0x15241d88bfb02dd 0x177c2ee87d30fbe 0x78c207416f8bde) (w 0x19040b787d697f7 0x2c6a0b7cc110f7a 0x41c173869f044e 0x30443de81c70392))) (q (q (w 0x7143e2816f0a86 0x133c05381869637 0x6f43ce87370216 0xe1c1c7833f0352) (w 0x1f5c0e287c50656 0x2a12053c2830c82 0x1f2414b87e90aa6 0x19ec1108adf014e)) (q (w 0x1a7c35082270dfa 0x30443de81c70392 0x2c6c3ac816f0a86 0x61e0d48388814f) (w 0x1e745c587c90656 0xb9c5dd810b067e 0x7143e281c9014e 0x1fa2053cb1b0eb2)))))))) (q (q (q (q (q (q (q (w 0x156434487df14c2 0x19c0578b130a9e 0x1f5c0e4848b0eb2 0x150c60887bd0c82) (w 0x1fb405387d302de 0x176c2978484814f 0x29c31287ec82df 0x19ee37d8526838f)) (q (w 0x724472858d174d 0x162c5d787da8393 0x2eec329872f0c32 0x19043eb81c50f8a) (w 0x18dc1a481c90fbe 0x29c32081c50f8a 0x7160e387c90b4a 0x7143f486210fd9))) (q (q (w 0x15143f441c5814e 0x301a0e3c0a70c42 0x29c2a187db0a1a 0x71e0e281c70fbe) (w 0x1fa40e3854b0f79 0x71405387ed0c42 0x71620283a6814f 0x29c3f841c7804a)) (q (w 0x72622184fa814f 0x1212320c20316d5 0x6a45ff473781ea 0x1e7618d88608eb3) (w 0x1ef629c8429078d 0x1f165d7858b1565 0x1f2620682630b0d 0x1f023e9c4ab1605)))) (q (q (q (w 0x12e430740a7814e 0x1f5e14f8a2a8f83 0x27f23edc34d06e9 0xb1c53e47df8bca) (w 0x96612c85868fd3 0x8823f6c61506f1 0xc41d347f180aa 0x1d163a2876493fb)) (q (w 0x29da03dc5dd00f5 0x17745e047658bca 0x240631089009457 0x21a23f1c5e70fc5) (w 0x155432048698aaa 0x1c8e1f587228c83 0x24a2088c5650221 0x18ac43149298fd6))) (q (q (w 0x106626c841890c7 0x301a0b7c5e302dd 0xf8422d44d98aba 0x172c29f445b88ba) (w 0xb143d4445d8a76 0x14fe2ac89ca8a77 0x106230fc4cd0c3d 0x101c0be4419886e)) (q (w 0x75c58f417d8806 0xc00584ee8f53 0x129425583de89df 0x29c06e80d69397) (w 0x37625c82b481af 0xad619b8a7512c1 0x6024e2c0671389 0x5923e4c6130f92))))) (q (q (q (q (w 0x5fc0c08005034a 0x25820bfcacf03d6 0x622530c5f1096a 0x173c28b4a778abe) (w 0x212a542c5771506 0x10143094adf8ab2 0x4fc4738bbc9607 0x239e08380670762)) (q (w 0x145c589c40313f9 0x2c6e2bb89010a2a 0x2b7c2f785cb1096 0x157c1854adf8c42) (w 0x23a6474813c96d7 0x14925c5c2fd05c5 0x41c09f4ba78762 0x2f0626d87b09777))) (q (q (w 0x1f2259bc89d166d 0x8c23e4c3310972 0x11d25ffc06f040a 0x198c0724c078762) (w 0x752072c0a70c72 0x43407241d58496 0x1842125c1070212 0x93408846638972)) (q (w 0x28ba608c5a90b5e 0x1c9430e49119222 0xd5408582e88e4b 0x305626b86169827) (w 0x18e260bc1010281 0x29c31e4639814e 0x191e05386468c7b 0x191231fc0a70c7d)))) (q (q (q (w 0x29c34b4645814e 0x1a6605386988d2f 0x2321c0a70c85 0x29c4ab4001814e) (w 0x2d0e0538b4292af 0x1ae211bc0a7046d 0x29c59046b9814e 0x2b5e0538ad69643)) (q (w 0x2262053c0a706a5 0x2daa1a9c5570aba 0x1a140fd4c198c42 0x238417b4c1b8c8a) (w 0x307e2d185c0983b 0x1c925a7cb4f0e5d 0x11042d74c218882 0x309608388e89847))) (q (q (w 0x4c004800f0e29 0x191c1ef4c279122 0xdec1a08b429853 0x100c5814c2b86ea) (w 0x184c2f884bc9607 0x8c1164c2d8c1a 0x7345194c2f8466 0x43e31e810e9467)) (q (w 0xcea31ec10111d1 0x14f219dc2390482 0x30c62f182090786 0x1b32072c0c301c9) (w 0x165a265c4cb098a 0x7fc500426984d2 0x165e2f082f105ea 0x290a500c3a11851)))))) (q (q (q (q (q (w 0x22c0bb4a438bca 0x15a42b7860c82ef 0x14544fe85169867 0xf9e2b6856907ce) (w 0x2f9a61ac047078d 0x48c17b4be78786 0x30e60fa82e2986f 0x29261dc8f111c9)) (q (w 0x251c5024c3d83ea 0xcac411494783ea 0x2eac17a4c339866 0x2eac1794c3f85e6) (w 0x88a5d5c2c1118a 0xbc1d34c4180c2 0x145c0f485149887 0x29be0838a6e988b))) (q (q (w 0x53a623c283127d 0x21b417b411d823a 0x2272436c5e10582 0x234446043e787ce) (w 0xb64075833c9893 0x19c5a64c4b85aa 0x313e2468772989b 0x1c323b9c48b0ee5)) (q (w 0x314e6118c519876 0xb5262ac55d1139 0x19c1124c578b9a 0x316e1d884e898b3) (w 0x2acc3968923140d 0x2e9a559c4cd0b1a 0x11044884c5d92fa 0x22e43128c3298bf)))) (q (q (q (w 0x7d40838a569173 0x85400584649867 0x15bc160886d0bb6 0x15742b683f10486) (w 0x2442121c3e70a9e 0x110449c43f189aa 0x21b662a83e68adf 0x202249cc94d174d)) (q (w 0x156444e480990da 0x1fb2436c3e71162 0x1fb611386910d62 0x16341ed86c31845) (w 0x153c28d88a7073e 0x1fb411281d3113a 0x150c2b6856900ce 0x2144404829707ce))) (q (q (w 0x1dcc43684411172 0x308c624870c8ad3 0x22742a788a70b1a 0x202414b83e70a86) (w 0x133445c885110da 0xdea2b4c5691106 0x90c411456d96ae 0x121c4418c331076)) (q (w 0x22742a788a70bd6 0x15a4448886d07ce 0x1f9c49742439012 0x28ba1f3c349020e) (w 0x1b0c59547739366 0x22441218c4e8d87 0xec43b942438ad2 0x1dce4c88a0c8ad3))))) (q (q (q (q (w 0x1f9e14b8349128d 0x2b5a025c04b0791 0x3e409e47ed80ba 0x13442ca86169013) (w 0x3ec06c813e9047 0x90e12188b49077 0xf6a428c3430c31 0x414323486d80ce)) (q (w 0x9342d4488381f6 0x23c4517424d8b5e 0x31606281549123 0x1a5a0aac4ab09f5) (w 0x2f6244ec34b0686 0xba2453c62b0972 0x941d348b183de 0x3bc07486ca916b))) (q (q (w 0x251e313894a9173 0x29024c8c0e901a5 0xb407849b38656 0x882520cb19163e) (w 0x18ac53d4b2b807e 0x189c06e4b578656 0x2f662d488ae81bb 0x88a624c2970445)) (q (w 0x228a0eac22103aa 0x1c52627c8351632 0x25c262ac21101ce 0x18ac1c74c6181d6) (w 0x90c5534c638656 0x3196108853c954f 0x91a4ffc5c913fd 0xbdc1ab835b039a)))) (q (q (q (w 0x2cd2633c24305ea 0x6c1124b358032 0x6fc631401b8032 0x31ae1a7861a98d3) (w 0x186a636c5830a35 0xcc44154c6f85fa 0x9ac0484c718f0a 0x223c25c87948123)) (q (w 0xde01b8b2a98e7 0x11d401d80350441 0x7341794035806e 0x47c3684037839e) (w 0x31d62e785149657 0xb9263bc54d0a29 0x143463b4c798212 0x207c47d882518ef))) (q (q (w 0x90c1234c7b903a 0x240e1218902848f 0x2682390c2430e41 0x90c50c49a18486) (w 0x16de12185b69433 0x291a19cc2430671 0x90c4e64a478486 0x266e121899a939b)) (q (w 0x1b6218ec2430639 0x90c53446d98486 0x29ae1218a6a94d3 0x29c24b4c24312d1) (w 0x90c55e4a718486 0x1c76121871c957b 0x2ae24e8c24313a1 0x90c4d54ab98486))))))) (q (q (q (q (q (q (w 0x2612180089357 0x258a438c24310e1 0x90c15749638486 0x3e121800e855f) (w 0x2d8a009c2430025 0x90c5b64b638486 0x86e121821a96db 0x218a158c2430561)) (q (w 0x90c5da48638486 0x21961218864976b 0x1d62578c24315e1 0x90c2cb47598486) (w 0x90e1218a328b2f 0x28ce3a280c3021d 0x242c3b581b10ead 0x31f6004871a9217))) (q (q (w 0x16c263fc12b05e1 0xd1434b4c81852e 0x321623488709907 0x1e92643c0e70d9d) (w 0x2842644cc61033e 0x3c3794c8b8b1a 0x1e5a646c0090026 0x1cca647c8530346)) (q (w 0x1a9e35381ad0346 0x31f6009800f18f9 0x32460e781cb05b1 0x1aea340c6811515) (w 0xe32649c0090026 0x17cc6064c9590ca 0x288c43289630f3a 0xcac6318941053a)))) (q (q (q (w 0xe241ab8864981b 0x58c0cd4c97871e 0x30020b1c119013e 0xecc23a4c998aa2) (w 0x327650e875e9937 0x184404080830b0d 0x43464d45878302 0x67c0d387329937)) (q (w 0x1dec0d98734993f 0x77c64c4735993e 0xeac53388449933 0xa84156824694cf) (w 0x328e0ac82469943 0x91a652c1df13b9 0x161a1b0c36306c2 0xb5c16e85d303be))) (q (q (w 0x31843fa4587866e 0x2772653c7f70f02 0x2740294ca983ae 0x3c00a4cab8402) (w 0x1d8200ac0090026 0x14ec38f4a0f941e 0x1bc03b80750e96 0x2cae595884080ef)) (q (w 0x290a656c0430455 0x3c6494caf8592 0x32c61ab82469927 0x290a2c7c58f0b5d) (w 0x10441ef4cb38582 0x13e457983cd1106 0xe561ca84cd01c2 0x20ac42b89710f0d))))) (q (q (q (q (w 0x22c2e989448823 0x60416b858703ae 0x23322c3c8c705ba 0x18ac60648c7840e) (w 0x72c58f87f2928b 0x31fe1028c7e981b 0x257265ac33f0335 0x25ca65bc32b14ea)) (q (w 0x32e619a89d106c2 0x32ee0378119029d 0x61c1c782a91205 0x32c61ad8cb0830f) (w 0x2a9265ec4691289 0xe8c5004cbf8bca 0x36407086469403 0x228c4b887909983))) (q (q (w 0x331665c8ca49987 0x1f8445689d11949 0xd8c4b94cc79132 0x2744137822a9993) (w 0x33362a882309997 0x77c6004ccf8412 0xd8451382469803 0x334638e8388944f)) (q (w 0x1f82669ca5f08e1 0x31d266ac1cf1486 0x31d612b855b0aee 0x7bc10385271149) (w 0xc7266bc2f70ace 0x325e64b8a69053a 0x33660e589df0f85 0x3cc52383611701)))) (q (q (q (w 0x2e0616085e105ae 0x336e095812510e9 0x155c3dec7bd0a79 0x337e52e853899bb) (w 0x33863cc80df0eed 0x2e322d7ca490b5d 0x14d444b4a49888e 0x14d43d74ce38f36)) (q (w 0x37c3b54ce58ef6 0xe542384ce78f1e 0xe56371892308e6 0x33a63bd80df0ead) (w 0x23ae239833f11d5 0xb040798c671571 0x6ec3188c9699d7 0x1df63be899a99db))) (q (q (w 0xd8c1b08a471951 0xb4e1698cca9953 0x45408f8ab50f55 0x2e040ee8aa501ea) (w 0x2e1c66c89df148e 0x2e062f082c101d6 0x32a41378cad0269 0xb0452381ff05e6)) (q (w 0x18b45b54ca98bc2 0xe741cd85da96d7 0xc08f80f0995b 0x32c44b94ccb818e) (w 0x1df24b9c3271336 0xa84617477d8582 0x188c3e04cef8abe 0xab461a82328f83)))))) (q (q (q (q (q (w 0x9f452e8429048e 0xbc42ab88e10f9a 0x178417b82c70bae 0x276e4ed89ec99e3) (w 0x22ac45d840b0ea1 0x1d942ad8283053e 0x3c409a882f17d2 0x2adc0638ccb0eee)) (q (w 0x7fc3e782c108da 0x1ee41d889da956f 0x2adc6598cb91156 0x1fbc65289d1066e) (w 0x22840ef8b1f10aa 0x1f3c66149db917e 0x4ac5e08568956f 0x2f0644c86cb113e))) (q (q (w 0x329465483370fe5 0x155c36f4be983be 0x2dac5e086231953 0x222c554889e9783) (w 0x4ac5e08c190f62 0x11b45f488a30d96 0x59c55b80ef01d2 0x291c65288b89553)) (q (w 0x2a9417b81cd040a 0x2e0455b8aa91783 0x2aa62f082c102ce 0x163437086fd174d) (w 0xc2c1a98b81980e 0x32e6451889f0c46 0x7fc1038a57198d 0x3c445e882f03de)))) (q (q (q (w 0xc2c24680c70c46 0x2dac65c855d0f9e 0x12b44c44cb981ea 0x330e3c8888b099a) (w 0x330c3e781450921 0x276c23680f51972 0x22f466287b69987 0x2dac6714cc5913e)) (q (w 0x2394662855f0312 0x1bf4491872b13da 0x7341d885290dfe 0xbdc19f8cc703de) (w 0x330c6598ad1154a 0x276c2f082c11552 0x13344758abe93db 0x3d45f4888b1172))) (q (q (w 0x59c55b80e908da 0xb040b38ab71782 0x163448b48b98bc2 0x222c60c84cd113e) (w 0x32e463348eb9146 0x228c3ee8ced0f52 0x23fc185855d123a 0x1784160821909da)) (q (w 0x51445c8a40922f 0x228c4258c4f018e 0x274442b48b985be 0x20bc3be81ff123b) (w 0x5145f480f1000e 0x15743e78ca5018e 0x1f3e2f0846d1172 0x23ac65289731239))))) (q (q (q (q (w 0xcfc66381ef039a 0x32cc5688aa505ee 0xb044f689170f9e 0x207a3e7c9db0bc2) (w 0x22e65178617178e 0x11c2475c1db081d 0x22e439489af14ce 0xc2c311881b099a)) (q (w 0x207460c855d104a 0x1f3e3e788271052 0x245e089811910e9 0x8d248ec59b0a71) (w 0x23545de49738542 0x27b65ea87b893b7 0x2dc00f84510119 0x25c14f8203017e))) (q (q (w 0x1ce200fc9d1066a 0x58c43a4a6789c6 0x21d2554c0e701da 0x2f0c2394ab780de) (w 0x25843cc4b6b899a 0x2daa4b0c4a3095a 0xa7c1154bc1820e 0x22840ef875100ee)) (q (w 0x53c03a887480ef 0xeb45db429f9976 0x189c12b4bb78832 0x7bc52b88aa9787) (w 0x27443a88077003e 0x145a00fc1ab0fde 0x22aa03bc5770ab6 0xcdc5364be9980e)))) (q (q (q (w 0x32ce2c1824694db 0xb4c1e284270335 0x2744100809d1956 0xf16137819a85a7) (w 0x91c100809d0456 0x184430785830a02 0x13f45548738884f 0x174c21384b3096e)) (q (w 0x333c169886105aa 0xa7c076887500de 0x29b429d87ef0356 0x103c123429f83be) (w 0x100e20183a685a7 0x22aa213c1bf1289 0xbac60381ef199a 0xddc35688d711a2))) (q (q (w 0x1dc45d801f0536 0x1d416e8a910622 0xa7c07a891701da 0x22840ef8a6d08da) (w 0x1fbc21388550692 0x1ee40858ab4803f 0x1fbc2138855003e 0x2a34169401f907e)) (q (w 0x8d413689d110c2 0x424500429f8462 0x11b400f848e85a7 0xbae1a486aa803f) (w 0xcac19b885519c2 0x2fa2213c7770622 0x146435085510dc6 0x16041a483a705ca)))))))))) (q (q (q (w 0x3c4543866310aa 0x2a3416a85d3058a 0x77c45f842705ba 0x14063bb81071142) (w 0x22ec2a88b811155 0x2a3401780770a32 0x41c0ef842705ba 0x22fc41f85010eee)) (q (w 0x11b400f84931142 0x1b9a00fc7cf117e 0x157c4b944278226 0x1d403786d08a03) (w 0x91c1618b868cc7 0x44c3d84861948e 0x18bc2c449178d96 0x98420285ef067a))) (q (q (w 0x146428b85cd0586 0x15745eb8a9105b2 0x71428b433d83be 0xb72543c51912e7) (w 0x132a554c0eb148e 0xe841d181090c7e 0x1b8c2358c0708e2 0x14a437c86ff1232)) (q (w 0xcc66788ad0762 0x12b406a80ed0da2 0x225c554879b067a 0x8c424681ef04da) (w 0x77c29d8663046a 0x21043f988a30aba 0xcf600f87cf015a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(13,10920940892388331790341),(15,1116992224732446807),(19,66800826099900788803485832),(26,103374078517964623246032903),(27,135252682399907),(37,126457663250575),(45,153934379556869),(59,9335137994716478775460),(61,9187550532977523703905),(66,391851654179504150),(72,9961593115210722435078),(81,4169401048307872243732),(82,2287643984011888607240),(83,262470492037476332793527459884),(86,1491011),(87,8412530502476195242009),(88,436899746759082004),(89,100067639189659),(93,62870636581021727692275848),(98,10404369013426501148695),(100,23690199102),(103,103908211351590),(107,14942159953224739758086),(110,9335137994716411764893),(114,19948309149408545967489028),(121,99517749108884),(123,131956697014313),(135,163424406791147737239764647940),(136,4021795574921199894572),(142,7932820615056929751176),(157,1544748417559986184),(170,193520556703821),(174,9224371956933029240979),(175,75564874335441879278280851),(176,4564091872092536202133049573490823),(177,4503234736435614099234905578946695),(183,619042261483807790925434208406),(187,4138077076589425978151056727736452),(190,7564052382712339865754),(191,310374907631947240924395466014091417723028),(195,633883637721648075729028767897),(196,1139547611433148648),(203,92368640614409),(220,869283249304879120),(226,15906414724),(227,15906414729),(228,193520556802065),(234,89471284018418509091504132),(242,11342749829),(244,887308094182588581),(245,1026915284316102788),(246,1026919682631049348),(249,9335174030109158318237),(253,10847144907794660253702),(254,10847144912193109417990),(265,819750800968704134),(266,1035923583082487942),(267,1035927981531652230),(269,9445602259984048185489),(275,3481897),(283,3910984495092619116572),(289,1040433780048076967),(291,102266259734690),(293,26296571794549288422514692),(294,13577312605488242360365),(299,9445872513900143747292),(300,1080994217999302833),(301,71335183677961894706446504),(307,25635987503),(308,13503521126143398363185),(335,626467786025364097802358243464),(341,229254348963860),(343,869296994543485073),(344,1085473625552068770),(346,9445872497403442208916),(350,8855301951524280041616),(351,1139531116677685405),(358,154487894016080),(361,2150158273491163012866235582046214),(368,18777455051245264940783908812457451528),(373,2398346975798131605524),(374,10367538566328553340936),(376,104465886920854),(380,2892073),(383,1878035133500973082),(389,140754200363191),(395,193520556793885),(398,869298643609600157),(406,13208377720715449253926),(409,1031424932129906845),(412,1139514621251829917),(413,864795044384989340),(414,76169005118268777643704407),(424,210013029621791),(425,136904835407974),(432,860288145685758111),(435,105565935550622),(436,31435650401719606072344584),(437,1040432131183132807),(456,80273342496835),(458,129661205300313452152299541),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(467,13691822212),(468,15302434948),(475,1540287703919812687),(477,12027736550504854511622),(479,74357129229057803783684231),(482,67101913924231918769062030),(483,117661570228358),(484,126457663250566),(486,193520556818509),(495,15053020595190753755202),(497,923326993851793540),(499,423386198091161625),(500,932334193106534532),(502,9445818463007429746864),(503,986377388634980484),(504,508963389251911711),(505,119860593524899),(508,126034501605920164077404172),(513,14832672900),(516,633901773527669423647929835668),(517,4169428079251955064849),(519,9335097462319832473764),(520,7084364957205177745436),(521,13209454081026391023695),(522,77380144848956864486310063),(523,27717525598),(524,227056735150159),(525,153934379556884),(526,1544795152307773510),(531,55011991546214832195797046),(556,1396146123605008409),(557,131956429430928),(558,1071984270166769830),(562,119861130453138),(564,12617949347),(571,3800452665381587591190),(576,1396163717603188761),(589,9335160511064878760114),(595,1261038134314082312),(607,138553499295900),(608,193520556818449),(612,193520556793887),(617,1585320400517718047),(620,77682819084263437972709545),(628,391851654179397652),(631,995384038536683655),(633,3579091732646768836616),(635,1585388571379613776),(640,9187564012436163166344),(647,15436906723),(665,53332152991773),(666,193520556761117),(669,1031423831812808851),(671,76473745654667421699965096),(692,62129319952471),(693,1139542110049312935),(694,2398346971949840891912),(695,1585329197751697495),(697,200118633340972),(698,200118431744044),(706,414368550791315464),(707,5132043907440586469611377580548244),(708,1135039063399170220),(711,111225344837137533896097839),(715,75262642858011976906588310),(720,131957436039342),(721,131407076245678),(725,1657386792460812336),(727,13023910283276955811888),(731,636377351706831180215142916232),(738,76473745654672370307825840),(763,138555311210682),(764,194070312575046),(765,1139547611433074881),(769,154485746286640),(778,130568157950968302156636208),(783,508963389251969086),(796,1751936540138848260),(797,1261038134985170951),(798,423386195809214484),(799,1787965337157812228),(800,9076883578782177681577),(801,1751958533056086060),(802,1823994134176776196),(803,1842008532686258180),(804,3449113),(805,2629913),(806,2398346971949840908308),(807,2398355979149095649300),(808,53332488675398),(809,3547447),(810,227052842434582),(811,3318025),(813,15089787958356128948230),(814,3481873),(815,3514641),(816,3547409),(817,1135000025098764425),(818,819740900598718518),(819,609136625549340423124380074134),(822,6715326459403781218327),(824,3514649),(825,3547417),(827,3318043),(828,3547421),(829,1896075923242672166),(830,3547423),(832,77380587377131808837763100),(835,3350823),(837,153933305774085),(838,2810177),(840,3547433),(841,14499618272979467206722),(842,14942340130748496445506),(843,1819512527466643500),(844,1842030525603495980),(845,2548009),(846,3449143),(849,138548934877277),(850,3252551),(851,725166955476254736),(853,2398355985746165415956),(858,3547457),(859,80273342496875),(860,14647975838707683155993),(861,756685010740740136),(865,13614165544744058691609),(866,62870046267194771252543621),(867,2941257),(869,125354124558468),(870,14610298737421724516418),(871,864771401797632064),(872,138548264091780),(873,1080944183911415920),(874,963850593599782998),(876,76471236595698683505442950),(878,5838921759),(879,140754200363239),(881,3514711),(883,819735405523927094),(888,194070111068215),(889,1035908187637710950),(891,85772108734599),(893,3449191),(894,3481959),(898,123323420585954960200040514),(900,684627416702812184),(905,3481969),(906,1008886589873487968),(909,98965845491844),(910,1139516821281816738),(911,657604719426961424),(912,1040435979809554582),(913,557135889458790364289495687303),(914,34156213156235533949059120),(915,7084373967159050666048),(920,8855121781692070961176),(922,725163654659670032),(923,9076798001593970114583),(924,136354073264332),(929,1531277204183556121),(930,548888),(940,58337607564905675761115289),(946,1040432131183337631),(947,1116993323170717828),(953,4169401060401426366472),(958,74356059200793093166407842),(964,8560329674634894049415),(965,8560329705973257527462),(974,1031430430090764457),(980,9334921796642577686697),(981,711649014467035166),(990,74357498236005668575559814),(992,9335178538108174434461),(994,14094433995630274420823),(996,5192923328738667936540987093131412),(998,8560329705973257527465),(999,100616656191575),(1000,238048428613654),(1001,193521630584909),(1003,62870599741582824055120008),(1005,175926223011871),(1007,8781695141208258961583),(1009,968374537145360519),(1011,4169428067157797052441),(1012,75564874335441879613825181),(1014,14647012062339038109705),(1016,10921089541962360733732),(1022,42540427911503349861769561325069213852),(1028,1261038133911388179),(1035,623994626029937016361509421204),(1041,210013633912911),(1046,10921224649951651635208),(1047,8560104494653659848837),(1053,1261055726097424392),(1057,8560329682331811217544),(1058,126455917502535),(1064,210014103412795),(1069,131956831846511),(1070,131957436039345),(1071,824258248953725061),(1072,6678505075586893062297),(1073,9335065917328345809041),(1074,869296994543542434),(1075,103366241173637),(1076,1085494515534733448),(1077,8412562074958963245224),(1078,12101532530699741241369),(1080,633901773084789917900367741088),(1082,136349240836228),(1084,12101573076292473487368),(1089,15089828501747556081668),(1096,227056735281246),(1102,1819512527936544812),(1107,1139540463197888669),(1112,1396207697866973206),(1114,13691822217),(1116,115461603283169071839584350),(1120,188023401332823),(1121,2892057),(1122,1107989974220185750),(1123,1040435979809603753),(1124,436879402975092761),(1125,436886549196644360),(1126,1040435979809603750),(1127,869294245831483545),(1128,3383639),(1129,9335137994716412084412),(1130,1544791853705510950),(1131,3383607),(1132,2547993),(1133,154485544902678),(1134,671070433029857302),(1135,7564052382712138514580),(1136,1071984270166614182),(1137,1261055728110739476),(1138,210014305050686),(1139,3800421122591070298132),(1140,423386195406536724),(1141,9335097462319832473769),(1142,423386197889835039),(1143,1108009767241474203),(1144,3383679),(1145,689133764974657566),(1146,51682885484566),(1147,1441187618913329169),(1148,227056533880894),(1149,15906275440),(1150,1157564209166024768),(1151,141303955062848),(1152,1139547611097506012),(1153,869299742987010207),(1154,34155954856766561615052848),(1155,3468402264856567775252),(1156,1116981224716894238),(1157,869283245211238424),(1158,3210048754887929675798),(1159,3137889),(1160,508963389252026448),(1161,27716730942),(1162,227054990180374),(1163,8412404431376664789022),(1164,3416405),(1165,1589823999339372569),(1166,74357830281905344559308966),(1167,463924094242095191),(1168,194071185047614),(1169,3514721),(1170,2892097),(1171,176478126587984),(1172,77380107761785892322017296),(1173,176473294159880),(1174,53331683188767),(1175,210013029670967),(1176,153934379556886),(1177,508963387104280624),(1178,176475777458214),(1179,226502146990102),(1180,1661888742619406423),(1181,135802303979668),(1182,9224412492627606724791),(1183,175926222970928),(1184,9445818439364976648352),(1185,67101249760377172994998414),(1186,76472859994752709825937568),(1187,9335178533710127866013),(1188,175934678769712),(1189,9445872513899069612189),(1190,3023207),(1191,9445872508951536042172),(1192,1153060608666992819),(1193,1130533811484336284),(1194,1031427680909017257),(1195,262470492037476332793191841836),(1196,9076622340864785694855),(1197,103366241001619),(1198,9445872513898734166197),(1199,188029843783767),(1200,77380587633873822646280285),(1201,77380587498732848208527522),(1202,1720437186975481918),(1203,194068164886576),(1204,105015844151461),(1205,9445872508950931939516),(1206,9445872508949925167261),(1207,8781695141206178586793),(1208,1139511323186667668),(1209,8560320698773935521924),(1210,495447640419844144),(1211,51681409032240),(1212,725165861937872926),(1213,127554691555464),(1214,3383655),(1215,77380587593335931865440464),(1216,554661822473859659052858064919),(1217,210022760693822),(1218,792355980832859738610583740464),(1219,8560158544446727987336),(1220,436900847076171798),(1221,968374537145335958),(1222,227053513662486),(1223,9445872482559699689625),(1224,63475284052849770200481939),(1225,175926223011895),(1226,62870636590031125970272392),(1227,176478126571600),(1228,170428664832038),(1229,869298644079460514),(1230,227053513662502),(1231,2629929),(1232,74355690229871275607769236),(1233,554661822473859659052858130574),(1234,176475978784806),(1235,9076816018191502762162),(1236,188022998622278),(1237,77378373754332164943773841),(1238,15033098265),(1239,3449175),(1240,7932955736241568268438),(1241,1139514621720789020),(1242,175926222913567),(1243,3449161),(1244,1080983771162443888),(1245,3837359667078345834504),(1246,5132058759699407531524040141357188),(1247,549703412597448901392638066830),(1248,3137847),(1249,51681207705638),(1250,83572547723273),(1251,1477288986652753928),(1252,8560320698774472663204),(1253,15053020599040051101762),(1254,76171182117838041390874820),(1255,76171182140357687318487176),(1256,1139514621721690274),(1257,3449129),(1258,13614165527149926465544),(1259,1044961022799618212),(1260,1337626268631859208),(1261,31435871731111196889497625),(1262,103366375415972),(1263,100617461989524),(1264,3481929),(1265,2793801),(1266,15033630807),(1267,10201342039),(1268,9335097462319832735908),(1269,391851654179430425),(1270,9150296682633550815287),(1271,9187334333253817720985),(1272,391851654179504159),(1273,4169180355983011160084),(1274,1724931989905834064),(1275,1157563658807017569),(1276,1040454673118060696),(1277,10920940892388331929625),(1278,13691822245),(1279,14094442976437827977310),(1280,32039854985039649364393990),(1281,1139511323186667653),(1282,10920981424784978264089),(1283,193521630584926),(1284,194068164886588),(1285,3579091739246523301948),(1286,193521630584924),(1287,819740904289386517),(1288,111225344864159681416273961),(1289,2695465),(1290,633901773896626827518304231602),(1291,702645114888167556),(1292,9445602257235269116061),(1293,1585329197751713809),(1294,98966515687445),(1295,1153027620096827559),(1296,9445602263833211363488),(1297,1153060604975915181),(1298,12101573076290661326865),(1299,4503148070659668846165739286274198),(1300,117658348167263),(1301,9224493560170953719986),(1302,9076816018191838306482),(1303,210014305050718),(1304,609136625549358428175966994566),(1305,16321605477540953281576964),(1306,24092983358),(1307,12101573072442370629657),(1308,1031427681043259565),(1309,495447641896239126),(1310,77380587620358628872519861),(1311,1121531563320606945),(1312,76471679358095995268432018),(1313,1040432131183288470),(1314,136905372786913),(1315,851279847053607069),(1316,34156213156237184021692433),(1317,105565935476894),(1318,1121523316177813670),(1319,103366375415941),(1320,1535784652907249672),(1321,1117010917370028164),(1322,13577880128860883583024),(1323,508963388580478998),(1324,1107994922022486151),(1325,9150431837907345137798),(1326,131957435981998),(1327,1544791851490902024),(1328,1153060607526084765),(1329,77380329122715877623849120),(1330,15200626083974682902576),(1331,9150598493086273863839),(1332,77378373722804218773110941),(1333,77380144655277888233537695),(1334,1139510222534189209),(1335,391848905400516633),(1336,9445602263832338882705),(1337,71937838568131166416920721),(1338,138001327235220),(1339,1139547611433148585),(1340,626473226044032464684051505287),(1341,77380587534779238151790760),(1342,75564874335441879278280861),(1343,210562785665046),(1344,103366240837765),(1345,9445872513900143747260),(1346,77380587593332633128894628),(1347,1044961022799282308),(1348,9076843046387410083975),(1349,77380587377131808972079252),(1350,124807187701924),(1351,12101573076290526912520),(1352,124806717800596),(1353,5030646720144367759429910676185127),(1354,12101532530699741241361),(1355,111225344855152483302244369),(1356,3800421126440300625942),(1357,8855256897381701705751),(1358,136350045757495),(1359,2941239),(1360,1031423832416747653),(1361,1108016912255041711),(1362,1107986125795221654),(1363,76473819180408546650243222),(1365,1040435979809628310),(1366,34155954825241364089143327),(1367,8191178623676855869590),(1368,855784546394038422),(1369,62129319977047),(1371,9150346253019401756804),(1372,74356022280282247196229780),(1373,4016352904779426658705620790739079),(1374,77379554359460933129224351),(1375,1121500773102297223),(1376,9076870068535266418886),(1377,9445602261084432236694),(1378,1080969466973855761),(1379,238048629997616),(1380,1135007172259405847),(1381,9445818439364506919072),(1382,1130533264211607716),(1383,125355601207437),(1384,1121500773102297238),(1385,10921224649951651635236),(1386,1026924081684324520),(1387,14647012062339038109700),(1388,4169432591648816554025),(1389,6510305342),(1390,1139540462862303411),(1391,1139547611097202752),(1392,968373436358566035),(1393,13023869716791220813832),(1394,53332622934078),(1395,1396149973036507155),(1396,9076667379610442522774),(1397,9076766464300138512543),(1398,968380035039142047),(1399,9150553440594841485342),(1400,76473265944715673285705885),(1401,23623114843),(1402,153933708468243),(1403,1153060607593251003),(1404,1720435537305067551),(1405,1117015317564457119),(1406,981897982156210240),(1407,13577871053491706593360),(1408,495449289687171103),(1409,1153060606586691772),(1410,14942340134597927993410),(1411,103366375415845),(1412,3137817),(1413,1117010915759415428),(1414,25636462654),(1415,103366375415956),(1416,1135025315879510148),(1417,14832672933),(1418,153933305675781),(1419,106115557138460),(1420,1139516820879220884),(1421,9335174030110970650850),(1422,119687567288490562035482690),(1423,1139516820879220900),(1424,2150158270771006118223683948429316),(1425,77380587498732848476881044),(1426,77380587498735597255950484),(1427,25636462686),(1428,14610298741271156064322),(1429,9297848146915528572982),(1430,210030344020047),(1431,108312969494662),(1432,77380587620352029118341288),(1433,153941761663001),(1434,10920940888539839766533),(1435,125358956986572),(1436,968378385771700374),(1437,31433842382078812268691464),(1438,74356870862035935812698271),(1439,8892371093253319286929),(1440,60479649857628),(1441,14905446628855839596585),(1442,74357830281905344559374511),(1443,981902380337037398),(1444,28991930430),(1445,508963389252026460),(1446,31434469665959508711882760),(1447,210560839303228),(1448,15034138649),(1449,1261030437329993745),(1450,53198639737299335484866695),(1451,76472970819353782246613160),(1452,1139547059999326365),(1453,1139540462862303419),(1454,292768064330924054),(1455,89464348038150891455676424),(1456,247718872306884616),(1457,42540427923886377474907663916414238882),(1458,9445872508951535780027),(1459,495447640419729439),(1460,138549069095007),(1461,436896996973273110),(1462,633901773896662832675353378978),(1463,27716862014),(1464,53332488470559),(1465,163281839251494),(1466,7895918079571503816727),(1467,11474343210751126437896),(1468,131957436063918),(1469,15053002578593220976646),(1470,6653437518339196800118881595719705),(1471,1477290084553752584),(1473,119861130453143),(1474,515044718053547161499015979150),(1475,846776247694631065),(1476,14093821435703349223455),(1477,1396149423549374502),(1478,34156213156237184021954608),(1479,995348850271772694),(1480,9334921799940239065116),(1481,8892375604550803300525),(1482,140754200436967),(1483,1585320400987488287),(1484,9187302805307445731481),(1485,56631359144023),(1486,1062977070912282788),(1487,1153058410315260133),(1488,1121526065091354820),(1489,1121523316177797229),(1490,9187519006128649724039),(1491,1612349146718330967),(1492,1139547611433148645),(1493,74357424264358147300638888),(1494,609123930057148854216512536616),(1495,1121527164602982497),(1496,1153058410315178213),(1497,140754200355045),(1498,7121303503347090104497),(1499,4169432582853730361352),(1500,67102393575606632236368007),(1501,10330568524683177787400),(1502,1540278906014588953),(1503,1008928925903593630),(1504,436896996973273113),(1505,9335178533710396661980),(1506,238057085739056),(1507,1121523316177100897),(1508,170434436251703),(1509,210014103412791),(1510,981897982155882520),(1511,188570405363734),(1512,9335178538107838931125),(1513,436899747228540950),(1514,436899747228737567),(1516,111230030337156604477898832),(1517,9335178527112722751676),(1518,1139547611433148647),(1519,238048629981232),(1520,9335178538108174377117),(1521,1860034479021023257),(1522,1441187619047546897),(1523,74357461301979076927676551),(1525,9335137996365948010660),(1526,8560320698774405283972),(1527,9335097462319832400004),(1528,31435281358738545006813192),(1529,76473745438468247414636692),(1530,153933305790481),(1531,31133418915278655752429609),(1532,815249400700018821),(1533,9335097462319832539309),(1534,8560081976655523029127),(1535,8560113501852780404871),(1536,8560329707622390735017),(1537,1400671166997651487),(1538,1135039063399170237),(1539,188023401275414),(1540,495449291633590334),(1541,1400679964231917606),(1542,106115154485411),(1543,1031423832416788613),(1544,7464206541841990579492301730054210),(1545,1396163716931960863),(1546,210014103625815),(1547,1261055726500126728),(1548,1139547611097129129),(1549,252559716987521837668862312452),(1550,74357719601440899416244374),(1551,596758434119235748101247860910),(1552,34156213156237184156024880),(1553,13577312605488242499632),(1554,423386197419827220),(1555,1008926177124515936),(1556,262470492037476332790507159556),(1557,122113314174702019414515753),(1558,77380587570810235267809436),(1559,1044931881915957381),(1560,8560329705974398263431),(1561,4169428079252424957977),(1562,117661570228361),(1563,9076766458802244731033),(1564,1396172513494884393),(1565,227056735281214),(1566,31132127499062362404732936),(1567,74357424264358147099312296),(1568,89464347790445215167488017),(1569,13691822229),(1570,71335183677961894102401192),(1571,175933739245623),(1572,89464680084053315413131272),(1573,623979815102177205570130706585),(1574,31434469665959508711882777),(1575,1026926830060470326),(1576,202867479470142),(1577,34156213156240482892234800),(1578,4685791270896170439204197865914464),(1579,135802303979684),(1580,10920940892388331913241),(1581,463918594066161684),(1582,1860047126223708247),(1583,62129319977054),(1584,1139511323186667673),(1585,9335065917328211706016),(1586,74357498236005667501957255),(1587,9076667379610442629270),(1588,9335065917328211706009),(1589,210013029621815),(1590,9335083949869669654692),(1591,210013029638203),(1592,9334903781686459678748),(1593,1139532208941039644),(1594,77380587593330983257538729),(1595,1085497268072390852),(1596,1396163717401862163),(1597,107764220035174),(1598,119860593524916),(1599,855784545857036423),(1600,111225344855152482161532969),(1601,122105418783589787358388268),(1602,633901773084789921749530902688),(1603,58035117751989548841205824),(1604,76471236537145840095379486),(1605,111225344837137533896237097),(1606,1035947774888738918),(1607,8855162322339282550812),(1608,12148039828),(1609,981897982156013608),(1610,77378373754334914192621728),(1611,77378373722800370482413725),(1612,1040457421158785193),(1613,188022327271431),(1614,98966516727829),(1615,725166961448943632),(1616,1085469776657326242),(1617,6420241645857945133211),(1618,1031427681043259561),(1619,9334809190150695092252),(1620,140754200354985),(1622,75566940325728392431321220),(1623,1040432130579153043),(1624,869299743725289634),(1625,9335119980315284979874),(1626,8191075032088662097983),(1627,9445872497404247711892),(1630,76472859994756558921998496),(1631,1040432131384664214),(1632,1842008533156143110),(1636,824254950418931862),(1637,824244503850426503),(1640,77380587377136757579727008),(1641,3837346153530013548552),(1642,824251651481321574),(1643,886439423818548641152184967272),(1644,12282257556),(1645,1116993323573371012),(1646,616568497025439369822693802118),(1647,609139043437913678974176051366),(1648,136349912072213),(1650,12987516721079943618590),(1651,1008892088639291413),(1652,711654513232298005),(1653,9076622342513583374484),(1655,9187564012436163182725),(1656,616563962926232836933973983382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2653418,get4 s2653418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2653418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c118806f19b9 0xf4c26282d28997 0xec446083b7180e 0x132c44c42d39936) (w 0x23444db82d306a6 0x110427d86e90dda 0x29dc445889f095a 0xb644e885cd091a)) (q (w 0x1f7423682dd1522 0x1c62169ca6d0f22 0x1e2444c43b78d6a 0x12b45cd84c586a6) (w 0x1b2c037848d1116 0x1e4416980e701da 0xb4e0568a6d106a 0x14e466e827317f9))) (q (q (w 0x21845c382030bae 0x155c0eb81cb066e 0x18642c585388997 0x22a4256856e8df3) (w 0x226237fc793111a 0x222c23684cb1566 0x132e53b889f091a 0x17e644f85f90add)) (q (w 0x212c26686f10add 0xec41a985ef0c4a 0x29dc44f84ad0bf2 0xd4c265879086a7) (w 0x222a1a9c48d1116 0x132e3c8848d0a66 0x22641d8893b066e 0x3ac26545f98bba)))) (q (q (q (w 0x177444c83b10bf2 0x1f3c169883506a6 0x145a169c33d003e 0x132e16e8a910c0a) (w 0xa7e0ef897b053d 0x1d4037839d17dd 0x15740ef853b053e 0xb4e19e801f05a6)) (q (w 0x29d219ec55f147d 0x1e442fccbe1066e 0xbaa378c0d501be 0x2f44307884b0622) (w 0x311c42542eb8c46 0x141428189450b8a 0x157c53b85c905d6 0x22643ee858d113e))) (q (q (w 0x2e9c2c586231952 0x1b8435a86fd0de2 0x32a444c8c070dca 0x1db424881070c46) (w 0x1f3c23688a3106a 0x145a175c2d3003e 0x300465485b7038e 0x71e0ef855d0a1a)) (q (w 0x984202833d0b11 0xb7428c85170b9a 0x77c2ae8a9105b2 0x145c01781c48b8b) (w 0x1cac47241c58a32 0x1d8c5d383490dfa 0x1d843b787750b1a 0x8c402a813e8f13))))) (q (q (q (q (w 0x19cc37e852903de 0x41c5de86e50dc2 0x1e2445683b11082 0x17bc31880d503be) (w 0x17140e285cb067a 0x71e0e381df0aba 0x172c2e681c505b1 0x124431181c6867b)) (q (w 0x15740ef833d0bde 0x7c3e7846d05d6 0x7e4486401f85a6 0x9cc11641c78772) (w 0xb7403d89d10ad6 0x75c12342d39522 0x291c16b82dd0586 0x2f442e485ee85d7))) (q (q (w 0x7c41443b98c4a 0x1e261db83788b8b 0xf3c21b883b1401 0x16340fc85a9182a) (w 0x14542b888fb14ae 0x216a41dc107073e 0x10cc5d3858b12fe 0x17bc2e5883b07a6)) (q (w 0x1c4c396881d0aba 0x1b8c33989e10dfa 0x1d7c5de86e50dc2 0x32a440f8845091a) (w 0x1f3c40880ad0c46 0x20ee00f88270b8a 0x100a430c01f1039 0x172c03b851503c2)))) (q (q (q (w 0x209447d89011752 0xa6c39e49458aba 0xd244df8c21034e 0x1684409842d085e) (w 0x1e8c101858b0c4a 0x42c5268baf1952 0x11cc1d5884501ea 0x25142d288111352)) (q (w 0x2e9a4bfc4cd104e 0x2bfa51fc81f10b6 0x2aa65d78ba10b16 0x1b8c55ac72d1171) (w 0x209c4a284cd12fe 0x17143e7875f10c2 0x25fe00f883b1036 0x20440838b6b1025))) (q (q (w 0x2e1e5c789009703 0x1cb45c388b91049 0x218426684730dc6 0x20ec40d897f020e) (w 0x7c40888270b8a 0x112c045401f8f9e 0xa6c30181408b8b 0xa2c1bc460380c6)) (q (w 0x326c1d98a5e8f9f 0xf7c1d68bf09077 0x27321d6c83b1982 0x7841d3483b874e) (w 0x173c28a851707f6 0x11c2430c55d0c16 0x2a944e8441d883a 0x6ec64b48b981ea)))))) (q (q (q (q (q (w 0x273660687ca92ff 0x15740ef833d0bdd 0x1d4037839c94bf 0x14ec2ad829f00ee) (w 0x52c49d407783be 0x29dc56f832b1282 0x6125c3ca5f113e 0x2f3c603415182a2)) (q (w 0xe242c18902830b 0x81c6784b8f8c1a 0x2e9e1038cdc9737 0x165a5dec5e10a1a) (w 0x464213459786c2 0x2f3e51a8526884f 0x85a5ebca590731 0x7bc173421784da))) (q (q (w 0x133c1a388ec97d3 0x23b607a8b6a868f 0x2e8e2d4839f1745 0xbea5f7c44709f5) (w 0x2a7441f4bf186c6 0x2e9e2f08ba6953b 0xbda5fec55d0615 0x15742f74c01822a)) (q (w 0x72c0e6822c988f 0x32ae2ee8cdc992f 0x222c65cc48d0ed9 0x249c14d83789977) (w 0x12dc39c4cc3888e 0xf1c2a04cc58966 0xd061a08c82998f 0xcbc18f89031929)))) (q (q (q (w 0x25920c3c1a9030e 0xa6c4824c83869a 0xce46508414920b 0x32841f64325864a) (w 0x156c2bb832516ca 0xfb626d863c864b 0x286a5efcbdf0e31 0x3256223829b0b5e)) (q (w 0x44e08981190d9d 0x1b3e320833916c5 0x13340858a7f15f1 0x2d8e481838894ff) (w 0x2002650c26f12c5 0x222a666c75d091a 0x1e42667c88d1766 0x21266ec7931766))) (q (q (w 0x14e429b81ef0756 0x10b421789be810b 0x268c5264ce38b3e 0x168413c827d04fe) (w 0x1b7c2f0883699db 0x1945474cf38bde 0x2a562218a94951f 0x33d62a985591131)) (q (w 0x20cc3c28c710f81 0x2072638c5c90bc2 0x14142484cf79662 0x1d7c5458cb719f3) (w 0x102465b4cfb8eb6 0x7d44014409903a 0x6a462787b113e2 0xec440e8c9110e2))))) (q (q (q (q (w 0x10262f7840919ea 0xb7416b851312a1 0x206c559882493e3 0x153c4f88c4f903e) (w 0x12342f784091752 0x2094559881e8813 0x206c40e8ba90a9e 0x123420489f18656)) (q (w 0x123440d44098bde 0x207c47d8cfd9566 0x17742e4893b0c1a 0x23ec6224cff8812) (w 0x3116246881b1566 0x31142ac8cfd1049 0xcbc195881f103a 0x10242e585dd19fe))) (q (q (w 0x29ea204c46d19f6 0x33ee19588710a0a 0x318c1c48a231205 0x1d6c3ab890b19fb) (w 0x1072485c4ed0656 0x16341d8890b09b6 0x2ea42a787750ede 0x11b42f7849119f6)) (q (w 0x42c485441d8eb6 0x7d43ba849114ae 0x2cc43b787611506 0x10742e485dd0bc2) (w 0x11b43ae875f0656 0x242e642881c883b 0x91c2f982c31429 0x313c50ac4691446)))) (q (q (q (w 0x9bc4858ba90a9e 0x27c42f78389071e 0x242e2f7848d0296 0x295c5c7810b0f45) (w 0x23ec62781f5037e 0x1fd43e1881f1022 0x1eca4f8ca830c1a 0x3216667883717aa)) (q (w 0x20f454d81f51219 0x42c52b490d9016 0x20cc40087af03ea 0x32141d8890d1566) (w 0x52c5c78389067e 0x2a0c4f88469091a 0x172430784a319ee 0x52e48585e10bba))) (q (q (w 0x207c40e85eb1889 0x17740a5832f0656 0x102420e890b0b96 0x153c4254409803e) (w 0x2b7c4298ab3109a 0x107624688490bde 0x2134559848d1091 0x2b7c429841d0bba)) (q (w 0x33b2204c4090ec6 0x2cbc28a441d99c6 0x289c0ab8583081e 0x167c217842d1286) (w 0x103e08d850d0a9e 0x16841e382791499 0xd8c52e440f881e 0x103c1088ba505e2))))))) (q (q (q (q (q (q (w 0x189440943638236 0x1c4c611440f8812 0x1d043778ac50bd7 0x44c0f384ca9217) (w 0x29fc3d3841d028a 0x188c310846d1056 0x2ebc2c5854f0c4a 0x2e94643411391fa)) (q (w 0x2a8c3938a5d1572 0x1c9e3e582c1181e 0x1e9c27c81a71215 0x1c9c415811314fe) (w 0x11044258baf0b16 0x18943fc862110a6 0x2132089c8fd099a 0x214c20781131566))) (q (q (w 0x7c31287630c42 0x10242f4840911fa 0x102627689ad0227 0x103e50d88c316a5) (w 0x204423bc10708ed 0x31c17b45e9903e 0x3c4461c2150e4f 0x29ec0b884ef0472)) (q (w 0x2c64438886b149e 0x189419584690582 0x13be09d847282e3 0x13ba09dc13b180d) (w 0x3342438c10109b6 0xe4c5004037806e 0xde56180368727 0x2872485c35d0362)))) (q (q (q (w 0x37c06a86810f92 0x6ec5ab8a1c8d03 0x189452286810a0a 0xba2340c6251762) (w 0x7bc0268049196a 0x11d41d58a4d1462 0x19a40d888d711a2 0x13bc09f87a30986)) (q (w 0x19c2a7850d10e2 0x13be408881d020e 0x11a42f7854f19f5 0x189434084ef0656) (w 0x30cc47d88a689df 0x1a0640f8811143a 0x11a45f98505196d 0x189406a86810656))) (q (q (w 0x2436033813a8f93 0x239e40f88e71021 0x70463182a31429 0xd7c50a49438656) (w 0xcac0d88c630712 0x285661987b693e3 0x21c44f887b30f4a 0x33ec5d48943138a)) (q (w 0x239c19584690bde 0x11b424884ef0f92 0x612277c625026e 0x27c440287a106aa) (w 0x17bc0838cfb0a9e 0x1fd43df88010fee 0x33ea277c62509de 0x153c40e832b08d2))))) (q (q (q (q (w 0x258a3e4c6250bde 0x6ec53485d314c6 0x1e0c19887c10972 0x35406f8b1919b2) (w 0x3d401b47c18c4a 0x1e8c09d835d0362 0x229c50b4037903e 0x293c0f1851318ce)) (q (w 0xb0458c8b1f02e2 0x1f2443880370656 0x18942f7813700ce 0x78c65840378f82) (w 0x2c7c67d8a4f175a 0x1efc19582c11632 0x124401b86250fea 0x7c236840909de))) (q (q (w 0x17a201bc113026e 0x309441b4171899a 0x103c10d873e8813 0x102423b883d0f4a) (w 0x2cc406a8a830c7a 0x5c4195846905ae 0x17742e685c90c4a 0x44c00f84cd0bc2)) (q (w 0x3544744171806e 0xcac16b8409820e 0x13340b887f50fee 0x17842e68113003e) (w 0xcac5984171806e 0x13be40e840f8c4a 0x1d2403082ed11c5 0x11dc26d87af0436)))) (q (q (q (w 0xb5c16a80d503a6 0x223440d81f50656 0x1eca176c6250fb2 0x141406a8b8f10e2) (w 0xcac4ae82d700ce 0x17a6312881f0fc2 0x2852340c68111cd 0x141423b8b8f09b6)) (q (w 0xcac234895d1506 0x13bc17685e90d02 0x17742e685c90c4a 0x2e3c3d242ed8bc2) (w 0x103c06f83ed0a0a 0x20cc3e3832b12ba 0x7c176881118e2 0x17842e486250226))) (q (q (w 0x1e82176c171006e 0x141406a8b8f07da 0xcac4ae82d7081e 0xbb43fa87bf1002) (w 0xdc2e485cd02e2 0xde3128113003e 0x5c61798a1f187d 0x252a176c4cf0c79)) (q (w 0x26cc06a884914ea 0x204c08980df0f0e 0x1f14426440f806e 0xe54396884b145e) (w 0x214c089840f099a 0x2132207c03715be 0x1cb45178617178e 0x11de26684730dc6)))))) (q (q (q (q (q (w 0xeac4158be91499 0x23442a784750616 0x4ec334884d11ae 0x103c4258067027e) (w 0xdc00f87f90226 0x27740f1884a881f 0x2b44552836113a2 0x40441587a7099f)) (q (w 0x44c20780f5020e 0x103e01b88130f96 0x2bcc02b84391641 0x3840a084f90fa6) (w 0x234437486e50ce6 0x212a02bc4cd08e6 0x1044083847788ee 0x2b7c42980d501be))) (q (q (w 0x11dc429441191fa 0x103c47e803715be 0x41c267882a88ef 0xbb43d3847701ea) (w 0x204c3e581130822 0xbb620788fd006e 0x20ac56f8c3310a5 0xbb42ee85e1109a)) (q (w 0x7c08980370ff2 0x229455988ae806f 0x17bc44d854f1752 0x44e01b884f0c4a) (w 0x40441c890b0f69 0x1dc431280f5020e 0x31cc65b42ed891a 0x2292207c0d501be)))) (q (q (q (w 0x297c2a78807121a 0x18942f7840f1136 0x223c176848d0ee2 0xdc42781131042) (w 0x226c0ef814a8227 0xcac2e682d718ae 0x1dc20a5c6251042 0xcac0a5893b0812)) (q (w 0x178441c84cd1042 0xbb60d88b628297 0x1ed426d83551475 0x12343b8810705da) (w 0xcac62b860d04be 0x20e40a5888f1042 0x189408985c90bc2 0xdc3f28567109e))) (q (q (w 0xdc2a185fa806f 0x14340e282d28227 0x1fe4425884d03be 0x2b7c429854b0a8a) (w 0xdc40987cb0a86 0x23f42f741138226 0x44e01b85430226 0x52e446848d0edd)) (q (w 0x152c4028a5f103d 0x150c44c8b1b1152 0x102631285dd0b96 0x145c197832b03d1) (w 0x2c6c40541e98a2a 0x103e2a188030a8a 0x10462a28b871039 0x104452f85451289))))) (q (q (q (q (w 0x10242a4840f13ce 0x189408985cb006e 0x1dd42468892881f 0x52c65d85451636) (w 0x172c01b8543081e 0x2502207c1130bba 0xcac1dc8a3d19f2 0x11de2a484088823)) (q (w 0xcac54185451015 0x18942e488030fea 0x1894208881c899f 0x13be2a288248823) (w 0x2c6c277832b12a9 0x150c23684cf0822 0x4dc2e685cb006e 0xdc207840908ee))) (q (q (w 0x151442944098226 0xdc42585431636 0x10242ee884d0b96 0x84443a40378226) (w 0x102625687988227 0x103e0da80eb1515 0xe3c511890313d9 0x104619587ef0712)) (q (w 0x10445ea81a90f71 0x11de3b38c668823 0x103c3cc84ad0821 0x78c23b440f8fde) (w 0xb0458f85e5181e 0x1ddc413840f107e 0x104601b88ab1142 0x288c5da82ed1539)))) (q (q (q (w 0x209c1958c690712 0x1ddc2088895037e 0x123a176c0370fde 0xdc23682ed0c56) (w 0x1046026853c85db 0x8ca23bc2c71199 0x8b2247c97b10ca 0x77c47588650486)) (q (w 0x20fa121c50d0f3a 0x22540f1840f1962 0x174c1c38c6905aa 0x1fbc5b28a830562) (w 0x1ee40858184881f 0x2ed419f8903107e 0x6fc63483891446 0x103c45d8ab3112a))) (q (q (w 0xbb441388a10fde 0x209a207c0370eee 0x103e01b840f0656 0x18ac45d8ab31129) (w 0xbb401b840f0c52 0x103e66f853c85db 0x133e08384cd11e9 0x1252173cc0b05cd)) (q (w 0xdc09b849588da 0x2d9415842ed85da 0x15f62be85c689df 0xde01b82ed10a9) (w 0x17cc176c4b50c1d 0x166c2cc82470e72 0x91a2e6c96d0fde 0x166c578457f8afe)))))))) (q (q (q (q (q (q (q (w 0x179460e45e98b66 0x1a063f482468c7b 0x53a39fc59d0b79 0x300c60947c18fe2) (w 0x96c54147c589b6 0x18842bb85c90b96 0x12d4308425b8ab2 0xec45fb47c78be2)) (q (w 0x17cc5a282468f93 0x2c0c4fe47e98b9e 0x2a0c2e785150a2e 0x1fc62ac85770c42) (w 0x20742ac825b0bdd 0x2e7212dc8270c42 0xd8439048718a9a 0x23a62f98cb291cf))) (q (q (w 0x18442c183610d01 0x16345d7876e8d03 0x27044b248fd8b16 0x10745d7490b9872) (w 0x20da213c427083b 0x24362c5858d175e 0x874112854703f9 0xd2c342889d049e)) (q (w 0x4e41bc837b0c8a 0x15c359868f020a 0xe5453780d901c2 0x15e2668037052e) (w 0x184a0fec06709e5 0x87619c860f11d2 0x1eda127c44103f9 0x2fc21a3c83d068e)))) (q (q (q (w 0x19c2b644f3841a 0x16ac49c88a48adb 0x67c1b145ab8ace 0x1074476883c8d0b) (w 0xdb4236819f0d0a 0x224c5d787eb006e 0xdce1db83728d0b 0x10dc20c859114c9)) (q (w 0xf2c4168a4c876f 0x1c4c2388a110756 0x1ca43958691135e 0xa5c2a58c150e5e) (w 0x14d41b187828797 0xd240d389231022 0x308439e87a30e2e 0x162c64a8b011846))) (q (q (w 0x7f43af881d175e 0xdc14b87c308da 0x13b46278441099a 0x2e5a1b1c8250a96) (w 0x28ca20cc9b5124a 0x6c4d484730766 0x1c341a4869111a2 0x162c6118c210e32)) (q (w 0x15c20c881d175e 0xa5c40a882106c6 0x313c22084cd006e 0xd8e412854b09da) (w 0x20721d9c4b90439 0xd8c40d86231762 0x28fa416c5dd0fea 0x3ec50083d70d8e))))) (q (q (q (q (w 0x2084033813b020a 0x207c412854b102a 0x1b0c50848e9908a 0x6bc25c850b0866) (w 0x102c474873d193a 0x135c3d1848d0ebe 0x21142b484c309b6 0x188c416885b103e)) (q (w 0xa5c1db83631036 0xdc41287f50a96 0x102e413836384b6 0x146a279c5e509e5) (w 0x22412e8087074e 0x59624e81648113 0xc3c068849f08c9 0x21d2068c2c7127a))) (q (q (w 0x9fc66342c780d6 0x303a050c0a1013a 0x178c333430f8582 0x43e3a2810e88cb) (w 0xbaa072c74501c9 0x152c54742eb9922 0x127e64889a0893b 0x71a0b1c00b02c5)) (q (w 0x156458d41c7821a 0x90e2a882428ccf 0x2ae2050c2770141 0x174c4ff46c39922) (w 0x161e19b8586905b 0x2eda422c62b19f5 0x15543674437886e 0x1b3e19b895a8aab)))) (q (q (q (w 0x58a474c32b1979 0x155c169416387d6 0x1a0619c868085a7 0x2cea476c5dd17b9) (w 0x19c5dd492580ce 0xd8406382f49273 0x293c16b81e301e2 0x24f616085e113ba)) (q (w 0x24ee19b80eb1275 0x199e5d485cb0ccd 0x250619b84b914f5 0x3c411c800b1185) (w 0x178452782d710d6 0x144c309486b8582 0xcdc25c89dd1187 0x252e4a685269287))) (q (q (w 0xc2a4a6c5dd1751 0x27424aac62119ea 0x3d455282f7039a 0x250443589550276) (w 0x178416088ed0cce 0x20d2435c621026e 0x19c4d6886b0cce 0x24944e88b0690d7)) (q (w 0xb043ee87b10eca 0xfb42a7889f052e 0x188c1858543006e 0x24f23b2c86b135a) (w 0x1fac3db813b1172 0x22e62f081371152 0x1ecc49e83110ad9 0x27ea2b6c1370fc2)))))) (q (q (q (q (q (w 0xf5c0f786c90d22 0x3ec082839305ee 0x15a409d84d701ea 0x10dc2d5856d0762) (w 0x158c4a188b9052e 0xb0418585430eca 0xdc1f680670bc2 0x15b643589ad0c46)) (q (w 0x145c3898a550a71 0x27cc0e9866f03de 0x153c28689250286 0xa5c2a580670bba) (w 0xf5c62e86be8b57 0x135c07d81050726 0xec42b4813b0b1a 0x10dc41a85ab106e))) (q (q (w 0x15b441c883d0a96 0x3ee01b806710d6 0xd2408388db1271 0x1e4207dc03701f6) (w 0xec4082c88b0a66 0x1244630813b9132 0x20d4476866708da 0x2fe462a45338cce)) (q (w 0x46c47386c305ee 0x27ba2b6c7d90582 0x1bd43d886b51292 0x110414b85350832) (w 0x3184445889f0f22 0xb0401b80fb0eda 0x12b42c58b408b57 0x224c3cb84cd175e)))) (q (q (q (w 0x1b640a282f48ecb 0x30845d2853d067e 0x2ebc2c58aa314ba 0x153c16085e1099a) (w 0x257c29b41458a1a 0x25d4356858b11a2 0x1ebc26d834d06f2 0x152c14b81450ada)) (q (w 0x14342488c610eca 0xdc1b6846d0a9e 0x1dd20a2c5ab0bc2 0x15b63b5876f1566) (w 0x22a426684ad123d 0x1bd236cc8930f2e 0x1ecc37f89ef178a 0x1b642208ab30832))) (q (q (w 0xd844e88a3890d7 0x136c3d789ef1732 0x21ac0a587d90ad2 0x15b463086d9052e) (w 0x14cc16085ab028a 0x109a0a2c03701f6 0x3224536883503ce 0x15a441b836d08da)) (q (w 0xdc41e8833099a 0x24345a044278f4a 0x109c3c28835095a 0x133422082970832) (w 0x5143b08833107a 0x51607d80370a66 0x1db220cc6670ed9 0x3ec311830b0a9e))))) (q (q (q (q (w 0x295a299c145091a 0x2a9417980f503de 0x15b619a89d106c2 0x15a426d8757127a) (w 0x14cc2b1814b1286 0xc2c3ad84190eea 0x3ec2f082c1091a 0x10660a2862309da)) (q (w 0x51420c848d0ec1 0x1f24445414581f6 0xdc49d818919ea 0x199c476813b0cce) (w 0x23f43b6441993ca 0x11042a582970e4a 0xd243b58775099a 0x7ac12f860c8a67))) (q (q (w 0x53c03d80230bda 0x308407a87350b16 0xd242668b6b1986 0x227c14b888b006e) (w 0x29b416b85d30bae 0x1b740b3833701d6 0x106407b80370a66 0x14d2011c0fb028a)) (q (w 0xd242d5c79112ce 0x17c61445ed852e 0x222a435c43d0db3 0x1064011889f0bda) (w 0x1eda011c037028a 0x2f1c61045ed8d0a 0x2a240a748b9899a 0x1ebc4bc87150232)))) (q (q (q (w 0x17b42a582971172 0x3ac53686cf03ce 0x14342a785dd006e 0x14e43488ad28bdb) (w 0x74c497858b0e5e 0xe7c1c985190796 0xedc286854f0bba 0x42408682970a96)) (q (w 0x1b621e5c34911ea 0x241c66984b10952 0x25d42c585370756 0x23d408681090796) (w 0x14342a785dd0692 0xf2e14b854b076e 0x234463c80350725 0x1c6438686530d22))) (q (q (w 0x31e464d8392806b 0x89434488d711a2 0x74c01a8c81079e 0xe7c28a85190ae2) (w 0x1ab201ac2970a96 0x26521e7c37916de 0x12741eb874900aa 0x10ac1368ac70d92)) (q (w 0x1441e38213083e 0x162c29b85390756 0xf2c26b8035079e 0x22e444787af0f1e) (w 0x1d942a58297076e 0x8c2a7850d0bda 0xb7c3a2846d0bba 0x106429986dd0692))))))) (q (q (q (q (q (q (w 0x8e01b80fb028a 0xf2e44987c91151 0x222c1e7c7c91131 0x79c03586f2893b) (w 0x3ac53686cf029e 0x12a44b386fe8953 0x1ecc07a874d034e 0x1f242668b6b1986)) (q (w 0xf2c14b86dd0692 0x24cc44644a9806e 0xf2c14b849d0952 0x3ec20c85330046) (w 0x8e01b81450692 0x199c1e5c0fb1972 0x12763118bb28833 0x24ca1e5c3cb0046))) (q (q (w 0xd243ba876f052e 0x8c20c83cb091a 0x8e07d8037028a 0x3ee2a585491151) (w 0x12b44018bc71681 0x200426689e5194e 0x1b7c2a78802828b 0x51601181450c46)) (q (w 0x202c1e5c6671005 0x202a20cc4cd0ad2 0x199c4a1893d0ada 0x1d741f687a11006) (w 0x2004311848d0bde 0xb040a288050832 0x8c3df87f70bc2 0x69c20e8802828b)))) (q (q (q (w 0x23b44058cc30e76 0x3d4085875d0f42 0x20042668b6b184a 0xb7c011836d08da) (w 0x42e01b81450692 0x142c2c0844b1925 0xcdc25c8a610c26 0x293446b88b087db)) (q (w 0x27ac47183ab0cd2 0x1cec0d783ed0f02 0x23d430188030986 0x42c3118349020e) (w 0x23b440586dd0f42 0x33340118145006e 0x42e011810b09da 0x8c08584191009))) (q (q (w 0xec427481448833 0x42e011810b100a 0x2004085848d0eb9 0x8e1b180230832) (w 0x183c30985f30afd 0x23ac123410b8672 0x51634085cf0be6 0x2ef220cc89b003d)) (q (w 0x50a258cb9b023e 0x188c24844e980c6 0x218415085c68a67 0x1f5c27f819a8adb) (w 0x14e4544804f04fa 0x80c04b8cab149a 0x13fe0d7850d0bba 0x20d42a286671079))))) (q (q (q (q (w 0x1244311830b19e6 0x15fe09b846d003e 0x15fc41c85330615 0x10622bfc13708da) (w 0x61220cc5430aba 0x162c5a44185820e 0x143417280850ca6 0x20740c2881f0bba)) (q (w 0x10642bf81070692 0x24b43d84085806e 0x110444c8b9b0236 0x3064266889f0ad2) (w 0x11b43ee88351116 0x2ef400684b0830b 0x25142a2881f0963 0xdc2368491030a))) (q (q (w 0xc2c3b0457f9022 0x10642bf8623091a 0x2acc452457f810a 0x226c457888f0962) (w 0x1dc441c8c19091a 0x214236857f003e 0x23b433388988aff 0x22a434287648db3)) (q (w 0x1b6444f8893068e 0x20721a3c2df006e 0x148430e46858cce 0x1b8c329872d1332) (w 0x224c26689a90dca 0xd241a383b10d0a 0x11b424880370afe 0x131626286ca868f)))) (q (q (q (w 0x3d4290c7350839 0x248c2398a1b0a6a 0x1e8c394872d135e 0x2ebc2c58a7f0c3a) (w 0x133436cc81d103e 0xd2416f836d08da 0xd1c2a2881b0b4a 0xdc2bf846d0922)) (q (w 0x208400f43478046 0x1d7a1a3c023068e 0x8c0428347091a 0x132c0a68532810b) (w 0xd1e14f81df14be 0x14ce23681850921 0x3b4073814d0989 0x22642ee835305a6))) (q (q (w 0x24ec53b42d38fba 0xec42a28105113e 0x7c299849105a6 0x11b41a3888b1136) (w 0x2262082c0370832 0x32a441a876d18b6 0x414311830b091a 0x8c20c8085068e)) (q (w 0x9641c7402388da 0x8c41340858c1a 0x96626e8a66820b 0x1fa41b080d1048d) (w 0x17942798bfb13a2 0x22ac2a682c10a1a 0x8c236849281a3 0x2aac46088aa86a7)))))) (q (q (q (q (q (w 0x2344478861b067e 0x14d44c486e901ea 0x4146308799095a 0x22541a98023099a) (w 0x44a1a9c023107e 0x1b0c17b886701ce 0x22ac65f85e513a2 0x1fbc23988c101ea)) (q (w 0x3d406841138582 0x1fbc23684731182 0x124e011849481a3 0x2a0c16a81e3154d) (w 0x25a455844958582 0x146c224859d0b86 0x12dc25983a70e72 0x2a9455385cb04ae))) (q (q (w 0x12544e88323066a 0x15dc249830f0ece 0x4143f786271142 0x12561a98023107e) (w 0xe6a262c1ef1309 0xbdc2ed80e70422 0x14343b3882d0d86 0x1cb42f288a1061e)) (q (w 0x44c2b486e31156 0x22ec160836d0fde 0x20fc2498037092a 0x2ee2089c023020a) (w 0x21d445081e306c2 0xb5416b886701ce 0x46c0d58aaf13a2 0x44c26184db0f72)))) (q (q (q (w 0x20fc16083530926 0x44e01181050fde 0x44c01b83e70eed 0x2d642f443538046) (w 0x11745fd8ce30b9a 0x1e642a6850d066e 0x14d439a83ab1156 0x20345f284711182)) (q (w 0x1dc35a89af1246 0x1cbc394872d03de 0x3d449789c31142 0x1fbc36e8b6b0f72) (w 0xd2416f810506da 0x13341a980370226 0xb6a1f3c023112a 0x3ac19b853d1186))) (q (q (w 0x25843cc85c90ba6 0x15bc29a83ab0946 0x14344d7892308e2 0x22840f787290e5a) (w 0xd4c08289c3125e 0x22ac1b68637099a 0x22541f388bb0c3e 0x8c01b81130692)) (q (w 0xa7c4f488b486a7 0x14340ef83e79932 0x16f42cd89d088e3 0x79c1d3844f1606) (w 0x153428688710a2a 0x14a2227c5770c4e 0x7d41718495953e 0x203445583b10a92))))) (q (q (q (q (w 0x124c4508077089e 0xd2408287ef1176 0xd4c01180370226 0xa5c4bb811286a7) (w 0xf5a249c353006e 0xf5e2a583d310d6 0xf5c26ecac70d91 0x424086846f0726)) (q (w 0x124c26b8b5d052e 0x22cc2a58297076e 0xdc1a9834910e6 0xf9a084c0230226) (w 0x150c2a288ab0a1a 0x424406801f03be 0x41445983531142 0x1dc45040238046))) (q (q (w 0x4262a3821e820b 0x19a201cc0390121 0x11c445540918caa 0x44e2a185451142) (w 0x10f443687d10d91 0x1e4201ac035075a 0x11cc46886e90a6a 0xdb436180f51752)) (q (w 0x1e5a1a9c5e1006e 0x14d46728b970882 0xd4c23988d10dd2 0x3d4630846d1452) (w 0xdc1b686c30236 0x222a1a9c0d50bc2 0x47c1a98715061e 0xd8c1b686c3022a)))) (q (q (q (w 0x178401180d5006e 0xf3c41a435393ca 0x200c33388ed006e 0x1ac55d43ad8cce) (w 0x2a6c3a78c9f013e 0x110422189b90da6 0x1f1c25184bb06d2 0x94c12f83ab0c22)) (q (w 0x17c2e981eb19a6 0xb5c56780170746 0xcdc536895b01ca 0x3d409b80d502ce) (w 0x16aa02fc0f7021a 0x23d402f889f052e 0x20d401b84cd0692 0x1e1202fc803075a))) (q (q (w 0x1c5c21389230a6a 0x152c14b8c231602 0x27e01b883d121a 0x2f9429a852119c9) (w 0x1cbc39686b51246 0x17b45d7858b0c3a 0x23d436e80f50952 0xdb4236809f0692)) (q (w 0x1cea04fc037099a 0x2014661841d034e 0x15a41a487a101ea 0x202c3fb86dd16d6) (w 0x13341d6805f013e 0x17e01b836d08da 0x11d204fc6671115 0x9fc13e81a71302))))))))) (q (q (q (q (q (q (q (q (w 0x14e43a483ab14ba 0x8940f78065149a 0x333c26581d3043e 0x147c2ee850d0a9e) (w 0x3de449854b08da 0x7ae1d881f50659 0x25f44e980f7111a 0xde435686af11a2)) (q (w 0xa5c36e87af1116 0xd2404f88930a96 0xd4c02f88011066 0x3544f2803706c6) (w 0x31bc11b405f8046 0xde41ba8285051a 0x220c21a89ca813f 0x1ba40a084f909ea))) (q (q (w 0x34437288d10ce6 0x20fc3dc88a100ce 0x22ec04f8349069a 0x209c02b86b30e5a) (w 0x1ddc07080df072a 0x203443988b30046 0xdda02bc037099a 0x19141a683511686)) (q (w 0x1ad4478803d021e 0x1bd437486511312 0x36c29a84ad0622 0xb043cc82d701c6) (w 0x8c06a82df18c2 0xdc26688731166 0x17c450403d826e 0xc4c5a18378813f)))) (q (q (q (w 0x191437a8a0b0d6a 0x13340718535095a 0x12ec203818081a3 0x15342868515074e) (w 0x3542bb87c91156 0x1ee43cc819f066e 0x34407280170dba 0x4dc45988730186)) (q (w 0xd2447a8023021a 0xdc01e84cd107e 0xf6c509801a81c7 0x22ec14b84410a96) (w 0x39400e801901c6 0x30c086809f01a2 0xf441f834911ea 0xdc02b81370816))) (q (q (w 0x21cc4068895099a 0x76011805f1166 0xf63ad80df0efd 0x5fa02bc6f10ed9) (w 0x184c59185f304be 0x12e45f0833714c2 0x37c3c8405f8c46 0x354246805f0eda)) (q (w 0x1d7406f878080bf 0x7402f8022813f 0x1a24112405f86c6 0x1e5c1d88297122a) (w 0x34606f806719ba 0x135c071c39307ad 0x15a41db81f70d7e 0xec414b8a57122a))))) (q (q (q (q (w 0x1d540a5877501b6 0x3d406887450ee2 0x2ea40e985430a9e 0x17844ef830b19d6) (w 0x17e401e809f141e 0xdc31184ed01aa 0x14e40f780a481a3 0x26f451840e58b3e)) (q (w 0x19c072800f0026 0x41c16f80370692 0x3de5bb82e881cb 0x130c0d7844b0a15) (w 0x1b7447a874d0f66 0x7d44548c8d0c06 0xd2403380fb01ee 0x12e401b810701ca))) (q (q (w 0x17242e885cf14c2 0x142a072c62317c2 0x69427181810b8a 0x3de5e686dd0eae) (w 0x1e8426181af07d9 0x180c36e88f50e76 0x41c072880b0692 0x160428983b301ee)) (q (w 0x72c0e981e303ce 0xcdc5308b230c26 0xdc31184b901ba 0x3de0fa8a9881cb) (w 0x23d421b84d70069 0x14342a787970a96 0x19c07b8793089e 0x2b406f81070f2a)))) (q (q (q (w 0xdc1a4803d05be 0x12740f5876e806b 0x152c1bc86ad12fa 0xd43338775052e) (w 0x344072809f0692 0xdc00e802301aa 0x74246805f06c6 0xf61a4890a806b)) (q (w 0x228202fc3c5137d 0x964285409f806a 0xad441340d1834a 0x8c06a8ce10972) (w 0x2aba072c035003a 0x2a9c4e88bc309fa 0xc3c3b380f305ae 0x4360d587ef0582))) (q (q (w 0x20fc0fa84951331 0x22ac2a483b1021a 0x8c06a825b089e 0xdc04f880d0fde) (w 0x4360728035003a 0x22c068844b0e71 0x184c0c081e70b02 0xcdc53082391646)) (q (w 0x3463f784b90766 0x2abc087c4c30ad1 0xb5c47389d11156 0x1fbc160811b01e6) (w 0x135c23780e28297 0x26dc64d82e50c36 0x1abc46b88d111e2 0x20fc1a483790d5a)))))) (q (q (q (q (q (w 0x1e6406d80e38296 0x152c20583b701a2 0xdc08688bb052e 0x7401180d50356) (w 0xd440688731166 0x170a068c0e5013e 0x2f0c1418cc50892 0x1d9c1888aa706e2)) (q (w 0xb0418780f305ae 0x1f12086c5770fde 0x162c086883f03ea 0x1b8435a86fd0a4a) (w 0x15241d888c10dca 0x136c1a6844f1156 0x1fbc00e802301aa 0x1ee4072809f101a))) (q (q (w 0xdc205803501a2 0x2ab465f88aa821b 0xb5c3b3831113a2 0x1b7441f82c1061e) (w 0xdc08688bb052e 0x20343f7802301aa 0x3443dc80e5013e 0x11ca068c40b006a)) (q (w 0x136c1a683790d1a 0x43c45540e58202 0x336c1b084f30336 0x20fa086c7ef0582) (w 0x1a2446b810d0902 0x21d41238225013a 0x55c0ac80670a96 0x3943dc81a502f6)))) (q (q (q (w 0xb740e981e303ce 0x1ddc67084b9066e 0x27c3f7802301aa 0x20343158855052e) (w 0x7406886271176 0x1a22072c40b006a 0x23d4125801b1226 0x160c044410d8a96)) (q (w 0x3204389869e8113 0x146c222857105ca 0x1fc015824b0ea2 0x59c439801703ce) (w 0x276400d40178a96 0x92c23783930032 0x24ec2a0401b8186 0x1d444f08a248187))) (q (q (w 0x11c23a80bf0dc2 0x6dc28380c30756 0x6c31388bb0a96 0x83c0b0827d04de) (w 0x5c43a8033013a 0x1fbc2868089048e 0x55c0ad8181013e 0xcdc0db817b02b2)) (q (w 0x152c1db84b901aa 0x1ee408684d70986 0x318441f83490dba 0xa5c205816701ca) (w 0x189c45d862b10aa 0x8c4598873101a 0x5e01a801d01a2 0x22ac0e3801b01ed))))) (q (q (q (q (w 0xedc08684d7002e 0x318441f83490a96 0x21cc459802302ce 0x20343158855052e) (w 0x7406886271176 0x5e072840b006a 0x38a00dc8e51155 0x3540d5854b076e)) (q (w 0x215414b88731166 0x189c45d880d0c56 0x394205801d01a2 0xd400b879901b6) (w 0x179436140178046 0x163418787671156 0xd3436e8975107e 0x39400b87b909b6))) (q (q (w 0xa5c04f802301aa 0x22ec406862b10aa 0xd400e80d10c4e 0x2ff45c040178816) (w 0x7600b803706da 0x209426683951569 0x8c410801d0c42 0x7640d881d0ebe)) (q (w 0x12e441288fb0ad9 0x188c64e87c30766 0x1e8c27f873c806b 0x151440f86dd0c06) (w 0x20741d98349006a 0x150c1858811020e 0x11b441087c3003e 0x743118037002e)))) (q (q (q (w 0x763af8023193a 0x151440f84b11039 0x1b6201acc19104a 0xd2434288250a8a) (w 0x7c26680351022 0x74236881b1042 0x123401b836d002e 0x61401b401d803a)) (q (w 0x74236834713ca 0x24ec09d4035802e 0x11b41a388ed0312 0xd1c16980348113) (w 0x5c00e89e508da 0x27430f889e813b 0xd1c04480350692 0x7401b89e508da))) (q (q (w 0x11b41a3888b002e 0x5c20c8017003a 0x1dbc06f8792806b 0x8c24680568113) (w 0x7401a862314be 0xd6413801d802e 0x33845e08971107d 0x7401180d50eee)) (q (w 0x225400b8037020a 0xd201bc01d104e 0x7c01b88bb0226 0xde00e88b3002e) (w 0x251c3dc81a50b0d 0xb5c41f85d30dba 0x35419b84b912e2 0xdc00e80170046))))))) (q (q (q (q (q (q (w 0x41400b4037806a 0xd4011803719c2 0x44c45d4023803a 0x5c00f80350046) (w 0xe9a00bc01d1166 0x2bdc123401d87f6 0x173c307402393a2 0xde1d589c6806b)) (q (w 0x13e202bc6250dbd 0xa8c4b1409d8b5e 0x73417b409f8716 0x83412340c3839e) (w 0xe24650838e81a3 0x147c66a8cf081b7 0x13c3e640e3840e 0x91a072c557174e))) (q (q (w 0x189465440f784de 0xe741cc87cc820b 0xd840ec8842821b 0x43e0958125021a) (w 0x44e18983150d2d 0x10841408ca30331 0x173c37c413b8846 0x6ec06d414b8b92)) (q (w 0x21b20b0c3310c56 0xcc406d417b8a96 0x5fe083866c81b7 0xf3427c83171639) (w 0x62608a8cae830b 0x2ada0d5ca4b0579 0x24409e41b780ea 0x71e0eb82d48123)))) (q (q (q (w 0x170a0f5cbe3126d 0x41c0f541f7885a 0x73c19582d483d7 0xec44ed420f8396) (w 0x174c16a421f83ea 0x92e195895d03be 0x87a129c3f30735 0x44c615421f8a92)) (q (w 0x96e25784fa84b3 0xa141bc425f8876 0x96612c83450503 0x7a2140c34b0501) (w 0x15dc12b894f0b9e 0xa8e153824683d3 0x1f0a15ac2111199 0xa4c1a042bd88d2))) (q (q (w 0x96a169c37b06ea 0xa341bd425b887e 0xd143e74315862a 0x1a54169c2d30226) (w 0x15942b38bd8865b 0x96e12d832c868b 0x115c1ff83fb0a29 0x123c1ab8476865b)) (q (w 0xd4e10787c2868f 0x35e06b868b0c89 0x21521abc29706f1 0x255a1b1c6210c52) (w 0xd243fb43698686 0x1acc2628a0486ef 0xa5c3378671044e 0x22bc2208344872b))))) (q (q (q (q (w 0xeb624588b2868b 0xece44084871165 0x1ada1dbc5991581 0xbd21e2c1290262) (w 0x135419f87b5025e 0x2a421e7cb270c32 0x120c29e81dd105e 0x290c2ab8207078a)) (q (w 0x22da1e2c2c10bce 0x4bc66b43d794ee 0xfc438687b512fa 0x22bc2a28441068a) (w 0x179c1e283d7114a 0x159c1e743c58582 0x3d467543cf8bce 0x19cc0a1814101aa))) (q (q (w 0x201c03383cf0e5e 0x22042f387e5078a 0x1dc444788b30582 0x33242ae8144878b) (w 0xecc1e28820828b 0xeb641c8881075a 0xece44b862d1179 0x84a1e2c54b1845)) (q (w 0x14629c853700a2 0x29ac55e831b0561 0x9f41b242139596 0xf3e00b881886cb) (w 0x1f521ebc29913e5 0x29e436a43e7802e 0xbc42e485e7018e 0x13bc15d8a1f05e6)))) (q (q (q (w 0x18ac0f18cb1070e 0x2c7c01682c10656 0xb660688631632 0x1ea4520812918cd) (w 0x8ca1f6c5e70582 0x209a03ccc2f00f2 0x121c315897f07da 0xfb44e687c287db)) (q (w 0x10a42e143ed86da 0x18ac5fe887c87e7 0xfb400b8887002e 0xfb4016887c87db) (w 0xffe00b8819002e 0x121c450802d104d 0xb61ff83ed002e 0x14342a081cd01a1))) (q (q (w 0xfb600b888681a3 0xfb21ffc017168d 0x1224016840b891a 0x164430e402d805a) (w 0x6409e441989a2 0x336c17d441d8282 0x18dc30944278582 0x14342a78536886f)) (q (w 0xc7c0af443d8bba 0x90415d415f8be6 0x5c418423d847a 0x1a6438385748577) (w 0x113e2a78518887f 0x834390827d0c79 0xa5c5b344698472 0x11c6063813488df)))))) (q (q (q (q (q (w 0x50c07a80d5093d 0x944e744758282 0xf841fd8c1e88ef 0x2ffc03a810c8903) (w 0x123e0c482070462 0xb043be81c71961 0x74429e41c79672 0x121c1f34493839a)) (q (w 0x73c11d8c4a87cf 0x1f5400b82450396 0xa5c35d423b8916 0x1fbc11d871a848b) (w 0x3400380110eb6 0x12562bb88708477 0x7440e6800d0f79 0x12a62c0851a893b))) (q (q (w 0x7e60fc83b50a55 0x275a258c3530fe5 0x2262c1d10396 0xc4415e4001807e) (w 0x239439786b506ea 0x1e24611403f8692 0xa5c26e8a36857b 0x4400388748997)) (q (w 0x1fb40a144d7801a 0x91612282bc89b7 0xfc373812f0185 0x177c00680070022) (w 0x1b5437984d50f3e 0x4400387ef099a 0x132c35d403f801a 0x14e42a085570756)))) (q (q (q (w 0x73400680070022 0x30e1b6823b03a2 0x442a185570489 0x124a0e8c00d000e) (w 0x30c2c581d114ba 0x133436a85df007e 0x3400380110b4a 0x30a01fc7ef047e)) (q (w 0x1bca061c5dd1306 0x1ba447880c312ca 0x1c008803f09f2 0xfe3f78441001a) (w 0xd343738b3d0f3d 0x1c0e780110692 0x30e19f81cd001a 0xfc26b87e10bba))) (q (q (w 0x12742a786ca839b 0x443f085dd039a 0x2acc26b800d000e 0x1b542ef80c2839b) (w 0x340088007039a 0x1f2a01fc03f09ae 0x1bca01fc03f0962 0xd3c30c40c39122)) (q (w 0x1f641f387f2839b 0x440068875007e 0x1504379403f800e 0x122c43a41d183de) (w 0x1b2a11fcbcd0477 0x1874379858b087a 0x13e437488f11906 0xfc1cc84d50882))))) (q (q (q (q (w 0x432122c7ab069a 0x121c61343e78aae 0xfa41f78245087b 0x30a122c03f07c6) (w 0x2061c03f07ce 0x28dc4fd814101b2 0x16c033824f0a96 0x26dc06186bb052e)) (q (w 0x1ba437686730d22 0x309c22084f90dea 0x4bc24284870986 0xe4416f82450306) (w 0xf8c1f4839907de 0x177c236803f0736 0x25942c581d08003 0xe641ce8975133a))) (q (q (w 0xde435688f1007e 0x2ccc24240c38692 0x1abc32480c30986 0xe6c1cc829706f2) (w 0x1b9c1a485df007e 0x1a7417240c38002 0x68446e858683a3 0x96c50680150946)) (q (w 0x1b440e886af0dda 0x1344301871f0e36 0x309c07a8133098e 0x16942618487090a) (w 0xe641f783910d6e 0xfc1cd83e307d2 0x1b9c1a485df026e 0x5606186bb0002)))) (q (q (q (w 0x162c37985570a6d 0xe641ce861d12ca 0x281c6134245807e 0x9143968923090e) (w 0xd2406186bb002a 0xfbc2ef80010dce 0x21d401f83e307d2 0xfbc1f483e3047e)) (q (w 0x13546134001807e 0xfbc24288f30912 0xe6c1f183e90732 0x384322401588da) (w 0x177c43a40c381b2 0x93e2a78874847f 0x14f429b82790b41 0x96c12786ca84b7))) (q (q (w 0x8fc2d2839d0732 0x21d2127c03f07d2 0x311c3654279890e 0xf8c1f4823f0e72) (w 0xb821c8c03f07de 0x1c7c03384410532 0x1c240008afd0436 0xfa413c8c270476)) (q (w 0x151c01f83ef07c6 0x93c37983910d76 0x17da11dc3550f56 0x5c42ed82410656) (w 0x8ec37382c11756 0x2bf41cd839d0722 0xf8c1f783e90002 0x93c11f833f007e)))))))) (q (q (q (q (q (q (w 0x8fe22083f08477 0x2bf4127c6250da1 0xf8c1f783e90002 0xfa439c8279807e) (w 0x8ec01f83ef07c6 0x2ebc365423b8e36 0x259430e86f30b16 0x110427c86e911e2)) (q (w 0x8ec09787ab09aa 0x13ac576871a85c3 0xe6427682e1090a 0x457e85df0736) (w 0xfc1f183ef07d2 0xf8c1f783e9087a 0x93c10d42e1807e 0x2ba127c4c10e3e))) (q (q (w 0x1bcc35d825b0a9e 0x1ba44788965048a 0xe641ce85a5049e 0x8ec0008afd08da) (w 0x309c24587090bbe 0xfbc1f183e9090e 0x13ac122c71b007e 0xfc1f783e9090e)) (q (w 0x122c1228132849f 0xe6c1cc824f090a 0x4ce01f82e10bbe 0x916195831b0bed) (w 0x17dc18482790711 0xfbc1f4800115fa 0xe3a127c03f07c6 0x18942f9838912d2)))) (q (q (q (w 0xb5407881a3049e 0xe742ed824505ae 0x457e85df0736 0xfc1f183ef07d2) (w 0x68c5c78084848b 0x16943128bd1097a 0xfbc1f186d1007e 0xcac3684085807e)) (q (w 0x1c6c12285d3010a 0x130c26a80150f56 0x177c2438c270266 0xfbc1f4800115fa) (w 0x643a803f07c6 0x1b4200ac77d1949 0xf8c1f4800107fe 0x146a042c03f07de))) (q (q (w 0x5c45f413392a6 0x1fbc1b08426848b 0x9e62a588ba849f 0xb8607380ed0da9) (w 0xe4608a811f0da9 0xe6e038806b0da9 0xf8e03780750da9 0xf9e2e985fd05ad)) (q (w 0x2da1f7c3bd076d 0x2e7a1ffc0c1084a 0x10f62f084278c5e 0x12762ac85790a29) (w 0xaf2084c2970211 0x23da258c2970a96 0x2d7a260c443132e 0xec0a044cb80ce))))) (q (q (q (q (w 0x1044518403b80b2 0x71e2f381c68823 0x1a5a227c50d089d 0x31f226bc281160a) (w 0xd2451a44dd896a 0x13ce00b882889c7 0x5ac09e84c70189 0xdbc33986791122)) (q (w 0x28345c686f50dd2 0xd0c3c18c9d095a 0x1d7c2208545069a 0x1c4c57f8264818b) (w 0x28345c686ef0506 0x1a0440e416b8882 0xce4043816b0946 0x19dc24581d9018a))) (q (q (w 0x174c164889d0476 0x332417a85450492 0x31fc412885b0b2e 0x20443d18c19025e) (w 0x1f0c19f8349069a 0x20642ef88291042 0x2072043c51f09e6 0x1e8c41487c3028a)) (q (w 0x19cc26d81d0818b 0x330430c872f0e52 0x151440884e303f2 0x12ac59484d11396) (w 0x2054220858d1812 0x4bc06241459042 0x1e8c2798819028a 0x21c60484a309aa)))) (q (q (q (w 0x1d7a062c4410b1a 0x206406281458916 0x30ec37440c589e6 0x1e0a0b5c44109f6) (w 0x21c0b584ad018a 0xce43f8881c818b 0x20720ecc8290f86 0x1f0c25d8c7d064a)) (q (w 0xe7c63a881c8477 0x171c1fd8c7c8687 0x207447d832518ea 0xafc0ec82a10476) (w 0x2094310855f0f86 0x13cc40c8829018a 0x4f402c8b2083b3 0x19a421a841d0282))) (q (q (w 0x3244c684f9079a 0x1e8a11dc4d501fe 0x122c3af823b03b2 0x3144128c191022) (w 0x13cc40c8adb1052 0x21e40a8821010e 0x113425e87fd1039 0x15f20ecc4ed07c2)) (q (w 0x76463e432588a6 0x168a0ecc2b9064a 0xfac61685bf0676 0x13b415c832503b2) (w 0xb3427441d98a3e 0x23ec0ec873d0886 0x21c3c18c9d095a 0x18842af848b0ebe)))))) (w 0x20a41b680c5104a 0x43c4f31032 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,968354193227153521),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,74357387384380798763606178),(11,2072663),(13,1720511412533338174),(14,14027366532),(15,92915846938711),(17,77380587498728999716487330),(19,66800826099900788803485832),(22,139103321989303),(26,1153060608063275196),(27,1477290092405784584),(28,9961593119610983661583),(29,153934245339143),(30,4169428083101386858537),(31,1335409),(37,126457663250575),(40,609138438975003871658447847592),(43,1139547610493542593),(45,153934379556869),(47,549703412597462412191520178318),(59,9335137994713458876569),(60,70124191552762044587573382),(61,9187550532977523703905),(66,80273342496881),(67,9187289289555928948801),(68,1035913686403563541),(72,247718871904206868),(78,34156213156237184156172336),(79,5192923322692747408753945948192913),(80,74357461319992923332534415),(81,4169401048307872243732),(82,2287643984011888607240),(83,262470492037476332793527459884),(86,1491011),(87,8412530502476195242009),(88,436899746759082004),(89,100067639189659),(93,62870636581021727692275848),(97,1823994134646661126),(100,23690199102),(103,103908211351590),(104,609138438938101360918879723692),(107,122414069709916001290829830),(109,77380587498735595980849309),(110,9335137994716411764893),(113,9187518997881305768086),(114,75264155684703895750516887),(121,99517749108884),(123,860289795288826018),(125,131956831232041),(130,1139547610426122409),(132,89464680079549715785760804),(133,77380587593326032367927453),(134,574474000446768720772995268740),(135,4706091014078297540169694620868744),(136,4021795574921199894572),(137,14905446628856040898589),(142,7932820615056929751176),(153,621515119063244967929095422108),(157,284510456374389121731173684360022534103182),(162,136903627538456),(165,14094443003379419758654),(168,10552235719785313460246),(170,193520556703821),(174,9224371956933029240979),(175,76471679389624492671361171),(176,9335065932172423872669),(177,67103020661321796974485639),(178,1004404982089474194),(181,508963389252010046),(183,619042261483807790925434208406),(184,5192905994554511962466671706652840),(187,4138077076589425978151056727736452),(189,12101573063096387575833),(190,7564052382712339865754),(191,819741999438700567),(194,119696643127111072944242717),(195,77380587377125211902304409),(196,1040432130579177619),(203,92368640614409),(213,8855301951524279926928),(219,1116985626589282441),(220,869283249304879120),(226,1044961022799282325),(227,64986884071757018981220502),(228,193520556802065),(230,210014103363639),(232,231451358846998),(234,89471284018418509091504132),(242,11342749829),(244,633901773564580930594052513960),(245,391847256133017625),(246,1026919682631049348),(249,9335174030109158318237),(251,77380144848951916751347888),(252,13208364209916567019527),(253,10847144907794660253702),(254,3579091732647842619412),(263,139101174407331),(265,633898146196650609570183643295),(266,1035923583082487942),(267,1035927981732978822),(269,9445602259984048185489),(270,77380587539282836839481501),(271,463918594066292761),(275,3481897),(283,3910984495092619116572),(285,2150175605557964633026689488904217),(286,1080966726785761424),(287,62129319976991),(289,76473081517817778801025186),(290,2031703),(291,102266259734690),(293,77380587539282838114705577),(294,13577312605488242360365),(295,614092615175778493123601358980),(297,65894242622850078675615876),(299,9445872513900143747292),(300,122113314174702019078856733),(301,74357793388417197140459718),(303,193520556679197),(307,25635987503),(308,13503521126143398363185),(316,136355548831785),(320,175926222905385),(335,9335097462316812542088),(337,8892168410377017901201),(341,229254348963860),(343,869296994543485073),(344,1085473625552068770),(346,1040435979809603719),(349,139102583701558),(350,34156213156237182209867824),(351,1139531116677685405),(355,9150274191577006022788),(361,122113314206249757130022941),(368,7896021699202881994838),(371,4058752127205888016406),(373,815247201408360596),(374,9445872513898667016349),(376,104465886920854),(380,2892073),(383,1878035133500973082),(389,140754200363191),(391,1031424932129742981),(394,1441187617906696221),(395,193520556793885),(398,869298643609600157),(402,77380587593332631518183569),(406,72544109497576526230200526),(409,1031424932129906845),(412,1139514621251829917),(414,1112516666678747300),(416,14905446628856175190060),(417,77380587593326032770637893),(418,1657456611449176161),(419,70126220802705890685010056),(424,210013029621791),(425,16980123811),(427,1441214007528112169),(432,860288145685758111),(433,141304224686144),(434,1076465876877131958),(435,105565935550622),(436,2150158270771006118245676999884844),(437,1040432131183132807),(441,1661864000788856880),(443,819747495520755752),(456,7896030706402270937174),(457,3911115110478472429574),(458,5699966220440371760086024198627353),(459,887298196832829572),(460,896305396087570564),(461,7895895594564756512854),(462,124804368744580),(467,13691822212),(468,15302434948),(470,7181353014),(473,1157563659410341984),(475,74357830281905344760897734),(476,9335174025162362724533),(477,12027736550504854511622),(479,74357129229057803783684231),(482,13577312605487772336169),(483,117661570228358),(484,126457663250566),(485,1139547611097006120),(486,193520556818509),(487,16980295860),(491,4169148829135479668753),(495,15053020595190753755202),(497,7895967656007152246870),(499,1157564209300938900),(500,932334193106534532),(502,16980574422),(503,74357830281905344760963279),(504,508963389251911711),(505,77380144848943670346965168),(508,126034501605920164077404172),(511,7637744768020833730696),(513,14832672900),(516,136349911621725),(517,139103322161305),(519,74357793388417197140197542),(520,609136625549358428175966994583),(521,13209454081026391023695),(522,77380144848956864486310063),(523,27717525598),(524,1720437186572705854),(525,153934379556884),(531,1121531563320582337),(539,626472622134718654160500687036),(542,1121528813735911607),(543,4021867631414518071340),(551,1121523316177797284),(556,1396146123605008409),(557,131956429430928),(558,1071984270166769830),(562,70126220933327874010955926),(564,1044962119425319062),(567,4169459608298778337311),(568,7895918115861831000198),(570,84633883995366555610456072),(571,623994324093810174514926264453),(576,596758434119235746451376439470),(583,70126220757662197494333593),(585,1108013067185733795),(586,1139543212379906212),(589,9335160511064878760114),(590,9187564042126802657476),(591,9076622342513382047892),(595,1261038134314082312),(596,9335083949870273822884),(600,4169459609948045951017),(607,138553499295900),(608,3579082717203525869585),(610,127558718431395),(612,193520556793887),(613,89464348038150891455676441),(615,436896996771946521),(617,1585320400517718047),(619,53171270007003704406999214110458347561),(620,77682819084263437972709545),(622,9335047910078071341213),(628,153933305774097),(631,633901773564567400001813487778),(633,1474647),(635,1585388571379613776),(640,9187564012436163166344),(647,15436906723),(666,193520556761117),(669,1031423831812808851),(671,76473745654667421699965096),(682,42540427923886377437964624076519784605),(693,1139542110049312935),(697,200118633340972),(706,414368550791315464),(708,1135039063399170220),(711,111225344837137533896097839),(720,131957436039342),(731,636377351706831180215142916232),(757,15680241429891131383856),(763,138555311210682),(765,1139547611433074881),(778,130568157950968302156636208),(796,1751936540138848260),(797,1261038134985170951),(798,8781695141205171814550),(799,1787965337157812228),(800,9076883578782177681577),(801,1751958533056086060),(802,1823994134176776196),(803,1842008532686258180),(804,3449113),(805,2629913),(806,2398346971949840908308),(807,2398355979149095649300),(809,3547447),(811,3318025),(813,15089787958356128948230),(814,3481873),(815,3514641),(816,3547409),(817,1135000025098764425),(818,819740900598718518),(819,139104932995301),(824,3514649),(825,3547417),(829,1896075923242672166),(830,3547423),(834,139104932995252),(835,3350823),(840,3547433),(841,14499618272979467206722),(842,14942340130748496445506),(843,1819512527466643500),(844,1842030525603495980),(845,2548009),(849,138548934877277),(850,3252551),(851,725166955476254736),(853,2398355985746165415956),(858,3547457),(860,14647975838707683155993),(865,9076662876011016405140),(866,62870046267194771252543621),(867,2941257),(869,125354124558468),(870,14610298737421724516418),(871,139100368904339),(872,138548264091780),(873,1080944183911415920),(874,963850593599782998),(878,5838921759),(891,85772108734599),(893,3449191),(898,123323420585954960200040514),(905,3481969),(910,1139516821281816738),(913,557135889458790364289495687303),(914,34156213156235533949059120),(915,9076622340864584360083),(920,8855121781692070961176),(922,725163654659670032),(923,9076798001593970114583),(924,136354073264332),(927,77380144848956864553672879),(929,1531277204183556121),(940,58337607564905675761115289),(947,1116993323170717828),(953,4169401060401426366472),(958,74356059200793093166407842),(965,8560329705973257527462),(974,1031430430090764457),(981,711649014467035166),(992,6003989429740413057247955105660964),(998,8560329705973257527465),(1001,193521630584909),(1005,175926223011871),(1007,8781695141208258961583),(1009,968374537145360519),(1011,4169428067157797052441),(1012,5132071149981424160061995609325730),(1016,1139547611097505980),(1028,1261038133911388179),(1035,623994626029937016361509421204),(1041,210013633912911),(1047,8560104494653659848837),(1053,76171182117838041390874756),(1058,76472970819338938034225314),(1064,210014103412795),(1069,131956831846511),(1070,131957436039345),(1071,824258248953725061),(1074,869296994543542434),(1075,103366241173637),(1076,1085494515534733448),(1078,12101532530699741241369),(1080,1085497268072390820),(1082,136349240836228),(1084,12101573076292473487368),(1107,1139540463197888669),(1114,13691822217),(1116,5050891988822588386775740975661104),(1120,188023401332823),(1122,1107989974220185750),(1123,1040435979809603753),(1124,436879402975092761),(1125,436886549196644360),(1126,1040435979809603750),(1127,869294245831483545),(1128,3383639),(1129,9335137994716412084412),(1130,1544791853705510950),(1131,3383607),(1132,2547993),(1133,154485544902678),(1135,7564052382712138514580),(1136,1071984270166614182),(1138,210014305050686),(1140,9335065917328211648672),(1142,139104932995303),(1143,1108009767241474203),(1144,3383679),(1145,689133764974657566),(1148,227056533880894),(1149,15906275440),(1151,141303955062848),(1152,1139547611097506012),(1153,869299742987010207),(1154,34155954856766561615052817),(1156,1116981224716894238),(1158,75264081699513687138377782),(1159,3137889),(1160,508963389252026448),(1163,8412404431376664789022),(1164,3416405),(1165,1589823999339372569),(1166,74357830281905344559308966),(1168,194071185047614),(1169,3514721),(1171,176478126587984),(1172,77380107761785892322017296),(1173,176473294159880),(1176,153934379556886),(1177,508963387104280624),(1178,176475777458214),(1181,1139546507558756505),(1183,175926222970928),(1189,1661888742619406374),(1190,1139547611097522405),(1191,9445872508951536042172),(1192,1153060608666992819),(1195,262470492037476332793191841836),(1196,9076622340864785694855),(1197,103366241001619),(1198,9445872513898734166197),(1202,1720437186975481918),(1205,9445872508950931939516),(1207,8781695141206178586793),(1208,1139511323186667668),(1209,8560320698773935521924),(1214,3383655),(1219,8560158544446727987336),(1221,968374537145335958),(1222,227053513662486),(1223,9445872482559699689625),(1224,63475284052849770200481939),(1225,175926223011895),(1228,170428664832038),(1229,869298644079460514),(1231,2629929),(1233,554661822473859659052858130574),(1234,176475978784806),(1235,9076816018191502762162),(1237,77378373754332164943773841),(1238,15033098265),(1240,7932955736241568268438),(1242,175926222913567),(1243,3449161),(1245,3837359667078345834504),(1247,549703412597448901392638066830),(1252,8560320698774472663204),(1253,15053020599040051101762),(1256,1139514621721690274),(1257,3449129),(1258,13614165527149926465544),(1262,103366375415972),(1263,100617461989524),(1264,3481929),(1265,2793801),(1266,15033630807),(1268,9335097462319832735908),(1271,9187334333253817720985),(1273,4169180355983011160084),(1274,1724931989905834064),(1275,1157563658807017569),(1276,1040454673118060696),(1277,10920940892388331929625),(1281,1139511323186667653),(1283,193521630584926),(1284,194068164886588),(1286,193521630584924),(1287,819740904289386517),(1288,111225344864159681416273961),(1291,702645114888167556),(1292,9445602257235269116061),(1296,9445602263833211363488),(1297,1153060604975915181),(1300,117658348167263),(1301,9224493560170953719986),(1302,9076816018191838306482),(1303,210014305050718),(1304,609136625549358428175966994566),(1307,12101573072442370629657),(1308,1031427681043259565),(1313,1040432131183288470),(1315,851279847053607069),(1316,34156213156237184021692433),(1317,105565935476894),(1318,1121523316177813670),(1319,103366375415941),(1320,1535784652907249672),(1321,1117010917370028164),(1324,1107994922022486151),(1325,9150431837907345137798),(1326,131957435981998),(1327,1153058409173917865),(1328,1153060607526084765),(1334,1139510222534189209),(1336,9445602263832338882705),(1337,71937838568131166416920721),(1339,1139547611433148585),(1341,77380587534779238151790760),(1342,75564874335441879278280861),(1343,495449291163623455),(1344,103366240837765),(1345,9445872513900143747260),(1346,77380587593332633128894628),(1347,1044961022799282308),(1349,77380587377131808972079252),(1350,124807187701924),(1352,124806717800596),(1353,5030646720144367759429910676185127),(1354,12101532540045590077457),(1355,111225344855152483302244369),(1360,1031423832416747653),(1361,1108016912255041711),(1362,1107986125795221654),(1363,76473819180408546650243222),(1364,7464543298107294409687738402742352),(1365,1040435979809628310),(1369,62129319977047),(1375,1121500773102297223),(1380,1135007172259405847),(1382,1130533264211607716),(1384,1121500773102297238),(1386,1026924081684324520),(1387,14647012062339038109700),(1388,4169432591648816554025),(1389,6510305342),(1390,1139540462862303411),(1391,1139547611097202752),(1392,968373436358566035),(1393,13023869716791220813832),(1394,53332622934078),(1395,1396149973036507155),(1396,9076667379610442522774),(1397,9076766464300138512543),(1399,9150553440594841485342),(1401,23623114843),(1402,153933708468243),(1404,1720435537305067551),(1405,1117015317564457119),(1406,981897982156210240),(1408,495449289687171103),(1410,14942340134597927993410),(1412,3137817),(1413,1117010915759415428),(1414,25636462654),(1415,103366375415956),(1416,1135025315879510148),(1417,14832672933),(1418,153933305675781),(1419,106115557138460),(1420,1139516820879220884),(1423,1139516820879220900),(1424,2150158270771006118223683948429316),(1426,77380587498735597255950484),(1428,14610298741271156064322),(1429,9297848146915528572982),(1430,210030344020047),(1431,108312969494662),(1433,153941761663001),(1434,10920940888539839766533),(1435,125358956986572),(1436,968378385771700374),(1438,74356870862035935812698271),(1439,8892371093253319286929),(1440,60479649857628),(1441,14905446628855839596585),(1443,981902380337037398),(1445,508963389252026460),(1446,31434469665959508711882760),(1447,210560839303228),(1448,15034138649),(1449,1261030437329993745),(1450,53198639737299335484866695),(1452,1139547059999326365),(1453,1139540462862303419),(1456,247718872306884616),(1458,9445872508951535780027),(1460,138549069095007),(1461,436896996973273110),(1462,633901773896662832675353378978),(1464,53332488470559),(1465,163281839251494),(1466,7895918079571503816727),(1468,131957436063918),(1469,15053002578593220976646),(1470,6653437518339196800118881595719705),(1471,1477290084553752584),(1473,119861130453143),(1474,515044718053547161499015979150),(1476,14093821435703349223455),(1477,1396149423549374502),(1478,34156213156237184021954608),(1480,9334921799940239065116),(1481,8892375604550803300525),(1482,140754200436967),(1488,1121526065091354820),(1489,7464543298107294035887320063410245),(1492,1139547611433148645),(1493,74357424264358147300638888),(1495,1121527164602982497),(1497,140754200355045),(1503,1008928925903593630),(1504,436896996973273113),(1508,170434436251703),(1509,210014103412791),(1511,495453140528119846),(1513,436899747228540950),(1515,74356280534697629862477956),(1517,9335178527112722751676),(1519,202864257892400),(1522,1441187619047546897),(1523,74357461301979076927676551),(1525,9335137996365948010660),(1526,8560320698774405283972),(1527,1585329197751697425),(1529,76473745438468247414636692),(1530,153933305790481),(1533,9335097462319832539309),(1536,9076622340864584392851),(1538,1135039063399170237),(1539,188023401275414),(1540,495449291633590334),(1544,7464206541841990579492301730054210),(1547,1261055726500126728),(1548,1139547611097129129),(1549,252559716987521837668862312452),(1553,13577312605488242499632),(1556,262470492037476332790507159556),(1559,1044931881915957381),(1560,8560329705974398263431),(1562,117661570228361),(1563,9076766458802244731033),(1564,1396172513494884393),(1566,31132127499062362404732936),(1568,89464347790445215167488017),(1569,13691822229),(1571,1153058410315161769),(1572,89464680084053315413131272),(1574,31434469665959508711882777),(1576,202867479470142),(1577,34156213156240482892234800),(1579,135802303979684),(1580,10920940892388331913241),(1583,62129319977054),(1584,1139511323186667673),(1586,74357498236005667501957255),(1587,9076667379610442629270),(1588,9335065917328211706009),(1589,210013029621815),(1590,9335083949869669654692),(1595,1085497268072390852),(1597,107764220035174),(1598,119860593524916),(1600,111225344855152482161532969),(1605,111225344837137533896237097),(1606,1035947774888738918),(1607,8855162322339282550812),(1608,12148039828),(1609,981897982156013608),(1611,127555161366691),(1612,1040457421158785193),(1614,98966516727829),(1618,1031427681043259561),(1620,140754200354985),(1622,75566940325728392431321220),(1624,869299743725289634),(1632,1842008533156143110),(1634,1139547060267884750),(1637,824244503850426503),(1639,1153058408837726304),(1648,136349912072213),(1649,591805161882311353947127013526),(1651,1008892088639291413),(1652,711654513232298005),(1653,9076622342513583374484),(1655,9187564012436163182725),(1662,5192923324203904674261184871137439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2653418 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c3128c471039 0x20642ef8829010e 0x2ebc40e408789e6 0x7661e88aa8818b) (w 0x50c3a1839f103a 0x1bbc33989190e26 0x12b450686f50dd6 0x1104043881f193a)) (q (w 0x122c3af81370f06 0xb3641284f31032 0x120c2348a5d0c79 0x1e8c26a8c088677) (w 0x290c463812f067e 0x1f3422e85d70b16 0x207219dc2070676 0xdbe043881f149a))) (q (q (w 0x4f43e984191641 0x17433889230e5e 0x294350865300b2 0xba61a48adb05d2) (w 0xf4627c87d31651 0x2e2c149828b046d 0x1ad4329837906ea 0xeec02e83d487f7)) (q (w 0x10643528ad70726 0x1b2437a872f07a2 0xba408180f907f6 0x2b6c2208821102a) (w 0x2cc0ce42e98692 0x29740b7827d04fe 0x206439780c50296 0x20441a4855709e6)))) (q (q (q (w 0x21c40f81051026 0x17458a40b39052 0x2b9c01d828b1836 0x1ad4329867306f2) (w 0x11f4241847b0166 0x1e8c17481ef06de 0x20441a48adb0476 0x86441088150676)) (q (w 0x20a408288130aae 0x21c40f848b0ebe 0x209422084f31032 0x31f201dc2cd02ce) (w 0x1552059cb3f064a 0x13ec251834316fe 0x1b243e180630886 0xae4059414b8dea))) (q (q (w 0x40c60d8b8a8167 0xa44144823701c2 0xdd457384e90282 0x1ad4329867306f2) (w 0x2cc39e80630296 0x208440a8167057e 0x18e40f82191052 0x2ce3a1839f18f5)) (q (w 0x13d41338b050225 0x1bac1bc837504be 0x1b5c48c86b511e2 0x1e0c25680b30db6) (w 0x2b6c11d87a300c6 0x188460c88110692 0x122c3af803b0b4a 0x207c08285571026))))) (q (q (q (q (w 0x20a44108815010e 0xee27988190bbe 0x2092031c6851051 0x327425680630ee6) (w 0xec3fa8067026e 0x110450840638f06 0x207c2a4882510b6 0x20640318144810f)) (q (w 0x162c062406389e6 0x1fd42a58b8d0167 0xa5c41284410076 0x51601d87f5104a) (w 0x19c43684670285 0x1fd4220854b0ebe 0x1c444db87190ce6 0x2064508848b0297))) (q (q (w 0x1fd4220854b09e6 0x20940a280b30076 0x42c25d84dc8167 0x3143e185990b36) (w 0x20a403180b30c42 0x18945d9881c8167 0x2ce41480b31026 0x204439481f50cf5)) (q (w 0xe2419f835d0c32 0x11041f887a30346 0x15243f8882510b6 0x18c19880b3103e) (w 0xec3fa88290c4a 0x122c0a58a0c818b 0x23ec04387171246 0x206401d87f50aee)))) (q (q (q (w 0x204c059882909e6 0x52c5c6410b818a 0x110414b858d010e 0x1fd440f85490b4a) (w 0xa9c20a8c7c810f 0x130425d873d096a 0x156418883390946 0x21c41287f10a7e)) (q (w 0xec3fa87c30916 0x20a4279881900c6 0x42c06288130166 0x2094245808680c7) (w 0x31440980630c42 0x2cc41484f31032 0x206a01dc81d0076 0x20a41e7803b090e))) (q (q (w 0x18e4be85268077 0x1162043c34d1265 0x101423b40b38d36 0x3160f085170a32) (w 0x152451b86c70a55 0x51614c8c408217 0x13ba0a5c5e115d5 0xfba0cec2a50e3a)) (q (w 0x15e463b41e18bc6 0x4bc2f384848477 0x17402c863e8513 0x18442d9860e8523) (w 0x676314819c854b 0x2efa153c4d509f1 0x15340f042b987c2 0x134421a84f083c3)))))) (q (q (q (q (q (w 0xba61aa8c08859b 0x179c164812905ed 0x13541aa8ae4864b 0x54633e81508673) (w 0x134a0c2cb290309 0xd245f2433b886a 0xdbe13e85a08687 0xae0158407074d)) (q (w 0x3de180825501ed 0x20bc4ef42558456 0xf3e0ee82070aae 0xf4632187030ae5) (w 0x2a1a1f7c463134d 0xbea1fdc50d03c6 0x8343ef82fb84fa 0xc0458744158bca))) (q (q (w 0x10740668aaa883b 0x31c55540cb8196 0x176c1818309161e 0xb0428685e50196) (w 0x8341fd82468197 0x160658011000a 0x179400282c10e4d 0x145c13082da8607)) (q (w 0x2a8c123426183c6 0x1429c830304c2 0x14342f280110196 0x71455040058582) (w 0x100c28a40cb83ce 0x27442bb87e9054a 0x13c1e084150b42 0x1794108878b0a72)))) (q (q (q (w 0xa962868bfb0582 0x1415280170da9 0xfc24a87ea854b 0xfee3f983038396) (w 0x1f7c2cf83c70f15 0x71416d89d1041a 0x1434152800303ce 0x71413042a58582)) (q (w 0x986160850d03c6 0x17941088a590f15 0x1436882c10a1a 0xb0428680cb054a) (w 0x21436940cb87f6 0x17941e18c64854b 0xc8c2cc858887f7 0xe9416d85170012))) (q (q (w 0x14341cb802f165e 0x1b4c2bb86d08807 0x146428a81e70002 0x9841238a2d0806) (w 0x14f429b8493041a 0xfec00282c10bca 0x1622201c50d0196 0x176c106891d0c02)) (q (w 0x24516845f048e 0x145c0e283a505b6 0x9841cc81e70a32 0xfec00282c10bca) (w 0x32c20183bd0a1a 0x72c2628bec800b 0x162868005000e 0x22ea01fc03f0fd5))))) (q (q (q (q (w 0x32e002854d0a9e 0x12a2130c45f0935 0xfee0f38009074a 0xa5c4da899f18b1) (w 0x21543bb880d0f72 0xfec19280008807 0xb0428685e504c2 0xef41e180050a5a)) (q (w 0x153c45f40018196 0x600080cb800a 0x296417b835d0269 0x98616085e5119a) (w 0xb041878c0117ad 0x211c06f86aa87f7 0x25c400b878d0ed2 0xb5c65883110bee))) (q (q (w 0xcfc01f82c101e6 0xbc09944158612 0xe640f380ef10ce 0x176c20a80c704c2) (w 0xf1c07a83eb1706 0x14344668a5905ee 0xfc29683fb0582 0x42f280050a9a)) (q (w 0x4ce1ca81428003 0x9860f1833505b5 0x91c068820d05f5 0x153401f82c10bca) (w 0x342106c001000a 0xc6c4cd80d19546 0xb042f28b0f01e6 0x4002854d007e)))) (q (q (q (w 0x1ffc624888485f7 0x32c44cd8a38872b 0xdae08f836a87f7 0xb0415a8aa307f5) (w 0x1504002854d007e 0x428685e50422 0x2aac55283fa856b 0x142a6803f0bca)) (q (w 0x266c19380d0882b 0x31c15288670636 0x179417d82b5082a 0x142a6803f0582) (w 0xdac15240018002 0x142a682c1061e 0x3bc15240d181ce 0x34436142b581d2))) (q (q (w 0x153c2f2830f0ece 0x100a068c001000a 0x78c1528211049e 0x150c2f281d303ce) (w 0x1544068854d1176 0x84600080050a9e 0x146a127c92b1369 0x19c09942fb8056)) (q (w 0x203416085e501aa 0x21542a688bb0aa2 0x153c06887770002 0x11841084133800a) (w 0xc8c2f982db0bb6 0x17940998261041a 0x5c44382c10a1a 0x4ce002854f0196))))))) (q (q (q (q (q (q (w 0x3d4097824f0f71 0x1ddc44380670266 0x21540688017052e 0x153c2a6880d1176) (w 0x32c00080050aa2 0x1600b87688003 0x31b2065c0170ffd 0x9e440640d183c6)) (q (w 0x10342038ba08267 0x297412085f6841b 0xcac3158cfc8423 0x2c4c24a42798362) (w 0x212187c57718ee 0xb740f382d7058a 0xc6e0ac8198810b 0x2fca1b5c1230721))) (q (q (w 0xc0c121420f841e 0xc0e2f08ae88487 0xeda0afc35902bd 0x179c59e43598a9a) (w 0xd6e1ad83fa8723 0x10fa0b0c4b902c1 0x15941e843b78aca 0xfee6488cea87a3)) (q (w 0x84a0f4c62903d1 0x101424042138c66 0x101e2a484ca8807 0x231a09dc4250275) (w 0x9b402844159962 0xa92136c5c10a72 0x77c4b9441d8012 0x17ba212c50d1932)))) (q (q (q (w 0x11362af843f8c5e 0x21f2174c4d505d1 0x40c6604453802e 0xa4422cc1430282) (w 0x117e2688b2907be 0x4f20aac43b02a9 0x17402c8ad71642 0x118636683df08b2)) (q (w 0x2022234c4ab094a 0x17402c86471982 0xcdc0c0405988b2 0x32c417944598972) (w 0xb9617e82e488ef 0x2a0a23ec0ed05b9 0x12063148577159a 0x127400783c106b1))) (q (q (w 0x2f2a1acc5dd0a1a 0x9b21e0c349169e 0x178c0f381df003a 0x153463b88710a1a) (w 0xca43188388803b 0x21fc24388aa84db 0xc0c3dd4493802e 0x22dc2a2801e8607)) (q (w 0x3142128828892b 0x22b42ab88a30a1a 0x222440785a5092a 0x228c52f8828892b) (w 0x203c27684950766 0xa6c49f43b3890e 0x12340f58778892b 0x2b620f5c3b30692))))) (q (q (q (q (w 0x1044671449b8a8e 0x12a62438888893b 0x87c25441eb83d6 0x12a61d9848d0ef2) (w 0x13064568bb31145 0x13b40f588ff0952 0xd8419986f683d7 0xbdc3dd8215093e)) (q (w 0x3d408088c5154a 0x416087790fe6 0x1d4c53987ba85ef 0xa0c14a81ef182e) (w 0x89411088571546 0x1e6c0e98b17148e 0x35406f89df05ae 0x23443348689027e))) (q (q (w 0x22b42a482f7180e 0xec16088a30002 0x21042f082190fe6 0x1de41d9806703d6) (w 0x7ae2438889091a 0x40607a81010605 0xcfc1a689ef0f75 0xbde0f588be8443)) (q (w 0x20a2181c549101d 0xc0c45688a30002 0x5640be43039082 0x14d439a879b148e) (w 0x1ad449183a70686 0x21c4397872d0062 0x16cc30e82471742 0x2e542c5859b1726)))) (q (q (q (w 0x13343f98baf0a1a 0x2dac56486dd0692 0x225c5e0877905be 0x22b2018c8bf05ee) (w 0x150c01881598a92 0x18bc5d981588767 0x228c41483b310ae 0xc0c40788bf117a)) (q (w 0x268a0acc80f0a96 0x28413e83c7009e 0x20ea050ca5d0852 0x96c51883e10006) (w 0xc445140038a1a 0x203c5ca862f10ae 0x22b445f85531052 0xd2445c88a28063))) (q (q (w 0x203c17b8897052e 0x22f445688bf02b2 0x6a4050425b8062 0x215c53f80030f76) (w 0x177416f846d04b6 0x162c286854f0062 0x22b445f88a3175e 0x11b424882f7112e)) (q (w 0x2b9444b403185ee 0xa545a640a185ee 0x3ac35180a084b7 0xec446a88c08607) (w 0x203c01881f502b2 0xc617b8897099a 0x23443748a071179 0x40417b889708e6)))))) (q (q (q (q (q (w 0x133445f803b0582 0x210442b82f7112e 0xd744f741018062 0x1ba420b8ad082b3) (w 0x1eec5e984f501ea 0x233c3cd84ad02b2 0x133445f803b0582 0x4043bc82f7112e)) (q (w 0x40642b80311082 0x178408084271145 0x215c45f80311082 0x5e40a886e48203) (w 0x51c01484730f76 0x3d408d81151656 0x1e6c07586c313be 0xbdc44b84a3095a))) (q (q (w 0x2104080836d0bc2 0x88405088bf0062 0xb04080846d0922 0x133401888410076) (w 0xc617b8897117e 0x26b2050c5450981 0x297c451415185ee 0xc445f803b0c5e)) (q (w 0x1434062842482b3 0x150c2a288ad1146 0x22fc01d8159117a 0x56645b8031003e) (w 0xc400f80a1117d 0x56431a88bd116e 0x14ec451401f85ee 0x215c5e087790cc6)))) (q (q (q (w 0x22fc018803b02b2 0x1b0a050c2f7112e 0x17842488149029a 0x56423680a11082) (w 0x28617b88bf0076 0xfec42f81151655 0x1de4110830305be 0x215c2f082c102a2)) (q (w 0xc401d84cd02b2 0x45617b8897117e 0x1de41a484cd0605 0xec08a88411782) (w 0x215c17b8897117e 0x77c451411582b2 0x205c451414d8a02 0x28408a814d05d6))) (q (q (w 0xc401d8159003e 0x122c444401f917e 0x262a050c8bf003e 0x81c1a341158582) (w 0x5460fa8bce829b 0x74c5268037089d 0x274c1118c5903de 0xa8a01bc067136e)) (q (w 0xd345b841798566 0xa8e01b87108443 0x11045d7858b1422 0x1b32159c54b052e) (w 0xac13242f78d72 0x50407e8cc08607 0xf7c36682910286 0x10d427c40fd95ea))))) (q (q (q (q (w 0x55419d80fc8283 0xec41340fd8992 0xa4602e83da8077 0x58a025c42b0095) (w 0x2dc20084570842 0x58e049806b017e 0xcee16280e705ad 0x1b540a780eb02c5)) (q (w 0xdfc1be833b0736 0x1f5410d862f0352 0x28219dc18311e6 0x6f43ea89ab0c4a) (w 0x236200808c868f 0xd7619f8a2915c9 0x21ec076833b095a 0xd1c24680eb0f1a))) (q (q (w 0xcac31283888677 0x67456a82b0868f 0xcac63488e9033b 0xcac0ce41bf837e) (w 0x253c53d419d856e 0xe3c0d4835c8563 0x6741c381bf10f6 0x18a415884a30faa)) (q (w 0x1dc43e41bf8656 0x6fe0508077837e 0xea158c99b0075 0x12dc5a3435d8f3a) (w 0xcac01d437d8966 0x266c0f182dc8737 0x2e4a1d8c35f1206 0xbfa1d9c50d0a9a)))) (q (q (q (w 0x46448b42ff869e 0x139459b41198306 0x2d4218434f89ce 0x112c39180be816b) (w 0x2d602380b48803 0x10c026813b017d 0x2f0443e404d8d96 0x21f400b88a28277)) (q (w 0xd3e041834f082f 0x55c157804d166d 0x66418d819b02b6 0xd3c03f80830342) (w 0x1363ee80811206 0x1b2c2fa82cb14f9 0x24c59b8247063a 0x240c0268099012e))) (q (q (w 0x1fc04180810fba 0xb2c0ba8a7c809b 0x91c36585f502ba 0x26404b8093166e) (w 0x1fc04180810fba 0x2dac445415d869e 0x10c41a887d0802 0x2cdc365812b025a)) (q (w 0x56c0ab824701ea 0x5740cc831b0336 0x20c04081a10fba 0x134425834f00fe) (w 0x4b409d876c82bb 0x112c029888b0232 0x9bc05a80bf083e 0x212c123836504ea)))))))) (q (q (q (q (q (q (q (w 0x2d63ee8361106a 0x26fc08cc12d082d 0x1f741b080b50482 0x56c08c8194816b) (w 0x20c0d080b5166e 0x574026834f00fe 0x49c20b404d8102 0x1343658157032a)) (q (w 0x1361a7807f0342 0xc1406981730941 0x91c36584630612 0x25c049818f166e) (w 0x57402681910132 0x204041807f069e 0x2824506404d8fba 0x25e00b801e8103))) (q (q (w 0xe3a00fc01f1111 0x7a04cc32b033a 0x5c44b40b5800a 0x4c409482a481a7) (w 0x49e5b6803a8233 0x21ea09dc0a10ef1 0xa8c6114157802e 0x57615987f682b7)) (q (w 0x20f20b9c54f00ad 0x143431084d902ba 0x20ac15d848b0ec2 0x17742f7803b02e6) (w 0x121c15d415d8a9e 0x576420815d1066 0x11aa0b9c54f0849 0x2e8c43c417593c6)))) (q (q (q (w 0x1ec2c584410a96 0xea0c7c54f0a1a 0xfbc00940018002 0x38e07280e28323) (w 0x63a072c00102b9 0x1ca439589b70e26 0x6661d2800882bb 0x13d2151c1eb112d)) (q (w 0x120c07143059242 0xbcc17885d70f9a 0x38e2ab82070bba 0x290c08c83cf0075) (w 0x9f452e87cd0bae 0x7aa178c55701c6 0xc2c17884910c46 0xe0405e42f18aae))) (q (q (w 0x1b1212eca4b04ba 0x8cc08681ab0052 0x51c0a4811f029a 0xbc424781890236) (w 0x10bc3e685d71486 0x9f41b78a5d16f2 0x38c2ab8207007e 0xa405c81aa821b)) (q (w 0x5245eb814d0466 0x123c0c4811b028e 0xea014c207007e 0x4d406380b9961e) (w 0x46e071803f01ee 0x2f5c01080f30075 0x46c092810f06c2 0x107c2158029007e))))) (q (q (q (q (w 0x38c0278483078e 0x18d2079c5dd0aae 0x43e5c286cf03d6 0x14240e186cf0c69) (w 0x97420a81ed021e 0x8b403c8399024a 0x177401480f3185e 0x38c1858207007e)) (q (w 0xf1c215841f07c2 0x238402785570906 0x81c086896f0c7a 0x20d2014c55701ca) (w 0x21f2014c02901ca 0x7ac0728017090e 0x1e600b878c809f 0xa601480e51005))) (q (q (w 0x38e26a89271369 0x3ce24580e50ed9 0xea086cad10075 0x11b4072810f815e) (w 0x39420b80f30052 0x13c072888a8053 0x13e5ca80298052 0x13c31080e51145)) (q (w 0x154c21f40298052 0x2472072c5dd009f 0xad404240f38406 0x136401285b68237) (w 0x17742f784251932 0x145a08fc54f0a1a 0x3140b941478b66 0xf8a062c5570a1a)))) (q (q (q (w 0x5c43e829f0a76 0x2d400f85570076 0x122c08f876c816b 0x55a05ac03b016a) (w 0x120a4c48d0916 0xa8c0a4876b090e 0x536433803a8293 0x122c42380170201)) (q (w 0x2ecc43e4101816a 0x122c00f8625002e 0x5c3bc41018202 0x15c3b141738202) (w 0x15e080876d0a9e 0x46a0c4c1010ebd 0xc25f83c30652 0xb7c2ee80570312))) (q (q (w 0x52427680b50052 0x1dd40b987690ec6 0x15e080876d0a9e 0x15c0c483b90ef1) (w 0x4043b1876d0a9e 0x17740808763009e 0x15e4e4844e809f 0x1dd2080c2d70075)) (q (w 0x162c5d986210962 0x1d743b68779175e 0xa41a480b50292 0x122c229411b809e) (w 0x46a0b9c11b1146 0x12c4442411b8916 0x7c065801711da 0x13c0148349016a)))))) (q (q (q (q (q (w 0x5240b98baf0b16 0x9fc05e404f8236 0x2dd205ac85d0b42 0x24129411b820e) (w 0x5ce1e1845c8293 0x10720c4c8db17e9 0x2bc40141ab801e 0x6aa0f6c88b03d7)) (q (w 0x66422742078026 0x904028419983ce 0xf9451582110bee 0x1434152883b058a) (w 0x177401482df0006 0x18ec3e98c2880a3 0x10d4604405b80b6 0x2b402c845f07be))) (q (q (w 0x135a108cadb05be 0x73430e8379051a 0x19a433888f10d66 0x9061a482df015a) (w 0x90449880f90421 0x83405a42118692 0x2d6286832d0356 0x1e9c3d087b50421)) (q (w 0x153c28680568357 0x83600b884680af 0x12445d986230545 0x24fa120c04f026e) (w 0x152c14b80370d5e 0x2004151894d1126 0x904243811f1092 0xde01d804f0052)))) (q (q (q (w 0x90601b84871115 0x7bc2ea87370149 0x105a129c45d0a6e 0x56201bc241006e) (w 0x56601b846d02ae 0x15c28b8c0505b9 0xf0c02881e7038a 0x1894028c00308f6)) (q (w 0x333c286854f023e 0x147c0ac887b1116 0x39401482df0bba 0xa8a02bc03b006e) (w 0x39401f8ca9108a 0xec01b86311766 0x144248403780ae 0x4dc01482df0bba))) (q (q (w 0x39401b84ed009e 0x2ecc312854f0a1a 0x13b402781ed0076 0x228a028c03b006e) (w 0xec0728105018a 0x13c09b89e500a2 0x13a028c03709da 0x15e01b84ed135a)) (q (w 0x65c0a18b090c2d 0x130c27580d50342 0x23bc242817d11be 0x3c1ac8a470b16) (w 0x91c1618a2d03c2 0x2ebc2cd803b0766 0x4dc24883c30822 0xb7c01b84ed009e))))) (q (q (q (q (w 0x14342a985dd0052 0x29f446481aa818b 0xfd40f780c50ba2 0x1441e1800f149a) (w 0x291c2c581e10052 0x4dc24882c3145a 0xecc12384ed009e 0xdc5d7859b0076)) (q (w 0x2642062c5dd0a1a 0x11ec241839911de 0x28b40cc80c51462 0xb7c2ee82470586) (w 0xecc28685530052 0x4dc24881e10076 0x2ebc2cd84ed009e 0xe9c22740c5806e))) (q (q (w 0x31400381cb098a 0xdc01d81eb0aa6 0x8da062c057009e 0xa2c14985a7039a) (w 0x1ad44db893f16fa 0xf7c37a86ed0742 0x16450680810d7a 0x2b6c16f80ad08d2)) (q (w 0x2061a484190882 0xb945c5810303f5 0xa4c1ef89570d0e 0x24fc1ba81550516) (w 0x19c433986b30dea 0x235c47884190102 0xd2456d82df015a 0x1ba402c87048103)))) (q (q (q (w 0x2b6c22080810cd2 0xb7c05688071016 0x2dec1ea40818692 0x19cc4db80590c76) (w 0x10ec1d086f50dda 0x22bc10883dd02aa 0x19c5d782b30b16 0x2b428f8081015e)) (q (w 0xa416f804f0076 0x56c0274081806e 0xdc5d7858b0a96 0x2d44fc849c81cb) (w 0x39414c86a70e82 0x2be43d38ae1057e 0x153c5d7815d0b16 0x214c05780670a1a))) (q (q (w 0x177424880810ff2 0x59c276803b026e 0x14401482df009e 0x14442b40b5806e) (w 0x5544878bca81cb 0xacc2c588af0422 0xa401d80af175e 0x203c027803701ca)) (q (w 0x15e02b80c5016a 0x392062c2b3009d 0x39602b85dd14ee 0x1abc32484a70f75) (w 0x2b844ad831106ea 0x1540238491073a 0x1904079886919de 0x29dc27681370406))))))) (q (q (q (q (q (q (w 0xd24027803b0bba 0x15c2ab802901ca 0x8240b940f3806e 0x4162ab807b073a) (w 0x119433484c311f1 0x8cc02a80430286 0x1b2c02ac2090786 0x1244082858b0b6a)) (q (w 0xbac06a80ef01d2 0x17bc276813701e6 0xd24027803b0bba 0x15c2ab802901ca) (w 0x51c5d740e5806e 0x17bc01b850d03be 0x3ce2ab85dd0076 0x1242072c05701ca))) (q (q (w 0x18d208fc2b51862 0x1b3c1524147866e 0x8cc61a86350786 0x9cc2cf8c2f0a7a) (w 0x47e08f82eb0406 0x14a0a3c14705ad 0x2174327842f01ea 0xd2402a82830452)) (q (w 0x12444fb833705aa 0x14bc0a380d5056a 0x162c08f85d70a62 0x14427681370052) (w 0x155c2ee803b0bde 0x13c01b80e500ae 0x3a4082849080a7 0xec027813701de)))) (q (q (q (w 0x51c0acc03709da 0x14c0adc07b0bae 0x17bc028803709da 0x15c2ab85dd0076) (w 0x14e028884b01ca 0x4dc286811f175d 0x14401b84ed009e 0x155c2ee803b0bde)) (q (w 0x14e02980e500ae 0xd9c216812d02dd 0x9f40a385a1056a 0x15e2ea85d70b9e) (w 0x7742488ae10209 0x4dc03d81591522 0x155c01b84ed009e 0x154656407b8076))) (q (q (w 0x35407780e90922 0xbac64b82c30612 0x162c2cd85b506ca 0x4dc16f836700f6) (w 0x14c19f805109da 0x155c2ee803b0bde 0x15602780370052 0x56c08f80570921)) (q (w 0x17742ab85ef00aa 0x13c09b802905be 0x14401b84ed0076 0x2043fc405580a6) (w 0x4dc248846d015e 0x59c01b84ed0076 0x15e028804f00aa 0xa03dc037175e))))) (q (q (q (q (w 0x65c0528107016a 0x10440f781950342 0x103c183842f085a 0xd9c1b2836f14ba) (w 0x1ec13e80570a1a 0x154029833f0bba 0xa416f8051009e 0xc2a780568007)) (q (w 0x15e56f88568007 0x52203dc0510006 0xfd45158191001e 0x8441618309145a) (w 0x14345d7858b06ca 0x22dc44480af03c2 0x14c01d85dd101e 0xb7c028804f00aa))) (q (q (w 0xdc03d80030052 0x139c0cb825280f7 0x324c4fc8599167e 0x25345308491015e) (w 0x177403d862103e6 0xdc276803b026e 0xd9c2a9804f067e 0x154001802905be)) (q (w 0xcfc267805100a6 0xdc027802900a6 0x13b45a8804e8007 0xe841084053806e) (w 0x1e6c45b80559196 0x13c001802900ce 0x1ee01b8baf0b16 0x253445780550f2d)))) (q (q (q (w 0x162c033800300f6 0x11b405780c5175e 0xa401d804f00a6 0xb0c5164055806e) (w 0x166c11d8afd048e 0x78c0c788530b32 0x19bc22789e10e26 0x37c4658143073e)) (q (w 0x2ebc02a87cb0f0e 0x177403380af0a1a 0x13c02880030076 0x156029846d006e) (w 0xec0f6894d101d 0xdc236804f09da 0x76203dc05300aa 0x50c23581ed073e))) (q (q (w 0x1bbc33989190e26 0x110450686f50dd6 0x13b401d807b1016 0x37c01b84ad08da) (w 0x15402780030f02 0x29dc451405380a6 0x15602985dd01e6 0x1ba403dc4ad1419)) (q (w 0x44c08180d68103 0x2c3416f80ad03a2 0x19cc49f83750516 0x1ec37a86ed0d6a) (w 0x20446b88f115ce 0x1543c8889f0692 0xa402780370006 0x1362001c0511096)))))) (q (q (q (q (q (w 0x13b431a80030a1a 0xec2f78051006e 0x15402985570bba 0x12d425d82068007) (w 0xd5406482a68053 0x7d4084403789aa 0x146194803a809f 0x1ffa029c3cb101d)) (q (w 0x203a018c0cb0062 0x121c3ff4055802e 0x8fc402405580aa 0x27d4517407b8006) (w 0xe1c1418b8c8103 0x186419f803b0656 0x151440786250b1a 0x201402a88010882))) (q (q (w 0x2be029880b0006 0x52c33980590fed 0x16a43d089cb0e32 0x174c2b8807b1046) (w 0x1e04198860f0c26 0x1fec05784a3095a 0x203c312858d100e 0x122c3ae84410a8a)) (q (w 0x1544008ab30ffe 0x14c4058003100a 0x12b45c8861280f7 0x16a42b884fb0946) (w 0x1cac39687131246 0x16342a2844100f6 0x1544008003100a 0x203c31280531016)))) (q (q (q (w 0x1ee2c682e880a7 0x17a057c0eb0075 0xb1401d40b58126 0x32e527803a818b) (w 0xea072c1d70075 0xb6401d40eb85aa 0x416462803a81e7 0xea083c3270075)) (q (w 0xb7401d410985b6 0x3be077803a823f 0xea074c0e90075 0x3b401d40e781ce) (w 0x51e160803a81db 0xea0a4c2cf0075 0xb0c01d415985a2 0x576190803a82b7))) (q (q (w 0xea0b7c3230075 0x78c01d417383be 0x63e0f3803a82fb 0xea0c8c3370075) (w 0x261c01d4197866a 0x6ae4ee803a8333 0xea0ebc49f0075 0x291c01d41d99406)) (q (w 0x77e4ef803a83bb 0xea0f1ca810075 0x274401d41e79446 0x7b6361803a83d7) (w 0xea0f9ca5b0075 0x2a8401d41fb954a 0x8a6546803a8423 0xea119ca910075))))) (q (q (q (q (w 0x2b8401d423b95de 0x94e42f803a8483 0xea12eca8b0075 0x2c6401d427d9672) (w 0xa9e58f803a84ff 0xea159cb170075 0x15ac01d42c1964a 0x86e10d803a8587)) (q (w 0xea162cabf0075 0xccc01d42cf9252 0xb564ae803a85a3 0xea107c20f0075) (w 0x37401d42d78a76 0xb665d5803a81bb 0xea16dcc570075 0x318401d42dd954e))) (q (q (w 0xba61fd803a85cb 0xea175c77d0075 0x23a401d42f1994a 0xc2619e803a860f) (w 0xea18dca6d0075 0x297c01d429f853e 0x90e121803a8643 0xea191c93b0075)) (q (w 0x92c01d43278d9e 0x8e011803a8497 0xea194c4750075 0x84c01d41c7838e) (w 0xcae1f3803a8427 0xea196c35b0075 0x5401d427984f2 0x986130803a802b)))) (q (q (q (w 0xea15ac2b50075 0x34401d4085810a 0x9b6136803a81a3 0xea00ec01d0075) (w 0x45401d433388b2 0xcd623e803a822b 0xea04cc0990075 0xb8401d407780ee)) (q (w 0xcde19d803a85c3 0xea0dfc1bf0075 0xd1c01d433b8762 0x6760ce803a867b) (w 0x1b5201dc3b30075 0x1dca095c12b024a 0x5c3d6434780ce 0xd6600b887e869f))) (q (q (w 0x1ce21adc2330a31 0x4021b2c49907fa 0xf3436643678736 0xe06001885486df) (w 0xe660f9839b117d 0xb6413e82f30416 0x1fbc000832d002a 0x51c12288870bce)) (q (w 0x7cc0e34015907e 0x1fbc17581470fc6 0x5445041c78bce 0x7ce2468886802b) (w 0x221c105c66710f9 0xb661a4816a848b 0x21f21d2c00310fe 0xec63c6831b02e6))))))))) (q (q (q (q (q (q (q (q (w 0x22141d2c3a5110d 0xece0f9887b048a 0x21ec1d984ad0761 0xec6444884703e6) (w 0x25621d9c29b0579 0x51c07682e106d6 0x94c1b581ec85c3 0xec441885e105c2)) (q (w 0xb8405c436b910e 0x2e61b587d505d6 0x12b43c681b501b5 0x2be206dc7d50946) (w 0x28a42c684f1121e 0x221422087ad01b6 0x22243128a77030e 0x21fc3ea80b91062))) (q (q (w 0x221c0f9887b0006 0x13dc30540b986d6 0x1c4c49185a90ae2 0x11044b2872b0e5a) (w 0xc43f85450b1a 0x7cc43d8a290b92 0x18940c387ad06aa 0x178441887d506d6)) (q (w 0x221205cc8870172 0x22241b580b9037e 0x36e10588848173 0x163422382990e49) (w 0x24d41a141878a8e 0x61c4428077108e 0x1ffc0fa81f310f6 0x221c001887f0172)))) (q (q (q (w 0x211c01e80da830f 0xd540c38747037a 0x1ffc443800310fe 0x7cc43d84d50172) (w 0x17845d4887c807b 0xf6443803d1062 0x1ffc26a846f108d 0xc43f858d0172)) (q (w 0x36e0f9887b110e 0x1d1c22182990139 0x151c2c680db037a 0x21fc26a803d110a) (w 0x7cc43d88870006 0xf644480b90ffe 0x21fc35887131915 0x61e44287ff0006))) (q (q (w 0x74c0fa81ab1061 0x6fe3ff8225072a 0x16c41fb826b076d 0x197c38c80ab0152) (w 0xc440df868f0d22 0x2f941bd831505fa 0xa54001887f030e 0x5aa0c3c8850ffe)) (q (w 0x89619f81bf895a 0x110c43e8667030d 0xc43f854900ca 0x1ffc0f9887b110e) (w 0x1e340d488470172 0x1eb40d38747033e 0xda201ec889007a 0x61e1ba8281062a))))) (q (q (q (q (w 0x67e44282451111 0x36c3d6822513dd 0x21fc17281470f1a 0xdb40f9887b0006) (w 0x36e444819f110e 0x36c41883a5033d 0x402122c1f310f6 0x912135c191015e)) (q (w 0x7ce0f9887b095a 0xc6c0e98b73009d 0x1ffc0fa8889033e 0x20c4443800310fe) (w 0x1e32027c0b901b6 0x91a027c04f03e6 0xe3c0f3826f047a 0xcf403b839b066e))) (q (q (w 0x2e43ea820f0c4a 0x221c0278847007a 0x13e14c8a48807b 0x84a01ec03d1111) (w 0xa1c2c740778362 0x5fc08d88308173 0x181c39f81ea81b7 0x5fe08c827c8237)) (q (w 0x23920cfc4d506a1 0x317c40041f3969e 0x25c3ff880d090e 0x8f6480880e8427) (w 0x84e40682131016 0x1fe03f80ef0301 0x20140c0c0031019 0xac06042138426)))) (q (q (q (w 0x1ac090814e848b 0x9f60c782c084df 0xb62160c1551821 0x1fec40386991396) (w 0x308a16cc0530ff2 0xb64149825106e6 0x14c3fc858d0a8a 0xb6462885a885b3)) (q (w 0x203402987f906ee 0x20142c685450fee 0xd8408642d98882 0x92609787bf0492) (w 0x248c124815512ad 0x1fec40385a90e2e 0x432124c4410a8a 0x1a644e5816b067e))) (q (q (w 0x308a0b5c7fb100e 0x5ac149825117be 0x151402987f90492 0xb6409788050b1a) (w 0x13443d0880d02d7 0x2032124c4d5098e 0xb664008251890e 0x9260c082130492)) (q (w 0x1cb438989230581 0x14c3fc88510e56 0x110426384d1101a 0x15143fd82511002) (w 0x314a128c8050b1a 0x14c3fc834b0516 0x2034160c58d0a8a 0x94412482d9100a)))))) (q (q (q (q (q (w 0xf4a0c0c2130302 0x2032109c3a10876 0xc40c0880b047a 0x15602a880c8063) (w 0x21443d082c102d5 0x28bc5c4858d098e 0xc02988050ff2 0x1ffc37488f1101a)) (q (w 0x13445174053812e 0x2834374805311e2 0x201401884a31016 0x154400880d0006) (w 0x200c407880d0cce 0x14e25b896a8063 0x323202ac4870eed 0x22820b5c7390006))) (q (q (w 0x12cc0b54181890e 0xc40f48549096e 0x122420541e98a86 0x73c0e58108847b) (w 0xd9a0e5c3e901e2 0xd540c441cf818a 0x6263bb87b90ea2 0x92c450424981fe)) (q (w 0x121c31583070a0a 0x108c20f8a928497 0xa64510850b13e6 0x81c45d802309be) (w 0x17242f885830b02 0xb54309803511a6 0x92c018839b0c56 0x121c11e87770fde)))) (q (q (q (w 0x63c58581888047 0x17fc242851b01ea 0x10c201ac5cf0ba2 0x2a42d6808f0b16) (w 0x22ec2b884450532 0xd2047ca830c1a 0x1ddc033808f0b92 0x74c24040358ea2)) (q (w 0x22ac22284071176 0xd41d583bd07b2 0x140c662846b073e 0x1c4c01184a309fa) (w 0x246432e822713c2 0x18ac0a1866b0cde 0xc43bb80670736 0x92c24387510302))) (q (q (w 0x9f40454023847a 0x12e4453840d04c6 0x8c06a8ce10666 0x8f424381810c56) (w 0x6c412489088047 0x1ddc1b684ed0046 0x7a2011c487047a 0x15240c088ab03c2)) (q (w 0x91a01ac0310266 0x22e1f08b850136 0x22c0be830301a1 0x18342e785f3055e) (w 0x236c09f408b8736 0xcfc48187b901fe 0x22c2c183890fde 0x112c28584b919c2))))) (q (q (q (q (w 0x1fbc1cd862b09be 0xc411e877700ce 0x92c01a80230382 0x16041034023890e) (w 0xb5430988d30be2 0xe6c3158023198a 0x8e24388a1090e 0xc41aa80671879)) (q (w 0xc43f862b0642 0x8f400282df01b6 0x1f541f68279069e 0x8c2298023002e) (w 0xd612a82f28047 0x96a045c2f10061 0x40c31c408f80ca 0xc204409b81f2))) (q (q (w 0xcb4312817081a3 0x51c00185e10736 0x31c66581ca81b7 0x184c16e84b906fa) (w 0xc2c28984910c1a 0x51c08080cb0faa 0xbd2063c1ab02fa 0x2c041a7812b06c2)) (q (w 0x5f4063862302ae 0x16340a381ab0196 0x17845d488850faa 0x1932063c00306b2) (w 0x1e40fd80df01ea 0x31c188819103d6 0x221406d820d052e 0x4dc10c85e11752)))) (q (q (q (w 0x126c44240798faa 0x612063c00310fe 0x4f412f805d15ae 0x17633889230286) (w 0x12f207ac03d0921 0x3d209ec3e107d6 0xe207ac7d502c2 0x2a430c8a370cb2)) (q (w 0x198447889b70d26 0x1c4426384d1095e 0x24445c687190e1a 0xa642238a9707e2) (w 0xe62c6854700c2 0x1d1c538823f0f59 0x220430985710072 0xc43f87d510b2))) (q (q (w 0x1da4312820b110a 0x6b41c64039807a 0xe6c01c4061855e 0x3d43c6803110f6) (w 0x8c01688308073 0x28a41aa8304805b 0x13c3a340f58f5a 0x1f542c680f50436)) (q (w 0x82c44280310a8e 0x21ec312800310fe 0xb601680390946 0xb441887d501b5) (w 0x20c42f085ef0ac6 0x82c0018625005a 0x18543398328805b 0xa5c22080670962))))))) (q (q (q (q (q (q (w 0x151c2c68b010f5a 0xc414b800310fe 0x1da410588850bc2 0xe60168847007a) (w 0x50c29185eb0cdd 0x151c03380a313e6 0x1e42b1404f852e 0xf43b480030616)) (q (w 0x21ec31180310416 0x31c41840398072 0xc401688470072 0xc8443e402d8416) (w 0x4942384039805a 0x1e6162810d054a 0x27a428c81e3074d 0x15740b9829f0452))) (q (q (w 0x7ca051c02d10fa 0x23405b40c78692 0x4d43a38043017e 0xcfc07b827b120a) (w 0xbcc51481c3019a 0x7fc0fd812b0bb6 0x143c06388310bc2 0x21fc3ea81730292)) (q (w 0x21ec01e88470006 0xf04418408d8622 0xc43f858d03be 0x2360f2808c816f) (w 0xd41b0804308e1 0x17840ff807903f6 0x31c43f404382b2 0x211c05183110006)))) (q (q (q (w 0x82c44280390c4a 0x10c0108034819b 0x33441885e103fe 0x64404680b702b2) (w 0xc442fe819703d6 0x189431188470146 0x221401e87d50072 0x221c016c02d0416)) (q (w 0x10e11a80308073 0x2252046c051023d 0xf424480a38916 0x336196817e816f) (w 0x23206dc1730061 0x314079408d815e 0xdfc0cd40f381ce 0x47207ac09302c6))) (q (q (w 0x18a404c411d8352 0x49613780848133 0x73a07ac1bd01e9 0x63c19a412b81ce) (w 0x3ac2888610826b 0x11fc0ad830d11de 0xdfc157819308f2 0x4840b1809301ea)) (q (w 0x4ac1cd8135054a 0x4fe1a981bd0132 0x66411582090ac1 0x1bc01f875901ca) (w 0x8a417d82648293 0x1d640a480e50b06 0x1ee20a4c39b007e 0x2194152814900f6))))) (q (q (q (q (w 0x90c1ae81351156 0x1104095839b007e 0x71c41f88a11176 0xf405b80a10916) (w 0x5262ef844c807f 0x5625683390029 0x5cc2ad81b70469 0xadc0a488a105ae)) (q (w 0x1ee201fc03d007e 0x263c0d48799002a 0xdb41b1819d0132 0x5940bb40998fde) (w 0x56c02384850572 0x4940a7817d0bb2 0x2bc046832304d6 0x48427680150f32))) (q (q (w 0x22ec09a812b10ea 0x1e62023c7b90132 0x1ee402381b5002a 0x164c03e83b6802b) (w 0x19454b809d0156 0x9a023c4410532 0x86c09f809306ca 0x11c3a8826f00d6)) (q (w 0x1984478871318d6 0xfd437a86e90dde 0x130c2738afb09e2 0x6a445087ef09da) (w 0x1e6422081830476 0x11e07a821a804f 0xeec054865b0d79 0x16442c685930cc2)))) (q (q (q (w 0x13ec5c689bb0dea 0x11c3a8829900ca 0x13b43cc84ad004e 0x60c09080330fde) (w 0x2dc01e88bb0882 0x2bec5ac8bda804f 0xcac020819b09ce 0x2bc19d811d04ba)) (q (w 0x540d48133004e 0x4ac43a81210132 0x1fbc01f8031016e 0x28401e88a1026a) (w 0x541cd80a0802b 0x9e09181fa802b 0xfe08b812110e9 0x25c01e848b0029))) (q (q (w 0x11e0378030802b 0x21fa035c2310061 0x1514455406f8006 0x7ac0ff803480fb) (w 0x51c129814d0042 0x1784174403583ca 0xd419387aa811b 0x179c3cf81470fc6)) (q (w 0x27624387b88133 0x3543398b330119 0x110402784b10c2a 0x1ecc2c682970a8e) (w 0x894082408d8006 0xd404c81190ef6 0xc3d9808d0062 0x179c2d2879f0f72)))))) (q (q (q (q (q (w 0xd3c3dd809d0f5e 0x121c3d740358f76 0xc400b810f0f5a 0x1ee42f08c191752) (w 0xd63dd80350f6e 0xe9a029c62700a5 0x1fbc1528559098a 0xc2046c3a9072e)) (q (w 0xb2c0af409994ee 0x2860dd826c813b 0x2e2054c14708ed 0x182408d40ab8a8e) (w 0x3d62af80308173 0xc208bc2a90061 0x394018411b855a 0x47614e803081cb))) (q (q (w 0xc2090c55d0061 0x154401841258ab6 0x4ce15080308257 0xc203ac0750061) (w 0x1b4018407380e6 0x4d60f2803080db 0xc209fc1ff0061 0x80c01841498402)) (q (w 0x55e0ed8030829f 0xc20acc2050061 0x8ac018415f845a 0xc6117803082c3) (w 0x21d20b1c2190429 0x1b2c2bb85150ab2 0x1b44152808d073a 0x59606d8518811b)))) (q (q (q (w 0x3d631780f50bdd 0x22920b8c5e7186d 0xbb20b9c8b30006 0x21320bbc5f10662) (w 0x5fe001876f002a 0x60e08d8133048d 0x10606080410179 0x3b4060c135023d)) (q (w 0xbd413a816281db 0x6161648129064a 0x626021821700d5 0x77a0c9c8d71871) (w 0xd04171419981b6 0x3dc0af419d851a 0x107c1f941a985e6 0x6d60fb8484835b))) (q (q (w 0x41c158813f0151 0x91c07280428153 0x6d2083c149008a 0x4c04641ad835a) (w 0x12cc004c009001e 0x400e400f896e 0x36c28e40138aee 0x41c0af41b5824a)) (q (w 0x160c0ab8516820f 0x6ee07281aa836f 0x5660ac81310229 0x81a0ddc1970375) (w 0x10405f8083012a 0x114422582068083 0x3404640418082 0x134a003c011000e))))) (q (q (q (q (w 0x3dc0b0400d8872 0x56c075401185de 0x25613b81628107 0x1f4c00684c905ed) (w 0x2fe11481c4801b 0x28b2042c2b50109 0x14404240f782b6 0x4e433f81d482c3)) (q (w 0x25204dcb350136 0x48c08240958092 0x6f609683be8273 0x1b603680730549) (w 0x1ce2b38bcb0759 0x322a0e0c12f0ead 0x248c07e41c38882 0x71e35786b30c92))) (q (q (w 0x3022091c1230381 0x70626884350b2a 0x72e37a87010825 0x1aca0e7c5450edd) (w 0x17ba02ec99300ba 0x110407141db8242 0x124c44641e1852e 0xc005818483c7)) (q (w 0x1144004400b8bbe 0x192c20d41858896 0x120c21841e586f2 0x9cc22d84e70336) (w 0xe2c04f800904e2 0x68c309835f0b02 0x1c1988177043a 0x19cc491800c8013)))) (q (q (q (w 0x2f9a006c72f0e5a 0xe8c148409f8bc6 0x5461aa815082ef 0x5d61d1817502ed) (w 0xa242ec80951361 0x1c123404b8096 0x5de0038902812b 0x7720f4c0071431)) (q (w 0x1c18e41dd800e 0x7de0038a7083e7 0x49a0f5c00703d5 0x1c1b04127800e) (w 0x806003832c83ff 0xcea0bcc00702f1 0x1c03b4203800e 0x2e600380b880ef))) (q (q (w 0x332030c00700c1 0x1c00840cd800e 0x60e00381828023 0x2a2083c007020d) (w 0x1c0d440a9800e 0x7d44ea83c4800f 0x66a0d4c54b0b1a 0x5dc1c4404b8096)) (q (w 0x19414c81a88337 0x68c08b819a840b 0x7c44ea419b83d2 0x442055c0ab050e) (w 0x9342d483a1098e 0x1c3c43682cd09e2 0x44622086c10dd6 0x88a025c12f0095)))))))) (q (q (q (q (q (q (w 0x11aa0f8c1f104ce 0x100c45a420794a2 0x15ec0ab80430a3a 0x2ea208dc2390236) (w 0x25c44341578bbe 0x66c08e81f28413 0x45c04a419b83d2 0x1c603882c6822f)) (q (w 0x38e221829501c5 0x22220f9c03d0ed1 0x543ab420b805a 0x173c5f542158f4e) (w 0x25c0f9421784ae 0xcbc0bb80608433 0x45a030c1f7063e 0x4945424117823a))) (q (q (w 0x12e270804a823b 0xc5c58281410d29 0x78c456414184be 0x86e0ff839083c7) (w 0x2320dec1bd0119 0x25c42341298252 0x5040898186843b 0x3de07b80948227)) (q (w 0x61e1a4858d0961 0x7c418b825f0225 0x89c35986f50396 0x19bc338867311e2) (w 0x332089c5490cd2 0x85a066c2a7031e 0x72e06d8627024a 0x17ea0f8c16f16c9)))) (q (q (q (w 0x1e210bc39b05b6 0x10f413f82010196 0x1a0c0ea40798736 0x234073877683ab) (w 0x5bc0178133020e 0x6d4114823303d6 0x49406d857717d6 0x23403a8188805f)) (q (w 0xbe017813a81cf 0x5240f580830129 0x11c021806b03ce 0x1ac0a781ea808f) (w 0x234073807501da 0x6fa023c0f3008e 0x20fc45d87990692 0xc6c023812b1156))) (q (q (w 0xbc31b80db0276 0xbe3bb84ed06da 0x252023c14104b1 0x6cc1ff406b96b6) (w 0x278454a80250ea2 0x1a7c1cf802b074e 0x146c2dd84bb16b2 0x254456e899917d6)) (q (w 0x2bc0c881090bae 0x16e4122402b8aee 0x2fac28d807102f2 0x175c062815b12a2) (w 0xe8415540718aee 0x96402386950dd6 0x1d61a48adb095a 0x422062c0d5134a))))) (q (q (q (q (w 0x69c06280cf00e2 0x8843dc808f0ea2 0xac3cc84ad0382 0x15240fa83491166) (w 0xe8421d83f88057 0x1a541e886eb02d2 0x11c14080750626 0x12b44c98259062a)) (q (w 0x722023c34915b6 0x196032829515c6 0x1ae2cd81eb00d5 0x1943a881b304dd) (w 0xc3c45581f50a92 0x63c56e808d0946 0xc6c0c8826b064e 0x1f02038c577015e))) (q (q (w 0xfc35781a713a6 0x11c06287b90ea2 0x88403281d3031e 0x7d42a4802b0382) (w 0x12b41a488b30b4a 0x1aa015c0710f32 0x22ac18780130076 0x20fc09d85770056)) (q (w 0x1ddc443802f015a 0x139c0c781bc8027 0xa408485c90ba2 0x90421b89510c1a) (w 0x22ea014c0af0322 0xae41f834906ae 0x15c401480d109f5 0x248c0e18c811156)))) (q (q (q (w 0xac35886b30e26 0x78431b87b90276 0x152c3bb836d09da 0x4c44388bb0882) (w 0x5442a4013805e 0x4e04b80130eee 0x7340fa8b2d04d1 0x1cc49f8b43033a)) (q (w 0xa649f82970e16 0xa2015caf308c1 0x19c446b88f10d66 0x5540158b050cd2) (w 0x125a014c4f5059a 0x4e2768013026e 0x1dd424580970079 0x1dd2017c13b0cce))) (q (q (w 0xbc009403f8916 0x25c24581f2805f 0x263433480fc80cb 0x2da43dd80ff0192) (w 0x20a035c349116e 0x941ad407182ba 0x41c021808d01de 0x36c12080710306)) (q (w 0x1c605f811e8087 0x37c02e80758622 0x22dc03580430f36 0x82c2ac80db0cce) (w 0x23640ce4043812e 0x12ac4e5869500b2 0x1bd4348809a80b3 0xe4c02c80290b0a)))))) (q (q (q (q (q (w 0x29462680f90206 0x22dc0fa85490382 0x2b6c0338097115a 0x10c00186670692) (w 0x82c2ef843f00ae 0x2102021c559012e 0xbc05680430cce 0x55401540438026)) (q (w 0x1abc35986491246 0xac03a83748057 0x36c09083490382 0x8dc3298b8a80bb) (w 0xa402383750dea 0xa1414680590056 0xd245a68adb0382 0x3ec0fa8067012e))) (q (q (w 0xc45488af00ba 0x12b400487968053 0x83a023c4ed0946 0x214c06a80df191e) (w 0x191411381d480b3 0x5d433780f90206 0x11c02c8b530122 0x2d843db82cf0886)) (q (w 0x7d403385fb0a86 0xa4429862503b6 0x25c10585df117a 0x10c41e80031152) (w 0xa60568013005e 0xe7c25680d50161 0x145c28e87550466 0x110403886050322)))) (q (q (q (w 0x36c090848b03b6 0x25c0f985df0276 0x122c0c3876e805f 0x7cc0148003005e) (w 0x4a017c013012e 0x48403840438916 0x194009404781b6 0x12b4004875480b3)) (q (w 0x1843988b8d0946 0x163403d81db042a 0x1694276813b0c4a 0x1d8c2208003039e) (w 0x16410c85df02fe 0x260148013005e 0xbe00480430ec1 0x20dc0178ab303e5))) (q (q (w 0xa400980030012 0x2fbc17c81448013 0x2b9c20c805a805f 0x235c47886491246) (w 0x2b6c35686af0d66 0x10e14b8349127e 0xa202cc0970415 0x4c0238311018e)) (q (w 0x1cc20c802a80b7 0xd241ba86ad11e2 0x126c02d402b8622 0xac023405b8052) (w 0x16c0b98043012e 0xa40048013015a 0x28341cf891a8057 0x1e1433280438a3a))))) (q (q (q (w 0x2401481910c0a 0xc242f780470056 0x2104009812101b6 0x26dc0bd405b8056) (w 0x70c5c6871108ce 0xa5c2a28441121a 0xc41b805b009e 0xac01480090026)) (q (w 0x1440c886348057 0x12b4302804280b7 0x169402d87870c6a 0x18c374404389da) (w 0x7bc2c68545141a 0x85c1c186a302be 0x1694276805b0086 0x36c18481db008e))) (q (q (w 0x85c45640438242 0x36c0908043109a 0x4c014802b0006 0x3457c40438012) (w 0x12ac0538bce801b 0x3e4173405b894a 0xbfa02ec2070726 0x1a5c33a831902a6)) (q (w 0x364061863f0d52 0x204263805d01c2 0xed4147805b0222 0x1ec05581a9075e) (w 0x213c22080670216 0x31c58d03ea 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15504023735),(1,2040039),(2,139102583455768),(3,609136623999638260204197675048),(4,125906295988248),(5,1121514516997365801),(6,2292184664061394726972304713310233),(7,139103322218702),(8,57733181580107307199561768),(9,136354811265121),(10,1581209),(11,2072663),(13,1720511412533338174),(14,72846562344937014544752822),(15,2064598),(17,139103321989175),(19,1108003718115483801),(20,125906296111201),(21,125906295988289),(22,139104932773974),(23,279805884528888626493654245393),(24,8560081975006121230376),(26,824245597589717017),(27,53331683106847),(28,16980295766),(29,132506655170733),(30,14362550358),(31,1121528263039909912),(32,4868335443787030466444542472159367),(33,125906295988264),(35,136904567128104),(37,569520428081583985585034616873),(38,1026908136752160909),(39,34155954870277359087591444),(40,12953559197),(41,1139543211977056444),(42,123709487775768),(43,136905372467264),(44,2040022),(45,149741855825782717806949886510196054130726),(46,82321455822602731531776025682245622746268365922304006),(47,549703412597462412191520178318),(48,1153060605781074065),(49,261355635250346845623329361342570420207641),(54,1080944184649654312),(55,136903559790678),(59,132506252222623),(60,76473745600615978022396056),(61,4169428084751660933151),(62,136354877808745),(63,8117414157133615865989),(64,4169428084752600760400),(66,8855468583059882819697),(67,508963387104165919),(68,1035913686403563541),(69,125906699345960),(70,9798992004),(74,12483674284),(75,87),(76,1139547611433148456),(78,1139516821147476115),(79,8523395679382683246727),(80,1121520015226945693),(81,123159731970144),(84,1107991623890296872),(86,1491011),(89,1337599328449191961),(90,4503170355998412080672933300805767),(91,10268442710),(92,76473450466225446849208509),(93,62870636581021727692275848),(96,103364026212392),(99,508963387104264247),(101,12617965701),(102,9335133491116113404087),(105,15033172055),(107,122414069709916001290829830),(109,15369281576),(110,1139543212245655709),(113,436884900734558225),(114,11611185192),(116,10537312403),(117,12617924772),(119,10537312389),(122,1121531563320287272),(123,9076816018191838199980),(125,131956831232041),(128,12617924756),(130,135252682399894),(132,103366039732372),(133,279807698139001511263187812377),(134,136901949841558),(135,1026874047126118425),(137,5699619573047866710447769413459976),(138,118209782268054),(139,106115355779112),(140,1080982120351064196),(141,8892375605100760375336),(142,77380587593330981109792808),(143,12617810068),(144,136904835899432),(145,968374535332282392),(146,132506789388328),(147,9445872513900143394990),(148,968374535333134468),(149,128108608659496),(154,11074052136),(156,1108003718585311385),(157,2064408),(158,123160135065756),(159,100617059360808),(163,1499315),(165,9187446928742395822239),(166,12617924741),(167,127005338427432),(168,4058752127205888040991),(171,1139547611097506007),(172,118209782013992),(173,1532083),(176,8855468585808661889137),(177,1035923583015108649),(178,1044961022799544360),(181,119860593524838),(184,968374537145335961),(187,106115691282591),(190,15369347237),(192,15302664407),(194,123709689569425),(200,16980091037),(201,1860043275114045481),(203,16980091053),(204,125906363514920),(205,1153027618150522920),(207,210013230948383),(212,34155954870271861999345672),(213,12617965732),(214,42540285934638239735802494555430191254),(219,9335097462319832473640),(220,869283249304879120),(221,139100503253032),(226,1044961022799282325),(227,11843287130212776796185),(229,9335137994716412084264),(232,231451358846998),(235,1107986124318621844),(236,139100503122053),(237,1153058410315161640),(238,12685000861),(239,12282265748),(240,508960088569225247),(241,15435874400),(242,2398355979150169415700),(243,140754468348077),(244,1153027619291390109),(245,16980091054),(246,1107991073731559572),(248,1153060609002873019),(249,14362001432),(251,1153027620096696465),(252,13208364209916567019527),(253,135252212572310),(254,3579091732647842619412),(255,105015642783903),(256,125907034955959),(257,1031430430359019668),(258,4169428084749983096849),(259,3837337142482333499400),(260,2031830),(261,16711860310),(262,139102583783488),(264,125906027970693),(265,1477237858892357702),(269,7932924208294994952351),(270,14362869824),(271,463918594066292761),(272,53332488495135),(275,3481897),(283,3910984495092619116572),(287,62129319976991),(288,118208171581587),(295,2398292919408463626248),(304,1139536611752910996),(319,139101174423700),(320,175926222905385),(337,16913473632),(339,139101174423716),(345,12953559068),(346,131951932645510),(349,139102583701558),(350,34156213156237182209867824),(351,1139531116677685405),(353,139104261480615),(354,136901949841543),(360,125906363719837),(361,122113314206249757130022941),(362,1153060609606779073),(370,139100503122073),(372,135252212367508),(388,135805257162916),(389,140754200363191),(403,16979828883),(414,1139547607875960992),(418,1657456611449176161),(419,4169401060402500149268),(435,139101174382740),(439,980554900497293909560847351874),(448,15503720512),(456,7932955736241568268447),(460,1116998822742122630),(461,16980123837),(467,13691822212),(470,7181353014),(473,34156213156237182209867793),(475,490934144717930540),(484,126457663250566),(491,4169148829135479668753),(504,508963389251911711),(515,10920936392636995239961),(519,74357793388417197140197542),(525,153934379556884),(542,1121528813735911607),(543,1121531563320606913),(586,1441214007528054801),(589,508963387104223273),(804,3449113),(809,3547447),(811,3318025),(818,819740900598718518),(824,3514649),(825,3547417),(843,1819512527466643500),(849,138548934877277),(851,725166955476254736),(858,3547457),(860,14647975838707683155993),(891,85772108734599),(893,3449191),(905,3481969),(929,1531277204183556121),(1005,175926223011871),(1011,4169428067157797052441),(1064,210014103412795),(1129,9335137994716412084412),(1144,3383679),(1151,141303955062848),(1158,75264081699513687138377782),(1164,3416405),(1169,3514721),(1177,508963387104280624),(1189,1661888742619406374),(1231,2629929),(1242,175926222913567),(1243,3449161),(1273,4169180355983011160084),(1277,10920940892388331929625),(1286,193521630584924),(1287,819740904289386517),(1291,702645114888167556),(1321,1117010917370028164),(1345,9445872513900143747260),(1382,1130533264211607716),(1389,6510305342),(1395,1396149973036507155),(1408,495449289687171103),(1416,1135025315879510148),(1440,60479649857628),(1445,508963389252026460),(1446,31434469665959508711882760),(1450,53198639737299335484866695),(1456,247718872306884616),(1460,138549069095007),(1478,34156213156237184021954608),(1492,1139547611433148645),(1508,170434436251703),(1511,495453140528119846),(1544,7464206541841990579492301730054210),(1569,13691822229),(1580,10920940892388331913241),(1587,9076667379610442629270),(1648,136349912072213),(1651,1008892088639291413),(1652,711654513232298005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2653418 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x6a41d7828f00b5 0xc07d80670216 0x16e2c681f50b4a 0x16c032c94b0689) (w 0xc07d81f50b1a 0x80c3dd405b8b4a 0xe3c1c280d50c4a 0xebc263828300ba)) (q (w 0x19c08580810352 0x16c01781b90882 0x18c02881610066 0x7d4032800d02ce) (w 0x16342d2800301f6 0x7a40f381768067 0x1460d18625067a 0x110401b87b3115a))) (q (q (w 0xce0018033109a 0x37c02dc4ad068d 0x7dc39940638f0e 0xacc3bd82050c4a) (w 0xcf2035c4ad0d46 0x33a4101879b0d4e 0x131c02e80d501be 0x42c04083af076a)) (q (w 0xbc09b844100ce 0x1634032800d00d6 0xc07d803300c6 0x16a006c1f50b4a) (w 0xcc00687930112 0x2b402181370006 0xac00480290026 0x1441f887a4801b)))) (q (q (q (w 0x110400188371082 0x4c015882b0052 0x1c4c608402b801a 0xe8426884c70dde) (w 0x283c1038b41141a 0x1104033802b0cca 0x2409b80ad121a 0x20dc01480430a8e)) (q (w 0x260098003001a 0x360048097016d 0x343b580550009 0x22ea002c13b0012) (w 0xc44a400d890e 0x166c04a4013911a 0x225a00ec03b003a 0x224c44a800902ae))) (q (q (w 0x2444a80590012 0x3c22480b88053 0x36c31381cb023a 0xa424388bf024a) (w 0xd2407f81d08057 0x106c0c98668805f 0x121c45f80dd19c2 0x232019c349026e)) (q (w 0x7c400e403b81de 0x22ac45f85770c4e 0xa401584870066 0x5c01c401d800a) (w 0xc240ed402b803e 0xce09280db0c5a 0x22fa00ec01d0055 0x121c00e88550046))))) (q (q (q (q (w 0xcc10440398052 0x10e10f88868067 0x1dc20380b30f59 0x10fc184821f03a6) (w 0xcc0fa80430ab2 0xa400e8039043a 0xe044264005800a 0xcc011801e8067)) (q (w 0xa400e8039000a 0x140068028800b 0xad42ec809e801b 0x221200ec11f01d6) (w 0x16002800d012e 0x364198487107d 0x2102014c009000a 0x1401480338576))) (q (q (w 0xa600480a2800b 0x1daa009c49b0025 0x31a014c0090052 0xc023888d0622) (w 0xe60048005112a 0x21241cd80471129 0x1201cc0090072 0x2444b80390026)) (q (w 0x10e0338b608027 0x18467383d70e91 0x7d402187af00a2 0x225400188ff111a) (w 0x225c01c80131092 0xa409b8009000a 0x21ec00480d28027 0x1dda009c0130012)))) (q (q (q (w 0xa600984870912 0x21541a4801b0009 0x4c24388bf0046 0x23405a80408037) (w 0x90403f8bc900da 0x8c25c8191057e 0xb4a01cc1af09c2 0x1ee401c879901ae)) (q (w 0x2b9c0fc8751005e 0x194c33986fb092a 0x6c39787290d6a 0x22fc01188550692) (w 0xa445985a5015a 0x1403e88ab0b1a 0x42200dc013090e 0x5aa017c09502b6))) (q (q (w 0x14e41de814f01ee 0xe62f1851f0a6e 0xbe161814f005d 0xbc20782730061) (w 0x121c45f81b70072 0xe9c01281c50bc6 0x4c06d8517080a 0x4ac0b280050b4a)) (q (w 0x215200dc01b0a1a 0x126c0f14025890e 0xbe00d80050012 0x92018c2a3117d) (w 0x2401780310046 0x5b408040258026 0x17640ca805f017a 0x61404f8093025a)))))) (q (q (q (q (q (w 0x142d282bf010a 0x3fc127402f89c2 0x31644cf84948073 0x69401781d30ea2) (w 0x152c1b68191003a 0x19c01c87b909c2 0x6c00282970b4a 0x79200ec0130006)) (q (w 0x4dc018801d19c2 0x241a482970052 0x1401280030036 0xc401188548037) (w 0x2401280030036 0x1bc443401b8026 0x8e00d8208803b 0xc240ed8623003d))) (q (q (w 0x4c06d80230242 0x37c4f940258036 0x2841c6878d0506 0x1eb419f86310362) (w 0x1f9c0a88bcf108e 0x7cc00e81f50b1a 0x9401180970a96 0x1600280130036)) (q (w 0x21a004c009001a 0x24019400d852e 0x4943ba4005800a 0x7cc2f38171000e) (w 0x4ec0f5813f012e 0x1404580db028e 0x7ac09f80068013 0x22ec45f8013824a)))) (q (q (q (w 0x1404580db028e 0x4bc11080348037 0x1a8c04a8301021a 0x77445e88970236) (w 0x484003813f03d6 0x51c2f3801b090e 0x1404580db0002 0x215a004c02b0012)) (q (w 0x51c05488530026 0x24002808b01b6 0x7c15388468027 0x1404b80130bce) (w 0x18d2004c00901b6 0xc2c003813f03d6 0x8400840078242 0x7ec1798a530023))) (q (q (w 0x51c45f81eb027e 0x179c0cc808b01b6 0x51c0038013800a 0x242d2808b01b6) (w 0x1e00285e706da 0xac00384870025 0xbcc0088118800f 0x179c0a3813f03f6)) (q (w 0x440f588568023 0x66406d85e70152 0x242d280050116 0xa9c1064009800e) (w 0x2400380db000a 0x24ca003c009003e 0x142f38139067e 0x7b2004c007052e))))) (q (q (q (q (w 0x179c0a382110232 0x8843dc4011800a 0x12b40d5817d03fe 0x4e4013879903d6) (w 0x225400285e705ca 0x248c35c836e8027 0x1abc35985950c92 0x2b6c26a89b51602)) (q (w 0x98410d401b869a 0x2d340f281ef01aa 0x22ac2a48067028e 0x7600380050002) (w 0x4e45f8013092d 0x6b2010c1ff0095 0x2a0c00785d10892 0x189c00285e711a6))) (q (q (w 0xd3430c400f8aee 0x1d4422a85c30b16 0x15dc3138283052a 0x338420d866911e2) (w 0x1c244877701ba 0x966218acc8047 0x74c0298a830212 0x8c1b88c590622)) (q (w 0x15dc3138147069a 0x89c00088ab0a92 0x106c33886b30cde 0x12243bb80dd19c2) (w 0x82011c007000a 0x3c3a88197035e 0x1c0008283052a 0x92007c005025e)))) (q (q (q (w 0x65c130812700a6 0x7bc0e9821b0472 0x1ee400789fb18b2 0x152433782270046) (w 0x33840f887770836 0x37431385770912 0x51c45d88ab117e 0x1c00980050002)) (q (w 0x69467089f2801f 0xcfc1c8804b03de 0x1ddc00687b9003a 0x22ac45f80130012) (w 0xa5c0028001028e 0xfa004c007001e 0x4ec00285e71752 0xb440ff400f8012))) (q (q (w 0x122c00287570dee 0x4e08a81fb02c6 0x11405d843303f9 0x3c406a81150092) (w 0x32c0808b11011a 0xa0c3ed87530622 0x135400d81c701c6 0x2ea443b88ad0546)) (q (w 0xeb42f38001028e 0x1400582df08da 0x1c00781370012 0x23c40cf82368017) (w 0x26d43348113051a 0x71c0a182810fb6 0x224c00880d500ce 0x4005886f1152))))))) (q (q (q (q (q (w 0xb7c23683ad06da 0x2e003800f000a 0x7fc0b182d10ded 0x75c086811503f6) (w 0x179c0038001025e 0x2c01a801b800a 0x14004800f026e 0x784005c009090e)) (q (w 0x34446400f800e 0x2c0028001001e 0x4c086400d800e 0xdb400885e70246) (w 0x4003800b0b4a 0x3e00680050012 0x6c3d7804f0f65 0x4006800f026e))) (q (q (w 0x169400880d5000e 0xdb400280090016 0x221c003c009090e 0x1e04b80070416) (w 0x179c08281310731 0x1442a88870402 0x214a004c097000e 0x8fc003800900ae)) (q (w 0x140008007109a 0x2c24388488017 0x2e0038009108e 0x2c3d3848b0035) (w 0x25c00388470012 0x221406688bc800f 0x140048007087a 0x22b43518b4a8017)))) (q (q (q (w 0x82c06682a316d2 0x10f400581610002 0x240038201058a 0x52c0154001800a) (w 0x51c00480070002 0x1e400f4001800a 0x1c0048005002a 0x2284000c00108da)) (q (w 0xc9c0ec808c800b 0x26060808c800f 0x5346338007142d 0x179c0ac827f0376) (w 0x1e1cd8015028e 0xea004c2b50011 0x534078400b81d2 0x540ad809d06ce))) (q (q (w 0x4d4094400d8736 0x56400581df05d2 0x4451400b8bbe 0x1b40d08b54801f) (w 0x1ec43a58283009a 0xd2403d83b3057a 0x2c0c888350012 0x22642a2858d064e)) (q (w 0x26444f84410006 0x1a2004c0010bbe 0xf6c23583b50032 0xe8410986570e86) (w 0x21442d483b70d2e 0x246447889b70e26 0x1bac37486ed0dde 0x13ec14d828b0526))))) (q (q (q (w 0x243c884ad171a 0x227c2c685450882 0xc44d884b1132 0xb400085df0132) (w 0x222a004c005001e 0x24445400b8002 0x444f40098002 0x20d403d87b08023)) (q (w 0x1eca009c4410002 0xc0098837006e 0x4f41e440138882 0x176437b82d5090a) (w 0x394075811f0ba6 0xe3c0bb818b031a 0x66c0068117070e 0xe6c2ef80150006))) (q (q (w 0x4c44540038c4a 0x3c00380110006 0x2400285df01ea 0xe000887d0002) (w 0x122c000810f0ed9 0x1e00580050006 0xc01e810f0ed1 0xe000800710f6)) (q (w 0x14001846d00b1 0xc0c0887c8007 0x445180170002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h42 h44 h58 h59 h63 h64 h92 h106 h108
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u62 := (R u58 (R u57 (R u42 Z2952 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2653418 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,(R u101 Z1935 101),Z3193⟩,⟨⟨Z287,Z4127,Z287,Z287⟩,Z1180,(R u108 Z2203 108),Z3491⟩,⟨Z519,(R u85 Z1475 85),(R u108 Z2467 108),Z3792⟩,⟨Z723,Z1642,Z2796,Z3943⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4044 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1013 u28 28),(R u101 Z1986 101),Z3301⟩,⟨⟨Z346,(R (R Z4145 u50 50) u60 60),Z346,Z346⟩,Z1215,Z2325,Z3578⟩,⟨Z547,Z1532,Z2601,Z3868⟩,⟨Z805,(R u42 (R u36 Z1723 36) 42),(R Z2856 u127 127),Z3963⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4063 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R u36 Z2028 36),Z3322⟩,⟨Z405,(R u121 Z1265 121),(R Z2381 u106 106),Z3653⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1554,Z2646,Z3903⟩,⟨Z823,Z1810,Z2908,(R Z3983 u26 26)⟩⟩,⟨⟨⟨Z158,(R Z4087 u50 50),Z158,Z158⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z3399⟩,⟨(R u42 Z474 42),Z1358,Z2415,Z3721⟩,⟨(R Z666 u69 69),Z1591,(R Z2694 u100 100),Z3924⟩,⟨Z925,(R u101 Z1889 101),(R u121 Z3029 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,(R u101 Z1939 101),Z3204⟩,⟨⟨Z293,(R Z4131 u62 62),Z293,Z293⟩,Z1190,(R u108 Z2256 108),Z3508⟩,⟨Z528,(R u85 Z1488 85),(R u108 Z2480 108),Z3823⟩,⟨Z753,(R Z1655 u92 92),Z2803,Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4048 u26 26) u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1027,(R u101 Z1996 101),Z3305⟩,⟨⟨(R Z378 u16 16),Z4150,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1219,(R u42 Z2336 42),Z3603⟩,⟨Z554,Z1538,(R (R Z2618 u49 49) u59 59),Z3883⟩,⟨Z809,(R (R Z1762 u100 100) u106 106),(R Z2880 u64 64),Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2045,Z3328⟩,⟨(R u65 Z437 65),(R u121 Z1277 121),Z2386,Z3660⟩,⟨(R u108 Z600 108),(R u63 Z1560 63),(R u36 Z2657 36),Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1814 u100 100),(R u121 Z2935 121),Z3987⟩⟩,⟨⟨⟨Z162,Z4092,Z162,Z162⟩,(R u21 Z1133 21),(R u58 (R u42 Z2136 42) 58),Z3432⟩,⟨Z491,(R (R Z1366 u28 28) u59 59),(R Z2429 u127 127),Z3758⟩,⟨Z688,(R Z1603 u127 127),(R u101 (R u85 Z2736 85) 101),Z3930⟩,⟨Z930,(R u101 Z1894 101),(R u108 Z3084 108),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4034 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,(R u37 Z1959 37),(R Z3209 u122 122)⟩,⟨⟨(R Z326 u5 5),Z4136,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1196,(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3515⟩,⟨Z538,Z1500,Z2574,Z3828⟩,⟨Z767,Z1659,(R u63 Z2814 63),(R Z3953 u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1039 u92 92),Z2009,Z3309⟩,⟨⟨Z387,Z4155,Z387,Z387⟩,Z1223,(R u42 Z2347 42),Z3617⟩,⟨Z558,Z1542,Z2633,Z3895⟩,⟨Z813,(R u36 Z1773 36),(R Z2885 u64 64),(R Z3973 u50 50)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),Z2052,Z3337⟩,⟨(R u65 Z450 65),Z1320,(R u63 Z2390 63),Z3670⟩,⟨Z618,(R u63 Z1569 63),Z2677,(R Z3915 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1834 36),(R u121 Z2940 121),Z3992⟩⟩,⟨⟨⟨Z178,Z4096,Z178,Z178⟩,(R u85 Z1158 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3437⟩,⟨(R Z507 u106 106),(R Z1388 u92 92),(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨Z710,(R (R Z1627 u16 16) u28 28),Z2753,Z3934⟩,⟨Z943,(R u101 Z1901 101),(R u121 Z3137 121),(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4040 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R u37 Z1971 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z335,(R Z4141 u50 50),Z335,Z335⟩,Z1201,(R u101 Z2304 101),Z3525⟩,⟨Z543,(R (R Z1526 u26 26) u62 62),(R Z2591 u122 122),Z3832⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),Z2838,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1060 85),Z2019,Z3317⟩,⟨⟨Z401,(R Z4159 u62 62),Z401,Z401⟩,Z1227,Z2371,Z3644⟩,⟨Z567,Z1546,Z2642,Z3899⟩,⟨Z817,Z1785,Z2902,(R Z3978 u60 60)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4083,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1106 85),(R Z2059 u100 100),Z3384⟩,⟨(R u42 Z463 42),(R (R Z1338 u92 92) u122 122),(R u63 Z2399 63),Z3708⟩,⟨Z647,Z1582,Z2684,Z3920⟩,⟨Z921,(R (R u36 Z1843 36) u44 44),(R u121 Z2944 121),Z4000⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4100 u62 62),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1168 85),(R u108 Z2197 108),Z3458⟩,⟨Z515,(R Z1392 u92 92),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3786⟩,⟨Z719,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2791,(R Z3938 u62 62)⟩,⟨Z956,Z1931,Z3186,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u101 Z1936 101),Z3198⟩,⟨⟨Z288,Z4128,Z288,Z288⟩,Z1182,(R u108 Z2205 108),Z3495⟩,⟨Z520,(R u85 Z1482 85),(R u108 Z2472 108),Z3810⟩,⟨Z724,Z1647,Z2797,(R Z3944 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4045 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),(R u101 Z1987 101),Z3302⟩,⟨⟨(R Z349 u69 69),(R (R Z4146 u50 50) u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1216,Z2329,Z3579⟩,⟨Z548,Z1533,Z2613,Z3875⟩,⟨Z806,(R u42 (R u36 Z1727 36) 42),(R Z2858 u127 127),(R Z3964 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4065,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u36 Z2029 36),Z3323⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),Z2382,Z3654⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u63 Z1557 63),Z2647,Z3904⟩,⟨Z826,Z1811,Z2909,(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4088 u50 50),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1112 85),(R u121 Z2109 121),Z3412⟩,⟨(R u42 Z477 42),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2417,Z3722⟩,⟨(R Z669 u69 69),Z1596,(R Z2696 u100 100),Z3925⟩,⟨Z927,(R u101 Z1890 101),(R u121 Z3039 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,Z979,(R u101 Z1940 101),(R Z3205 u122 122)⟩,⟨⟨(R Z296 u69 69),(R Z4133 u50 50),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1191,(R u108 Z2259 108),Z3510⟩,⟨Z531,(R u85 Z1490 85),Z2485,Z3824⟩,⟨Z756,Z1656,Z2806,Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1036 u92 92),(R u101 Z1997 101),Z3306⟩,⟨⟨(R Z379 u16 16),(R Z4151 u60 60),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1220,(R u42 Z2340 42),Z3613⟩,⟨Z555,Z1539,(R Z2619 u59 59),Z3884⟩,⟨Z810,Z1765,(R Z2881 u64 64),Z3968⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4071 u50 50),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),Z2046,Z3331⟩,⟨(R u65 Z441 65),(R u121 Z1280 121),Z2387,Z3663⟩,⟨(R u108 Z604 108),(R u63 Z1562 63),(R u36 Z2666 36),(R Z3910 u50 50)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1825 36),(R u121 Z2936 121),Z3988⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,(R u21 Z1143 21),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3433⟩,⟨Z497,(R (R Z1367 u25 25) u59 59),(R Z2432 u127 127),Z3759⟩,⟨(R Z694 u16 16),(R Z1604 u127 127),(R u101 (R u85 Z2742 85) 101),Z3931⟩,⟨Z932,(R u101 Z1895 101),(R u108 Z3086 108),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4035 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z983,(R u37 Z1961 37),(R Z3210 u122 122)⟩,⟨⟨Z331,Z4137,Z331,Z331⟩,Z1197,(R u108 (R Z2272 u106 106) 108),Z3517⟩,⟨Z539,Z1503,Z2580,Z3829⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R u63 Z2815 63),Z3954⟩⟩,⟨⟨⟨Z88,Z4056,Z88,Z88⟩,(R Z1040 u92 92),Z2011,Z3310⟩,⟨⟨Z389,(R Z4156 u60 60),Z389,Z389⟩,Z1224,Z2358,Z3618⟩,⟨Z559,Z1543,Z2636,Z3896⟩,⟨Z814,(R u36 Z1774 36),Z2887,Z3974⟩⟩,⟨⟨⟨Z139,Z4075,Z139,Z139⟩,(R u85 Z1103 85),Z2053,Z3339⟩,⟨Z455,Z1331,Z2391,Z3672⟩,⟨(R Z640 u5 5),(R u63 Z1571 63),Z2678,(R Z3916 u62 62)⟩,⟨Z883,(R (R u36 Z1839 36) u44 44),(R u121 Z2941 121),Z3997⟩⟩,⟨⟨⟨Z179,(R Z4097 u60 60),Z179,Z179⟩,(R u85 Z1159 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3439⟩,⟨(R Z511 u106 106),(R Z1389 u92 92),(R (R Z2457 u16 16) u44 44),Z3763⟩,⟨Z715,(R (R Z1628 u28 28) u64 64),(R (R Z2775 u50 50) u62 62),Z3935⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),(R Z4014 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4041 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,Z996,(R u37 Z1972 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z336,(R Z4142 u50 50),Z336,Z336⟩,Z1202,(R u101 Z2313 101),Z3572⟩,⟨Z544,Z1527,(R Z2592 u122 122),Z3854⟩,⟨Z775,(R u101 (R u65 Z1703 65) 101),Z2839,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),(R u36 Z2022 36),Z3318⟩,⟨⟨Z402,(R Z4162 u60 60),Z402,Z402⟩,Z1231,Z2375,Z3645⟩,⟨(R (R Z587 u16 16) u44 44),Z1547,Z2643,Z3900⟩,⟨Z819,Z1791,Z2903,(R Z3979 u62 62)⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,(R u85 Z1107 85),(R Z2062 u100 100),Z3390⟩,⟨(R u42 Z466 42),(R Z1339 u122 122),(R u63 Z2401 63),Z3715⟩,⟨Z648,Z1584,Z2686,Z3921⟩,⟨Z922,(R (R u36 Z1844 36) u44 44),(R (R u121 Z2945 121) u122 122),(R Z4001 u50 50)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4124,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1169 85),(R u108 Z2198 108),Z3465⟩,⟨Z516,Z1393,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3787⟩,⟨Z720,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2792,Z3940⟩,⟨Z959,(R u101 Z1932 101),Z3187,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R u101 Z1937 101),Z3199⟩,⟨⟨Z289,Z4129,Z289,Z289⟩,Z1187,Z2222,Z3505⟩,⟨Z521,(R u85 Z1484 85),(R u108 Z2474 108),Z3816⟩,⟨(R Z747 u16 16),(R Z1653 u92 92),Z2799,Z3945⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),(R u101 Z1988 101),Z3303⟩,⟨⟨(R Z352 u69 69),Z4148,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1217,(R u42 Z2330 42),Z3591⟩,⟨Z550,Z1536,(R (R Z2615 u49 49) u59 59),Z3880⟩,⟨Z807,Z1757,Z2859,Z3965⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u36 Z2030 36),Z3325⟩,⟨(R u1 Z417 1),(R u121 Z1271 121),Z2383,Z3656⟩,⟨(R u108 Z595 108),Z1558,(R u36 Z2653 36),Z3905⟩,⟨Z830,(R Z1812 u100 100),Z2910,Z3985⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4089,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1128,(R Z2112 u106 106),Z3424⟩,⟨(R Z480 u26 26),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2421,Z3724⟩,⟨(R Z670 u69 69),(R Z1601 u127 127),(R u37 (R u21 Z2710 21) 37),Z3926⟩,⟨Z928,(R u101 Z1891 101),(R u121 Z3040 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4031 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z980,(R u101 Z1941 101),(R Z3206 u122 122)⟩,⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u108 Z2268 108),Z3512⟩,⟨Z532,(R u85 Z1493 85),(R u121 Z2516 121),Z3826⟩,⟨Z760,(R Z1657 u92 92),(R u63 Z2811 63),Z3951⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4051,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1037 u92 92),(R u101 Z1998 101),Z3307⟩,⟨⟨Z383,(R Z4152 u62 62),Z383,Z383⟩,Z1221,(R u42 Z2342 42),Z3614⟩,⟨Z556,Z1540,Z2630,Z3885⟩,⟨Z811,(R u36 Z1770 36),Z2882,Z3971⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),Z2047,Z3333⟩,⟨(R u65 Z447 65),Z1282,(R u63 Z2388 63),Z3665⟩,⟨(R u108 Z606 108),(R u63 Z1563 63),Z2674,Z3911⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1830 36),(R u121 Z2938 121),Z3990⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,(R u85 Z1156 85),Z2170,Z3434⟩,⟨Z499,Z1378,Z2435,Z3760⟩,⟨Z702,Z1606,(R u101 (R u85 Z2745 85) 101),(R Z3932 u50 50)⟩,⟨Z934,(R u101 Z1896 101),(R u108 Z3095 108),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4036 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z985,(R u37 Z1969 37),(R u63 Z3231 63)⟩,⟨⟨Z333,(R Z4138 u60 60),Z333,Z333⟩,Z1199,(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3522⟩,⟨Z541,Z1514,(R Z2588 u122 122),Z3830⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),(R u63 Z2823 63),Z3955⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4057 u50 50),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1041 u92 92),(R u36 Z2016 36),(R Z3314 u127 127)⟩,⟨⟨Z392,(R Z4157 u60 60),Z392,Z392⟩,Z1225,Z2365,Z3619⟩,⟨Z560,Z1544,Z2639,Z3897⟩,⟨Z815,(R u36 Z1775 36),Z2894,Z3975⟩⟩,⟨⟨⟨Z141,(R Z4076 u60 60),Z141,Z141⟩,(R u85 Z1104 85),Z2057,Z3341⟩,⟨Z459,(R (R Z1336 u92 92) u122 122),(R u63 Z2392 63),Z3680⟩,⟨(R Z644 u5 5),(R u63 Z1572 63),Z2680,Z3918⟩,⟨(R (R Z908 u26 26) u50 50),(R (R u36 Z1840 36) u44 44),(R u121 Z2942 121),Z3998⟩⟩,⟨⟨⟨Z181,(R Z4098 u60 60),Z181,Z181⟩,(R u85 Z1166 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3445⟩,⟨Z512,(R Z1390 u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3764⟩,⟨Z717,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2778 u50 50) u62 62),Z3936⟩,⟨Z945,Z1905,(R u121 Z3150 121),(R Z4017 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4042 u26 26) u50 50),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1010 u28 28),Z1983,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z343,(R Z4143 u50 50),Z343,Z343⟩,Z1213,(R u101 Z2317 101),Z3575⟩,⟨Z545,Z1529,(R Z2593 u122 122),Z3861⟩,⟨Z776,(R u101 (R u65 Z1704 65) 101),Z2842,Z3961⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u36 Z2023 36),Z3319⟩,⟨⟨Z403,(R Z4163 u62 62),Z403,Z403⟩,Z1232,(R Z2377 u106 106),Z3651⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1550,Z2644,(R Z3901 u26 26)⟩,⟨Z820,Z1808,Z2906,Z3981⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4085,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1108 85),(R Z2063 u100 100),Z3395⟩,⟨Z470,(R (R Z1340 u92 92) u122 122),Z2412,Z3716⟩,⟨Z651,Z1585,Z2688,Z3922⟩,⟨Z923,(R u37 Z1873 37),(R u121 Z3027 121),(R Z4002 u50 50)⟩⟩,⟨⟨⟨Z261,(R Z4125 u50 50),Z261,Z261⟩,(R u85 Z1170 85),(R u108 Z2201 108),Z3467⟩,⟨Z517,(R u21 Z1449 21),(R u108 Z2462 108),Z3789⟩,⟨Z721,Z1636,Z2793,Z3941⟩,⟨Z962,(R u101 Z1933 101),Z3188,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,Z971,(R u101 Z1938 101),Z3200⟩,⟨⟨Z290,(R Z4130 u60 60),Z290,Z290⟩,Z1189,(R u108 Z2255 108),Z3506⟩,⟨Z522,(R u85 Z1487 85),(R u108 Z2478 108),Z3817⟩,⟨(R Z749 u16 16),(R Z1654 u92 92),Z2802,Z3946⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4047 u26 26) u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1016,(R u101 Z1995 101),Z3304⟩,⟨⟨Z359,Z4149,Z359,Z359⟩,Z1218,Z2333,Z3602⟩,⟨Z551,Z1537,(R (R Z2616 u49 49) u59 59),Z3881⟩,⟨Z808,(R (R Z1760 u100 100) u106 106),Z2866,Z3966⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4069,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2031,Z3327⟩,⟨(R u65 Z434 65),(R u121 Z1274 121),(R u63 Z2385 63),Z3658⟩,⟨(R u108 Z598 108),Z1559,Z2654,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u100 100),Z2911,Z3986⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4090,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1131 21),(R u42 Z2135 42),Z3427⟩,⟨Z488,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2426,Z3756⟩,⟨Z671,(R Z1602 u127 127),(R u37 (R u21 Z2716 21) 37),Z3927⟩,⟨Z929,(R u101 Z1892 101),(R u121 Z3041 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4032 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,Z1957,(R Z3207 u122 122)⟩,⟨⟨Z300,Z4135,Z300,Z300⟩,Z1195,(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3514⟩,⟨Z533,Z1496,Z2537,Z3827⟩,⟨Z764,(R Z1658 u92 92),Z2813,Z3952⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,(R u101 Z2000 101),Z3308⟩,⟨⟨Z384,Z4154,Z384,Z384⟩,Z1222,Z2344,Z3616⟩,⟨Z557,Z1541,Z2632,Z3886⟩,⟨Z812,(R u36 Z1771 36),(R Z2884 u64 64),Z3972⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4073,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),Z2051,Z3335⟩,⟨(R u65 Z449 65),Z1319,Z2389,Z3668⟩,⟨(R Z612 u92 92),(R u63 Z1566 63),Z2675,Z3914⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),(R u121 Z2939 121),Z3991⟩⟩,⟨⟨⟨Z175,Z4095,Z175,Z175⟩,(R u85 Z1157 85),Z2188,Z3436⟩,⟨Z502,Z1384,Z2437,Z3761⟩,⟨Z708,Z1608,(R u101 (R u85 Z2746 85) 101),Z3933⟩,⟨Z936,(R u101 Z1898 101),(R (R Z3100 u92 92) u122 122),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4037 u26 26),Z35,Z35⟩,Z988,(R u37 Z1970 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z334,(R Z4139 u62 62),Z334,Z334⟩,Z1200,(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3524⟩,⟨Z542,(R (R Z1525 u26 26) u62 62),(R Z2589 u122 122),Z3831⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),Z2829,Z3957⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4058,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2017 36),(R Z3315 u127 127)⟩,⟨⟨Z400,(R Z4158 u62 62),Z400,Z400⟩,Z1226,Z2369,Z3620⟩,⟨Z565,Z1545,Z2641,Z3898⟩,⟨Z816,Z1782,Z2900,Z3977⟩⟩,⟨⟨⟨Z149,(R Z4077 u62 62),Z149,Z149⟩,(R u85 Z1105 85),(R Z2058 u100 100),Z3357⟩,⟨Z460,(R (R Z1337 u92 92) u122 122),(R u63 Z2394 63),Z3707⟩,⟨Z645,Z1580,Z2682,Z3919⟩,⟨Z920,(R (R u36 Z1842 36) u44 44),(R u121 Z2943 121),Z3999⟩⟩,⟨⟨⟨Z184,(R Z4099 u62 62),Z184,Z184⟩,(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),Z3447⟩,⟨Z513,(R Z1391 u92 92),(R (R Z2459 u16 16) u64 64),Z3784⟩,⟨Z718,(R (R Z1630 u16 16) u64 64),Z2790,(R Z3937 u60 60)⟩,⟨Z946,(R u37 Z1915 37),(R Z3155 u127 127),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4043 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1011 u28 28),(R u101 Z1985 101),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z344,(R Z4144 u50 50),Z344,Z344⟩,Z1214,(R u101 Z2320 101),Z3577⟩,⟨Z546,Z1530,Z2594,Z3866⟩,⟨Z804,Z1712,Z2851,Z3962⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),Z2025,Z3321⟩,⟨⟨Z404,(R (R Z4165 u60 60) u62 62),Z404,Z404⟩,Z1233,(R Z2378 u106 106),Z3652⟩,⟨(R (R Z589 u28 28) u44 44),Z1553,Z2645,Z3902⟩,⟨Z822,Z1809,Z2907,Z3982⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4086,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1109 85),(R u121 Z2102 121),Z3397⟩,⟨(R u42 Z472 42),Z1341,Z2413,Z3719⟩,⟨Z656,Z1587,Z2691,(R Z3923 u26 26)⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121),Z4003⟩⟩,⟨⟨⟨Z284,Z4126,Z284,Z284⟩,(R u85 Z1171 85),(R u108 Z2202 108),Z3488⟩,⟨Z518,(R (R Z1470 u25 25) u61 61),(R u108 Z2466 108),Z3791⟩,⟨Z722,Z1641,Z2794,Z3942⟩,⟨Z967,(R u101 Z1934 101),Z3192,Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
