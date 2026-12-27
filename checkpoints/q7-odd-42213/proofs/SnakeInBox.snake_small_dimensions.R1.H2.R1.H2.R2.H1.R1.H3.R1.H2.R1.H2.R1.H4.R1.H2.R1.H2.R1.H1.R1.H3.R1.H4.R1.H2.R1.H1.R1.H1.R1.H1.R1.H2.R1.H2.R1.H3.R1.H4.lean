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
private def s2652399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874390) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 3359007)) (node (lf 9961593105864873598982) (lf 8855301943827497320616) (lf 193520556818524) (lf 3277149)) (node (lf 1261021641035644936) (lf 139101174472877) (lf 68727060930637) (lf 12885426200)) (node (lf 125905692598437) (lf 1630279) (lf 17181884648) (lf 16107044899))) (node (node (node (lf 1409359877) (lf 15772467302) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 114912791199888) (lf 3326251)) (node (lf 1204243) (lf 103366241173652) (lf 1892455) (lf 3342701)) (node (lf 103914654638235) (lf 4228341791) (lf 7584211023) (lf 100066027552796)) (node (lf 56628540203047) (lf 1477237857080344584) (lf 1139548160517701820) (lf 138549740404776))) (node (node (lf 4764852231) (lf 16040583343) (lf 1540282755446259734) (lf 3408193)) (node (lf 29138736029701) (lf 9076653868811560468630) (lf 1908841) (lf 3391869)) (node (lf 7010483411371519295630) (lf 1441187619047702576) (lf 13577312605488510992432) (lf 10603749406)) (node (lf 1384489) (lf 7315529805) (lf 3219847) (lf 12214517814))) (node (node (lf 2751537157) (lf 106114751783081) (lf 16980353229) (lf 3539273)) (node (lf 30238247673863) (lf 68723839311925) (lf 15638257833) (lf 13087408144)) (node (lf 1351843) (lf 1153027620231053472) (lf 2023603) (lf 12886237248)) (node (lf 1044928033423917192) (lf 7449747535) (lf 3326223) (lf 131954281152576)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449622) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 62128917192783) (lf 3211559)) (node (lf 113810124972175) (lf 12148170899) (lf 15504023779) (lf 3473761)) (node (lf 10404369013426366930962) (lf 139100905971869) (lf 110016824868412175078228012) (lf 786456)) (node (lf 125906229502117) (lf 5839052807) (lf 1135045110511911098) (lf 98967321215016))) (node (node (node (lf 9463472261) (lf 16108052592) (lf 9463472261) (lf 9463472261)) (lf 3154436111) (lf 1810643) (lf 3391797)) (node (lf 10134659219) (lf 1499191) (lf 1612345848116068390) (lf 3309935)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 110620845065368920025317422) (lf 10469769244)) (node (lf 100617059377319) (lf 1695949) (lf 25636487230) (lf 13087703092))) (node (node (lf 11208302727) (lf 35737416622121) (lf 1558297154291458074) (lf 3522881)) (node (lf 10537312403) (lf 16845873339) (lf 7584161895) (lf 3441023)) (node (lf 8191210140627843072142) (lf 175926223011888) (lf 141303419363505) (lf 125354929586206)) (node (lf 10920940892388331929636) (lf 7315628109) (lf 3293443) (lf 12214689846))) (node (node (lf 2751668233) (lf 132504104607919) (lf 53332690034775) (lf 3260747)) (node (lf 47830836371463) (lf 68723570810909) (lf 16175145129) (lf 126453501706256)) (node (lf 1351717) (lf 1614019) (lf 1859795) (lf 1597603)) (node (lf 385059) (lf 5302181903) (lf 3211543) (lf 786499)))) (node (node (node (node (lf 1597573) (lf 1925216) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 7584096337) (lf 3408169)) (node (lf 10035389090457605750792) (lf 6863008549520194945170) (lf 13134568226422339960868) (lf 3391845)) (node (lf 981886983818403986) (lf 35738356244535) (lf 139104396091597) (lf 1925144)) (node (lf 8412490009117514285188) (lf 127007486173319) (lf 139105067049149) (lf 13087604776))) (node (node (lf 11074117765) (lf 91277957943850287122137102) (lf 1810581) (lf 3359031)) (node (lf 14161207443) (lf 170427993604118) (lf 127008828350631) (lf 3457393)) (node (lf 8117414157133615890572) (lf 106115691307167) (lf 131407143362735) (lf 131951865233436)) (node (lf 127005875314855) (lf 1695939) (lf 17249050865) (lf 126455917625396))) (node (node (lf 13356032135) (lf 62125695672361) (lf 1810525) (lf 3342661)) (node (lf 12147990677) (lf 16845856923) (lf 62129454227497) (lf 9663873040)) (node (lf 106113677910161) (lf 141300197744801) (lf 9445818464107210014896) (lf 138549069316126)) (node (lf 10920940892388331913224) (lf 14832738501) (lf 3449251) (lf 12885450816))) (node (node (lf 92368171745412) (lf 132503030833321) (lf 53332690001951) (lf 3178833)) (node (lf 84023517546408279781031942) (lf 139101174472891) (lf 1941739) (lf 138548129792016)) (node (lf 29139809902597) (lf 1613893) (lf 1024101) (lf 1335392)) (node (lf 1417379) (lf 14966989007) (lf 3424537) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 15772450916) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 101553901350691461298487312) (lf 3522857)) (node (lf 7674638247921714299016) (lf 103915996995749) (lf 1062977070778040484) (lf 3457383)) (node (lf 51131384569877) (lf 4362592311) (lf 9298240007368015970476) (lf 10469269532)) (node (lf 56628003282983) (lf 5436399625) (lf 139104127525053) (lf 126455112319016))) (node (node (lf 1105927) (lf 12819226791) (lf 188022797295686) (lf 3522871)) (node (lf 29138736029715) (lf 1107989974220161190) (lf 8781695141208057757862) (lf 3252619)) (node (lf 88521357582479) (lf 864796144299327646) (lf 1974385) (lf 92369580261406)) (node (lf 127005875298439) (lf 1925339) (lf 141304157569216) (lf 138550545711156))) (node (node (lf 1677795335) (lf 62126769446953) (lf 53332555702301) (lf 3408201)) (node (lf 30238247673875) (lf 35738222026781) (lf 15638257893) (lf 98965710602256)) (node (lf 105563922071696) (lf 869299194305052832) (lf 9445818463007429755056) (lf 12080930868)) (node (lf 128104984289445) (lf 14832738445) (lf 3383707) (lf 125357211287616))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 6376054863) (lf 3490135)) (node (lf 100065692762246) (lf 106115557138605) (lf 1941613) (lf 1335320)) (node (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 2023607) (lf 15436374118)) (node (lf 1532079) (lf 16040714439) (lf 3277083) (lf 16912449603))))) (node (node (node (node (node (lf 286725) (lf 876630) (lf 286725) (lf 286725)) (lf 1417261) (lf 1712209) (lf 3490079)) (node (lf 87420906365063) (lf 8855301943827497320592) (lf 1585320401457348688) (lf 3318163)) (node (lf 153933305790472) (lf 139101174472861) (lf 68727060930605) (lf 548888)) (node (lf 99517145063557) (lf 5839118407) (lf 16980599003) (lf 16107462768))) (node (node (node (lf 2483200005) (lf 131956831289446) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 1794259) (lf 3457327)) (node (lf 1543675923) (lf 99517749035156) (lf 61029808136231) (lf 3211631)) (node (lf 121506840682651) (lf 4228309039) (lf 7584210991) (lf 105563585773596)) (node (lf 56628540137479) (lf 1477237857751449608) (lf 1153060608667254972) (lf 100067638165556))) (node (node (lf 2617434119) (lf 16040452239) (lf 1794139) (lf 3440961)) (node (lf 29139004465157) (lf 1531963) (lf 62129454243941) (lf 3416479)) (node (lf 8191075032088930599054) (lf 175926223028284) (lf 13577312605488242360368) (lf 13087522846)) (node (lf 26940786663461) (lf 5436448781) (lf 3227907) (lf 12214599734))) (node (node (lf 22541666230281) (lf 97318524493969) (lf 16980353181) (lf 3162443)) (node (lf 47830433718279) (lf 35738221912093) (lf 16175145189) (lf 9664380944)) (node (lf 1368227) (lf 1153027620096835744) (lf 2056419) (lf 548899)) (node (lf 1044931881915957384) (lf 5436465167) (lf 3522833) (lf 138551351017536)))) (node (node (node (node (lf 1106053) (lf 15301640288) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 6510223437) (lf 3309863)) (node (lf 96217938911367) (lf 12550856883) (lf 8634112179769926238370) (lf 3490145)) (node (lf 87421711769747) (lf 139100905906333) (lf 139104396091621) (lf 15301640216)) (node (lf 125905692565637) (lf 6912794631) (lf 2072701) (lf 100066832859176))) (node (node (node (lf 10000343173) (lf 16912449643) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 1728709) (lf 3473717)) (node (lf 14161191059) (lf 34638307581975) (lf 13208364209916567142438) (lf 3342703)) (node (lf 8117414157133615939732) (lf 106115691405471) (lf 132507192058063) (lf 125354795368476)) (node (lf 96218610196615) (lf 1679555) (lf 25636356158) (lf 12080300084))) (node (node (lf 13355786375) (lf 62125695688745) (lf 14967070875) (lf 3547567)) (node (lf 12147925139) (lf 12819325083) (lf 62129454243881) (lf 3473791)) (node (lf 8191210140077751713934) (lf 106115691421873) (lf 132507057856721) (lf 126454441230366)) (node (lf 89464347790445215167578120) (lf 14027432133) (lf 3326211) (lf 15772074038))) (node (node (lf 92918464454791) (lf 132503030849681) (lf 6510338139) (lf 3293515)) (node (lf 47832447049751) (lf 95509714816837451367415836) (lf 1080992019110461608) (lf 9664552976)) (node (lf 29140078370853) (lf 1630403) (lf 1859763) (lf 704547)) (node (lf 483363) (lf 7449862223) (lf 3277079) (lf 1597536)))) (node (node (node (node (lf 1204359) (lf 16107044960) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 6510223377) (lf 3424553)) (node (lf 97316510998665) (lf 1482805) (lf 128108474179749) (lf 3539301)) (node (lf 981886983952621714) (lf 4362592315) (lf 139104396091565) (lf 16107044888)) (node (lf 8412526040113556504708) (lf 113263053914246) (lf 141304224653533) (lf 11274993704))) (node (node (lf 13221601413) (lf 11879702695) (lf 1613973) (lf 3424567)) (node (lf 7748434236364146507923) (lf 1396149973036613654) (lf 131407143297191) (lf 3482023)) (node (lf 10551960982613777399830) (lf 105015911309471) (lf 1080995317913796814) (lf 138548935098396)) (node (lf 127004935774343) (lf 1794255) (lf 17249050817) (lf 12080472116))) (node (node (lf 7305658333200028598407) (lf 35737416605713) (lf 68725987057755) (lf 3227975)) (node (lf 12147925125) (lf 9224227824150620029082) (lf 7047258153) (lf 85771570872336)) (node (lf 106113677893777) (lf 106115557105825) (lf 8892402629997261095088) (lf 11274616867)) (node (lf 97318121824421) (lf 15906480325) (lf 3482023) (lf 13087801408))) (node (node (lf 9887797121270329483268) (lf 106114751766673) (lf 6510338127) (lf 3359063)) (node (lf 100615985488019) (lf 103916399665309) (lf 1958123) (lf 10469212184)) (node (lf 55528894308389) (lf 6778626117) (lf 1024053) (lf 15301640227)) (node (lf 1532077) (lf 16040730831) (lf 3473689) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 131956697071716) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 132505178595473) (lf 3244331)) (node (lf 7674638256168252850316) (lf 103915996995733) (lf 1044961022799544484) (lf 3506535)) (node (lf 10478020865789331144716) (lf 4362592303) (lf 9298226494919463764140) (lf 10940022812)) (node (lf 30239321546759) (lf 7047094281) (lf 1153060609606910172) (lf 11275165736))) (node (node (lf 1006706695) (lf 11745419407) (lf 188022797295638) (lf 3277117)) (node (lf 29139004465171) (lf 1107989974220161174) (lf 9076843046387410583718) (lf 3449251)) (node (lf 105014166282391) (lf 864796144299262110) (lf 62129856946225) (lf 98966650126366)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 3162371) (lf 105565330604086))) (node (node (lf 2751537159) (lf 62125695639569) (lf 68725987057693) (lf 3424585)) (node (lf 47830433718291) (lf 68723839311931) (lf 128108608659625) (lf 100065222246416)) (node (lf 1335331) (lf 1153027620231151792) (lf 2056439) (lf 12214255651)) (node (lf 792726454291169416) (lf 15906480269) (lf 3293453) (lf 126456722931776))) (node (node (lf 918828891648401540) (lf 132504104607913) (lf 6376054815) (lf 3539287)) (node (lf 13745439023113) (lf 106115557138589) (lf 68727060930661) (lf 11274616856)) (node (lf 88255274414894044026257412) (lf 15369609413) (lf 16577781943) (lf 876579)) (node (lf 1925295) (lf 13893165199) (lf 3326235) (lf 16913031292))))) (node (node (node (node (node (lf 286727) (lf 1925206) (lf 286727) (lf 286727)) (lf 3288703013) (lf 6510223439) (lf 3522847)) (node (lf 96216999387271) (lf 12282405043) (lf 193520556818512) (lf 3375457)) (node (lf 153933305774088) (lf 103915996946589) (lf 62129722466349) (lf 1597464)) (node (lf 125906229469349) (lf 6912860231) (lf 16980598971) (lf 16912449571))) (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 3288719375) (lf 1728659) (lf 3309873)) (node (lf 1812111379) (lf 846776247694688404) (lf 1612349146718330950) (lf 3244399)) (node (lf 103914386186381) (lf 4228309023) (lf 7449927759) (lf 13087506460)) (node (lf 88858040197222780681601030) (lf 1477237857751433224) (lf 7449862207) (lf 105565196386356))) (node (node (lf 4765048839) (lf 8781505959783715618958) (lf 6376104027) (lf 3473729)) (node (lf 10182836931262867980292) (lf 12819341499) (lf 7047274597) (lf 3359103)) (node (lf 8191210140627843104918) (lf 1441187619047702576) (lf 13577312604388730732592) (lf 10603905054)) (node (lf 26940786647049) (lf 6241755205) (lf 3252619) (lf 125356540198966))) (node (node (lf 1677860873) (lf 132503030849705) (lf 1135028616763637916) (lf 3195211)) (node (lf 47832447000599) (lf 68723839311917) (lf 132506789388457) (lf 9664462864)) (node (lf 1466531) (lf 565315) (lf 2056403) (lf 1597475)) (node (lf 1044931881915941000) (lf 6375989319) (lf 3277077) (lf 704579)))) (node (node (node (node (lf 1204357) (lf 15435874400) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 7583965261) (lf 3326247)) (node (lf 113811198828687) (lf 12282388627) (lf 1876069) (lf 3514795)) (node (lf 102815008792731) (lf 9298023808194401632412) (lf 132507057823949) (lf 15435874328)) (node (lf 125906229436549) (lf 56630687883271) (lf 1711436585126035516) (lf 105564391079976))) (node (node (node (lf 11074084997) (lf 16913358972) (lf 11074084997) (lf 11074084997)) (lf 4228243471) (lf 1728661) (lf 3506485)) (node (lf 10403111059) (lf 170428463505446) (lf 128108608643271) (lf 3375473)) (node (lf 8117414157133615939724) (lf 106115691372719) (lf 132507192058031) (lf 126454307012636)) (node (lf 127005338443943) (lf 1794253) (lf 210014103650366) (lf 12080382004))) (node (node (lf 11208417415) (lf 62126769446959) (lf 16846119067) (lf 3178821)) (node (lf 99516339626117) (lf 16845889723) (lf 7047274537) (lf 3506559)) (node (lf 88521357631633) (lf 106115691421857) (lf 141303419347121) (lf 15771877406)) (node (lf 10920940888539839889416) (lf 15906513101) (lf 3350935) (lf 131953610063926))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 53332690001999) (lf 3342667)) (node (lf 47832446984199) (lf 106115557187765) (lf 893035) (lf 15771762704)) (node (lf 24741763391493) (lf 1728707) (lf 1728691) (lf 1335382)) (node (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 3375385) (lf 15301640259)))) (node (node (node (node (lf 1335431) (lf 16912449632) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 7583965201) (lf 3457321)) (node (lf 97317584773257) (lf 33538661720085) (lf 130307497435301) (lf 3359079)) (node (lf 1286173) (lf 35738356211759) (lf 139104127590573) (lf 16912449560)) (node (lf 1368103) (lf 126457193447558) (lf 141304224653501) (lf 11275075624))) (node (node (lf 11074183301) (lf 12819243183) (lf 120960373522580) (lf 3473719)) (node (lf 1220629) (lf 105015642841255) (lf 9076870068535266394310) (lf 3506545)) (node (lf 10551960982613777399822) (lf 105015642808479) (lf 1080995317913600174) (lf 10603487262)) (node (lf 100617059360903) (lf 1925327) (lf 141304224686273) (lf 15772057652))) (node (node (lf 1122313) (lf 62126769446957) (lf 53332555816989) (lf 3342663)) (node (lf 810733704834072708) (lf 1548349) (lf 7584161833) (lf 10939924496)) (node (lf 88521290514576) (lf 141300197728417) (lf 9445818464107209818288) (lf 11275624488)) (node (lf 128104447402149) (lf 13758931085) (lf 3514795) (lf 12885606464))) (node (node (lf 86321394720901) (lf 132504104607917) (lf 6510338079) (lf 3424599)) (node (lf 100615985488007) (lf 139100906021045) (lf 1925347) (lf 10603446296)) (node (lf 55528088969221) (lf 5167947781) (lf 827445) (lf 15302156388)) (node (lf 1925293) (lf 14027448463) (lf 3490073) (lf 16107044931)))) (node (node (node (node (lf 873787397950718084) (lf 138553766936676) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 132505178579089) (lf 3260715)) (node (lf 7674638256168252850312) (lf 103915996881045) (lf 1062975421309026468) (lf 3539303)) (node (lf 10478164998020038557708) (lf 4362592287) (lf 1957999) (lf 92369446043676)) (node (lf 56628540153895) (lf 1477237857751449668) (lf 1153060609606910140) (lf 15771959336))) (node (node (lf 2617319431) (lf 16040452263) (lf 188022327394326) (lf 3350935)) (node (lf 15944596496389) (lf 1107986125593821334) (lf 9076870068535266164902) (lf 3187075)) (node (lf 87421577519247) (lf 864796144030826654) (lf 62129856716849) (lf 100066161770526)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 3187075) (lf 12214362166))) (node (node (lf 22541666164741) (lf 62126769446929) (lf 12839492372788972978204) (lf 3457353)) (node (lf 30238650343447) (lf 35738221977645) (lf 16175145191) (lf 105562780467216)) (node (lf 303139) (lf 1153027620231151776) (lf 2023651) (lf 12215148598)) (node (lf 1044931881915957412) (lf 1695823) (lf 3211535) (lf 12885778496))) (node (node (lf 918828892453707908) (lf 132503030800529) (lf 14967062734) (lf 3359067)) (node (lf 1261021641035644936) (lf 139101174472885) (lf 62129722662989) (lf 12080021528)) (node (lf 99517413531813) (lf 15369543813) (lf 2105591) (lf 1925155)) (node (lf 1532067) (lf 16040845519) (lf 3391773) (lf 786518))))) (node (node (node (node (node (lf 286739) (lf 16107044950) (lf 286739) (lf 286739)) (lf 4094042157) (lf 7583965263) (lf 3178789)) (node (lf 96217938927759) (lf 12550840499) (lf 193520556802128) (lf 3440993)) (node (lf 50029725442067) (lf 139100905971885) (lf 110016824881924623630434348) (lf 704536)) (node (lf 125905424130181) (lf 6912925767) (lf 16846119099) (lf 16912769148))) (node (node (node (lf 4630814725) (lf 16107044971) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 14698569875) (lf 3375413)) (node (lf 1812127763) (lf 103366241058964) (lf 1612349146718330918) (lf 3285391)) (node (lf 6936696433977169445004) (lf 4228243487) (lf 7449927727) (lf 10469687324)) (node (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 25636487262) (lf 12080144436))) (node (node (lf 10134560903) (lf 1450033) (lf 6241869851) (lf 3506497)) (node (lf 99516339626131) (lf 12685107379) (lf 57731273498665) (lf 3383707)) (node (lf 8191210140627843104910) (lf 175926223028272) (lf 141303419363565) (lf 10603986974)) (node (lf 10920688686960707141640) (lf 7315497029) (lf 3260675) (lf 126456051843126))) (node (node (lf 2751602697) (lf 106114751783057) (lf 1826911) (lf 3244363)) (node (lf 47832446984211) (lf 68723839311901) (lf 15638241449) (lf 125353990062096)) (node (lf 1859747) (lf 581699) (lf 2056371) (lf 1335363)) (node (lf 385069) (lf 7449731143) (lf 3326229) (lf 1597526)))) (node (node (node (node (lf 1335429) (lf 876640) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 62128917192781) (lf 3375401)) (node (lf 44533509398543) (lf 12550824083) (lf 59930162274341) (lf 3539297)) (node (lf 120407194837147) (lf 1564735) (lf 132507057823917) (lf 876568)) (node (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 141304224768189) (lf 11274838056))) (node (node (node (lf 13221568645) (lf 138554572243056) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 1810629) (lf 3522869)) (node (lf 12013723795) (lf 170428463505430) (lf 128108608413863) (lf 3441009)) (node (lf 8117414155484147122316) (lf 106115691372703) (lf 132507191861423) (lf 15771861020)) (node (lf 100616656707719) (lf 1925325) (lf 210014103650366) (lf 125356405981236))) (node (node (lf 13355901063) (lf 35737416605737) (lf 9224371956933029675162) (lf 3227973)) (node (lf 10537312389) (lf 12550824091) (lf 7584161893) (lf 3539327)) (node (lf 106113677910173) (lf 141300197744817) (lf 9445818464107210014928) (lf 131951999451166)) (node (lf 10920940892388331929608) (lf 14027432077) (lf 3416479) (lf 138550679928886))) (node (node (lf 79174032212100) (lf 97318390276241) (lf 6510338135) (lf 3359055)) (node (lf 84022336846697872777953286) (lf 106115557187741) (lf 909419) (lf 131951059927056)) (node (lf 55528357437477) (lf 1859779) (lf 1126035161941164210) (lf 786467)) (node (lf 1433773) (lf 14027448519) (lf 3408153) (lf 15302418532)))) (node (node (node (node (lf 1597575) (lf 126459138850916) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 62128917192721) (lf 3506473)) (node (lf 6493974569610265067656) (lf 1387141674136010772) (lf 1062977070778040516) (lf 3424615)) (node (lf 51131384569883) (lf 35738356211743) (lf 8855504637150434525356) (lf 86871887822876)) (node (lf 30239724216359) (lf 7047094343) (lf 141304224522429) (lf 125355600674856))) (node (node (lf 13221798021) (lf 16040468655) (lf 52232641372183) (lf 3506487)) (node (lf 15944596496403) (lf 855784546461073558) (lf 9076870068535266394278) (lf 3539313)) (node (lf 10551960982613777367054) (lf 864796144299327662) (lf 1076488969238724782) (lf 10940039198)) (node (lf 127005875364007) (lf 1794243) (lf 17248952513) (lf 131953475846196))) (node (node (lf 22541666164743) (lf 35737416572945) (lf 68725987057741) (lf 3375433)) (node (lf 1237015) (lf 35738222026805) (lf 132506789404901) (lf 92368640737296)) (node (lf 105563922088092) (lf 141300197630113) (lf 9445818464106941382832) (lf 12080021539)) (node (lf 128104984289447) (lf 15906611405) (lf 3547567) (lf 12885688384))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 6376087639) (lf 3473751)) (node (lf 86871553228934) (lf 139100906021021) (lf 2056427) (lf 286744)) (node (lf 55528894341157) (lf 6778560517) (lf 2023655) (lf 15435874339)) (node (lf 1433763) (lf 14966972615) (lf 3522841) (lf 16107724912)))) (node (node (node (node (lf 1089541) (lf 15435915366) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 131955422773452) (lf 3309867)) (node (lf 7674638256168252833928) (lf 103366241173668) (lf 1062977070777794724) (lf 3309933)) (node (lf 88521223397525) (lf 4228341815) (lf 7584211047) (lf 98966515908636)) (node (lf 56627600613383) (lf 1477224662940811272) (lf 1153060609606779068) (lf 131952670539816))) (node (node (lf 2617368583) (lf 12819226767) (lf 1540282755446259734) (lf 3375425)) (node (lf 29139004497941) (lf 1107989974220062870) (lf 9076870067985174806694) (lf 3219847)) (node (lf 105014032031895) (lf 1581121) (lf 13577312605488510992464) (lf 105563719991326)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 3195139) (lf 13087719478))) (node (node (lf 1677795333) (lf 91882494649641645491191824) (lf 16980353243) (lf 3490121)) (node (lf 47830836387863) (lf 35738221977629) (lf 132506789404841) (lf 9664225296)) (node (lf 319523) (lf 9445602264933595480224) (lf 2023635) (lf 12885426211)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 3293455) (lf 15772155968))) (node (node (lf 9961593105863934074886) (lf 132504104607889) (lf 1585320401457348688) (lf 3178845)) (node (lf 153933305790484) (lf 106115557073053) (lf 62129722662957) (lf 12214255640)) (node (lf 95119098552453) (lf 1026932878448541828) (lf 2105577) (lf 1925283)) (node (lf 1925307) (lf 16040714383) (lf 3522845) (lf 15301640278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xafa418c3870871 0x1a1a15bc2b70ac2 0x20ce2f882bf8d76 0xa1415d48358902) (w 0x3340c182a6906f 0x20ee19285aa9073 0x10fa348c6c30d21 0x40c2f685d90ce6)) (q (w 0x1ea41fc471107b 0x11c421f484187aa 0x211636386729087 0x1a6425448478cae) (w 0x10fc2e9c6770ba6 0xe1c266819d1093 0x213636386309097 0x2146157884f8bda))) (q (q (w 0x11d441d485381fe 0x1b0636186c090ab 0x215e1ea83d1025d 0x216602b805d0011) (w 0x216e19181970559 0x181c30d817903da 0x16ec2e185bd0b8a 0x15ac25b41798012)) (q (w 0x39407f485d8ac2 0x218628f85a890bf 0x10ec431c8450bd9 0x16aa433c10310cb) (w 0x21a633a85d10d92 0x1b12435c0eb055d 0x21a421d486d8d8e 0x21c6075847b10df)))) (q (q (q (w 0x21ce146828b0221 0x16b2421c0df1085 0x1f5a43ac5d90d8a 0x21e640a88778b66) (w 0x80243dc55b0b35 0x17f2195c32b0662 0x21d431f43318d86 0x1b1c34243418682)) (q (w 0x121443ec6c50bfb 0x176436285aa90ff 0x1212441c63f1103 0x1acc33b48858d0a) (w 0x1b242d748878d32 0x19ca2d7c6970ba2 0x222621c85fd8bfa 0x1a2a43ac8750d09))) (q (q (w 0x2236323888b8d1a 0x22461a2888f890a 0x16aa449c5d50d99 0x223c1a4489590fe) (w 0x61440c8200912f 0x16aa44cc16102fa 0x1b1c31f489b8632 0x176431f8346913b)) (q (w 0x17a4077489f8d8a 0x17a6426863e81df 0x802450c347055a 0x11bc24148a382fa) (w 0x22962b082a08907 0xab2453c26d0401 0xd1a454c22d0452 0x18c415648ab8632))))) (q (q (q (q (w 0x22be36386ac915b 0x1212458c50b0b45 0x1a0c33548b39112 0x22d60f683a70c3e) (w 0x32c45bc2890541 0x22ee065801c9173 0x167a45ec3e90871 0x173431048bf85fa)) (q (w 0xc242cf462183da 0x230e2c282009183 0xd1a462c46f0909 0x147c2d6488f911e) (w 0x23261068200918f 0x226a465c6c30c51 0x12f2345c68b1126 0xa82449c1b10af6))) (q (q (w 0xada466c0d10612 0x227436248cf8352 0x234e44f85ac91a3 0x23560b0816303c1) (w 0x1a5246bc4f90b45 0x187c0f648d98d8e 0x1b1645786c48c3f 0x792457c1b303c5)) (q (w 0x218246dc26d02fa 0x19cc21d48dd913e 0x238634288df8bb2 0x1d0c00e48e3890a) (w 0x11bc47147378e6e 0x17a62f483428e87 0xd0a45dc0d31175 0x16cc3ea48e58632)))) (q (q (q (w 0xba617482df1012 0x1c2a473c51b0aa5 0x15cc38a48e98ae2 0x22b62ec88ac91d7) (w 0xab2476c3191141 0x176431888ef8632 0x23ce31f834291e3 0x23d611c823306b1)) (q (w 0x23de18c85e90559 0x184631486c30c21 0x23e630986bb0c85 0xfdc225c44b08f9) (w 0x19ea47dc1490282 0x23f631c84410bae 0x10e247fc5870add 0x240e339890188de))) (q (q (w 0x15d438549058bb2 0x5a43148296920f 0x19e421c45cf8b9e 0x11bc15686370baa) (w 0x1aec33a49098632 0x10e4486c6c91217 0x244618e8346921f 0x1a1c489c6bb0cb5)) (q (w 0x121448bc3a3122b 0x18ca48dc0671233 0xab4319c6c90d76 0x19c368491d8b56) (w 0x11bc1c088b2923f 0x248e20888849243 0x1462490c4111241 0x249624b849b042e)))))) (q (q (q (q (q (w 0xa9a490c9210e0d 0x126424d85950866 0xc1c1004927830a 0x24ae35d86129253) (w 0x114421a492d8d5e 0x24a617a8928925f 0x114c24049318542 0x1a8c2e08665074e)) (q (w 0x16ac2d3831b0a52 0x1c0c38786870d92 0x19d421c45c188de 0x102c2e086a38ba2) (w 0x52c0a688729267 0x11fa49ac2bb0292 0x11bc34385c108ae 0x1c5423783810d46))) (q (q (w 0xe4c1ee83811266 0x1c1c237805106d6 0x16dc2d887010e2a 0x160425089210e26) (w 0xa8a2e0c4af0aee 0xdf449246a39146 0x248614282a29147 0x195a492c06d03c9)) (q (w 0xa1c1004933915a 0x24e616a82a0926f 0x80249dc5a50909 0x16aa17bc2f70616) (w 0x11d444a493d90fa 0xb2c19b4895863a 0x172a49fc1490286 0x84c10045cb8b9a)))) (q (q (q (w 0x20dc15182a10666 0x31c00e45cd850a 0x1b34445847e9283 0x126a4a1c85508ea) (w 0xdc424b418b8316 0x19e63468678928b 0x31c45b49478c6e 0x252618785aa916f)) (q (w 0x5cc0e4494b8576 0x253e1458200929b 0x12bc4a8c5770b01 0x11d4192891c92a7) (w 0x255e208848492ab 0x2566240888d0685 0x121a444c8890901 0x210c403495b8822))) (q (q (w 0x17f4240495d8e9e 0x2462421c84312bf 0x2586208806909aa 0x251c15849638702) (w 0x2596072843f128f 0x25924b1c46f12c5 0x24243f0496788de 0x104445949698f9a)) (q (w 0x20fe06f883e92d7 0x25b63c4873b00d2 0x185c4b7c68d0cbd 0x10440e783a312e3) (w 0x1eea4b9c25909aa 0x175c2fb497592ca 0xcaa4bbc1050bef 0x53c1b1836105fe))))) (q (q (q (q (w 0x25ee06b810292f3 0x224bec4170909 0xd6a4bfc5c50b86 0x153a4c0c2390466) (w 0x20d408244218842 0x155c1e6851a8a9f 0x1a44b948358aa2 0x261626983a09307)) (q (w 0x5124c3c4030aad 0x18c0814145821a 0x11bc23a87449313 0x261603489849317) (w 0x24e24c6c6210d55 0x253c15d498f816a 0xa7a4c8c163036e 0xafc3094993850a))) (q (q (w 0x184e14287b4857f 0x18e230cc5d70c31 0xa2400e46398bae 0x20e61508839132b) (w 0xe8a4cbc1ad0401 0x1a44ccc41109aa 0x175e2eb862e9337 0x121a317c1891325)) (q (w 0x10441ce499d922a 0x186e30d81ec933f 0x206a4d0c0690741 0x26641d089a389a6) (w 0x199c1d349a580d2 0x26a61768200934f 0x26ae18282f30401 0x60c4ca48399072)))) (q (q (q (w 0x1a8a4cac2a70542 0x1a8e27b85670592 0x26b620880690f3d 0x1a24358c6b30d61) (w 0x113e087844e935f 0x18a631486c30bdd 0x1c2361c0350541 0x84c15049b1805a)) (q (w 0x26d62d885809367 0x19724dbc5b30b01 0x26e62f9865d8d66 0x26ee18c82471141) (w 0x1a124dec9b90209 0x23da4dfc48511e2 0x190c1a349c185aa 0x1a403286d69387))) (q (q (w 0x1a44de8998938b 0x4144198486938f 0x272e28a84989393 0x5e24e6c0dd0565) (w 0x213c081417982e2 0x16ec00449cf8566 0xc944e645bb8b7a 0x5e60b981788b7b)) (q (w 0x3944a3c9470879 0xa8401a8940939b 0x250614289ab1326 0x17cc30ac6b30c29) (w 0x274e1c0890093a3 0x1a124b3c9670f9d 0x11c442149d5920a 0x58c0db89409087))))))) (q (q (q (q (q (q (w 0x58c41c81ba9283 0x275e12b88ec9073 0x23d40a789550e89 0x26437189d70faa) (w 0xa9c144801d0062 0x8ec0ca81630542 0x38408148f58466 0x170c42c800913af)) (q (w 0x39415845c58b8a 0x5cc24d87d890b3 0x1aec2f849d982d2 0x3fc4edc6430be3) (w 0x25ea4efc34713bb 0xc5c15949e180aa 0x2796237888893c7 0x25d24f3c0df0e79))) (q (q (w 0x26324bac7d508de 0x16ac11785290626 0x17c082498d8b4e 0x19ca4f5c0c113d3) (w 0x27b61a4889d913a 0x38418f825102f1 0xab40e781cd01b2 0x175431886170562)) (q (w 0x266432b865f0bb2 0x1f043d5806909aa 0x1f943b588030f26 0x175608c848082f3) (w 0x53449f89e10139 0x176439386e30bda 0x18c4174824704ba 0xab447b88ed035a)))) (q (q (q (w 0xfec1f7831902f2 0x1eac3e088070e8a 0xe041b587d50726 0x11bc2338051032a) (w 0x5e62d885b308ea 0x1f5440389830f25 0x11bc0bc81b105d3 0x16c42d981950702)) (q (w 0x24fe1c0896a82f3 0x27be48088630205 0x804199899101ae 0x4c24f8c1b702c6) (w 0x1bbc17b8077029a 0x2fc20984510e62 0x4142428481016a 0x27c448285ed0d0a))) (q (q (w 0x1edc034883f0e9e 0xed4174893f0f3e 0x15dc1c0836b0726 0x16cc028819502c6) (w 0x17044a981790b62 0x201249fc1b70362 0x27c63e587df1212 0x1f1229ec53d0909)) (q (w 0x15d43ec49f38aea 0x1f044b587cc93eb 0x1044403496b8702 0xe044b58909137e) (w 0xe040bc893f12ea 0x16c42d985c1032a 0x24a44ca417992a6 0xe4a49fc163035a))))) (q (q (q (q (w 0x258c4b4496b86d6 0x25a60ca8381036e 0x58c0dd82851261 0xe0417489691263) (w 0x22ec2d885b3032a 0x5e41b5816300a2 0x25a60e085c112a6 0x25a43ef89831051)) (q (w 0x16cc2e081950702 0x22ca4b4c9530b62 0x104417488b388de 0xba60ca83810f3e) (w 0xba40d889f1127d 0x16c40bc88bb12d2 0xe041b589530b66 0x1704028819502c6))) (q (q (w 0x10d4017801c82f3 0xa8c0f2856d0512 0x22ec4ca817d041e 0x60c212801c85d3) (w 0x24dc45d82a30ade 0xed441c846505d2 0x1a8c1c983a90766 0x15dc0d881ad132a)) (q (w 0x14445d84b1095e 0x2792174c36b02c6 0x6ec4a0871d08b6 0x1440b1838106d6) (w 0x15c43cb46a38f3a 0x15bc212801d031a 0x22ec151858906d6 0x20e63ce87a106d6)))) (q (q (q (w 0x1ce43c683550291 0x174436488551136 0x3e4237843f0cea 0xecc1c088390512) (w 0xdac1c983f707f6 0x3e63c9878b01ca 0x257a2e8c6850901 0x11bc21a843f08a2)) (q (w 0x15b4144801d006e 0x39407c82a1054e 0x7e411c81b70f16 0x15dc1c087930d46) (w 0x14445d85c10962 0x1e844a9836b02c6 0x126a07cc17905d2 0x258c3a2467586fa))) (q (q (w 0x1764339895d12aa 0x1a8e1c089a50cae 0x20e64048963105d 0x51c21a83710d45) (w 0xbec1aa84650222 0x19d428d85530b72 0xa8c2b68289003a 0xfbc1d983a91176)) (q (w 0x16041b5839307ee 0x21a4192874e8d47 0xe0423789631202 0x104422d8942926f) (w 0x24dc40387270e8a 0xd5408881471072 0x146c2a985b905f6 0x15bc212801d031a)))))) (q (q (q (q (q (w 0xfdc1f783b30752 0xa642c0836b0726 0x8ec11c82330d46 0x3e40f781f903f6) (w 0x12cc25885c102f2 0x58c0ca8051095e 0x7e40bc85890aee 0x7ec1b583930766)) (q (w 0x258c3e0411180a2 0x23ec090814a828f 0x20fc39e883d01ae 0x1f342db830d08de) (w 0x1f044a98069028e 0xdac1c983f70222 0x5e42e080510702 0x8ec0fc81ef01f2))) (q (q (w 0x239a088c1b70472 0xa2400e85b9031a 0x15dc2c082a1054e 0x58c45d84b3095e) (w 0x44411981ef02f2 0xdac1c983ef0752 0x1d3a090c05103f6 0x51e1c0884312c6)) (q (w 0x53c0a388f50f81 0xdc21a845108ca 0x15b414489b1003a 0x260415082a70b6e) (w 0xecc1f7812106b2 0x6dc08883930752 0x22ec2e082390466 0xba41b5816300a2)))) (q (q (q (w 0x40a088c0f902f2 0x1a4090c34913b6 0x1a408141478faa 0x1764351c5ed06ab) (w 0x154c12381471206 0x35c00e818d0a36 0x15bc41b85b9084a 0x80417682c9058a)) (q (w 0xe4c1d483b507de 0x1604150821305aa 0x4440dd82851242 0xdac45d82e901f2) (w 0x1440b185770702 0x170425884b3095e 0x11bc24040f982f2 0x51e22d85d08223))) (q (q (w 0x732174c0c10209 0xac22e8c17309a6 0x1f3a41cc5d90c62 0x259c40448438ae6) (w 0x239e085812a9177 0x6541c085731175 0x26a45dc1790b82 0x17f424248f580ee)) (q (w 0x11bc481c43f0bfb 0x24fe4dc8102926f 0x20244a0c46f12c1 0x1f8c3d085b7105e) (w 0x5e42e083810ae6 0x20724a1c8bb0362 0x246c21a84d306fa 0x74091811f0826))))) (q (q (q (q (w 0x15b414688730de2 0xaec47d814b126a 0x207208fc38106d6 0x176430785d10316) (w 0x10ac480801d0ce6 0x1624100856f084a 0xdac08f82b50666 0x1440ca81630702)) (q (w 0x35c404846f105a 0x20fc2378751107a 0xecc1fd83f700d2 0x12c425785770702) (w 0x6c43d085c1036e 0xe4c0bc88091176 0x47e2b9805106d6 0x48e18e84750b55))) (q (q (w 0x15ba0c5c46f0f25 0x279215ac425051a 0x42c059439388a6 0x109414680b38192) (w 0x170c004801f003a 0x1c7c1d386670d72 0xe4c4f2845b08ae 0x20f406b80db01c6)) (q (w 0x1a4484846f0f46 0x1e9c3d9878912da 0x47c3d587b90eae 0xdac1c08163032a) (w 0x3e40bc85c100a2 0x25043db411f87ba 0x1eac3d287890b6e 0x17041c0811f1286)))) (q (q (q (w 0x104449b411f81f2 0x1e8c07285b70f6e 0x24243d241798f56 0x22ec3d587a302f2) (w 0xe040ca811f0362 0x15dc2c080f90b82 0x25dc34740f9895e 0x25aa0bcc0b5023f)) (q (w 0x44207cc05101f2 0x1b1c30741118d0a 0x155a257c63107ef 0xc9443844b18b62) (w 0xb44167856e8b83 0x170e12b8348859f 0xc322ecc2f91351 0xf4c24c46318426))) (q (q (w 0x19ce49681ce8ccf 0xd22438c9dd0691 0xc742d5487385ce 0x274408248bb88f6) (w 0x1a426a81cf1237 0x24de03481ce926b 0x5407b494189aa 0x11ec21f49438032)) (q (w 0x99c2ec4953870e 0xa7a4aac36106ba 0x8442ce8567041a 0x258643180fc92bb) (w 0x258e2f680b501f9 0x169a4b3c0870139 0x1b142a149698a3e 0x1aec364496d8b4e)))))))) (q (q (q (q (q (q (q (w 0x7bc0f9833a92eb 0x136424484ba92ef 0x2c07b49838aee 0xb141864995801a) (w 0xa143618992934b 0xbf441685d88d87 0x26fe346869a9353 0xbbe17782ff0401)) (q (w 0xa7a17fc9bf0cbd 0x197e0f982870322 0x26e61d189b901f9 0x26fe02780510579) (w 0x22d24eec3f90a69 0x12da4f8c5250a4e 0x1aec35749f78912 0x27ee34b854113f3))) (q (q (w 0x129a4fec6ad0a85 0x27ee28f84fb13f6 0x129241dc47b1075 0x147c2a049ff8a3e) (w 0x280e2d784a69403 0xcaa4bac9750d2d 0x28161ae836304ea 0x1a5234cc6b30d31)) (q (w 0x35c15e43f787ee 0xb143184695832a 0x196a318c2a30542 0xe942a2865b93f2) (w 0xd824fcc067082a 0xbe42ec832b0466 0xd8c139832a940f 0x21c1224a0986ba)))) (q (q (q (w 0x281c19582671417 0xbe650482f90bb2 0x802503c5670541 0xd8c194832d04ea) (w 0x6dc15c4a0d86ba 0x28461948200941f 0x10ea509c10d05a5 0xb41534a15921a)) (q (w 0x142c2ce4a178056 0x286e1c388069433 0x20ea464c2351191 0x12ea41dc47b142a) (w 0xa1c4644a1d8096 0x287e1b182a1054e 0xa8a510c56b053d 0x172c0044a238ad6))) (q (q (w 0x289613485d88b97 0x1762513c1b90579 0x28a61b18361065a 0x272515c0870291) (w 0xb1419d4a2d8106 0x28c60fc830c945f 0xae2519c18d0545 0x8e415e4a35847a)) (q (w 0xd0251bc285106e 0x196c1d143418a3e 0x28e620a851f0a86 0x20da51dc57b141d) (w 0x28dc5174a3d8af6 0x26cc1514a2f906e 0x11ec18e83409367 0x19263258648947f))))) (q (q (q (q (w 0xae2520c6cf068a 0x8ec0a44a43861e 0x12a2522c335056e 0x285445d4a47870e) (w 0x17345174a4988f6 0x292e14282a1146e 0x2936368825b0e25 0xae2527c0ab0add)) (q (w 0x16bc2554a51809a 0x1a5a2d7c3870a3e 0xbc410046978d76 0x122425a46bb8602) (w 0x295619782b694a7 0x227a302c64b0c09 0x283244fc8bb063a 0x1672512ca29144a))) (q (q (w 0xa8450f856709e2 0x64250fc2fd06ba 0x2102514c031042a 0x58451440338066) (w 0xa460b282909083 0x14da2c4c4f70b11 0x13cc299453789e6 0x122e1b7848a8a67)) (q (w 0x6ea1bfc36906fd 0x58c0df41bb82c6 0x6f60b181bc837f 0x14d21cac36b0729) (w 0x13c428b453589e6 0x146627885188a2f 0x64228dc4f10a35 0x5840c7419182c2)))) (q (q (q (w 0x64e0b08192831f 0x1602514c579106d 0x5844644a578af2 0x277627989dc9193) (w 0x141a284c4ed0a11 0x57c0d2450789da 0x69e0af81a6834b 0xe3a1bcc36506f1)) (q (w 0x13bc294438f86ce 0x5ee0ae817a8a53 0x254a52cc4c5148d 0x3ac4f1495381be) (w 0x2576183895c93c7 0x197a4c8c57b1321 0x544504465f83fa 0x27ee26189fa9413))) (q (q (w 0x27e245ec4791179 0x13242d749f984b6 0x27c627789f08b5f 0x173217cc15105f1) (w 0x132451c45cd946e 0x17262e480089473 0x222dfc5bf0011 0x18740f640098b8e)) (q (w 0x8c6311823083db 0xe9a2e3c663074d 0x19a41d3461d8cca 0x198e33583a68c47) (w 0xfb21d3c66d074d 0x19f422443ed8cde 0x180636386008893 0x11221f6c6c707d9)))))) (q (q (q (q (q (w 0x1acc11844498d8e 0x17d634685f48463 0x17fa301c68d0c05 0x192c2f145ff8c96) (w 0x171e35e85c68bc7 0x18722dfc6bf0b7d 0x1ae4327461d8d7e 0x193e35c86528c97)) (q (w 0x7b2004c6a70011 0x1a9c31141ed8d4e 0x176e34185da8c47 0x17222efc6830bbd) (w 0x1a0c33145c98d06 0x178631e85e08ca7 0x18322fdc63d0bf5 0x18f42f3460d8c7a))) (q (q (w 0xec61d8801c8bcf 0x721b6c36d0039 0x1d9400e436986d2 0xdae1b5801c8c7b) (w 0x721b7c36f0039 0xedc00e43ab8756 0x198e3c8801c876f 0x72332c7ef0039)) (q (w 0x1fec00e46698fa6 0x19b63fb801c8cd7 0x72337c7e70039 0x1fcc00e467d8f7e) (w 0x1a36382801c8d07 0x72353c7eb0039 0x1b8400e46b38f52 0x76392801c8d73)))) (q (q (q (w 0xeea00dc01b0775 0x441dd46bd8ed2 0x5e00b83ba8023 0x122a1ddc77f0d79) (w 0x56c31e448b82ce 0xdbe0b3836e8c7b 0x1992331c7550cc5 0x1d8433446658eea)) (q (w 0x19ae3c3866a8cd3 0x19ba336c7830cd9 0x1d7433e466f8eda 0x1a0e3bc86828cfb) (w 0x1a9a346c6f90d19 0x1d6435946a78ee2 0x1ae636a86b88d67 0xada00ec71b0039))) (q (q (w 0x13544fc46bd9322 0x1b1e18b886a8d7f 0x6c436ac57b0975 0x1c1631c82ae8dc3) (w 0x8642cf471b8d9e 0x8d414147258a2e 0x1d96192886a8507 0x6143b4c2890545)) (q (w 0x1e461c387b08eff 0x166a3d4c1830545 0x24b42a247258e4a 0x96c031841703a2) (w 0x1f4e23185a28f7f 0xd7413382731421 0xcb41b047e786c6 0x1fbe22884808fd7))))) (q (q (q (q (w 0xa1c3f9c035053d 0x8d4100865f8cbe 0x287c1b1835d12ba 0x1fee20883a48fef) (w 0x145a496c99d0749 0xa7c1eb895d842e 0x156c2b0859d0b3e 0x167c10888c29323)) (q (w 0x14742a048c38b46 0xbf43fb499d89f2 0xd410b81908fef 0x167c2b3829f0542) (w 0x197c15049f98b46 0x99c100465f850e 0x3644bf427384e6 0x287e0ce84a69423))) (q (q (w 0x11ac2d54a5b8a3e 0x102420783a694bb 0x297e27e853e8813 0x73a530c0bd0209) (w 0x150a155c1030556 0x9641a4493b9276 0x13b4277854094c7 0x57c0ae81c88a83)) (q (w 0x29962fb86b68393 0xaae30c85f70555 0x299e3a481510dcd 0x24ee34786b71275) (w 0x10c07880090bd5 0x1b6c0a9872081e3 0x194c34f85088bd7 0x29ae07085ca94d3)))) (q (q (q (w 0x29b602e80570b95 0xaba537c87d0901 0x66c2e58a7181b2 0x29b40e881cf02ea) (w 0xcbc15d4a6d94e2 0x29d6235848094e7 0x145a46bc45111ad 0x16142cf43d787ae)) (q (w 0xbac0f6863a94ef 0x2600485e483db 0x29c401180c501c2 0xaac082810303a2) (w 0xbae30c85f70c72 0x3c22f2c45514e9 0x40c0e780b7017a 0x3c630c85f7020a))) (q (q (w 0x18ee06c80b701fd 0x16b253ac19d0951 0x29b253cc32508ea 0x1722536c6390c32) (w 0x6c3344a7b816e 0x151253ec011002e 0x10441d281d1091e 0xc842d54a7f80d2)) (q (w 0x28460708a108643 0x2a0606e8325055d 0x18ec08180bd14d5 0x89c2d4463b820a) (w 0x89c2d64a6b8446 0x171c3384a838446 0x2a1614282a08ce3 0x24a2505c3351415))))))) (q (q (q (q (q (q (w 0x2a1e0b184f3047a 0x2a260af815d0399 0x1292004c0090189 0x4121f2c3e507d6) (w 0x172a1f5c00900d2 0x5d408281030146 0xbf454241c5838a 0x2a3603481cc9517)) (q (w 0x264a547c405134d 0x2dc22e4a9185fa 0x269c311897f0d02 0x2a5627785a69527) (w 0xe8a54bc3130b55 0xf842d34a9980d2 0xd0a54dc473090a 0x28c0044a9d8626))) (q (q (w 0x2a8601b8368953f 0x275a551c5130321 0x8c0e649d780ae 0x6c00b8664954b) (w 0x1740e84aa78022 0x10c54f4aa982ea 0x7240e78103020a 0x2ab6069866a9557)) (q (w 0x2abe08289d103a1 0x26a617e87871351 0x2a82089c14f0225 0x2aa45554aa182c2) (w 0x29f63ef8a7c9557 0x2a72558c65f0401 0x93c30f4a9d85b6 0x6dc25b4ab38492)))) (q (q (q (w 0x5c3374ab58a5a 0x2ade402801b0022 0xe9255cc32d06b5 0x73a48ac485122a) (w 0xc5455dc34711f2 0x19241a14abd832e 0x245e48b8486957f 0xc4c18d82e30c3d)) (q (w 0xd0a560c3470692 0x6540e648839106 0x73c0218a929587 0x24ac08181051552) (w 0x117456086430be2 0x134c2e386530cfe 0x2a5c45a45c780d2 0x2a5e4948ab08cff))) (q (q (w 0x2aa62f886430685 0x17dc4d38a710b89 0x1a3c1bb83730c72 0x1a42698487125a) (w 0x2ac6436889a8b8b 0xaba560c9db0209 0x2b1e31f8ac5909a 0x19741d24ac9868e)) (q (w 0xddc1d04acb8be6 0xbec0688a84959b 0x193c4eb838e959f 0x269c2fb88d9143e) (w 0xdcc34786850b4a 0x245c49684870b8a 0x11ac239806909a6 0x17160ce81cc8b4b))))) (q (q (q (q (w 0x169a50fc8510205 0x8f41004ad18a3a 0x158c2c284bb096a 0x2b4e2d1859f0a26) (w 0x16f456ac63310a9 0x2b662c2859c95af 0x29c2537ca6f0b55 0x1b0c0c8484f909e)) (q (w 0x14b425e4adb9326 0x2b7e4e881cc95bb 0x24a4570c5130b39 0xdc41d04ae38402) (w 0x28bc4bb8ada95cb 0x15c43e74a2f9452 0x2ba618c82ae95cf 0x11ac3294aeb909a))) (q (q (w 0x7140e64aed88e6 0x17dc30c8a6d13ae 0x29b61248abc838b 0x2af6239846b134d) (w 0xddc1b98a11123a 0xe92577c319139e 0xc64269840b1266 0x82c47b493395de)) (q (w 0x5d434984910a0e 0xe9c34f8a11038a 0x11ac4998aed157a 0xc644e784d308e6) (w 0x71618c891d15de 0x28444bf884f0205 0x4142ea83ea8417 0x17dc445834314e2)))) (q (q (q (w 0x1b3c36686490c72 0xf9c202891887d7 0xfac52e85ad134e 0xddc1b9820b157a) (w 0x16a2105c31909a6 0x261432b83eb90da 0x1aa43278529071e 0x11cc18c8aed157a)) (q (w 0x1a440e184908a0f 0xf24330865905d6 0x102c2d283a508b2 0x6742698a6d0a0e) (w 0x70e0e2819b0416 0x222c45a85e503d9 0x16b410086cd0586 0x155c289851d0a5a))) (q (q (w 0xd1c10382470ab2 0x22b430741ed8686 0xb0e56f8102840f 0x712175c8f10c1d) (w 0x223424044918ae2 0x169626a89a28a0f 0xaf22eac9d10205 0x190c0ca85f112f6)) (q (w 0x29fa32cc3471576 0x191449589130d62 0xaac1a346918c86 0xd0c08b84808557) (w 0x180432186870266 0xaaa300c5ed0be2 0x964242868f0c92 0x255412085d88557)))))) (q (q (q (q (q (w 0xbe60a88a0905f2 0x802349c45b0901 0xa7a13ac27504d2 0xd6a34fc16502c2) (w 0x54c1b146a984ea 0x22b64198484909f 0x34c00e48f1820a 0xbec15348f781a2)) (q (w 0x1a1418788809267 0x25562b887509103 0x1f8a4c2c6391501 0x23da4d1c7d90ae2) (w 0x15c433548f78196 0x12d411e81ba93a3 0x15c441641bb8976 0x270e2f889c294ff))) (q (q (w 0x2b22245c4f50915 0x11d44694abb8632 0x1fcc1504ac9863a 0x1a7431c88ee8fe7) (w 0x20ba52dc19d14b6 0x17dc34e4adf8ae2 0x21f643e85a695df 0x21c04d4af18902)) (q (w 0xcd45074af384d6 0x3444d582a0941f 0x2bde2b887fe95eb 0x19fc240824f0b8d) (w 0x191c436888b14ba 0x101420581ed0c7e 0x200410589150806 0x70c0e2819d0336)))) (q (q (q (w 0x1f943b5876d100a 0x29b440485391006 0xc643ff84d300d2 0x20242d88a570f82) (w 0x70e3ea829315ee 0xc7406b86010205 0x7043a28a2f08ea 0x7162bc87d500d2)) (q (w 0x17cc15c86151585 0x5a454b8103066a 0x173449089b301ae 0x7b614285790382) (w 0x27e407a8a371251 0x32c06984310cde 0x233439381c503da 0xa1457b88090b62))) (q (q (w 0x20140e087c10af2 0x1ffc26980690eda 0x7140ce8490838b 0x14e40e184dd1002) (w 0x1a440187e50ed6 0x2aaa0e1c7d50ffe 0x24ec2fb861901e2 0x1a441a38319063a)) (q (w 0x70c403841104b2 0x1dac149806909a6 0x3c63ea87ff0fca 0x70e3ff85711011) (w 0x29ba0e2c083012d 0x3743a241ed88ea 0x124632f86a88417 0xa7a2e3c4311515))))) (q (q (q (q (w 0x15842ce87f31546 0x12bc0e646018ab6 0xa9c0b482ad095f 0x20040348431033a) (w 0x18042c084c109ba 0x124418785c70f82 0x2bdc40482fd13f2 0x1db440281c10b6e)) (q (w 0x10c44fc449181e2 0x16cc17e8a8b0b8f 0x3c40e08af71012 0x1aa61f985348d23) (w 0xf744eb8655071d 0x1c9c55b85f70c76 0x118422f89170d1e 0x10444ad84a108c6))) (q (q (w 0x1dac0e084eb00d2 0x1ffc40384d10fca 0x26444fc858108a2 0x2bdc40485b305fa) (w 0x3c424886910f82 0xc5c15740f18382 0xf4c1bf43dd81ba 0xe7402c838e8923)) (q (w 0xf94242438f874a 0x37418b813687cb 0x28440d182b089a3 0x18ee30f861b0b92) (w 0xf861f083df0949 0x1b433443e587ca 0xd941ce465580d6 0xa404d469186ce)))) (q (q (q (w 0x94c1a447f3813a 0x23360d482b884a7 0x1ce2536c2cd0b11 0x104c2424a9788e2) (w 0x274014807c9547 0x7e419e4aab8136 0x142c2cd43398672 0x1aec13a87ea867b)) (q (w 0x14fa3f5ca0d05e2 0x15ec5134a0d8d62 0x28e61c38a38944f 0x120250ec0491439) (w 0x16d43f54af791c2 0x2be620b85448fd7 0x2bee18e8475118d 0x2bf62a189af090d))) (q (q (w 0x642300c6011321 0x2bda249c0370926 0x26cc0c84aff8316 0x62424c4b018546) (w 0x1a1423f4b038a1e 0x15dc26e8580960b 0x12d407c84b6960f 0x2c2e23884849613)) (q (w 0x12624f2c38713c9 0x179c1d34b0d8912 0x2c3e27185808bcf 0x2c4626c8489092d) (w 0x90451a4b1389f2 0x3cc07a8662946b 0x34c0658662962b 0x2c660dc8982962f))))))))) (q (q (q (q (q (q (q (q (w 0xa142bc8a511451 0x2c6e2d88b0e94a3 0x29ba58ec04d0379 0x12245844b1f88a2) (w 0x10ea590c57709b2 0x13642c04b2381ca 0x38c2e54b258aee 0x2c9e1d3843b01b6)) (q (w 0x14841c188bd07d9 0x221c25243ed908a 0x13e450648bd887e 0x142c43d8b1a941b) (w 0x54c139836290f7 0x35c0ca88489653 0x262424c2bb0572 0x26611f8191142e))) (q (q (w 0xd6250bc6c50a7d 0x10f2595c15104e6 0xca44644b2d908a 0x2cc611981bc965f) (w 0xe8a597cb2f1325 0x25d42d44b338cae 0xc16182862e966b 0x2cde229846915ed)) (q (w 0x15ba59cc0e50879 0x9e436f4b3b8912 0x2cf602a806503c6 0xa9c15082891541) (w 0x2d0605f80fe967f 0x1fb259fcb3f0869 0xc644344b438ae2 0x16cc3e88b4588de)))) (q (q (q (w 0x1e3a5a3c3671672 0x137427487f114ea 0x13041ce84110fea 0x1a6432e836506ce) (w 0x240433b85811693 0x14745904b4b86ce 0x2d3e1b38b38969b 0x22fa382c7050cf5)) (q (w 0x24043f24b518b66 0x2d562388af696a7 0x168a5abc217031d 0xd9c53a4b598606) (w 0x2d76181859e96b7 0x3fa5afc4630b41 0x2d6a5b0c44110c6 0x2b1c1a14b5b899a))) (q (q (w 0x2d0e5a187f8958f 0x267a220c0e50881 0x18da4cfc36506ce 0xc5c09986038c06) (w 0x12621eec0dd07ba 0x2d2c3f44b638a16 0x27fa5a5c7e50aee 0x1940814b658992)) (q (w 0x24260ce890896cf 0x226a5b4c3671201 0x16dc3e88b6b88de 0x2db61b38901121a) (w 0x2b625b7c46f12d1 0x122424d4ad98a16 0x3ac47e876496e3 0x23f60728ae88ecb))))) (q (q (q (q (w 0x150a4ffc4c313fd 0x14625b9c25d082a 0x2d943f84b758432 0x1fa25b2c3670aee) (w 0x267e32e84c1133e 0x267c33b836716a5 0x2d942c0499f8fd2 0x1fc25a9c99f11b2)) (q (w 0x195c34884c912a2 0x267c3f4841116a6 0x2d4e12c8542933f 0x1fc428e8b211685) (w 0x19e43668b6f0b4e 0x1fa423783670872 0x1c0a5a1c99f0b66 0x14e43f485b9168e))) (q (q (w 0x267e5a187bd133e 0x20c426488470d21 0x267c3f246918822 0x2d0e46c84a8933f) (w 0x16b25a3c3190b51 0x10cc1514b6590fe 0x1f4459e883c96df 0x27340ca846f168a)) (q (w 0x2d3c33b8b4906ce 0x1c0c3de80e50fd2 0x107403c809e86cf 0x2d6c5a587f080f3) (w 0x19dc34c83670f1e 0x1fd43de8b6d169e 0x1f943f48703133e 0x1ef6297855086cf)))) (q (q (q (w 0x267e24d8b57092d 0xaf24e6c1b103c1 0x13744da4b3d8362 0x19e436688ba9693) (w 0x2d3e219849a9697 0x229a5abc2370a69 0x9942a848a784c2 0x2d6e2d182f70a5a)) (q (w 0x2db60d6826503c5 0xe9a5bbc57b0571 0x63a1e4c3c9088a 0x125c1098445806e) (w 0x166c2b18b798932 0x2dee2d8850b1162 0x2df63dd80e516cd 0x2dfe0f2823303c1))) (q (q (w 0x1294254822b0349 0x2e0624486e08953 0x2e0e14280d10545 0x2e1618185b50b45) (w 0x4400b801b0d19 0x3941574b878e22 0x1cc25c5c84d1713 0x77a5c6c0bf08c6)) (q (w 0x2e3e036817f04de 0x10ea5c0c4db1701 0x18dc33c8b9188de 0x18dc33c843a9727) (w 0x292a435c86b01d6 0x2e562bc877d02b6 0x21825cbc5730ead 0x22ea5ccc6390d9e)))))) (q (q (q (q (q (w 0x10fa5cdc63f10da 0x221e1c38a59110e 0x161410b8ab90401 0x167c2d189f903b2) (w 0xbf42c08a910862 0x1df40ad8a8b0b66 0xc3c4244ab98af2 0x1ddc3c083870b5e)) (q (w 0x15e40af84e109d2 0x35c5ca45af8982 0x21260828103016a 0x7345cac6170bea) (w 0x13042d7875300d2 0x16be142815d02be 0x2a2424283970871 0x17dc42286150d1e))) (q (q (w 0x1a442485ed0be6 0x3121cbc33f08de 0x1b3407f8a9b0bce 0x211433c85f70d0a) (w 0x10ec22b845b0cf6 0x1d8c003800315ee 0x1e1459b846f0ef6 0x6c415c40038526)) (q (w 0x16ac4b4830f0eee 0x1044242868510da 0xe5c4da87530f02 0x11bc2bc82850b5e) (w 0x2bd438c40c5867e 0x1b3c324834305ce 0x28a451b830f0b56 0x3143c2800301ae)))) (q (q (q (w 0x15e4142877d02b6 0x2a431e400388de 0x24a4062c6c30542 0x28a452882b90352) (w 0x15e4142877d02b6 0x45c0478344872f 0xe5a047c07f0212 0x23a08bc46f1292)) (q (w 0x188c1d385f90bc2 0x12041df83e3088e 0x7a40038005090a 0x4cc3bd876303d6) (w 0x1924302888b026e 0x1623a86cf0d9a 0x11ec3b988870eed 0x78c3b584e709c2))) (q (q (w 0x1e06b815f008e 0x163b78005022d 0x1dda047c0d70ed6 0x72426084cb13ee) (w 0x9641a386431256 0x45e2bc8b1b0f02 0x72637b800301e1 0x1d4c08b81e98ede)) (q (w 0x8e43af8735011e 0xcb451b8a35066a 0x23e1878579050a 0xcfc19d80050cbd) (w 0x3d439a80d7061e 0xa84054863d0ed6 0x23c49486c3050a 0x1d7a002c15b0efa))))) (q (q (q (q (w 0x293a002c0051572 0x80431e848b059a 0x56c0be81af0362 0x45e2bc82850efa) (w 0x2ae43af81e90ea5 0x15e400282bd022e 0x24a415086c3053e 0xa140ad877d011e)) (q (w 0x190c4958940800b 0x9640af86f7068e 0x8043a983290ebe 0x2c6c0c481850f02) (w 0x23c494829f000a 0xa143be815b061e 0x96443840058af2 0x1b0c16a82fd0ebe))) (q (q (w 0x294405a80a90c7a 0x1e041cb875301ae 0x28a437b85791636 0x28fc39a408f800a) (w 0x9643bb80f30ed6 0xb543af81b70c7a 0xa8454589311466 0xae4528877d011e)) (q (w 0x1e041cb8753050a 0x1451485791636 0x1dbc0e4875e811f 0xe5c04787530b66) (w 0x2e54544408f800a 0x141cb875300d2 0x23e0478a570982 0x1bda08bc475110d)))) (q (q (q (w 0x23a0e4ca8b011e 0x18f437b86c305fa 0x28a452881c90152 0x2aa407f4005800a) (w 0x1340ec8006811f 0x1dca003c0f50e6a 0x76627381c98ae2 0x129a0f4c0d30c79)) (q (w 0x1daa0f5c94107ee 0x1e12001c76f0006 0x20fa19dc0050392 0x1dbc1a2c069070e) (w 0x63431e80f30e6a 0x1ddc026876b0676 0x1d7c3be85d9036e 0xcee490815b0006))) (q (q (w 0x13419d80a903d1 0x316142804d018a 0xa7c0e4c1890391 0xcb419485d90402) (w 0x1df40ad80c50572 0x143c28579050a 0x78a062c0030ebe 0x11c0268007165e)) (q (w 0xa7c054863d14a2 0xa143be86c30542 0x7a619688cc800f 0x3143a980070bb2) (w 0x1df40ad80030ebe 0x18c2003c579050a 0x176451489ab0196 0x140ad8a370efa))))))) (q (q (q (q (q (q (w 0x3162bc8285000e 0x18f401581d903c9 0xaf43c281af018a 0x176414289ab0c62) (w 0x804109820f000a 0x28dc0ad8a29058a 0x3163be8579000e 0x13341c38b430c7d)) (q (w 0x1ddc0af876b0686 0x32c069863d0372 0x1d7c31880c50ea6 0x56c16a85d91356) (w 0xaf451b80050efa 0x28a41878579050a 0x72410040c5800e 0x28a4001875f0652))) (q (q (w 0x15e40038a3702b6 0xa14062829f0efa 0x291a001c0050f0a 0xc37b400582be) (w 0x5740af8a8c8007 0x31606987a8800f 0x56e0c1802b03c1 0x27da0aec0df1491)) (q (w 0x11bc2d341c9836e 0xcee031810483b3 0xe5e31a8699094d 0x21621f1c6330b51) (w 0x2d343bb45af82be 0x16ba2f3c5a712d2 0x1dbc37b80e51726 0xe001875b0ed6)))) (q (q (q (w 0x2e5a2d7c1ad15b9 0xfe44b545f98006 0xae231ec4b70c67 0x86c28b47198516) (w 0xe1c4b243db87b6 0x1d6c3bb86f708de 0x57c2c085790aee 0x10bc588415f8ede)) (q (w 0x1d6e2ba87728e6b 0x1d5a3afc5650869 0x1dca3b1c0030aea 0x16c43c087630bce) (w 0x17e43c2815f08de 0x1214342886d0ede 0x11bc2d887810822 0x1dbc2fc878502be))) (q (q (w 0x1d5c273875a82bf 0x1d6a2f3c15f0006 0x2364002877709b2 0x179c3a980070c1e) (w 0x57c26080030eae 0xc741a140038dee 0x1e1df845c800b 0x284a0afc57b0391)) (q (w 0xc3b541c98516 0x117649d83468007 0x15442ac83f30a6d 0x17e62bb8b088bcf) (w 0x2cea37bc57b141d 0x16c443d47538aee 0x1d6e26f8b6c8eaf 0x16ba1e4c4ed0791))))) (q (q (q (q (w 0x13b453445af89be 0xfb623c83ec8ec7 0x12f23b5c4df16b5 0x2dea25cc4b90aba) (w 0x101c1f644bd89c6 0x1dbe2bc8a2e87db 0xf461e883d50259 0x29ea1eac17d1521)) (q (w 0x23023b9c003017a 0x118c0688309140e 0x1dee034891e8eef 0x1df62d183db0261) (w 0x1e0628982770ab1 0x171a3c2c4e91369 0x15e42e68a371252 0x1cfc06b80e50f76))) (q (q (w 0x1f5c237883f107a 0x1f541c387df0ec2 0x13743ed85b109c6 0x171e274878d00d2) (w 0x1ea64fc84310541 0x29f22e3c5c70e01 0x24a4569846108be 0x65425c852d0a56)) (q (w 0x17b42bb884d0562 0x20f408187db0702 0x1f7c3b080691096 0x1f5407287d708de) (w 0x16c42e38a570f76 0x1f6241fc7010f1a 0x7940ca818514b2 0x14744c3484983c6)))) (q (q (q (w 0x131445e83a31097 0x1954065877f0fb2 0x1b7413e884900aa 0x17dc32e869916fa) (w 0xe1c21f867b0cee 0x20fc2c085770fb6 0x1f5c3ea846f01ca 0x16c42e38a570f76)) (q (w 0x218c59c45c78e02 0x1dfe1c381010cab 0x20fe1c380db0879 0x3fa424c4e914ad) (w 0x89c253485990ca 0x218e1c384a4844f 0x2a9a438c0e50201 0xc1c2d1487b9032))) (q (q (w 0x36c21d48c18a26 0x10f61c3843c919b 0x10d20bdc20502f5 0x11ec21d491f86fe) (w 0x1474122498781d6 0x4400d86b893ef 0x1d8a376c6ed002e 0x281e29f85430412)) (q (w 0x169a43fc87f12d1 0x15a421a4a0f88ee 0x284e06f81028ad3 0x28be24283bf0901) (w 0x27c24c6c0031319 0xc2dd49f18006 0x16fe00185be8b77 0x25fa2e5c0030b95)))))) (q (q (q (q (q (w 0xc2e4497f8006 0x187e001861e8b93 0x186a310c0030c41 0xc33f461b8006) (w 0x22d600188b48cff 0x2a4a51fc0031565 0xc0044a478006 0x29260018a9e8013)) (q (w 0x18ea508c0031421 0xc593463b8006 0x293e2bb87c68007 0x2122534c9770325) (w 0x28bc1d34a7b8b62 0x1c311868094fb 0x14a44bf86a4800f 0x20c448083e70712))) (q (q (w 0x188e2bc89b487cf 0x10ea340c6ff0e2a 0x217415e46a581d2 0x6c426d84b69513) (w 0x5cc3c94a8d8912 0x104c3784a918ffe 0x14de29b85529527 0x48c54fcabf0d9d)) (q (w 0x130c5014123863a 0x10442a14a038a3e 0x4400b86a6954f 0x28fa554c8110036) (w 0x2ace1a183490622 0x2ae60f1802d03b9 0x86e10d82190261 0x12e44cbc163132d)))) (q (q (q (w 0x3be2df80ee95bb 0x2c262368469134d 0xadc15d81a9129d 0x15ec59e494f8af2) (w 0x13dc2ce8a7e964f 0x2c9443d8b2f89e2 0xd3c1da83af0772 0x13dc2ce4b378696)) (q (w 0x15ec5464b3d89e2 0x12e025896a9687 0x12d25adc17303a1 0x13d427984b700a2) (w 0x2db651c880480a3 0xebc279827f0841 0x21825bdc4f1076a 0xd2c5974b7d90da))) (q (q (w 0xf8c5c4434b869e 0x20a43e588050a3e 0xc3c13d84e714ae 0xebc1da83b9170e) (w 0x20641a78b371042 0x81c4a04b2f8696 0x2ada103c30f033a 0x16a4364890b12a6)) (q (w 0x1f2c197874d0a3e 0xee41da83af040e 0x138c2104207861e 0x1e74103882904fe) (w 0x2e1c1a58819165e 0x91c1a78b371042 0xee41da83af09e6 0x138c5bd420789e2))))) (q (q (q (q (w 0x10444b6434b8b6e 0x1086123880508de 0x1082281c5031169 0x20a428f879d0996) (w 0xd2e40888190696 0x1ed2210c1bd0571 0x2c7415d474d8aea 0x27ec4164b1d8572)) (q (w 0x2cbe2db85b31052 0xebc1da83b9156d 0x29441428420966f 0x26a459e44218af2) (w 0x183a4d4c1fb105a 0x39403181cf1072 0x1bb4388819d098e 0x26a44fd882904fe))) (q (q (w 0x10843e5819d165e 0xed41d781fb048e 0x1e7425082070772 0x2d02103cb370696) (w 0x81c3a6427f8bea 0x1945b642078696 0x9e43768247170e 0x20a41d783b9076a)) (q (w 0xe72103c20704f6 0x15cc416434b870e 0x5cc3098b768843 0x184e0e781d1032a) (w 0x15fc2b889a90e99 0xed41d784d910f6 0xebe10388210772 0xebc25a805112d5)))) (q (q (q (w 0x15dc27a83b509e6 0x1cba028c2071042 0x125a103c82d16be 0x10ea1d7c499088a) (w 0x17e440843b581ce 0x10fa1dcc4f509e6 0x39455d46ed9696 0x11bc5a2843e905b)) (q (w 0xa0426e83b890f7 0x138402881fb03ea 0x206444c849883eb 0x13d427881ff03f6) (w 0x13cc0fa85f883ff 0x2cb20fac4f51022 0xb841034281870e 0x13c427b82d505be))) (q (q (w 0xee614282b8840f 0x226616b82dd0c41 0x1ed421f820713d9 0xae415b828501ae) (w 0x81e02887df048e 0x18fc4d4c8451061 0x15e4103830f068e 0x11bc1c3882d0f96)) (q (w 0x91c40888050e22 0x7d441080510fbe 0x27b62ba8818840f 0x27ee16d82e51169) (w 0x20f255dc5270c35 0x158414f4b2f81be 0x2d2e03481d0966f 0x13c40eb81d30931)))))))) (q (q (q (q (q (q (q (w 0x15ba5b6c20709ea 0x15e41428921085a 0x13d40fd84f7037e 0x74e10381d303ea) (w 0x6bc3e581951375 0x81c02887df03a6 0x74e14a834880a3 0x1443da8b6d13d9)) (q (w 0x73c4d4860e80a3 0x2014266806908de 0x20844088195048e 0x1e740fa82070e22) (w 0x17a45c4405180a2 0x39450a81d883eb 0x2084402851f08de 0x154441484f50bf2))) (q (q (w 0x1c4427884f300a2 0x295c3e541fb9022 0x222c4ab41fb83f6 0x147c0ec86cd040f) (w 0x17a6410842d88de 0x20a427a84f30bf2 0x7ec40885b71377 0x1c6c2d649ed900a)) (q (w 0x285623780e50632 0x7ec40885b11375 0x1ed421089bb900a 0x2db64dd8a7e8843) (w 0x2dee25485c90c15 0x208420184cd1229 0x17e42a9846f00d2 0x13cc40885b9100a)))) (q (q (q (w 0x7ec02884f509e2 0xdc438889bb13da 0x20640ff84970f3a 0x108427a84f116da) (w 0x21ec251891c83f7 0x39418c8a1508de 0x108605f871083ff 0x16cc59e82fd0e99)) (q (w 0x26ee0b482968e9b 0x10bc2f785cf0939 0x1a427a84f1020a 0x1d3440c84e70f3a) (w 0xb540fd84210e22 0x1cbc27b84f10b36 0x2cf417e87b50606 0xe1c4ff44218b66))) (q (q (w 0x10862108a7e8b9f 0x138c41484d90bd1 0x20140fd84211032 0x242c41844219022) (w 0x17a623781d90d92 0x120a397c47510fd 0x222c408874d8822 0x147c22888630d36)) (q (w 0x13c427b859b100a 0x20a427088210982 0x206453f81fb09d2 0x1e742bf81fb09ce) (w 0x100c45944f783f6 0x14427884f30aaa 0x13744108805070e 0x14640881fb1052))))) (q (q (q (q (w 0x206402885b114fd 0x1460fd882909c6 0x184a279c5070691 0x223c187893b0c32) (w 0x964416846f0f96 0x1172283c0690822 0x117630a86190c8a 0x13ac3da850701e1)) (q (w 0x14e40e0848d02e6 0x1304208845d03a2 0x2a9a283c25900d2 0xdc428f83a50cb6) (w 0x206426c849d1042 0x11740e881690a0e 0x130427a84f100d2 0x1f7c27b825903f6))) (q (q (w 0x14602884110842 0x7ee27f84fd1169 0xd22028c0510e21 0x14440844219582) (w 0x39438d889a80a3 0x243c4b4445d8632 0x13d634b886289e3 0x742278c38709e1)) (q (w 0x256a27bc34911f2 0x2904430411f823e 0x184e508861a8a0f 0x169a220c46f0881) (w 0x10e232dc4730a4a 0x28fa21cc38708ee 0x93c0e847118b92 0x19c420c416f82de)))) (q (q (q (w 0xa3407980b28833 0x222c46240b3884a 0xe941e28486851b 0xc4c2d443c58816) (w 0x1e7603483a48ce3 0x1ed606d80e30b95 0x25a23e5c5230c35 0x211459147df90da)) (q (w 0x20461b9839c900b 0x206618d83130c3d 0xadc410c1950955 0x223e4228b909053) (w 0x7340e88221034d 0x226e0a787468443 0x5ee0e6817b039d 0x5de16e8177052d))) (q (q (w 0xd72459ca4d0a89 0x156c4a548c59292 0xcb40b1820091f3 0x14415d82bd0652) (w 0x25260108aa4921f 0x252e010802303a1 0x27b60b582dd052d 0x14a520c32f06b9)) (q (w 0xc0c3dd40538106 0x92c30d40838e42 0x8b4040424b84a2 0x5940b182b8845b) (w 0x1ce039811a94ff 0x63a08dc563092d 0x4641a14aa58a2a 0x80602882009647)))))) (q (q (q (q (q (w 0x228a195c0510655 0x14435e48a380a2 0x173602885cc8d7b 0x20d24bcc05112f1) (w 0x14417b483580a2 0x26ae02889aa85ef 0xbba2ecc0510bb1 0x14449842ef80a2)) (q (w 0x28160288a049263 0x2322512c0511449 0x14450448c980a2 0x1aee02886ba9413) (w 0x292a494c0511251 0x1440084a4b80a2 0x1fde02887f68023 0x230a3f3c0510fcd))) (q (q (w 0x14413948c380a2 0x5e028801684e7 0x2b4a00dc0510035 0x1445714ad380a2) (w 0x2bd60288af495c7 0x9d217cc05105f1 0x1443f5427580a2 0x2cae0288b2a8fd7)) (q (w 0x229a594c0511651 0x1443b548a780a2 0x253e028894e8ed7 0x265a56ec05115b9) (w 0x28c077405180a2 0x9642a240ef8e06 0x2cf618a861e932f 0x4400d80170d05)))) (q (q (q (w 0x1f840a7873096db 0x2e5644d87289727 0x13940c0850f0931 0x5940b082a2972f) (w 0x604287849e973b 0x229c1ac4b9f89ca 0x6c3314ba18656 0xf1c29f4ba38022)) (q (w 0x2dc626d8b70878f 0x2e9616b82dd0c3d 0x127a5d3c2e70e39 0x2dc25d4c4e50a16) (w 0x250c15e4b71830a 0x98c04b494382c6 0x4a4098813d05ee 0x21c04b412980ea))) (q (q (w 0x9941388200827b 0x1dc08682009757 0x2eb617b81310256 0x8025d7c1851325) (w 0x725d8c3350666 0x76008801b002e 0x2e8a5d9c2130b45 0xca41004ba3802e)) (q (w 0x2ed61428b268653 0x2e825dbc1b116ed 0x4ae095810d821a 0xd641ec827900f5) (w 0x434195812b024e 0x1f0c545881480f7 0x4ae136832a821b 0x1a9a194c32d0651))))) (q (q (q (q (w 0x233a1ecc0f301ea 0x27745464ba1866a 0x802546c57b1702 0x20a20a2cbb1028a) (w 0xc0c5204829861e 0x59459387789483 0x46e285811a9703 0xd7a5dcc33d09ca)) (q (w 0x9841774bbb84ea 0x18f631e84ba977b 0x277425b4bbf89c2 0x2f0e4d785429783) (w 0x17225e2c41715f9 0xc3c4344bc781c6 0x292a5e5c43b1793 0x2f3614289b3121e))) (q (q (w 0x9c45e7c04b03c5 0x9044ee83f90402 0xadc270885d0dc2 0x15e415e828b0ad6) (w 0x2f4e270895097a3 0x2f5633b869910c5 0x25a42d38b4d0f61 0x2d360c089ca92d3)) (q (w 0x2ce25ebc52d096d 0x11bc57b45d38ba6 0x11bc5a2843a97b3 0x2cca5edc0e5168b) (w 0x12625eec3ed0706 0x8025efc50b09ca 0xbe43a84be18a2a 0x192435b4be38de2)))) (q (q (q (w 0x2f9e216881697cb 0x7724eac9d50e99 0x8025f4c1ad04c6 0xa84153828702fa) (w 0x17225f6c9ab17d7 0x16025f7c6a70072 0x2d462d98b510ab6 0x2efa280c5010a05)) (q (w 0x2f941a34503943a 0x270e4e1810297cb 0xd1a5f8c06504ba 0x2b2c0814bf3849a) (w 0x2fd632e83a29597 0x2fde100805117ad 0x2f4221ec7050879 0x6c45df47058362))) (q (q (w 0x13d627a86c897f3 0x126a4a7cbb1129d 0x22341a44bfb8aba 0x2cd42534bfd890e) (w 0x2f565ea8830966b 0x19aa5ffc9bf06d5 0x2cca600c0f301ea 0x2c4a599c387165a)) (q (w 0x2c82589c53f06e2 0xd3c38c4c0395a2 0x974210434f914e 0x15e45fc471980ca) (w 0x2b06560834297f3 0x1602602c4e714ad 0x15dc5df4c0789ce 0x30264ee86e0977f))))))) (q (q (q (q (q (q (w 0x17f641884130bf9 0xd22418c5631699 0x25ac25f4c0b84aa 0x303e12e8af8981b) (w 0x231a59ec3111679 0x9741a048c7863a 0x16bc17b8ad28683 0x304606f80fe95a7)) (q (w 0x1e0a609c14d012d 0xd725efc16117be 0x4ae0a789790256 0x230a60acad10bf1) (w 0x2c944054c17846a 0xafc0e84c19901a 0x25442bc87c6857f 0x13643e24c1b8b02))) (q (q (w 0x138c40b4c1d8f8e 0x19c4cc4c1f89ba 0x308621687b69333 0x308e3db842d0f61) (w 0x2c62319c6330375 0x1ac45534c2593ba 0x25f4419833a984f 0x1cc45c98a409853)) (q (w 0x2a415e4a418e9e 0x25864b0843a9727 0x30ae1c081951305 0x1f9c1b082f104e5) (w 0x1802616c32f02a2 0x2c72300c5b305fa 0x64a58ec2b91302 0x144c1954c2f8602)))) (q (q (q (w 0x1e92618c59d06b6 0x2a9424d4c338b8e 0x13425d4aa5892e 0x235445381e2809b) (w 0x2f065e084ba91ab 0x1682437c46f10dd 0x39443745178a2e 0xf561ea832890df)) (q (w 0x1f0a5ddc32b1775 0xcbc53f4c3581ca 0x18a63148296986f 0x52a56ccad904e9) (w 0x14442ac414b81ae 0x14ac1dd82009873 0x160c2c285f90a5a 0x30ee28885130ac6))) (q (q (w 0x259a61ec5130401 0x15ec544496784d6 0x30fe11985509513 0x30fa0e4c1c90401) (w 0x2de450c4c3f847a 0x16c4285855b0aba 0xe1c4844b7989c6 0x14740ca84b89883)) (q (w 0x24042d6838111de 0x2c32621c84510da 0x158c60a4b0d89ae 0x1af65d886bc982b) (w 0x7225f0c58517c1 0x7262d085151762 0x1c32622c6531031 0x311e28e851f1642))))) (q (q (q (q (w 0x31262cd8563075d 0x22821e0c3c10ec5 0x9642e48ba5032e 0x15c08141978632) (w 0x228603488f08ec7 0xbdc2cf8be10b45 0x312e20888a097c3 0x272a210c0690841)) (q (w 0x15025d9c5151766 0x27f22a0ca950d8a 0x1b1620383ed0a42 0x2e924fec3711549) (w 0x2e2c2f64aa5849a 0x24444468b0a989b 0x252c4b887fa911b 0x219450949118042))) (q (q (w 0x1ac44cb486581be 0x22c1218c0c9297 0x59c5ef408b811a 0x90e2bd8ab4811b) (w 0x2fb24a1c1651285 0x1a7c5f54971973a 0x2ad626e8c3a9427 0x14022e6cb9d0b99)) (q (w 0x13b40fd450189da 0x22e11d808a83f7 0x89a525cb9d1495 0x159c47c42278342) (w 0x101e2038bdc91f3 0x263203dc14f00f5 0x3c094498d952a 0x2b4e26f8ad28253)))) (q (q (q (w 0x1242585c309116d 0x10d424a8b3f0016 0xa842b385a10ada 0xc2406882a708c6) (w 0x2cfe06f8b54892b 0x4a20e4c2f70391 0x15dc5a44129829a 0x2d560348aae9693)) (q (w 0x217a438c06910e1 0x11bc625485190a2 0x1ac44ce84b697bb 0x5a42f981950932) (w 0x12245aa8105126a 0x1354034857709b2 0x10b4389499d84b2 0x150a5efc70d16ab))) (q (q (w 0x133441143c18782 0x21f42424beb89aa 0x168c2c28c3c90fb 0x303617b8bed8b3e) (w 0x30ee364890b1201 0x1bfa61ec0650209 0x2d243db4c4f94ae 0x156c2b382c098a3)) (q (w 0x2ec4515814498a7 0x21460728850828b 0x71a020c0410459 0xbd432f41c7947e) (w 0xbd629188d2845b 0xc741a3889d0875 0x284a44ec0df08f6 0x15ac15d4a2b9252)))))) (q (q (q (q (q (w 0xc3c2d64c558aba 0x12e42b5851d0582 0x10ec1c080d70976 0x15ec422886d1202) (w 0x29dc100490188de 0x12c56e4a779252 0x1d6e0fc852d0eb6 0x5c00d801106dd)) (q (w 0x2a361208a8c95bb 0x202a4c6c86d1319 0x31663d68c578aea 0x187a62dc9070df9) (w 0x216217ac81905ea 0xb7417a4c5d81b6 0x1e5a16bcaa505ae 0x312c40d4c5f8aea))) (q (q (w 0x206a630c46f0aea 0x20641a14c638aea 0x17c2e482d718cb 0x3fc082817701c6) (w 0x1a3c32485f70bae 0x1e3c0c58c5d090a 0x1e5c3cf84110f36 0x2f743c4417798c2)) (q (w 0x315c0bbc1770f6e 0x316c5a481770f5a 0x142c39a84bc82ef 0x28bc2028c448e6b) (w 0x11bc50788a10b5a 0x17dc34785ed10da 0x232c4f68069020a 0x209c03481050bde)))) (q (q (q (w 0x3116590851d0fea 0x9644e38c2b1269 0x311639a8c4518b7 0x204a572c38115c9) (w 0x5dc6228735133a 0x21f60c5887c933b 0x117e22f84611745 0x14743cf841110f9)) (q (w 0x13643ca85f90e6a 0x21f60bb8489133a 0x1cd43d68c5b0f6d 0x21f60bb887d0f12) (w 0x14742a1828d0d69 0x2c8412c84d50822 0x1bec39a87090e26 0x25420bbc17710fa))) (q (q (w 0x2f0c24246b58b66 0x267635a89f490fb 0x15dc4ce89b70f49 0x31845ee87b6933b) (w 0x26760bb899d09ba 0x2e8e2c5887912a1 0x3fa4cec99d18b1 0x37c5e1c4851066)) (q (w 0x30b436b4c4588e2 0x3114478873900ca 0x1e54208818b0eaa 0x1e342d98b490f3e) (w 0x2f743f04c598f16 0x26dc26c8ba318b2 0x31644ce84d90e6a 0x182a4cec57702ee))))) (q (q (q (q (w 0xfa40d380810bbe 0x26640e5803f0452 0x1b443bd8a4d0122 0x135437c86f5185a) (w 0x20637f87130822 0x241a0e5c46316b1 0x1c042d9858109b2 0x5dc2bb899d0dfa)) (q (w 0xd7c13388c282ef 0xd7e23788f884cf 0x177e0b281630579 0xd1a305c1b70401) (w 0x23e640c8343154a 0x1af62bd85df0d79 0x266603a80cf0261 0x2240a483f10139))) (q (q (w 0xd7460b8362933b 0x12845c08bd0954b 0x13c3704b598362 0x64a5c0c4e117f2) (w 0x2f760ee8ab9042e 0x1cfc5fcc4111889 0x17d432383470fc2 0x91c1088bb101fe)) (q (w 0x168415c830f17ba 0x158c2b581670912 0x29ec5ac80d71702 0x8460d8857b09c2) (w 0x84406b845117b1 0x802108c17716b2 0x2ddc1628c17846a 0x2e04107856b02ce)))) (q (q (q (w 0x6c42708b5903ba 0xb5414b816918b3 0x2402108c1770422 0x84431381b109c2) (w 0x91c5ee421182ee 0x191c394834716be 0x3fc04785f505be 0xf645c78bb0811f)) (q (w 0x31640474b5f8ee2 0x2d7c4ca89770326 0xae41878bf10dca 0x35c2b1856b0912) (w 0x29ec4098bd11702 0x8443b887d709c2 0x23e0bb81b10af6 0x35c208846f1785))) (q (q (w 0x1eb453d87b717a2 0x5dc0d8808f0eb2 0x104406b8742811f 0x23e416b8c0a8423) (w 0x1a3c02f86490b92 0x2d7e208848511e2 0x17b255acab50b3d 0x2f0e07f8b8f911e)) (q (w 0x1f241b380e316bd 0x21642378c5d0f9a 0x1eec5e985b108de 0x5dc04787a30f86) (w 0x2d7e206853e811f 0x17ca002cb9b0009 0x19420a8b9b97ea 0x16cc5e94bd1987a)))))))))) (q (q (q (q (q (w 0x1d0e208874297eb 0x23e0bb8bf5011d 0x4a2605c2551031 0x61c33a412980da) (w 0x302425b4c3d8912 0xdbc1b586e09813 0x59c0fb8c0898b3 0x2732604c1b10af6)) (q (w 0x3cc62c8bb102fe 0x2a345a14c5b81ea 0xb64171861e951b 0xd0c60583489687) (w 0xe9c27e8b5e9817 0x30dc4a144fd941e 0x30de23d88de96bf 0x23e460581e71749))) (q (q (w 0x2042630c5c911f3 0x10dc23b8653081a 0x14e03580529023 0x8465ac82110e11) (w 0x23c37f8a7b0e26 0x324473408f82ee 0x2ba45c887d68193 0x217c2f6884d108a)) (q (w 0xd220bbc08f01ca 0x239e16e8297040a 0x17b4402c46f1009 0x2fd40bb4c6790be) (w 0x31a61c08b3882ef 0x27f2633cc670f29 0x25ac26a83a10016 0x204c25b838107f2)))) (q (q (q (w 0x122426c87351306 0x2e444fec5771016 0x19742ba82b1032a 0x17b42f9884d108a) (w 0x394633887100d2 0x1eb2633c08f02ee 0x1e2443885ed100a 0x5de047817718ce)) (q (w 0x1c2c438c9d31305 0x654364890b0aea 0x2dac367863911de 0x5dc37e87090e02) (w 0x300c385408f811e 0x1bf4384846f0aea 0x2ecc62449d382ee 0x1d3429f845109f2))) (q (q (w 0x1474389841109aa 0x122426c8b210e6a 0x1ac444585750e16 0x1bec4e986cb0d9a) (w 0x1bf40478bf50b66 0x1c82047c1770e12 0x58c0d881ad181a 0x74e0e981d082ef)) (q (w 0xeec00b801b06d1 0x31824e9c37d06f6 0x2ece05c80c100ae 0x40a601c1b11201) (w 0x17b45d988f9178e 0x2ece05c80c10c7e 0x318226fc4df1805 0x2f1e05c80c101c6))))) (q (q (q (w 0x20f2624c04f056d 0xf9a630c0590712 0xc5078a5d0636 0x248a1f3c46f080a) (w 0x148c5a148df91be 0x1d8a633c4fd1816 0x38c630476381c6 0x160c211844e98c3)) (q (w 0x3945c8444f88c6 0x1c84601872898d7 0x2ddc0178c5a9807 0x3d45df856b0ad2) (w 0x2d640d8874707b2 0x2e8c3e187711176 0x21145c8886d09c2 0x81e1038646805f))) (q (q (w 0x1f0c3e68bc708de 0x2d641b387c90f76 0x2fd405a802f01ae 0x2e042448c56805f) (w 0x29a245dc7c316b2 0x2ddc62d89cd132a 0x40c2b5848900aa 0x6c46048b591702)) (q (w 0x1f32534cbf509c2 0x35c5344b9192ae 0x22ec2378b9116b2 0x23c01785ed0d0a) (w 0x5f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,56826646987983072070380302455355416580),(2,47833118375967),(3,2515281262251981717995589676318748),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982155915292),(23,42041703716997636592998159934523088921),(25,108313439240333),(32,9961593119610983661583),(37,13826056329),(38,74357498236005667501695111),(40,1040433780048076967),(41,59848063818106017361830023),(57,47193029724323313617874886896212115460),(60,72845344589573134576918664),(61,3914970570949589667401711255453828),(64,245465779780342972361036195350418370056161616378183704),(65,9334903781686459678748),(69,9076838540035581272207),(70,1139536611148849264),(71,1139537711398051860),(76,2542568099300901199494519804879232591740412044),(89,100615985537171),(98,99517749076101),(100,8117414157133750182035),(119,16321605477540953281576964),(120,8412530502476195242009),(124,127006949040225),(134,7121258445356623724598),(136,226505905635415),(137,65893578449967793822720146),(139,31133566534276585739247638),(141,9335183037310225391812),(143,4169401060401426366472),(144,2398346971949840908296),(145,53330676514847),(148,5131994374424140835061297017135237),(149,77378373745318368619258013),(158,53199193144132843315757192),(162,4503148070054836992469201363058833),(163,1855551772463710237),(165,8191210140077751648279),(173,8560104494653659848837),(174,47833118138393),(175,8781695141208258961583),(183,89464348029149190027550728),(187,5192923329041010049377894836650012),(188,194073801728008),(189,6004316231099598000573751083728900),(197,92365487071272),(199,810742502202318980),(200,1026915284316102788),(201,1026919682631049348),(203,153825243458008320105026775103487829131268),(210,10846928735012546469894),(211,10847144912193109417990),(221,609136625549358428175966994566),(222,1035923583082487942),(223,1035927981531652230),(225,16913301590),(226,53198639737299335484866695),(227,8194826372417464354146006098804744),(228,5132068668962635871980456785469597),(229,1153060608667033757),(233,6491103965106261106212972758474760),(236,210014103674967),(244,9076667379610442653865),(245,279807698175922008913743233049),(246,53332488470559),(250,3210026236890128506905),(253,279807395833728110513388732462),(255,3800466176181140906009),(256,102266259734690),(259,176479200354398),(261,711616023815725079),(264,8523220013701938208792),(269,8744747577974843482260),(272,6004321182859828938078344638955526),(275,13208337187765825708079),(278,1139536062601142440),(280,128452426897000134244352014),(289,8892375605650314944687),(293,14610330271413866733609),(297,1441187618913361937),(307,5192923322692747408753945948192913),(313,869296994543485073),(314,1085473625552068770),(319,1932073379146440726),(320,227056064061462),(321,8855301951524280041616),(326,235851754430544),(328,837769598330101906),(341,18777455051249496808386898365258080264),(346,1126035161940942995),(347,104465886920854),(351,13023869716791220797448),(353,31433584114150981452873736),(359,1108009767241474203),(363,122105677222671446914342965),(372,1261037034399662085),(373,163281839251494),(375,869298643609600157),(378,1000289707808124493122096201772),(379,1139514621251829917),(380,9445602259984048185489),(383,2941257),(386,1031424932129906845),(400,210013029621791),(404,869299743725289634),(405,869299742987010207),(408,3416349),(412,105565935550622),(413,1261030437329993745),(414,9445872513900143747292),(416,34155954856766561615052817),(418,3800466176179530096665),(421,12101532543345400348740),(423,636375536251859229494211821730),(426,153934379556886),(431,14094442976435948494935),(435,1491011),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(444,1459221259950268420),(447,125358017388676),(455,6653437518339196800118881595719705),(457,563003285842878534),(458,15436669062),(459,1400679964231917606),(467,15053020595190753755202),(469,923326993851793540),(471,71335183677961894102401192),(472,932334193106534532),(474,1540282755446136851),(475,986377388634980484),(476,1107989974220185766),(477,119860593524899),(480,4103505915361204218941152709762555478542778412),(482,12987985065750416695304),(483,111225344864159681416372293),(484,15053034108739421585474),(488,7564052382712339865754),(490,76471679394125893476884642),(491,1080994217999442092),(492,824246153117728864),(493,131957302001805),(494,3468280650071825137689),(496,1612345848116158543),(497,20871757886),(498,13209454081026391023695),(499,34897165171168370527803917360433416396555459641348),(501,27716862014),(502,227056735150159),(507,2941225),(515,508963938336628744),(516,123314603042287727034376258),(524,2271892347914856037619194541916176),(528,2398346971950914674708),(534,62129319977047),(540,188023401308247),(542,463918594536169494),(544,12618009843414642122777),(546,887308094182588581),(548,1860038329325281306),(549,14966964379),(551,1139532766213562525),(558,423386198091161625),(559,1139532215585407016),(577,1585320401323090000),(581,15436906723),(584,130307430326404),(585,1049447026616762533),(586,16980025501),(596,886453928013460628651850924038),(599,11474343210751126437896),(600,9335137999664684073136),(604,1071984270166769830),(606,9335137994716076212392),(616,86441664383096057816621070),(623,124830483246286120871010391),(632,62129319952471),(633,3579091739246523285552),(634,1724939137402593367),(635,31434469656952309457125384),(638,555404300915976843947222945646310935085122),(640,309519165997544756919495245870),(641,74357498236005665555660937),(643,4169428067158266970160),(644,13429788191944442740780),(651,626473226597592430477972045996),(652,1135039063399170220),(653,1135037413527748780),(660,13503521126143398363182),(665,131957436235982),(666,131957436039342),(667,596758434119235748101247860910),(670,12987016795678822875185),(672,508965588745044016),(679,3579091739243838603272),(692,124809335308436),(708,138555311210682),(722,131956697014313),(727,9076883578782177681577),(733,1751936540138848260),(734,1396146123605008409),(735,1769950938648330244),(736,5838921759),(737,1441187618913329169),(738,89464348038150891455676424),(739,1139543209762267200),(740,1823994134176776196),(741,1842008532686258180),(742,9076622342513382047892),(743,1612350795918647383),(744,10920927384338228887560),(745,31435871731111196889497625),(746,163279154626568),(747,3547445),(748,869298644079460514),(749,3318029),(751,135252212474006),(752,3350799),(753,3547409),(754,193520556793885),(755,77380144848956866029813934),(756,60480052535383),(757,7121262956098378498064),(760,3449113),(762,3514649),(763,3547417),(764,1071984270166999137),(765,3350811),(766,463924094242054161),(767,3547421),(768,9335165015762272690344),(769,2547999),(770,3547423),(773,8523233532201361793186),(774,3350823),(776,2531625),(777,2150098843603716468584700197396484),(778,3481897),(780,3547433),(781,1783483730447679532),(782,14499618272979467206722),(783,1819512527466643500),(784,1842030525603495980),(785,139104396050615),(788,1265544484197007380),(791,1031427681043259565),(792,76169411045732989051043988),(793,609138741206458775315741474950),(796,3547447),(797,421967749342159459622661945971799740268548),(798,9076843046387410321542),(804,3547457),(805,3252549),(807,3252551),(809,14942340130748496445506),(810,1265559328744988697),(812,40877472992081719802740986823405936648),(813,210013633912911),(814,3481929),(815,1026924081684324520),(817,756685010740740136),(818,1026900988382969956),(819,8560320698774472663204),(820,864771401797632064),(821,1134987379439861884),(822,1080944183911415920),(823,80273342496854),(824,210014103412795),(825,13614165527149926465544),(826,1044961022799282309),(828,3514711),(830,819735405523927094),(831,63472786966907651102848931733105393708),(832,1085495061867053080),(833,1035908187637710950),(837,194070111068215),(838,80273342496792),(840,4169428084752600719427),(841,1585335794821480477),(842,1107986125592780823),(843,3449191),(844,3481959),(847,12617949347),(849,226502146990102),(850,1540282755445940231),(851,80273342496864),(852,131957436063918),(856,3481969),(857,810728206269186100),(858,139103792062657),(860,657604719426961424),(861,1139516821281816738),(862,1040432130780553366),(863,508966136084504593),(864,3416445),(865,103366375415941),(866,508963938336628784),(867,1396163717603188767),(874,8560329705973257527462),(880,8560329705973257527465),(886,3468379737512246239254),(891,1040432131183337631),(898,1040432130579251350),(904,2150098845719447346883892655210500),(908,4169256927621164466193),(909,210560637919254),(914,77380587633869427754893516),(919,508963389251911711),(922,9335137995816191819944),(923,711649014467035166),(929,62128917241878),(934,1585329197751697495),(937,1126026915805282482),(939,139104396026076),(941,72846340961476384373702825),(943,138003474841748),(945,1261055727171215367),(946,423386198426705951),(948,99516809379987),(949,5192923329041194566386265514852509),(951,68915856092016416312770710),(953,14942159953224739758086),(955,140754468380829),(957,9664012297),(958,5192923328738667914020240177209492),(959,31133049836257251587948552),(960,77380587593332631719485585),(962,139104731668649),(968,1035926876180766772),(974,12101532530699741241369),(980,77380587534761645495959720),(986,15089828501747556081668),(990,77380144848956864486310063),(991,279807093712985176152765308945),(997,14610330274165867102252),(1001,1153060608666992797),(1007,227056735281246),(1011,77378373745326065200660625),(1013,9335137974922383736992),(1015,193528878342238),(1017,7674638256168252850309),(1019,633901773084789917900367741088),(1021,12101573076292473487368),(1026,1860039978256883737),(1032,551311935051922252298221158826300469166103),(1036,1819512527936544812),(1040,13208620918393929523270),(1044,886420382019098321365909422143),(1046,391848905400516633),(1048,9335183032362221281449),(1049,2892057),(1050,633901471333153050184327233708),(1051,1107989974220185750),(1052,227052842434582),(1053,47832447049750),(1054,3468379737509561810952),(1055,1540287703248216083),(1056,125355601207437),(1057,138550679355445),(1058,3383639),(1059,2810185),(1060,140753663090857),(1061,9445818460804647608401),(1062,3383607),(1063,9445602263833278390417),(1064,391847256132886548),(1065,279253415144636436),(1066,210013230915615),(1067,7564052382712138514580),(1068,423386195406536724),(1069,170427993677865),(1070,1071984270166614182),(1071,1261055728110739476),(1072,210014305050686),(1073,1612349146718330967),(1074,423386195809214472),(1075,423386195406536712),(1076,23019110462),(1077,423386197889835039),(1078,3383679),(1079,436896996771946521),(1080,12618613403836478136407),(1081,1441220604597764125),(1082,194071185047614),(1083,141304223498304),(1084,141295566454848),(1085,3579060201954503745558),(1086,34156213156237184156172336),(1087,508963389252026448),(1088,23690993758),(1089,51681409089596),(1090,226505905651792),(1091,3800484194429417340950),(1092,436900847076171846),(1093,3514721),(1094,3579060207452061827103),(1095,227055661408278),(1096,29319919473864323361112112),(1097,8781695141206178586793),(1098,53331683188767),(1099,3579091732649453518896),(1100,15089914069593136472110),(1101,869283249305419806),(1102,391848904930615321),(1103,47833118277663),(1104,3579091732647842619412),(1105,76171182117838041390874757),(1106,135802303979668),(1107,869296994543542434),(1108,170427993677839),(1109,175926222970928),(1110,154487894032464),(1111,8560329678483520290951),(1112,9445872508951536042172),(1113,7464520988888170655277788430671896),(1114,262470492037476332793191841836),(1115,103366241001619),(1116,12617949331),(1118,33249297426092078395867158),(1119,9445872513898734166197),(1120,9445872508950931742893),(1121,77380587498732848208527522),(1122,14094465499934194139230),(1123,14093821435703147896863),(1124,105015844151461),(1125,3416373),(1126,1540282755445891091),(1127,855784546259771542),(1128,3137857),(1129,495447640419844144),(1130,8560158547195238596744),(1131,1153060605445120093),(1132,3383655),(1133,8560158544446727987336),(1134,508963387104280624),(1135,508960090515759126),(1136,194070111248406),(1137,436900846740570134),(1138,175926223011895),(1139,11807303351597028188180),(1140,15301845016),(1141,16911867928),(1142,35737819283494),(1143,170428664832038),(1144,3579091732646768836616),(1145,226503757905980),(1146,62870636653085369849487502),(1147,99515802632220),(1148,14906410425567597305909),(1149,7342659913237203697806),(1150,1396163717603188761),(1151,9076816018191502762162),(1152,124830151204892793897754711),(1153,3579091736498750930966),(1154,227055661408326),(1155,15301255192),(1156,31133418915278655752429609),(1157,3449175),(1158,3137879),(1159,9076667379610442629270),(1160,279805884528780543951089344517),(1161,3449161),(1162,3837359668177857445896),(1163,3837359667078345834504),(1164,3837359668177857462280),(1165,163279154610184),(1166,51681207705638),(1167,8412706204991989383300),(1168,100617461989524),(1169,226506979418206),(1170,8560081976655388745861),(1171,77682819007702244307411113),(1172,1139514621721690274),(1173,3449129),(1174,3837359667078345818120),(1175,115461875466333),(1176,76471236595698683505442950),(1177,869294244891959444),(1178,4169180355983011160084),(1179,10920940892388331929625),(1180,99517748903997),(1181,130568157950968302156636208),(1182,23690199102),(1183,180871340670984),(1184,10920981424784978264089),(1185,135252212474014),(1186,1062977070778040389),(1187,391851654179504150),(1188,10920940888539839766533),(1189,128452537784660947901095977),(1190,89464348029142593159110694),(1191,6752283043033209102486),(1192,17181769959),(1193,1540287703248265241),(1194,138549069127710),(1195,193521630584926),(1196,3579091739246523301948),(1197,193521630584924),(1198,1080994217999302821),(1199,188572754493532),(1200,3468379712770348843016),(1201,1855564961770815496),(1202,3468379737511575207961),(1203,72845455265533977341075592),(1204,115460865192692907003068468),(1205,13826056326),(1206,4169459613798282952752),(1207,3514697),(1208,815247201408360596),(1209,34155733387751284634075144),(1210,3137895),(1211,105565935476894),(1212,9445602257235269116061),(1213,153941761531912),(1214,1585329197751713809),(1215,1787965337157812228),(1216,1153027620096827559),(1217,127008962560166),(1218,238047958655001),(1219,188022327271455),(1220,1261030437330010129),(1221,10603995231),(1222,124825723405301817501294636),(1223,99517748191253),(1224,77380587620358628872519861),(1225,103366375415972),(1226,10604437637),(1227,111225344855152482161532969),(1228,8117414157133615865989),(1229,12101573072442370629657),(1230,512564606734553706001419346056),(1231,70126147164355531113824388),(1232,12101532525202183102489),(1233,138553767493696),(1234,9298023809294114586780),(1235,14610298737421724516418),(1236,227056064118871),(1237,851279847053607069),(1238,8855193813449732988937),(1239,3023201),(1240,92370050818182),(1241,99517749108884),(1242,139104731668712),(1243,139104731594945),(1244,31435023104297871358459912),(1245,1387199398966370324),(1246,180871340654600),(1247,1107994922022486151),(1248,103908211351590),(1249,2398355979149095649288),(1250,92368640614409),(1251,4169401048307872243732),(1252,3579082725447514095624),(1253,9335097462319832473764),(1254,8560329682331811217544),(1255,2287643984011888607240),(1256,1134987379439861861),(1257,125908712800453),(1258,508960090381541446),(1259,1261038134985170951),(1260,574472489769213077312093102117),(1261,2629913),(1262,131957435981998),(1263,2398355979149095649300),(1264,153941762449433),(1265,11437373174605322436639),(1266,56631359144023),(1267,6715326459403781218327),(1268,153933305774085),(1269,153935184863237),(1270,11363487112520941248532),(1271,3579060201951819120648),(1272,33551491928950896100589612),(1273,125356539822133),(1274,125357210992693),(1275,7010555477762455486575),(1276,77380587534779238151790760),(1277,2535563670948496279326200072478766),(1278,54503479848793980672255354728903680008),(1279,1612350795918647366),(1280,13577312604388730921008),(1281,4169428086951623770150),(1282,77380144655277888233537695),(1283,500916249433740747871160036878566971506754),(1284,9445602263832338882705),(1285,71937838568131166416920721),(1286,15680799877894595477584),(1287,210014103625815),(1288,14647012062339038109700),(1289,846776247426293908),(1290,4058720593213074628633),(1291,14130714927699797540944),(1292,9445872513900143747260),(1293,131948912369735),(1294,9076843046387410083975),(1295,279253415144636424),(1296,124807187701924),(1297,124806717800596),(1298,77380144655275140729553056),(1299,1040432131183132807),(1300,104465887043734),(1301,9334867748498441519252),(1302,62870636594538024132477063),(1303,193520556818509),(1304,9298023808193663434908),(1305,1031423832416747653),(1306,1108016912255041711),(1307,1107986125795221654),(1308,4169428079251954999304),(1309,1040435979809603759),(1310,1040435979809628310),(1311,14905446628855839596585),(1312,5192923328737376475260106410541084),(1313,1107986125593821247),(1314,8191178623676855869590),(1315,168797668150216573936684183442075429158916),(1316,19949194611138482535448580),(1317,9076662876011016405140),(1318,1080943078694789144),(1319,135801900679222),(1320,104465887043719),(1321,9076870068535266418886),(1322,869295344537821334),(1323,17181769911),(1324,1612345298226176038),(1325,4169432591648816554025),(1326,210013231210558),(1327,111225344864159682825683021),(1328,1261023840260128773),(1329,1441214007528095785),(1330,3023129),(1331,8412584580857035210768),(1333,25635987503),(1334,138555311210687),(1335,53332622934078),(1336,1396149973036507155),(1337,9076667379610442522774),(1338,13208337187766832390185),(1339,77380587498728999716487330),(1340,1720435537305067551),(1341,139104395649193),(1342,1010265461440143036158426333250),(1343,135252682399907),(1344,170427993546777),(1345,210013029539887),(1346,103366375415956),(1347,1139542110049312935),(1348,8781695141205171814550),(1349,1139516820879220884),(1350,8855477612801408032937),(1351,119687567288490562035482690),(1352,1026913079789002789),(1353,1134986279256858705),(1354,25636462686),(1355,6198817630840223883304),(1356,12101532530699875459097),(1357,210030344020047),(1358,175930249584699),(1359,210560839303228),(1360,108312969494662),(1361,193520556818449),(1362,77380587498735597725696160),(1363,13577312605488242499632),(1364,119860593524832),(1365,515044718053547161499015979150),(1366,9297974246605583335548),(1367,31433842382078812268691464),(1368,227055459901495),(1369,122113314174702019414515753),(1370,633901773564603449691700953185),(1371,119860593524822),(1372,1044931881915957381),(1373,14610321264217631965228),(1374,14610298741271156064322),(1375,238048629997628),(1376,2398355985746165399560),(1377,10921224649951181832200),(1378,227053312335894),(1379,292768064666525718),(1380,495449289687171103),(1381,3837283092686849622024),(1382,12101532542244747280389),(1383,106115154485405),(1384,25637544030),(1385,42540427923886377437964624076519784605),(1386,170980568129567),(1387,436879402975092761),(1388,633901773564567400001813487778),(1389,8412562074958963245224),(1390,124809201172684),(1391,138554572144741),(1392,9445872513900143411373),(1393,633901773896662832675353378978),(1394,1477290092405784584),(1395,138550679740470),(1396,170428664832022),(1397,227053513662486),(1398,14942340134597927993410),(1399,2941209),(1400,60479649857628),(1401,72845455265533977341075596),(1402,815249400767201437),(1403,436900847076171798),(1404,111225344855152483302244369),(1405,14093821435703349223455),(1406,34156213156237184021954608),(1407,6198542908513637957654),(1408,8412530547011919970436),(1409,8892375604550803300525),(1410,1855536379099578448),(1411,17181843687),(1412,119687567288493311217205314),(1413,139100368904339),(1414,1085497268072390820),(1415,140753999110373),(1416,129757876101316),(1417,911193692829240380157581721669),(1418,6752265023136403062824),(1419,815243901531111464),(1420,1040457421293019271),(1421,139104731668709),(1422,5192905994554511962466671706652840),(1423,121502545199166),(1424,130857387728993),(1425,11806335077677747380245),(1426,17181761765),(1427,1040432131183288470),(1428,77378373745327714468077713),(1429,58337681405932862709162129),(1430,227054990180374),(1431,3468379737509964488712),(1432,1035925232349929606),(1433,3837386685927330594824),(1434,495453140528119846),(1435,135802303979684),(1436,1540278906014588953),(1437,9224480049372071608498),(1438,14905446628856175190060),(1439,436899747228540953),(1440,1261037034668236822),(1441,14905446628856040898589),(1442,436896996973273110),(1443,210014103412791),(1444,16980517095),(1445,10920940892388331913241),(1446,9335097462319832473769),(1447,1044961022799282325),(1448,1139538263839088821),(1449,111225344864159681416273961),(1450,1080920541928022040),(1451,131957436039345),(1452,127005875314838),(1453,89464348029142593159110664),(1454,9445872513898734166173),(1455,135252883726499),(1456,3468379737509561810964),(1457,9335137996365948010660),(1458,495449291633590334),(1459,153933305790481),(1460,188022998622275),(1461,1720428389808480311),(1462,1035947774888738918),(1463,108314043498660),(1464,1040457421158785193),(1465,13577312605488242237457),(1466,1135039063399170237),(1467,1040435979809603750),(1468,9335165022911514181800),(1469,59485062437010571816014483202435497988),(1470,227056735281214),(1471,1044931332160127112),(1472,1040455771018829975),(1473,100617461989533),(1474,9335137998564367016093),(1475,119860593524760),(1476,1396163717401862169),(1477,1860034479021023257),(1478,76473413523137769741950997),(1479,154487893975062),(1481,9076622340864584360083),(1482,869283245211238428),(1483,1085493419445690537),(1484,170981642264638),(1485,1265568675265036296),(1486,12148039828),(1487,1085493417432424617),(1488,824254950418931862),(1490,14905446628856040955950),(1491,6198808639032118452264),(1492,9335137994714465509540),(1493,1085469776657326242),(1494,5131994375935408803559223275454609),(1495,1031427681043259561),(1496,860288145685758111),(1497,68457533957677964993644186952246960149),(1498,1040432131384615062),(1499,1040435979809603753),(1500,77380587593330983257538729),(1501,5192893603971370791764669741924511),(1502,7121294490099581730973),(1503,1040455770079281286),(1504,74357793388417197140197542),(1505,436896994288648212),(1506,34156213156237184021692433),(1507,53171412006151432455250405757949239317),(1508,23019905118),(1509,105009669398550),(1510,9076622342513583374484),(1511,8560217101137689780390),(1512,4169432573504190054417),(1513,17181761705),(1514,495453140528382039),(1515,74357830281905344559308966),(1516,53332488675350),(1517,436896996973273113),(1518,71637415128336662732808358),(1519,1080990360916385816),(1520,77380587539282836839481501),(1521,633901469562008875439562670096),(1522,202864257908784),(1523,8486529156750552866903),(1524,8560329677933764706449),(1525,131956831232041),(1526,77380587593326033307549858),(1527,122409126279778658928443396),(1528,4169256928720676110353),(1529,1441214007528112175),(1530,139103724642473),(1531,4990069519723467428909853051265186),(1532,4169401057653049991188),(1533,1112516666678870180),(1534,3579082725450198777904),(1535,74356280534697629862477956),(1536,9297983259302731743356),(1537,1022608598670418711717393907740),(1538,140752857784489),(1539,140753999012009),(1541,14906410425567597305916),(1542,77380587593326032367927453),(1543,111225344855152483302383633),(1544,1261055726500126740),(1545,53198602834803988945272968),(1546,14094443003379419193438),(1547,860289795288826018),(1548,140744334278752),(1549,140753058447414),(1550,1049438775581376566),(1551,132506788348004),(1552,8855247859944870567988),(1553,8855473082257436762164),(1554,72544367761002403934355591),(1555,15680241429891131383856),(1556,34155733495824480477544465),(1557,127008961519655),(1558,77380587377132908483698833),(1559,76472970675221550867980420),(1560,5192923331761461956805540697096351),(1561,1139543209761308724),(1562,819707914578239511),(1563,227054989860886),(1564,77380587593332631719747760),(1565,210562986991686),(1566,1044962122512277637),(1567,9445818463007429484711),(1568,3800466176181140906025),(1569,68627683403847411230081392020648607799),(1570,3579060207449779937300),(1571,1031386444524691480),(1572,896320791733649543),(1573,4169401061502011777044),(1574,1265559328208117785),(1575,140753058054168),(1576,1139537711398256692),(1577,1130507972356915350),(1578,124807321936022),(1579,15301607477),(1580,574474000446768720772995268740),(1581,4706091014078297540169694620868744),(1582,423386195406520339),(1583,125355600289832),(1584,51682885181447),(1585,131956697071669),(1586,14906410421716555104300),(1587,305338753208162183034630237465238702673214637303406621),(1588,1540340479806595097),(1589,1540284404713578521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652399,get4 s2652399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c3948c030221 0x2c4b548bb88a2 0x12c42b483ef06fe 0x9945eb85110a16) (w 0x30343b58ad30a5a 0x21240bb875d0e42 0x2d445d802f0b62 0x138404780bf0aee)) (q (w 0x185432381d2805f 0x135408185f30bea 0x204c0bbc25900d2 0x6540b989fc8ed7) (w 0x1e5426a894103a2 0x190c489892b1177 0x1fa404780fb178e 0x1dac3ca8259101e))) (q (q (w 0x23c40987d70f2a 0x1cd462b476b805e 0x2f1a39ac02f0ed6 0x1e3c3c6879f040e) (w 0x19245e3420788de 0x245424283650d1e 0x135407d846f0822 0x11bc4368a950ed7)) (q (w 0xf141f3848493fb 0x11bc54a896f1116 0xa540b58c64878b 0xf1432386170442) (w 0x18242e4846f152a 0xf9e06080b90b7e 0x240460a81b70391 0x1d3c1f384c10b4a)))) (q (q (q (w 0x1fd43c18731171a 0x11bc05f84a113fa 0x38c06f886d108a 0x13643ec43e781f6) (w 0x15a4110817313b2 0x245434783710c32 0x104426a8609090a 0x1c8c3f085bf08c6)) (q (w 0x128410383e70fa2 0x2e406080bf016a 0x38c237886d152a 0x1212103c88f01f6) (w 0x1a142f68103135a 0x1af21f3c20708de 0x1bbc0a68bad03de 0x10443c187310e9e))) (q (q (w 0x120424284510826 0x1a141f380d701be 0x11bc05f80b5040e 0x2ecc3b5888e840f) (w 0x1f243dd87cd0f16 0xbc047820706ce 0x134c11042078e6a 0x2d24103422182e6)) (q (w 0x1b941b886be840f 0x13e42b28153086a 0x118c0e5859f154a 0x1ca43b887950606) (w 0x223c1f3c5b31026 0x15b4180890e8d7b 0x1caa35fc4350b3e 0x1afc231871d0442))))) (q (q (q (q (w 0x130426c891506e2 0x15dc250895106be 0x121434786190b66 0x307460a435f88de) (w 0x20c23182210b3e 0x18641af87210f16 0x128420884850d1e 0x20e23785b3067e)) (q (w 0x18240418a410f99 0x37c07180fb0b7e 0x21b45b486bd01ae 0xcfc05c80c1108a) (w 0x2d405f83e70b66 0x1a1423789568107 0xc0c0a987e68443 0x1f343c187310dde))) (q (q (w 0x11bc2d98aa30442 0x2d41f380830d0a 0x23c1038b49017e 0x3245f7402f805e) (w 0x203c16a8ba51332 0x2eb410f81f5029a 0x2d45f886e5029a 0xaa41b380b90182)) (q (w 0x2fc39484630ee2 0x18dc33c89870e8e 0x2fd43eb831915d2 0x197445d408381ca) (w 0x2ba412c86350c2a 0xca064c79500d2 0x4c410d832b04ce 0xc0c3b88747172a)))) (q (q (q (w 0x159421a883b0e52 0x21e418181cb0b3e 0x2d42c580c90fae 0x2fc394846301ca) (w 0x204c047802f0106 0x20e40289228067 0x2d143f040c988de 0x4c65fa80e50192)) (q (w 0x219a103c8051109 0x3243cf821b80d2 0xcc098846f01ca 0x2ad40e5402f805e) (w 0xce2d884630606 0x1e72017cb49005d 0x1e24012813189aa 0x35c0718b591492))) (q (q (w 0x121434389130e86 0x1eb423787a70822 0xb8c16c82f4843f 0x2502110cc0b04b2) (w 0xadc36c819504b6 0x1e942d9832f185a 0x1cec3b987890442 0x35c06f80e316b2)) (q (w 0x1a143248619111e 0x1ecc20884850d1e 0x87c23787590f4e 0x1d0c3d6421f8f5a) (w 0x314410f87a301ca 0x28fa017c02f011e 0x87e1a483430626 0x279a110c29503a1)))))) (q (q (q (q (q (w 0x18640e9426781ca 0x10dc24241d38c92 0x74c330868f1336 0x1a4208825902ee) (w 0x11dc21d417789aa 0x150c28287ca852b 0x269c125840d0a8a 0xd7e352897e85eb)) (q (w 0x2a3a1f3c14d1759 0x10de51784850bca 0x16c21f804312e5 0x3bc21d40438712) (w 0x1354012891080b7 0x2114021805a81df 0x3bc208888d08de 0x311c483405b84b2))) (q (q (w 0x104402d86ad16a6 0x22ca02dc71309aa 0x72c46284f902a6 0x69a1c4c7130606) (w 0x21f44a686090a46 0xd7c074824b0b7e 0x1bcc06180bb111e 0x1ac404083210712)) (q (w 0x178c422886d1226 0x1a1c34481730c32 0x1214385868f0d0a 0x1c042d9858109b2) (w 0x84437d84d500b6 0x15dc38787030942 0x1c4c384841108de 0xbc04786fd0552)))) (q (q (q (w 0x11bc4268c4280b7 0x2fd438088850632 0x1c24208846f09c2 0x2242040c6ff0e26) (w 0x3bc07680a3032e 0x1c0c12c8319168a 0x305205dc41108de 0xc0c2cf877d09b2)) (q (w 0x3a62d98463029e 0x283c2d6831f05e9 0x1ac42ba870b188e 0x1c0c4bf84850d12) (w 0x1354208846f0e1e 0x66c41c40c38186 0x3a437980c301da 0xfb41da89870dea))) (q (q (w 0x1c04237884510da 0x2d438487130176 0x20437d88850e1e 0x1c4c384841108de) (w 0x1bf4047805b0dfe 0x225a02dcb49005e 0x18fa040c41104b2 0x25dc141408f986e)) (q (w 0x30e1c080528177 0x2eea074c32510d5 0x167c2d185850a26 0x7443088296832f) (w 0xd8c11c86ba8337 0x2fc390421186c2 0xa0e13d835a8497 0x39417ac0bf10b1))))) (q (q (q (q (w 0xd7e4d486848643 0x4141b1c9a90bd9 0xed623780e88713 0x1416231814f032d) (w 0x18462af856d0571 0x3ac5c4827f0c6d 0x504225814884ff 0x125a0a4c087133a)) (q (w 0x2134363444b885e 0x1a8e5c586a28cc3 0xf72248c00d0921 0x39437a40a5814a) (w 0xe1c3b243dd81d6 0x1af61da874a8d4b 0x1a962ba86a50e91 0x9fa35fc5750ee9))) (q (q (w 0x1a9435e427f864a 0x15e44f985771316 0x15d41da87488d4b 0x21144a98798876b) (w 0x37c5a085ed1692 0x1af639c871d0df6 0xaec0ca80d7110d 0xd143a446c78572)) (q (w 0x1af635e89070aea 0x1af42ba8b49102d 0x1cd61948b1c8d7b 0x1bfa3b5c7550f16) (w 0x1cf23cec6f90e6a 0x250c39a47cb868a 0x1cd43e587c68e6b 0x144c2b3876b0f3a)))) (q (q (q (w 0xcc1818b850b3e 0x1a941da86bd08c6 0xed65bc8b1a8067 0x15d440b40338066) (w 0x1cac05f8bc28d4b 0x1af648380e50aea 0x53c18186bf032d 0x41235ec6bd08c6)) (q (w 0x104c1c386bf9736 0x1b5c3cc84c100ca 0x15e46168b490b02 0x1c743c586fb017e) (w 0xe1c5cd47358eaa 0x1a426084130676 0x15e461685810dce 0x1dd439587c5017e))) (q (q (w 0x1af439a89070aea 0x1dae2bc8a4e8e6b 0x15d460f8951102d 0x156c5af47358e6a) (w 0xc0c0cb859f0eba 0x1af439a8463029e 0x1742019c3b50066 0x4120cbca5907ee)) (q (w 0xb7c05f83b58c52 0x2ae4617859c8ba3 0x2d72314cbdd03ba 0x112c3ab46bd88c6) (w 0x24fc1d1444b8a16 0x2ee42c189d28e6b 0x160c19e479d867a 0x2c44295842f13a6))))))) (q (q (q (q (q (q (w 0x127a3e5c50b1642 0x25742ce47e7885e 0x152c04c81549073 0x16746188ae30a26) (w 0xa8415385671082 0x160413a843106b6 0x1fdc300822d13f2 0x26617e869f0eee)) (q (w 0x2c6c116c55d0895 0x2642a5c4e304eb 0x159c41c45c78b8e 0x118421882a1054e) (w 0x180617e846193f2 0x1a8a3fbc19d14b1 0x2fb2351c31901ca 0x1a5452c48398d76))) (q (q (w 0xe1c42288d9087e 0x2eac3de82008d2b 0x142c2b18585169a 0xbf414f47bd89ca) (w 0x1d9241dc16102ca 0xe54200476588f6 0x10060ce85d2872b 0x21060ce83870ba5)) (q (w 0x15ba089c113025d 0xdb22c8c2a10b22 0x313460843bb8776 0x13243cc4317862e) (w 0x31a2435cbeb0f3e 0x6542f684b9108a 0x223607289cf0206 0x2cba448c8c114ed)))) (q (q (q (w 0x156c314489788f6 0x18a6274827b0f0a 0x2102459c27d03c5 0x9a435d48bb899a) (w 0x14161818504918b 0x2aca288c5111555 0x116424349019686 0xd1a491c40b1223)) (q (w 0x240418a893f8492 0x24fe18d893e9203 0x802440c8810901 0x104c377494384d6) (w 0x1a7e34f8758929b 0xd241a182551679 0x2446207891092a3 0x257603083770ff5))) (q (q (w 0x29824c3c05d0f69 0x174174499980ba 0x26764368a9a85d3 0x121454d83df1875) (w 0x93c1a443df88de 0x8bc29449d985c6 0xa1c59545298b4e 0x19362dd864c93cf)) (q (w 0x291a4fec26b0291 0x147c5074a3f88b2 0xc9e19385ac941f 0x25445a1831517e5) (w 0x3945a043158ca6 0x30405c85ca92a3 0x293e06b8bca9483 0xbf41ea85b50505))))) (q (q (q (q (w 0xf5602d870c8507 0x29861e683cb092d 0x1bfc38687f70e15 0xe1c4d047f78df6) (w 0x29a62e48b429343 0x2364431c51f10c5 0x20464088b4294ef 0x1d62547c7731685)) (q (w 0x17c5664a9b9076 0xe1c41f8b7a9567 0x1dcc4f485c8956b 0x7f40fc889093d3) (w 0x26e620a89b8959b 0x27a21dcc57b0771 0xee2569c0e301b6 0x8dc0ef43b98362))) (q (q (w 0x7d618c81f495c7 0x11bc3ed84f10fc1 0x16c443b85b315d3 0x62c278879e9657) (w 0x27d2597c7950f32 0xcc5974b3d8066 0x2d0659587950f1a 0x11bc27880330e25)) (q (w 0x133442087090e02 0x21065958b410d4a 0x1ec437e88bb0f11 0x1f32420c8411683) (w 0x13ac52b8b5d885a 0x315c4208b2b167a 0xcc2758c1a967b 0x2cac59e880d0fb6)))) (q (q (q (w 0x11bc48c40339082 0x1cec61686d90826 0x1e8c2668069068a 0x1d643c487a50f22) (w 0xcc3d886fd0f5a 0x1c32019cb2b1082 0x317c620884197b6 0x2dee45d8708967b)) (q (w 0xcc59e880d0f2a 0x236455a4b3d9682 0x16402f8685108a 0x2ad61c38919090a) (w 0xe825a0c177138d 0x19444d483790cae 0x13341c381710f6a 0x314c2cf465180d2))) (q (q (w 0x5040388125036a 0x9ac4b387f315e6 0x5346068335010e 0x1744395812588c6) (w 0x104c06b86e70ca2 0x246441e84030816 0x1fb43ba874908de 0x1a41a289f30aea)) (q (w 0x1a941c384cd120e 0x2d0463145d198be 0x1a941c38b550ca3 0x7422e8c5d1165e) (w 0x204c12c85cf07ee 0xcc2e88c5687ef 0x16c45aa45d1967a 0x16c43288b2e8dcf)))))) (q (q (q (q (q (w 0x174401983870dce 0x16c41fb46518d4a 0x1c240b984c700d2 0x1944406880b0f2a) (w 0x20f2019c0330ba2 0x15e0718057071a 0x1ed41d384551111 0xe261c483f7817a)) (q (w 0x35c36c81250e3e 0x100c202840b0826 0x16c42378919107a 0x131c3d387590f66) (w 0x1e241a2873b00d2 0x1e443d18c210dfa 0xcc3d887af0f5a 0xc3c4794033967a))) (q (q (w 0x1c2092c6c70d2a 0x55c4ca809d008e 0x2ec451b823f046a 0x104c46088910da2) (w 0x120424284510806 0x15e436386950d0a 0x11bc48486ff050a 0x264384870b0df2)) (q (w 0x1ddc1c386fb0b8e 0x39443d40718066 0x1a143f789f8898f 0x15e434a812505aa) (w 0x11bc263878b050a 0x171c1c387950f2e 0x40c5778a58824b 0x28dc15c80d7032a)))) (q (q (q (w 0xa1446088911762 0x10c42148590898f 0xe243904429898e 0x20f420083670f92) (w 0x11bc48c840b080a 0xe260348387099a 0x1dbc26384311799 0x35c1c485790bbe)) (q (w 0x1ddc1c3846f107a 0x1d1a1c4c0690066 0xa142bc88970852 0x122c1c487710f86) (w 0x133420080690132 0xcc0388125070e 0x2f3421888908133 0x11bc41e80d7146e))) (q (q (w 0x202c3ba87c50af2 0x133403484010132 0xe1c0198071024a 0x1044146869a80e3) (w 0x295c38987090fee 0x11a451f409989d6 0x246448b80ef08da 0x25cc20889c7033e)) (q (w 0x1f243e6872104b2 0x1a420087bb0f86 0x295c1b38099165e 0x1c443584eb0c02) (w 0xe1c019858b0eee 0x1c2204cc5b100e3 0xfdc08241258dce 0x17b43fa88270e62))))) (q (q (q (q (w 0x1a54202840b0822 0xa361c38919107a 0x246414684111035 0xa142bc849508de) (w 0xe1c200806916ba 0xd244088102851b 0x19242fb896f127e 0x125434e869b0e52)) (q (w 0x9642e784f1080e 0x1fa4407880b1026 0x2cbc0928069051a 0x1c4595809910d6) (w 0x35c43340718066 0x49605a8bcd0133 0x1794146c4050cfd 0x191c347816f127e))) (q (q (w 0x17dc205886d0c2a 0x23c42f685f30bea 0x1f1c2378125020a 0x1fc42e388410ed6) (w 0x205c2698779103e 0x1a43bb872d101a 0xc52092c7990e1a 0x11a42fa83730c8e)) (q (w 0xaac0818acb08da 0x10443ed87c701ca 0x13ac411860114ae 0x1cb43868069024a) (w 0x207c3f880330eee 0x1e6440b84d3101a 0xa1449c412580e2 0x22843e38081016a)))) (q (q (q (w 0x104412c870d105a 0x2cac2d8882308de 0x1c44068799024a 0x25ec5e640338066) (w 0x23c434780b50bee 0xc4c45a4071890a 0x19c15f8484824b 0xe265c78102857f)) (q (w 0x7ec08384550891 0x10c4ae899712fe 0x211448986b10c36 0x1a2429182e305b2) (w 0x21f404086850d0e 0x1b142378411090a 0xafa021c4d304b2 0x2632083c2570826))) (q (q (w 0x121448c86850706 0x1a120fdc46f09a6 0x2d0c1a14257931a 0x92414642bf927e) (w 0x5bc49184850bca 0x21b4495888b03a2 0x134c31f86430c8e 0x194c40c82be82df)) (q (w 0x101420582570bca 0x27640fdc46f03f6 0x21b40ba83c484af 0x18fc323816f108a) (w 0x5be034846f09a6 0x1f143e4872104ae 0xd9c03480db01ca 0x95e5a4803282eb)))))))) (q (q (q (q (q (q (q (w 0x1fec4cb848f03a1 0x197430a841104b2 0x1ddc02d428d8d62 0xf163458484857f) (w 0x319a200c05b0065 0x16402f85c90b96 0x2334635878b00e2 0x211443683ed0d62)) (q (w 0x1a3c34286890c92 0x1c7420884cf090a 0x1e3c3aa879f0df6 0x11bc2bb879b0f2e) (w 0x1ea416a80808853 0x202224c46f050a 0x5d41c4448f88de 0x123c389817580d2))) (q (q (w 0x1d3a247c4a10852 0x24a403486f710ca 0x10a422487830e26 0xb54247828508de) (w 0xafe01982bf08c2 0x1c2c38780430de5 0x10c39044298e26 0x96441687c50f92)) (q (w 0x1a41c4404386ce 0x10a402181748893 0xafc200404386ce 0x3944e1417584ae) (w 0x35c04742bf8632 0xd2437b8a370e8e 0xa1423082d51252 0x1c2403482bf0f86)))) (q (q (q (w 0x9643b8857700b6 0xcc0ba87951026 0x96415f408f84ae 0x5d63ca80691026) (w 0xf640db89290d85 0xc7415d82b90e8e 0x1f0c1428659061e 0x16c384806902ea)) (q (w 0x1e5440984d304b2 0xcc2bb87711016 0x1124346417584ae 0x24c436180cb162e) (w 0xae406b81b71252 0xa1415d8a5114fe 0x1e2a15fc05b0aee 0xc3c15f80430632))) (q (q (w 0xe2215fc0330942 0x10c3c5840181ca 0xd9c21486fa8087 0x62c103878a891f) (w 0x123c0218069135a 0x81e38184288087 0x206c398816f03f5 0x93c06d87f5104e)) (q (w 0x1a432c838904b2 0x29a20b7c5a5040e 0xd1c1a188cd049a 0x1a3c3428649108a) (w 0x1c4242805900be 0x1c7437d818b0822 0x1e6c3c787550f3e 0xafc021828502de))))) (q (q (q (q (w 0x15dc250805b092a 0x10e12b81750066 0x3941878a290f75 0xc4478a5d01ae) (w 0xdcc1bb884510da 0x121420389150d0a 0x104402d870100d2 0x1f743f0846f0b4a)) (q (w 0x16cc3c687d10fb2 0x2382038c0430066 0x11bc51b848501ae 0x1d842bb84611252) (w 0x10043dd416f8c02 0x1c04208806902de 0x16c300878d0fc2 0x1c601980710086))) (q (q (w 0x5be2d885c700b5 0x21dc3eb860100b5 0xcc021816f00e2 0x10e0698a328067) (w 0x1f2a038c52b14a5 0x15cc3d0416f8b62 0x7ee26a8aa682eb 0x12ec29589bf12d5)) (q (w 0x90419b4207896e 0x144c18085a284af 0xcde12d8934857f 0x78a1c4c5750ffd) (w 0x1ffa200cab900de 0x260415c44078a16 0x12fc0b1860a8853 0x14842d644618912)))) (q (q (q (w 0x13241a5448f88e6 0x40c01080fe8697 0x68c1c685d28043 0x93c17284f68347) (w 0x134430189e2897f 0x40c004803b007a 0xc5c2f680a50042 0x8607284710cc2)) (q (w 0x19d201dc3010655 0xe9a01ec18d1446 0x15d433240a588a6 0x18843508508862f) (w 0x13462078a5e898f 0x48a27bc4d90935 0x11c4376450985c2 0x148e05480f68a43))) (q (q (w 0x41406b80b50b99 0x65444345918206 0x171e27089cc8b5b 0x9c655c82711761) (w 0xf2e1d483cb0a6d 0x2fc07f82810bd9 0x14de2ec8a128503 0x16e428dc51b0aa5)) (q (w 0xa8c2cb82c51192 0x211421f87ab0542 0x25dc4c584810d0a 0x2c842bf8b7708a2) (w 0x12b453682b48aa7 0x23c15c85770b02 0x3e405783b30aee 0x13c4b583f91642)))))) (q (q (q (q (q (w 0x3c43c9408f97a6 0x1c1c2cbc7ab095b 0xe042a98bd3011e 0x3e405783ef01ae) (w 0xfe4590837f086a 0x13c4b583a9001a 0x3cc19f80b10152 0x23e271899e801b)) (q (w 0x2c32057c5710cc9 0x5431e40f98a16 0x12722a9c16702c6 0x12760b381610a16) (w 0x20622e6cbe5154d 0x11bc33745cf95da 0x174600a800f0032 0x3bc05180e30011))) (q (q (w 0x40c4ad811902ee 0x17cc3448349020a 0x1a412c828d0c8a 0x130426c86630cca) (w 0x15dc3b68553177e 0x5400780190ef2 0x1be43b3816702c6 0x64007866f085a)) (q (w 0x10b43414009802a 0x59400c8b770147 0x1db40b18015001e 0x35c471876c81df) (w 0x1cdc23a85790bbe 0x6433e80ef065e 0x1d842088015001e 0x39437c40098012)))) (q (q (q (w 0x3c337800911be 0x262e880150032 0x19f2077c31f0b51 0x964557411983fe) (w 0x26004877082cf 0x1a7c15180d10619 0x7f40b0816503e2 0x8f429a41658eb2)) (q (w 0xa820bbc4bb096a 0x1cba0f8c2850bb2 0x1c6c2d541fd8822 0xc362b9866a851b) (w 0x114422d88f70869 0x15dc27081768ba3 0xec41b5836f0a72 0x10b455445df8012))) (q (q (w 0xec455b85df0d06 0x177e00483b70756 0x1364332803313a1 0x177c1b5836f0376) (w 0xedc1d583b1156e 0x642300c5770012 0x26cc0fc8a3508c2 0x7447b8b8315ea)) (q (w 0x10d200ec2850aee 0x1744232895b02f2 0x5da0bcc1150b16 0x11862bb803309b2) (w 0x7423081790cd5 0xdac1b785390c02 0x1a342ef866300d2 0x2aa455b836906da))))) (q (q (q (q (w 0x241db83ab0762 0xec455b8aa90146 0x7600483b70756 0x15dc0bb84d9062d) (w 0xdbc29c842d0d06 0x2adc00e86b306d6 0xedc1d583b11552 0x2e42df401d8012)) (q (w 0x5e627488b28147 0x74218bc06b115d 0x115c24344618baa 0x85c2f345bf8816) (w 0xac22e8c1ef041a 0xfd404b44af895e 0x16dc58743f5813e 0x125a2f3c5790bab))) (q (q (w 0x1806271850d8a1a 0x180e12c84d50b99 0x182e0ce8387128d 0x18f623684051205) (w 0x4ae4bc8bbd0255 0x1946487828b0401 0x6ea2e2c0690b89 0x2b4093404d809a)) (q (w 0xef41bc40ad8152 0x13de24484f686f3 0x187a32cc0691231 0x20cc1aa466195da) (w 0x1eba33fc4850cc7 0xfac342468b8ae2 0x1a56558863e87d7 0x1ec434fc1ff0df9)))) (q (q (q (w 0x1ec2350c7b900b6 0x1b9e3db842d00b6 0x1b9a376c7b91636 0x15e4376803314f6) (w 0x16b431446e78f72 0x1574072844b0f5e 0x1edc3c284e90dfa 0x11bc02d87b1085a)) (q (w 0x1e8c35087a50b66 0x308a225c7b90dce 0xcc376805b16f2 0x112e3d587b90896) (w 0x1eb220ec41d1871 0x16b6345844b8896 0x1102314ca570f45 0x25a43d746a192be))) (q (q (w 0x1d34342886d0ae2 0x133c1d246e78896 0xc3d7837700be 0x21b41f6891312d2) (w 0x1e9c3428687108a 0x114c22b84110f66 0x12141d2c44b0dce 0x1b9e20887ab0dfa)) (q (w 0x13344cd82ff0955 0x262420b88ac85ff 0x1bb6271868a8957 0x211422d84031609) (w 0x1474220871f0aae 0x17a41c389790dfa 0x1eac23780e90e76 0x1d6459286290f62))))))) (q (q (q (q (q (q (w 0x13a413d85b70896 0x18a2074c44b0d16 0x2c1c3d888bb0dda 0x3a43c485b70896) (w 0xbba074c7ab0dfa 0x53c2abca0504d2 0x11bc373462992f2 0x1eb407487b70f56)) (q (w 0x9a435d8ad881d3 0x17c02c897e8dcf 0x1b9e2da86e68ddb 0x20e238dc4750909) (w 0x14a42d547498b6a 0x1d3650889a68a53 0x14d23b3cabd086d 0x136c5a6476f8482))) (q (q (w 0x25d44ff47758912 0x3040514779918e 0x1ea62b382b88147 0x83e162820f182d) (w 0x56c49041db83b6 0x56e0c181b109c2 0x1ebe38380bf0e4d 0xfbc28d47b98f56)) (q (w 0x9942d7875b0752 0x13a42fc856b15ea 0x109c47f451b8aee 0x57c12082c0884f) (w 0x2a120afc57b036e 0x2c451e475b858a 0x28f2055c0ab0eb6 0xb241668a850152)))) (q (q (q (w 0x12242bd80ab0ade 0x32c15240ab850a 0x8040c484990432 0x641428489036e) (w 0xa145c9475b8156 0xa923e5c57b0eb6 0x8660c484990432 0x1f2c10c8a350401)) (q (w 0x64055875b096e 0x2ae14284890af6 0x58400480f90f05 0x5860ae875081f3) (w 0x5a07cc0f90f0d 0x15bc21189d30a1a 0x25ac02782c1059a 0x2c0c10082850966))) (q (q (w 0x15ec2a984890486 0x19d41b442198a56 0x151c52b42a58936 0x6e41528aa1092e) (w 0x2ac24482190976 0xa9210cc57b0aa6 0x12d40dc836b031a 0x154c0558489096e)) (q (w 0x7433642c18af6 0x636152818d0967 0x1b54027815f13b9 0xa14244818d0372) (w 0xb042bd85530156 0x1e0a055c2c10432 0x964210415f8012 0x2ae26c80aa831b))))) (q (q (q (q (w 0x8662c483b30a69 0x18ba152c1f90a69 0x12ca160c3290bb2 0x125a063c0c7019a) (w 0x15cc40440cd93a6 0x143614588c88767 0x11f2317c0bf0209 0x25fa1d6c3a9075a)) (q (w 0x169a23ec9990ec6 0x232117c5ab045e 0x12740af40098012 0x127626d8c3c811b) (w 0xa0a26dc32d119d 0x34c01e42839076 0x16ae2bc8a72807b 0xb02038c4d700e1))) (q (q (w 0x243de42c1865a 0x8460b182108013 0x131a282c5b50a09 0x13344d044c789da) (w 0x19b6264886289db 0x51236acb9d1799 0x132453b4145829a 0xf2e1e983ca8eb7)) (q (w 0x17121e9c3830c79 0x132459945c5899a 0x1e1df80068c7b 0x13f2103c57b040d) (w 0xca45db43bf899e 0x94e172825289fb 0x15ee2bd85af12e1 0x1aac1d384770a51)))) (q (q (q (w 0x16be0f78a308a53 0x13a4355c5b70b01 0x1ef62b988248f07 0x20323e5c3290571) (w 0xe4403847d19176 0x15dc2448601002e 0xc6454f8b4680e3 0x1fb62b887c48723)) (q (w 0x61c1be85690935 0x1fde5cb82008fdf 0x1fda408cc55119e 0x20423fbc56b0516) (w 0xe82408c2bb0516 0x1d421bcc3a306f2 0xc6421e48398b56 0x97612e88aa887b))) (q (q (w 0x2b1a41dc4d316b5 0x132c52d484185aa 0x1936326837890c7 0x20e2432c96b02ed) (w 0x280241cc0d701be 0x236c02848678996 0x16dc424486b83c6 0x81e0d882069093)) (q (w 0x1b8446a83f90095 0x6c42b5828b10ba 0x17dc347899c8097 0x13c47d48778bda) (w 0xfe4045824112d6 0x25ac0dd408b93ba 0x22b621688248377 0x153a457c98b0901)))))) (q (q (q (q (q (w 0x261c082454f80d2 0x11bc11748b381fe 0x231e0ce8b34845f 0x5a44c18ae509ed) (w 0x24ac0e78b4b032a 0x250a464c0691226 0xc740f6427784ee 0x36c23e8b0883db)) (q (w 0x4141aa8a4907ee 0x1eb43d387b30ec6 0x234411743f780d2 0x222c4ce422f927e) (w 0x12fa467c63f0c8e 0x116c5fe416d82da 0x232435744bf85ce 0x1044590851d16a6))) (q (q (w 0x255a464c4d504b2 0xe963d6846f074a 0x2a7401181a7038d 0x18345ed88b3045e) (w 0x2e0438240018002 0xc37680010f12 0x10141d38653134e 0x242c44588cd090a)) (q (w 0x115c32485f70c32 0x1b3c36486cd08a6 0x17e428e81d915e2 0x1e8c1d287b709ba) (w 0x1d643d58bdb08de 0x1bf422587a70f66 0x128407487a50f5a 0x10141c189188003)))) (q (q (q (w 0x112c244868a8007 0x9427640018002 0x17b432b83f7020a 0x102c20289a900d2) (w 0x1e2403484cd1232 0x8e3d6846f0dfa 0x116c35980b30e3d 0xaf41be8a6f035e)) (q (w 0x20443fb8b9f061e 0x1eb43ac8ba1129e 0x9f449240258896 0x1acc20981870db2) (w 0x35c07a80f31206 0x138c3d6846f004a 0x1cec06f8520804b 0x1e8c3db8023004a))) (q (q (w 0x1bf43c881ff074a 0x1ec407487a50f5a 0x63d585ad0002 0x1e8c3d8869f0f55) (w 0x1e9400085790aee 0x121a000c7ad01d2 0x1212011c41108b6 0x20c42d04025880a)) (q (w 0x69e02481be81d3 0x1f20dfc58705a5 0x22c44fc407d879e 0x8be2ec8000838f) (w 0x2169c75f0d79 0xc64463438385fa 0xf3e2ba8000874b 0x2ab21fbc0cb06dd))))) (q (q (q (q (w 0x10b4417444b8196 0x265458085e70a43 0x161e2258815050a 0x15e4142846f0d8d) (w 0x3004021881d102a 0x28dc0da88250b0e 0x15e4142832d1476 0x11bc443881c8b0f)) (q (w 0x29440dc82c1104a 0x6542c381f10896 0x205414288390f0e 0x1a44b041f18e2a) (w 0x1f2c4d9846f016a 0x15e441c881503e2 0xa1438a87a10f0e 0x2c0a0f8c8090f9e))) (q (q (w 0x19fa26bc48909ae 0x16dc417846f0822 0x7c43d0881501ca 0x17045f145878e2a) (w 0x3943c3846f0956 0x11c433f45a18e2a 0x2c1c2d0882e8b5b 0x1e8445d88250b0e)) (q (w 0x20240f888150e2a 0x28845a782a683e3 0x16862b9881c8b0f 0x18360d88a8d16ed) (w 0x206a2abc55712f1 0x279c150468b8ae2 0x2a0234fc0d105f6 0x213454046b395aa)))) (q (q (q (w 0x147441a46d98bda 0x1c7e22d8af68dfb 0x149c0d082270461 0x4f2113c3231152) (w 0x209ec1bd1662 0x289400042318ae6 0x12402382b68e77 0x1e1e56780008eb3)) (q (w 0x16d414182fd038d 0x10d42488112838f 0x4bc2b2844d05a2 0x6d404282448227) (w 0x4be0c28230810b 0x10cc27b41b58f9e 0x61402d81b50507 0x7620dac7c10506))) (q (q (w 0x16dc29a428390da 0x12641bd851885a3 0xbf626c848909ee 0xbf2226c8430001) (w 0xffc47a42fd831e 0x12460f786a90a6a 0x11bc24282830d09 0x1f3420885f90a3a)) (q (w 0x122426c87c102de 0x8f417742838f86 0xc5c248807b177e 0x17ac39e872104f2) (w 0x25f438d86930db6 0x11bc20886cd1116 0x16dc0da87cd03b2 0x1f3c3ae8577180e))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c2fc851d0506 0x1f0424e84d90912 0x151c097849880f7 0x17e414187cf0b72) (w 0x1ec26c84890f86 0x1ee26c85770b02 0x2bc2097c2830899 0x1f0c2fc851d08de)) (q (w 0x6d63e084d90912 0x104426a8b130ff5 0x136424485f90a3a 0x80414382a0889b) (w 0x1f342968b031356 0x1b2c48986b1089a 0x1f0403481d90d92 0x116c39080d10dfe))) (q (q (w 0xa0c3e7875d036a 0x12243e185f90a3a 0x4bc03d878b09b2 0x19c449f862080f7) (w 0x21b4323852913da 0x17d443b840b1196 0x41445085ef0bda 0x87a097c46f00d2)) (q (w 0x14a20dac93f174a 0x233c436888b145e 0x172c0da863f0c8e 0x4bc06080b90b92) (w 0x1fe4404846f18c2 0x14e428e84a11056 0x426c84890bf2 0x81a097c7a10156)))) (q (q (q (w 0x3e438a812f0fee 0x3e624484d90486 0x4be0dc8c491631 0x6a0dcc0ab0461) (w 0x6e407c4207884e 0x87e464879281f3 0xad2121cb8116b1 0x7bc24485770432)) (q (w 0x7ce05582fd03e6 0x7bc0f98c250965 0x17e4055824305fa 0x86607c84d90912) (w 0x12242bb83a910c9 0x86400580f909b2 0xa0e1f9841e8017 0x1364244800b1145))) (q (q (w 0x90a005c21901f2 0x1c1c403821f0912 0x1ec055800b00b6 0x2e03d800b02de) (w 0x5bc07cc5730fc5 0x179c00580ab0002 0x1ac4226421980f6 0x87e36486cb1226)) (q (w 0x2ac000805b01f1 0x2e005807b0faa 0x2c6445181f30761 0x122416889dd0752) (w 0x2c942d9815f09b2 0x260c097896a83e7 0x7cc0db85310482 0x6de23784aa825f))))) (q (q (q (q (w 0x1364244812f0bf1 0x4be005807b0432 0x4bc26c804b0c19 0x2e03d82190016) (w 0x1ff4025c05b0b71 0x2c0dc8814825f 0x16c3fe41b980f6 0x1ec00580ab0372)) (q (w 0x1ee2b988148017 0x90a055c8750901 0x6c42bb82b90ad6 0x201c26785cc8373) (w 0x4bc02d87ff0faa 0x83428b412f8b72 0x4bc515829f0862 0x83c123815f0b72))) (q (q (w 0x15dc0d8815f069e 0x277437085630ad6 0x1474120876f0752 0x2c52b81b9061e) (w 0xd4404d412f89c2 0x284a04dc977042a 0x26c1008193058a 0x1bc62c80f30152)) (q (w 0x2ae40ee81e3008e 0x295c0d8815f025e 0x2c9c3b783ff0d52 0x9044ee86e10ad6) (w 0x1be270800b0372 0x16c38387b913bd 0x6e4187812f8b72 0x295c0af834f048e)))) (q (q (q (w 0x7ce2bb81b109c2 0x2b40f9804b0fa9 0x64c2e380950126 0x2ec4bb80a9150a) (w 0xd3c06b899501ee 0x15dc0d884e114ae 0x12e0dc815f041e 0x1b7426780bf1371)) (q (w 0x1c043f087d90e46 0x26cc0938001025e 0x154015806d0052 0x4ec62d8bb117fe) (w 0x83c02580f3027e 0x6c40af8247069e 0x35c1c0830f14ae 0x15dc27081b9009e))) (q (q (w 0x12e58585b88053 0x12c0ab40939556 0x26c27e81930126 0x774200836b01e6) (w 0x6c40af80291572 0xfbc1d481b914ae 0x13c270896b07f6 0x1bc4498a8910ba)) (q (w 0xa6270800b0362 0x1fb2025c95f087d 0xa43e7804f8016 0x3141fb8a2a80df) (w 0x12e42b58093835a 0x14741238317096a 0x303c29f85450db6 0xefc3388620812b)))))) (q (q (q (q (q (w 0x26e27f824d0a76 0x12e42b581b30125 0x26c43e851d096a 0x133c3e48367012a) (w 0x1ac434283ed10da 0x104423784850d12 0xe9c3da843e8127 0xe744ea837308aa)) (q (w 0x244c04983811566 0x1a14343884507da 0x1254390846f090a 0x13840af857700b6) (w 0x1f1426787c906ce 0x1bfc3e684110016 0x24e0148bf50f76 0x1f0204acaed11f1))) (q (q (w 0xa43e1806f0126 0x1be466847c8053 0x24e3e2803315cd 0x1f0204dca1703b1) (w 0x24e00580290126 0x1f62056c2e50c41 0x269456d40bb8ae2 0x294451380f512ee)) (q (w 0x15c43954127850a 0x4ee1968a3a825f 0x1c4c3cf80f11025 0x1616a8004827f) (w 0x206c09f803315bd 0xa4005881b079e 0x15cc02d8714827f 0x7ce2b887a080b7)))) (q (q (q (w 0x176210ac0f10001 0x4ee14286c30276 0x44a10cc0df0b59 0x1af40e5877d07b6) (w 0x1ee42d9830308c6 0x44e05a87d51012 0x116c37a814f0de5 0x72e242848708e2)) (q (w 0x15d43ff80330b41 0x7ca121c0290016 0x7ce3c987970066 0x11bc5288a4f144d) (w 0x4ec58080cb003a 0x263c040401d850a 0x268c23784111142 0xcc142815f003a))) (q (q (w 0x1a244a587008277 0x13ec2378485003a 0x4ec38587150822 0x7cc01985a502be) (w 0x740788706803b 0x2c121800103e6 0x7609f80930052 0x2052049c5711015)) (q (w 0xa43fe80930066 0x2ffa00ec01d0016 0x83c4498a850152 0x2ed41dc82850a92) (w 0x2a603482c28053 0x202c5a485711029 0x146a09dc01d0016 0x2d2400e413f8a5a))))) (q (q (q (q (w 0x23c2027c04f0f9e 0x2c1c00e41f380ca 0x2c0437b89948487 0xa140688af51496) (w 0x1f8c00580ba853f 0x7412185b70b62 0x1e4c0788230856b 0x8c609d800b0e0e)) (q (w 0x32c006857b0c61 0xa40f1804718b2 0x56c1dc8bb50eda 0x13742bb8001050a) (w 0x90c2db85b10276 0x3602781b1003a 0x3d40dc827118b1 0x1db4382874501e6))) (q (q (w 0x13c0d8801d09ba 0xad409d800d0a12 0x90c2d888090462 0x27840bc400d803a) (w 0x17b43428aa30de2 0x11bc0d884df0e0a 0x3438a85770aa6 0x90c2d8804f09ba)) (q (w 0x292a014c13b003a 0xa7c093844b0132 0x154c23785b70016 0x1e84034813b0aee) (w 0x137400687150052 0x7412185b1009e 0x16c4005881d079e 0x15cc014c01d0486)))) (q (q (q (w 0x2bd40be813e8133 0x4ec005829f1706 0x154c12185b70b62 0x13742bb804f050a) (w 0x35c514401d803a 0x116c537830f15ee 0x264000801d025e 0x2c006846f0052)) (q (w 0x1aaa005c04f0276 0x10ea006c57709ba 0x9840ee401d88d2 0x151c24c4029835a) (w 0x2660688932809f 0x13dc1bd8b750b0d 0x614093c4890932 0x16341048348825f))) (q (q (w 0x17bc2fa86c10c8e 0x6142c3413b85ca 0x5e62b8871482b7 0x11bc1e241b197ea) (w 0x1c24383800b0822 0x5e20d8c1b10e02 0x15dc0d88713136a 0x16545ba41b189c2)) (q (w 0x56c1bd84990a8e 0x12245908b71030a 0x2f4c27081b10e16 0x16c00041b18e12) (w 0x1d4a02dc7070362 0x12da0d8c585051e 0x6e6028820115c6 0x3062118c8e90e29))))))) (q (q (q (q (q (q (w 0x14e42dc84a10ae2 0x9c626c80328487 0x72c37a82831459 0x2c4444585c106f6) (w 0x13e43668247149a 0x11bc04d81d912da 0x18cc50e851d0e02 0x122400582a91642)) (q (w 0x104429c857709b2 0x1c2402d86fb09aa 0x26c35587128137 0x15dc26c86b50e2a) (w 0xcc0bc409b8e02 0x1c1c02d809b0e16 0x24740ca88708137 0x2dac23786c91216))) (q (q (w 0x1c1c2b8870b0632 0x72e04d87090016 0x20ecc66709ed 0x180c38942838542) (w 0x2c8428e8b250b62 0x1c2437d870b0e2a 0x2c18c81cb00b6 0x118c393409b8136)) (q (w 0x12340198706851f 0x72c38a805b0136 0x26e49e853c80b7 0xe420e5c0e50415) (w 0x441dd420b85ce 0xad65d387a0853f 0x2c088c8050221 0xb465ed878c8587)))) (q (q (q (w 0x1c629589d300e1 0x82e393820b0fa9 0x1e32172c25910e5 0xb9c39342b5856a) (w 0x12b43fe42e78faa 0xd3e04981f085fb 0xd4640580f10f2d 0xbf440388c90fa9)) (q (w 0x30ac59c436b80b6 0x1b2431c890b0566 0x39418c8b470d9e 0x762159c00b00b6) (w 0x24a0ecc4d90912 0x147444642b38566 0x1e5403483190566 0x2c02d87fd0fae))) (q (q (w 0x2dba159c81309ba 0x2dc40c28bf7058e 0x56e24484d702b6 0x43b884dd0126) (w 0xace40982b30aee 0x204c1598b491029 0x5a416a85868567 0x135412c84610242)) (q (w 0x1e54019827100d2 0xacc00587fd01ca 0x48602d87d70002 0x2f02163c489124d) (w 0x32c51084b30366 0x2fa4515892901a6 0x277c05a8a2a873b 0x22e2131c24704c6))))) (q (q (q (q (w 0x98c18b84b31082 0x2fc4372839d0306 0x15dc09084e10632 0x3943eb87710002) (w 0x14e4005805b0ffa 0x90c40a41218566 0x12ba090c2b30242 0x96c2304243832a)) (q (w 0x1364138834e84c7 0xace000812109c2 0x1ad40b481270125 0xacc2c0833f10f2) (w 0x4090800d0aee 0x12ec04584b6862f 0x1a407282430117 0x1224049424389aa))) (q (q (w 0x98c37281510486 0x204c03484d5062e 0x21e402d80e5001a 0x16042e08747067e) (w 0x2c09082b30aee 0x16042b888788127 0x484159833f0aee 0x90c097880a8487)) (q (w 0x400680930f2a 0x24e09082b30d6a 0x486000800d025d 0x34c06581b30965) (w 0x28840af85371782 0xa60af80290bb2 0x22a049c0930ff9 0x1adc0a886191586)))) (q (q (q (w 0x14043df853f0dc6 0xc8c3a2847308d6 0x16a442a80ef0b4e 0x5a410f841109aa) (w 0x14740f88127100e 0x13645928b210b66 0x70407880690912 0x2c15483670aee)) (q (w 0x4006809300b6 0x2874435408b8f26 0x12cc0fc82610ad6 0x34445b85370542) (w 0xa40c1815f05f6 0xa62bb800d09c2 0x13845fa81210385 0x1d0c417408b8116))) (q (q (w 0x15c438f872a81e3 0x484014846f01e2 0x400684e117ea 0x16c045800b01ca) (w 0x1a7c36b40298126 0x1a4c1aa871d0e72 0x17b4342830f16ce 0x11bc2e08805051a)) (q (w 0x340af86b503e2 0x24c04580e50002 0x3c6005805b0052 0x2d9c2fb868f0905) (w 0x22c00580e50826 0x2a5a090c09300b6 0xd5436b843b05f2 0x1a3c34285f7108a)))))) (q (q (q (q (q (w 0x57c090868b12b6 0x136400580e5001a 0x3c413881f10afe 0xa4049805b0116) (w 0x6dc36941218002 0x10442d6871705f2 0x340af871d0e62 0x3c42bf800b01ca)) (q (w 0xa4049805b0116 0x116c16141278002 0x3c413881f1024e 0xa4049805b0116) (w 0xc3c50f41278002 0x484249892e825f 0x2714097835b041a 0xa8432f856d1652))) (q (q (w 0x49c17d80d10132 0xa407884d90afe 0x340af808b01ca 0xa6000805b0016) (w 0x22e243895b1299 0x24c2f6835505a1 0x2c02d80e50052 0x24c02d800b100a)) (q (w 0x16e40ad813e8133 0x16044b8855303de 0x344014857709c2 0x3c60008093092a) (w 0xb3c0df41218132 0x26ac1008423050e 0x2c84319852d00e2 0x1db4256848909ae)))) (q (q (q (w 0x16c00582a90aee 0x48426e80930002 0x49e24a800080e3 0x2097c0290fa9) (w 0x1e4c049802906d6 0x1c6090807102b7 0x4fa090c8c900b5 0x15dc3c281ef03ee)) (q (w 0x4fe04980710002 0x409f80d112e1 0x13c590413f80e2 0x16040498489030a) (w 0x13e27085770002 0x16e209fc071027e 0x2f3c25d415f8612 0x25c40d682370a62))) (q (q (w 0x57c15041ad81a2 0x6b42b580d102bf 0x15dc00085810052 0x6b609f807109c2) (w 0x57c0dbc0d10001 0x24c0d685f90ad6 0x15dc00085810052 0x1c609f807109c2)) (q (w 0x2c8409fc86f0959 0x1c418780930002 0x57e005805b01e2 0x12542568a151345) (w 0xa402d80f10126 0x6b6000851d0016 0x27144e780e502b5 0x1340ca8143029a))))) (q (q (q (q (w 0x2f0416583ff07fa 0xce412b876f13ba 0x57c12081ad0912 0x3c4038830f0aee) (w 0x2c154802900b6 0x13426c813e809b 0x1c418780930002 0x136005805b01e2)) (q (w 0xa7a09fc8570c01 0x4120a1c207002e 0xf4405a814d138a 0x108c0a18601027e) (w 0x16c2bb84890ea6 0x13400582a90672 0x4143802901e2 0x1c416582cd058a))) (q (q (w 0x50e2b88350827f 0x2d1c36785f7027e 0x428e852b04ae 0x13400582a900b6) (w 0x4bc014807101e2 0x1345908142809b 0x24c078805b0002 0x21bc00084951012)) (q (w 0x16c0058071061e 0x115457b404d8126 0x82c404407188d2 0x48428e880702de) (w 0x12b43ea87931642 0x402d800b0132 0x26602680290126 0x21ec391845b0fc5)))) (q (q (q (w 0x1a1408184850732 0x201423781110bda 0x13c3c281c301ca 0x16c014804d0016) (w 0x13e04c85770126 0x3c63ea80c90fc1 0x4be2f68b2301fd 0x39440281110c7e)) (q (w 0x11cc18a413f8632 0x1a1448884850bca 0x50e15483670c7e 0xdcc30d86ed1259) (w 0x95412682d908b2 0xd9c4558343062a 0x213453884cf0552 0x50c4368a5d091e))) (q (q (w 0x28420adc3190822 0x1bb41c7810306ee 0x222c48889a70c9e 0x190c32389130be2) (w 0x29c42478a5d02b6 0x10440a1884d10da 0x1ffc4018807099e 0xaa41b384a1027e)) (q (w 0x324398413f8632 0x2c078813f0e4e 0x134014809300b6 0xa42dc82c7009e) (w 0x13842bb80010b02 0x52a014c04f0132 0xab41588745061e 0xbc1c4404d9502)))))))) (q (q (q (q (q (q (w 0x13e014805b0526 0x10bc58885931649 0x160c59d4093809e 0x8f45e740998846) (w 0x3c629a8b5702ee 0x6cc1d884250361 0xfe429889830402 0x1e4c3ba818701e2)) (q (w 0x2c942d987d51192 0x1364244876d0aee 0x1ff40b788071642 0xa4149802f009e) (w 0x4c43c940f180b6 0xda431a81b30cba 0x65416781b1009a 0xffc29889830402))) (q (q (w 0x2c2bb83fd07f2 0x201c2088b210eda 0xa4c01787fd02de 0x272c33a805b0052) (w 0x10ac1b8848909b2 0x13602780f109ee 0xa442d982f10b3d 0x6ec09080130faa)) (q (w 0x2c15485770f26 0x16c0148293005e 0x6e2009c4d90912 0x4c15280510a06) (w 0x13455b85830132 0x24c07881d91396 0x1ff4590816f100e 0x1db4027848909b2)))) (q (q (q (w 0xa4149802f0aee 0xdcc4d3401380b6 0x2614367402f92fe 0xa62b98028809b) (w 0x3fa027c0131012 0x16dc2ab40518db2 0x11bc4424093829e 0x13c02d800b100a)) (q (w 0x4c01488150822 0x2d1400687e28133 0x3940098815105e 0x264005805b009e) (w 0x32c3b4400b8052 0x2a041928b98801b 0x1d409e82b88027 0x3d458a8bb11362))) (q (q (w 0x1d544908a4b1366 0x1fca014c5790016 0xbec000404f84ee 0xebc2e8849880b7) (w 0x2c58784e30aba 0x266164858880eb 0x1bec0c583870d41 0x1e642f387930f16)) (q (w 0x116c2b887970016 0x1e4a078c71d0f2a 0x48624687a10066 0x15642a883f308bd) (w 0x138c3ab850b0dce 0x1d543d081210f2e 0x24c39c41218b6e 0x179c3c587930b82))))) (q (q (q (q (w 0x48407887550f2e 0x1e4a078c1210ae2 0x1e540058799085a 0x29e2078c0f10f3e) (w 0x217c37d404d809a 0x3040804121816a 0x23141ae410180be 0xb840db413186c2)) (q (w 0x4f63c6858b056a 0x191c445818b0d25 0x1a3c2368692827f 0x1c42fb813b116a) (w 0x1e2c07283110242 0xd24187822314a2 0x1c7422d813f0686 0x4f40688b170df6))) (q (q (w 0x3c43c6879b0f1e 0x292a090c0010f26 0x35c072878b0af2 0x28a4000413b81e2) (w 0x121c1e18120827f 0x4f422d8573023a 0x17bc19880f1016a 0x34438e85f70d1e)) (q (w 0x2202068c5730002 0x40908a2908ae 0x3943c5818b0ae6 0x1e4c06880ff01ae) (w 0x3463d086fb016a 0xa8208ec2890001 0x843c58285000a 0x437d8b3f08b6)))) (q (q (q (w 0x1424078878d0f1e 0x16078878d0e72 0xa2010c9a911e5 0x1e2c4e28285029a) (w 0x1e340c5845d107a 0x2c3cc838701e2 0x1bec09d86fb0f26 0x1e4c00285730002)) (q (w 0x1e8422d871d01a2 0x4ec57f8792800b 0x1e4c37d81750002 0x2002c00501a2) (w 0x16d415f40298d86 0x48605f88e681a3 0x209dc17d0001 0x20dc000413d8546))) (q (q (w 0x52e17680008287 0x3520adc2a70001 0x32c00040d58526 0x34e06980008197) (w 0x20afc1830001 0xa64000416f850a 0x5de14d800082eb 0x20bec2870001)) (q (w 0x614000418385e6 0x6260c48000830b 0x64a0c5c293031d 0xa74000418f8526) (w 0x6b618480008327 0x20d8c3070001 0x26ac00041b39326 0x6ee49080008373)))))) (q (q (q (q (q (w 0x20dfc9b30001 0x24a400041c38c62 0x7c6525800083b3 0x2103ca370001) (w 0x2644000420b9446 0x87e5458000841b 0x2111ca850001 0x2bd40004237950e)) (q (w 0x90617c8000847b 0x2121ca510001 0x22fc0004257860a 0x316062800084c7) (w 0x2138c2930979 0x2e0c0004285914a 0xa264608000850f 0x1112146c7770001))) (q (q (w 0x2cdc00042918526 0xa6e36a80008533 0x2086c10d0001 0x2e74000429d975e) (w 0xa865a88000853f 0x2151c29316f1 0xa4c1ea42a59456 0xace5668000854f)) (q (w 0x215ac8910001 0xf400042bf8b22 0x23e149808e807b 0x2161c8b90001) (w 0x31c00042c18582 0x10e0218000818f 0x2089c2930225 0x112c00042c58b0e)))) (q (q (q (w 0x71e0e38000858f 0x2164c2fd0001 0xa4c03a4001801a 0x3d4079866e801b) (w 0xa4e032862e80eb 0x1fea08fc069023d 0x216c30942cb937a 0x46c50c42b18562)) (q (w 0x91c0f5411b89c6 0x2c40084cb06c2 0xc7c15841eb8b66 0xe5c0b8816b055a) (w 0x6743f288030a3e 0x5ae00588010996 0x91c0e589790f5d 0x17d44a08103020a))) (q (q (w 0x1db431a86370c2a 0xcdc37142b180d2 0x1d140a781510f5e 0x20040ce82b10b7a) (w 0x16cc1d942b18016 0xeca158c2b1059b 0x5ac40385d50546 0x2c6a0b5c1c11522)) (q (w 0x15d440487ff0546 0xa8e0e088070ae6 0xab4187851f03d5 0x1714158860f109a) (w 0x5ac0058801033a 0x301a0b5c3b30546 0x1ebc08986bd0ab6 0x7ae40485b3067e))))) (q (q (q (w 0x282429f89af0115 0x167c3a284f908a2 0x156c28f872f0b3a 0xb542ba87ff180e) (w 0x104426481eb052e 0x15cc40485b30ffa 0x1e4c00588010eda 0x1aea045c53902d6)) (q (w 0xb2c2cf805516fe 0x139c5fd8371085e 0x1ff41c4855b0b66 0x5a40b587930eda) (w 0x2c40084c90116 0x121410486608117 0x14fc2a180ef1246 0x21b435882271116))) (q (q (w 0x18b4208884d11b2 0x22c3fe86270c56 0x147c26487e51006 0x2862045c00b1002) (w 0x17441da818f05aa 0x77455c805502d2 0x101c61f41eb83c6 0xc3c1ad86bb0aea)) (q (w 0xa4c2f6884d055a 0x65410881510dc6 0x1db42b9880903d6 0x16dc13d855b0016) (w 0x1c9c0b5879309d2 0x1eb8f5e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11007057972),(1,3837359668178327298056),(2,138549740183592),(3,307041169708493862060008423452),(4,77380587638373577205080233),(5,231),(6,9445818463007228100661),(8,119860593524869),(9,508963386432938009),(11,119860593524871),(13,119860593524883),(14,1540284404982276118),(16,3800452665382258851900),(17,1585335795895246877),(18,193520556818511),(20,103366375022644),(23,2150185509078721655943252760641540),(25,139103523110999),(29,9334921801041160978591),(30,127558717841460),(32,9961593119610983661583),(33,125906027847732),(37,3579091739247999762454),(38,495449289015943193),(39,596749969941091719748711989381),(40,247715023613509652),(41,59848063818106017361830023),(43,3800452665380647936007),(45,106115556941876),(55,8052963448264860111174443603304473),(56,436899197472710678),(57,47193029724323313617874886896212115460),(58,824246153117728854),(60,72845344589573134576918664),(61,16912220213),(62,941346890590560388),(64,4169401061503622676521),(65,4169401061505099030553),(66,71938096854073946101915783),(69,42041845599749076934826220434233696276),(70,139103590449315),(71,72846230258488445951311925),(73,1085473623941308573),(74,6490650879657526347626970868097077),(76,138555311210685),(77,4169464113549619478577),(81,14499438108649850052614),(82,1010196854899879905402200621122),(84,3837107435809445978134),(85,495449291633688638),(86,123617277219031559224901678),(87,1026900988382969981),(89,100615985537171),(93,125357211492416),(97,51083240913905368058355783),(98,97867877359668),(99,1080950232232017972),(100,508960090045734937),(101,10000425012),(102,8707908163813708087502),(104,1139543211641413805),(105,10000310324),(106,702643465285042229),(116,626468995062080377695061254313),(119,210014103363639),(120,12953387048),(124,138551350526005),(128,1261037034399776773),(131,31435650401704760047861777),(134,7121109813372901572660),(136,436899747228737561),(137,72543961450668999127244821),(139,31133566534276585739247638),(140,3691760066859960709648300724723737),(141,9445872508951535845564),(142,12013690932),(143,4169401060402500149268),(144,96725429056282854917644313),(145,53330676514847),(146,2150158270771006118245676999884844),(147,16979828788),(148,5131994374424140835061297017135237),(149,9445602253386978418845),(151,1020159309868109682623417360406),(152,77380587593311190034694304),(157,95119098552372),(158,97867541938228),(159,104465886789684),(161,1107989974219931700),(162,549700692145365843257385468049),(163,1855551772463710237),(164,470470414121588637305318547592),(165,106115557187636),(173,103365100077108),(174,47833118138393),(175,92919806599220),(176,9297870650066298478617),(178,138551351337012),(179,279805883348067319445595521032),(181,7120830552259967655961),(182,37782769078483210838540293),(183,12282388532),(186,103915862663220),(187,103915862532148),(188,16912261144),(189,6004316231099598000573751083728900),(190,12550823988),(193,103916399468596),(194,125905424130100),(196,125905692565556),(197,774711505958502453),(198,4169256927622238248980),(199,1026915284114505781),(200,1026915284316102788),(201,103914923008052),(203,31133566489221897969254408),(205,257509664014224383754369138696),(209,3837386685925652897799),(210,10846928735012546469894),(211,1035927981531652233),(214,139100905775156),(216,139100905906228),(217,103366375276596),(218,14906410421716555046953),(219,10537312308),(220,851275997957562420),(221,100616321007668),(222,1035923583082487942),(223,97868145918004),(225,76169411045731338307141684),(226,53198639737299335484866695),(227,9335137989766461972532),(228,5132068668962635871980456785469597),(229,86865109786647),(233,1072087508490764745174706987016),(236,1139514621251829812),(237,57733181517058012800630920),(244,9076667379610442653865),(245,5010351917537435711637594323722265),(246,53332488495135),(248,9076662876008936013876),(249,3579091732646768836625),(250,391848905736118297),(253,13577312605487772336169),(254,62129319976991),(255,3800466176181140906009),(256,102266259734690),(259,1107986125392363572),(261,124805576818740),(262,77380587620358628872519732),(263,105016045478050),(266,8412152194057900466201),(268,3579060207450451075097),(269,423386196480303126),(271,1139516820878950452),(272,732891937578996597262670536712),(273,103366375145524),(278,1139546511585902821),(279,869298643609600052),(280,16913301528),(283,1139542110049198132),(286,801736402056486964),(288,9445602249538486280244),(289,104465886666804),(293,6715317434062517510165),(297,1441220604597739537),(299,1031424931592904756),(302,1441214007528054801),(305,9445872513898734166068),(307,819741999438700567),(312,9335137994716076113973),(313,869296994543485073),(314,139104396050661),(315,1085469776657268881),(319,3209981195944106106905),(320,3800421121490753363990),(321,103366039601204),(322,135802303709236),(323,100616321081396),(324,9445872508950931677236),(326,140754468184116),(327,139103052677148),(328,887303695867617333),(329,1261037034668236817),(330,188022595969046),(332,135802303840308),(333,1107986123714625588),(334,1031427681043161140),(335,10939957300),(336,1139538263839088692),(338,9334836220551800979508),(339,1139466786656657432),(341,18777455051249496808386898365258080264),(345,9445872508950931791924),(346,77380587593326032367927348),(347,104465886920854),(351,84633883995354453801902088),(352,8449478085502699847732),(353,12617670708),(354,1044961020249145396),(355,1134989028707237940),(356,1026913079788994585),(357,34155991763767154700353544),(358,141300196884533),(361,77380587498737247328641172),(363,122105677222671446914342965),(370,11806479219254303727645),(371,864776898751414333),(372,1261037035473543173),(373,163281839251494),(375,869298643609600157),(378,3468379728163981434902),(379,1139514621251829917),(383,279807698139001511263187812377),(390,1134987379439861813),(400,3468379729265103708185),(403,1720435537103675423),(404,869299743725289634),(405,869299742987010207),(413,1261030437329993745),(414,9445872513900143747292),(416,34155954856766561615052817),(418,3800466176179530096665),(421,12101573075742046683204),(426,153934379556886),(431,194070715285591),(433,154488296685655),(435,1491011),(436,887298196832829572),(438,950348591616016516),(439,124804368744580),(444,99143871166988697640960004),(447,125358017388676),(449,139101174472756),(452,15301525557),(456,60477502095415),(457,563003285842878534),(458,71939572769257822666997894),(466,4058752127206559244329),(467,15053020595190753755202),(469,923326993851793540),(470,1827021),(472,932334193106534532),(473,16912138293),(474,2213847999418284015624),(475,986377388634980484),(480,4103505915361204218941152709762555478542778412),(483,111225344864159681416372293),(484,15053034108739421585474),(485,72846340956972236466946222),(489,53332153065494),(491,1080994217999442092),(492,824246153117728864),(494,86867257516055),(495,193520556761167),(496,1612345848116158543),(497,20871757886),(498,13209454081026391023695),(499,626464157218677831915835392145),(501,23690330174),(506,7637744768020833730696),(516,123314603042287727034376258),(524,2271892347914856037619194541916176),(526,77380587593332631518183569),(528,2398346971950914674708),(532,633899656173320000190058741935),(534,62129319977047),(539,119696643127111072944242717),(540,188023401308247),(542,463918594737496086),(544,12618009843414642122777),(548,436896995362414614),(551,1139532766213562525),(560,31433842382078812268707848),(574,983009019209995691254937231378),(581,15436906723),(596,886453928013460628651850924038),(600,9335137999664684073136),(601,131951194325124),(607,4612122911576070422557),(611,37480722248663321169739820),(616,111225344864159682825822285),(621,869295345141883030),(630,12101528030948404568089),(632,62129319952471),(633,3579091739246523285552),(634,1724939137402593367),(642,9335137974920974426269),(643,4169428067158266970160),(644,563003284097769503),(646,860288146155643045),(648,42041724014258893791073901641265717390),(656,9298239945236816863319),(657,86871553253510),(665,131957436235982),(672,508965588745044016),(677,16980517093),(679,3579091739244912386068),(692,124809335308436),(708,138555311210682),(715,8412471955681039515673),(720,138553766740021),(725,869295345343127702),(727,1135012671898640540),(733,1751936540138848260),(735,193522435891277),(736,5838921759),(737,1441187618913329169),(738,10920936392636995239961),(740,1823994134176776196),(741,1842008532686258180),(742,34156213156237182209867824),(743,262472608284849956900842233900),(744,9445818460808271995045),(745,31435871731111196889497625),(747,3547445),(749,3318029),(751,761188610368110705),(752,3350799),(753,3547409),(754,193520556793885),(755,132506520658103),(756,60480052535383),(760,3449113),(762,3514649),(763,3547417),(765,3350811),(766,463924094242054161),(767,3547421),(769,4169459609948045951017),(770,3547423),(773,463918594066292758),(776,116011228913830),(778,3481897),(780,3547433),(781,1783483730447679532),(782,14499618272979467206722),(783,1819512527466643500),(784,1842030525603495980),(785,139104396050615),(788,9445818439363231735965),(791,1261037034668236808),(797,421967749342159459622661945971799740268548),(798,4169428079254102523912),(804,3547457),(805,3252549),(806,6652887871751647589935397692555268),(808,74356059173766546995822742),(809,14942340130748496445506),(810,1265559328744988697),(812,31435650401713008331268121),(813,210013633912911),(814,3481929),(817,194066553970710),(818,1026900988382969956),(820,864771401797632064),(821,1134987379439861884),(822,196820165517399),(823,80273342496854),(825,13614165527149926465544),(826,1044961022799282309),(828,3514711),(830,819735405523927094),(831,3579091732647842619414),(832,1085495061867053080),(833,1035908187637710950),(837,131956697178224),(838,80273342496792),(840,4169428084752600719427),(841,1585335794821480477),(842,176477925023799),(843,3449191),(844,3481959),(849,391848905400459289),(850,126459138850869),(851,80273342496864),(856,3481969),(857,53330005188633),(860,657604719426961424),(861,1139516821281816738),(862,1153060609606557853),(863,3837283093786361233416),(866,508963938336628784),(867,609123930057148818479163097175),(886,1787965337627672585),(894,633901471333126026384050061423),(904,2150098845719447346883892655210500),(908,4169256927621164466193),(909,193520556703775),(914,77380587633869427754893516),(919,508963389251911711),(922,3837283093786361249800),(923,711649014467035166),(925,77380144655275139454468148),(932,9335137989766461898914),(934,2150158270771006118240176891420676),(939,139104396026076),(940,104465886683271),(941,227056735281239),(943,138003474841748),(945,1261055727171215367),(946,47833453879327),(947,119696643127111071736283165),(949,16576725046),(953,14942159953224739758086),(956,34155954888307702462160927),(957,9664012297),(959,31133049836257251587948552),(960,77380587593332631719485585),(961,135256105033897),(962,139104731668649),(963,106115154288692),(974,77380587593330983257620649),(980,1130538759152394406),(983,85767678763029),(986,15089828501747556081668),(990,138553900974133),(997,74356059173768746019111074),(1000,8485934667303068442649),(1001,1153060608666992797),(1007,227056735281246),(1011,1062977070777999524),(1013,9335137974922383736992),(1015,8560320695473521459333),(1036,1819512527936544812),(1040,13208620918393929523270),(1044,886420382019098321365909422143),(1046,391848905400516633),(1049,2892057),(1050,633901471333153050184327233708),(1053,10920927384338698674184),(1054,3468379737509561810952),(1055,1540287703248216083),(1058,3383639),(1059,2810185),(1060,132504104657065),(1061,9445818460804647608401),(1062,3383607),(1063,9445602263833278390417),(1064,391847256132886548),(1065,279253415144636436),(1068,423386195406536724),(1071,1261055728110739476),(1072,210014305050686),(1073,508963387104223273),(1075,13577312604388663361577),(1076,23019110462),(1078,3383679),(1079,436896996771946521),(1083,18858385487),(1084,141295566454848),(1086,34156213156237184156172336),(1087,508963389252026448),(1089,51681409089596),(1091,3800484194429417340950),(1092,436900847076171846),(1093,3514721),(1095,227055661408278),(1098,53331683188767),(1099,391851652568784904),(1100,15089914069593136472110),(1101,869283249305419806),(1102,391848904930615321),(1103,47833118277663),(1107,869296994543542434),(1110,9298194909241214246999),(1111,193524650483804),(1112,9445872508951536042172),(1114,262470492037476332793191841836),(1117,463918594066292761),(1118,33249297426092078395867158),(1121,77380587498732848208527522),(1125,3416373),(1126,1540282755445891091),(1127,21542740047),(1129,495447640419844144),(1131,1153060605445120093),(1132,3383655),(1134,508963387104280624),(1136,194070111248406),(1138,175926223011895),(1139,11807303351597028188180),(1140,15301845016),(1141,16911867928),(1142,35737819283494),(1143,170428664832038),(1144,3579091732646768836616),(1148,14906410425567597305909),(1150,1396163717603188761),(1152,122113314174702019078856733),(1153,3579091736498750930966),(1154,227055661408326),(1155,15301255192),(1157,3449175),(1158,3137879),(1161,3449161),(1163,3837359667078345834504),(1164,3837359668177857462280),(1165,163279154610184),(1167,8412706204991989383300),(1169,193520556679197),(1173,3449129),(1178,4169180355983011160084),(1179,10920940892388331929625),(1181,130568157950968302156636208),(1183,175926222905385),(1184,10920981424784978264089),(1186,1062977070778040389),(1188,10920940888539839766533),(1190,1080943082923106385),(1191,6752283043033209102486),(1192,10330568524685056909337),(1193,1540287703248265241),(1194,138549069127710),(1196,3579091739246523301948),(1197,193521630584924),(1201,1855564961770815496),(1202,3468379737511575207961),(1207,3514697),(1212,9445602257235269116061),(1215,1787965337157812228),(1216,1153027620096827559),(1220,1261030437330010129),(1221,10603995231),(1226,10604437637),(1228,1261030437598470149),(1229,12101573072442370629657),(1235,14610298737421724516418),(1236,227056064118871),(1243,139104731594945),(1245,1387199398966370324),(1248,103908211351590),(1251,4169401048307872243732),(1252,3579082725447514095624),(1253,9335097462319832473764),(1255,2287643984011888607240),(1259,1261038134985170951),(1260,1441187617906696221),(1261,2629913),(1266,56631359144023),(1268,122414069709916001290829830),(1269,153935184863237),(1270,11363487112520941248532),(1271,3579060201951819120648),(1272,33551491928950896100589612),(1274,125357210992693),(1275,7010555477762455486575),(1277,2535563670948496279326200072478766),(1278,596744529369066076547140690056),(1279,1612350795918647366),(1281,4169428086951623770150),(1282,77380144655277888233537695),(1283,500916249433740747871160036878566971506754),(1284,9445602263832338882705),(1285,71937838568131166416920721),(1286,15680799877894595477584),(1287,1720437186975457367),(1288,14647012062339038109700),(1290,4058720593213074628633),(1291,14130714927699797540944),(1293,131948912369735),(1303,193520556818509),(1306,1108016912255041711),(1308,4169428079251954999304),(1312,15089733919008555704326),(1313,1107986125593821247),(1314,8191178623676855869590),(1315,168797668150216573936684183442075429158916),(1322,869295344537821334),(1323,17181769911),(1324,1612345298226176038),(1326,210013231210558),(1328,1044961022799651021),(1329,1441214007528095785),(1330,3023129),(1331,8412584580857035210768),(1333,25635987503),(1334,138555311210687),(1336,1396149973036507155),(1338,13208337187766832390185),(1341,139104395649193),(1342,1010265461440143036158426333250),(1345,210013029539887),(1351,2150098845719558013830939430526982),(1352,1026913079789002789),(1353,1134986279256858705),(1354,25636462686),(1356,12101532530699875459097),(1357,139101174259764),(1358,175930249584699),(1359,210560839303228),(1360,108312969494662),(1361,193520556818449),(1362,77380587498735597725696160),(1369,12101532542244747419653),(1370,17282053273581863058021668549722177561),(1373,14610321264217631965228),(1374,14610298741271156064322),(1375,238048629997628),(1376,2398355985746165399560),(1378,227053312335894),(1379,292768064666525718),(1380,495449289687171103),(1381,3837283092686849622024),(1384,25637544030),(1385,122414069804511934699216919),(1387,436879402975092761),(1390,124809201172684),(1392,9445872513900143411373),(1396,8855473088854506528832),(1397,227053513662486),(1398,14942340134597927993410),(1404,111225344855152483302244369),(1405,14093821435703349223455),(1406,34156213156237184021954608),(1415,140753999110373),(1421,139104731668709),(1422,5192905994554511962466671706652840),(1423,121502545199166),(1428,77378373745327714468077713),(1430,227054990180374),(1434,495453140528119846),(1441,14905446628856040898589),(1442,436896996973273110),(1450,1080920541928022040),(1454,8855256867144125308982),(1455,135252883726499),(1456,3468379737509561810964),(1457,9335137996365948010660),(1458,495449291633590334),(1459,153933305790481),(1460,188022998622275),(1462,1035947774888738918),(1465,13577312605488242237457),(1466,1135039063399170237),(1469,463923544016216105),(1470,227056735281214),(1475,119860593524760),(1488,824254950418931862),(1490,14905446628856040955950),(1492,9335137994714465509540),(1493,1085469776657326242),(1496,860288145685758111),(1505,436896994288648212),(1506,34156213156237184021692433),(1508,23019905118),(1512,4169432573504190054417),(1514,495453140528382039),(1516,53332488675350),(1517,436896996973273113),(1519,1080990360916385816),(1520,77380587539282836839481501),(1523,8486529156750552866903),(1525,131956831232041),(1532,4169401057653049991188),(1538,140752857784489),(1539,140753999012009),(1542,77380587593326032367927453),(1544,1261055726500126740),(1545,53198602834803988945272968),(1555,15680241429891131383856),(1556,34155733495824480477544465),(1558,77380587377132908483698833),(1561,1139543209761308724),(1562,819707914578239511),(1568,3800466176181140906025),(1570,3579060207449779937300),(1573,4169401061502011777044),(1575,140753058054168),(1578,124807321936022),(1579,15301607477),(1582,423386195406520339),(1584,51682885181447),(1589,1540284404713578521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac3a281cb00a1 0x1acc3fe41eb8f5e 0x16dc0f586290e8a 0x1d120f5c76d100e) (w 0x7ac00588010026 0x824166812a8413 0x8263b6816b0f26 0x8243d7808b0e4d)) (q (w 0x22e2b9880903d6 0x7ae0d0824d11d9 0x30402f83750595 0x29c4077863b116a) (w 0x11cc264884d10da 0x147c2088b6508d6 0x14fc44c83c881df 0x1a14356834312b6))) (q (q (w 0x95423980ef0c7e 0x13240f585cd16ca 0x3be20883190a3e 0x2b20f5c20b0935) (w 0x17c403740ad85b6 0x1be31f8643108a 0x1bc1a189d91031 0x11542378653134e)) (q (w 0x1dcc62e406f88b2 0x206430d876312fe 0x276449f89990626 0x1bc46788770686) (w 0x2dc62e406f88de 0x8261c18282816f 0x269a075c0eb022d 0x45e060897f145e)))) (q (q (q (w 0x2022108c5610279 0x89e17082df051e 0x16d4098803b1409 0x4c61878b648077) (w 0xd0c49f89d90249 0x9360ec81b2824b 0x1e4a12ac25b1789 0xb22147c7c102d6)) (q (w 0xa8e1478807161e 0x332113c2270fa9 0x3362328add0a16 0x72e13381cb0f81) (w 0xab62878189093d 0x2182158c41116c9 0x138c31142c9953e 0x7fc216878b0f3e))) (q (q (w 0x2c3cc86fb0066 0x3c43c680050f26 0x6240d940058f2a 0x3c610381d90402) (w 0x18f20c4c00b16d9 0x3945b042cb882a 0xb3e072843c859b 0xb462ce83d70b3d)) (q (w 0x6d2028c0dd00a1 0xae206ec2e90b92 0x16cc2d141db83b6 0x11d458f86f90d76) (w 0x1bd4196830f0e12 0x1be41948515065e 0x10b453d871285c3 0x2c38687070066))))) (q (q (q (q (w 0x8c4170c2e10e12 0x8c447582c08463 0x12118c2e10df2 0x3842dd42e1853a) (w 0x16cc58e40d981b2 0x2c2bc83830582 0x158c2ce40e182de 0x142c27185b10932)) (q (w 0xbb62cb89c105d3 0x2c4008863100d 0x138c1c4821485e7 0xa4217cc7070ffa) (w 0x2c174811b0ba2 0xbe416a83890b62 0x1741da42918382 0x9c41c442e98182))) (q (q (w 0x9c60e087af08c6 0x1c1c17dc0690769 0x1d5a138c2710522 0x5a4548850b0fce) (w 0x9c617c81c104e2 0x7043fe82ed0e0d 0x9c452b87c1033a 0x2c40082f90b62)) (q (w 0x1a448d85c48523 0x1c9c3b9890085db 0x17d432289d708c6 0x171417686170c2a) (w 0x1d5c3e0829102d2 0xbe4138821514ae 0x2c40087e51006 0x8563fe87070b62)))) (q (q (q (w 0x9c605a89c10505 0x248c02f8a110ecd 0x17d4445810501fe 0xa4431b88ee8523) (w 0x10c42cf427184e2 0x40a176c55b050a 0x248c1f280bd0e9a 0x222c148805514ba)) (q (w 0x78c46c886d0be2 0x99431f86430c8e 0xbb416a81d911ca 0xc642628271032a) (w 0xa342b087ff0e4e 0x1f944018581030a 0x13a43fe85b10eda 0x29ec3e0800b1002))) (q (q (w 0x9c63838215000a 0x63c01a80370ebd 0x89c458859f0ba2 0xcfc2d8800b05aa) (w 0x9c410a800509d2 0x89e1c48270831f 0x2619e80090f39 0x85400285b1044e)) (q (w 0x232c32088e4844f 0x89c23187af052e 0x1f040b48271031e 0x63e10a800514f6) (w 0x63c1c4842f1751 0x1602113c215000a 0x16c421882270422 0x63c10a800509d2)))))) (q (q (q (q (q (w 0x7740d5866e844f 0xad42b08bab018a 0x1db42c080010566 0x89c1c484e90b62) (w 0x2410a8005031e 0x85400285b1044e 0xca43c282a28013 0x16c42cf835b0ab6)) (q (w 0x9a406885390e0e 0x243ea876d0e92 0x1454882fa818b 0x1e1404587c0831f) (w 0xc0c3d7818f14f6 0x1d5c06282d50706 0x31638380090faa 0x1584218808b0411))) (q (q (w 0x1c1c53d87850f82 0x22e06280090faa 0x16643d7800d031d 0x1f542d882d50706) (w 0x1c1c04580c50012 0xa3c2f38388801b 0x87c151418f8e0e 0x340c7843105da)) (q (w 0x14e400487d50b62 0x118c04580c50e0e 0x105c3974009818a 0x54c0a786e30e8a) (w 0xc0c3fe8463154a 0x201c00588010eda 0x102006c5b30012 0x2442d4899b0bba)))) (q (q (q (w 0x178c43689130c3a 0x1abc235847308b2 0x21fc57e86b70d5a 0x96c20b8af90e5e) (w 0x10628f84cb00c6 0x1b8c50481fd0e89 0x200c2d184f90082 0x2c400876d0fca)) (q (w 0x1c1c2d98009100e 0x9cc0a883608083 0xcec532854280c7 0x18c371825b082e) (w 0x147c625898b0656 0x201c26587070eda 0x16cc00588010012 0xc041c182f10f5e))) (q (q (w 0x1c9c00287fd0082 0x5ac3834041801a 0x262c19280aa8117 0x95437140918e8a) (w 0x22c28f80910482 0x201c00284cb0eda 0x16cc00588010012 0x22e02084510ffa)) (q (w 0x1db407087af023d 0x1ff40028009100e 0x1042288707001a 0x1604275808b0f82) (w 0x16cc04587c10af2 0xafa006c0090016 0x186453181050442 0x180c49d86490bee))))) (q (q (q (q (w 0x1d1412c841100d2 0x2004265851f1592 0x15e400282590016 0x1f543838009100e) (w 0x309c2f94041801a 0x271c49a81050946 0x22e12c84cb00d2 0x1f02020c0410ff9)) (q (w 0x343ea804105e6 0x256a006c009000a 0x201c28f87fd07d6 0x114400588010012) (w 0x1ada048c30f0083 0x1324208853f157e 0x1f5427c82d50ffa 0x244131859b0b3e))) (q (q (w 0x200400488070a3e 0x1f52048c30f0016 0x168c16a83830686 0x1924358853f09f2) (w 0x10442d486cf0d96 0x201c28f80410ffa 0xc3c00588010012 0x2442ad85810982)) (q (w 0x6a40ea824c8123 0x295c2bc816f0572 0x8340c28298818b 0xe0c1c887d481c3) (w 0x3143e0851f05aa 0x2c400876d0122 0x47e0068009100e 0x168c27c8a170b51)))) (q (q (q (w 0x1ff4208851f0082 0x201c00588010992 0xb42020c11f0012 0xd6c13688a70b0a) (w 0x301c02083190faa 0x3143e0811f01c2 0x34004876d0122 0x4fc01480748083)) (q (w 0xc6418e87c10e8a 0x3cc2914091861e 0x316121813f0966 0x182430e844712b5) (w 0x4dc11483e9034a 0xaf426880d70266 0x11430286b11116 0x1b3c36586cd032a))) (q (q (w 0x262c57d87791406 0x130c0628bb10e8a 0xa411187ff0276 0x15e414e816f0366) (w 0x1db43f288030f82 0x2004403851f0382 0xaba014c0910016 0x2004403851f07c6)) (q (w 0x1ff401480910016 0x16cc3ea8009001a 0x30c37140458082 0x192434b825d13fe) (w 0x31c14887268187 0x1b8c0ca838100a6 0x1a5c12e84a713fe 0x1b3c36486cd0c92))))))) (q (q (q (q (q (q (w 0x2d428f87e51006 0x147c2d488070986 0x2440058801100e 0x61416240538e0e) (w 0x6ac06140c789ce 0x21842ef86cf0d92 0x56c141815f023a 0x31c3ff8053054a)) (q (w 0xaa402280d70396 0x20043b680910052 0x2440387070016 0x1ff42d987d5001a) (w 0xc6416440298082 0x27403e8096808b 0xd0407b86e3008e 0x2c4187820f047e))) (q (q (w 0x15bc15c898b02ae 0x15e40d4820700ea 0x5d424580450f82 0x2c400876d030a) (w 0x14e16a87fd0faa 0x6ec03ec3910f81 0x24600588010a3e 0x148a029c15f00a5)) (q (w 0x81c0ed8bb1008e 0x5dc2bc81a9018a 0x2c0228800808f 0x16cc3ea802905aa) (w 0x11600488070082 0x6a4023802b03b5 0x5dc02287c10af2 0x7640d680530122)))) (q (q (q (w 0xa416a858f0362 0x1db402085b30faa 0xa60068009100e 0x191c34789230129) (w 0x17d42fb87df0057 0x253c06b80ff0bda 0x139c1c44041817e 0x17dc015404583ca)) (q (w 0x15447881050bea 0x1b8c020826f008a 0x1f9440184110e32 0x1d1400588010eda) (w 0x1c1c05f82d50246 0x1f9440180410426 0x1c1c00588010eda 0x1f416a81230e8a))) (q (q (w 0x2c40088070a3e 0x200c077402b85aa 0x201c00588010fca 0x10638380290012) (w 0xdc437180651595 0x118c06784350252 0x35c03a84c90822 0x6a419a8ba10c22)) (q (w 0x1c9c17b80410f82 0x1db409187450056 0x201c383800b1002 0xb54014800d0012) (w 0x11cc2ba8a068057 0x1a3c24285e51246 0x162c2f985f70d62 0x1c9c014851f0fca))))) (q (q (q (q (w 0x132401587d50606 0x201c208800b1002 0xcac03140418012 0x1b8c06b84db0396) (w 0x34020829301fe 0x1aec17883010b66 0x1c9c01487af0eda 0x1c1c01587d50606)) (q (w 0x262c098402b8ffa 0x11652a82b70083 0x1a3c29f88d712b5 0x10442f985f70d62) (w 0xcbc4c58a02808f 0x9b40ca835b061e 0x147c26d8651008a 0x2824020835a808b))) (q (q (w 0x3f403286e304f2 0x44c023804501ae 0x162c2bc8c050ffe 0xa428f800d0eda) (w 0x13242d9833f0056 0x1044383800b1002 0x10600488070ffa 0x1c9c37180470525)) (q (w 0x1343a2812b1412 0x1db426480410f82 0x201c28f800d0e0e 0xa400588010012) (w 0x1063fe85b30056 0x127a022c51501d1 0xdf40c385f3141a 0x253c06b807501fe)))) (q (q (q (w 0x11e27387070eda 0x1d144c5831d0561 0x1ebc23187ee809b 0x253c0238075016a) (w 0x1f0420884c90eda 0xa440187e501de 0x147c02087d5009a 0x24403800b1002)) (q (w 0x2600684e70e0e 0x14540c087e70089 0x3401584e70012 0x263fe80290712) (w 0x12006c1e50009 0x47409e4029830a 0x106208894c8057 0x2034372825b1471))) (q (q (w 0x67407540459026 0x1360f08004808f 0xd24189824f0c41 0x14e49f88990686) (w 0x2c3a5842d0e8d 0xcc3a2407d8e8a 0x1d3c2bc8a7b1636 0xda203ec75100fa)) (q (w 0x2d7c0b240918df2 0x22ec3ae85790aea 0x19941b4800b0d06 0x70401980910cde) (w 0x1540f040918cde 0x12cc27481631542 0x2561b48091000a 0x197435c86891545)))))) (q (q (q (q (q (w 0xe1c1e583a104fa 0x13a40fb837106fe 0x1a0c04880050966 0x11bc04a83690016) (w 0x1a0a048c66f0d4e 0x244332800b098a 0x138c5b1830c8123 0x244550836f0966)) (q (w 0xda4219829e8123 0xcc33740918122 0x2563358091011a 0x25e33e81ff0d4d) (w 0x19bc0058a7b0d06 0x12cc37c8761012a 0x118c16940958cd6 0x19942ba8a9a8163))) (q (q (w 0x19ac04a8091011a 0xcc0f4867c811b 0x159c05a866f00a2 0x1d2445887370ab6) (w 0x141418186bd0162 0x12cc2da809108c6 0xca04ac66b011a 0x39433e85e71092)) (q (w 0x114423783870096 0x24425984350cde 0xec41db818906da 0x19ac353808d0756) (w 0xcc17687828163 0x3541c1811b0cde 0x16d404880950162 0xec45c384b30cd6)))) (q (q (q (w 0x25604683ab076e 0x2c62598a7b0231 0xcc3ab84e30199 0x25433486a70162) (w 0x16c414681890d1a 0x2341d583b1076e 0xca058c66b0966 0x29ec04b4033811e)) (q (w 0x12cc0c480b10066 0xedc1d8809106de 0x19a4335808d0756 0xce337868d012a) (w 0x1f2a046c7850009 0x3c027408f82de 0x2562628bd4809f 0x12001c46d0005))) (q (q (w 0x9b4002409789d2 0x30e13780048163 0x12063c17f0009 0x98400240cd8276) (w 0x3a613d800481c3 0x12075c4e70009 0x9f400240ef89ca 0x44e132800481ef)) (q (w 0x1208cc1d70009 0x1ac002406d80da 0x46e0af800480d7 0x1208ec1a90009) (w 0x604002411f8356 0x4ae0c380048253 0x12098c1af0009 0x78c002413383ba))))) (q (q (q (q (w 0x160ef80048277 0x6420a9c1c10379 0x7040c5415f8382 0x5ae0e084ea82c7) (w 0x126a0bac2c10285 0x15cc01941778052 0xcc01480ae82ff 0x5da0c0c0330ae6)) (q (w 0x25c2c0417781de 0x85c09941858b6e 0x14740ca8551106a 0x3a42db85e9110e) (w 0x19940ff846f0cd2 0x244259809702ee 0x5fc019858b06de 0x1a34072800b0d06))) (q (q (w 0x2c341868d1176 0x2c3c05740918d4e 0x24433e85790066 0x54c0c040af8966) (w 0x26415c81f90366 0xedc2b78a6d0b12 0x2bc2db816506da 0x24433e816f0af2)) (q (w 0xcc2c5836f0966 0xce337817f0016 0x149425240918262 0x2be005870c8133) (w 0x54e08e8235056d 0x193201fc03f00fd 0x24dc0e8819f004e 0xe1c485892b107e)))) (q (q (q (w 0x1fe48984ed00d2 0x4ea009c0130e8d 0x59615b82bd0a1a 0x219a0bbc11d0401) (w 0x5fe28f84cd0782 0x147c46c882916f9 0x61e01481ba8303 0x3341ec8bb10285)) (q (w 0x7620a1c7710236 0x50c1ec81b3040e 0x6ea0c4c5790ee2 0x1d1c0a1818901a6) (w 0x2c40684f108f6 0x50e2bc808d1026 0x6260c0863f11f1 0x35c07180db0b92))) (q (q (w 0x1fa406787290502 0x204c2648709101e 0x20342bc8387011a 0x7e00f81430016) (w 0x160424f85930ad1 0x4ac075867506fa 0x15e400f85751016 0x29141f3401f8286)) (q (w 0x622067c463029a 0x33c394828115a6 0x17b43568b730dca 0x11ec3a383d90302) (w 0x1fa428f84f108ce 0x1324384880f0ee2 0x1ac0e240cf870e 0xcc06180770257)))))))) (q (q (q (q (q (q (q (w 0x62e0a680b3028a 0x62405080e313d1 0x62c39480d50502 0xf6437281810bda) (w 0x11ec05a874717a2 0x7c27880cf08ce 0x204c26483870286 0x203c3b887e9011a)) (q (w 0x2c40685790e12 0xae41078132803f 0xc6c29385a88143 0x1740b8819a819f) (w 0x96440c850681ab 0x17d432080dc8287 0x50c4f6862d1196 0x96426580d50b92))) (q (q (w 0x804066800c81ab 0xca08fc11f0092 0x4600880170036 0x1f3a00bc03702c5) (w 0x4ca00dc8251176 0x4a424c4037823e 0x31c048411f8a2a 0x3340d9409182ca)) (q (w 0x22400840c78362 0x3c00a80328113 0xf3420f400f8032 0x1dc04f83f5043a) (w 0x3ec303817a802b 0x12ca00cc94901b2 0x42204fc06b00da 0x33609b8135014e)))) (q (q (q (w 0x53403c80890139 0x22420d80108113 0xea03cc0f700f2 0x47435d403b801e) (w 0x102c02983a68113 0xc9c45a409d88d6 0xa2c0bb40d993e2 0x42615d82b70406)) (q (w 0x4d632485d711cd 0x33203cc14d00f1 0x234c36782250c0a 0x3360f3852701b2) (w 0x11cc202852516c9 0x1a3c34e83e481b3 0x14bc53080108287 0x58e2ac85510ac6))) (q (q (w 0x1214342886d0cb5 0x1ca0b2c40508e6 0x3fc4f485db014e 0x17dc2ff813511f2) (w 0x1a3c02c805f0c92 0x2fc38c848511e2 0x239202cc41105be 0x160202fc2df0d2a)) (q (w 0x42440c407381d6 0xaea053c00f061e 0x3c5d882010516 0x19242fb80dc81ff) (w 0x2d8c00b849681bb 0x138c285833d0ac6 0xd400a40178b62 0x4ac085809f0066))))) (q (q (q (q (w 0x7bc0a683e7025a 0x3c03b80c30616 0x47c08e80fe802b 0xca01acc55056e) (w 0x104c0f9407780d6 0xcf428581628187 0x167c4c087a88213 0x42e1818be1065a)) (q (w 0x160208fc32d0851 0x16cc085412b82d6 0x47c100410b801e 0x168c2b385850a2a) (w 0x47e00785b30b3e 0x40a084c5830211 0xd6a096c6ed1422 0x22600782b70112))) (q (q (w 0x173a01dc14f0075 0x4841a184811246 0x17dc46586470d1e 0x48616f85ef0bea) (w 0x1a3c24384050139 0x4142fa85f70c8e 0xcaa04ec0690a9e 0x3c4bc4135801e)) (q (w 0x5de00781b882c7 0xbba0bdc00f045d 0x3c39d4181801e 0x62e0078a088313) (w 0x7620c7c00f0d75 0x3c4614191801e 0x696007823c8337 0x2ca20d4c00f0fd5)))) (q (q (q (w 0x3c19441ab801e 0x6be0078bb0835b 0x30320d8c00f1859 0x3c0e441b9801e) (w 0x5160078144837b 0x2a920e0c00f07cd 0x3c15a41c5801e 0x74600782c08393)) (q (w 0x23a0eac00f041d 0x3c13b408f801e 0x24e007809283af 0x3c20ecc00f0481) (w 0x3c0ba40f1801e 0x18e007806282eb 0x28201bc00f006d 0x19cc0fd400f801e))) (q (q (w 0x28626a851f033a 0x2820edc13506b9 0x131a0eec06704b6 0x46415b41df8aea) (w 0x53c05881da8233 0x29ac0e740b182c6 0x23441241998332 0x69c00641db8016)) (q (w 0xf1c1a541a78266 0x1a6c46c896f0d5a 0x20cc55141e1881a 0x35c23041e396ce) (w 0x1bb41af843683cb 0x2fc2378363020a 0x153a0f3c28101b6 0x102c00383a71482)))))) (q (q (q (q (q (w 0x10e406e867a83d3 0x20f448c80db03d2 0xc1c3846f18c2 0x1c4206ec069099a) (w 0x211414a41f38626 0x2f642f68877000e 0x7de06f8c451822 0x1a3c520801d14f9)) (q (w 0x17dc43b838d108a 0x7ee081883d0bda 0x7f62e189db1311 0xd5c07083530335) (w 0x2c407081808337 0x3840c740b182c6 0x24620b1c35d06c2 0x17a0c0c387099a))) (q (q (w 0x11bc010420188de 0x19c2098180841f 0x17941ef83a680cf 0x18fc34280531246) (w 0x84e19a89fc80a7 0x22220e0c4630381 0x22b4417421588b6 0x15cc10bc00b1012)) (q (w 0x30d403282ca843b 0x204c40687fd0443 0x896005821d0e12 0x2c05780e50f8d) (w 0x2bc4a887c6844f 0x10b439642298016 0x884406422f8e62 0x1f32110c7091026)))) (q (q (q (w 0x8a4216871312a2 0x11bc242868f0bee 0x241108041045e 0x1b92110c00b044a) (w 0x1b8c37786e9085a 0x159c1d48724844b 0x47412282b90a66 0xd6c044818f0272)) (q (w 0x22209cc32f0336 0x35c44740898232 0x114424386850112 0xcbc00580730272) (w 0x2262bc85b30b02 0x17dc31781810e19 0x1dec23784850d1e 0x2c004822f0112))) (q (q (w 0x2082044c21d0082 0x35c32b82b711b2 0xe1c264863d0746 0x1ff403284150a3e) (w 0x2243848813101a 0x5640aa8221065e 0x142044c00b044a 0x2bc3e3874b017e)) (q (w 0x9fc3a740518016 0x1445aa842d0f9a 0x1d1a028c00b045e 0x1c2439487c304fe) (w 0x1f0a028c00900a2 0x1c24409880d0026 0x2c0a88051043a 0x79c3e340138112))))) (q (q (q (q (w 0x11bc1b3805f0f92 0x14410086fe80a3 0x1f0a02fc22f15d2 0x1f5c4068119859e) (w 0x2c004805f0e12 0x17c10e807a80bf 0x2fe43a540138026 0x17e05f800b1046)) (q (w 0xe1c3a780df16c1 0x2f7c05f805f085a 0x240a8898b0016 0x25644f480a68273) (w 0x20402c84590242 0x2c3f8881f1046 0x79a02cc2df0af2 0x16421687f5104e))) (q (q (w 0xbd407180db01ae 0x2ba402ccbdf08de 0x2c11781390016 0x20600480130112) (w 0x1f5c16f818d003d 0x11ec3a381510243 0x203439480bf09e2 0x2404087091026)) (q (w 0x4e00980890016 0x4e009807b043a 0x89202cc00b00b1 0xcbc0d881631852) (w 0x1643ed85b300be 0x1a3c2fb89510f8e 0x10441538485017e 0x24237800b085a)))) (q (q (q (w 0x209c0f3871280b3 0x2c02c88230fea 0x2411780130012 0x1dec35f40598016) (w 0x16cc19781b102c6 0x20632a895080bf 0x17c0d884150449 0x1f0c090800b0b66)) (q (w 0xe1c26480bf0102 0x204c278847b0e8e 0x24005880d0e12 0x62c180813480bf) (w 0x17c394408182c6 0x874009c01300b2 0xeca009c01300f6 0x5c417440598012))) (q (q (w 0x1740b8816680bf 0x38c06a82d70b92 0x11bc2658bc318ba 0x26004880880bb) (w 0x1d2c06f88e10e35 0x10442d980b108de 0x203441280af0fb6 0x226a044c0090016)) (q (w 0x118c0e284f108f6 0x10b440a88790606 0x1f5a044c0890012 0x2c04480d595d2) (w 0x712044c0130012 0x16cc10c874b029e 0x2bc208830308c6 0x4c005880d104a))))))) (q (q (q (q (q (q (w 0x1f0a090c0890012 0x4aa09cc8bb085a 0x1af42ad8139023e 0x2c18184630b66) (w 0x4e62168814823f 0x2240048013023e 0x10b438440898242 0x35400481210112)) (q (w 0x240a044c0090016 0x6ac3a7804101be 0x2c62d983030162 0x22ec3e6810b0255) (w 0x156c2c2846f0162 0xe1c23185b30d7a 0x204c3f08713105e 0x4c00580891046))) (q (q (w 0x27ac2e440898012 0x17dc42288f9119a 0x121434786850c92 0x1fc4208846f18c2) (w 0x1c34058c00b103e 0x462085c00b101a 0x224085842d003e 0x2408581390012)) (q (w 0x10b408541198112 0x22408c87090012 0x219c16e81de8217 0x103c18d831314c6) (w 0x21f4469863f0d5a 0x96428f846f111e 0x211400e41198996 0x46608c80b0803b)))) (q (q (q (w 0x74c20486cf141d 0x38c02e80fb1482 0x132c237851f10fa 0x11bc2a0869104b2) (w 0x2c408c84cb04b2 0x176044810b0012 0x40441d864b06f1 0x17b43078657134e)) (q (w 0x18f45968477081a 0xe1c26584f10d8a 0x203440787e900d2 0x2c600482590016) (w 0x183c356883b02fd 0x11dc0a282030eb6 0x13c4362804508ce 0x203426587e904b2))) (q (q (w 0x1f0c3a3800b00d2 0x2c406b80e501be 0x42c004801300ba 0x10b405740458112) (w 0x114384800900bb 0x2c0ff8822808b 0x1a6430484a88163 0x31841cd86770146)) (q (w 0x2d8441e8903087e 0x2c41187f508de 0x158c0de40a38162 0x6bc19a81291396) (w 0xd62bc80eb006a 0x3fc0d781530291 0x10404f814d002a 0x206c262846f156a))))) (q (q (q (q (w 0x37c3a780b3006a 0x208c50d80a301ae 0x1f342bc87f50016 0x20bc00984630162) (w 0x11400480891026 0x1fd408a80dc802b 0x4c0058823104e 0x11440980890012)) (q (w 0x4e0228713002a 0x245a00ac0f50065 0x4a01ac4570816 0x3cc01940138ae6) (w 0x1d1404987268083 0x22635e872c808b 0x1dac23785b10642 0x203441287db0ab6))) (q (q (w 0x164009800b03b6 0x28e072877e813f 0x164372846f0599 0x175c4dd80048163) (w 0x11044b2867b032a 0x544040400588de 0x20543eb87470103 0x19405880f7000a)) (q (w 0x25c3b280a300aa 0x16404f83870026 0x20406186da800b 0x1eec23788590396) (w 0x1402c87cf0f86 0x1ca403289ee800b 0x1940fd40a38da6 0x1f5c3ee86dd08de)))) (q (q (q (w 0x1af43a840b180b2 0x2c40c280930ab6 0x25c52b83670146 0x1d9407280bf0026) (w 0x1cca051c059070e 0x912058c0930102 0x654366830f15a2 0x259433c8869010e)) (q (w 0x1c8c23784410382 0xe1c05887d70fc6 0x2c600980f700b2 0x1c5c39f8303109d) (w 0x28c07b80b10ea2 0x1641c380130eca 0x1af2051c0bf016a 0x1eec390808d0ab6))) (q (q (w 0x1405f80a30f9e 0x27c009809714ae 0x16c42db87e2800b 0x1f1c1138852813f) (w 0x4d40e540b18016 0x11bc2ce8b610a26 0xe1c42887cf0f86 0x164009809f0162)) (q (w 0x22441240b1861e 0x1f3c35e87208113 0x2c405f80890146 0x3a40c2835b0ab6) (w 0xb5404b8a570016 0x16009809f000a 0x11bc1c380a30599 0x143eb87db0f76)))))) (q (q (q (q (q (w 0x27c52b80590016 0x2512002c013012e 0x244c3e2839f0a16 0x2a8c48c8687098a) (w 0x12044c0650826 0x24407f40058ae6 0x24607b800d0426 0x1b6048806d00ed)) (q (w 0x1ac297841b0729 0x6e403c8011010e 0x118c07b841d089e 0x1d1c3728467102a) (w 0x2d9c21f85730e52 0x25c1c3828112a6 0x20342fa80e50026 0x18dc33c8c6b0016))) (q (q (w 0x1de002805911fa 0x15403280790de1 0x1e6084833c80cb 0x6e408985750f8a) (w 0x25c0f3872108c6 0x2c3e383670026 0x1f3c02c87c30f92 0x25c52b857300ee)) (q (w 0x2f6c40a40778026 0x16c42b987cf0123 0x164002801300ee 0x534059806c8147) (w 0x7dc06b86f10ea2 0x1fe44158b610186 0x1a036c73308de 0x12c48180650886)))) (q (q (q (w 0x1fe441583d303f6 0x1e399838708de 0x45c541890d0871 0x18fc3428ba5068e) (w 0x29c4d480d90042 0x2e406085c901ae 0x582010c46f18c2 0x79c0368021000e)) (q (w 0x209441587f9070e 0x1404b800b102a 0x16400980770b62 0x162b980a30af2) (w 0x11bc00282270435 0x34400b400780b2 0x153c2ba84510f8a 0x16400288bb0026))) (q (q (w 0x8401d824a8043 0xd1445d873d0f76 0x4c005801b000e 0x15cc02c846f000a) (w 0x86005880c800f 0x8401dc8bb0f85 0x1e003800500b2 0x1f1c3e4857301b9)) (q (w 0x1461b3805117b6 0x1640028007101a 0x2c028803b0016 0x1e002800700b2) (w 0x1a9201dc0930e41 0x2c00980070bce 0x7a2028c00b0fb6 0xd5433f85ed003a))))) (q (q (q (q (w 0x7663082f507a6 0x2fc16f806f0139 0x13c042803280cb 0x43c00883f10a5e) (w 0x21c0a28141075a 0x41c374814d04d6 0x2cc40b817309a6 0x7e43a58017035e)) (q (w 0x6e406b80df03de 0x162c2d88463003a 0x1cb423780070026 0x1fc440f805100ca) (w 0x1ef40058059000a 0x76005880d0016 0x159c0d6834d15c1 0x65c0ca82bd056e))) (q (q (w 0x20f403380d714ce 0x1c2bc85e70352 0x141a2838700d2 0x13e00985b100b2) (w 0x118c3e9830b002d 0x146009850b0b62 0x1b742288781002d 0x1964033854f0806)) (q (w 0x138c0288723017e 0x1641c38005099a 0x27d402780130b62 0x7402c846f009e) (w 0xadc1978954802f 0xd14237883d01ae 0x1a40cb8195070e 0x1c00985e70b42)))) (q (q (q (w 0x5c07c8059000a 0x179c62b4017803a 0x5c3eb8013000e 0x5e03280dc800f) (w 0xd945b4884709d9 0x13bc27a8a94809f 0x1942b9801680cb 0x5e266846f009e)) (q (w 0x13b40da83bd0ca5 0x17cc2fa865d0c8e 0x133403487350206 0x1b623c8477070e) (w 0x108402f81f31581 0x17e03480bf05be 0x202c00280510e51 0x36c071805f80be))) (q (q (w 0x74003801700da 0x17a036c059000a 0x1b4630883d01b6 0x1c00b8069070e) (w 0x15d402c8005003a 0x74003801700f6 0x1fa44078059000a 0x1640028007002e)) (q (w 0x1e0578005803a 0x27a00bc22d161d 0x1b4200ec0130ae6 0x1c5423780810bfa) (w 0x1c00e87010ae6 0x241a003c0050e0e 0x118c0dc811300f2 0x1400980970de6))))))))) (q (q (q (q (q (q (q (q (w 0x295c37f820111d6 0x1c1c0038013012e 0x1438a4007800a 0x1c2b980130b62) (w 0x313c2db8700800f 0x2bc37a83870eca 0x4c04b80050e0e 0x313c1ee8b44803b)) (q (w 0x4c04b80050e0e 0x1bd4284871480b3 0x1402c85b100bf 0x1e003801d0026) (w 0x23ac27185b7002d 0x4c38085750e16 0x26a40294017800a 0x1c3c38180510de6))) (q (q (w 0x1c1c005870d08de 0x2414029401d800a 0x1c1c1c3870f0e06 0x146002800b0e1a) (w 0x221c45e819513ed 0x6545054053870e 0x43c00881970a5e 0x84c0a083ad00aa)) (q (w 0x21c02980d7028a 0x6e40f7833504d6 0x1443798463029a 0x4c2d8801d0e16) (w 0x1b4462086ff099a 0x11bc005870d00ce 0x1c47580050e0e 0x241a008c005002e)))) (q (q (q (w 0x44002805f003a 0x1c22003c017000e 0x1bfa002c007000a 0xa42003c7010bce) (w 0x18a008c2a906ce 0x62c1788301026a 0x5e37684368027 0x179457680250ca5)) (q (w 0x115c052401d9246 0x745a18124804b 0xb1c015803280a3 0xf4099800d0092) (w 0x1401480ef01d2 0x14e00281268057 0x6642f2892300a1 0x1854323868f0286))) (q (q (w 0x17cc2fa85f710da 0xb1a028c4cd0bda 0xb840c3800f0262 0x3ac014857902de) (w 0x7fc4124055800a 0x1f8c015821680b3 0x2402a87cf0122 0xab2015c8150e2a)) (q (w 0x7c402ac0ff0866 0x1d4406b805f840e 0xe1c0348345107a 0x15e4237802b09c6) (w 0x209400481ff0f9e 0x1f8c38a88150016 0x18e40a8217000a 0x148400585e70035))))) (q (q (q (q (w 0x2054412802b00c6 0xae004800b0e2a 0x2d52031c0eb04e9 0x24005870d0a96) (w 0x3a036c02b0e12 0x61c06281910472 0xa42bc816f05c2 0x5a007c00501d6)) (q (w 0x394422883d0d0a 0xe1c41387cd0882 0x11bc05b836709e2 0x1f1c0418822802f) (w 0x5e237822f002e 0xb3c3eb83830589 0x3c00b880d0f86 0x3ac0318127007a))) (q (q (w 0x24036800b0052 0x1f82007c0050056 0xafc06b80510b56 0x5bc093822f107a) (w 0x1943e6874f0af2 0xe1c45d8345009e 0x1a40058beb09e2 0x4a031c00508de)) (q (w 0x78c57482250b66 0x2c5f580e50556 0xafa03bc41100d2 0x1f1c3b584851066) (w 0x104410c874b00ee 0x2c23780631046 0x3c2031c00500d2 0x10c1ec813f0666)))) (q (q (q (w 0x1f0c3a3857902de 0x203427888bb08f6 0x3c2a580631026 0xac004806d0016) (w 0x2f42e5400f800a 0x16fc4fd402b874e 0x1a3c0678a5d0686 0x17d42fb886d0c8e)) (q (w 0x2036c1650bda 0xbac00c4001800a 0x133403689cf020a 0x1a41548367033a) (w 0x1a4a036c0050632 0x185c44585bf157a 0x4144cc80191422 0x67403482a906ce))) (q (q (w 0x97a00cc005099a 0x7410284130c4a 0x6642e281cf090e 0x17dc43686150d1e) (w 0xaa41b385ed0be6 0x76266819d00d2 0x1a400e80190205 0x124019401988b6)) (q (w 0x360068133007a 0x4cc02681d50eb1 0x3a4006401d8262 0x14014800101de) (w 0x17ec06680ac801b 0x115c229802505b6 0x11d418e81ed0246 0x2dc015854e8093)))))) (q (q (q (q (q (w 0x5941c9803500ae 0x1334034845b08de 0x116c4f2402b870e 0x1b427783a4809b) (w 0x153401b4057899a 0x4f4039849902fa 0x2b0405a82110416 0x29c42df8abd0dda)) (q (w 0x18fc323884d1116 0x200c18c88830686 0x3ac01e8033001e 0x1b600280290002) (w 0x82c1bd8b750931 0x14007858b03d6 0x12fc12381a680e7 0x1cc0db87270b5e))) (q (q (w 0xb5403688070822 0x162c01480eb058a 0xcfc1b3800b001e 0x1438387fd0f82) (w 0x1f0440087fd00ae 0x1c1c005800f091a 0x1b600687d480af 0x1ff456b80190089)) (q (w 0x200c40087d5033a 0x123429c806d0f82 0x15c383800b001e 0x5ec07080368033) (w 0xcc16280458296 0x3ac00087d5007a 0x2722036c0050052 0x16c01287270ee6)))) (q (q (q (w 0x5441ac861f0c42 0xe141c5824704a2 0x77417f80a10dc6 0xc3c03488030822) (w 0xc943a28323063e 0x674265851f166a 0x1f5440387fd000a 0x6403687c11002)) (q (w 0x2c007870700ae 0xc64107401986ce 0x3ac01482c505aa 0x14384800b0e1a) (w 0xda02bc0190dfe 0x140bb81830226 0xb540fa8018806f 0x3ac01482c500ae))) (q (q (w 0xdc3904057800a 0x10b423787cd042a 0x15c3e387c3070e 0x4162803d0066) (w 0x64007802901d6 0x1c2202bc0050016 0x64005870d1882 0x21bc3e8406d80ae)) (q (w 0x64005831900da 0x1de37f806d80ae 0x2b4441816d1031 0x149c32983a70f6a) (w 0x5941c98035107a 0xe1c034846f0bd2 0xd9c3e18035899a 0x3c00587c70f92))))) (q (q (q (q (w 0x1dc03680570032 0x1b6006870080af 0x1840e680270741 0x29d2013c6570c1e) (w 0xe9c21c86770d32 0x172c012847f0816 0x26a42928685004e 0x6741c3846f0bd2)) (q (w 0x182c07380ed099a 0x641b3800f00da 0x2d5402b80af0e1e 0x1c8a012c019015e) (w 0x11bc01b888f028e 0x401e8033058a 0x15c0078029001a 0x138c00c802501ca))) (q (q (w 0x7643744027800a 0x11bc2e081e30e96 0x9c45d87db0b6e 0x9407280570016) (w 0x5a013c0050032 0x6dc00c80250016 0x3ac01382c500e6 0x9201bc0050052)) (q (w 0x18601b80191176 0x1044072846f0cfd 0x1ce331802280db 0xdc030806d1045) (w 0x640058025004e 0xcc02287d6804b 0x3ac00082c5007a 0x62013c0050052)))) (q (q (q (w 0x15c012802716f6 0x960058025101a 0xd14015803b0e79 0x1f241b3800f001a) (w 0x643dd800b0f8e 0x2d7402b80250dfe 0x9400587c70032 0x7c2006c0250f86)) (q (w 0x1bd40db80b3002a 0x59410a80490de6 0x1c3c386838708de 0x2c00787030e0e) (w 0x15e42f3816f0086 0xca00ac005001a 0xa41708001003a 0x6002816f0086))) (q (q (w 0x1240f880750e89 0x200c3f28115036e 0xafc3a24019800a 0x1c9c17380510246) (w 0x200403481650032 0x6600287e51006 0x11bc02780650069 0x5400c801d899a)) (q (w 0x10c2f384e30002 0x2c006857902de 0x1d2a012c005001e 0x37c10381f100aa) (w 0x64012844901ae 0x10c005800f002a 0x42bc85e702de 0x56002800d09c6))))))) (q (q (q (q (q (q (w 0x95c01981af0485 0x13439f87230166 0x1f5400387db068a 0x138c2f38001002a) (w 0x10c154800b001e 0x1e002800d02de 0x792000c0eb0001 0x6ec00ac1f102d2)) (q (w 0x201c12c808b016a 0x2fac2bc833f1002 0x400380690016 0x66002800d0e0e) (w 0x5d439380d700e5 0x6440387d50f0e 0x42bc800f0e0e 0x66002800d000e))) (q (q (w 0x9641183450e9d 0x64013c05d0e25 0x744114029800e 0x6dc00a401d8016) (w 0x560028579050e 0x96420884bf045e 0xcfc0148069003a 0x2c0008beb001e)) (q (w 0x7600680070032 0x1c5a014c00b15d1 0x104444582190046 0x5a40e680250c2e) (w 0xcc0dd819501e6 0x5d412180c50572 0x1a4014878703a2 0x2fac00c801d004e)))) (q (q (q (w 0x15e4005800f000e 0x34000816f0086 0xf6402f4007800a 0x1a41c388970e8e) (w 0x179c3fe8709101a 0x10c2bc800b09c6 0x1c006800102de 0x1c3fe4019800a)) (q (w 0x106412988b4803b 0xe8454e83e1077a 0x191c21c80cf1532 0x211446c886d0cba) (w 0xafc2f685f30bea 0x286c03488970e9e 0x1c4c41188270fea 0x140058beb0af2))) (q (q (w 0x90c020813e8047 0x237444f830f0dea 0x96002800b0e1a 0xb92013c2591139) (w 0x1d0438b807f0c86 0x290a014c2590e96 0x191c4a08347032a 0xafc2f985f50c2a)) (q (w 0x1a400a80270052 0x2fac2bc848d004a 0x8c12c833f0016 0x640b78043003a) (w 0x34000800f000e 0x600387d7000a 0xf64278847b0e8d 0x742bc800102ea))))) (q (q (q (q (w 0x10c00c88130042 0x14006800702de 0x1e22d804a8003 0x1437881d90ea1) (w 0x3e002813c801b 0x56a00ac0050505 0x140db4019800a 0x8600280ca803b)) (q (w 0x5ba011c00501a5 0x140c94025800a 0xa60028382804f 0x6ea015c0050365) (w 0x140c44037800a 0xf600281be8077 0x642020c0050385 0x141064043800a))) (q (q (w 0x126002821e808b 0x8da025c0050445 0x140d2404f800a 0x15e002824280ab) (w 0xa1a02fc0050509 0x141444061800a 0x1b6002828c80cb 0xa6a039c0051865)) (q (w 0x140864075800a 0x1e600282a080ef 0x72203dc0050565 0x1415f407f800a) (w 0x20e00282c28103 0x71a042c005011d 0x143c34087800a 0x16e002805a8117)))) (q (q (q (w 0x822047c0050189 0x1408d4091800a 0x1600280c68127 0x237202dc05b0029) (w 0x4b43b3409d861e 0x222c0088923017a 0x8401180328023 0x8c049800e8043)) (q (w 0x17c45388010801f 0x18fc3218647109a 0x27e00080ba8023 0xcc01180930031) (w 0xce00e805a8033 0x2200cc0830031 0x2600087ff0ae2 0x47409880430031))) (q (q (w 0x13c013813280b7 0x3dc20e84b1123e 0x114420186d10b3e 0x1a1424084851546) (w 0x1584007870d1352 0x2342d8855b0abe 0x24005846f012e 0x3e38a87130002)) (q (w 0x4ba013c0590fc5 0x2bac396881f0022 0x1cc0ff81110632 0x39415483670016) (w 0x1f82008c0530012 0x9c008882303fe 0x3e0058009001e 0x4638980970d01)))))) (q (q (q (q (q (w 0x15419a815d00f9 0x1ac09d4027804a 0x9c02080210262 0x1b1c55a8a9301ee) (w 0x20940128579098a 0x1f8c40e87cf0ff2 0x404b800b08de 0x12c428e8094804f)) (q (w 0x22420186db01ee 0x1f142628387156a 0x2342bc876b06ce 0x122c2378097004e) (w 0x9e00080090016 0x18142f0803f026d 0x102c115867b074e 0x22f421f80710826))) (q (q (w 0x2ad406c874f110e 0x131418781af01ae 0x1cc450d82b9057a 0x942bc805b000a) (w 0x208c41787cd00a6 0x9c3fa88271036 0x3c008800b08de 0x23a2007c0010012)) (q (w 0x2ea008c00f0002 0x3c004801117b6 0x1bf42f440118002 0x15401e857d0226) (w 0x25c2c585610ed6 0xae2013c001003a 0x35c08e843f1792 0x9403a838700aa)))) (q (q (q (w 0x400e88170f8a 0x2c013846f0ae2 0x1cac1c38214804f 0xfe2b88001102e) (w 0x24005846f004e 0x4008800f0d16 0xb8c03784f2801f 0x2aea008c46f049e)) (q (w 0x9e4ac80ab05b2 0x27c430d824911a5 0x1164037845505b2 0x44237802708de) (w 0x55c2888554804f 0x6bc0eb8a35047e 0x100c032807b00fe 0x1a14240848508a2))) (q (q (w 0x942bc86c71352 0x19c03686ff0da2 0x1c2c38685b11882 0x2423787150e26) (w 0x106000800b001e 0x202027c6a30011 0x15e4034807d06c6 0x11bc41287cf068a)) (q (w 0x206401340598016 0x4402889e908fa 0x1c840348c61016e 0x11bc1b387c90f8e) (w 0xae40ca80a88023 0x57c0218995066a 0xf400a816901ae 0x15e4012803700ea))))) (q (q (q (q (w 0xb5401540278002 0x194187815f1106 0x8c010843100ae 0x4452b84c1004e) (w 0x2c23785b100da 0x13c02c80630002 0x4600780090082 0x443f080730fc5)) (q (w 0x8600088e90023 0xd9c3e480350f8d 0x11bc01f402797b6 0x1ba436f80348057) (w 0x8cc11d8c130dd6 0xb40fe830f0572 0x35c44189950062 0xf403a82d502be))) (q (q (w 0x740308055002a 0x9c01285790056 0x3c004846f0042 0x27c00080110016) (w 0x10c4024400f8022 0x11c04b4011810e 0x114400980790dea 0x1a1455184810da2)) (q (w 0x1c2c057846f1352 0x1c2c0bc80010b6e 0x8c436340158002 0x5437f80250af2) (w 0x11bc05787130e16 0x10c402f40158002 0x61404b802900f2 0x440d881d003b)))) (q (q (q (w 0x240c42588bc8043 0x9e4128387098a 0xae03c84310121 0x3a404b8561004e) (w 0x9e00585b7030a 0x9c4178053002d 0xaa4005846f0042 0x1ba200bc01501ca)) (q (w 0x78c2d9874b0026 0x5c00d88bb0b82 0x394154800b08de 0x5e0078009002a) (w 0x205c3958387000d 0x158401985710002 0x1e005846f030a 0x1a00dc0010d15))) (q (q (w 0x54072801b0892 0x1e004800f002e 0x15842bc802b0f9d 0x21200bc185012e) (w 0x1f3402d80050af2 0x1f1200bc017105e 0x6e000881d0022 0x1794443819f148d)) (q (w 0x99c45780fd1566 0x4c2f686570d0a 0x19c20586db1352 0xe1c39080030302) (w 0x1f3c3e487c700a6 0x134c034846f06ce 0x12c06f89628007 0x19c1a6800d1352)))))))) (q (q (q (q (q (w 0x1a423788250d8e 0x15e401d8011004a 0x6c2db800b0006 0x1f342d98a568007) (w 0x5c001882f02d6 0x3c00080150016 0x1caa001c0070012 0x205c3e2808b009a)) (q (w 0xc00585710002 0xe004800f000e 0x11bc416809b1429 0x1e18c80030012) (w 0x1c34001842d0011 0x1c06a400d8016 0xc29c8009001a 0x2c5f340078016))) (q (q (w 0x354004400d8002 0x225403e400f8016 0x1415c8411035e 0x1dac3e3802500b6) (w 0x85c007842d0016 0x2400180070a72 0x2402e821700c6 0x32003c0030a72)) (q (w 0xc003800d8ae2 0x14e410b40078012 0x46064805c801f 0x1f1c02d80050109) (w 0x44216876b104a 0x1c00180090016 0x1140b589b6800b 0x2c00780290b66)))) (q (q (q (w 0x1c0018539000a 0xc004800d0002 0x684547885e8007 0x174c56381a30bda) (w 0x3941c384c5158a 0x1fa4384880b0632 0x1ca4005880d101e 0x242d8806d000b)) (q (w 0x1e0008003102a 0x13b4559819f005d 0x20fc21c8a590132 0x17cc42288d90cba) (w 0x225c3a380810bda 0x15e42698069070e 0x202c00387c3003e 0x203440787e90e12))) (q (q (w 0xc40a80090016 0x10c404340078002 0x7445d87c300ee 0x1c2440980070fae) (w 0x24005880d102a 0x14c00240078006 0x40018009102a 0x8c04e808e800b)) (q (w 0x1f0c00f82590a72 0x2054005880d000a 0x3600180070012 0x5a406b806908c1) (w 0x964006803700ea 0x143e1801f0af2 0x203440584c30e12 0x2440a80070016))))) (q (q (w 0x172a002c0010006 0x19e41d38ab3107e 0x1a6c0f0803912de 0xe1c00c847908ee) (w 0x16040b584f10cda 0x1f5c43c8029008a 0x14e428f84c3000a 0x2054005880d000e)) (q (w 0x1fa400487091016 0x15c40008003101e 0x80031016 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h28 h36 h44 h58 h59 h63 h64 h92 h106 h108 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u124 (R u108 (R u106 Z2252 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2261 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2265 106) 108) 124)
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
  have good : Claims4 f s2652399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4126 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2009,Z3460⟩,⟨(R Z326 u5 5),Z1230,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3746⟩,⟨(R (R Z589 u28 28) u44 44),Z1541,Z2767,(R Z3925 u76 76)⟩,⟨Z922,Z1765,(R u124 (R (R Z3100 u92 92) u122 122) 124),Z4009⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1130 21),(R (R Z2059 u100 100) u112 112),Z3525⟩,⟨Z406,(R (R Z1337 u92 92) u122 122),Z2594,Z3817⟩,⟨Z700,(R u63 Z1569 63),(R u63 Z2814 63),Z3945⟩,⟨Z954,(R (R u36 Z1842 36) u44 44),(R Z3209 u122 122),Z4032⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1170 85),(R (R Z2196 u41 41) u59 59),Z3615⟩,⟨Z473,Z1393,Z2647,Z3874⟩,⟨Z771,(R (R Z1627 u16 16) u28 28),(R Z2881 u64 64),Z3967⟩,⟨Z989,(R u37 Z1908 37),Z3320,(R Z4055 u107 107)⟩⟩,⟨⟨(R u36 Z157 36),Z1213,(R u106 Z2372 106),Z3660⟩,⟨Z520,Z1513,(R u124 Z2682 124),Z3905⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1657 u92 92),(R u121 Z2938 121),Z3988⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),Z3390,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4131 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),Z2019,Z3500⟩,⟨Z335,(R u121 Z1271 121),(R u121 Z2516 121),Z3761⟩,⟨(R Z643 u5 5),Z1545,Z2778,(R (R Z3931 u76 76) u112 112)⟩,⟨Z927,(R u36 Z1774 36),(R Z3155 u127 127),Z4017⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4155,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1141 21),(R u108 (R u106 Z2144 106) 108),Z3564⟩,⟨(R u65 Z434 65),Z1341,(R (R Z2618 u49 49) u59 59),Z3824⟩,⟨Z719,Z1580,Z2829,(R Z3952 u112 112)⟩,⟨Z967,(R u101 Z1889 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4037⟩⟩,⟨⟨(R u65 Z117 65),Z1187,(R (R Z2299 u41 41) u61 61),Z3619⟩,⟨(R u106 Z492 106),(R u85 Z1482 85),(R u36 Z2653 36),Z3883⟩,⟨Z775,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2894,Z3973⟩,⟨(R Z1011 u28 28),(R u37 Z1913 37),Z3325,Z4059⟩⟩,⟨⟨(R u36 Z161 36),Z1217,Z2383,Z3666⟩,⟨Z530,Z1519,(R u124 Z2691 124),Z3911⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),(R u121 Z2942 121),Z3992⟩,⟨(R u21 Z1049 21),(R u37 Z1971 37),Z3424,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4136 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u36 Z2028 36),Z3509⟩,⟨(R Z378 u16 16),Z1282,(R Z2564 u49 49),Z3776⟩,⟨(R Z669 u69 69),Z1554,Z2793,(R Z3935 u76 76)⟩,⟨Z932,Z1810,Z3194,Z4021⟩⟩,⟨⟨(R u65 Z67 65),Z1154,(R u108 (R u106 Z2156 106) 108),Z3572⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2636,Z3829⟩,⟨Z723,Z1587,Z2851,Z3957⟩,⟨Z971,(R u101 Z1894 101),(R u124 Z3301 124),Z4043⟩⟩,⟨⟨(R u65 Z130 65),Z1195,Z2329,Z3641⟩,⟨(R u106 Z504 106),(R u85 Z1493 85),Z2660,(R Z3895 u76 76)⟩,⟨Z811,Z1642,Z2907,Z3979⟩,⟨(R Z1015 u28 28),(R u101 Z1936 101),Z3333,Z4065⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1221,Z2389,Z3689⟩,⟨Z538,Z1530,(R u101 (R u85 Z2736 85) 101),Z3916⟩,⟨Z897,Z1712,(R u58 (R u57 Z2951 57) 58),(R Z4000 u112 112)⟩,⟨(R u85 Z1061 85),(R u101 Z1986 101),Z3434,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1111 85),Z2035,Z3515⟩,⟨Z402,Z1319,(R Z2589 u122 122),Z3789⟩,⟨Z690,(R u63 Z1560 63),Z2803,Z3941⟩,⟨Z943,(R u36 Z1825 36),Z3204,Z4027⟩⟩,⟨⟨Z88,(R u85 Z1166 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3579⟩,⟨Z462,(R Z1389 u92 92),Z2643,Z3854⟩,⟨Z755,(R Z1602 u127 127),Z2859,Z3963⟩,⟨Z982,(R u101 Z1901 101),(R (R Z3314 u112 112) u127 127),Z4048⟩⟩,⟨⟨(R u36 Z150 36),Z1200,Z2344,Z3653⟩,⟨Z515,Z1503,(R u124 Z2675 124),Z3901⟩,⟨(R (R Z829 u76 76) u112 112),(R Z1653 u92 92),Z2911,Z3984⟩,⟨Z1028,(R u101 Z1940 101),Z3341,Z4071⟩⟩,⟨⟨Z288,Z1225,(R u63 Z2399 63),Z3722⟩,⟨(R (R Z562 u76 76) u107 107),Z1537,Z2753,(R Z3921 u76 76)⟩,⟨Z906,(R Z1737 u42 42),(R u124 (R u121 Z3029 121) 124),Z4004⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),Z3446,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4127 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1076,Z2011,Z3465⟩,⟨Z331,Z1232,(R (R Z2459 u16 16) u64 64),Z3756⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1542,Z2768,(R Z3926 u76 76)⟩,⟨Z923,(R u36 Z1770 36),(R u121 Z3137 121),Z4010⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4150,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R u121 (R u106 Z2096 106) 121),Z3540⟩,⟨(R u1 Z408 1),(R (R Z1338 u92 92) u122 122),Z2613,Z3820⟩,⟨Z701,(R u63 Z1571 63),(R u63 Z2815 63),Z3946⟩,⟨Z956,(R (R u36 Z1843 36) u44 44),(R Z3210 u122 122),Z4034⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),Z2276,Z3616⟩,⟨Z476,Z1447,Z2648,Z3875⟩,⟨Z772,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2884 u64 64),Z3968⟩,⟨Z990,(R u37 Z1909 37),Z3321,(R Z4056 u112 112)⟩⟩,⟨⟨Z158,Z1214,(R u106 Z2374 106),Z3661⟩,⟨Z521,Z1514,(R u124 Z2684 124),(R Z3908 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1658 u92 92),(R u121 Z2939 121),Z3989⟩,⟨(R Z1040 u92 92),(R u37 Z1962 37),Z3399,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4133 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R u36 Z2022 36),Z3505⟩,⟨Z343,(R u121 Z1274 121),Z2537,Z3762⟩,⟨Z645,Z1546,Z2790,(R Z3932 u76 76)⟩,⟨Z928,(R u36 Z1775 36),Z3158,Z4018⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4158,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R u108 (R u106 Z2145 106) 108),Z3568⟩,⟨(R u65 Z441 65),Z1358,(R Z2619 u59 59),Z3825⟩,⟨Z720,Z1582,Z2838,Z3953⟩,⟨Z968,(R u101 Z1890 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z4040 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),Z1189,(R u101 Z2317 101),Z3620⟩,⟨(R u106 Z495 106),(R u85 Z1487 85),Z2654,Z3884⟩,⟨Z776,Z1634,Z2897,Z3974⟩,⟨Z1012,(R u101 Z1932 101),Z3327,Z4060⟩⟩,⟨⟨Z173,Z1218,(R u63 Z2385 63),Z3668⟩,⟨Z531,Z1525,(R Z2696 u100 100),Z3912⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),(R u121 Z2943 121),(R Z3997 u107 107)⟩,⟨(R u21 Z1053 21),(R u37 Z1972 37),Z3427,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4137 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R u36 Z2029 36),Z3510⟩,⟨Z391,Z1288,Z2583,Z3783⟩,⟨(R Z670 u69 69),(R u63 Z1557 63),Z2794,(R Z3936 u76 76)⟩,⟨Z934,(R (R Z1813 u100 100) u107 107),Z3198,(R Z4024 u107 107)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1156 85),(R u108 (R u106 Z2158 106) 108),Z3575⟩,⟨Z455,(R (R Z1366 u28 28) u59 59),Z2639,Z3830⟩,⟨(R Z747 u16 16),Z1591,(R Z2853 u127 127),Z3959⟩,⟨Z972,(R u101 Z1895 101),(R u124 Z3303 124),Z4044⟩⟩,⟨⟨Z139,Z1196,Z2332,Z3645⟩,⟨(R u106 Z505 106),Z1496,(R u36 Z2663 36),Z3896⟩,⟨Z817,Z1646,Z2908,Z3981⟩,⟨Z1016,(R u101 Z1937 101),Z3335,Z4066⟩⟩,⟨⟨(R Z270 u5 5),Z1222,(R u63 Z2390 63),Z3716⟩,⟨Z550,Z1532,(R u101 (R u85 Z2742 85) 101),(R Z3918 u76 76)⟩,⟨Z898,(R u36 Z1724 36),(R u58 (R u57 Z2953 57) 58),Z4001⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),Z3436,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),Z2047,Z3521⟩,⟨Z403,Z1320,(R Z2591 u122 122),Z3791⟩,⟨(R Z692 u16 16),(R u63 Z1562 63),Z2804,Z3942⟩,⟨Z944,(R u36 Z1837 36),(R Z3205 u122 122),Z4028⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1167 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3602⟩,⟨Z465,(R Z1390 u92 92),Z2644,Z3861⟩,⟨Z756,(R Z1603 u127 127),Z2863,Z3964⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),Z3317,Z4050⟩⟩,⟨⟨(R u36 Z151 36),Z1201,Z2345,Z3654⟩,⟨Z516,Z1504,Z2677,Z3902⟩,⟨Z830,(R Z1654 u92 92),(R u121 Z2935 121),Z3985⟩,⟨(R Z1036 u92 92),(R u101 Z1941 101),Z3378,Z4072⟩⟩,⟨⟨(R Z296 u69 69),Z1226,(R u63 Z2401 63),Z3724⟩,⟨Z567,Z1538,Z2764,(R Z3922 u76 76)⟩,⟨Z908,(R u106 Z1755 106),(R u121 Z3040 121),Z4005⟩,⟨(R u85 Z1068 85),(R u101 Z1997 101),Z3449,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4128 u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1077 21),(R u36 Z2016 36),Z3467⟩,⟨Z332,(R u121 Z1265 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3758⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1543,Z2769,(R Z3927 u76 76)⟩,⟨Z924,(R u36 Z1771 36),(R u121 Z3138 121),Z4013⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1132 21),(R u121 (R u106 Z2100 106) 121),Z3550⟩,⟨(R u1 Z411 1),(R Z1339 u122 122),(R (R Z2615 u49 49) u59 59),Z3821⟩,⟨Z705,(R u63 Z1572 63),(R u63 Z2823 63),Z3948⟩,⟨Z957,(R (R u36 Z1844 36) u44 44),(R u63 Z3231 63),Z4035⟩⟩,⟨⟨(R u1 Z104 1),Z1180,(R u37 Z2278 37),Z3617⟩,⟨(R Z484 u42 42),(R u85 Z1475 85),(R u36 Z2650 36),Z3880⟩,⟨Z773,(R (R Z1630 u16 16) u64 64),(R Z2885 u64 64),(R Z3971 u107 107)⟩,⟨Z1001,(R u37 Z1910 37),Z3322,Z4057⟩⟩,⟨⟨(R u36 Z159 36),Z1215,(R Z2379 u112 112),Z3663⟩,⟨Z522,Z1515,Z2686,(R Z3909 u112 112)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1666 1) 37),(R u121 Z2940 121),Z3990⟩,⟨(R Z1041 u92 92),(R u37 Z1969 37),Z3417,(R Z4083 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4134 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u36 Z2023 36),Z3506⟩,⟨Z346,(R u121 Z1277 121),Z2541,Z3763⟩,⟨Z647,Z1550,Z2791,(R Z3933 u76 76)⟩,⟨Z929,Z1785,(R (R Z3182 u61 61) u64 64),Z4019⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4159,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1143 21),(R u108 (R u106 Z2147 106) 108),Z3569⟩,⟨(R u65 Z443 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2623,Z3826⟩,⟨Z721,Z1584,Z2839,Z3954⟩,⟨Z969,(R u101 Z1891 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1191,(R u101 Z2322 101),Z3632⟩,⟨Z502,(R u85 Z1488 85),(R u36 Z2657 36),Z3885⟩,⟨Z805,Z1635,Z2900,Z3976⟩,⟨(R Z1013 u28 28),(R u101 Z1934 101),Z3328,Z4061⟩⟩,⟨⟨Z179,Z1219,Z2387,Z3670⟩,⟨Z532,Z1527,(R u37 (R u21 Z2710 21) 37),Z3913⟩,⟨Z895,(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),(R Z3998 u107 107)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1983,Z3432,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4139 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),(R u36 Z2030 36),Z3512⟩,⟨Z396,Z1305,Z2586,Z3784⟩,⟨Z671,Z1558,Z2797,(R Z3938 u76 76)⟩,⟨Z936,(R (R Z1815 u100 100) u107 107),Z3199,(R Z4025 u112 112)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1157 85),(R (R u106 Z2168 106) u122 122),Z3577⟩,⟨Z459,Z1378,Z2641,Z3831⟩,⟨(R Z748 u16 16),Z1596,(R Z2856 u127 127),Z3961⟩,⟨Z979,(R u101 Z1896 101),Z3305,Z4045⟩⟩,⟨⟨Z141,Z1197,Z2333,Z3651⟩,⟨(R Z506 u76 76),Z1500,(R u36 Z2666 36),Z3899⟩,⟨(R (R Z825 u76 76) u112 112),Z1648,Z2909,Z3982⟩,⟨Z1019,(R u101 Z1938 101),Z3337,(R Z4069 u107 107)⟩⟩,⟨⟨Z284,Z1223,(R u63 Z2392 63),Z3719⟩,⟨Z555,Z1533,(R u101 (R u85 Z2745 85) 101),(R Z3919 u76 76)⟩,⟨Z899,(R u36 Z1725 36),(R u58 (R u57 Z2955 57) 58),Z4002⟩,⟨(R u85 Z1064 85),(R u101 Z1988 101),Z3437,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4146,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,Z2053,Z3522⟩,⟨Z404,Z1331,(R Z2592 u122 122),Z3792⟩,⟨(R Z697 u16 16),(R u63 Z1563 63),Z2806,Z3943⟩,⟨Z945,(R (R u36 Z1839 36) u44 44),(R Z3206 u122 122),Z4029⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1168 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3613⟩,⟨Z470,(R Z1391 u92 92),Z2645,Z3866⟩,⟨Z761,(R Z1604 u127 127),Z2869,Z3965⟩,⟨Z985,(R u37 Z1906 37),Z3318,Z4051⟩⟩,⟨⟨Z155,Z1202,(R Z2354 u42 42),Z3656⟩,⟨Z518,Z1511,(R u124 Z2678 124),Z3903⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1655 u92 92),(R u121 Z2936 121),Z3986⟩,⟨(R Z1037 u92 92),Z1958,Z3384,Z4073⟩⟩,⟨⟨(R Z298 u69 69),Z1227,(R (R (R Z2429 u107 107) u112 112) u127 127),Z3733⟩,⟨(R (R Z587 u16 16) u44 44),Z1539,Z2765,(R Z3923 u76 76)⟩,⟨Z920,(R u106 Z1758 106),(R u124 (R u108 Z3084 108) 124),Z4006⟩,⟨(R u85 Z1069 85),(R u101 Z1998 101),Z3452,(R (R Z4124 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4129 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1078 21),(R u36 Z2017 36),Z3488⟩,⟨Z334,(R u121 Z1268 121),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3760⟩,⟨Z625,Z1544,Z2777,(R (R Z3930 u76 76) u107 107)⟩,⟨Z925,(R u36 Z1773 36),(R u121 Z3150 121),Z4014⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4154,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u121 Z2109 121),Z3563⟩,⟨(R u1 Z417 1),(R (R Z1340 u92 92) u122 122),(R (R Z2616 u49 49) u59 59),Z3823⟩,⟨Z718,(R u63 Z1573 63),(R u63 Z2824 63),(R Z3951 u107 107)⟩,⟨Z962,(R u37 (R Z1888 u5 5) 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z116 65),Z1182,(R u37 Z2285 37),Z3618⟩,⟨Z491,(R u85 Z1478 85),Z2651,Z3881⟩,⟨Z774,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2887,(R Z3972 u112 112)⟩,⟨(R Z1010 u28 28),(R u37 Z1911 37),Z3323,Z4058⟩⟩,⟨⟨(R u36 Z160 36),Z1216,Z2382,Z3665⟩,⟨Z528,Z1516,(R u124 Z2688 124),Z3910⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1672 1) 37),(R u121 Z2941 121),Z3991⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),Z3420,(R Z4084 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4135 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),Z2025,Z3508⟩,⟨Z363,(R u121 Z1280 121),Z2560,Z3764⟩,⟨Z648,Z1553,Z2792,(R Z3934 u76 76)⟩,⟨Z930,Z1791,Z3188,Z4020⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R u108 (R u106 Z2154 106) 108),Z3570⟩,⟨(R u65 Z446 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2630,Z3828⟩,⟨Z722,Z1585,Z2842,Z3956⟩,⟨Z970,(R u101 Z1892 101),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4042⟩⟩,⟨⟨(R u65 Z129 65),Z1193,Z2325,Z3635⟩,⟨(R u106 Z503 106),(R u85 Z1490 85),(R u36 Z2659 36),Z3886⟩,⟨Z806,Z1641,Z2906,Z3977⟩,⟨(R Z1014 u28 28),(R u101 Z1935 101),Z3331,Z4063⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1220,(R u63 Z2388 63),Z3680⟩,⟨Z533,Z1529,(R u37 (R u21 Z2716 21) 37),Z3914⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),(R (R u121 Z2945 121) u122 122),(R Z3999 u112 112)⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),Z3433,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),Z2031,Z3514⟩,⟨Z400,(R (R Z1309 u25 25) u28 28),(R Z2588 u122 122),Z3787⟩,⟨Z681,Z1559,Z2802,Z3940⟩,⟨Z941,(R u36 Z1824 36),Z3200,Z4026⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),Z2188,Z3578⟩,⟨Z460,(R Z1388 u92 92),Z2642,Z3832⟩,⟨(R Z749 u16 16),(R Z1601 u127 127),(R Z2858 u127 127),Z3962⟩,⟨Z980,(R u101 Z1898 101),(R u124 Z3308 124),Z4046⟩⟩,⟨⟨Z149,Z1199,Z2343,Z3652⟩,⟨Z512,Z1501,Z2674,Z3900⟩,⟨(R (R Z826 u76 76) u112 112),Z1652,Z2910,Z3983⟩,⟨Z1022,(R u101 Z1939 101),Z3339,(R Z4070 u112 112)⟩⟩,⟨⟨Z287,Z1224,(R u63 Z2394 63),Z3721⟩,⟨(R (R Z560 u76 76) u107 107),Z1536,(R u101 (R u85 Z2746 85) 101),(R Z3920 u76 76)⟩,⟨Z901,(R u36 Z1728 36),(R u124 (R u121 Z3027 121) 124),Z4003⟩,⟨(R u85 Z1065 85),(R u101 Z1995 101),Z3439,Z4096⟩⟩⟩,⟨⟨⟨⟨Z35,Z4148,Z35,Z35⟩,Z1129,(R (R Z2058 u100 100) u112 112),Z3524⟩,⟨Z405,(R (R Z1336 u92 92) u122 122),(R Z2593 u122 122),Z3816⟩,⟨Z698,(R u63 Z1566 63),(R u63 Z2811 63),Z3944⟩,⟨Z946,(R (R u36 Z1840 36) u44 44),(R Z3207 u122 122),Z4030⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1169 85),(R (R Z2195 u44 44) u59 59),Z3614⟩,⟨Z471,(R Z1392 u92 92),Z2646,Z3868⟩,⟨Z762,Z1606,(R Z2880 u64 64),Z3966⟩,⟨Z988,(R u37 Z1907 37),Z3319,Z4052⟩⟩,⟨⟨(R u36 Z156 36),Z1206,(R u106 Z2361 106),Z3658⟩,⟨Z519,Z1512,Z2680,Z3904⟩,⟨(R u21 (R u1 Z842 1) 21),Z1656,(R u121 Z2937 121),Z3987⟩,⟨Z1038,(R u37 Z1959 37),Z3388,Z4074⟩⟩,⟨⟨(R Z323 u5 5),Z1228,(R (R Z2456 u44 44) u64 64),Z3742⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1540,Z2766,(R Z3924 u76 76)⟩,⟨Z921,(R Z1761 u100 100),(R u124 (R u108 Z3095 108) 124),Z4008⟩,⟨(R u85 Z1073 85),(R u101 Z2000 101),Z3458,(R Z4125 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
