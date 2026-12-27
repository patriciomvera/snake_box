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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664225296) (lf 57349) (lf 57349)) (lf 1925293) (lf 16040714439) (lf 1007735)) (node (node (lf 86321394720901) (lf 139649252048936) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834789) (lf 122060220711062) (lf 8389615677)) (node (node (lf 47830836371463) (lf 139653412798566) (lf 47830836371463) (lf 47830836371463)) (lf 9298010295745849426076) (lf 69825498701855) (lf 3178789)) (node (lf 8191210140077751713934) (lf 118211393151111) (lf 1908841) (lf 3490133))) (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 15101206733) (lf 2056371)) (node (node (lf 927837191354310790) (lf 14228676692) (lf 927837191354310790) (lf 927837191354310790)) (lf 1098981675319574676) (lf 8255135771) (lf 69826438225983)) (node (lf 1228936) (lf 12819341489) (lf 140202699612375) (lf 3522863)) (node (lf 95119098552453) (lf 936859236700815496) (lf 16712016073) (lf 3375457))) (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 11879702671) (lf 14698602707) (lf 8121147495)) (node (node (lf 10403111059) (lf 116561655005256) (lf 10403111059) (lf 10403111059)) (lf 8254906427) (lf 68725987057749) (lf 3252619)) (node (lf 981871590655615122) (lf 1613893) (lf 123709958095056) (lf 3244349)) (node (lf 96218610196615) (lf 1794255) (lf 16980484301) (lf 3244397))) (node (node (node (lf 11342520455) (lf 1925155) (lf 11342520455) (lf 11342520455)) (lf 11879686313) (lf 1098999269653250196) (lf 2040040)) (node (node (lf 14295408787) (lf 126458199326806) (lf 14295408787) (lf 14295408787)) (lf 68723570745373) (lf 139103322218701) (lf 3358995)) (node (lf 990895282651824268) (lf 47834058006599) (lf 61029942616163) (lf 3342663)) (node (lf 128104984289447) (lf 15906480325) (lf 140203773452495) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 16040714383) (lf 1007699)) (node (node (lf 918828891648401540) (lf 116560312827956) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136125476) (lf 66526426882133) (lf 139105067049149)) (node (node (lf 10671546515) (lf 16913358972) (lf 10671546515) (lf 10671546515)) (lf 4228243487) (lf 52232641437727) (lf 3326245)) (node (lf 53328528777233) (lf 8486466157489704943750) (lf 66527500509225) (lf 3473751))) (node (node (node (lf 11074084997) (lf 136349911810076) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 123709085524113) (lf 1126034062429536434)) (node (node (lf 792713258540826760) (lf 15033983072) (lf 792713258540826760) (lf 792713258540826760)) (lf 3422871575) (lf 16846135515) (lf 140204511576254)) (node (lf 50029859676187) (lf 12752224432) (lf 122609976598687) (lf 3391797)) (node (lf 12148121765) (lf 647245) (lf 909419) (lf 3514795))) (node (node (node (lf 13355786375) (lf 138549069316126) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 51132995510293) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 15772221512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107355) (lf 51132995575837) (lf 3350935)) (node (lf 51129237069837) (lf 11953868503918561476612) (lf 15101296848) (lf 3350935)) (node (lf 126455515512999) (lf 1053962173398220994) (lf 16980484269) (lf 3482023))) (node (node (node (lf 11342520453) (lf 98967321215016) (lf 11342520453) (lf 11342520453)) (lf 1450129) (lf 103367511432038939215151174) (lf 8389615675)) (node (node (lf 14295474325) (lf 138552827412566) (lf 14295474325) (lf 14295474325)) (lf 16980091067) (lf 121510330736797) (lf 3277079)) (node (lf 34636831121431) (lf 56629748359175) (lf 61029808136231) (lf 3490121)) (node (lf 1044931881915957412) (lf 8707854109071898083468) (lf 16040960209) (lf 3342715)))) (node (node (node (node (lf 1597575) (lf 10469269532) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 12396644407632502292496) (lf 679987)) (node (node (lf 43432789811215) (lf 12080472116) (lf 43432789811215) (lf 43432789811215)) (lf 1387141674136010772) (lf 53332287332425) (lf 1139548161054572732)) (node (node (lf 14429642887) (lf 139654620758136) (lf 14429642887) (lf 14429642887)) (lf 12819325087) (lf 140202833862875) (lf 3457321)) (node (lf 319523) (lf 99135754527527676485877828) (lf 16712016103) (lf 3178845))) (node (node (node (lf 11074183301) (lf 92369580261406) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 1728595) (lf 16712114357)) (node (node (lf 936845489248239752) (lf 1597547) (lf 936845489248239752) (lf 936845489248239752)) (lf 1396180759832051734) (lf 14698569883) (lf 8523849825)) (node (lf 87421711769747) (lf 565315) (lf 9371954918371161129118) (lf 3522869)) (node (lf 3154452519) (lf 876623) (lf 1958123) (lf 3228003))) (node (node (node (lf 13355901063) (lf 548899) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 12544200348022960848916) (lf 974935)) (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 9224227824150620029082) (lf 139103322218715) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 14295834821) (lf 15637979301) (lf 3260741)) (node (lf 22542605918217) (lf 6241755205) (lf 13503516619794991923246) (lf 3252619))) (node (node (node (lf 13490266249) (lf 116559507521576) (lf 13490266249) (lf 13490266249)) (lf 3557187603) (lf 103367511432038939215052822) (lf 114248139091603012690067514)) (node (node (lf 117108525670533) (lf 15772418144) (lf 117108525670533) (lf 117108525670533)) (lf 12685058205) (lf 9298167940976811278492) (lf 3490077)) (node (lf 86441664369572614550798358) (lf 98531217785703672605851654) (lf 108203214782563847118569510) (lf 3260747)) (node (lf 385069) (lf 7449731143) (lf 15906709681) (lf 3359103)))) (node (node (node (node (lf 4630585349) (lf 13087506460) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 123709085573265) (lf 2007251)) (node (node (lf 96217938911367) (lf 139650057355316) (lf 96217938911367) (lf 96217938911367)) (lf 134702859460757) (lf 6376104027) (lf 8523833407)) (node (lf 10067542152) (lf 17114325151) (lf 123710025162911) (lf 3195179)) (node (lf 29140078370853) (lf 114912455614661) (lf 2040041) (lf 3211615))) (node (node (node (lf 1543577607) (lf 109961766567966) (lf 1543577607) (lf 1543577607)) (lf 7449468943) (lf 5839151123) (lf 2007253)) (node (node (lf 82814444134824463330082835) (lf 16912449603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228358203) (lf 53332555817045) (lf 3162371)) (node (lf 120407060603027) (lf 1614019) (lf 6510338129) (lf 3506487)) (node (lf 56627600613383) (lf 1679555) (lf 1639370194860736556) (lf 3408231))) (node (node (node (lf 40134925950983) (lf 14362001443) (lf 40134925950983) (lf 40134925950983)) (lf 11879702697) (lf 990909030104334484) (lf 16712106216)) (node (node (lf 46732801122309) (lf 136353669906516) (lf 46732801122309) (lf 46732801122309)) (lf 68723570860061) (lf 139103053766813) (lf 3244301)) (node (lf 121508719730843) (lf 117111747289221) (lf 1099005867595432100) (lf 3211591)) (node (lf 10920940888539839889416) (lf 14832771277) (lf 16040911023) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 11275165736) (lf 24740957921293) (lf 24740957921293)) (lf 12148170899) (lf 122609976533143) (lf 17114816731)) (node (node (lf 2080563219) (lf 15435915366) (lf 2080563219) (lf 2080563219)) (lf 16980091037) (lf 53332690034719) (lf 3522847)) (node (lf 855771350710796430) (lf 127008023060679) (lf 1071984270166999206) (lf 3211601)) (node (lf 483363) (lf 14027448519) (lf 1071986469257216176) (lf 3342721))))) (node (node (node (node (node (lf 155653) (lf 13087408144) (lf 155653) (lf 155653)) (lf 1532079) (lf 13893165199) (lf 974931)) (node (node (lf 112710479126669) (lf 12080144436) (lf 112710479126669) (lf 112710479126669)) (lf 33538661834773) (lf 999917328870719638) (lf 68727731888189)) (node (node (lf 5838725143) (lf 16643981419) (lf 5838725143) (lf 5838725143)) (lf 1564735) (lf 69825364451415) (lf 3195173)) (node (lf 18144022470673) (lf 127008023044231) (lf 66527500755017) (lf 3539285))) (node (node (node (lf 78582687194285503361908741) (lf 126454307012636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11611185293) (lf 123709085556881) (lf 1859795)) (node (node (lf 26940249612297) (lf 14362001475) (lf 26940249612297) (lf 26940249612297)) (lf 1098977826827436180) (lf 104576584825608357357961242) (lf 115457101795695841518534718)) (node (lf 1212552) (lf 12752224432) (lf 122610245099679) (lf 3178801)) (node (lf 11611218085) (lf 1044945627757707400) (lf 16712016041) (lf 3408225))) (node (node (node (lf 4765048839) (lf 10604077086) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 14430134419) (lf 8121147479)) (node (node (lf 12013723795) (lf 117661166649416) (lf 12013723795) (lf 12013723795)) (lf 8254873627) (lf 53332555767837) (lf 3260675)) (node (lf 981886983952629915) (lf 46734412161093) (lf 15101313244) (lf 3326269)) (node (lf 127005338443943) (lf 1925327) (lf 16980484269) (lf 3211631))) (node (node (node (lf 13490004103) (lf 16643981347) (lf 13490004103) (lf 13490004103)) (lf 11879686289) (lf 1761367) (lf 2056315)) (node (node (lf 117110136283283) (lf 14362173526) (lf 117110136283283) (lf 117110136283283)) (lf 11658900734477227884572) (lf 123709890863261) (lf 3490067)) (node (lf 1302559) (lf 56630151028807) (lf 57731273252903) (lf 3375433)) (node (lf 97318121808009) (lf 13758931085) (lf 140203773452463) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 1712209) (lf 1007667)) (node (node (lf 918828892453707908) (lf 117659824472116) (lf 918828892453707908) (lf 918828892453707908)) (lf 1387141674136125460) (lf 53332287348809) (lf 139104127525053)) (node (node (lf 14429642899) (lf 17046683755) (lf 14429642899) (lf 14429642899)) (lf 8523341871) (lf 69825364418591) (lf 3309863)) (node (lf 1297089471455674396) (lf 1646665) (lf 1908967) (lf 3490135))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 14027399313) (lf 16980582645)) (node (node (lf 936828446616682632) (lf 15435874371) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228177943) (lf 14832853147) (lf 140203706269886)) (node (lf 10404368998033204142098) (lf 1556656) (lf 140202699579551) (lf 3424565)) (node (lf 12148056197) (lf 745549) (lf 876643) (lf 3539297))) (node (node (node (lf 11208351879) (lf 139648580960286) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 12544200349672429731908) (lf 1040503)) (node (node (lf 1220629) (lf 136352864600136) (lf 1220629) (lf 1220629)) (lf 12819325083) (lf 68725718556701) (lf 3391749)) (node (lf 51131384569883) (lf 117111747322053) (lf 1859683) (lf 3547567)) (node (lf 126455112851590) (lf 1679437) (lf 1957999) (lf 3359091))) (node (node (node (lf 13490004101) (lf 11274838056) (lf 13490004101) (lf 13490004101)) (lf 1466419) (lf 103366625961301253300994070) (lf 8523833435)) (node (node (lf 12147925125) (lf 139652339056726) (lf 12147925125) (lf 12147925125)) (lf 103916399665309) (lf 139103053717661) (lf 3277083)) (node (lf 34636696870935) (lf 56630687948871) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 16040960177) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 123709085573321) (lf 13651140118577370775602)) (node (node (lf 9961593105864873598982) (lf 15772057652) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 103915996995733) (lf 66526963769429) (lf 1139548160517701820)) (node (node (lf 118208171532423) (lf 139654889193596) (lf 118208171532423) (lf 118208171532423)) (lf 17114325179) (lf 123710025195679) (lf 3506473)) (node (lf 417827) (lf 99135754527523827993837576) (lf 15638257865) (lf 3244381))) (node (node (node (lf 13221666949) (lf 98966650126366) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 5839167571) (lf 2072821)) (node (node (lf 1543675923) (lf 1925315) (lf 1543675923) (lf 1543675923)) (lf 1396180759026647062) (lf 16846119067) (lf 8523817057)) (node (lf 102815008792731) (lf 581699) (lf 9371950412022486253726) (lf 3359031)) (node (lf 56628003282983) (lf 876635) (lf 1925347) (lf 3309923))) (node (node (node (lf 13356032135) (lf 1597475) (lf 13356032135) (lf 13356032135)) (lf 26941055115281) (lf 12544200349672429617172) (lf 2039929)) (node (node (lf 29139004465157) (lf 123159530176596) (lf 29139004465157) (lf 29139004465157)) (lf 1548349) (lf 123709890977949) (lf 3383707)) (node (lf 85837127663780156267462668) (lf 117111478853765) (lf 1099008067021586628) (lf 3293509)) (node (lf 57727112241189) (lf 7315497029) (lf 13503584176538449985582) (lf 3375481))) (node (node (node (lf 7379454313395251101828) (lf 117659019165736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 483379) (lf 103367511432038389123694614) (lf 17114833147)) (node (node (lf 117110136283269) (lf 136354475212896) (lf 117110136283269) (lf 117110136283269)) (lf 16980091061) (lf 9298154428528259072156) (lf 3522845)) (node (lf 86441664369572614550798350) (lf 98531217821735768159698950) (lf 131407277777095) (lf 3293515)) (node (lf 483373) (lf 5302181903) (lf 15638077617) (lf 3383707)))) (node (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (lf 12685025453) (lf 14027448465) (lf 2007219)) (node (node (lf 113810124955783) (lf 13422362691) (lf 113810124955783) (lf 113810124955783)) (lf 134702322458773) (lf 8255152219) (lf 8523735103)) (node (lf 10067542152) (lf 140200551866527) (lf 140202833862863) (lf 3244331)) (node (lf 29139809902597) (lf 128106595147913) (lf 1908937) (lf 3277151))) (node (node (node (lf 4764803079) (lf 116558836432926) (lf 4764803079) (lf 4764803079)) (lf 91277957943850287122137102) (lf 14430150867) (lf 2007221)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 4094124083) (lf 68725718605909) (lf 3187075)) (node (lf 120409073885339) (lf 1630403) (lf 106389051217826615441096736) (lf 3522871)) (node (lf 6912598055) (lf 1794253) (lf 2072813) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 15033172003) (lf 40134926016521) (lf 40134926016521)) (lf 11879702673) (lf 1098999269653364884) (lf 16712106216)) (node (node (lf 10182836931262867980292) (lf 138552693194836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33538661785629) (lf 123709890928845) (lf 3211535)) (node (lf 846763051944411276) (lf 14295801989) (lf 1099008066618687652) (lf 3227975)) (node (lf 10920940892388331929608) (lf 15906513101) (lf 17114718415) (lf 3473785))) (node (node (node (lf 42333143965709) (lf 15771959336) (lf 42333143965709) (lf 42333143965709)) (lf 12550824083) (lf 122060220809414) (lf 17114816699)) (node (node (lf 47830836371475) (lf 15772467302) (lf 47830836371475) (lf 47830836371475)) (lf 103915996946589) (lf 53332690001999) (lf 3178785)) (node (lf 999886538786652302) (lf 118210990497927) (lf 1044962122311188646) (lf 3375445)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 130857723101360) (lf 85771570872336))))) (node (node (node (node (node (lf 155655) (lf 123154966773776) (lf 155655) (lf 155655)) (lf 1925295) (lf 16040845519) (lf 974899)) (node (node (lf 95118293049477) (lf 13087703092) (lf 95118293049477) (lf 95118293049477)) (lf 29140480991253) (lf 53332287348821) (lf 8389369917)) (node (node (lf 5838659591) (lf 16644923512) (lf 5838659591) (lf 5838659591)) (lf 4228341791) (lf 52232909938719) (lf 3227941)) (node (lf 53328528793629) (lf 7896134315035445444742) (lf 66527500754985) (lf 3359063))) (node (node (node (lf 9463472261) (lf 10469859356) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 14027432081) (lf 1859763)) (node (node (lf 82209907356971112272592904) (lf 14362894422) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 9002857884217955877012) (lf 14967087323) (lf 140204511707358)) (node (lf 17044376608787) (lf 12752224432) (lf 140202699612319) (lf 3211569)) (node (lf 12148088997) (lf 1044949476249747592) (lf 15638012073) (lf 3440993))) (node (node (node (lf 10134560903) (lf 15771877406) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 8043744303020015894674) (lf 991351)) (node (node (lf 14161207443) (lf 123158724870216) (lf 14161207443) (lf 14161207443)) (lf 94905178124558541550665754) (lf 68725987057693) (lf 3293443)) (node (lf 981886983818403986) (lf 46734143692805) (lf 123709958095056) (lf 3277119)) (node (lf 127004935774343) (lf 1794243) (lf 15906480301) (lf 3285391))) (node (node (node (lf 110512261111943) (lf 16912449571) (lf 110512261111943) (lf 110512261111943)) (lf 1450157) (lf 48934106587159) (lf 8523849851)) (node (node (lf 10537312389) (lf 15772336214) (lf 10537312389) (lf 10537312389)) (lf 12685107381) (lf 139103322218653) (lf 3178773)) (node (lf 18144022454295) (lf 56630687899719) (lf 61029808365639) (lf 3408201)) (node (lf 128104984289417) (lf 15906611405) (lf 140203773255855) (lf 3277179)))) (node (node (node (node (lf 1597573) (lf 139647641436176) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 44535523123217) (lf 811091)) (node (node (lf 17043571204103) (lf 123157382692916) (lf 17043571204103) (lf 17043571204103)) (lf 1387137825643986964) (lf 66526963769431) (lf 1139548161054703836)) (node (node (lf 10671546503) (lf 17047576702) (lf 10671546503) (lf 10671546503)) (lf 8523341855) (lf 105785658228184424664121374) (lf 3375401)) (node (lf 1297089471455674384) (lf 48933166964805) (lf 15638257865) (lf 3539287))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 15101206673) (lf 2040053)) (node (node (lf 936845489248256140) (lf 15436636262) (lf 936845489248256140) (lf 936845489248256140)) (lf 1396149972701069334) (lf 14967070931) (lf 1148555359906676926)) (node (lf 10404369013426501156891) (lf 1540272) (lf 140202699514015) (lf 3473717)) (node (lf 810742502202318980) (lf 876621) (lf 1007723) (lf 3162467))) (node (node (node (lf 13355835527) (lf 11274616867) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 12544200349672429731860) (lf 7986798679)) (node (node (lf 29139004465171) (lf 138551887888456) (lf 29139004465171) (lf 29139004465171)) (lf 16845889723) (lf 105181121531399715726917660) (lf 3482023)) (node (lf 85835946946058649289785356) (lf 13758963909) (lf 13060772241828601151522) (lf 3178821)) (node (lf 126455515504774) (lf 5436448837) (lf 69826438291535) (lf 3391859))) (node (node (node (lf 11342585993) (lf 13087604776) (lf 11342585993) (lf 11342585993)) (lf 434227) (lf 103367511432038939215151126) (lf 8523833403)) (node (node (lf 14295408773) (lf 126458870415456) (lf 14295408773) (lf 14295408773)) (lf 139100906021045) (lf 139103053652125) (lf 3326235)) (node (lf 52231030431771) (lf 56630687883271) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 1044931881915957384) (lf 6376005711) (lf 16040927409) (lf 3416479)))) (node (node (node (node (lf 106662426886276) (lf 98966515908636) (lf 106662426886276) (lf 106662426886276)) (lf 4094009357) (lf 14027448521) (lf 2056437)) (node (node (lf 87420906365063) (lf 136351522422836) (lf 87420906365063) (lf 87420906365063)) (lf 99517816152213) (lf 66526426865737) (lf 1139544861982818492)) (node (lf 963857191810515078) (lf 12819226783) (lf 123710025162959) (lf 3522857)) (node (lf 811043) (lf 99135754527527676485877768) (lf 15638257833) (lf 3277149))) (node (node (node (lf 13221798021) (lf 10603749406) (lf 13221798021) (lf 13221798021)) (lf 4228243471) (lf 6107603027) (lf 16980549845)) (node (node (lf 3422724115) (lf 16643981379) (lf 3422724115) (lf 3422724115)) (lf 1396180759831953430) (lf 9224371956933029675162) (lf 8389599329)) (node (lf 120407194837147) (lf 680003) (lf 1843297) (lf 3408183)) (node (lf 2751782919) (lf 12175328519692063703106) (lf 2056427) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 13422362659) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1369121227842879504) (lf 121510330671253) (lf 8121147481)) (node (node (lf 46731190509573) (lf 126458065109076) (lf 46731190509573) (lf 46731190509573)) (lf 33539064504349) (lf 139103053766869) (lf 3178761)) (node (lf 85837127663781805736230924) (lf 13490495621) (lf 1099008067021586596) (lf 3342661)) (node (lf 26940786647049) (lf 5167947789) (lf 17114718439) (lf 3408249))) (node (node (node (lf 1155085) (lf 123156577386536) (lf 1155085) (lf 1155085)) (lf 417811) (lf 122609976631495) (lf 16980599003)) (node (node (lf 7822230220957683957892) (lf 138553498501216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12684992669) (lf 1826911) (lf 3359007)) (node (lf 86441664369572614550765582) (lf 118211393167559) (lf 128108608413863) (lf 3342667)) (node (lf 385059) (lf 7449862223) (lf 130857723298000) (lf 3506559)))) (node (node (node (node (lf 2483200005) (lf 116558702215196) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 123709085556937) (lf 2056419)) (node (node (lf 927837190414786694) (lf 13423370312) (lf 927837190414786694) (lf 927837190414786694)) (lf 846776247694688404) (lf 6376087635) (lf 8523604031)) (node (lf 1228948) (lf 140200551768223) (lf 123710025097375) (lf 3309867)) (node (lf 10773096719422698307588) (lf 114912455598217) (lf 1908905) (lf 3318163))) (node (node (node (lf 4764852231) (lf 117658348077086) (lf 4764852231) (lf 4764852231)) (lf 11879702695) (lf 14698586323) (lf 16443416757)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 8254890043) (lf 51133398294557) (lf 3195139)) (node (lf 102815008776339) (lf 1728707) (lf 123710025212113) (lf 3359035)) (node (lf 6912532487) (lf 1925325) (lf 1941709) (lf 3506535))) (node (node (node (lf 9740205138888510980100) (lf 15435874339) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450159) (lf 1098995421161226388) (lf 2040052)) (node (node (lf 10537312403) (lf 139652204838996) (lf 10537312403) (lf 10537312403)) (lf 68723570810925) (lf 139103322218709) (lf 3244303)) (node (lf 990878240020267148) (lf 7822338331541218279556) (lf 1099008067021340836) (lf 3260743)) (node (lf 10920940892388331913224) (lf 14027432077) (lf 17114718383) (lf 3506553))) (node (node (node (lf 9887797121270329483268) (lf 136350717116456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102266662445202) (lf 122060220809366) (lf 2072701)) (node (node (lf 5838659603) (lf 136354877866086) (lf 5838659603) (lf 5838659603)) (lf 139100905971885) (lf 69825498701911) (lf 3211553)) (node (lf 999903581552459926) (lf 127007083520135) (lf 1071984270166769830) (lf 3391829)) (node (lf 1433773) (lf 16040730831) (lf 130857454665904) (lf 86871082516496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771762704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 14966972559) (lf 1007715)) (node (node (lf 112710479093893) (lf 109963242962996) (lf 112710479093893) (lf 112710479093893)) (lf 33538661720085) (lf 48934106603593) (lf 14020088513050138345532)) (node (node (lf 10256777031044682629126) (lf 16912449643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8523341883) (lf 69825364418639) (lf 3309861)) (node (lf 53328528793617) (lf 8486430125394151096454) (lf 57731273269289) (lf 3408215))) (node (node (node (lf 10000343173) (lf 15771861020) (lf 10000343173) (lf 10000343173)) (lf 12684992653) (lf 15101206729) (lf 1728691)) (node (node (lf 82209907429036952849072140) (lf 15033172035) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1098981675319459988) (lf 14832853203) (lf 140204511707326)) (node (lf 32437673631771) (lf 1556668) (lf 140202699579599) (lf 3375413)) (node (lf 11342749829) (lf 1044949476249731208) (lf 893035) (lf 3490145))) (node (node (node (lf 11208302727) (lf 136350046027806) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 1744981) (lf 8523800679)) (node (node (lf 14161240211) (lf 126457259802696) (lf 14161240211) (lf 14161240211)) (lf 12819341499) (lf 68725718556749) (lf 3326211)) (node (lf 981886983952621714) (lf 11953832472922519257092) (lf 15101313232) (lf 3326271)) (node (lf 95668787273862) (lf 1925339) (lf 16980484301) (lf 3342703))) (node (node (node (lf 9731907717) (lf 17046683683) (lf 9731907717) (lf 9731907717)) (lf 1450153) (lf 52232641372183) (lf 8389615707)) (node (node (lf 12147990677) (lf 136353804124246) (lf 12147990677) (lf 12147990677)) (lf 12685107357) (lf 139103053717709) (lf 3227925)) (node (lf 34636831121435) (lf 47833655336967) (lf 61029808365607) (lf 3457353)) (node (lf 792726454291169416) (lf 14832738445) (lf 9372022478413690945710) (lf 3309947)))) (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 53331750363153) (lf 811059)) (node (node (lf 25840603766799) (lf 126455917625396) (lf 25840603766799) (lf 25840603766799)) (lf 11363464594523139899412) (lf 66526426882121) (lf 1139548161054703804)) (node (node (lf 14429708439) (lf 138555109113976) (lf 14429708439) (lf 14429708439)) (lf 11732696719070832476190) (lf 123710025195735) (lf 3408169)) (node (lf 303139) (lf 40136939708425) (lf 15638257833) (lf 3490139))) (node (node (node (lf 13221601413) (lf 10603487262) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 8265082710607389065360) (lf 16712114389)) (node (node (lf 936845489248256136) (lf 1925187) (lf 936845489248256136) (lf 936845489248256136)) (lf 1396180759832051750) (lf 14967070875) (lf 8523849849)) (node (lf 10404369013426501148690) (lf 1597507) (lf 8265145767599913156766) (lf 3506485)) (node (lf 1368103) (lf 745551) (lf 1941739) (lf 3195235))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 12544182333624451366932) (lf 974951)) (node (node (lf 46731190509587) (lf 139651399532616) (lf 46731190509587) (lf 46731190509587)) (lf 16845856923) (lf 123709890978005) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 112713432342661) (lf 1892579) (lf 3227973)) (node (lf 1384489) (lf 6241787981) (lf 69826438291503) (lf 3539315))) (node (node (node (lf 13490069641) (lf 109962437656616) (lf 13490069641) (lf 13490069641)) (lf 3959857203) (lf 103367511405016791359471638) (lf 8255135803)) (node (node (lf 14295670933) (lf 15033262176) (lf 14295670933) (lf 14295670933)) (lf 12685058221) (lf 8265136760400524181660) (lf 3440925)) (node (lf 52231030431767) (lf 98530627489893313900199942) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 1044931881915941000) (lf 6375989319) (lf 16040730801) (lf 3539325)))) (node (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (lf 7315234829) (lf 15101206735) (lf 2007267)) (node (node (lf 113811198713999) (lf 138550545711156) (lf 113811198713999) (lf 113811198713999)) (lf 134702859460773) (lf 66526963769417) (lf 2089087)) (node (lf 10134659209) (lf 17114325167) (lf 140202833862871) (lf 3162411)) (node (lf 1351717) (lf 99135754527527676485861384) (lf 136904835915977) (lf 3342685))) (node (node (node (lf 1105927) (lf 13087522846) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 5704933395) (lf 16980549813)) (node (node (lf 3422740499) (lf 16644595832) (lf 3422740499) (lf 3422740499)) (lf 11437512784544167936022) (lf 1810525) (lf 211114689265760)) (node (lf 102814874558611) (lf 811075) (lf 6510338141) (lf 3473719)) (node (lf 6912548903) (lf 1695949) (lf 1941613) (lf 3359079))) (node (node (node (lf 1122313) (lf 14227767331) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 1098999269653364932) (lf 1693419988264484952)) (node (node (lf 46732801187861) (lf 15772319828) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860085) (lf 121510733455517) (lf 3178765)) (node (lf 121506572230805) (lf 14295867589) (lf 1062977070576468132) (lf 3162439)) (node (lf 10920940892388331929636) (lf 14027432133) (lf 16040911055) (lf 3424633))) (node (node (node (lf 15944059559941) (lf 126455112319016) (lf 15944059559941) (lf 15944059559941)) (lf 12550840499) (lf 122609976631447) (lf 16980598971)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 16980091053) (lf 53332690034775) (lf 3490079)) (node (lf 122608365592727) (lf 127007486189767) (lf 1071984270166999238) (lf 3178833)) (node (lf 483375) (lf 6375989263) (lf 130857723297968) (lf 3539327)))) (node (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 14027432137) (lf 2056403)) (node (node (lf 927837191354318991) (lf 14227767363) (lf 927837191354318991) (lf 927837191354318991)) (lf 1098981675319574692) (lf 8255168603) (lf 69827243532351)) (node (lf 10067542152) (lf 1144019321196232862) (lf 140202833862815) (lf 3326251)) (node (lf 10773132750418740527108) (lf 1044949476249747652) (lf 15638012073) (lf 3342687))) (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 14295916691) (lf 8523817079)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (lf 4228341787) (lf 53332555767885) (lf 3227907)) (node (lf 837756402579759250) (lf 1859779) (lf 123709958095056) (lf 3178813)) (node (lf 88859811084653856798556166) (lf 1695939) (lf 1941677) (lf 3539303))) (node (node (node (lf 9731907719) (lf 876579) (lf 9731907719) (lf 9731907719)) (lf 11879686313) (lf 9003002017000365523092) (lf 16712106216)) (node (node (lf 12147925139) (lf 123159664394326) (lf 12147925139) (lf 12147925139)) (lf 68723570810909) (lf 123709890928797) (lf 3522833)) (node (lf 990895282651873428) (lf 1630279) (lf 1892455) (lf 3293511)) (node (lf 97318121824421) (lf 14832738501) (lf 16040714415) (lf 3539321))) (node (node (node (lf 9887797121271134789636) (lf 138549740404776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1482805) (lf 118211594469526) (lf 8389615709)) (node (node (lf 2080563207) (lf 138553901154406) (lf 2080563207) (lf 2080563207)) (lf 139100905971869) (lf 53332690001951) (lf 3244321)) (node (lf 999903581552427150) (lf 127008023109831) (lf 1071983720075411622) (lf 3473749)) (node (lf 1532077) (lf 14966972615) (lf 129757943038128) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a2338c5ad0ce1 0x11a248ac3650916 0x234a48bc36b09f6 0x237a48cc8d1091a) (w 0x246648c84930912 0xa7614e861b054d 0x82248dc43308d9 0x11aa189c313062e)) (q (w 0x1a4a235c4710c06 0xa82238c6950c2a 0x149c23d469385e2 0x24763f987848d2b) (w 0x1ce42b7860f0565 0x1e2c36686cf0f76 0x161c0db846b0f12 0x1cca366c65106ca))) (q (q (w 0x1fb43f5491f8fe6 0x155c30b855c8fd7 0xc2c0d882ae8aaf 0x1c0438d819d03f6) (w 0x1ae435f86bb0d82 0x2722aec64b000e 0x187c3524921849a 0x24962dd868c9247)) (q (w 0x51a493c6350cea 0x5760ae81610592 0x24a6302861108d9 0x1166230861908b1) (w 0x18d4346861f08b5 0x24ae13682b088c3 0x19cc346492d8206 0x121c226492f8c6a)))) (q (q (q (w 0x43c23e49318866 0x1fc63f987f09267 0x120249ac10308dd 0x225a49bc51506ea) (w 0x18dc48749398b76 0xc54104493b8c62 0x19cc34843118622 0x24fe077845a927b)) (q (w 0x25063c287f30ef5 0x1bbe39587d90ddd 0x5e2395c62b0cb9 0x18dc49e49438632) (w 0x1fcc3d0494585e6 0x11a44a0844e928f 0x184a4a4c4330912 0x150a369c6d30f96))) (q (q (w 0xdec02a47cb8a3e 0x253618c86a89297 0xabc4a7c91f0e4d 0x254e3f6877c92a3) (w 0x154a4aac5bb0aa5 0x251c3c249578b3e 0x554377828e8f0b 0x1e9e3d487a68ddf)) (q (w 0x4be25082c3025d 0x11f2161c37908fd 0xd2c22b44a18a32 0x251e339868e8697) (w 0x252249fc63d127d 0x168433049498c86 0x256e12f820892b3 0x257646b831311b9))))) (q (q (q (q (w 0x15224afc2670659 0x9b41464961884e 0x18c4315889692c7 0x225407788d892cb) (w 0x25a62dd847092cf 0x2362367c6cf0de1 0x2372378c62b0c6a 0x1dca4b5c89901de)) (q (w 0x7ec1da871d0f3a 0x16c42ee820892db 0x25c617482f712df 0x524b9c3130655) (w 0x17742fb497586f6 0x1a424bcc5bb12ef 0xcaa4bdc63705e6 0x1b2438f497d8632))) (q (q (w 0x25444b1471f83f6 0x25fe074811a92a3 0x260639487ed0fa9 0x2546136864512a1) (w 0x24424c1c31902fd 0x19dc10449858c92 0x24ce2958932930f 0x26261d183d70749)) (q (w 0x1ca24c5c2190411 0x22dc00a498d8fda 0x13b42e08470916f 0x1e043d4872e931f) (w 0x264e227828d1323 0x25d23c0c7a90f01 0x99c0f749758676 0x1f5e3ec87d6932b)))) (q (q (q (w 0x8223ecc9530fa9 0x14642404997843e 0x1ede3f987b69333 0x17da4cdc6750969) (w 0x1c740fd499d8b76 0x267e28f85468e3b 0x26861638245063d 0xf224d1c4ab0a85)) (q (w 0x15241ff84a507be 0x99c19549a58a8e 0x260e28f8982934f 0x524d4c0e70245) (w 0x99c0f64837906e 0xbe419649ab8b4a 0x1ca43f6870e935b 0x15d62ba86608e53))) (q (q (w 0x1cec23986d10f19 0x26c61a88558935f 0x1a924d9c6110515 0x1f4435f49b58ce6) (w 0x26e6003871b136f 0xbb617682fd0411 0xed400389b70edd 0x26ee1368288936f)) (q (w 0x11a24dec7d10edd 0x1d924dfc64909fa 0xa823b2c77d0fda 0x9b4157477d85a6) (w 0x1b1e36486c69383 0x1ce4364c7a90f15 0x130c06b844c9387 0x10cc3288468938b)))))) (q (q (q (q (q (w 0xfe42e283c8938f 0x272619d85fd0bee 0x272e2fe821f0be9 0x822496c6511259) (w 0x270c15949cd8cf6 0x1da63d48768939f 0x27460ed83950e26 0xc424e9c5b70bed)) (q (w 0x2756196832b05ea 0x1afe36086bf000d 0xc92360c62d0aa5 0x11324ebc245047a) (w 0x17f24ecc28d0c22 0x1b4438a49db8816 0x1cee368873a8e2b 0x1cc24eec1c30411))) (q (q (w 0x26e40fd46d18da2 0x1c6e38d81fa8e63 0xed24dcc60f055d 0xb94104476f8ede) (w 0xbec175820893bf 0xbee3e4876685d7 0x1a3b3c5c90aa9 0x113235cc6bb0d72)) (q (w 0x1f2438846bb8986 0x27864e7846e8e23 0x112a4e6c5b51399 0x19cc35349e38682) (w 0xad430282ac93cb 0xad613682b2855b 0x4624f3c35b08b1 0x18bc32f49e981ee)))) (q (q (q (w 0x1ccc3f9870c93d7 0x27b6275845a8e67 0x4724f0c65113c1 0x32c22649ef8196) (w 0xadc4e1846e93e3 0xbbc4ef49f38ca2 0x253e4a7828a93bf 0x17da4fac43b08b9)) (q (w 0x15aa4fbc5fd07b6 0x277a4fcc46f0c1a 0x27ee195832704b6 0x19724fec4cb1261) (w 0x98c18946318c62 0xa7a4ffc327065a 0x87c34786210432 0x280e265844c9403))) (q (q (w 0x25b2502c4270bf5 0x1972503c1270252 0x1d941cb4a098c5e 0x1104287847a8ecb) (w 0xcb410c829c9417 0x283e2858910941b 0x284648d89410899 0x284e179890913bd)) (q (w 0xb9e17382f50411 0x156a50ac51f0d51 0x173c4b64a178682 0x18342b745cd8b9a) (w 0x286602381208b9f 0x121c498894108dd 0x24c6219864d06ca 0x286e09180290545))))) (q (q (q (q (w 0x9741954a1d81d6 0x1ea43de856e943f 0x11bc4f9878b0c1e 0x10742a4478b8c9a) (w 0xc424f9c4e10f7b 0x2886193832d04ca 0x151a3ddc7c90f75 0x14642a347c9882e)) (q (w 0x28960db856e9447 0x105c513c5150a8d 0x28ae27185489453 0x134c2a14a2d8842) (w 0x281a518c50f145f 0x23c3984a07811e 0x5d40938125011a 0x2122046c18302e2))) (q (q (w 0x23e47489130a16 0x1982519c99108a1 0x9c08e4a358b22 0x18b432f4a378242) (w 0x28e611e832a8cbf 0x1f4a51dc5cf08dd 0x28fe2358a3d923a 0xa72520c13305a1)) (q (w 0x1132521c0270052 0x1abc48647d98fb2 0x16242c288c6948b 0x2926132832c948f) (w 0x914525c04f038d 0x293e2dd868e949b 0x2332528c6af11b5 0xb345274a538d5e)))) (q (q (q (w 0x262e11f898a94ab 0xa841538277065a 0x39c5018828854f 0x1242bd4a578196) (w 0x296e077845c94b3 0xa7a52ec313143d 0xe5a52fc6170c4a 0x17543524a618682)) (q (w 0x185c31282a294c7 0x18f421d8a5a8c2f 0xcac12186a694cb 0x29a61ed854894cf) (w 0x29ae2cd84270bf9 0x1202363c6c7000d 0x92c2fd4a6d8a1e 0x15ea537c25d0656))) (q (q (w 0xe5a538c54f0b16 0xc0c1934a7380b6 0x1abc4844a7585a6 0x1e2a53cc90d14ef) (w 0x24ec32e478b86ca 0x18ec50d493b921e 0x2c00481149437 0x29ee11284708017)) (q (w 0x117253ec9cd0d4d 0x164c1d24a7f86a2 0xc441954a81884e 0x2a16243891a9507) (w 0x2a1e24484331405 0x150a544c4dd08b5 0x1abc44c4a8b89ea 0xbdc1748208951b))))))) (q (q (q (q (q (q (w 0x2a463578896951f 0xc02549c0d71405 0x279254ac1fd0406 0x15da54bca8f0486) (w 0x5ac0a74a998a9e 0x10cc508416982d2 0x2a6e12e8a8e9423 0x11a254ec02b08b9)) (q (w 0x1d2c37c4a9f86ca 0x261632189848df3 0x2732540c37d1501 0x2a8635586a90bba) (w 0x198c15883030d51 0x26f43a74aa38c16 0x11823a7c347076a 0x40c42449bd8b76))) (q (q (w 0x29261778a48954b 0x1a34553c61d0ab5 0x82418d86a89553 0x16bc347431b939a) (w 0xc9c15082a70c42 0x40c42042a785e6 0x2ab613c81149557 0x179a490c4091241)) (q (w 0xcec1c445e78b62 0xe1e19d83868713 0x11121c2c33b0709 0xce41ae4445867a) (w 0x1a4e073869286bb 0x6fa2dcc5a70b71 0xcc41a441bf8322 0xd1e19883468693)))) (q (q (q (w 0xdca1b7c33306dd 0xccc1b843738666 0x174e2d485d286e3 0x15322e8c5a90ba1) (w 0x63c0ce454d8b56 0x67e0c7819e833b 0x1d9a4d8c6391361 0x18f452d47678c66)) (q (w 0x2456326891494b7 0x2aa248bc64d122d 0xbf45004aa98c66 0x269619c89a485fb) (w 0x17324e4c2011391 0x180455145cd8b52 0x15760c7855c8c03 0x1a362c6c5000d))) (q (q (w 0x1b0c00346bd8d7a 0x8e3658022800f 0x2e2361c6e10171 0x1c5c0fd40b98dc6) (w 0x7ee38c81fa8d97 0xb1211dc7210475 0x1dac1da42c58e7a 0x1b8e3b683b48dc3)) (q (w 0xed238bc7710769 0x1dd41da47198ee6 0x128e3c784a2876b 0x1532390c7b10a99) (w 0x1ebc2a6473d8f6a 0x1db63d9854c8ed7 0x184a2a6c7ad0a99 0x1f3c30947718f9a))))) (q (q (q (q (w 0x1dce3f286708c27 0x19c23bac7e90ce1 0x1fcc37a46718fce 0x1b0e3f986c28deb) (w 0x8a162c7f30589 0x1fb43b840238fda 0x1bde3d486f68ee3 0x128a05cc7a90171)) (q (w 0x1d2c37944a38f52 0x1b7e3a586de8de7 0x1d5a11dc74b0475 0x1f84365474b8fc2) (w 0x1b863f086e08d97 0x1c0a2a6c7e10a99 0x1f8c35e47038fc6 0x7ee3f181fa8d7b))) (q (q (w 0x1daa371c7e30dc5 0x1f4437347578fc6 0x1c163e887048dcf 0x1c823adc7d10eb5) (w 0x1f143a847218fa2 0x1d763e2875c8ea3 0x1c5a003c7c5000d 0x1e743a947178f8a)) (q (w 0x1d7e3ce875e8ea7 0x1c62362c79d0d89 0x1d243a347198f3a 0x1c263a487088e8f) (w 0x1d0a376c7490dd9 0x22cc00a47438e92 0xefe1df80148e93 0x5219ec33d0029)))) (q (q (q (w 0x214c00a43398672 0x1e3e45880148ed7 0x52197c32f0029 0xcfc00a433b8676) (w 0xee61dc8014867f 0x521e2c3c50029 0x227400a479d90da 0x1eb645080148f53)) (q (w 0x523d7c8bb0029 0x229400a47b1917e 0x1ed645680148f67 0x523e2c8a90029) (w 0x200c00a47cd910a 0x5640c80148f9f 0xf22009c0130791 0x441e4400d801a))) (q (q (w 0xf260ca873c8023 0x153239ec1950ed9 0x6543ab454d832a 0x1c860ca87208eaf) (w 0x2a5a17ec63705f9 0x18c540476d8642 0x166c1a883a68fa3 0x22da3f1c4270fc3)) (q (w 0x241400680110026 0x109c1aa83a68fcb 0x1cec15847e78b36 0x16f421085f48fd3) (w 0x144428d80108fdb 0x200e186892c8fe7 0x206621385a50749 0x214e244848f1181)))))) (q (q (q (q (q (w 0x21b62ca85d50bed 0x221628485050e31 0x227632184891235 0x228628d84170a7d) (w 0x24fc452c43f0671 0x49436148a988b2 0x281c0ba46c384e2 0x2460ba809102e2)) (q (w 0x22b6136894f1259 0x15e42df81c31399 0x153c2ea886d0d4e 0xc5c19548b18b3a) (w 0x1db6547876d1167 0x2a611f82490151 0x26da45dc031053d 0x244245fc437086a))) (q (q (w 0x87c4c3494f8d62 0x1cc210fc4710d22 0x1aa20dcc1b30372 0x96c10447318ce6) (w 0x187c23f426384c6 0x6440c781d6930f 0x24141318808936f 0x281e13a82b09403)) (q (w 0x112a540c7110fb5 0x14843f24a978972 0x2abe33b86909547 0x22a558c3190e61) (w 0x3cc19743e387c6 0xdd434a40f381c6 0x2ad60da82b29567 0x243400680110f61)))) (q (q (q (w 0x2ae618c8328956f 0x112a55dc0cb08b5 0x251a55ec3350662 0x1c8a55fc3130b86) (w 0xab2391c2550d96 0xaba560c22f045a 0x63c0ec4ac3845e 0x1042b74ac58322)) (q (w 0x2b2617982a4958f 0x2b2e17982f11055 0x195a563c03f158d 0x14ac4244acd8c06) (w 0xc0c1574acf9226 0x2b4e160830e95a3 0x242a56ac5d50bf9 0x1aaa56bc907128a))) (q (q (w 0x18f446d4ad98baa 0x22e44a288bc95b7 0x2b7e1bc857695bb 0x2b8e2ea8ae18b26) (w 0x762572c0350671 0x10ec1614ae7803a 0x2b6e31b8ada95d3 0x15f2575c7690fb9)) (q (w 0x2b3c4a64aed8baa 0x2032577c9131092 0xf7c2784af184d2 0x1eec3ed4af388ba) (w 0x4c19d4af58cae 0x3400887b295ef 0x15da57cc8e50026 0xde42ea84830c46))))) (q (q (q (q (w 0x18743564afb8b26 0x2bb457d8577149a 0x29fa57dc3790baa 0x120a57ec63d01c6) (w 0x10d42254aff8876 0x13b426c87e49603 0x2c0e1898aa089b3 0x99412e831314f9)) (q (w 0x2bee2c98afa94fb 0x2c162c985d513ed 0x14ea583c5d514fa 0x107c3f24b098816) (w 0x19dc3474b0b882a 0x2c3e0088ae4961b 0x2a5a588c73b0f7d 0x4c55b4a97886a))) (q (q (w 0x9741044ab7921a 0x1a944864b1384ca 0xa8a58ac5b10b6a 0xdec57b4b178c42) (w 0x193c5124af786ea 0x15dc12381c69633 0xac1cf4b1b8af6 0x38c22e4b1d874a)) (q (w 0x22ee45d82a081c7 0x2c7e24080f70559 0x24ba590c4430679 0x1a9a591c5c109ce) (w 0xa92592c5dd063a 0x2af444f445588aa 0x2ca60de82b2964f 0x15da595c52108f5)))) (q (q (q (w 0x2cbe2ea8b2d8b26 0x15d62bb85750af1 0x15ce2b98401070d 0x1441ff84790709) (w 0x2cc6060814688f3 0x2b405780250115 0x2cd620985469667 0xffc1c44b378a3a)) (q (w 0x37c031879c9673 0x48a59dc11d0242 0x2cfe0358b3d81d6 0x283618982ef1419) (w 0x1ca153c637054d 0x47409080f5001e 0x16fc1894b41946e 0x2d162ea8a7c9687))) (q (q (w 0xe1a5a3c6af10fd 0x43c2504b498092 0x4400680728943 0x29625a5c42d0842) (w 0x16f42ff4a59808e 0x2d3e316865c969b 0x65c5a8c6d1051d 0xc942f5894696a7)) (q (w 0x2d5e031833c96ab 0xe1a5acc2790f39 0x4825adc47d07fe 0xc4c1934b5d821a) (w 0x40c44e4b5f9492 0x21bc2c1887696c3 0x474022812296c7 0x2d9e35a887c96cb)))))))) (q (q (q (q (q (q (q (w 0xd1a5b4c6170ab1 0x1aa25b5c6b90e9a 0x173c48a4b6d89ea 0x16fc0d4855496df) (w 0x2dce0818a1096e3 0x2a125bac0d71421 0xc641934b778206 0x2dee18e86a896f3)) (q (w 0x11fa5bec54f0aa9 0x102c2fd4b7f8876 0x2e0e1b2846a9703 0x2e1617c84eb1279) (w 0x28425c3c43b08ad 0x90c1734b898c92 0x275418c83270d56 0x2e361a884569717))) (q (q (w 0x27e648e87b713f1 0x11c23b1c7630729 0x109c2ff4b8f89ba 0x2e4e21385469723) (w 0x127624c849d0899 0x2e560c88193055d 0xcb419382cb1315 0x22f433288b8972f)) (q (w 0x2e6e48f87d29733 0x2e7622b803308b5 0x2e7e25584af0a85 0x198435285a10ae5) (w 0x15cc35888bc8ae7 0x2e7c453872b1172 0x12bc25884b308f6 0x15ce2a188a68963)))) (q (q (q (w 0x2b925d0c4c11579 0x2e8e14e82a104f2 0x19625d2c0bd065d 0x21aa2d0c62b0b42) (w 0x16442d188ab144a 0x1eec19b83330b02 0x18ac32887890cb6 0x22f45bd88348cb3)) (q (w 0x196423789bf0206 0x8242d0889b0916 0x1a3434882290592 0xcd445783330c56) (w 0x194425584af0966 0x22f44a688348b43 0x247423789bf0206 0x227c2428ba10ef6))) (q (q (w 0x168445c865d0c5e 0x12bc25983350666 0x15cc25888a30ca2 0xa2a258c4ab095e) (w 0x35c4e285a19322 0x1774355462b8926 0x1acc45e83170c5f 0x1aac126817e8cb3)) (q (w 0x25360768ba48cb7 0x1a444578659151d 0x22e425584af0966 0x22f42e18b0296f7) (w 0xa2c16986b308e2 0x22bc22787830da2 0x2e962498331066a 0x21445786590411))))) (q (q (q (q (w 0x4ec17c8161065e 0x32c06b88170272 0x227c441826d174a 0x22e45bd86350c6e) (w 0x4e635a84ab095e 0x15ca09dc0c10239 0x12ac25888b50272 0xccc49a4139895e)) (q (w 0xddc2bb44b1866a 0xa7249ac5e10ae7 0x298c4554b7b834a 0x24ca5d3c6730b0a) (w 0x21c0ae4ba98876 0x22bc1978141001a 0x150420e800c810f 0x5760878519126e))) (q (q (w 0x2eae28a84130a81 0x5740a080e5010d 0x2eb65d588af065e 0x21aa5d7c013010d) (w 0x15c03483930b12 0x2eba5d8c3310666 0x1524450851f0842 0x15e25d7c8af0a86)) (q (w 0x1754436855503be 0x21ac45586330a9e 0x195c2c085890b06 0x2af44a987d50b76) (w 0x146c35541df892a 0x2af25dac5db1767 0x191424484b11282 0x2ede28b85469283)))) (q (q (q (w 0x267c41a89411146 0x4c006832e933f 0xc9a5ddc4171773 0x5141648bbd8596) (w 0x2f0605e8157177f 0x5645cbcb970539 0x2f1628a8b349787 0x122424a88a31136)) (q (w 0x22f420b899e978f 0x2af43bd86d30cca 0x2f0c441826d178e 0x139427188b9001a) (w 0xcd4457832f177e 0x2f0425b8645066e 0x228c4a08834977f 0x2f1e06b828a9787))) (q (q (w 0x227c5e0813b177d 0x21ac2c288aa977f 0x46c23f807106f2 0x2c4c5478ab89783) (w 0x20d427a813d0cb2 0x2f04451894108d2 0x22e445e81df1136 0x30435a86570d66)) (q (w 0x22bc19980bd018e 0x1dec48e8645066a 0x124c55e89530faa 0x227c25b8bbf114e) (w 0xccc4f4846e818f 0x13b4006413d866a 0x43c30081410a4e 0x4f4451811b01ee)))))) (q (q (q (q (q (w 0x4f60358645115e 0xa2c0a082d31441 0x226c09e80cb02ae 0x1acc45c88bd03be) (w 0x22bc13686d30d6a 0x1cec3228337066a 0x1dec48e87830da2 0x12dc4538493157a)) (q (w 0xbc40a2413d913e 0x6ac14e41578592 0x4f444180eb02ae 0x31e5df80c7065e) (w 0xa845d1862714b5 0x18f44a68157027b 0x22e20abc94d0276 0x13b645381df8d6a))) (q (q (w 0x226a300c5bb128d 0x48c17d806b1762 0xccc07b846f0f12 0x27a61978645066a) (w 0x48c247806b1135 0x4ec197811d13d2 0x27a609c80c7129a 0x50431a84df09d9)) (q (w 0x28dc015810f08ba 0x27a4451843b0246 0x31c4a6813b065e 0x16241c940c78272) (w 0x2c6a09dc3310666 0x226c45583790a9e 0x21ac2c085890b0a 0x2c6e35788bc93d3)))) (q (q (q (w 0x11c25dfc2250359 0x99c4d64bc185f2 0x130c45c88171793 0x99c4be4ba19742) (w 0x2f3607b811c9797 0x191419a833308de 0x2f3e4a687d3123a 0x116a5e8c0570245)) (q (w 0x228c21d8bd38c72 0x2e625e7c94d179e 0x116c2a186350a2e 0x125c45188a70876) (w 0x2e664a68bcf091e 0x226a5e7c071023d 0x9b43b88b9906a2 0x253422c81571106))) (q (q (w 0x1f543228337066a 0xcbc035812282af 0x226c24a8bb09733 0x48c060832f1732) (w 0xccc5124b99823a 0xbe43484a25866e 0x1da45cc4bb18c66 0x31c0ab889f0fba)) (q (w 0x5740a04bd58272 0x39445388a31136 0xcbc2498489092a 0x2f5406580bd089e) (w 0x1f544a98157113e 0x4e41988335115e 0x1ef40094157818e 0x229c44d8bad1756))))) (q (q (q (q (w 0x4e44578493092a 0x304043415d818e 0x150c08e85150a32 0x32c4f48ba1114e) (w 0x574593844f0cae 0x4e41988335088e 0x21e0ab80c70c8a 0x1abc4538baf1179)) (q (w 0x116c31a88b90d6a 0x31c09c894d0876 0x28dc08781408183 0x2e6405e832f01ca) (w 0x227c043877f05f6 0x2ee2043c1390182 0x150c22c83d707f6 0x4a05ec8af0a92))) (q (q (w 0x5140a186590a5a 0x2e142e082c9151e 0x22f431a892f127a 0x229c35a86b31172) (w 0x2f64a688af017a 0x11a43c482fb1731 0xcd4199854309ea 0x10845dd40c18912)) (q (w 0x13d4065894882af 0xcc419985430182 0x252427a8ba48183 0x251444183310666) (w 0x1ad445c86b3117a 0x205c17c896882bb 0x9b40ae80d70eff 0x22e445e89451106)))) (q (q (q (w 0x30445386b50d66 0x21c45180bd113e 0x21e06386450272 0x2f635a86b315b9) (w 0x30635986011179 0x31e2ed852d0d55 0xbe45478b250285 0x18cc33980c10592)) (q (w 0x1ad435988b9117a 0xbdc34740c1915e 0x172431986730273 0xb24273869082bb) (w 0x1e263f4878c8c03 0x22f23f4c6351511 0x198c33986d30c96 0x46a4a2c337066a))) (q (q (w 0x960728161004a 0x11fa4a6c4190a8d 0x265a4f4c47d07fe 0x22bc193832d047e) (w 0xccc328846e932f 0x2ef44cb4add866a 0x35c519828a932f 0x1172519c331066a)) (q (w 0x116a592c45b07be 0x1a40914af395e6 0x2e861bf86949733 0xb3e16782cb0d51) (w 0xe9a5d2c0cb023d 0x2d3c45a4bad883e 0x55a043c087175f 0xc0c1954157915e))))))) (q (q (q (q (q (q (w 0x11ec028847c9777 0xe061c08480977b 0x13840a080110226 0x1ce25eac00f09ca) (w 0x13c23f4bd78dee 0x197e2cb865e97b3 0xb2c5edc10d02fd 0x147c5c94bdd8136)) (q (w 0x2d760318b5c97bf 0x29fa5f0c06103d9 0x12cc0a24a7f8c72 0x3a44f644b38cee) (w 0xc8a4f6c43b0c6a 0xb7c1454be38622 0x12dc261877e97cb 0x1ad445c8953157a))) (q (q (w 0x30625580c08eff 0x18ae136862b102d 0x25a444182d305f2 0x1ad445c80c1017a) (w 0x25fc0a040bd866a 0x11fc23e8049095e 0x2f444f843b1752 0x22f205ec111001e)) (q (w 0x48205ec0bd0d66 0x2f404340c180c6 0x220a05ecb4f116a 0xb4c17982f90c56) (w 0x13d4581462b866a 0x1dfc2e1878708d2 0x22bc19986b3117a 0x1914238848d066a)))) (q (q (q (w 0x5640a2477f8c56 0x26fc45e8b790592 0x2c9c41a877b123a 0x1dfc25b84ab1282) (w 0x123400783350666 0x22d445181df088e 0x2a3c5aa86aa82b3 0x22e432c83190c6a)) (q (w 0x26fc27a88bd0d6a 0xccc3e9891d08d2 0x12343228335115e 0x99c5f041df913e) (w 0x2e9c0bf886b0096 0x12e18c8581021a 0x14b40a286010021 0x19cc5c2804b095e))) (q (q (w 0x1ad445e88b90c6a 0x22bc0ef86570d66 0x227c2468645001e 0x77e2c486568097) (w 0x24f2300c0ef054d 0x4fc0a082c90956 0x22f445c8635170a 0x227c02586b30d6a)) (q (w 0x3c05e88a302b2 0x12e5a788b5010e 0xe8a05ec5db0d55 0x12bc5ed415986fa) (w 0x51409f83150132 0x18d434882c9151e 0x12c45388af09ba 0x12ce043800f0966))))) (q (q (q (q (w 0x4232cc6331249 0x12ac270814517ba 0x247425888350a86 0x113c4a4877b09ea) (w 0xcc419a88af0666 0x12c6244800f0c8a 0x35c44182f3172d 0x205c45784b10196)) (q (w 0x22d404384b3113e 0x12c602588a7169e 0x139417c899708e1 0x12c602588a70962) (w 0x502259c61f0d21 0xac23bfc4af0a32 0x11c20b8c17117ae 0x1394164894194d2))) (q (q (w 0x14543bf81470022 0x3c45784af0a32 0x22bc5ea85428eff 0x12c4451877f1346) (w 0x12c602588a7010e 0xa2a3bfc26d0ee1 0x2bac09d494984da 0x227a09dc5890cae)) (q (w 0x123c24a88a316fe 0x114030886b0276 0x265e32280570092 0x228c4d1c1110241) (w 0x228a534c997091e 0x2af607b811115ba 0x205c56ec26d17c9 0x227c07780e91106)))) (q (q (q (w 0x1e1c3688953089e 0x48c55e80cb0f1a 0xcd44cb8a690242 0xb2419349978662) (w 0x434158813f0606 0x247c007812101ee 0x9b416f828b0e4e 0x3bc0748883102e)) (q (w 0x226c03186450196 0x10743f9413f932e 0x137c534c5490a86 0x1abc45e8b9f0282) (w 0x22bc09f811b021a 0x265c44d8063001e 0x267c2098010827f 0x2e7c53484b709c6))) (q (q (w 0x265c44d8b1b115e 0x2f0a0a0c13f113e 0x132c0908111021a 0x4fc44f8141102e) (w 0x4fe4cb889b00c6 0x22f40a0c5171725 0x137c59349978d5e 0x4fc45c499f896e)) (q (w 0x22d402588a70962 0x1512025c087169e 0xbcc4af40878a3e 0x4ee02d813a827f) (w 0x105c0abc01102ad 0x1a342a486750842 0x2c6a258c8af0b76 0x108420b81570a22)))))) (q (q (q (q (q (w 0x29a645785490a86 0x116255ec43b127d 0x22e258dc0ef06a2 0x12c631d84b114d2) (w 0xcbc031837b0749 0x9e422180c894d3 0x2892593c10b01be 0x195a512c64515ea)) (q (w 0x102c2a44af58c8a 0x2de6166832696ab 0x2de452786af1171 0x2c4c12e89df0c76) (w 0xc4c1684b79915e 0x9dc5bc88bd139a 0x9741328b1313be 0x2ee24e6c04b115e))) (q (q (w 0xf942028b798022 0x129445785ff0bfa 0x22ac512886a974f 0x22ae2c0858b0b3a) (w 0x22ac29e89cd174d 0x191409d49cd8962 0x7a4122832a8277 0x257c4ef8a2584b2)) (q (w 0x200409d886b034a 0x151c213842d1136 0x4ee45588af139a 0x55a400c5bb1619) (w 0xf640abc417115e 0x20d408184729157 0xccc514851d1146 0x2de24e6c4f5066a)))) (q (q (q (w 0x27342a34b0d915e 0x228a4e6c8ab161a 0x1254244889b132e 0xe024cbc8b9113e) (w 0xd6c19785150222 0x136c5328b27161a 0x123c44f88a3099e 0x1ac19e4381892a)) (q (w 0x1240798a7f087e 0x109c3f18351073e 0x1ac3f340f38b36 0x228c5938a690fcf) (w 0x166c079889f0912 0x4ec1c0889b084e 0x195a079c04b0962 0x10fc53f413b8912))) (q (q (w 0x12c628e85408703 0x22e4527c633149d 0xa2c33182d30d02 0x1e0c3bd86d10da6) (w 0xcc419a80cb089e 0x220c1368645066e 0x13940af4a69913e 0x2e9e06b881716f3)) (q (w 0x113c3bd8945149d 0x12c1988335174e 0x29a444f888304da 0x16842274a6981e6) (w 0x2ee61988335174f 0x2ee406b82f9102d 0x220c1368a6905a6 0x55a534c89f01e6))))) (q (q (q (q (w 0x2f0e2a485430a22 0x134c3bd891d1399 0x205c5168bc3133e 0x1b4a4cfc64501ae) (w 0x113c5dc877b0d02 0x22e435788bd133e 0xcdc198833514d2 0x3cc441826d0c8a)) (q (w 0x1454586499f913e 0x18d45c249cd8a1e 0x144433c84b494d3 0x1abc49388b8970b) (w 0x12c21e8b85117a 0x10142fe4bb9933e 0xf840ab8b0d0a7e 0x195c169858108e2))) (q (q (w 0x2c4c39387d30516 0x32c4928677128a 0x19144578a8908ae 0x15224a2c63504da) (w 0x187c34685c102ae 0x1abc45c8635128a 0x2f0e2108548928b 0x251445e88a1161a)) (q (w 0x267c07988831772 0x22f428d85469143 0x251645c8b0d0d5e 0x137426784db1156) (w 0x1aaa450c99f1142 0x2e124cfc3fb07fa 0x136c4a24bb9887a 0x28ca4a2c4dd099e)))) (q (q (q (w 0x22e440b8a3385be 0x2f5625b84e109c6 0x2c324cbc945132d 0x2f544cb84d1144e) (w 0x251444f84891146 0x104c44d494584da 0x134444f8b0d092a 0x2c324cbc3d909ba)) (q (w 0x226c40b841309a6 0xf6425b84951466 0x22aa40bc9971172 0x251440b889f099e) (w 0x10ec23d481784da 0x226c24788a31157 0x15041fd841307f2 0x200a4a2c883102e))) (q (q (w 0x228c401c103135e 0x146c28a8835117a 0xccc4a284f50a3a 0x25164418645066a) (w 0x191419a83331005 0x265e3de8b0c9007 0x251444188170a26 0x2284247889b01e6)) (q (w 0x22f42888996935f 0x226c4d788351006 0x25144418817091e 0x200e27a80f31142) (w 0x18d422b83d70a91 0x22f458686af1172 0x228c21d85170a1e 0x251444188171006))))))))) (q (q (q (q (q (q (q (q (w 0x1a32401c0f31142 0xf5c1ed84570c3e 0x10f44cd49978c6a 0x55a4d7c997161a) (w 0x1abc45e84211772 0x200c29f89af1172 0x220c4508817128a 0xac20abc04b01e6)) (q (w 0x20d407b8735061a 0x198c250847d0ee2 0x11045c284b5117a 0x19140258337066a) (w 0x3cc441881704da 0x55c44f84891146 0x2eac586404b9142 0x3cc44188170096))) (q (q (w 0x122445184951136 0x27344508157113e 0x55c44f84891146 0x125444d87bd1142) (w 0x228440b8157113e 0x1982025c0f31106 0x12c5d740f38b46 0x55e2208bbc8097)) (q (w 0x47225ac4430585 0x20c058453f81ce 0x168e2ed89e48107 0x13542e18b0d0626) (w 0x22bc49e894709ce 0x10542fe47bd8c6a 0x166c1a8839e9007 0x17da40bc375082a)))) (q (q (q (w 0x18c08d48358bbe 0xc5c4cf85fa9137 0x22bc3458a8f04ba 0x139c58687bd0bb6) (w 0x1ad445e88b909aa 0x22d402588a70d66 0x19cc52747bd969e 0x22e435988bd1143)) (q (w 0x22d402588a70d6a 0x1ad445c862b169e 0x2d3c45a804b114e 0x57a315c7bd113e) (w 0x9a405847bd81ce 0x22d402584ec913f 0xc5c53344ed969e 0x11c43b688bc928b))) (q (q (w 0x12c45388af0d66 0x13b43158b4f116a 0x2e1a025c4ed0b76 0x110423e44ed86a2) (w 0x22be31185528c57 0x188c2ac8bbf0aa5 0x109c1d349af8c32 0xe060708380939b)) (q (w 0x2492513c7d50cad 0x26aa492c6330ce6 0x18d422b4a3380e2 0x13744974b0d89ba) (w 0x3bc31e82a2970f 0xac019811e9757 0xac0198122975f 0x69406f82a29773))))) (q (q (q (q (w 0x1c40904bd58c76 0x2f6e28b86a497af 0x17da5eec2230359 0x2a6e2dd8a4f1536) (w 0x1eb25f3c9290565 0x235c008800d0026 0x11f41c18b2097d3 0x9dc14f4b218902)) (q (w 0x95c4ad4beb834a 0x70c12c81ec92b7 0x100402483888387 0x6b212cc39f074e) (w 0x3643634bed806a 0xb2c0a24bef81a2 0x285630f8a1497e3 0x2fce209841d0021))) (q (q (w 0x8225fac9290561 0x1a443468229058e 0xc401381e697ef 0x13b631c84ec97f3) (w 0x5ea595c4411655 0x11244a44bf197e2 0xd2e26d834a97f7 0x1c140828ab50339)) (q (w 0x2ff638e871b0d8a 0x2474159804308dd 0x4143ef87d30e76 0xfae1f5837097ff) (w 0x40c39c86c91509 0x296a542c651125a 0x218a2a8cbab0aa2 0x13d43554c018d5e)))) (q (q (q (w 0x4c006876a9807 0x822602c51b0fe6 0xc9c17e823f14aa 0x18dc43082f3065a) (w 0x195c5cd82b294ab 0x1daa603c1930322 0x34604c0110026 0x30360d487669817)) (q (w 0x2792607c43b14fd 0xbcc5274c118baa 0x172c6014c138ce6 0x305e1f0835c982b) (w 0x6540c984330ee1 0x306e17783129833 0x120a60ec4050021 0x10fc57e4c1f81ee))) (q (q (w 0x18ec1728bea95fb 0x292452e89de97d7 0x1abc4338a5d96be 0x218c52a886510c2) (w 0xb7c4084a558c62 0x64c06580e9051e 0x2d7e52a884f031e 0x2152610c24f0659)) (q (w 0x215c4c68b5f14fe 0x99c2ca81ec9847 0x16244af884c984b 0x218c2478bcd180e) (w 0x308c14482d31412 0x263442b818f16be 0x295442787710862 0x21b25afc193032a)))))) (q (q (q (q (q (w 0x200a5a1c8b11686 0x2d145a148038bb6 0x160c2c4885d109a 0x1a041444b4390c2) (w 0x213c0c9818f180f 0x2d7e5af898d14aa 0xd7c07b848d08dd 0xe8c08f885b0862)) (q (w 0x3b401487e714fe 0x26c42a985bf035a 0x21742a7863906a2 0x160452a884d0b0a) (w 0x308c03887e29847 0x105c0e283849847 0x2d142fe85770af2 0x153c35788670baa))) (q (q (w 0x160c2c4885d109a 0x1604231886110aa 0x215a613c6b510b6 0x1ad442d87871846) (w 0x3012611cb5f184e 0x15242a384db099e 0x123c4338855084e 0x1ad432b885b0d5e)) (q (w 0x1f5442b88611846 0x28244314b5f96be 0x216a5afc85716be 0x1abc35a886717be) (w 0x218c1598103105e 0x30160c98191169e 0x21543578b4310cd 0xd845b684689687)))) (q (q (q (w 0x112c3a283430e2e 0x199c3418867061e 0x247414486630cca 0x1f4c36889531832) (w 0x2d0c32b87df0faa 0xc0c0818c0510aa 0x218c2448b950566 0x63c0c98191169e)) (q (w 0x217c42881f903ea 0x2d7c2198a55109e 0x26346038c1883eb 0x63c0c981f50e6a) (w 0x7d65af8a55109e 0x7e6331865910c9 0x1a342a984b713c5 0x217431985bb0a9e))) (q (q (w 0x2e523a2c5810b0a 0x29d45ca48518606 0x2f24408485f8512 0x278e52a884f138a) (w 0x214617c8851064d 0x7e253ac96110a9 0x204406b844d096e 0x219452a884f10a2)) (q (w 0x1b4c48f848903ea 0x7e621981950326 0x139422680d71021 0x214652a884f096e) (w 0x1d120fcc1f910c5 0x278c433884d0ce6 0x162453a47458d66 0xc9c165895a93c7))))) (q (q (q (q (w 0x57c4f1884d135a 0x21843a2885b10a2 0x35c16988110196 0x1f4c14682890cae) (w 0x63c0c981f90e4e 0x213c21981f510ca 0x7e6431848914aa 0x213c0c7819310bd)) (q (w 0x1e0c39d86d114aa 0x19842cc81f983f2 0x139434841f983f2 0xa2406b82d31022) (w 0x213c0c78193051a 0x1b443df474594aa 0x7d4395886490a3 0xa2439489b690bf))) (q (q (w 0xc9c19582d3049e 0x2954427818f0326 0x1a6450a8866936f 0x215430984dd171a) (w 0x1234247846510b6 0x263436887d50cae 0x215c31a81950326 0x218c0fa886503f2)) (q (w 0xc9a232c30310be 0x63c232828905a6 0x2e541818a55109e 0x6441598103105e) (w 0x144c60544658326 0x15242a189970a3a 0x2a3a309c86109ba 0x2a6c52786998bba)))) (q (q (q (w 0x218435988670ce6 0x11944f1c581132f 0x40c417861310b6 0x215c0c981910566) (w 0x218c0fa886503f2 0x12cc544446590be 0x195a259c63509ba 0x12cc42d848d13c6)) (q (w 0x258c14480cb05a6 0x1cd448f898d0fa6 0x215c0c7819308ca 0x218c0fa886503f2) (w 0x7d652a884f10be 0x7e62a183fb0a91 0x1dac58683e10022 0x3b4070861f0cea))) (q (q (w 0xb4c2598b8f0d22 0x119626e863510c2 0x7d2259c66b0ee1 0x264422641f58ca2) (w 0x143c0128c088c27 0x7d442c886109ca 0x20be2728960804b 0xe8a42fc8611815)) (q (w 0x12d24c8c35500d6 0x110460e44b58216 0x296416184811312 0x264425a876b0222) (w 0x21842a783790aee 0xaca161c1f510b2 0x64c0c880f70c8a 0x924f1cb4f10c6))))))) (q (q (q (q (q (q (w 0x11f427285151282 0x1d1406b861f1022 0x7d442c846510ae 0x63c14482d3051a) (w 0x960c98a55109e 0x218c2c482c310a9 0xc0c4db42c3969e 0x1c4402b81d890ab)) (q (w 0x27040658737023e 0x63c0c8885512a2 0x218c3228a55109e 0x4a161c2c3169e) (w 0x1dac590847f07fe 0x10ec22d8b2509aa 0x47c42b806100d2 0x2eec4a880cb01ae))) (q (q (w 0x213413389ad1022 0x63c43081910586 0x7d442c8a55109e 0xb0e3198b4f10c6) (w 0x99c4f78bbb12a1 0x2954427818f0322 0x219a3b5cb4f10c6 0x15b42e5869b13ca)) (q (w 0x254439383030f6e 0x63c0c98191051a 0x191452a884f032a 0x251a42acb4f10c6) (w 0x2a3c42f89418b82 0x1cc42ee85db0a42 0x7d442c886113ca 0x1edc34d856c92a3)))) (q (q (q (w 0x46c02b8ac50e1a 0x161432281950322 0x219a0cacb4f10c6 0x32c181819512a2) (w 0x2d3c431858510aa 0x944cb885a832b 0x6544e08735131a 0xb0c42e876b109a)) (q (w 0x2d3c43181910c8a 0x963198a55109e 0x1acc4338abf12a1 0x6465a7886310c2) (w 0x19d44088b3116f1 0x215c3a280d70cee 0xb4c0c8885b08ca 0x263414682890196))) (q (q (w 0x9408789e30e6a 0x21640c781930c66 0x9652a884f03ea 0x17fa0cac03506b9) (w 0x293a161c5c10842 0xa2423e82d30c3e 0x1f7c39d86d113c6 0x7d442c818f0326)) (q (w 0x642232ca55109e 0x219c31a8b0305ee 0x195c24986b310ae 0x2d3c431886108ca) (w 0x218c32280250b02 0x2712232c85b169e 0x26343c087d5159a 0x64c06b828d0e5e))))) (q (q (q (q (w 0x213c5a78863031e 0x10b42a3418f94aa 0x1384268885e8327 0x216423285431452) (w 0xbe44c7446583ea 0x1dae430876c8e8b 0x18d442b8493031d 0x1d14408876b0322)) (q (w 0x219c290852710be 0x218c0fa88590d66 0x11940128581169e 0x13845e1402590ca) (w 0x1454287885f031f 0x2194232802510b6 0x3002012c1f510b2 0x2bca0c8c025169e))) (q (q (w 0x17541c3446581da 0x19e459581570d4a 0x151c514842110be 0x1ad442d85171726) (w 0x219c0128b4f10c6 0x960fa88590322 0x1c820c8c3370e79 0xcdc1e441f5866e)) (q (w 0x153619b854c8793 0x2ae219bc3370ead 0x190c09d472184d2 0x1d5e31988008e7b) (w 0x1ef20e1c5950385 0x1354493476b85e2 0x1b0e06686c28edb 0x2d2a3dec0ef1151)))) (q (q (q (w 0x19344fc4801882e 0x21363288bfe9023 0x2f52427c65117cd 0xef4583485584f2) (w 0x2006213880090af 0x216625c84bf0769 0x2d8a42dc013161d 0xf24369485d948e)) (q (w 0x1d963b2844a90bf 0x11c2430c02516d5 0x2474427486387c2 0xf7c0ca484f923e) (w 0xae415d82ae90cb 0x219e4dc856c8577 0x15aa118c231045e 0x137c2a4456b86ca))) (q (q (w 0x1ad448948a9884e 0x44408587b0924f 0x3c00480f492a3 0x1b8c3cc850c931f) (w 0x26de45e890b132f 0x26e6326836508dd 0x112a4f1c4410905 0xaca4fcc3b50976)) (q (w 0x36a50ac0fd04ea 0x1b9601286b90dca 0xd844e383ed0729 0x2966105819e94ab) (w 0x472208c2530821 0x1f4a53ac10b01be 0x28f439e4a89909e 0x3bc5cc489d913a)))))) (q (q (q (q (q (w 0xce4278845e947b 0x79a22fc3b9078a 0x13fc4754a9b84ce 0x13f44254abf8a02) (w 0x244a55fcabf107a 0x242452e8ac58d66 0x2c3e35a8ac4960f 0x2cc6322865111cd)) (q (w 0x79a3c2c78508d5 0x1abc47b4b438382 0x2d7e35788f49697 0x8225b1c0ef16f5) (w 0xf1c030895b1686 0x189c13c8af308be 0xb9417881a50546 0x18f45b182ef05e6))) (q (q (w 0x203a151ca3d01de 0x1fea22fc7fd0312 0x117e22f8185030e 0x1fee24684971185) (w 0x4400680130f9d 0x41437247cf900e 0x145c24147fd81fa 0x108427185448907)) (q (w 0x1140248480900f 0x2d0e1bc8a0a947b 0x2d8e18681030559 0x25b25b5c76106e1) (w 0x2db601285030a0e 0x2de621184190019 0x1732046c0250119 0x940dc45cd804a)))) (q (q (q (w 0x1ae601286b88373 0x1af2003c025000d 0x9445f46bd804a 0x1b1e01286c6917f) (w 0x1b1235fc0250d7d 0x9438e46c5804a 0x24601280908e3b 0x1c6a38fc0250e3d)) (q (w 0x94365471b804a 0x7ee01281fa8d97 0x1c8a4b6c02512d9 0x945f74723804a) (w 0x960128bfc972b 0x2f5606e80e5116d 0x202a5f3c4a50a61 0x17e25f7c8cd081e))) (q (q (w 0x1b525fec2250432 0x1b1438346d58d72 0x443e24bff833a 0x30064788013001a) (w 0xcb2602c6c70769 0x183c2b64c0785ce 0x1f4c39d87b70566 0x16ec2ff4c098fbe)) (q (w 0xf7c4314c0b884e 0x11c433a84ee90c7 0x1a644f24c198d1e 0x7b401481e88d33) (w 0x308e2478468983b 0x309e31f86411201 0x1202614c9dd0af9 0x308a615cb21070e))))) (q (q (q (q (w 0x308e31f850706c2 0xd941b38b950791 0x7141c1857a985b 0x30be05986e48af7) (w 0x30c627d84f70edd 0x214c461849511a1 0x30ce24a88c890a7 0x301261acb150019)) (q (w 0x3540678c378686 0x10cc2478a870896 0xd7261cc36706c2 0x18941684bb99772) (w 0x99c43d42d18c3a 0x1f663ec813a8c4b 0x1f54368895313b1 0x71c2bf49d98fbe))) (q (q (w 0x23245708af89877 0xef42d884950912 0x2b862d983c70786 0x16bc2d884270be9) (w 0x1a3a61fc58d187b 0x31062d785b50c66 0x15dc0d7835f13a1 0x27462d985b10af2)) (q (w 0x6562a981950aa9 0x102c2c4805b13a1 0x162c13385f510f6 0xef42d8824f0f9e) (w 0x2b842d783c70786 0x30fc4648a35120a 0x16bc1de819493a3 0x9a44e841958b66)))) (q (q (q (w 0x2b862c4862493a3 0x3104621c6b51211 0xf0c1de89d11802 0x28d44828321078e) (w 0x16d431a868e93a3 0x1ad46004c458b5e 0x24141e383c3077a 0x235c6228909146a)) (q (w 0xe12623c32113a2 0x30fc4644c498092 0x247c3e98af5091e 0x2c5428b88e5125a) (w 0x1abc4868319108a 0x28d44828303188e 0x274446b8c451212 0x99c5f64c3f8642))) (q (q (w 0x160431c85550aa6 0x8044e888d7187e 0x274613f85b30b5e 0x4f261fc58b0af1) (w 0x4f631e80ef16ca 0x16c42bc80530aed 0x1440904c458b66 0x482625c049188f)) (q (w 0x15fc0f08047149a 0x31142d985b11896 0x29362c988c8808f 0x23c448685171629) (w 0xf0c1c286b50d5e 0x24142c986371212 0x18a405f8748962b 0x16cc2da88bb0542)))))))) (q (q (q (q (q (q (q (w 0x15fc0f081c6817f 0x16cc10285b1162a 0x15e413381c69177 0x16cc10285b11176) (w 0x2fc51a89d11126 0x27444498321008e 0x1dbc3ad8370817f 0x2c565218b3c9177)) (q (w 0x9e402387490642 0x11e4e88893017e 0x16bc2da86370d1d 0x16140d2887a817f) (w 0x2a1c4a98a2693a3 0x3bc07388d7104e 0x30c3a44a278196 0x30e5b2811d0542))) (q (q (w 0x289c2c089d10aa9 0x16bc244863b0186 0x2fc4848b150b66 0x1934190813d11ae) (w 0x76a061c04711f6 0x27460db86571502 0x232443d885d092a 0x48402b806300c2)) (q (w 0x2be453a87490222 0x18c448286410186 0x93c58a813d11ae 0xc841e383c3077a) (w 0x235a061c04711f6 0x209c47280e90276 0x242409082df0222 0xa2c0ed8c4100ae)))) (q (q (q (w 0x247c4c687110fa6 0x6dc15787350e6e 0x2d94065864104da 0x93c31283030b0a) (w 0x224c02388fb0642 0x2ec0914a278186 0x76c02b80bb8242 0x6dc4e087370e22)) (q (w 0x1d24133887b0b0a 0xc0c1278641144e 0x30c449804711f6 0x1cce39981da944f) (w 0x79443d81b71382 0x193c2c0824f00ae 0x6dc39982b09503 0x2412399c64f04da))) (q (q (w 0x2422513ca27169e 0x3944138c4117ca 0x263454081230196 0x193c13682b10e6a) (w 0x155a540ca3701ee 0x15c0cb81230066 0x24142c2873303ae 0x1cdc3888a810cc2)) (q (w 0x99c43d81b70562 0x28dc07b826d0c9e 0xc0c2d7824f144e 0x224c02388fb0642) (w 0x6dc4e040478186 0xc862c286248187 0x16bc1a886390aa5 0x2d9457246258b66))))) (q (q (q (q (w 0x123c57c80ef14ea 0x7743898769072e 0x93c464819500b6 0xf1c1e182690f9e) (w 0x65c2a98341077a 0x17d420585b30aaa 0x310a0cac5b10b5e 0x16bc2da84ef0d1a)) (q (w 0xf1c1de83c31802 0x30f4312839d1352 0x15542fa8bed032a 0x16bc2d882010aa6) (w 0x2d3c482887b0b66 0xe5c0cb8a16832b 0x1f7438a876903ba 0x16cc2d786570fbe))) (q (q (w 0x241402d840f092e 0xf1c1e183bd1802 0x76a100c9050c82 0x19044e8439d836e) (w 0x145c53c462580b6 0x2be42a4854709ba 0x189424a848f11ae 0x17cc2cd88c90402)) (q (w 0x1f3c43d824f032a 0xef41e383c304d2 0x6565a789050642 0x16c42da86a71489) (w 0x24140ca86331212 0x1d220cac047169e 0x80605d81210222 0xc8603180e10e91)))) (q (q (q (w 0x80609180ed0401 0x48a312c6b31219 0x99c0ca466181da 0x242450980be832b) (w 0x164447d40bf840a 0xd7c2be4713832a 0x1b1c5b54733835e 0x1acc61e88f09353)) (q (w 0x1604570890d1192 0x16d432186570d4e 0x15d250bc0470b62 0x285c2bac9050b22) (w 0x65447d85b30b62 0x2b8456f88c8942f 0x16cc31f86570b02 0xf0c1e38a1715f2))) (q (q (w 0x23ec353890d077a 0x16d42d88047032a 0x23ec2d985b10aea 0x1ccc1ca4575832a) (w 0x2324570805b03b6 0x162c2fa8c3d0816 0x9a413387cf10f6 0x28d448286b311e2)) (q (w 0x16d412786a7121a 0xf1c1e183bd0b62 0x65447d80470b5e 0x1f743b487df0e2a) (w 0x2fb42a940478aea 0x3f423645758aaa 0x122407688d68e67 0x48c05d89050676)))))) (q (q (q (q (q (w 0xe14472839b0b2e 0x65447d8c3d0786 0x27aa05dc3c3070a 0x23c424689050b2e) (w 0x23940ca88fb0176 0x241205dc3c3070a 0x2ec46b84890cbe 0xe14472819511f6)) (q (w 0x150a05dc0470786 0x17cc2bc459789e6 0x23c40348547038e 0x11e408584970676) (w 0x2824091811d120a 0x23242d982050b62 0x65447d80bb06f2 0x38419d4479808e))) (q (q (w 0x2ec23c8201004e 0x125451a8904804f 0x2324023802711ae 0x65447d80bb06f2) (w 0x23942438046804f 0x9c1be88c90706 0x241205dc19511f6 0x11c100c48f1412)) (q (w 0x239446480bb11ae 0x23ec013838306fa 0x2cb44644027832a 0x23ec2d985b10402) (w 0x292a05dc027032a 0x15fc2bb847f03c2 0x16c405d88e50876 0x65447d85b3040a)))) (q (q (q (w 0x286205dc047004e 0x1c4c2bb41e1809e 0x65447d80270b62 0x125452642018b66) (w 0x11c2bb8201120a 0x23ec01380bb11ae 0x9e2d985b1032a 0x11e08580e1023d)) (q (w 0x16bc2da86350d19 0x16c42da8bda8177 0x8061b28b6e832b 0x28ea02ec6d500b9) (w 0x120223cc36d020a 0x2d2408d45f3821e 0x14c5ec465f88fe 0x24743db82008dab))) (q (q (w 0x16c401385f68e27 0x27ae2cc87cf8b5e 0xa2a50bc04d070d 0x2bac1ca4a1985a6) (w 0x28ee1378288944f 0x1afa522c1b90add 0x2ea525c71b036a 0xb4c23840bb89ba)) (q (w 0x2936226828b096e 0x29e62d885b50d4d 0x2fa096c2bf0259 0x2a064f589050d5e) (w 0x2f0256fc02b08b1 0x254c5264ae189ca 0x12243ef87d50da2 0x24142d7813b0866))))) (q (q (q (q (w 0x30ca526c26d13d6 0x1f5457a85fb084e 0x16bc2d8828b131a 0x9b44f58905004e) (w 0x1282572ca811126 0xca4347831f0c32 0x29344728ae505a6 0x235c570882701ae)) (q (w 0x81c10285b50176 0x18fc34b80270b5e 0x2a0444989eb120a 0x27ac48288f114ee) (w 0xa4c22286288177 0x16d406f80ef0532 0x2a2a102c5b3078e 0xef4223889d09e6))) (q (q (w 0xa4e4f58905078e 0x16bc2d885510bed 0x19f414988d7004e 0xa4e013832d05e2) (w 0xa4a14cc40b0ec9 0x47408a8aad018a 0x2114081820516ca 0x9c05f897d065a)) (q (w 0x118c05d890d11e2 0xc644968844840b 0x16c42da86a70606 0x123c50288c88527) (w 0xa4c48f87d315ea 0x241401385af0b62 0x23c4102889313d6 0x2392102c0bb121a)))) (q (q (q (w 0x2ec4868205032a 0x16043e740bb91e2 0x15b205dc0bb032b 0x16c1ca42058c0e) (w 0x27ac3128904888b 0x1ad405f44a18176 0x241405d8893017f 0x41435f455193d6)) (q (w 0x1cec14984a08c4b 0x12342a88af50fbe 0xa4e4f589050176 0xd72250c0ed023d) (w 0x29e448645518056 0x2ec4f589050d66 0x2fc48247658606 0x23ea05fc0bb13d6))) (q (q (w 0x191439d80c30b16 0x235a3e7c9eb120a 0x28dc09088c90642 0x2bd424b8493023a) (w 0x16c42fb87cf0fbe 0x1d9405d80270b5e 0x27ac48280bf1126 0x18cc314432190f6)) (q (w 0x1acc61a890908ee 0x42c3a4827d0d6a 0x81c2da83210222 0x16cc1e383c3077a) (w 0x2fc14988e50176 0x79a103c9eb120a 0x270414481af032e 0x2bd43ef873b0da2))))))) (q (q (q (q (q (q (w 0x2324217849700da 0x17dc322826d0b4a 0x2fc44982070bf6 0xf0c1de85b10eca) (w 0x27ac48280270b5e 0xcb205dc0bb0a6a 0x9e05d82d3004e 0x9a05dc0d90d7d)) (q (w 0x10c0ed4027832a 0x30ba05fc3710076 0x190c44e84690082 0x1f4c48e84890866) (w 0x112a0cac04b0e7a 0x1264580420790c2 0x9f63aa83b5068e 0xa4e3aa834713f1))) (q (q (w 0x1332190c49b0da5 0x13321dec7170f2a 0x1e6c28643c3875e 0x10a45f98920878f) (w 0x5f42a286ab026a 0x10a6013851f1306 0xcb2021c04303b1 0x19c4369442f85e6)) (q (w 0xe7452c81d888ef 0x26a43838545836e 0x29640ed45af8d8a 0xe3c43045b183b2) (w 0x4c3e645b38032 0xe7a2dacbf3001a 0x20b2338c593084e 0x18c3d7453f8a7e)))) (q (q (q (w 0x10a618c84288e93 0x1d962dd859b0bfd 0x126c36982a90b61 0x6423e7c3c90e0e) (w 0x126c1b886d30ebe 0x1634576475f875e 0x218401081d8904f 0x21162d98365036e)) (q (w 0x21ee1a283611809 0x224e4468961110d 0x25ec466896111e9 0x22ec1f886a30cc6) (w 0x76415582a90ebe 0x1fc432188610042 0x3f442285b3096e 0x1f3a3afc3d10082))) (q (q (w 0xd1443d86c70d8a 0x3f442285b30866 0x224a3e7c3d10082 0x1f7c38a87cf0ebe) (w 0x1f4c48e8469096e 0x10cc32184890e7a 0x25f4424475f913a 0x232621789131127)) (q (w 0x223444c87cb1065 0x840ee824f1192 0x3f43e785b310c2 0x1c54025875f16c2) (w 0x1041e884b70fbe 0x1cf43e9891d08d2 0x227421986430912 0xcb460d832a8ebf))))) (q (q (q (q (w 0x221a29fc0270a7e 0x226440a88330852 0x93c214c53f111a 0x1f3c430802103ba) (w 0x12c3578b6101fa 0x12dc3ef871501ee 0x2474234804107a2 0x190c244873d0fa6)) (q (w 0x1f2e3af889d0866 0x2a1c3e580fd0b65 0x113c1e8804b0ebe 0x1043ea8953089a) (w 0x1cf43e9891d08d2 0x227421986430912 0xc9c33b898a8ebf 0xbcc4bd842f053e))) (q (q (w 0x209450189070f97 0x1b4c31d826b0d26 0x1d7c2d685ab1122 0x1f544a9844d096e) (w 0x190c244873d0fa6 0x1b4a3afc0270866 0x209c47f48d7857a 0x17ac4f248e5919a)) (q (w 0x23c661081dc8bd7 0x3f42d988610042 0x1f7c38a804b1596 0x2474234804107a2) (w 0x190c244873d0fa6 0x130c260889d0866 0x24163398bb091f7 0x23ec44b8899102a)))) (q (q (q (w 0x227402587cf0d66 0x247423487df0e2a 0x190c244873d0fa6 0x130c26084b70866) (w 0x65c2d981d88f9f 0x9ac05b82a50552 0x1b4c31b80e705fe 0x16ac4488907104a)) (q (w 0x130426187cf0b5a 0x11a41e880410ebe 0x254c48e844d089e 0x1f7c3ea87d30e2a) (w 0x10cc321873d113a 0x3012152c04b0912 0xbfe06a84bd0992 0x7723afc01715cd))) (q (q (w 0x1b4a3e7c017003a 0x22722d5c5ad0b56 0x23ee15280cb179a 0x1744351490984fe) (w 0xed2486c3af0cd6 0x94438d49218686 0x27ae02b811884a3 0x241a4fcc0cb054d)) (q (w 0x83c0ee4a058d5e 0x7dc183890c841f 0x2184422855d10f6 0x258c36381990f8e) (w 0x1c5439d826d01fa 0x1043f887df0da2 0x190c3e9891d08d2 0x113422783d1113a)))))) (q (q (q (q (w 0x1f544a984330912 0x19ac369490d8e7a 0x10cc1a1887b185a 0x32c5e6466b81a2) (w 0x6dc1f885d0949b 0x9cc33682af0d46 0xe7a0fbc1f7060e 0x243253bc4270b36)) (q (w 0x29e64b1890d8336 0x9b44b185ab1219 0x1f4c02584330c86 0x243639e87df0da2) (w 0x774053c0a700b9 0x856025820d042a 0xb8c183866d0d45 0x26a41f883f3042a))) (q (q (w 0x12c35f874107d6 0x66410a828887d7 0xc2c183871b0126 0xea41e689a90186) (w 0x2e543aa866b068e 0x34406c86bf0dba 0x10cc13685ab0096 0x9b40cc855c8617)) (q (w 0x198c31986908cd7 0x75c0db83c90da6 0xa2416982e3041a 0x112c25b81f70cd6) (w 0x9b40c585ab0616 0x1f1c37f874116c2 0x3640688b950d7e 0x1cec025890d01ae)))) (q (q (q (w 0x1f7c36f86d10e2a 0x1043f887d512a6 0x1cf43e9891d08d2 0x227421986430912) (w 0x2a4236ec8fb0cfa 0x29e2484c6dd1212 0x243639e87df0da2 0x2043d7809500a9)) (q (w 0x12dc0af81610262 0xe3c02d844b1016 0x15c0d781b707d6 0xb8c10681dd03ae) (w 0x1abc424882b0316 0x7dc335828905a6 0x1d843e386ff0e82 0x35c06c8b950d7e))) (q (w 0x9b407e890d0196 0x1b744848a0516c2 0x1fc4234835f0082 0x1b4436f8953123a) (w 0x1f4c07b873b0e2a 0x1cf444e87df0faa 0x12c24484330c86 0xab))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,117658348609669),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,126033025614159698469126149),(18,3456776136663468947104060511313736342870048772),(19,235),(33,89464347894028006462652423),(35,118211795378312),(37,67),(42,314473343821885096935612391465),(46,21763099804354644795244548),(65,7674768869354344947848),(67,1148541614803255455),(70,389300641935207681905832873525591345864708),(71,9372081014208897974367),(72,3189150858733424164177580376726053472253952017),(83,3033010249321970167507165673436066461463396356),(84,860283745827127432),(92,129660319644891343849947155),(93,119989023840511190087385094),(94,140202632405182),(95,6612798422729536300421297610293289),(96,13490110599),(97,11437512807084961734697),(99,140201625632927),(113,9002970490152766840979),(121,2039977),(150,10404369016175280226331),(151,1270082716897075218),(156,1139548161054703789),(157,13872496543862660718677),(158,14295728309),(159,16980025513),(160,140202833797321),(171,122060489285767),(172,8560329692229227577479),(174,17114833069),(180,703177749932507118923143110676),(184,292182261315732151377418469398),(199,16980385997),(200,27112816739),(201,15101313169),(202,2454429081982990357641964999057412),(206,1315075283132653572),(207,1315079681447600132),(220,2150190453584585897409895756611588),(223,10847144907794660253702),(225,127005338443912),(239,13872496543861586862121),(240,1368199),(250,26643054691),(252,15101296847),(253,1769972931565568044),(256,59489889687644719326856261173129060390),(258,108203399286036679835312166),(259,462799306919490356556536903337049151553540),(263,89464532510089730620424200),(266,221518342828355277054510710555201892733420410266238980),(271,76473561155696537263022254),(280,886458764233252442973650935846),(285,130870278536229392593764366),(296,119687567112827634096349201),(300,72241878047169870420320452),(305,128655344148625),(318,555397317154963084490871387656276782104580),(329,4549814825290597184644033921784386575288254468),(332,4239281126499911338646651638677512),(334,103366241058964),(337,123159597981865),(338,299612925046751752641841537044),(339,16980025492),(342,170428463366166),(346,1396180759227973654),(349,1396180759765016614),(353,1139538264174731440),(354,124826092160020613624643610),(359,140202632241307),(360,1022421581635739802),(371,128655545450653),(373,1053946228801650845),(374,1139539361270243502),(381,3481929),(382,139100369068205),(383,2150165700526935801809428260470790),(389,1391934788763437527127284284861434727510206586973132194659360860971014),(392,128655679651999),(393,140203437580460),(397,9408893441962145054879),(400,124825944748215754623172658),(407,80273342496835),(411,26374619235),(412,108311694327940),(413,109411205955716),(414,116008275722372),(415,124804368744580),(419,1459208065542299652),(420,1459212463857246212),(421,9003024534998502449353),(430,954875284611965060),(439,12027664488512367419398),(440,12027736546106405347334),(441,12027736550504854511622),(448,14295834771),(450,963883583378350214),(451,1035941177416278150),(452,1035945575865442438),(462,10920940922625371480072),(474,15053020595190753755202),(476,112709740839044),(478,2515281263158786803703400460992540),(479,113809252466820),(481,105181121531399714988720156),(482,120406322233476),(483,120897230973367289347948574),(484,27381252195),(497,887303695062114436),(520,831924723608170158329017245737),(532,4462565913036563194565478769213468),(535,16980025520),(546,812120101089506725772310945809),(554,604181540181999570305777287332),(556,120960574849172),(559,711654512695975969),(560,1139540462862508180),(562,623995532539951397781544075397),(565,12617996333166656798742),(568,139104060407996),(571,68629589687874528167707200597950677042),(572,7261949424761318277199185171496967),(577,9408852905719624155286),(590,12544213862120780636180),(592,117108055801989),(593,129661795582611912733114394),(600,1013430876397756575),(601,126035202699298451896287282),(602,127008023060627),(620,9335169515514481582200),(630,120960709206217),(671,815248299644665884),(674,732948758679163657353294839812),(678,26106183779),(680,954875284611965065),(683,129757942939812),(686,421971238626495623837598853285389619216388),(693,886400735498763035597200875593),(697,8781695141208057831625),(698,73753182904654541010337960),(701,8560329705974398263431),(715,76170628670473785577144476),(720,1535760461839351828),(721,140204712779966),(725,1860051524471373874),(727,3300651859808604803549914522464973722002440196),(728,732948758678933967724783665156),(729,22972210321121080456060934),(730,4746640986166338136201148935602228),(732,200118431744044),(742,314470321470415540720478142508),(743,108203214755541698256355366),(744,1648378493358686254),(745,1648386740299874350),(755,1144045712428351662),(757,1148557009106747569),(761,122060220711071),(768,16980287669),(777,11400502217102437531668),(779,124806717800596),(786,14647106643978392584196),(789,122060489285782),(791,140202632265903),(792,2039989),(812,16980590812),(813,9408839381174497566870),(815,69521167673662057521266836),(816,14295302277),(821,421971238626495623837709520239032994414596),(824,1040455222471213252),(841,134152566751389),(842,1148536116574019782),(844,1148557008905420989),(860,1751936540138848260),(861,102762273731957281458987028),(862,1769950938648330244),(863,1787965337157812228),(864,1121526065158439108),(865,124824616379946375282081811),(866,1823994134176776196),(867,1842008532686258180),(868,3514711),(869,1751958533056086060),(870,31133308239327159508082710),(871,3514653),(872,3547445),(873,15237560108916392214578),(874,118211594215559),(879,3547409),(880,14352044320389790793794),(881,14499618272979467206722),(882,19949194611137382822494212),(883,3252501),(886,3350811),(887,1866130252360779871084523250941964),(888,139104663568468),(889,3547421),(890,3383583),(891,3514655),(892,3547423),(897,3219749),(898,3252517),(900,3350821),(904,3481897),(905,8376927351593283010995480424947750),(906,3547433),(907,14794766178158820032578),(908,14942340130748496445506),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,140200350310545),(913,3910970979345934680080),(916,2531625),(917,2072825),(920,140204712902846),(921,103367511432038939215151123),(925,3547447),(926,1693419987324821589),(929,3350845),(930,16980222109),(931,3350847),(932,9298064316948259307644),(933,3187015),(935,262470492037476336092465086468),(936,3285317),(937,3318085),(939,16980082875),(941,3252551),(942,3285319),(943,10920940888539839766533),(945,124523196739434889154707464),(946,139102181204144),(947,1139538264241578148),(948,3514697),(949,120958427046042),(950,16980336853),(951,14610298737421724516418),(952,15385134061506068627506),(953,14757962780698666025018),(954,15053110685878018850874),(958,1098977826827305021),(959,15385134061506068627509),(960,3514709),(962,13023824702788266934294),(964,1544799547535278102),(965,2109625641027444646753116438708246),(967,80273342496875),(974,756685010740740136),(979,3514721),(980,900800198816596040),(982,954843394345042004),(983,1134987379439861884),(984,1143994578694602878),(985,963850593599782998),(986,1035908187637710950),(987,3383655),(989,3481959),(990,990909028157669508),(994,1008886589873487968),(996,15101313231),(997,9335151508263737401522),(998,810728206269186100),(999,10920940892388331790341),(1000,127008694149255),(1003,3449209),(1004,2454463747326589378297016368119828),(1008,117111948648584),(1009,123709353959560),(1010,1117012568181407864),(1011,15101141125),(1012,1139534415078768788),(1013,3416445),(1014,130857454805197),(1016,3383679),(1017,9408893443614701092999),(1021,963880279541031001),(1022,26296571781038489540403204),(1024,8634089656273023074441),(1025,1148545462221480112),(1027,123709957972125),(1032,1022571721747150195846537592854),(1035,118211795869897),(1036,1013420430365892744),(1043,1148544912062988454),(1047,139103322054813),(1050,1062977069301235887),(1051,711649014467035166),(1058,402911604487639958362151315646478536556550),(1062,13909241396178469666823),(1063,15237433991633412866070),(1064,2941237),(1065,963886881912594521),(1066,12148088979),(1067,140203236368585),(1068,123314344747336099095494722),(1069,8634058124478226407589),(1070,1035937876733272169),(1071,124836643967878641853546546),(1072,22972247214609227875139588),(1073,139101979844796),(1074,995412079304810661),(1075,886458764233279465124794974246),(1078,1148547662855143593),(1085,144294679154210597108698960016868626284550),(1090,122407650373614628820762655),(1097,1148556455256752158),(1101,110510986133639),(1102,4464580491881843695638),(1103,114358941221000),(1104,17114833084),(1106,959382732328190084),(1108,123709353959581),(1109,122060220833990),(1110,3210012724991264808980),(1111,1099008067021463748),(1112,1148544911324610729),(1113,17114202287),(1115,1116972980930379896),(1117,2150187984958800258232302042628102),(1119,262468981064678267941168398340),(1124,815248298034036766),(1131,124825944748209705295765554),(1138,77078319051249753508331592),(1144,10921319225543356612616),(1149,36573843389496063554912297),(1154,140204712886429),(1162,103366958043230825345597513),(1163,103366958043227526810714191),(1164,1008923978503233625),(1165,103367511432038939215175702),(1166,3383639),(1167,3383607),(1168,1010191111911886874112713859138),(1169,140203706269907),(1170,17114833116),(1171,1144052852273913953),(1172,12617996333166656643094),(1173,1396180759832076310),(1174,1396163717401845791),(1175,1148557009039884501),(1176,31133234447846165530722324),(1177,140202162667679),(1178,9408884439714182586569),(1179,1013428127551529110),(1180,130304208502836),(1181,138550612820088),(1182,1148557009576755388),(1183,120960574963893),(1184,1148557009576632508),(1185,1148505326489878670),(1186,17114808495),(1187,1148557009576886460),(1188,169328817643540),(1189,64987179143083960426365063),(1190,123709957988497),(1191,1144050653183541345),(1192,1144032512986611838),(1193,3416405),(1194,1139544861714432196),(1195,9003074081740625051817),(1196,2040009),(1197,128655344148649),(1198,954868135906754644),(1199,1540265),(1200,15101296841),(1201,169328347742228),(1202,136905640345652),(1203,1116974629257904180),(1204,16980345020),(1205,1143996227424780340),(1206,262470492037476332793191841836),(1207,140203773083820),(1208,140204713042109),(1209,140203437457580),(1210,968384434159108228),(1211,1148547662922252463),(1212,1148557008771088559),(1213,139104999932085),(1214,17114202271),(1215,117108525678728),(1216,3088693),(1217,1148541610709139598),(1218,139654620700759),(1219,138003139313814),(1220,1044947826982305928),(1221,1053947328648847525),(1222,3416373),(1223,954862087519248519),(1224,127556839325829),(1225,217903139613466041255649902612),(1226,127554691563656),(1227,2555846082366163931527589801771038),(1228,1013428126947205270),(1229,9335052421375286984858),(1230,139104194724016),(1231,140201759989950),(1232,1144019321397502110),(1233,14429520007),(1234,1053966021823094981),(1235,1556649),(1236,252563344724350999821138575364),(1237,110512261349512),(1238,16979984541),(1239,8560239617486827618436),(1240,1044959372659728548),(1241,1387154318989631508),(1242,140204713033950),(1243,628911624662493794067850821662),(1244,103366958002694580072947734),(1245,169328817643556),(1246,139102986608788),(1247,103367843486943064869191750),(1248,1396180759832076326),(1249,2810167),(1250,102762273731957281459183645),(1251,12617996333166656921670),(1252,8781695134059420057773),(1253,130857454665901),(1254,1044958822098567304),(1255,1544799546729873430),(1256,299617156656127344561180975112),(1257,130857454403693),(1258,128654672912541),(1259,12617900199),(1260,113944653095951862283403284),(1261,130857454403665),(1262,8634116660276118233255),(1263,128655545508014),(1264,26599578134324323012624406),(1265,999919528229519510),(1266,140204713033918),(1267,120960574455941),(1268,118211594543254),(1269,10067542025),(1270,139102651064477),(1271,1228821),(1272,12544457057050414456914),(1273,139103322087625),(1274,1098996520874180756),(1275,130857454641328),(1276,16980025365),(1277,128655612616849),(1278,102763306745121808962527252),(1279,140203437555857),(1280,1116994974048518160),(1281,102763306749625409193877524),(1282,138546988916843),(1283,1396180759831822355),(1284,2040021),(1285,123709756727494),(1286,1148546560659202196),(1287,9372062948129113825311),(1288,292182262422707962826025254932),(1289,103915996954748),(1290,1396180761509675027),(1291,1035941177416278159),(1292,1387212592636117012),(1293,99517748904069),(1294,134152566751365),(1295,1556655),(1296,15705014431),(1297,123709488234655),(1298,127555094257828),(1299,113945095817806883876028424),(1300,15101255887),(1301,123709018448029),(1302,15101173917),(1303,123709958086813),(1304,123709756727453),(1305,13490266278),(1306,2040039),(1307,1228933),(1308,12752117927),(1309,1387141674538803236),(1310,122060220211335),(1311,13909268418326325411862),(1312,75564874335441879278280861),(1313,103366240837765),(1314,32702415023542671729326757736682564768141433520132),(1315,1035937873579024425),(1316,1482925),(1317,2150098843603384418182525842767876),(1318,188437),(1319,16980590780),(1320,1135023662853726292),(1321,1135017065783959624),(1322,6937396204549960823247527316365320),(1323,6896633338210444523070281029951570),(1324,1315079681783144452),(1325,117112082825397),(1326,17114677429),(1327,124807187701924),(1328,99139185693987379016704008),(1329,140204511650014),(1330,118211795779765),(1331,140204511314095),(1332,140204712829085),(1333,130856984846512),(1334,1013430327111630998),(1335,15839396015),(1336,15503769766),(1337,812120101089506725772176728081),(1338,14429888659),(1339,123708548628676),(1341,1139531664621674661),(1342,140203706368177),(1343,117112082866324),(1345,128654673019039),(1346,28412966877258715729666079),(1347,102763306898245296610058260),(1348,13909268418326325149718),(1350,1144013269788205108),(1351,139103925936302),(1352,1135006070667681844),(1353,102763306749625409194074141),(1354,1135011022027219100),(1355,12544222869320035377220),(1356,130857454854342),(1357,92919873962120),(1358,9002970490149545255045),(1359,846786653983331405525146026057),(1360,140202632265900),(1361,77078171589914098054824056),(1362,1134993975838171159),(1363,1130537662727880868),(1364,1139540462862368932),(1365,1035914782559625239),(1366,7896021713497137275014),(1367,1139544860908814523),(1368,140204712902815),(1369,1148536116574019785),(1370,11437512777946494058503),(1371,1144034165945630846),(1372,140200350449823),(1373,1098999269653364757),(1374,120960709206197),(1375,1144031963700273247),(1376,170427591024662),(1377,11437512777947031134246),(1378,1144052852139696225),(1379,108203214755541699262603271),(1380,9335151479123860553876),(1381,103915996545052),(1382,1693419987324829779),(1383,9298163434072474353694),(1384,1396220895764561958),(1385,11732696752056516853790),(1386,1148545463832150192),(1387,990891432280555627),(1388,140203236507838),(1389,134702322122836),(1390,1387177408263856148),(1391,990909025943101573),(1393,1148544913740849353),(1396,1040449725718405270),(1399,9298285031262413357086),(1400,139649856028688),(1401,623995532539951397781544075412),(1402,206716307046488),(1403,70730204196258027646017668),(1404,981902380337037398),(1405,9408879931166014644392),(1406,117111478722707),(1407,999917329072046230),(1409,140203437834412),(1410,1148544912331448496),(1411,1135006620222169185),(1412,106393183302011025042898976),(1413,1117012568382709880),(1414,1139534415078768836),(1415,139654889152609),(1416,2941239),(1417,15704998065),(1419,1130537659036631188),(1420,13208337187768711561257),(1421,120960574890165),(1422,1044949476249747589),(1423,11437981243027986300966),(1424,1040453574142902404),(1425,140204712829133),(1426,1098995421161300116),(1427,118209647952019),(1428,11437512807084156174343),(1429,140202431144134),(1431,1148544913740734662),(1432,16644751479),(1433,62871669684270893469147278),(1434,123709957988553),(1435,123708951306399),(1436,1035950524204638342),(1437,7416406361532837953576),(1439,13490364549),(1440,64080447947945132453707920),(1441,1040455223679312073),(1442,140203437908145),(1443,1134999473597915176),(1444,1035941177416278153),(1445,1144037459044016224),(1446,127557309145264),(1447,249),(1448,15975150612950527803412),(1449,15975623494759893843988),(1450,15101296721),(1451,950370032092782724),(1452,6678527591384127406120),(1453,69521167673658758919274630),(1454,13490184327),(1455,1135030259923492960),(1457,1396185709312000031),(1458,1212551),(1459,1116985074954018856),(1460,9003056050848098713748),(1462,2576128491667288936085707345477676),(1464,1099005867595309229),(1465,292182262422707962826025328660),(1466,2393557093766823631470800968851478),(1467,103367511432038389325045791),(1468,8634089656273022886021),(1469,103366241099924),(1470,1099008067021627556),(1471,118211795796118),(1472,130857722839121),(1473,103366958029716727928528918),(1474,9408852908469007302810),(1475,1148557009039925461),(1476,314465183129844807774209490964),(1477,1148546562739396765),(1478,1098999269653364937),(1479,1139540463198052540),(1480,1062977070509400240),(1481,15101313225),(1482,15089819494550180372486),(1483,1053945679045681300),(1484,11342610565),(1485,3088695),(1486,1098999269653364869),(1487,15101288603),(1488,1148544913002610895),(1489,9002898420463094104198),(1490,10067443733),(1491,217903139613466045104142041108),(1492,140202162692255),(1493,117110136520868),(1494,1044947826982289544),(1495,13221675141),(1497,1148548761964372158),(1498,140202833731774),(1499,140202833797328),(1500,116561924391109),(1501,1441855),(1502,122060220809351),(1503,1067452079008948356),(1504,139104060407965),(1505,15101296845),(1506,123709488226505),(1507,11363577188362316300317),(1508,16979927197),(1509,17114144927),(1511,110512261218452),(1512,1212425),(1513,120960574963860),(1514,1116979029250982008),(1515,13490266262),(1518,810740302977540228),(1519,140202833682591),(1520,1044931881915957383),(1521,1053945678710276255),(1523,9371954918371362455710),(1524,981901280825409620),(1525,12550840489),(1526,887308094182588581),(1527,9298059812248247607377),(1528,549711270947250233615007760526),(1529,8634089656273023344775),(1530,846844682976075229936818307094),(1531,76473782561669116780339374),(1532,792726454291046533),(1533,11363613230904304435253),(1534,1071984268623061157),(1535,19948899517284195091136516),(1536,1008926177124515936),(1537,140203706007647),(1538,262470492037476332790507159556),(1539,128654673035421),(1540,113945612425733335698161686),(1541,1139538264174698672),(1542,1139538264241643693),(1543,118211795820692),(1544,140204712976574),(1545,17114833077),(1546,140200484135007),(1547,1067469673342738564),(1548,626471413061271037147977580700),(1550,1044931881915957381),(1551,999917328870719511),(1553,103367843595028905834700873),(1554,127004935766152),(1555,139653412757623),(1556,589330189420618157237992784041),(1557,67103316016415098771914884),(1558,245138425051357206955090681877),(1560,119687567288493311217205314),(1563,17614096571487847391846150224063021060),(1564,3791296845040390002765814717956572204096831517),(1565,71939609680754868823064710),(1567,130857387704486),(1571,13355778183),(1572,963883583378350217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20648b89150e9d 0x2a6202ac6b300a9 0xd1a04ac58b0baa 0x1e54370875106c2) (w 0x4c61e884cd0f22 0xd841b287190321 0x1d341b5854c83ef 0x1b4c0fb83470e9e)) (q (w 0xfae1e881310d06 0xd840fb871908ed 0x1b4c1b5819088ef 0x10cc263867f0526) (w 0x12ec3b742938d6e 0x153635b836b898e 0x155a128c25304a1 0x1ada33fc5bb0b36))) (q (q (w 0xd0c3b786d30cce 0xa142198361185a 0x8b402e81d8850b 0x12c35f871b04a2) (w 0x1b7616b8a3a845b 0xb6633482d90d0d 0x76a1e1c3a90785 0x8b40eb40a7814e)) (q (w 0x29a116c04b0372 0x64419040a78096 0x113422783d110f6 0x10cc13685ab0912) (w 0xe5a190c3650c86 0x218237fc9c103a2 0x1d46226844f07a2 0x81e1d483c3040d)))) (q (q (q (w 0x126c3cac2bd0ee9 0x16ac025854c9213 0x10cc39e87d304da 0x15361b087f90c86) (w 0x6c410682bd0e35 0x7640ee82890da6 0x112c1c782850322 0x12241b283210a9a)) (q (w 0x254c3ef86d10e2a 0x1f4c13685ab0faa 0x1afc32184330e7a 0x12c36387f90d8a) (w 0x9b42d58292850b 0x1fe436286430fa6 0x1f544a982850d8e 0x10cc244804b0e7a))) (q (q (w 0x18cc345855a8527 0x1b1c3fc86b68a9b 0x923fcc04b0d6f 0x181c334856d046e) (w 0x6dc06187f90d0e 0x21841d483d31352 0x66414382930896 0x16ac3db87eb0e76)) (q (w 0x1d4432187d304da 0x1f7c3ea8953050a 0x12c07e81050e7a 0x642149c4330912) (w 0xb5c16e86d3045a 0x9b42d586b70d02 0xa4c144804b0d8a 0x1c5408280fd050a))))) (q (q (q (q (w 0x1f4c13687df0da2 0x8b632184330e7a 0xa1606c819b12c5 0x1dd41e782c10dfd) (w 0x1e5c224849b099a 0x8bc0ed429381ae 0x19bc01281b11382 0x112c1c78343076a)) (q (w 0x9b421981990526 0xe3c0ee429386c2 0x2424171844b041a 0x10cc1498289057a) (w 0x112a149c0d704da 0xa4c1b586671242 0x9b42d58c2d0da6 0xa4e1b087410866))) (q (q (w 0x81e3638797040d 0x8b211ac2350125 0x1cf43ef86d1050a 0x41402a86b6845b) (w 0x126e025889d01fa 0x16ac36986671871 0x112c1c785b10552 0x1c540c8849b0996)) (q (w 0x6543ea89530fbe 0x1c1c02a822d054a 0x41402580fd0d8a 0x24742348365113a) (w 0x190c244873d0fa6 0x174c102466f8866 0x67c10881f10d0e 0x6dc02e825103ae)))) (q (q (q (w 0xf4c4d485af05b2 0x112c43083a9075a 0x1f7c38a849b0996 0x1edc3ea87eb12a6) (w 0x11a411682a5032a 0x122439e87d3123a 0x1afc02a84330c86 0x1b1438386c70f8e)) (q (w 0x2274082804b01fa 0xb0436941958cde 0x23d216cc2af040b 0x22421e9c88d085e) (w 0xafc0a8449b95ae 0x94413982bb055e 0x16bc0db805d0146 0x21841d483d51352))) (q (q (w 0x28e02586bf0892 0x232444c80871065 0x1f3c127810307a6 0x112c25b87df0e2a) (w 0x8b41528195003e 0x190c3e9891d08d2 0x1f544a98055113a 0x21e24484330e7a)) (q (w 0x1de433484110e3d 0x7d41da86e30da6 0xf3c043836b0976 0x12c1b083970816) (w 0x112c3e787dd0ed2 0x6c43ea8953003e 0x76415485ab036e 0x743ef8715002e)))))) (q (q (q (q (q (w 0x11a411682a5032a 0x227402a8489123a 0x190c219873d0fa6 0x35408180f70852) (w 0x1f7c38a87cf049e 0x65400f844b096e 0x2474234822d054a 0x15444e86430fa6)) (q (w 0x10cc39e87d512a6 0x2414483401d8912 0xa2a043c90b104a 0x21ec138847711ae) (w 0x16aa0cac43303ee 0x654227422d84da 0x12e425f8859172a 0x1132152c3610866))) (q (q (w 0x8b415282bb949a 0x254c3ef86d10096 0x122423480410faa 0x1f4c48e889d0c86) (w 0x8b635a84330e7a 0x16ac36980810321 0x6643a182e3057a 0xa2c14687550ea6)) (q (w 0x24740018271068e 0x20414288608103 0x1f7c368804b0892 0x1043ea8953138a) (w 0x1cf43e9891d08d2 0x227421986430912 0x20625f84b9045a 0x244a1e9c65911c9)))) (q (q (q (w 0x27040d783d30cb2 0x1b4c33187750582 0x1cec48b819104da 0x2cc36284b706be) (w 0x190c48e84690082 0x2e5404388590096 0x12e4040844f01b2 0x27143ef804b096e)) (q (w 0x11a402087d512a6 0x122439e87d3123a 0x8b444e84330c86 0x293c17c881a8103) (w 0xaec44e40878cfe 0x122421987d512a6 0x15400e80810e7a 0x225a00ec01d0d6a))) (q (q (w 0x25ec02ac899124a 0x7600e88fa8103 0x223c41983191821 0xaee0138972845b) (w 0x21ea0cac3670329 0x2e521e9c34306ce 0xf4c1da846f0202 0x141406884330686)) (q (w 0xec02144298a12 0xfc01c81d88087 0x2f72021c04308de 0xb6c14844b9805a) (w 0x3f435c45af8332 0x1334098879108de 0x3f405c413187a2 0xfd42b881908cdf))))) (q (q (q (q (w 0xc841da81b10da6 0x1b1c33580250ee6 0x19bc00386c50ea2 0x1cec3ee82d50296) (w 0x1f4c2d582850f6e 0xa2c24e884d0c86 0x113422783d104da 0x1f544a984330912)) (q (w 0x1f7c36889630332 0x3f4237414b8e7a 0x30c43a786bf032a 0x52c09884fb09fa) (w 0x1134227849d07a2 0xa1448e87d512a6 0x1f4c2d587df0da2 0x1cf4136884d0c86))) (q (q (w 0x26a2098c4330912 0x656159814b836e 0x40c284842908de 0xc86068826d0866) (w 0x30c2b882370ba5 0x30b40c8867f836e 0xeac24f827d0da6 0x9b42d587b7075e)) (q (w 0x1dd21d7c7c70866 0x15c41e486d30582 0xb0613687b71382 0xf2414487950da5) (w 0xe5416081b703a2 0xfbc1f683f5040e 0x81e3cf826d0a1a 0x1b145ca80d7075e)))) (q (q (q (w 0x9b42d5832101a2 0xb12160c91d0866 0xa1c2ae83070cda 0x15c2162c26d0332) (w 0x1a060db80c30d42 0xb8c0f880930429 0x1a041e486d3057a 0xf3416282890127)) (q (w 0x141c09583b50686 0x62c160830b0a06 0x16ac3db891d0642 0x2e5406b843304da) (w 0x1bac35c873f0df6 0x34435e86db000e 0xa4c0a541f18096 0x81c081846f0566))) (q (q (w 0x35c136891d0866 0x52e06886bf172a 0xac40db869f10bd 0xe4404942078566) (w 0xb14144820708ce 0x52c285818b0256 0x126426683c3079e 0x1c5439d81f10896)) (q (w 0x1edc3ea89530dbe 0x1f4c2d587dd0ed2 0x2e543cb80d70c86 0x1bac35c873f0df6) (w 0x34435e86db000e 0x1b44142801d0262 0x1cf4136884d0fbe 0x24e02584330912))))))) (q (q (q (q (q (q (w 0x1a9a095c4670329 0x23fc18c814b8baa 0x65c0438913154a 0x198c3ba82bd0512) (w 0x19fc13683c90da6 0xd041a1812b08de 0x13dc61888590896 0x1f1c04984fb09fa)) (q (w 0x35c0688b950d7e 0x1cec00e804b0262 0x1edc48e87d512a6 0x16ac3ef86d1050a) (w 0x9b442686430fa6 0x21e21984890e7a 0x6cc28685cd0ae1 0x1b1c0fa879901f6))) (q (q (w 0xed43b786e312da 0x15c40e883948127 0x1edc3aa83c9068e 0x4ae3ee87690fa6) (w 0x4c62a785d5187d 0x6561b380590725 0xfb41fa86c70255 0x1b4c237809301fa)) (q (w 0x66416b868307d6 0x127414584c1098e 0x2474226844f12c6 0x1f544a98a930f6e) (w 0x16ac3ef86d1050a 0x9b442686430fa6 0x24e21984890e7a 0x29a095c1b70ae1)))) (q (q (q (w 0x940d889c1045e 0x1b5c136819900fe 0xa2203fc04b0d72 0x1b4c334807f0d06) (w 0xe440c5812b0792 0xfb41fb83f50a12 0x1124263836b07de 0x1b7c38a873b0982)) (q (w 0x2a4c3ee87690f6e 0x1f4c2d587d512a6 0x1bec35f8b950c86 0x213404980d10d72) (w 0x12c219848904da 0x1cf43ef86d1050a 0x254c39d83ae80ff 0x1b4414280d10d8a))) (q (q (w 0x24c5ca86af0fbe 0x1f4c1368489109a 0x1cf43ea86430866 0x1e7c35a850c8317) (w 0x2bc417383288367 0xc0c01386a9105a 0x744012823b0456 0x190c144819903aa)) (q (w 0x1b4439d84f50096 0x7561fa83f704da 0x6c44e0822f03ad 0x75414382dd0e3a) (w 0xf2436986630cd2 0xd1c1ca812b00b6 0xea41f783ed07ea 0x112c190818b0366))))) (q (q (q (q (w 0x1b143aa86af00fe 0x12c04980d1172a 0x247438a873b003a 0x2a4c3ee87690f6e) (w 0xa143ea8953010e 0x1f4c2d587df0da2 0x1cf4136884d0c86 0x2e203fc4330912)) (q (w 0x1c1a043c12501f6 0xe542d883470ea6 0xfb42378039007e 0x11ba049c00107de) (w 0xd9c02c85b1007e 0x24c38c874f0e0e 0x14dc22640018002 0x1cf43ea895300b3))) (q (q (w 0x11bc1b680be8173 0x10c0ca810114b2 0x1d6406780d505fe 0x1c6437183bd0e0e) (w 0x301207dc4490866 0x40628285090002 0xbfa0c5c61d0aa5 0x9d404341b3819e)) (q (w 0x1b4a043c7690202 0x150c44641d58d3e 0x113425b84f503e3 0x1f544a984330912) (w 0x21141b842078e7a 0x21c3ac8003068a 0x126c00083bd0dc6 0x40c285850908de)))) (q (q (q (w 0x24743ef87150c86 0x12743ee87690fa6 0x113422783d1096e 0x1f544a984330912) (w 0x162c2a940038e7a 0x24042a785bb010f 0x281a10ac637124a 0x4ac10a422f81fa)) (q (w 0x126c4cb83ef07ea 0x75411742158096 0xaa423741d584ea 0xd1400c81d906e2) (w 0x75436986c70042 0x141c48e84330322 0x8400c81d88477 0x25ea143ca150d8e))) (q (q (w 0xa1c0db823b0cc6 0x1c6437183b50eb2 0x247402584330002 0x9ac3e542938a0e) (w 0x18dc10a82930b56 0x1c5439d8643040e 0x1da43e987b70fbe 0xd0425b849d0fba)) (q (w 0x1224226844f07a2 0x1cf43ea89530866 0x81e013804b0006 0x260c19382411425) (w 0x11bc07b88c90632 0x190c489899707de 0x212448387d3123a 0x6340a6421591ea)))))) (q (q (q (q (q (w 0x6c0ee820d04a6 0x1b1c5b680210032 0x8ec0ea866d025e 0xa1c0d881b70322) (w 0xed437e87590dd6 0xef438c86e30e2e 0x225c00082150a0e 0xf440018207120e)) (q (w 0x190c226844f093a 0x1cec02584890866 0x254c3ef86f30e2a 0x1da43e9891d0faa) (w 0x223a001c73d0fba 0x26a200cc8990262 0xe5a0a6c01f07a6 0x104c2da418d802e))) (q (q (w 0x33c1e988870a8e 0x138427284d1102a 0x64601388910a86 0x1a4426482f91029) (w 0x64422584b701f6 0x224444c86330ce6 0x6460258433111a 0x2d4117830508ed)) (q (w 0x142428581010e9e 0x2474081846f0a0a 0x28341934101803e 0x8361798207804e) (w 0x40c23782a70321 0x24743ee87690866 0x1c543ea89530fa6 0x190c244873d0fbe)))) (q (q (q (w 0x32c28585090a0a 0x23320c8c4f50006 0xd04080834314ee 0x1da43ef87150e76) (w 0x40c237835f0fba 0x1cf43e9891d0912 0x40648384330c86 0x3ec2648acb040d)) (q (w 0x23d404781010896 0x14140c88907112e 0x190c23181630a12 0x1c5402584890866) (w 0x24743ea89530fbe 0x1cf43ee87690fa6 0x16c207dc0030196 0x6460da81018076))) (q (q (w 0x4140da810108dd 0x6b2080c7030d7a 0x6dc1b8423b8b92 0x1d340c882870e96) (w 0xecc13e83470e12 0x2b4435542538756 0x4ac2b785cb0c1e 0xa9c00c427d836e)) (q (w 0x1ae438085b1035e 0x14341298367071e 0x12c21981010f32 0xa9c44c4293923a) (w 0x8bc18187308583 0xb0400f84f50526 0x94c1e342938196 0xdb44dc8a15000e))))) (q (q (q (q (w 0x10cc2338293036e 0xa4e00f891d0096 0xa4c13e820d0459 0x32c16087b709ea) (w 0x8b64f58a54841b 0x11bc07b80b310c2 0x8341d483ef0126 0x32c48e804b0866)) (q (w 0x153c043420d803e 0x223c49c8633010f 0xa4e013831284fb 0x2692104c0270411) (w 0x9c18842c5804e 0xbfe01389d485c7 0x277a175c02705d5 0x9c173430b804e))) (q (q (w 0xc460138a2085cf 0x2a0a189c0271315 0x9c5474321804e 0xbb601382ec868f) (w 0x27ea18dc0270635 0x9c006436d804e 0xebe01389fe801b 0x98a10fc027043d)) (q (w 0x9c0084263804e 0x4e01380128023 0x29f21e3c0270fe5 0x9c58143f5804e) (w 0x126e0138a0c87ef 0x2c4a266c0271001 0x9c52e45b5804e 0x198e0138b448b93)))) (q (q (q (w 0x2e5a336c02715ed 0x9c5c5467f804e 0x1a7e0138bf68d07 0x2fca350c02712b5) (w 0x9c5bc46b7804e 0x1b8e0138be28daf 0x301a37dc02710b5 0x9c61446fd804e)) (q (w 0x1c1e01389dc8dff 0x1c8a013c0270d31 0x1c1456082510416 0x10c0c880bf04e6) (w 0x1d640a683d3109a 0x1c5439d84330202 0x7c3e9891d0fbe 0x32c153827c8323))) (q (q (w 0x12dc040427d8682 0xb0410686730896 0x1cec24486430866 0x1f544a987df0e2a) (w 0x1cf43ee87690fa6 0x19f400180cb01f6 0x632040c01d00fe 0x9cc369418d879e)) (q (w 0xef40c686e4841b 0x63602581950366 0x1fc33e89f90005 0x12dc0f88195803a) (w 0x13d424484330896 0x1fc39e87d512a6 0x65c5644699803a 0x18dc13582a903ae)))))))) (q (q (q (q (q (q (q (w 0xc13e86988e2f 0x9f600e867d00fe 0xed41a18b93110d 0xa1c0ca888d1122) (w 0x1fc38a84f50096 0x7404085070a06 0x6dc23c87df0e76 0x1f4c48e87b704fa)) (q (w 0x65624486430e7a 0x1b940d982a71121 0x11e40ca844b0ebe 0x141c13e81b7142a) (w 0x10cc00180cb0102 0x1fc00e84890c86 0x1f7c38a873b0096 0x1edc48e87d512a6))) (q (q (w 0x20633e873d0fa6 0x1b4a0cac27305b1 0x6543ba82510e2e 0x1b1c33e85b100ba) (w 0x12c35c87010d7e 0x17412a81dc832b 0xaf40cf81510312 0x1b4c3ba812f03e6)) (q (w 0x19f40ca81b10552 0x1c0400386eb0d8e 0xd0c1ea804b0d72 0x5341e483b508de) (w 0x1bcc39d86e50d8e 0x13dc27e84fb09fe 0x1124065801d0102 0x247400f81010e4a)))) (q (q (q (w 0x1cf43ef87150fa6 0x10cc244804b00fe 0x644237412f8c86 0x190c219812f020a) (w 0x2474025807f0912 0x13dc27d873d0fa6 0x242a097c01d0102 0x20427e812f1826)) (q (w 0x2ac444c412f803a 0x2b4c369414d9066 0x1d8419b874702a3 0x81423b41958eb2) (w 0x6541b8834303ee 0x8bc23785ab0362 0x1407e80b5142a 0x190c219814d025e))) (q (q (w 0x13d4025807f0912 0x1f4c48e87df0e76 0x13ec27f867d0e7a 0x7404084f709fa) (w 0x183c11b82ae800b 0x6dc095856f0ba6 0xab411a80a6825f 0x62409784670146)) (q (w 0xf341a183d500ba 0x13fc36f86f3076a 0x20427b84fd09f6 0xa1c3e386e5003a) (w 0x16c421981010db6 0x1edc23c86b90e02 0x285424487d3123a 0x1fc02586430e76))))) (q (q (q (q (w 0x1f7c38a801f036e 0x2114095405d8e7a 0x11e402e83ad0b52 0x190c00281b7142a) (w 0x1c5439d804b0912 0x1f4c3db891d0fbe 0x1d7c06d40058e7a 0x14dc225405d942a)) (q (w 0x254c2448433000a 0x74040873d0faa 0x254c244843300b2 0x74040873d0faa) (w 0x16613988d6800b 0x6c405a8151045d 0x1d1c00f82870d8e 0x225c2e489128103))) (q (q (w 0x13f4002807f0d6a 0xe42d840a3803a 0x296405f846f007e 0xd9c12940398086) (w 0x10cc082800108de 0x1fc00e84890c86 0x1f7c38a873b0096 0x1f4c48e87d512a6)) (q (w 0x10e39e87dd0ed2 0x3dc15489eb0b61 0x1cf43ef871500fe 0x1a1c109820e814f) (w 0x16c40d8871d05c2 0x9cc053846f0b66 0xed4380849f0da6 0x1b1c35c86c50792)))) (q (q (q (w 0x1f543f5801d0086 0x1f7c38a87d3123a 0x1224025807f0e7a 0x8b2053c6430866) (w 0x24c237886101ee 0x10cc06780a707de 0x12c03f84890c86 0x1f7c38a80cb003a)) (q (w 0x1f743b487d3123a 0x24e00f84490e7a 0x7cc15c85b90d0d 0x7d43a387c1061e) (w 0x265c24f86d30792 0x285411781b10d5e 0xfbc02186e5016a 0x10cc04987fd08de))) (q (q (w 0x1fc00e84890c86 0x1f7c39d80a30096 0x1f4c48e87d50fd6 0x10e00f84490e7a) (w 0x1a1c4db82d3040d 0xec41d98891140a 0x7402185a70b5a 0x28c065800500fe)) (q (w 0x112439e87d50fd6 0xc9c2f18a128087 0x752049c3190d56 0xed43b786c703ea) (w 0x244c28185070002 0x225c47f88490126 0x190c2198043120e 0x13d4025807f0912)))))) (q (q (q (q (q (w 0x1c5439d8005003a 0x1da43e9891d0fbe 0x10e00f873d0fba 0xcdc3ae80390101) (w 0x1e643cd879f0e06 0x7e00f891d0a1a 0x474040c1090f5d 0x225c4668b3f16ca)) (q (w 0x7c34b86af011e 0x10c1d483ab0686 0x1224321843308c6 0x14025807f003a) (w 0x1cec3e980a30196 0x7e39e87df0e2a 0x81c19582430615 0xbc419340438d56))) (q (q (w 0x1df2047c043105a 0x16ac343826b0c76 0x1f4c2d385ad1122 0x23a053c7d50fd6) (w 0x33c047c22f0606 0x1cec27a804b0322 0x1414284850b0fbe 0x112400e80fb014e)) (q (w 0x7c081846f0196 0x1cf43e9891d0912 0x1fc05184330c86 0x28540d78018816b) (w 0x11bc0538191016a 0x142c284850501f6 0x10cc224801f0206 0x1fc00e84890c86)))) (q (q (q (w 0x1cec05180cb0096 0x1cf43e9891d0fbe 0x21240498912803f 0x265c263889711fe) (w 0x24e24c84f50096 0x3540d9818d0071 0xef4384875b019e 0x1fc32183b50ede)) (q (w 0x24743ef87150096 0x12643ee87690fa6 0x1cf43ea89530896 0xe600e84890866) (w 0x88c04482630dc5 0x58414e8133005a 0x20ac44b8acb0ed6 0x212401c83cb0992))) (q (q (w 0x1fc00e80930d5e 0x12dc05180cb000a 0x1f544a9801f0896 0xe624484330e7a) (w 0x93c0d7853f0031 0x132c3fe87cf0ebe 0x1f7c38a804b00fe 0x141c3ea89530896)) (q (w 0xfbc23780f7003e 0x2474244801d0072 0x10cc321873d0fa6 0x22410a88968113) (w 0x1fc01c83a90a0e 0x126405180050096 0x1f544a9801f0896 0x7424484330e7a))))) (q (q (q (q (w 0x226065808e8073 0xe5a047c6690419 0x24e00b87cf0822 0x24c06d80890031) (w 0x6c445d808f0e3a 0x1ddc02e81af036a 0x221437086e703ea 0x11bc26584c706d6)) (q (w 0x40c285850901f6 0x12c03f86430072 0x1c5439d80a309ea 0x1da43e9891d0fbe) (w 0x7c22584990fba 0x10cc39e87d512a6 0x209201cc01d0912 0x9ac31d84cb0d26))) (q (q (w 0xe444885ab120e 0x1f4c4a9801f0896 0x190c219873d0faa 0x16002807f0912) (w 0x7e0cb824f03ad 0x16c201cc49b0085 0x1d7c35c870117a2 0x190c0db8a1508f2)) (q (w 0x32c025807f0912 0x1f7c38a873b000a 0x1cf43e987b7123a 0x39c2e4882c800b) (w 0xfbc23780f7023a 0x24740258643132e 0x131c00e849d0fa6 0x10cc244844d0d6a)))) (q (q (q (w 0x1cf43ea8953150e 0x1a0c4214043800a 0x13d4021890b104a 0x1f544a98a87003a) (w 0x8ba021c0050e7a 0x17613a866f02da 0x41e988451175 0x7424486430866)) (q (w 0x1f7c38a804b00fe 0x1f743b487d3123a 0x39c01c40018e7a 0x174000890b104a) (w 0x10c081850908de 0x1cec3ee84f50c86 0x113c3e9891d0fbe 0x131c543801d093a))) (q (q (w 0x1cf43ea8953089a 0x600284330912 0x7c2021c00d0f99 0x254c22684b70002) (w 0x10cc35a873d0faa 0x7427a807f0912 0x2e40014001800a 0x7424484330002)) (q (w 0x1a4a000c00500fe 0x1abc000405d8c76 0x1400084fd0006 0x113a000c07f003a) (w 0x4c3d740038366 0x4c00887b4800b 0xc2c193401d801a 0x226178895e80ff))))))) (q (q (q (q (q (q (w 0xe42047c26d1099 0x2e52049c3ef07da 0x292419040a3811e 0x1f5409d40a784ce) (w 0x254c4f840b592a6 0x10cc39e87d50072 0xbbc14940398912 0x2fe195832d0173)) (q (w 0x97c1858293064d 0xa4a05fc0bf04ae 0x33e195832d05ea 0x16944e640d584ce) (w 0x18ec5b440db80e2 0x10a07dc1a50b3a 0xa4a080c0130022 0x4be193832d04be))) (q (q (w 0x21ba01cc4f50071 0x13fc21488751726 0x12c27a86831062 0xe443480d71026) (w 0x254c48e844d0896 0x220439e87d50fa6 0x424486430866 0x3ee1a080fa8073)) (q (w 0x7a443680610399 0xa4c0d185bf03de 0xcac18b82670b3a 0x53601c813b84ce) (w 0x16740d185bf0aad 0x694512830a82a3 0x63639d892c82db 0x2bd442581918fbe)))) (q (q (q (w 0x226406b882d05fe 0xcac196830302da 0x53424482670b3a 0x15c14c40398072) (w 0x5440f785ff0682 0x10cc01c87d8829b 0x7ba01cc4890c86 0x1e720cac35d00d2)) (q (w 0xcaa0cfc00d0026 0xbdc17482930d42 0x4fc44041b3825e 0xb2c35041d58002) (w 0x13944d6832702be 0xb0406b882d05f2 0x18ba0afc8f70196 0x2fc40bf41f1863a))) (q (q (w 0x28a04dc10d0136 0x12051c4890866 0x2062002c00d0022 0xd9c23741f380e2) (w 0x81618e865a83ef 0x7da103c5cb0d55 0x14dc01c41f7820a 0x1dac178867e841b)) (q (w 0x3943e2420f81ce 0x35443a421381ba 0x130426588210002 0x4b433742158072) (w 0x113c01086bf045e 0x23c13680a3051a 0x1f7424486430866 0x254c3ef86d10e76))))) (q (q (q (q (w 0x20aa096c6ed0faa 0x2e5422742238366 0x265c28683d10f3e 0x4b43c9422d8932) (w 0x126411683c30f2e 0x254c2198489011e 0x6cc47a412d8faa 0x410a820d10ea)) (q (w 0x676380819c842b 0xe5c1c8803b0459 0x1da43ea89530126 0x12dc2a140938fba) (w 0x85427a8039045b 0x1ae416e819c842b 0x11241a28bfb12c6 0x2bd43ef86d10126))) (q (q (w 0x1264025899707da 0x35440d4093898e 0x1a14051828a833b 0x9b424c8509076a) (w 0x2bd43ef86d10096 0x233a11ac4c70912 0x3f4049823797ae 0x24741f7846f01ee)) (q (w 0x23c11a87d3132e 0x10cc107889915ea 0x126425b84890c86 0x130426380011102) (w 0x22f401c84cb105a 0x7544894093842a 0xc9a0eac2150126 0x24b4181815f1432)))) (q (q (q (w 0xb4c188420f84da 0x212c09680d70516 0x1f7c39d86d1041e 0x75444c8af504da) (w 0x22f40498913041a 0x122401c82151102 0x186c52040398002 0x4b620086a48127)) (q (w 0x14ba0eac9ef0899 0x83639889e5080a 0x271440982f9149d 0x21fc33982a710d2) (w 0x10cc22680cb0d6a 0x17ac194420f8912 0x21fc40982f91782 0x83c25b84c10986))) (q (q (w 0x40c4a988310632 0x439e889d0faa 0x2f2c552420f8072 0xe444e81b30d6a) (w 0x4400a420f841e 0x1fa10ac00d0026 0x20c428f8319040a 0x21a444e80f70206)) (q (w 0xe409d800110ea 0xf4c001407f841e 0x12f4244843306c2 0x8d601087508007) (w 0xfaa121c0f71139 0x113c23480210976 0x258c1458a93089a 0x254c48e88f50196)))))) (q (q (q (q (q (w 0x1f4c0d9811d0da2 0x9b457a87df0faa 0x122432184330486 0x90e0008875114e) (w 0x8d622782350519 0x1fc10780390485 0x5842718010841f 0x824131821d013a)) (q (w 0xb9c09981350652 0x8140be86ab0812 0x204c28f83191306 0x199c3b8421d9062) (w 0x112c1e98243985a 0x2f3c0ce836106d6 0x40c48e8469043a 0x1f543e986bf01ee))) (q (q (w 0x9b457a808f113a 0x424486430866 0x344065804b0072 0x83c03f80d701b2) (w 0x88a05ac643016a 0x3dc081821d01aa 0x32c06b80b5113a 0x83c03f80390002)) (q (w 0x841088bfe816b 0x254c4b1828b089e 0x1f7c3ea80fd0da2 0x2bd4047889d033b) (w 0x122421980b504da 0x12c03f80390002 0xf4c1b5844a80ff 0x2d6244843306c2)))) (q (q (q (w 0x16542ea82610bed 0x67e008819e841f 0x132c06580fb0895 0x2244a9882d150e) (w 0x190c219891b0f0e 0x244c00088810912 0x40c053884a8113 0xe444c813f0112)) (q (w 0x22603f80011102 0x113411a82a508d1 0x1f4c3688953123a 0x23c07e87df0faa) (w 0x474065826d15ea 0x23dc35a889d01ee 0xe424486430866 0x29e044807f117a))) (q (q (w 0x36435f82430169 0x3f4047826d117a 0x247423487d512a6 0x190c2448af50fa6) (w 0x227407b82370866 0x444080390112 0x12ec1e940b580fe 0x11a405a844f089a)) (q (w 0x1f543e98953123a 0x190c2198af501fa 0x3dc11b88bd0912 0x44408039113a) (w 0x23c0ce40b580fe 0x244c0af826d15ea 0x29c29a889d016a 0xe424484330112))))) (q (q (q (q (w 0x1fc45e80011102 0x42428588308073 0x2d9407b879d113a 0x21a4065811d167e) (w 0x18c5ac407f8002 0x39c08c869300d6 0x21fc40980f70c6e 0x13f435a84c3113a)) (q (w 0x254c2198489089a 0x226000873d0faa 0x10cc244822d0899 0x29e39e87d512a6) (w 0x13d444e80f71675 0x22443a8b3f014e 0x1fe000886900fe 0x28541178233037d))) (q (q (w 0x32c1538b468113 0x222053c0390002 0x7dc36380fd1372 0x140c38c83b50e16) (w 0x39c153408990d6 0x12ec409887f016b 0x10407e83d30006 0xd14044889d08d2)) (q (w 0x29c227844d07a2 0x247403f886f1846 0x1f543e9873b12a6 0x21ac434873d0fbe) (w 0x424486430866 0x1abc01c407f8072 0x167c35081ee8113 0xb8a053c1a517d6)))) (q (q (q (w 0x3ee193832d04be 0xbdc17486a10641 0x6940f3415f81f6 0x1a442a87ae833b) (w 0xcac122819d00c2 0xbcc1728a130d42 0x22603f808912be 0x6760e0806103cd)) (q (w 0x17da0dfc59d03d9 0xd1c12589390b3a 0x225c133832d0656 0xe403f80890d5e) (w 0x113c00b839280ff 0xd1461b4017868a 0x1f544a980168113 0x12ca00bc7dd0ed2))) (q (q (w 0x99c17f41c18792 0x16ec319818a83ef 0x179a0c5c6590b3a 0x1b1c0e04211882a) (w 0xed210ec3450112 0x5c1c886c7079e 0x5e3ee87690112 0xa341e8802110c1)) (q (w 0x258443a4021889e 0x27bc010422390de 0x1b44025808f002e 0x10cc283850312a6) (w 0x119c07b822f0faa 0x9b401c869d0562 0x2bd43ef873b0c86 0x3dc0ea807f0912))))))))) (q (q (q (q (q (q (q (q (w 0x9b4321869d0562 0x1cec3ea89530866 0x1fc2448af50fbe 0x7041de40178072) (w 0x2e9402b8397079e 0x9b432180a30892 0x3dc35787dd0ed2 0x254c00183651846)) (q (w 0x1f4c48e89c70faa 0x227407e8433011e 0x2bd4359804b002e 0xe03f80390912) (w 0x113a010c5b50651 0x308c1b2821d0006 0x10cc047826d0c86 0xe43ea89530096))) (q (q (w 0x2bd43e9891d138e 0x5c44e80fd0912 0xb4c4af400380fe 0x88c13689ef0516) (w 0x1b4400084b70006 0x2bd401c86b30fbe 0x5c44e80f70912 0x227407b81d500fe)) (q (w 0x2bd43ea8953002e 0x241a001c4890866 0xc43c86af027e 0x5e00188910002) (w 0x224400080bf10f1 0x600180171216 0x9b457a85ab0fa5 0x122400084330c86)))) (q (q (q (w 0xd3c1d040018006 0x68c3b34003883a 0x42408688b6802f 0x144427187e48073) (w 0x13fc48d407f8a36 0x10b42a4408f8206 0x2fe28e87e48147 0x1f920e0c5df0bf5)) (q (w 0x1843d841d58a4a 0x1a403087ae843b 0x39c175829c8447 0x15540198c16845b) (w 0x88419640338ab2 0x138c009422f8642 0x4d43f2423389a6 0x257c2ce816c846f))) (q (q (w 0x7cc21382c482db 0x2c5d741f381b6 0x16f41a685568017 0x144428d87e48487) (w 0x75629681d484a3 0xca129c4a509dd 0x225212acb7b14be 0x5b6000816d01e6)) (q (w 0x9ce26884e10201 0x1ec2040c10d0101 0x532086c10d0212 0x20a411484cb0b3a) (w 0xcb40fb8321045e 0x105c624414d84ce 0x16540e186ff0bfa 0xadc351856711fa))))) (q (q (q (q (w 0x1b2439d87710fea 0x92c48d878d0f0e 0xc7c136810303fa 0x19940a688470a16) (w 0x10cc23189851222 0xcb4163838b0002 0x536133832b0606 0x132c107893111f9)) (q (w 0x20a4114810301ae 0x25f406a8293108e 0x4196832b029a 0x2dd4414414d84ce) (w 0xc5c59882e70206 0x211c27f832d0656 0x1304358891112fa 0x4231814d11e6))) (q (q (w 0x7cc479414d84ce 0x2eec15b41f79196 0x40c48d878d0e76 0x211c27f8b3104da) (w 0x7dc358891112fa 0x232c03889ab035e 0x42318267029a 0x536000890f02da)) (q (w 0x1f92107c41f0bfd 0x121c0fb422f8a22 0x3cc000814d090a 0x536173882a81e7) (w 0x7de4c689530469 0x5f211ac7891235 0x13843f24237846e 0xff43f2427589a2)))) (q (q (q (w 0x27cc2a1854709a2 0x211a13ec8f31196 0xa1e0af81b3141e 0x150c59b84d10fc9) (w 0x232a14cc8cb13e6 0x20a2152c8f313e6 0x144c3f242a99792 0x40c42342b7966e)) (q (w 0x254c4e282a88573 0x10cc4c2891b0f0e 0xa6614c88f28553 0xada15ec0d71051) (w 0x23cc4658299054a 0xbe412b821e8533 0xd040c542b7935a 0xadc41480d7089e))) (q (q (w 0x254c0b686330866 0x211c081891b0f0e 0xa1c0d9898502be 0x2e2215bc00101e6) (w 0xadc25b84e5057a 0x6cc42389110206 0x5b4479828702be 0xaa215bc00101e6)) (q (w 0x13f4154c8470206 0x35417c891101f6 0x211c27f8b7281ab 0x20a406b84c302be) (w 0x118c15b8b3101aa 0x35600080f302da 0x20b2079c6c70791 0xb8c193416d81ae)))))) (q (q (q (q (q (w 0x1e0425f844c856f 0xa2c5d3872f108a 0x19aa15ec26d0866 0x93c0eb82c18336) (w 0xc1c15e82d3064a 0x1e1c06189bf0606 0x4140fb87350e1e 0x9b4324843301fa)) (q (w 0x273c23641f7836e 0x1edc3408468857b 0xb2e324891f123a 0x1dec39d80590581) (w 0x1e044e240598f06 0x66c079805885b3 0x1e0c368828b051a 0x103c539405984da))) (q (q (w 0xb860ae829281e7 0x299a175c5ed07e9 0x19cc1a3830f8526 0x12dc10f431d85ee) (w 0x2261988088866f 0x8d6285830d0469 0x15aa1b0c6d10521 0x175c2be436b8c9a)) (q (w 0xe462e1829286e3 0x251a1cbc2210359 0x17f21d5cc110722 0x2c2c2da83ad8bae) (w 0x4e433a86770fca 0x154c2aa834d17da 0x16342a786330b76 0xf9425287e48273)))) (q (q (q (w 0x178c1a38947127a 0xa4c39889e50b46 0x8d21d8c63302ba 0xbdc43142358206) (w 0x155401a8bed06ba 0x18cc2dd858b0aa6 0x9fc09c43b38a9e 0x447e88cb01aa)) (q (w 0x1d5c10443b58e56 0xc9c196823f05fa 0x30621e1c2f3077b 0x16ec3198553069a) (w 0xed444a82f3016a 0x153c22388cb0b1a 0x14d4000872b11fa 0xed613f83b2816b))) (q (q (w 0x22521e4c4470716 0x2d41e483cf8786 0x1cac00088fd01aa 0xf261368234816b) (w 0x32c11f83371421 0xbcc21782a7064e 0x142c08183c9112a 0x24443198299108e)) (q (w 0xed219bc3b1130a 0xed61c580d5088e 0x12dc28581031711 0x8fc15b821f108e) (w 0xa9c19382fd0196 0xed444a82f3085e 0xec448880b5066e 0x1cac00088fd0c66))))) (q (q (q (q (w 0x154c11d8558816b 0x4e40af82a8843f 0x1cac465827f11fa 0x87a09cc4fd0d2e) (w 0x19241e4421f8c66 0xaa614c88470477 0x17da09cc72b0272 0x198c2ea8c110722)) (q (w 0x4e419bc91105fb 0x1cac47e80b50b02 0xe461c583b28273 0x35c5128b530f19) (w 0x20a416983471236 0x211c4d6832d0206 0xe440af828704ce 0x111c13f858104da))) (q (q (w 0x4e419b86490e56 0x1cac47e80b50b02 0xd540d585588273 0x1cac09c83ce850f) (w 0x6ac431835c8273 0xe4632183c8866f 0xd3437d84150bfd 0x15542a986750b6a)) (q (w 0xed62c0899c8763 0xcb41e7c7570b69 0x16d42ec83b487a3 0xf441dac2e9068e) (w 0x17644ce43d3816a 0x1a840f643eb868e 0x1d5c30e83b087db 0xec62dd8633149e)))) (q (q (q (w 0x16d45c886b311d9 0x16042dd83b105d2 0x4e405a83d3118e 0x16041d883b287a7) (w 0xfae2da83ea87df 0xfba204c5e313c9 0x178c2bc43b5876a 0x7b4038854f119e)) (q (w 0xba41a386a10e0e 0x111c1da895f05ee 0x25da1dac27f0b02 0x293c17483470b6a) (w 0x240433985810b76 0x2d41e983b507df 0x154c19b8886876b 0x153c2dd83b10aaa))) (q (q (w 0x2d42c084470c66 0xba41f543d3876a 0xf4e05a858107a6 0x223c17985810761) (w 0xed405a83d3118e 0xbf41d888ce876b 0xbcc19b42fd8b02 0x16ec1d985550aa6)) (q (w 0x160442e86330a9e 0x111c1c5895f066f 0x17dc125832a87a7 0x99c1a383eb8b76) (w 0xed41c5833707a6 0x4e405a8581088e 0x166c1d888ca816b 0x9f435541399196))))))) (q (q (q (q (q (q (w 0x40c15e84f509fe 0x4e6395813884fb 0x16044af83b110dd 0x4e400085850002) (w 0x7dc5084139816a 0x12c15484fd0986 0x35443e80d70c9a 0xb6414c41f79206)) (q (w 0x9f414588470e5e 0x193421981b704da 0x7dc488829301ae 0xb4c05a80d510fa) (w 0x225417c882905ee 0x7de395813905e6 0x7dc2c085b507d5 0x7de09c834705d2))) (q (q (w 0x9f61f682470bed 0x302c43a42a98b76 0x1c415442d990de 0xaa41c888388553) (w 0x16d435982d902be 0xba41a380010b02 0x7dc00085850272 0x25e444042d9816a)) (q (w 0xaa40d988ce866f 0x16142c085b5066e 0xb6417483470002 0xaa605a81f70272) (w 0x1c41a386a104f9 0xaa444388691272 0x4e417982e90cfa 0x7dc00085850b02)))) (q (q (q (w 0xf244234139816a 0x142c54241f78622 0x9f618182e3108e 0x24420fbc64d03ed) (w 0x1cac05a81f71142 0x7dc1de889483ef 0x9f450f41f78e56 0x76c394828a84fb)) (q (w 0x28040db826d00b6 0x2444170832b049e 0x225406b858704fa 0x1a842c083ea83b7) (w 0x20a40ed887d01aa 0xba417c82f3068e 0x2d40fb82d305ee 0x20edc72b0272))) (q (q (w 0x4e40ed81f78b06 0xa4c20440b5816a 0xec209cc34705ee 0x109c3b241db8b36) (w 0x86171802084fb 0x4c00680110f51 0xb660ed88ce8553 0xcde2fb85d9068d)) (q (w 0xdc212ac1a504a9 0x10541d6437186ee 0x17542eb8ab68723 0x16442c988ca875b) (w 0xed62eb85728763 0xef6123823d0bed 0x183c138826f1489 0x9c62c58b7c84df))))) (q (q (q (q (w 0xf26292852d0551 0xf4e346861d0ae9 0x2a7a1f5c9c308d9 0x8bc2a143ed8c9a) (w 0x10260cc8288845f 0x278a017c02f07c5 0x166c12143e38a42 0xdc62c983708487)) (q (w 0xa1a208c6511429 0x164c1da42878c76 0x10a619a88be876b 0xe72198c33110c1) (w 0x193c061439d8b0a 0xcce19985b28187 0x1c4a095c64f0255 0x3c04d442f8c9a))) (q (q (w 0x8d632882348137 0x8c212ac63b04a9 0x193410041bb8376 0x8c632882bc8403) (w 0x92048c1830121 0x192c02c40258ca2 0xee01d833280b3 0x6ea04dc3c10135)) (q (w 0x177c2fe41bb8c9e 0xd742ab42bd882a 0x96612c85f48667 0x4aa224c98d1431) (w 0x2312225c2ad1622 0x119e242848712b2 0x255205fc513017d 0x176417644778b36)))) (q (q (q (w 0xd7421088630bea 0x153c13885530356 0x6ae2dd86370b16 0x5f21aecb110add) (w 0x8f40e34135826a 0x1f442c983710722 0x126616981da88f3 0x2444465830d115a)) (q (w 0x121c2428299108e 0x76a14cc72b016a 0xa6444a849f85e6 0x1cac05a84871196) (w 0x8be0fc822e8533 0x8bc13a851b1669 0x8be47988cb054a 0x2d424384850532))) (q (q (w 0x119c05a42998e56 0x23cc24280b4854b 0xfac5b142a5854a 0xfae328850b0206) (w 0x119e0db85870f15 0x2d4243882f1195 0xa6444a80d71052 0x32c153872b054a)) (q (w 0x4c02142998532 0x10e28d8511078e 0xa9643a858511d9 0xf1e44085851201) (w 0x12ce26885130a85 0x2d2258c4130961 0x15d205ac2990912 0x12ee2a782710442)))))) (q (q (q (q (q (w 0x18dc1768aaf0411 0x70c62486fe897f 0xcfa0e1c2030bb2 0x80e0088013001a) (w 0x1a32263c0610671 0x139c0cf44f78cea 0x97419444fb89aa 0x13442708be88a07)) (q (w 0x153c2c689b08a0b 0x135427387e48a0f 0x143611f82088a13 0x1c72297c3e108ad) (w 0xce229bc2d505b6 0xd6c1ab80110026 0x960cc80248a7f 0x4022aac04b04da))) (q (q (w 0x1cca2b3c4d509ce 0x3b43e2456b8872 0x41455a457381c2 0xcf419c8b0c8b23) (w 0x1084008800d0026 0x13742a481f90eda 0x19dc2e180208b4f 0x1b12010c69108e2)) (q (w 0x33629b80cd01a6 0x17d2138c63304e1 0x2c2c2cd85db0b76 0x14de49284d50a12) (w 0xcac1968245068d 0xaf615e85088b53 0x1c42d285a903d9 0xf4a2d5c87d04ce)))) (q (q (q (w 0xaf42dd81db05ee 0xba42da83470c6a 0x73c15ec59b03b6 0x122c465827f0b56) (w 0x29fa2d6c72b091a 0x16ec1a8859b115e 0x127c46545b38c6a 0x16b4245848d112a)) (q (w 0x10f422b449f9412 0x24ba2d6c63509aa 0x14b40ea85090b8e 0x16e63eb8af48a5b) (w 0x171e0958c15085d 0x232a2e9c1b7109d 0x6cc43e86cd0a6e 0x211c27f88fd0206))) (q (q (w 0x14b405e85088a6f 0x127c29b8319124a 0x4e609c83aa8a5b 0x17ea1d5c6350a5a) (w 0x158c57a452d87f6 0x247442787d508d6 0x195a29bc727131a 0x158e2c281b71512)) (q (w 0x19cc2f1c2d3149d 0xd942d9886e8bd7 0x2474427846b036e 0x40c32186570fa6) (w 0x17b42d9885c8bdb 0x6cc2f589490196 0x17ae27f81030a6e 0x20e42ee8c03085d))))) (q (q (q (q (w 0x32c52785b3068e 0x30c18185e31292 0x1f7c3e9873b0da2 0x20c42c281b70cae) (w 0x190c33985eb0366 0xa2406980248bd7 0x6c418285e31292 0x2474427892d0ad6)) (q (w 0x1f7c3e9873b0da2 0x6cc43b83ef0cae 0x23e4555884109fe 0x190c33986970bd6) (w 0x204a012c04b04da 0x13fc08181b30ac6 0x190c0128823101e 0x25c4355402594d2))) (q (q (w 0x13ec1f7c525127a 0x31c5918635033e 0x16cc1e444fb8632 0xd1c4a482050196) (w 0x1b4459188a105a6 0x1f7c39d82b301ee 0x6dc32185850cae 0xd942e3420584da)) (q (w 0x195c3e987b7040a 0xc643218585036e 0x7426a83ee840b 0x18d40af84fb040a) (w 0x9418c80c71646 0x8160658948804b 0x12dc3458b810a75 0xfbe1ff83848793)))) (q (q (q (w 0x18d41d581390049 0xd943c24025893e 0x16ac2ef88cb0792 0x4e647e84fd0a12) (w 0x11b42188abb1159 0x40c49687390d92 0xffe2da832a8757 0xaf446544fb85d2)) (q (w 0x40c13f887d0d9a 0x6fc07084c68ac7 0x131e22b8b9d08b6 0x131c2d5c61f0cb1) (w 0xd1c27d82450272 0x6140e781030c6a 0x158c13389ad1052 0x9448884fd11fa))) (q (q (w 0x158c4af8847093e 0x244427e849f108e 0x51209cc02511fa 0x2640bf8179095e) (w 0x2e7422d80e10672 0xb8c1ff409988ae 0x8020bcc2f705d2 0x1b2415e88cb0b0e)) (q (w 0x30c39b87390f76 0x6dc1e783290606 0x4e40bc815f10fa 0x9448884fd04fe) (w 0x13ac4b4413991fa 0x1ce43d383c882ff 0x18d4186892d0756 0x211c0c282d309fa)))))))) (q (q (q (q (q (w 0xbe44148911130a 0xd1c2ec82e90b6a 0x16ec2c584ba8403 0x18d4100815f057b) (w 0xeae4af820184fe 0x1af40fd80d30b5d 0x1a8c11c85d10f86 0x11b41f9803d0c12)) (q (w 0x1b243fb817508d6 0x494093898d0dee 0x5c439a87390e76 0x9b41868103125a) (w 0x20a40c283ab10fa 0x22d44c2884702fe 0x157c48884fd1206 0x13ac010403d8402))) (q (q (w 0x26c61d41258c6a 0x17ec30e83fb07f2 0xb8c18a85c30d1e 0x26e1e785d70652) (w 0x4940af80210a12 0x18d409c8201007a 0x16e2010c025093e 0xf242fb87a50b02)) (q (w 0x139c3458ab70bbe 0x2c19e403d89aa 0xf422d8459087e 0xa240658197033a) (w 0x9b408185370516 0x212c2318abf0c6a 0xd1c416818505a6 0x2e133884b05f2)))) (q (q (q (w 0x257a01ec19115e9 0x40c2e9400b8016 0xf242ef8ab68273 0x2aea0b8c4d509ce) (w 0x24a4236828b0862 0x195c09c87d282eb 0x24040058881078e 0x212c2318abf093e)) (q (w 0x16544ce400b8d66 0x16d42ec82bd02ff 0x9fc31a82e9068e 0xeb44ed41918016) (w 0x12dc26a84e70a76 0x7ee2c482fc833b 0x127c359858b0339 0x614416419d879e))) (q (q (w 0x1e9c4b484eb033a 0x22040fd86570fba 0x212c005819112be 0x1acc24f8463157e) (w 0x3dc2d580988017 0xb4c24f863502ea 0xbdc17182f905d2 0x1f7c36883470016)) (q (w 0x17ea04cc7d3123a 0x6242ef880d0836 0x139c3458171156e 0xd1c24f809909aa) (w 0xba42da82f9105a 0x2663ee87a70d66 0x203446783650889 0x177c2fd841b082a))))) (q (q (q (q (w 0x1354273868b156e 0x252406589bc82e3 0x1da404c853902e2 0x195c3ef87dd0da2) (w 0x57c4408901078e 0x16d4169849f0016 0x266359834705d2 0x2620b8c6d11375)) (q (w 0x57c13f8635057a 0xf3c19440998016 0x1f7c39d80c30606 0x220448083c70cae) (w 0x139c04d8ab682eb 0x4940ba896909aa 0x1acc005815f0132 0x261424f86350042))) (q (q (w 0xd94437400b804a 0x2474081846b0272 0x960db842e8043 0x2660818a3f15e9) (w 0x24f426a82930419 0x14d418e89470b86 0xb6204dc63508c6 0x2202092c1030d9a)) (q (w 0x49617981250546 0x17dc60685d90411 0x153c2c583cf0eae 0x14d409289010b76) (w 0x2afc425889905e6 0x2c24f84630136 0x24745fa409b8d66 0x195c3ef87d30e76)))) (q (q (w 0x14940f841258c86 0xbdc17481010412 0x228418c80c705e6 0x302432b41399646) (w 0x6a422a855a82bf 0x1874310832505c6 0x16ec4b48a4f079e 0x4e444c82f30c6a)) (w 0x26e04d86b30016 0x4e60fe81ff063d 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,8301958181607116439685),(2,1135026966690889852),(3,1805979735667294212),(5,9335169511109119631413),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1139538264241578153),(12,810739200848347188),(14,1035947774888738918),(15,10921269719486788083750),(16,1022598924939274769736393220127),(17,126033025614159698469126149),(18,1022569908321500267456127115305),(19,140204712640701),(23,108313439338637),(25,73753035303672658330419349),(28,1116980128896811128),(29,342312608973602825),(30,36573843362474464247193631),(33,9408852910117267865652),(35,118211795378312),(37,67),(42,990890882524741684),(44,464166252124781132244031106019451172175878),(46,12148162717),(63,77078171598925696362324088),(64,1134994527406293116),(65,7674768869354344947848),(67,134156258173124),(68,262470492295739760873408970758),(70,389300641935207681905832873525591345864708),(71,103367511445549738097287199),(72,389300641935232441916208542080267184160785),(73,75566903486297736943493277),(74,17114652870),(76,36573843389496613445091359),(77,9335169511110730326103),(81,15101296785),(83,110513066680456),(84,860283745827127432),(90,16979255381),(92,140200551882933),(93,119989023840511190087385094),(94,140202632405182),(95,9150598493085333971064),(96,13490110599),(97,1396172513494868009),(99,140201625632927),(102,262463237855265752723526688774),(103,17114202269),(106,9150346226077474152533),(109,123708548612265),(113,9002970490152766840979),(121,812120101421584147895967621137),(125,12617851039),(128,981897982156111924),(134,1144001726661034110),(146,36573843389496613445025814),(149,13208364209916567142441),(150,1148555358832812231),(151,17114300585),(152,17114652838),(154,8191340761509711290518),(156,139650795937950),(157,2089129),(158,14295728309),(159,16980025513),(160,140202833797321),(165,140204511649982),(166,1135011021624147996),(168,13154754729),(171,122060489285767),(172,8560329692229227577479),(174,17114833069),(175,299617156877492785294344503318),(180,703177749932507118923143110676),(182,9371648620261259255829),(184,238048294379556),(188,16980091039),(191,1139541563112030377),(197,139102986469545),(198,1950106471568416799),(199,16980385997),(201,15101313169),(202,574468258824028433212132106404),(207,981897982156013608),(213,9335092956520242544821),(217,17114833065),(220,2150190453584585897409895756611588),(221,13209264929842041069615),(223,96768366002312),(224,1062963875161702575),(225,574474001590633507421867573417),(234,9408956492908697215096),(237,16980189372),(239,13872496543861586862121),(240,1368199),(249,15101141161),(250,26643054691),(251,544992185599828041),(252,15101296847),(257,124809201172684),(258,169334790389813),(259,140202632265839),(260,12483674284),(263,1062977069167222960),(264,9372022476213258363054),(265,1008892638194090080),(266,981897982155915292),(270,9371707178055021658238),(271,76473118397796776538341508),(273,1135000024628928636),(278,99517480599709),(279,9408979024645091754056),(280,28413003779759009400406038),(281,1013431426018943123),(282,4685869359323895185439),(283,5030587289350263811487800436637816),(285,4685869359323895210015),(289,13758963876),(296,9408956494009484279928),(297,8265145769249046364316),(298,8560244123286015221929),(300,71335183682458898539290820),(305,12483698833),(311,3991994021428548795075370103158827757202644996),(312,139104060498084),(313,9335065932723052249140),(314,9335169517714511872120),(318,139103322054832),(322,1387155418031398917),(323,1044959371854258309),(329,17114325164),(332,139096274690133),(334,103366241058964),(338,8486511172590022500448),(339,16980025492),(340,981897982156275784),(342,170428463366166),(346,1396180759227973654),(347,12617875615),(348,1116979577060253719),(349,17114202284),(350,9335151506612389576872),(352,51510160965148391581751650419803832326),(353,1139538264174731440),(354,123709018398917),(357,68623971405938606959035869893289746473),(359,140202632241307),(360,1022421581635739802),(368,17114833087),(369,12819202207),(371,12685000861),(373,17114669233),(374,139100905971886),(381,3481929),(383,11812462749),(389,12685058222),(391,140204511191212),(392,1540255),(393,105015844151461),(397,1148539962448511135),(398,17114833085),(400,11812569247),(407,80273342496835),(408,2804229396311381688324),(409,71335183601388607151308932),(411,9335115478367945072816),(412,108311694327940),(413,109411205955716),(414,116008275722372),(415,124804368744580),(419,16980091054),(420,1459212463857246212),(421,9003024534998502449353),(430,93998336375069806460190758),(432,1950091627557322772),(437,108202919607636519910301769),(438,12752167057),(439,12027664488512367419398),(440,127007486189734),(441,12027736550504854511622),(448,14295834771),(450,963883583378350214),(451,1035941177416278150),(452,1035945575865442438),(456,1044962121036144816),(459,851279296895164548),(462,10921017483819036778504),(471,17114300561),(472,128108607766600),(473,9335092949372611494056),(474,127008761307337),(476,112709740839044),(478,129757942767783),(479,113809252466820),(481,2072757),(482,120406322233476),(483,9371981909726180876393),(487,16980082865),(488,2072764),(489,626471413061307070341432311976),(497,1148538315932745878),(501,4685869359323693760543),(502,103366958029716727928602697),(503,1004420378071195782),(506,17114710193),(507,17114579116),(511,1556666),(516,11363464594523139973161),(520,170430141087763),(532,32039670540121858879045636),(548,1878104952019501076),(549,272378244514438206082045493270),(556,120960574849172),(559,711654512695975969),(560,1139540462862508180),(562,623995532539951397781544075397),(563,255042247670922662602304987158),(565,12617996333166656798742),(568,139104060407996),(571,1139544861311574212),(572,1040455222873890984),(577,9408852905719624155286),(588,16980189245),(589,140200551817364),(590,12544213862120780636180),(592,117108055801989),(593,129661795582611912733114394),(600,1013430876330598559),(601,139103322202271),(602,127008023060627),(604,98967322140813),(607,1139531664151920812),(614,1013429776952918153),(620,9335169515514481582200),(630,120960709206217),(635,1139544861982818523),(641,12752224431),(642,9335065932723455115348),(643,127007888842916),(644,9335169515514951745656),(646,105015844151468),(662,1071986468653228208),(663,9003078582042522960077),(671,119861063303365),(674,732948758679163657353294839812),(678,9335070436322008604836),(680,954875284611965065),(682,51509734987502575367690101888523583492),(683,129757942939812),(686,421971238626495623837598853285389619216388),(691,9335047913926496256052),(693,12618104422856315822099),(697,1008923424519667808),(698,73753182904654541010337960),(701,8560329705974398263431),(712,11437512798288063307783),(715,76170628670473785577144476),(720,1535760461839351828),(721,140204712779966),(723,16980386005),(724,16979984551),(726,139102919499972),(727,11363433064927097757716),(728,732948758678933967724783665156),(730,1523889),(740,2089141),(742,314470321470415540720478142508),(743,108203214755541698256355366),(755,1144045712428351662),(761,122060220711071),(768,16980287669),(777,11400502217102437531668),(779,124806717800596),(786,14647106643978392584196),(789,122060489285782),(792,2039989),(812,16980590812),(815,69521167673662057521266836),(816,14295302277),(817,17114652849),(822,8043748802220925706372),(824,1040455222471213252),(833,140202632011933),(841,134152566751389),(842,1148536116574019782),(847,9335178535359059845294),(848,12483698857),(859,1013429776953188487),(860,1751936540138848260),(861,102762273731957281458987028),(862,1769950938648330244),(863,1787965337157812228),(864,1121526065158439108),(865,124824616379946375282081811),(866,1823994134176776196),(868,3514711),(869,1751958533056086060),(871,3514653),(872,3547445),(873,15237560108916392214578),(874,118211594215559),(875,1013429776952729733),(878,1387177408666705956),(879,3547409),(880,14352044320389790793794),(887,1866130252360779871084523250941964),(888,139104663568468),(889,3547421),(890,3383583),(891,3514655),(892,3547423),(894,11812585629),(898,3252517),(899,1040433780048076967),(900,3350821),(904,3481897),(906,3547433),(909,1783483730447679532),(910,1819512527466643500),(912,140200350310545),(917,2072825),(920,140204712902846),(925,3547447),(930,16980222109),(932,9298064316948259307644),(941,3252551),(943,10920940888539839766533),(945,124523196739434889154707464),(948,3514697),(950,16980336853),(951,14610298737421724516418),(959,15385134061506068627509),(960,3514709),(967,80273342496875),(979,3514721),(980,900800198816596040),(982,954843394345042004),(983,1134987379439861884),(984,1143994578694602878),(985,963850593599782998),(986,1035908187637710950),(987,3383655),(990,990909028157669508),(994,1008886589873487968),(996,15101313231),(998,810728206269186100),(1000,127008694149255),(1008,117111948648584),(1009,123709353959560),(1010,1117012568181407864),(1011,15101141125),(1012,1139534415078768788),(1013,3416445),(1014,130857454805197),(1016,3383679),(1021,963880279541031001),(1025,1148545462221480112),(1027,123709957972125),(1032,1022571721747150195846537592854),(1035,118211795869897),(1043,1148544912062988454),(1047,139103322054813),(1050,1062977069301235887),(1051,711649014467035166),(1063,15237433991633412866070),(1064,2941237),(1065,963886881912594521),(1066,12148088979),(1067,140203236368585),(1068,123314344747336099095494722),(1070,1035937876733272169),(1073,139101979844796),(1074,995412079304810661),(1075,886458764233279465124794974246),(1078,1148547662855143593),(1097,1148556455256752158),(1101,110510986133639),(1103,114358941221000),(1104,17114833084),(1106,959382732328190084),(1108,123709353959581),(1109,122060220833990),(1110,3210012724991264808980),(1112,1148544911324610729),(1113,17114202287),(1115,1116972980930379896),(1144,10921319225543356612616),(1164,1008923978503233625),(1166,3383639),(1167,3383607),(1169,140203706269907),(1170,17114833116),(1171,1144052852273913953),(1172,12617996333166656643094),(1173,1396180759832076310),(1174,1396163717401845791),(1175,1148557009039884501),(1177,140202162667679),(1178,9408884439714182586569),(1179,1013428127551529110),(1181,138550612820088),(1182,1148557009576755388),(1183,120960574963893),(1184,1148557009576632508),(1185,1148505326489878670),(1186,17114808495),(1187,1148557009576886460),(1188,169328817643540),(1189,64987179143083960426365063),(1190,123709957988497),(1191,1144050653183541345),(1192,1144032512986611838),(1193,3416405),(1195,9003074081740625051817),(1196,2040009),(1198,954868135906754644),(1199,1540265),(1200,15101296841),(1201,169328347742228),(1202,136905640345652),(1203,1116974629257904180),(1204,16980345020),(1205,1143996227424780340),(1207,140203773083820),(1210,968384434159108228),(1214,17114202271),(1215,117108525678728),(1216,3088693),(1218,139654620700759),(1219,138003139313814),(1220,1044947826982305928),(1222,3416373),(1223,954862087519248519),(1224,127556839325829),(1225,217903139613466041255649902612),(1226,127554691563656),(1228,1013428126947205270),(1229,9335052421375286984858),(1231,140201759989950),(1232,1144019321397502110),(1233,14429520007),(1235,1556649),(1238,16979984541),(1239,8560239617486827618436),(1241,1387154318989631508),(1242,140204713033950),(1245,169328817643556),(1248,1396180759832076326),(1250,102762273731957281459183645),(1252,8781695134059420057773),(1253,130857454665901),(1254,1044958822098567304),(1256,299617156656127344561180975112),(1257,130857454403693),(1259,12617900199),(1260,113944653095951862283403284),(1264,26599578134324323012624406),(1267,120960574455941),(1268,118211594543254),(1270,139102651064477),(1273,139103322087625),(1274,1098996520874180756),(1275,130857454641328),(1278,102763306745121808962527252),(1281,102763306749625409193877524),(1284,2040021),(1285,123709756727494),(1288,292182262422707962826025254932),(1289,103915996954748),(1291,1035941177416278159),(1293,99517748904069),(1294,134152566751365),(1297,123709488234655),(1298,127555094257828),(1299,113945095817806883876028424),(1300,15101255887),(1301,123709018448029),(1302,15101173917),(1303,123709958086813),(1304,123709756727453),(1305,13490266278),(1306,2040039),(1307,1228933),(1308,12752117927),(1310,122060220211335),(1313,103366240837765),(1315,1035937873579024425),(1316,1482925),(1317,2150098843603384418182525842767876),(1319,16980590780),(1320,1135023662853726292),(1321,1135017065783959624),(1323,6896633338210444523070281029951570),(1325,117112082825397),(1327,124807187701924),(1328,99139185693987379016704008),(1329,140204511650014),(1330,118211795779765),(1333,130856984846512),(1334,1013430327111630998),(1335,15839396015),(1336,15503769766),(1337,812120101089506725772176728081),(1338,14429888659),(1339,123708548628676),(1341,1139531664621674661),(1343,117112082866324),(1350,1144013269788205108),(1352,1135006070667681844),(1353,102763306749625409194074141),(1354,1135011022027219100),(1355,12544222869320035377220),(1356,130857454854342),(1357,92919873962120),(1358,9002970490149545255045),(1360,140202632265900),(1361,77078171589914098054824056),(1362,1134993975838171159),(1363,1130537662727880868),(1364,1139540462862368932),(1366,7896021713497137275014),(1369,1148536116574019785),(1371,1144034165945630846),(1372,140200350449823),(1374,120960709206197),(1377,11437512777947031134246),(1378,1144052852139696225),(1379,108203214755541699262603271),(1382,1693419987324829779),(1383,9298163434072474353694),(1386,1148545463832150192),(1388,140203236507838),(1389,134702322122836),(1390,1387177408263856148),(1391,990909025943101573),(1393,1148544913740849353),(1396,1040449725718405270),(1399,9298285031262413357086),(1401,623995532539951397781544075412),(1402,206716307046488),(1404,981902380337037398),(1405,9408879931166014644392),(1406,117111478722707),(1407,999917329072046230),(1410,1148544912331448496),(1411,1135006620222169185),(1412,106393183302011025042898976),(1413,1117012568382709880),(1415,139654889152609),(1419,1130537659036631188),(1420,13208337187768711561257),(1421,120960574890165),(1422,1044949476249747589),(1423,11437981243027986300966),(1424,1040453574142902404),(1425,140204712829133),(1426,1098995421161300116),(1427,118209647952019),(1428,11437512807084156174343),(1429,140202431144134),(1431,1148544913740734662),(1432,16644751479),(1433,62871669684270893469147278),(1435,123708951306399),(1436,1035950524204638342),(1439,13490364549),(1440,64080447947945132453707920),(1441,1040455223679312073),(1443,1134999473597915176),(1444,1035941177416278153),(1445,1144037459044016224),(1446,127557309145264),(1447,249),(1448,15975150612950527803412),(1450,15101296721),(1451,950370032092782724),(1453,69521167673658758919274630),(1454,13490184327),(1455,1135030259923492960),(1458,1212551),(1459,1116985074954018856),(1464,1099005867595309229),(1467,103367511432038389325045791),(1471,118211795796118),(1473,103366958029716727928528918),(1474,9408852908469007302810),(1475,1148557009039925461),(1478,1098999269653364937),(1479,1139540463198052540),(1481,15101313225),(1484,11342610565),(1485,3088695),(1486,1098999269653364869),(1487,15101288603),(1488,1148544913002610895),(1489,9002898420463094104198),(1492,140202162692255),(1493,117110136520868),(1494,1044947826982289544),(1497,1148548761964372158),(1498,140202833731774),(1499,140202833797328),(1500,116561924391109),(1501,1441855),(1502,122060220809351),(1503,1067452079008948356),(1505,15101296845),(1506,123709488226505),(1507,11363577188362316300317),(1513,120960574963860),(1514,1116979029250982008),(1519,140202833682591),(1520,1044931881915957383),(1523,9371954918371362455710),(1524,981901280825409620),(1525,12550840489),(1527,9298059812248247607377),(1532,792726454291046533),(1534,1071984268623061157),(1535,19948899517284195091136516),(1536,1008926177124515936),(1543,118211795820692),(1546,140200484135007),(1548,626471413061271037147977580700),(1550,1044931881915957381),(1551,999917328870719511),(1554,127004935766152),(1555,139653412757623),(1557,67103316016415098771914884),(1571,13355778183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c04d86011129 0x19d429f400b8e56 0x196204dc6590316 0x18341ae41758cea) (w 0x2ada0c4c9e10566 0x1db455b418b89ce 0x13742a481f90842 0x267c537419191ee)) (q (w 0xba4600820905c2 0x24944a38b8709aa 0x16ec31a8b2302ba 0x23120c8c00b0322) (w 0x289c32b419d891e 0x2014247836500b6 0x102c20a841b118a 0x139c60085df0bf6))) (q (q (w 0x142c01041f189aa 0x84190883e8043 0x231424786570fa6 0x16ec32483d30b36) (w 0x23b417485b505ee 0xa940f882bd054a 0xaf41a385b511da 0x21d4324863505d2)) (q (w 0x8647983d10b76 0xba41a385b50381 0x6442d380208383 0x144453140218016) (w 0x8630080208323 0x40c285830d0249 0x7ee1a3895e83e3 0x3002063c319018d)))) (q (q (q (w 0x26c100c4d509ce 0x1a8441a82088137 0x16ec30e8677002e 0x20d41a340178b3a) (w 0x5c527820d84ce 0x2c2dd859d0136 0xc5c5d9400b8042 0x2e2d3800a802f)) (q (w 0x861f6860d06d5 0x2a00bc5e5002d 0x5e4188400b9412 0x19cc18e8a4e8137) (w 0x2c35988dd02f3 0x2d3c46c4239816a 0x2d400588d30472 0x141400b83468473))) (q (q (w 0x16ec3198925128e 0x1edc2e782ca8547 0x162432181df0fa6 0x2222165c1b706ca) (w 0x118c42982cb0786 0xa8c46e88711182 0xa8e00580b50472 0x23520d5c1ab0765)) (q (w 0x236411c81ab0546 0xa8e5a780b50016 0x105c28284f717d1 0x167413382c30bfe) (w 0x8e405a86330b76 0x76a005c00b0546 0xd1a013c2e1004e 0x76c13e82a384ba))))) (q (q (q (q (w 0x2e11c800b04fb 0xe420cec48d0339 0x89c59942398b26 0xbcc2ba42c3815a) (w 0x19644b4861d05ee 0x2e6c06142cb8b76 0xbf604b8b3285b3 0x14fc009833f0a99)) (q (w 0x139c26a8011001a 0xd7603783a0862b 0x154a1b5c0fd0c49 0xcf21c8c3db07ae) (w 0x160c46743ab801a 0x3b44d743ad9202 0x876070821c8767 0xf2620a841f0019))) (q (q (w 0x1edc40882ab0ae1 0xbb453d84be8557 0x23cc24588ca85db 0x34009878e87a3) (w 0x175c54c43d38022 0x10be30c847a8837 0xf4e26884e107a5 0x1132222cb1d0671)) (q (w 0x179c5fe44559366 0x122e0fe83b7083e 0x115a24fc1b11495 0x23321d9c4590766) (w 0x12be47a88db0fc6 0x71a049c6150125 0x12ee2bc857700a6 0x12fe325850b16ed)))) (q (q (q (w 0xc4419082e50b69 0x274c34344c79492 0xc2c265825d09d7 0x162c150882905a6) (w 0x9ac52b863b00ba 0x8ec11a88fd112a 0x40c186866508ce 0x10cc14c890f090e)) (q (w 0x12fc3c387eb12a6 0x15843bf8894846b 0x70c51288fd034a 0x17f418f8229082e) (w 0xcb42c082c70bee 0x21f413380d50656 0x1fd435185cb046a 0x142c25f87870d92))) (q (q (w 0xe2c2198847061a 0x1a5c2318b31090e 0x243c35888f30cca 0x168454940d58532) (w 0xd144c9423581ae 0x91451c42998336 0x12fe268854288cf 0x11c227bcbbd070d)) (q (w 0x17ea17bc5c305ee 0x18fc47544fb8802 0x1f6c566844c89fb 0x14de387871112a6) (w 0x19c20d5c1ab10b9 0x3400e83390cda 0x48a29cc0110026 0x27022a6c0f500e6)))))) (q (q (q (q (q (w 0x28a400645619736 0x2d04088810b0a9a 0x153626884e509c2 0x158e1fc8011070d) (w 0x7e42a4842117d1 0x2aa22bac5430a1e 0x65c10a83db07ae 0x9b44a4828901ae)) (q (w 0x125421082a88b2b 0xbe42ca45a195ea 0x1f7c368896905a6 0x6ae0d581f90b42) (w 0x1cac0d584210fc9 0x150c28781f90a92 0x108408041ab8aea 0x7e428781ab0b2b))) (q (q (w 0x15340d5c5490a86 0x6ae22381aa8a9b 0x168619d833d08f5 0x14f436b80110026) (w 0x14f626884e10832 0x6d407c82d50ab9 0x6644e082b11292 0x276439d86d10336)) (q (w 0x35c1868af50fbe 0x125441b858904da 0x67c10a8ab70c8a 0xaa40088013001a) (w 0x145428b827507a6 0x1cac02585471446 0x134427284e1096e 0x111c29e854c842b)))) (q (q (q (w 0x145413942758356 0x6ac13a8547042a 0x14544a6854c8357 0x8560d584dd0a0a) (w 0x6ac10a85a70ae9 0x29b400941ab8786 0x263c07a8117070e 0x4fc2d381bf02fe)) (q (w 0xcac12589ad08ce 0x3d60c781ab04ae 0x45e06b898d1291 0x9b415887ad0e6a) (w 0x543e6864b0fd2 0x3dc0858951067a 0x4fc07a811d16ca 0xcb416989ad0366))) (q (q (w 0x6ac12b832b0606 0x3d45fc8b9881eb 0x3d60d5825708ce 0x7ea09fc50f097d) (w 0x3d651481ab01ea 0x44336833914ed 0x27cc5e2800d0026 0x243a07ac13f01ea)) (q (w 0x5fe005813f8d62 0x63e2f0837f0aed 0x4c20d5c407013d 0x115a0d9c09500a6) (w 0xb7420441fb89b6 0x9d63028b50842b 0xf4e29385210201 0x1b54222440995f6))))) (q (q (q (q (w 0x11161bc84b5073e 0x1b02233c00b1115 0x16643168559177e 0x9c62dd8270897f) (w 0x2ea272c4930d75 0xda42b840bb81a2 0x1132282c64f037a 0x161432b453d886e)) (q (w 0x15d61fc83868a9b 0x150a2ccc4df08b1 0x133c2a145ab87b2 0x26622dcc50f0b67) (w 0xc4c19645c7821e 0x143c5de4313864e 0x1746076845c8b9f 0x108e20c8423156d))) (q (q (w 0x237211ac2df0469 0xdfc20d45d39412 0x178e2e989108837 0x18aa2f2c1b70569) (w 0xd940c445eb8a46 0x4722f6c651036e 0x8760868121043a 0x3b4300c0290245)) (q (w 0x15ec440421d843a 0x16041d685890a9e 0x7ec55b457b919e 0x10ec28a850f0a7e) (w 0x69c3d841fb8c72 0x233c2c4857b1102 0x205c2d6818a834f 0x13b41a886b51226)))) (q (q (q (w 0x2adc4a889368317 0xd2e21d834b099e 0xc41a5818b11ed 0x18e42f18c0f09da) (w 0x136c2b1418b91ba 0x2c842a18547099e 0x125c47b81fb0902 0x258c4c687d515ea)) (q (w 0x3844a8896b034e 0x65c46e80cb0062 0x62e0c588cf0bc6 0x117401a89510239) (w 0x23740c586390876 0x10042028480806b 0x69e06189008317 0x7ee27484d70019))) (q (q (w 0xd2e22e8635124d 0x38a26bc3d70bf5 0x136c5e140e38c7a 0x15ee35a88f689db) (w 0x38a0a3c4ab028d 0xb5c24f40e3887e 0x233c1a880868b5b 0x73c31c83c70b12)) (q (w 0xa444b5461b9102 0x1ec2310c1970196 0xe043f387e300c6 0x23dc00589268c4b) (w 0x18be0188b988c5b 0x1c9c48f8bbb1259 0x137c41682df1376 0x215444c863908b6))))))) (q (q (q (q (q (q (w 0x2d940f18115087e 0x2c48981970246 0x87610e884b11d6 0x4720dfc267037d) (w 0x7840df421d843a 0x87407087b100c2 0x15ec01a88dd0c5e 0xd4475800b1226)) (q (w 0x18b447541bf8bc6 0xbf210ec5e3006a 0x1cc55b842304b6 0x1ef41c084db099e) (w 0xc2c17880290f62 0x4f40918b650442 0x23740df889912d6 0x43418f42fd843a))) (q (q (w 0x233a086c11d0646 0x190c32b848f0c4a 0x864110810c863f 0x9fc0d681fd03fe) (w 0x260418f410d8c02 0x89416f861b0c42 0xc407481ad105a 0x87417e827f021a)) (q (w 0x23ac0058913037e 0xd646e85e3006a 0x18aa086c3cd0691 0x99c0f441bf8a1e) (w 0x8761bc86708433 0x24420b4c1690565 0x124424988cf12b2 0xc7e1a985d085fb)))) (q (q (q (w 0xc8e1a980ed0695 0x11c3d8837b08fd 0xd2646e843b12a2 0xd2403183810f61) (w 0x233c475843b0646 0x174c4888497091a 0x166217ec2fd11ba 0x1464615432381d2)) (q (w 0x116c01588a48693 0x137c1918b650246 0x83e2e2820e8697 0xd4e2de859d0bfd) (w 0x321e6c10b08fd 0x4021bac66d06ea 0x108e25283fb07b2 0x197221fc0e50235))) (q (q (w 0xb842d1457b92ca 0x168e12582088b33 0x168a2cac4170b29 0xb1c2ff85fd0452) (w 0x4ac1af85c68b47 0x174e02d839c8ba3 0x178e2fa825d0bcd 0x1a0a300cb4f1129)) (q (w 0x178c2ff461b8a56 0xc4412e82e68bc7 0x1abc300462185fe 0x1a9a312c0b5112e) (w 0x404316c3170cf2 0x24d458285d5038e 0x226400c86630366 0x221c447854f0c4a))))) (q (q (q (q (w 0x42c085890b0a 0x102200cc1cf0c02 0x2232204c663160a 0x145c44b86258d6a) (w 0x83c2ff83f70b82 0x107c00c888b0c02 0x19265db888c8c5f 0x18be44c859b0c5d)) (q (w 0x57432dc6b5112d 0x222c1e983f70c02 0x109c324415d8032 0x65c121465d911a) (w 0x574317824f03ae 0x124c32b87df0e2a 0x223c0db85850cba 0x222c44c81cf0812))) (q (q (w 0x57630086450032 0x9a444785d30ffd 0x1026300824f0cc6 0x174e44684210c91) (w 0x18041ec86b500a9 0x128c059849c80ab 0x1b8435c8859057e 0x1c240dd820b0d96)) (q (w 0x16c41ce81d90e02 0x22444418345071e 0x1f7c38a873b0fba 0x1f4c3db87d512a6) (w 0x162432284950cae 0x1afa0ddc363036e 0x113c3b7875f0166 0xd8c15781bb152e)))) (q (q (q (w 0x141430786070c1a 0x6dc2b6815f0ae2 0x17ec2e585d5111e 0x1cec44888830b7a) (w 0x1f544a987df0e2a 0x125432b87d30f6e 0x1541e585890c8a 0x102400c888b0ba6)) (q (w 0x125432b87df0e2a 0x221c30085890c8a 0x17da02ac89902ba 0xab2059c5d50b16) (w 0xc0c33c8563183e 0x1aac35289230bf6 0x3dc1af83e28377 0x176c0af85710202))) (q (q (w 0x223c0db81bb0b96 0x162432285bf0166 0xf4c1fb83d3110e 0x1c543db840900aa) (w 0x195c3ef87d30e76 0x5744438589092a 0x222c44c86010c8a 0x107c5a640198032)) (q (w 0x9741a383ce80ab 0x32613d80c88167 0x14fc0aec5bd010d 0x2cac0ab83868377) (w 0x22644da88968417 0x119a13dc6b30d6a 0x9ec44642bf81ea 0xe3e21183fd057e)))))) (q (q (q (q (q (w 0x22642f7831d0659 0x223421186b304f6 0x196c139c38f04e6 0xe121c7c88d04f7) (w 0xc021c2c0950366 0x2ee419582c702a2 0x134c4348267065a 0xf6444385890b2a)) (q (w 0xe3c213838f04e6 0xf3e26785948797 0xaca1c7c38f0796 0xf2e3088437093e) (w 0x16542548a631519 0x189413988970846 0x2232204c273112e 0x189213dc27b079e))) (q (q (w 0xf3e1398897084e 0x2cac25385cf0ae9 0x1abc44688990b2a 0x102413988970d6a) (w 0x248c34a4273879e 0x413d8888879f 0x9ce1c782731116 0x9ee1fe83f9079d)) (q (w 0x2ca2139c2730c01 0xdd4240438f958e 0x10260358b5687fb 0x19f42bd86b31129) (w 0x108c15f888c8847 0x176c29389b48847 0x106e2c5841a893b 0x1704238c31d08e1)))) (q (q (q (w 0x8242e184708947 0x1a7c30c899b059e 0x19cc4da85dd0e62 0xb3c2518100859f) (w 0x40425183d28203 0x406211889908ce 0x6418e812f10d1 0x4042b388891132)) (q (w 0x119c32d40198846 0x226424e80188203 0x180435a86b3112e 0x151c13985428033) (w 0x4062318100825f 0x2a72139c38308fd 0x3b456f42cf81da 0x1a7c12589b48707))) (q (q (w 0xf4e31a86730d52 0x1432211c10f0241 0x2d2210dc2c70436 0xe6e4f4847f0736) (w 0x12233c98509f9 0x128e25884718a26 0x8d2253c63b16e1 0x2d447344a98866)) (q (w 0x12e41f444b191b2 0x38407683be87d3 0x133c26d819e8973 0x21c432827089a7) (w 0x136c3f240878b76 0x194c23344fd899e 0x80626e820088cf 0x15aa1e8c19d07a1))))) (q (q (q (q (w 0x18e45c645058ca2 0x1562cd80548a1b 0x9ea1e6c4430799 0x18cc15e427b8a4e) (w 0x158e3288590857b 0x168a2a6c6410a99 0x149c1e7421b8436 0x70e0fe81c2879f)) (q (w 0xaaa0afc64f02bd 0x18e41d942ab8c9e 0x159e2c385ec8767 0x197a1c7c64f071d) (w 0x19340c4456b93d2 0xa6606c82988313 0x28219ac3350795 0x28605880ab0482))) (q (q (w 0x2ae466858311fd 0x2c60d1819502a1 0x6945f587070431 0x90a10cc54f094e) (w 0x1502120c5bd07d2 0x74c20843cb8946 0x158c368896300b2 0x16613687830e76)) (q (w 0xd3459b84711725 0x225c244823b1092 0x8cc3d741d3816a 0x1f444158b370a92) (w 0x402c80d70fce 0x12c2af84270866 0x212448381f310fe 0x2d444b84890476)))) (q (q (q (w 0x9041e540598d5e 0x1ebc1bb82330797 0x1f9c3e88a771056 0x212444b842701ae) (w 0x113425b83ca8467 0x21240e980590466 0x2d435788970476 0x7cc21384890866)) (q (w 0x37c084811c80b3 0x258425285328213 0xfac0d783711726 0x1f443d781091092) (w 0x122421980b508c6 0xd340ae41098d2e 0x153c143810882bb 0x1abc02c80010b02))) (q (q (w 0x3419d809480b3 0x42655b80130022 0x74e02c81f308f2 0x17e42bc823d0975) (w 0x20b413682348467 0x8cc2ea89131132 0x57431d824109c6 0x2d40e9834d0b7a)) (q (w 0x42c084890866 0x1640f9854f084e 0x64633c819080b3 0x74e5c984a512c1) (w 0x7cc1e3405980b2 0x161447f42338002 0x40f986af10fe 0x1641198059016a)))))))) (q (q (q (q (q (q (q (w 0x8cc2888b928467 0x16140f9887e8467 0x2d4000805911fe 0xd342de82588483) (w 0xf1c28d819e84b3 0x1abc5c9825903e6 0x42c084630b0a 0x9041198059084e)) (q (w 0x7428d8900850f 0xa1c5c982590d5e 0x118c02c82330482 0x16621380010b02) (w 0x422119c66315a9 0x6444e584170842 0x42634b85810baa 0x68c2ff84210329))) (q (q (w 0x217413085bf02a2 0xd4a084c5810212 0x740a8c42104ce 0x160c0a882a8803b) (w 0x217400e80590002 0x14441c280590002 0x7602c84630a36 0xa4a0a8c61312c5)) (q (w 0x402c84470212 0x111c084801d1542 0x21fa00ec0590002 0x8220cac8cd0b12) (w 0x105c21081c30162 0xcb4195821b058e 0x233c2c4888104ce 0x111c23185810d5e)))) (q (q (q (w 0x70e02c801d0002 0xc8410d84210161 0x8ec42480fb0656 0x65410c8267112e) (w 0x2d422381c31226 0x7400085810912 0x1abc05540b180b2 0x7405881c3875a)) (q (w 0x7600080b500b2 0x106c5a1834d0a71 0x75a02cc55f043a 0x4443e240b19586) (w 0x2a9c527423b8216 0x195a120c6330b76 0x16ac5114259892a 0x1241a442618a32))) (q (q (w 0x43c2e38a370242 0xe540868392850f 0x4d62928134821b 0x151a154c5130b65) (w 0x10ba1a4c54307b2 0x1ac21f437789ee 0xf1e16289cc8727 0xf2e5a7801d121d)) (q (w 0xf2c47a8ac5121d 0xb4c07d8aa487d3 0x190c13689490566 0x88c0d281ee81f7) (w 0x6bc07d889701be 0x225a07dc0cb0b02 0x1ebc0cb80df02a2 0x3ec5f08c1d03d2))))) (q (q (q (q (w 0x13943c1873b0da2 0x10cc067882b0986 0x16041e588f5090a 0x32c1f4890f0002) (w 0x37c3d740fb84ce 0x2a544eb415181d6 0x99c02781cd019e 0x2ac0388a33014e)) (q (w 0x22c42df82928797 0xf2c1f5c26710da 0x474487800107d2 0x18b400240fb81f6) (w 0x24d42ea8857038e 0x23fc2a781b30262 0x3ec43f81950b0a 0x243c000858107d2))) (q (q (w 0xf2e035874881f7 0x1aa207dcb4f01f5 0x48a1f4c6790a4a 0x23d2208c8550446) (w 0x2824487443f960e 0xe262c9838888e3 0x14fc20c80970159 0x96c017843f099e)) (q (w 0x1ebc03987bd01c6 0x118c0b18aad143a 0x2d94208811d15b6 0x236c09e82ef1426) (w 0x2872017c12301f6 0x20404bc2cf0c4e 0x236c091802f1092 0xbe08e80fb15b6)))) (q (q (q (w 0x2bf459f8b650f5d 0x2b40178470815b 0x258a017c0fb11b6 0x1eba056c9bb019a) (w 0x29fa02fc06700be 0x143d7843d0062 0xe9c1d1841506fa 0xd4428383810796)) (q (w 0x3ec46d863902ba 0x65443f858511fe 0x2b8c56240678b02 0x23a402c88f50a9e) (w 0x21fc2c288ff00ce 0x42c3d74059832a 0x133c49f40678222 0x1a4c01740cd887a))) (q (q (w 0x19c04088e9155a 0x4745b28123012e 0x25a017c63d01de 0x185458b40818c7a) (w 0x10d421b8088812f 0x19c11181208113 0x23a420880eb01be 0x38e01788db01f6)) (q (w 0x22622980890899 0x103435183f10729 0x1134044830d0c12 0x254c3f887691092) (w 0x1f7427a85191016 0x17c06587d50fa6 0x47432b8057147a 0x125458388f50242)))))) (q (q (q (q (q (w 0x38c02c8907119a 0xdc00789130c7e 0x236c07d88e90222 0x444060413d805e) (w 0xd142a283728183 0x1c143ad8a73072a 0x5240b9415d8ede 0xe540ae83f3014a)) (q (w 0x132425e818316aa 0x39c27a830d1056 0x1da408e8a3d1092 0x171c38a86f90dbe) (w 0x195c47a87df0fba 0x17c024880b0d66 0x125425b812100ae 0x241c06088cd027a))) (q (q (w 0x16443f827f1172 0x3c489863f01c6 0x3ec4748111006e 0x286a02fc02f11b6) (w 0x1f7c39d82b104d6 0xc341e588cd04b2 0x48c53a80f700ce 0x23a4263811d1092)) (q (w 0x16401788db01f6 0x544489863f01c6 0xbe49d85c900be 0x10e2768043025d) (w 0x116202fc6530c01 0x18641bb40a586b2 0x122c06d81ac81c7 0x166c121834d0fce)))) (q (q (q (w 0x2254080888c81b7 0x64446410180be 0x10c00cc1011116 0x222c28b812e8087) (w 0x22540218889003a 0x62021c01900be 0x10841a94019857e 0x6454888988203)) (q (w 0x6602f88950086 0x22a021c403142d 0x96c05480af07ba 0x1c54058405f83fa) (w 0x2be2045c1b10e76 0x23aa057c9f30966 0x2bc47486af17be 0x108457c40af966e))) (q (q (w 0x1f22058c54903f2 0x1abc475812f8a36 0x137426d88e915f2 0x1db447440b18162) (w 0x2e7c5c288eb0d5e 0x237c05884cf087a 0x2c209ec7fb10a6 0x1354492414983a6)) (q (w 0x5760e0868e82a3 0x54457c84150b76 0x23a433986351646 0x237c35986b511d6) (w 0xaba0a4c13d0292 0x1cbc48f86cf02d2 0x6dc13689490e4e 0x172400c80d705be))))) (q (q (q (q (w 0x138c47488e1103e 0x146c57c84e110ae 0x258425b81d31726 0x23a20a8c1f310e6) (w 0x54447586af04fa 0x2bc41e88d10caa 0x2be09e81491232 0x2be400b83471141)) (q (w 0x1cc200bc4d109c2 0x5c492413d85c2 0x5262e48018802f 0x2b720a8c5110a85) (w 0x180c11a416981ae 0x1520b9c6570c0a 0x2be200fc243003e 0x31c28f8135100e))) (q (q (w 0x1c6c14286be826b 0xc1418480f901fe 0x3dc40f8135107a 0x30c1598169042a) (w 0x6dc3ef873b0da2 0x191445188e30a9a 0x4d62e4801904da 0x6cc56c8a6b07dd)) (q (w 0x23842ea8663012a 0x162c25d4135826a 0x15320cac5d50a9e 0xc5c0ca88e105b2) (w 0x640e781350606 0x4ec43941358b92 0x133c0a84135826a 0x4d446880b10277)))) (q (q (q (w 0x5e057801711d2 0x2bd2058c30b0031 0x5e447441358ac2 0x5e00b88df0d6a) (w 0x83457c84d102e9 0x16d42dd859d0202 0x169c468410185d2 0x291a0bac81f01ae)) (q (w 0x40443982bd04fa 0x25244c687d50cae 0x9fc16982f902ea 0x23840db81348203) (w 0x230c04383030b12 0x9f44b48b8f0652 0x40431985bb0166 0x406080895f10e6))) (q (q (w 0x4040bac3c30031 0x1acc35788df11d2 0x2bc00b88eb08ce 0x109c2c98232802f) (w 0x4061798018815f 0x6c6288851b15f1 0x70600586b511b5 0x2a8a0f9c4c311b5)) (q (w 0x1ac407d41fd8a4e 0x18c400c420d816a 0x23a407d88da8447 0x2ce402489cc8467) (w 0x73212dc427058a 0x8442fb4245848a 0x62c1e742118bfe 0xa16290862a84fb))))))) (q (q (q (q (q (q (w 0x2c72053c071014d 0x238215ec59306f2 0x83a15fc6430c82 0xe24001420f84ca) (w 0xedc004806b139a 0x12942a44003869e 0x7446e42c58a8e 0x745f442d991d6)) (q (w 0x7446a42e195f2 0x1abc46742f391c2 0x16ec05985fe8617 0x131440e43538b16) (w 0x2c00b43598982 0xdde00588de86e7 0xf1a0a3c14702b5 0xdfc2be415b884e))) (q (q (w 0x7ec05243898bae 0xd9c23540a5801a 0x17845d94105820a 0x12c16e85ac83f7) (w 0xebc05c836c85bb 0x23e328808e8173 0x34606880d905b9 0x107420986b70755)) (q (w 0xb7600883aa81b3 0x1854217812d01c5 0x2d44fe80fa81c7 0xbc61788018825b) (w 0xa1a1b3c5cd0d45 0x10044da43ab9452 0x4721e1c5270d2a 0x2d3c5b343c7821e)))) (q (q (q (w 0xf2c0bc887e8797 0x9a404143cb9102 0xf3e2da8ab88107 0x151c2a4851b09a5) (w 0x2e605c801887bb 0x105c2698151033d 0x21d41eec4ed07ba 0x2caa1f7c8810796)) (q (w 0x67c0c881570aea 0x145c5db8a290842 0xfbc438801d10e6 0xf2c43a8b4f10fa) (w 0x7443841579102 0x21f45db83dd10e6 0x55c2138881169e 0xc9a0abc3cb10ea))) (q (q (w 0x55a0cfc32b0546 0x1abc0ab42a38d66 0xece1a883b28797 0x2d1a1eecb4f10f9) (w 0x2d3c43e815701ea 0xf2c43f800b10e6 0x21d20abcb4f10fa 0x55e1ee81570546)) (q (w 0x82a073c0e70031 0x62105c3c10a42 0x18e40dd427984f2 0x9562c782548377) (w 0x2ba213dc27b176d 0xa7c00c42a38222 0xa861508018853f 0x62172c2e50031))))) (q (q (q (q (w 0x3bc00c42ef85de 0xa7614e801881df 0x6206fc0df0031 0x18dc00c40eb81d6) (w 0xf7631e80188797 0x621f7c63b0031 0x9fc180429b8536 0xa5614a80188603)) (q (w 0x6213bc2770031 0x6a400c41a5834a 0x6b613f81ac8353 0x6214bc2970031) (w 0x290c00c43f19492 0x100652d801887e7 0x62201ca650031 0x286c00c440d94ae))) (q (q (w 0xdb61b680188823 0x62209ca5f0031 0x9fc54a441d8c2e 0xa9e1538018885f) (w 0x6221acaad0031 0x126c00c443f95fa 0x11c658d801888b3 0x6223ccba30031)) (q (w 0x2eac00c4489964e 0x126e55e80188917 0x62251ca750031 0x9fc4c744a790aa) (w 0x12ee59f80188967 0x6202ec05d0031 0x9fc10f422d845a 0xbb61768018843f)))) (q (q (q (w 0x12fa25ec4c70031 0x9fc1cb44bf84fe 0x86610c8018872f 0x36a066c0cd0031) (w 0xbc00c40db84fe 0x25e04b8018805f 0x62040c0810031 0x9fc1d940a7814e)) (q (w 0x6612a801884ff 0x95646c8a3511a9 0x239c48880d51195 0xece1368bc681ab) (w 0x109c263c59b0749 0xc14184871c89a3 0x1c36286e9020e 0x41e18382c0800f))) (q (q (w 0x16f42ff83d70aad 0x15e44fb8202860f 0x50e25581428407 0xf5e06b82df1159) (w 0x1f92269c52b0be5 0x279a26dc4a507b2 0x183c58c44dd81da 0x1f4c39d87b7055e)) (q (w 0x148435244e18fbe 0x76c47a44e58cf2 0x2d407d44f7918a 0xd7c2b48b1e81f7) (w 0xabc1c780068a0f 0x144630884370566 0x13860db864f09c1 0x1edc18182070255)))))) (q (q (q (q (q (w 0x2442103c7d309c2 0x51c0b0451382fe 0x11520a3c1ff05ea 0x27020ffc98d12a6) (w 0x49c24f833502d6 0x5540a782170036 0xecc39786cf01ae 0xac200dc4370c06)) (q (w 0xaca0b2c16502ce 0x1b620b3c1b501fe 0x59c10b807d0d7e 0xd0c0c1816502a6) (w 0x1a1c229801b068a 0x8d43018609086e 0x132c06b81ff0e6a 0x1cbc3c086cf04da))) (q (q (w 0x6e1d986d10fde 0xedc1e084f303f1 0x145c2d58bb680fb 0x16f42cd855282a7) (w 0x44408d4165869a 0x3741dc416b80c6 0x282447340dd81ca 0xf241d340e5802e)) (q (w 0x2d3c47341b58b36 0x85e181819e83f3 0x29fa11ac01703f1 0x2c47342f581d2) (w 0xe0420487e0866b 0x10de1ec84f08793 0xb7213fc59b04fd 0xe0421e83d9082a)))) (q (q (q (w 0xb7213fc27f0792 0x255c1d183db07f2 0x188c1a886390b3e 0xf241c08409087a) (w 0x7e600581f885bb 0x10da13fc2dd04fd 0x11c4072800b00ba 0x10ec1e480d904fe)) (q (w 0x3661c08627087a 0xcea072c58d02b1 0x5661d3839f00c6 0xcfc1d18071097d) (w 0x10041c0833b116e 0x18e406c831f06a2 0x311c1d1427f8b36 0xd442cd827f00c6))) (q (q (w 0xe8c0298a3284ff 0x14e1a880630b36 0x16448982070a99 0x1acc35a848d11fe) (w 0x1661af801702ae 0x40c393891f0569 0x250c41f81b71292 0x208416f86af11ee)) (q (w 0x237c43a84af11da 0x13415f805300b2 0x12ac26a837b00a2 0x4407283a3094a) (w 0xbd4223838b00c6 0x14341ec8a7f0196 0x166c0ac8415084e 0x9fc1c08639063e))))) (q (q (q (q (w 0x14e1a880d90802 0xe8c2788071043d 0x14c19d83c5067e 0x166c0ac83d9084e) (w 0x100417a850d063e 0xd4431c838101b2 0x2c3c5a588f480a7 0x176c1fa880280b3)) (q (w 0x19e40b28c0081b3 0xfc49540e58c3a 0x2ec044403f9382 0x56636883b28177) (w 0xfc16a80f90581 0x18fc1d989631256 0x26044b1403f861a 0x2e0c473421f95ea))) (q (q (w 0x3d41b9427f9196 0xb0407a81f88583 0xb760cb824083f3 0x5f217ac3051259) (w 0x7cc415433b821e 0xf0427741f386b2 0x7fc3ea4351876e 0xb940a1848886b3)) (q (w 0xf7423c833905e2 0x3bc1e384030936 0xe060778b648287 0x100c1c0835b0285) (w 0x1abc4794143846a 0x88c47943818446 0x7be0f78156873f 0x23da1e4c0eb0245)))) (q (q (q (w 0x2c40178381061e 0xfcc04b810105de 0xc3e07583c90052 0x1cec158830307fd) (w 0xe0632282590fbe 0xf2628b84590d51 0x1fac343860b0701 0xe0632282590faa)) (q (w 0x156a1edc26b0821 0x10741c085b707de 0x1abc41643818b12 0xac21c0c3810996) (w 0x162c2ba43db87b6 0x13341258a0b0bee 0x16dc2da8a6f0656 0xf6c39a87eb0d0e))) (q (q (w 0x199418684cb0c96 0xe0448888471052 0xb4c01581570446 0xfcc05882e505e2) (w 0xae01480970792 0x88c015830b1195 0xae01480970792 0x23741c0c6af11b1)) (q (w 0xa404b83c90056 0x48c01783c701ee 0x2e6415384bb023a 0x8d4075830f0446) (w 0x8640ab402b8286 0x16042c185890f6a 0x866357802e812f 0x524153c6af0f61))))))))) (q (q (q (q (q (q (q (q (w 0x3d4251802f116e 0x404150430f8446 0x52447b43c98796 0xf241e5c02f0d5e) (w 0xc3c3e280df04f2 0xc3c1cf82350056 0x962015c2350056 0x9e62c1864509c2)) (q (w 0x1624476801902ad 0x65c14f40198b06 0x9cc0ee86190c4e 0x44402b806102ae) (w 0xc9c08083ca84e7 0xea187c22311e6 0x22422781d90992 0xa8414f80cb032e))) (q (q (w 0x1c5424a88ef07de 0x9643ea89530fbe 0xec02e88208077 0xabc05b826b0c22) (w 0xd8c3ef873b055a 0x55c0db827904b2 0x304462803712be 0x88c47986450606)) (q (w 0x77412786fc8077 0x8b408c819700ae 0x23c202ec11101ce 0x226088811900ae) (w 0x280c25b82ed005d 0xb343148431089a 0xa542a781a90412 0x65c04480cb0536)))) (q (q (q (w 0x20843ea8953092a 0x9643ef871500ba 0x88c47980c1118a 0xfbc2c5803280bb) (w 0x191402e829d0826 0x231400c803b11da 0xc3c11188f30182 0x714612403391a6)) (q (w 0x23b4019815700c2 0x231400c830f0076 0x234c11188f30182 0x6411f832c8033) (w 0x8d40a1802b061e 0xbc1498b4a8033 0xc3c00c810105de 0x29ba00cc22311e6))) (q (q (w 0x2c4266854907ca 0xee12e832c8067 0x1762c08a710bc5 0x2c64206838d08a1) (w 0x1edc157860f0c22 0x1c3c3868953123e 0x23f40cb81b703ba 0x32c1f78a71053e)) (q (w 0x17407388290996 0x82412783e504ee 0xec1f8832d0a92 0x2444325830d099a) (w 0x88c46c88cb108e 0x55c024805703c2 0x145c28a80110066 0x18451e85190a1e))))) (q (q (q (q (w 0xbc5b281110242 0x240201dc0f50182 0x125429b839d04e6 0x32c35788dd119e) (w 0x176030815700ae 0x12dc02e8a71148d 0x13341968549049e 0xcc0ab804903c2)) (q (w 0x143c28b85150022 0x4440908061147a 0x3d4060802f16ca 0x50c01580190076) (w 0xae35a8019846a 0xac019c175005d 0xce35880328057 0xac00c82231222))) (q (q (w 0x42c08888b68033 0x660a480188057 0xa8201dc6b511a5 0xa74189827707de) (w 0x22603e853280bb 0x118c08a843f0292 0x2e4c17881010032 0x17408e84bd03a6)) (q (w 0x122c4ae40b796ca 0x10641614143806a 0xa5c22e8b250a7e 0x50a066c0cd0916) (w 0x40401782ef0702 0x5d600e80d48287 0xdb412480cd0286 0x31405880b904c6)))) (q (q (q (w 0x642318115086a 0x2dc02e82e505e2 0x2e608e8b650446 0x64c13481770655) (w 0x237205cc11d0172 0xbc1c080c58292 0x336111805d0202 0x48c0408b6500e5)) (q (w 0x740a480d480e7 0x642318223019a 0x12f405b80b900e6 0x206231817480e7) (w 0xc8405bc4a70229 0x2e6177846303c6 0x2da058ca250161 0xcac171801908c6))) (q (q (w 0x47405c80b103ca 0xbbc00c8b650246 0x57a039c05d00e6 0x2d3c48840b1836e) (w 0x2e647b86b5016f 0x1abc066cb4f11e5 0x40401780b90d62 0x1760a4807300ba)) (q (w 0x234c039c0531189 0x2e4c0e980888173 0x4560fc82188113 0x118c08a814905b1) (w 0x6402e80ef022b 0x2de0a480b70287 0x259c25e80890101 0x6423182230962)))))) (q (q (q (q (q (w 0x50c02e80ef01ce 0x253a044c0b70d2e 0x2245a788f30292 0x205bc01901f6) (w 0x55c00c80b70b0a 0x259c0e088d2816f 0x3bc00c8b4f016e 0x29e053808900ba)) (q (w 0x3bc044803311a5 0x17407780c500ba 0x24441d680008067 0x1840d28994816f) (w 0x42c0885d018b 0x3ac00c88cb0f52 0x29c2af805d01be 0x2da0a1cb4f0066))) (q (q (w 0xcc2af820d0292 0x29e5a78019014e 0x50c05381f711e5 0x640448033169e) (w 0x25c06281568067 0x17406f80eb0b12 0x1ad447640898b02 0x6400e80fb0066)) (q (w 0x29e04a8058812f 0x6400e80b506fa 0x1840ab4097812e 0x25c35a88c480c3) (w 0x6400e808901f6 0x25e35a87c48113 0x37c075801d0112 0x22600c80fb00ba)))) (q (q (q (w 0x640bf81491221 0x1f4447940b58112 0x37c07588b7016a 0xcc04488fd00ba) (w 0x12f40a48080816b 0x211a05bc0b50032 0x2444331897d011e 0x247405b88f3041a)) (q (w 0x232c243812d0ef6 0x22441488fd016a 0xcc02e80e70196 0x12f406a40898032) (w 0x64044800108c6 0x1ac4479408f8292 0xcc47e80fb0fa2 0x17406f80eb116e))) (q (q (w 0x40a48911011e 0x62044c0190112 0x3bc0448255022a 0xbc01d803300ba) (w 0xcc00c82550016 0x88c044805d01de 0x6e16f801a8067 0xee39a82df022d)) (q (w 0x2c6202ec0e90695 0x16fc2fd40898c1a 0x2d654d8156811f 0x3004100852f125d) (w 0x55a05bc2850a4e 0x29c47640c5934e 0x29e33e835f06ca 0x23dc56c820711d9))))) (q (q (q (q (w 0x74409a8303020e 0x3f435c874d021a 0x29c234846f09ea 0x1624477804b0336) (w 0x1f743b487d3123a 0x77c3ef873b0ac6 0x3561368645091e 0x6dc2b3875f06d5)) (q (w 0xfe42fe40df8096 0x2542ea83850cc6 0xf441f40958b16 0x198c1948ab90606) (w 0x1c6c06f88ed00b2 0x22c4dd86dd05a6 0x162433e88ef12c6 0x1f7c36882150e2a))) (q (q (w 0x9b4322848f03be 0x41c04a88f68117 0x43447681d1026a 0x1ae4053874d1632) (w 0x66c06a860d0872 0x1edc3b485630116 0x1f7c3e987dd0e76 0x118c247800103be)) (q (w 0x9b432288ef0096 0x3002045c5890716 0x139420d858b13ee 0x298a053c5d50cc6) (w 0x356293818f0c3a 0x37e18b83eb0329 0x162c04a893501c9 0x1a9c30e8615014e)))) (q (q (q (w 0x213a053c5d501be 0x56405c40df8206 0x28cc0ab812b0f7e 0xc5419940b9918a) (w 0xe5c18385bb0596 0xe2c1c3800917c2 0x16d408082d30172 0x172c17c882105d2)) (q (w 0x176447685df048e 0x231205cc35f068e 0x2e42c182a51466 0xd1c2ec88ed048e) (w 0xed44c48c008173 0x164c31184ad0812 0x23dc18e84f681cb 0x19f400c80c3061a))) (q (q (w 0x3002005c00b0e6a 0x2f5200cc5290a46 0x4e2073cb4f0182 0x3ae26781510552) (w 0x11da077c42b06b9 0x16940ab40fd8c66 0x1acc0bc87b08203 0x7e43e241078f5e)) (q (w 0x1f92083c7af020e 0x1ebc1e281070e56 0x5fa083c3bf0772 0x145c0d8410d8d66) (w 0x45e1fd84da822b 0x24aa00cc5190031 0x3c4052412d8c8a 0x3c61db81ba814b))))))) (q (q (q (q (q (q (w 0xad2041c4250105 0xc5c28141438c8a 0x21e319808682a3 0x920acc3550369) (w 0x191409a40258b0e 0x17e124805e826b 0x15520afc3d701f5 0x12c00341758336)) (q (w 0x5de3578106800f 0x55a0bfc25f02ad 0x95c0ab418f8342 0x6861338156832b) (w 0x55a0d2c59d02ad 0x1b40ab41a98b1e 0x1c6038815680db 0x55a034c06902ad))) (q (q (w 0x7140ab406580ca 0x68e0d181568363 0x55a0dac1e902ad 0x7b40ab41bb83ce) (w 0x55e0f581568383 0x7220e2c1cf0395 0x73c0e341c9839e 0x6b60e781ac838f)) (q (w 0x6b20e5c6b5020d 0x73e2ac8553044a 0x15620e8c0710745 0x1f7a0eec1a50c72) (w 0x684067417182e2 0x78e163830083c3 0x25c191832d0656 0xce40ee81a30342)))) (q (q (q (w 0x776083867d067e 0x1ecc0a981150b41 0x41c1538107012e 0x162402987a8812f) (w 0x16bc0cd826e822b 0xb7c06582910516 0x1f14191801508ba 0xd9436887b70396)) (q (w 0x1ed43ef87d3067a 0x73c247858b0cae 0xcbc02986390f52 0x41c19f83390f1e) (w 0x25c32181dd022a 0x145c3d840158066 0xc34096409782ee 0xb8404b85a0820f))) (q (q (w 0xf141df81cb0f8a 0x22da00ac0150772 0x156a00ac015169e 0x9940e781ad0be2) (w 0x68c0ab40978342 0x71c0d4411582fe 0x175430e85770afe 0x654104415794c6)) (q (w 0xff4465417782fe 0xe920e5c3c1076e 0x17fa0eec0710202 0x10842de81a1034a) (w 0x10c40fa86d283cb 0x79e16b8bd30e36 0x3dc011805712fd 0x24a4141828100ea))))) (q (q (q (q (w 0x247416981e702c2 0xc8c1a080e909be 0x1d603486608047 0x41a0b0c0611345) (w 0x2140a3410781ee 0x32609b80c8810b 0x110c06481770bfd 0xd3c1f0823b002a)) (q (w 0x107c1bd83a701ba 0x4de08080711312 0x51e03882130245 0xa140ee84151801) (w 0x4dc0a3811106f6 0x131a0a3c0531232 0x2acc20a83cd0812 0x112a0bbcc0106ea))) (q (q (w 0x139435485cb0606 0x3dc4768585036e 0x148433c835f06f2 0x5620f3cb2b050a) (w 0x7a60f3823b00d6 0xc1a0f5c711003d 0x83c06481ad0b6a 0x46c1c9839b002a)) (q (w 0xdec06e83790292 0x102408d414988ea 0x7a40a4847d0886 0x20a06ec37b01ba) (w 0x25140d540838812 0xd3c00a894b0106 0x12044c384090742 0x37426983cd08fe)))) (q (q (q (w 0x79c0bb841f03d2 0x20e0298919028e 0x261c07289450391 0x7a41e6847f0902) (w 0xde40e240dd826e 0x37609b80dd06f6 0x73412285dd0d59 0x148433c86d506f2)) (q (w 0x3740bb84411656 0x20e02989190106 0x27d206ec0a70415 0x8ec07180e586b6) (w 0x10ec29389e91742 0x38e46988df01d2 0x237c07180dd1801 0x8ec053856a81bb))) (q (q (w 0x10ec1dd83b7014a 0x234c46f80dd01d2 0x20c0ce88c5092a 0x9f46004083819a) (w 0x8ea052c28506ea 0x4f405b820109ba 0x10ec05bc6390b32 0x2c642a581ce81bb)) (q (w 0x1c9c4f487b70a7e 0x32c0768add0476 0x82c06e88f515e6 0x2d3c1e888df0876) (w 0x18e42af80831042 0x2bca071c5870716 0x4442b9863901ba 0x10ec071835f16fe)))))) (q (q (q (q (q (w 0x2d3c1e888df0416 0x3761c5855f0106 0x18d449e83c30401 0x10ec16982df11ea) (w 0x37405388ec81c7 0x2144095407380e6 0xbac2fd85cb1292 0x14fc2de845707b2)) (q (w 0x2dfc4f4835f1802 0x2bcc06580ed0476 0x23b402986390416 0x38c21d80730b02) (w 0x2dc05380831042 0x14c0ce40738876 0xcc066807311be 0x2c224894080e7))) (q (q (w 0x1cb2005c26d0c66 0x2c47a816903d6 0x35c0db88c50b0a 0xec47a400b8066) (w 0x300407b85990286 0x188c0b2403b814a 0x2c41f89330c32 0x23140f380330076)) (q (w 0x246424a88ed036e 0x1cc46980831042 0x1282005c0cd014e 0x14c1e8403b80d2) (w 0x2d3c47988df1232 0x83c08880a480e7 0x29c1498317039a 0x26241bd81cc814b)))) (q (q (q (w 0x10bc1fb85211802 0x294192831d0442 0x40440181c103de 0x684053803300e2) (w 0x2de36a81cc814b 0x10bc05b81a50381 0x10ec0d08325063a 0x294462849511a6)) (q (w 0x29c039800b0106 0x3365a788f30066 0x6ec0c789a30f89 0x3341498317016e) (w 0x234c21d81a1008e 0x20c05288c5092a 0x1cc0058b4f11e6 0x2d6c5bf40b7814e))) (q (q (w 0x1a4030823b019b 0x1254469843b016e 0x20c05380a5118a 0x1cc5a788f30016) (w 0x1ce11e81c68017 0x14fc22b84e700b1 0x2c29185290032 0x18e421d8b4f11e6)) (q (w 0x2de03081208107 0x8ec6158be717a5 0x3762b9843b0016 0x3741c1820100b1) (w 0x231424a88d30016 0x16206ecb4f11e6 0x10ec00582cf0c6a 0x2d3c479849511a6))))) (q (q (q (q (w 0x38c11d89e881c7 0x15cc1e3843b01ba 0x23cc462849511a6 0x15cc09140dd969e) (w 0x2d3c479849511a6 0x20fa06ec8c501ba 0x20c5de40e3820e 0x234c21d80dd107e)) (q (w 0x2d3c47988c5092a 0x41e21d8bbc8107 0x14c4090c4050a59 0x41e2dd80b3020e) (w 0x20c0b180590eda 0x231424a88d301ba 0x20e5a788f30016 0x264404140c18182))) (q (q (w 0x3741e687c481bb 0x166c04140c18182 0x2cc05c85f681bb 0x16431981db0b76) (w 0x20c00580dd0182 0x162041cb4f11e6 0x2d3c479808306ee 0x166c5d6400b8016)) (q (w 0x10ec0664083869a 0x1140248b7e8183 0x118c1bb8b5e808b 0x23da024cb4f11e6) (w 0x1e0a066c049014e 0x22c46240dd86c2 0x161400088d300a6 0x23d406688ed0066)))) (q (q (q (w 0x2d3c479846306ee 0xaac60a846a8117 0x23dc32182b10606 0x1f7c39d826d0092) (w 0x23cc57a87d3123a 0xd94019800b169e 0x25f2091c0cd11da 0x48c081883f0342)) (q (w 0xb7c06b80dc8247 0x10cc41081971526 0x68446980cf03de 0x23d4005858100a6) (w 0x12447b846306ee 0x37604580710066 0x374000805311a5 0x65a788f3118a))) (q (q (w 0x22c024812311ed 0x33447680010b06 0x11ea000cb4f11e6 0x16fc2ab85ff0732) (w 0x110429083f70346 0x68402a8c010093 0x23142c2858101b2 0x22e05388ed0b06)) (q (w 0x162000c00111bd 0x161447680a706a6 0x17fc2dd8058819b 0x3362c080cd0342) (w 0x334045c08b0001 0x17dc05c81d0819b 0x16042dd863303b6 0x153c07e40b98342)))))))) (q (q (q (q (q (q (w 0x17641a3868e81b3 0x2e402c40dd8bd2 0x36402c40b98116 0x2e42c288ed014e) (w 0x129411d84808173 0xddc33a83550cb2 0x105420f8c0100b2 0x22c06680b90732)) (q (w 0x300433a80dc8117 0x18cc20d83910bee 0x1641bb83530b76 0x68447680a70a9e) (w 0x22c46285890b06 0xfe427d408b8b02 0x11ec60085b50173 0x1a3c30f86750cee))) (q (q (w 0x276443182dc819b 0x2c4698c1901ae 0x25a425b86330b76 0x6407140d99042) (w 0x139c10080cd13d2 0x18cc2dd803306ee 0x66527861f12d2 0x2cc00c89ad01b1)) (q (w 0x663ef873b0066 0xcb2066c1a11359 0x6457a40d98342 0x23da00cc08b0016) (w 0x22aa00cc0191142 0x80405c815d07f6 0x18d422d868b0d12 0xecc06588d30876)))) (q (q (q (w 0x2bd43ef86d11292 0xb4c01983770016 0xd1c12e82f91042 0x2d200cc08b0032) (w 0xacc2f28069035e 0xcc13680f70476 0x2940b080c0816b 0x300431c8b24814b)) (q (w 0x37621d828513d2 0x2084173825d1165 0x2d406e88d301ae 0x252414480cb032e) (w 0x2bd43ef873b0da2 0x23b4320800b04da 0x2d601982d3014e 0x1c0cd875f043d))) (q (q (w 0x9b40db80c3042a 0x1f7c36887150e76 0x32e07c80ff15ea 0x23bc30d883f03c2) (w 0x118c05388ed0016 0x20fc06580a481bb 0x20840b488d31752 0x23b447780f701ba)) (q (w 0x1f7c3688463014e 0xc92052c00b15ea 0x4b42f283030342 0x2bd43ef873b014a) (w 0x29c47686410016 0x447a80b50066 0x6045801900b2 0x362005c3590a99))))) (q (q (q (q (w 0x3e40034019863a 0x2c40eb80410332 0x17fc2e5824f0256 0x1f4c3db87150bea) (w 0x1f7c39d80c3036e 0x252a020c6450cae 0x2742031c1c900c6 0x1614320849300b6)) (q (w 0x444031408b91fe 0x202c04f808b119a 0x198c1fa82690bb6 0x33c12781a104ba) (w 0x1ad422382330c36 0x156a031c1790002 0x2ffa045c5bd09ae 0x114c29e82db068a))) (q (q (w 0x87c3ea895303fe 0x2ac01780d715ea 0x7cc24980371172 0x27e22388cd1056) (w 0x6c427283890405 0x68404f85d50352 0x144204fc4470466 0x271429e860d093e)) (q (w 0x1cec4a987b70336 0x1f4c4ec82db05aa 0x77c00587df0faa 0x23fc320803301ae) (w 0x233404f85890366 0x3ec24989071172 0x27e415844703e6 0x1d642b783a906dd)))) (q (q (q (w 0x1af430681b90662 0x66c4e284530a7a 0x1f4c4ec89530f6e 0x153416d82d50faa) (w 0x190424980d70016 0x6cc47f802f0b0a 0x3ec01b89071172 0x13c08a400b8716)) (q (w 0x4429083e307ee 0x404032880300aa 0x27c4ba800b0342 0x8cc03181f31056) (w 0x40bc86b5088e 0x5a005c009001e 0x602017c48d02c2 0x19ec57f8145009a))) (q (q (w 0xc6430d83e90226 0x3c4248aef159e 0xd9427f8098801f 0x23342c18161046a) (w 0x68444988db00a6 0x23fa017c6b5005e 0xbe35a802f0366 0x1f4c10384f50049)) (q (w 0x14c466836515ea 0x3c11a848d006f 0x161435a88db0d66 0x161404c400f805e) (w 0x8d41b284ff092e 0x10dc04b85fa809b 0x115c2a585cb01d2 0x2c6409585bd164a)))))) (q (q (q (q (q (w 0x1edc008853f06be 0x1f4c10589e908fe 0x10ec01981df0222 0x14c4668497009a) (w 0x190446d80090c72 0x3c0d988ff0b0a 0x2c01781b311fe 0x2600081790d6a)) (q (w 0x2e2468585006d 0x2c47f80530129 0x1ad40bc823511b6 0x1394002400b8002) (w 0x2332007c5d510ae 0xde46d802f80a6 0x30439d80f70bc9 0xe2c01981df0fbe))) (q (q (w 0x32026c8ff0c82 0x10ec0338ba101e2 0x27a4078800480c7 0x175427280630876) (w 0xde46d8037009a 0x2c01b8497005d 0x40bc86b511b6 0x162c4fb400b8012)) (q (w 0x198c56c8527000a 0x111c11985d509ca 0xc5c0e38130805f 0x16c405402f805e) (w 0x17ec0cb842503b2 0x1542de808b119a 0x185430e8527000a 0xfd427286a70d56)))) (q (q (q (w 0x17bc14c8040806f 0x212419488cd05d6 0x186c173801f0b7a 0x27141f1882b000a) (w 0x15b42b8860d06be 0xdc2e585dd0bb6 0x1edc18185e501ee 0x4d439d871512a6)) (q (w 0x6dc3ef87d50fa6 0xbc47f85850a9a 0x241c019864504da 0x111c11980fb0926) (w 0x40bc86b50016 0x14c055400b8012 0xbe2178150803f 0x30201bc00b01b1))) (q (q (w 0xe541b2801700ce 0x2fbc57a87dd0ed2 0x23fc02b806900da 0x10635a88cd092e) (w 0x40402081cd0375 0x33c01785810352 0x7c020404d8342 0x7bc2fb80710baa)) (q (w 0x68435a8229009a 0x2bd200fc1a10576 0xa4c062404182e2 0xcc00f8221009b) (w 0x5e401b80090016 0x7340e0401f8002 0x4040388803001e 0x6940da400f8342))))) (q (q (q (q (w 0x2ac0e6821f032e 0x3c41580d70926 0x3e0d080cf005e 0x2724002852702ad) (w 0x17540d489f709ca 0x236c119804d001e 0xcc067802f003e 0x5e4004800b0342)) (q (w 0x21a002c0010d6a 0xcdc004c96903b6 0x6a4223800b8b76 0x16a40da400f8342) (w 0x3c0d481a1006a 0xb4c1a08240801f 0x1f544a981ff08a6 0xeb410f8af5032e))) (q (q (w 0xef4108401f85fa 0x40403881c10b76 0xcc0b684c3003e 0x7e066882d0342) (w 0x6bc01d80f70285 0xde02381bb002a 0x3842078a6113e9 0x1a40368015101a)) (q (w 0x1cec3b4803700ae 0x233c57a87df0fba 0x18d40b08053075a 0x3c00f803511ba) (w 0x3e01982fd0342 0xeb40db82170269 0x237413880531202 0x20b200fc033006a)))) (q (q (q (w 0xde16982f90766 0x240406183030651 0x1cec22380b30012 0x1f7c01986d1006e) (w 0xdcc007801f15ea 0x1acc00282fd00b2 0x2cc00540098002 0x242c085851202)) (q (w 0x3c17e801f088e 0x1acc002805906e6 0x162c00540018002 0x6dc43340058166) (w 0x1f4c3db87df0e76 0x4400980148013 0xb04000400b801a 0x13842838008801b))) (q (q (w 0x263ef873b061a 0x2a007c58b0fd9 0x4008c27b0416 0x20ea009c00102a6) (w 0x5c429801d007a 0x54c008401f8002 0xc64084801f0023 0x406283030526)) (w 0x6f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1835129),(1,1013427577661497477),(2,16980435156),(3,262469282558110257122470051844),(4,7647018130938571267433146859462687),(5,14631420108),(6,2072697),(7,130857387696333),(8,1148544363917926600),(9,1148544363246715001),(10,9798992004),(11,14362288214),(12,17114832936),(13,20771337587460436872602564454535913501),(14,123703179010133),(15,529902417261991597755463090229),(16,7261949422343466637973225424478281),(17,1405457129670859441210480731445775426572052391201304682754403050291205),(18,124825391341390493196558377),(19,17114833097),(21,1117010915222388856),(23,1148556455189905461),(25,52),(26,139649050722388),(27,77077507457579596567191592),(28,1116980128896811128),(30,36573843362474464247193631),(31,3457034754752242050241584981622446871776829460),(32,4464580488581496610852),(33,126457260597391),(34,118211795296391),(35,118211795378312),(36,77077581276089340503916584),(37,67),(41,1745097),(42,13758963888),(46,134155519828125),(47,7047444451863477420164),(48,9195020328),(54,9731907624),(56,13490004008),(57,97317987336233),(58,14295277608),(62,1135030815384264860),(63,77078171598925696362324088),(64,76775940144009390456496213),(65,13758963848),(66,6383285104566225485957),(68,13208337187767704928297),(70,389300641935207681905832873525591345864708),(71,130855843791021),(72,389300641935232441916208542080267184160785),(73,9039760383413524357277),(74,140203236442312),(77,2072735),(80,62871743390167550533894278),(81,15101296785),(84,860283745827127432),(86,762603103169222970812085280774),(87,140203236532425),(89,2072753),(91,10067435560),(92,129756265242800),(93,540424893010434364458247192645979915853830),(94,140202632405182),(95,9150598493085333971064),(96,8486470664937689759878),(97,1396172513494868009),(98,1556520),(99,17114456223),(100,7748474770410060284051),(101,170161290184098419232600267205640393580567),(102,16979828776),(103,17114202269),(104,309517049491786097645614063637),(106,1148545463832207567),(109,9371981941067564523573),(111,15237433991633412866079),(114,1098996520873787525),(115,968384431340560504),(117,1013430326977355949),(119,110514207752337),(120,127008224485581),(121,812120101421584147895967621137),(122,16980386007),(125,8322211925),(128,15638011944),(130,12617996333166656823303),(131,628950012780187052896496631943),(132,77077322990138862961893481),(134,136347965464663),(139,1117015317967151224),(144,129757339050160),(146,36573843389496613445025814),(150,1396182409099517974),(151,17114603727),(156,139650795937950),(157,140202833830101),(159,1135043454063018081),(160,140202833797321),(161,1396182408495415318),(165,140204511649982),(166,1135011021624147996),(171,9408879931164873572486),(172,119860257423493),(173,1044958822098591880),(175,3210116308882205958173),(176,14429511720),(178,134155586871497),(179,11437512777946494132231),(180,1387177410411536413),(181,118210990080135),(182,9371648620261259255829),(185,930968692939049412469025316893),(186,6287809446716622969688733140688914),(191,11879686184),(196,257522661258232982506991566870),(197,131406069620886),(198,1950106471568416799),(200,140203236532443),(201,15101313169),(202,11879702568),(207,2072766),(208,1450024),(209,11611185192),(210,1908776),(211,93701123002020393180897321),(212,15638257704),(214,774709854475821097),(218,1044931881714614312),(221,792724804889280552),(223,123709756727446),(224,1044931881714384936),(225,9372081023007809544297),(229,74961592138863465278144584),(233,15101288649),(234,9408956492908697215096),(237,16980189372),(238,114362699792424),(239,13872496543861586862121),(240,17114046504),(241,9298019304593834606645),(242,15101173800),(245,15680655811084628074534),(247,1044931881580167208),(248,4686017987457648877599),(252,2072801),(253,1148544913673674942),(254,9408956492909435781240),(255,126033911292098154500366356),(258,169334790389813),(259,113950667338012690381062185),(261,1148544363515273416),(263,127557107785901),(264,76775497453693314379677870),(266,11363757328498919055401),(269,127557309030589),(270,1040455223410761924),(279,9408979024645091754056),(280,28413003779759009400406038),(281,138552828133500),(283,5030587289350263811487800436637816),(284,127007486189744),(289,13758963876),(296,9408956494009484279928),(297,8265145769249046364316),(301,70126184053354924594503879),(304,123709488210079),(314,15975416329177034686484),(319,6937198167393267421107041015103510),(322,140202431144086),(323,1013428127484412063),(329,17114325164),(337,1040449725718405255),(340,123709756711071),(347,12617875615),(348,1116979577060253719),(350,1040449725382860933),(351,126458199482487),(354,15101288656),(360,1022421581635739802),(364,9371959417022582866041),(368,68010121097625910757654649),(371,12685000861),(377,8486515701484524347494),(378,1396163717200519199),(379,16980345005),(381,3481929),(383,11812462749),(384,9298010295745312423989),(389,1144024264904482888),(392,1540255),(397,1148539962448511135),(399,1098995421161267333),(410,139104865665144),(413,999917327528222874),(419,16980091054),(420,15101313229),(424,1008927826794635420),(435,4259615216634865371870020713575019373090258988),(440,127007486189734),(450,1148544912935469256),(455,108210298305266003730644999),(457,110511455912069),(461,8597218684474540343433),(469,123709488169119),(471,17114300561),(472,128108607766600),(473,1387155418501259293),(487,140200350531743),(488,1117015866312695895),(489,1148557008100360405),(502,103366958029716727928602697),(507,17114579116),(525,15503909071),(529,14429708424),(532,32039670540121858879045636),(535,1135011021691519029),(546,70126220901799928511668391),(559,711654512695975969),(560,1139540462862508180),(562,623995532539951397781544075397),(563,139652339015799),(577,9408852905719624155286),(588,16980189245),(590,140204712845519),(591,262463237744544753136515039236),(596,37782178881774034973245469),(601,954848892909838389),(602,127008023060627),(604,117111881113734),(616,123708548628616),(620,9335169515514481582200),(626,140203706245335),(629,940906369503238031822543355964),(630,15101239501),(638,9150598491986426708088),(642,1540282755513507859),(644,9335169515514951745656),(649,1144050652847808599),(671,119861063303365),(680,954875284611965065),(683,129757942939812),(686,421971238626495623837598853285389619216388),(691,31133086873886977241194518),(693,8486470663288422318228),(715,76170628670473785577144476),(724,16979984551),(730,1523889),(732,123709756727509),(739,123709488152735),(744,886433078138501684234828963881),(753,9372008966515297222862),(754,11437512807084357656598),(755,1144045712428351662),(757,120410952949910),(781,140202162249885),(784,1302685),(812,16980590812),(817,17114652849),(833,140202632011933),(865,124824616379946375282081811),(866,1823994134176776196),(868,3514711),(871,3514653),(872,3547445),(887,1866130252360779871084523250941964),(888,139104663568468),(889,3547421),(890,3383583),(891,3514655),(906,3547433),(910,1819512527466643500),(912,140200350310545),(925,3547447),(930,16980222109),(945,124523196739434889154707464),(950,16980336853),(951,14610298737421724516418),(959,15385134061506068627509),(960,3514709),(979,3514721),(987,3383655),(1000,127008694149255),(1010,1117012568181407864),(1013,3416445),(1016,3383679),(1025,1148545462221480112),(1027,123709957972125),(1043,1148544912062988454),(1047,139103322054813),(1065,963886881912594521),(1067,140203236368585),(1101,110510986133639),(1103,114358941221000),(1104,17114833084),(1108,123709353959581),(1110,3210012724991264808980),(1115,1116972980930379896),(1166,3383639),(1167,3383607),(1169,140203706269907),(1174,1396163717401845791),(1185,1148505326489878670),(1193,3416405),(1200,15101296841),(1204,16980345020),(1207,140203773083820),(1214,17114202271),(1218,139654620700759),(1222,3416373),(1232,1144019321397502110),(1233,14429520007),(1250,102762273731957281459183645),(1268,118211594543254),(1270,139102651064477),(1275,130857454641328),(1288,292182262422707962826025254932),(1300,15101255887),(1301,123709018448029),(1302,15101173917),(1303,123709958086813),(1304,123709756727453),(1315,1035937873579024425),(1319,16980590780),(1320,1135023662853726292),(1321,1135017065783959624),(1329,140204511650014),(1372,140200350449823),(1386,1148545463832150192),(1388,140203236507838),(1402,206716307046488),(1412,106393183302011025042898976),(1413,1117012568382709880),(1425,140204712829133),(1429,140202431144134),(1431,1148544913740734662),(1432,16644751479),(1433,62871669684270893469147278),(1446,127557309145264),(1447,249),(1454,13490184327),(1481,15101313225),(1486,1098999269653364869),(1498,140202833731774),(1499,140202833797328),(1506,123709488226505),(1513,120960574963860),(1514,1116979029250982008),(1519,140202833682591),(1548,626471413061271037147977580700),(1555,139653412757623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x81c081851f1075 0x9b446083650ace 0xbcc429801d0cae 0x291c0098017057e) (w 0x23a009c001006e 0xca01bc4170bb6 0x4bc00540138026 0x13b409d800a8077)) (q (w 0x40098bb5009b 0x99401b804c80af 0x4c00080570526 0x27dc20b800a8027) (w 0x6440d481a115aa 0x145c1c240378baa 0x40098ad903f6 0x15fc027848280af))) (q (q (w 0x18742ea892302ae 0x17ea027c51714c6 0x2c02cc4210b8a 0x99400f804f06fe) (w 0xa4c18c83170212 0x40c880570606 0x7e01980130baa 0x7ec027c4ed0015)) (q (w 0x64401d40578322 0x99402c80010026 0x175400f80570526 0x70a009c0010026) (w 0x212200fc013001a 0x2648988ff0012 0x2374416801b1095 0x3400486af1216)))) (q (q (q (w 0x6e61386570096 0x195c00680090616 0xcec0098c27003e 0xb6435782328013) (w 0x237201dc00d0002 0x233a02bc00d14a2 0x166009800d14a6 0x2c51784ab0011)) (q (w 0x451485430692 0x4c02b84950076 0x2619581a100b2 0x23fc424830d0185) (w 0x32c2f240639226 0x1abc48589011096 0x77c3ef873b00c6 0x40048519018a))) (q (q (w 0x118c00f8c27001a 0x4c02b84950076 0x28bc180400980b2 0xeac163800b0272) (w 0x41968a290692 0x684009803b001a 0x5ea033c00900cb 0x6c2e3810f0086)) (q (w 0xd240058a2f0956 0xec00f8a290a86 0x1640098057092a 0xc0200dc00100ce) (w 0xcb42a482c709c6 0x146409c800d0342 0x143c00584210012 0x4c01d801b0a2a))))) (q (q (q (q (w 0x1abc0d340438002 0x77c3ef873b00c6 0xc0c00d85190086 0xec02b84950012) (w 0x309c02c800d0002 0x143c02740098026 0x133c005401b8a2a 0x151c2768543082e)) (q (w 0x1b44102811c8087 0x2bd409287df01ee 0x24021800080c7 0x30c34d802080cf) (w 0xfb2010c91311fe 0x1abc48083650112 0x1cec48e87b70042 0x123c57a87df0fa6))) (q (q (w 0x7c02c8013001a 0x8400d80168043 0x13d40048001018a 0xb4c031406980ce) (w 0x123c01081a1065a 0x1a4181801b002e 0x4004806709ea 0x26019801f00b2)) (q (w 0x6e51485b9009d 0x1084005850f00c9 0x684196832b0436 0xec00480010352) (w 0xecc0a6401f8026 0xc9c19582d304ba 0x12540ef87df0da2 0x244c31f805900ae)))) (q (q (q (w 0x3401d8a29003e 0xfa010c0130002 0x2124271882b01ae 0x2c21082610a92) (w 0xc0c09680f7037e 0x1cec483804b0042 0x7c0ef87df0da2 0x1254000803b1452)) (q (w 0x244c31f805900ae 0xc02010c013001a 0x2c31c80eb00ba 0xcac163821b082e) (w 0x240d481a1065a 0xfe000800d09da 0x13e154851d0015 0x162402781f11091))) (q (q (w 0x13b400b848f007e 0x244c01080430036 0x40098059001a 0x28c4516800a801b) (w 0x1f540b940219452 0x5b416f84cb03fe 0x7c2c48021105a 0xec02b8a29092a)) (q (w 0x1abc000801300b2 0x2684195401f801a 0x6a40d0832d036a 0xfe02184ed009e) (w 0x10405680231059 0xc240ba849f0c12 0x414282821508da 0x40c01e80df05ea)))))) (q (q (q (q (q (w 0x1f542c4890b04da 0x24743ef86d10e76 0xfc24781df0fa6 0x5c233804f1096) (w 0x6c276803509ea 0x1abc00f84470086 0x4c000804b001a 0xcc004855f00b2)) (q (w 0x40412d81dc8013 0x5042138b93015e 0x1cda006c0010012 0x1614081814303d6) (w 0xbcc41d82e1036e 0x2bc5ef81d30a36 0x50400b801d1726 0x36000800d0012))) (q (q (w 0x4e5c9851b0099 0x3600680090002 0xb142a483e50015 0x166c2f14017978a) (w 0x152400583df043a 0xec5e28017058a 0x340048001084e 0x6019800900a6)) (q (w 0x200c02a80490015 0x1342004c1010342 0x36080807102b6 0x175427280d50015) (w 0x2ec3b7401793ee 0x9b410a401d89f2 0x644007800a803f 0x18e4072400f8baa)))) (q (q (q (w 0xd607680148047 0x13a401dc0e917a5 0xfe0d28b4c807b 0x1061e98b2303f9) (w 0x12620d80f10fc9 0xbdc3a281fd07ed 0x14fc01589e88097 0x130c46c8b9d08ae)) (q (w 0xbe430f86751052 0x12dc31989690cb2 0xea026c8f3121e 0x131446c88290876) (w 0x12dc479804d0982 0x132c00d88d88077 0x13601d80f5121e 0xec02680211051))) (q (q (w 0x1424020403b969e 0x149c05e4041893a 0x2e4090847a809b 0x25a452784d90c3e) (w 0x13e17c85bb0166 0x15e2ab855103dd 0x30410584650055 0x3b401140598876)) (q (w 0x11c18f80148047 0x2364378843b02c2 0x149c0e5401580e2 0x139c1ab8456808f) (w 0x120408b85fa80c7 0xac05c84610316 0x8c05985bb0972 0x18c3f2809b020e))))) (q (q (q (q (w 0x10ec34b86f10eda 0x8e479813f11b2 0xf5403c860906cd 0x114c4e28129024e) (w 0x254c3f8814f02aa 0x1eac3d187a10de6 0x124406b840f0a76 0x17a031c501030a)) (q (w 0x4640dd83470062 0x1b42d4819f065a 0xb405440318342 0xcb401581bb068e) (w 0x1b401885a9033e 0xd142ae402d8342 0xa3422981bd01f2 0x1b444a982af0562))) (q (q (w 0xb543d587a30e76 0x103c031853b05b6 0x1404186802d1012 0xec04d8847030a) (w 0x193c13688b51206 0x23cc248882901ae 0x10a2018c8f3027e 0x18341c7856f06c6)) (q (w 0x114c4e283450686 0x1cd43dc872f0f02 0x193c13681ff0766 0xc9202fc49101ae) (w 0xf642fd85e70496 0x16ec4b48c1906a2 0x243a031c6330166 0x17c169806305be)))) (q (q (q (w 0x111c01881b70b0e 0x240c01d86970046 0x23f447988cb1052 0x16402289a28047) (w 0x8c48880410c72 0x7bc03081cc8063 0x2c2401f4041836a 0x1cbc27a81fd0f4e)) (q (w 0x65c0d1828f07ee 0x9b401d81a50082 0x243c01782df0342 0x25f442381850032) (w 0x124441480d70342 0xb7c450890e8033 0x6dc2c3805f05a6 0x244401888d90032))) (q (q (w 0x240c01d88fd0046 0x6647988cb1052 0x122011c4470009 0x8e01188d90eda) (w 0xbe03c8077093d 0x162c2ea8663002d 0x8c48786b11222 0x78a00bc8f30032)) (q (w 0xcac143832d0272 0x6651480f50342 0xc3434d85d1108d 0x1c9c48f87b70186) (w 0x232c00c85870766 0x6c46c882905be 0x243c008891111fa 0x165a008c01701ea))))))) (q (q (q (q (q (q (w 0x146408782610bd6 0x13d41a4401981ea 0x6fc2e5800b0d46 0xac40d780f70af2) (w 0x64423830d055e 0x162c48886650c96 0x247c3f8854f001e 0x4413683b30e4e)) (q (w 0x28a400d82df11b2 0x20a400b80f5121e 0x1c7411581cc8017 0x49c08f86c50966) (w 0x53c07b80ff01f2 0x1dc37a86cf0122 0x1c9c397807900f6 0x1264136828f0dde))) (q (q (w 0xb422380d71012 0xc34358890f002a 0x70448188b50076 0x4040d081ef032e) (w 0x24442808829030a 0x2c0388423108e 0x2a004c00b0012 0x604423400f80a6)) (q (w 0x30c2f2830d01ee 0x196448f84ab04a6 0x92c1d986750e4e 0x1541698b0b049a) (w 0x76c2ff85f70422 0x23642cd80b30b76 0x191c0058829001e 0x23cc00488fd1222)))) (q (q (q (w 0x4648888f3027e 0x90c04180290359 0x13414287e5041e 0x30c2f2830301ee) (w 0x243c0b48727123e 0x3c46c859b004e 0x20a400480110c9e 0x2647e88f30016)) (q (w 0x10ec31a831f116d 0x243c00284b50546 0x2447989110d62 0x2c2c222400f8016) (w 0x2cbc4138b2b0c46 0x242c98379001e 0x36c3f240098016 0x2c00481d31452))) (q (q (w 0x2c0048427176e 0x1f4415e88b6801f 0x24213800f096a 0x33409f40098016) (w 0x33c488400b8012 0x2e00481a10016 0x24358804f121d 0x127426c804a801f)) (q (w 0xda41b1801c8023 0x3cc1ca853b0686 0x1ce44a982fb0f4e 0x16c2c387350e6e) (w 0x1a00ac187081e 0x1b440ec801f0336 0x3e429d87ab0e2a 0x30c2f2816702de))))) (q (q (q (q (w 0x16c2078187002a 0x193c13681b70b0e 0x202413480ce800f 0x2141fb4007800e) (w 0x7f4085802b002b 0x3a421d803d0ad6 0x124400340178c36 0x44487801711b2)) (q (w 0x3c488861b108e 0x22d401d84630016 0x232c47e80091206 0x3c479400791e6) (w 0x39c004400b9222 0x27dc107896e801f 0x110c064839b0b6a 0x3c0b5811b116e))) (q (q (w 0x11c14283930fca 0x1c004800b0716 0x5642908014801f 0x4440158bd500d6) (w 0x2c30d800f0216 0x2401080070012 0x1c4f68004800f 0x198c06740058012)) (q (w 0x2400386b11222 0x844798005121e 0x5fc15b40058012 0x2d3c002400785fe) (w 0x264038236800b 0x243a005c40709f9 0xcd2007c005066a 0x6dc0c44011800a)))) (q (q (q (w 0x654173401584da 0x239a003c2ff000e 0x25f400bc0050a26 0x89c14940198342) (w 0x20241d7889f0656 0x1e8429d840b081e 0x25447e827f123a 0x239c1e888cb0342)) (q (w 0x1754275401b8a6a 0x11b447e86090352 0x1e843f5891d04fe 0x2cc4207853b0f46) (w 0x5c00d806d1012 0x232c0d084c5030a 0x211c27f853507a2 0x6e00288e70032))) (q (q (w 0x6c41481e10a25 0x144a00dc00511ce 0x9d4508401d92fa 0x12144e280d70f06) (w 0x131402988d90866 0x13fc00b81e11052 0x7bc0cb801d108e 0x68400d80710202)) (q (w 0x6e007800511ce 0x23f200ec05311b1 0x8e2b38021812a 0x232c00288e704da) (w 0xd942c38014804f 0x1447383d11196 0x9c48840158a6a 0x1447383d1021a)))))) (q (q (q (q (q (w 0x12a400e40278a6a 0x1884414802984da 0x1447384ff108e 0x10cc00e402b804e) (w 0x1447381b70462 0xa4473402d84da 0x9c3108829000a 0xac01688fc8053)) (q (w 0x6343d5402d804e 0x13140a5853b0606 0x10ac414845f0cf2 0x200c06787e50816) (w 0xec4331885715aa 0x24440148847005a 0x14473802b021a 0x72014c0270716))) (q (q (w 0x6c0138029090a 0x6e00288e7001e 0x211c002810311cd 0x1d8a00cc01b0032) (w 0x16c1b28587004a 0x5f427a801d881e 0x198c40482c911fa 0xc6418882690b6a)) (q (w 0x40c423801712fa 0x239c1e888cb01ee 0x6400d8535000a 0x250c5ae809c8033) (w 0x9a42da825d0592 0xae44be80c70622 0x6c07b8019002e 0x211a00cc00511ce)))) (q (q (q (w 0x6e27a84ff0d06 0x198c404801d11f9 0x8200ecab90e42 0x744238103002a) (w 0xb7c41481e10036 0x232c1e88017001e 0xb4c29a800511ce 0x34411840158032)) (q (w 0x5940ea401d9422 0x4cc04982d10636 0xf3c18c826504ba 0x40c00e40219572) (w 0x12142608021108e 0x9b402988d90866 0x5c0f0801b1662 0x5400782df1052))) (q (q (w 0x239c481801905a6 0x38401a400f800a 0x1d401c80b7023a 0x17430c8bd2802b) (w 0x23cc00bc4df01d2 0x6e0f080808033 0x540f281a500ad 0x884114800d0272)) (q (w 0x7e419582c70602 0x3c47981a1065a 0xdc0d28040802b 0x10bc1808221002a) (w 0xcb419582c703f2 0x5600788f30342 0x64003801b11b1 0x14473800d002a))))) (q (q (q (q (w 0x2cca003c00f11e6 0x10b4051808f0016 0x1a8c40485cb04d2 0x1bdc3fb801f011a) (w 0x1ce439d80d3131a 0xc3449688ad0e6a 0x13d405f88470206 0x243c021866505be)) (q (w 0x240c45a81f909da 0x23cc003800511ce 0x2cc4005c829001e 0x3c4798017000a) (w 0x13b41288042801b 0x34488800f11e6 0x20a43108080801b 0x23cc46584870952))) (q (q (w 0x236407d826d001e 0x5600288e7001a 0x147c18c80c70011 0x232c24380228013) (w 0x239c00688d904da 0x5e00a8007000a 0x3dc0818009108d 0x121c2548829002e)) (q (w 0x236407d826d1196 0x23cc00288e7001a 0x64a004c015001e 0x6b2006c4ed04a2) (w 0xc2cd8243041e 0x240038b93017e 0xe002800f11e6 0x74c299800b00f9)))) (q (q (q (w 0x240018b930022 0x2614488800f11e6 0x23ca001c00511ce 0x2e004800f1726) (w 0x109c0058a2b017d 0x2400788f30006 0xdc403982388017 0x1a8c2b288fd0fa2)) (q (w 0x1dfc36487f708e6 0x10cc39a87390e76 0x2364081830d125a 0x2e4c0e988a90a66) (w 0x199400588470a16 0x1c001882f121e 0x2444004800f11e6 0xe00288e7130a))) (q (q (w 0x1b3c159802f02a9 0x1cbc182891f0d86 0x132c0b4815f0e4e 0xb7c46c843301ae) (w 0x40c0fc890f0026 0x240c45a8b3104da 0x23cc003800511ce 0x60c0018009001e)) (q (w 0x240018bdf108e 0x16414800f11e6 0x3bc25980511135 0x9441f383df0142) (w 0x25840c9822f00fa 0x14404806f001a 0x245ef84270716 0x1600788f30006)))))))) (q (w 0x144b0807f1725 0x3c47980090006 0x198001169e 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3904,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R u57 Z2919 57)⟩,⟨⟨Z284,Z4033,Z284,Z284⟩,Z1293,(R (R Z2221 u108 108) u123 123),(R u64 Z3162 64)⟩,⟨⟨Z530,Z4153,Z530,Z530⟩,Z1551,Z2392,Z3488⟩,⟨Z776,Z1809,Z2647,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨⟨(R Z352 u69 69),Z4082,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1337 u92 92),(R u37 Z2296 37),Z3231⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u96 Z1634 96),Z2420,Z3543⟩,⟨Z921,(R Z1866 u108 108),(R u120 Z2690 120),Z3758⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1158 85),(R u121 Z2102 121),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1462 21),Z2341,Z3322⟩,⟨(R Z666 u69 69),Z1712,(R (R Z2483 u80 80) u108 108),Z3601⟩,⟨Z968,(R u101 Z1895 101),(R u120 Z2793 120),Z3813⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4006,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1221 120),(R Z2169 u108 108),(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128)⟩,⟨⟨(R u76 Z489 76),Z4126,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1520,Z2369,Z3401⟩,⟨(R Z723 u80 80),Z1770,Z2595,Z3651⟩,⟨Z1022,(R u101 Z1937 101),Z2849,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨⟨(R Z296 u69 69),Z4039,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1310 u28 28) u58 58),Z2226,Z3194⟩,⟨⟨(R u76 Z539 76),Z4159,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u27 Z1570 27),Z2400,Z3496⟩,⟨Z792,Z1817,Z2667,Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3958,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),Z2055,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z400 u80 80),Z4086,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u27 Z1355 27),(R u101 Z2310 101),(R (R Z3260 u123 123) u128 128)⟩,⟨Z622,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2426,Z3564⟩,⟨(R u114 Z927 114),(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),Z2135,(R u57 Z3011 57)⟩,⟨⟨Z455,Z4109,Z455,Z455⟩,(R u85 Z1481 85),Z2347,Z3328⟩,⟨Z680,(R Z1737 u50 50),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3613⟩,⟨(R (R Z984 u81 81) u91 91),(R u101 (R Z1904 u69 69) 101),(R u114 Z2797 114),Z3830⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4017,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 (R u96 Z1228 96) 120),Z2191,(R u57 Z3112 57)⟩,⟨⟨(R u76 Z498 76),Z4131,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u96 Z1530 96),Z2373,Z3427⟩,⟨Z730,Z1775,Z2613,Z3658⟩,⟨(R Z1037 u92 92),Z1957,(R u120 Z2888 120),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),(R Z2035 u56 56),(R u57 Z2928 57)⟩,⟨⟨Z309,Z4044,Z309,Z309⟩,(R (R Z1314 u28 28) u58 58),Z2234,(R Z3207 u128 128)⟩,⟨⟨(R u76 Z547 76),Z4166,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1582 96),Z2411,Z3512⟩,⟨(R u21 (R u1 Z842 1) 21),Z1839,(R u120 Z2678 120),Z3742⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3963,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),Z2064,(R u121 Z2976 121)⟩,⟨⟨(R Z405 u80 80),Z4093,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R u27 Z1364 27) u28 28),(R u101 Z2320 101),(R u64 Z3267 64)⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),Z2432,Z3570⟩,⟨(R u27 Z941 27),(R u37 Z1880 37),(R u101 (R u85 Z2742 85) 101),Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3989,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R Z2142 u58 58),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,Z1496,Z2358,Z3339⟩,⟨Z695,(R u114 Z1752 114),(R u114 Z2583 114),Z3637⟩,⟨Z992,(R u37 Z1910 37),(R Z2829 u56 56),Z3854⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4023,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 Z1245 57),Z2195,Z3129⟩,⟨⟨Z503,Z4136,Z503,Z503⟩,(R u96 Z1538 96),Z2379,Z3456⟩,⟨Z747,Z1788,Z2619,Z3666⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),(R u120 Z2898 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),Z2046,(R u121 Z2933 121)⟩,⟨⟨Z343,Z4049,Z343,Z343⟩,Z1333,(R u37 Z2278 37),(R u64 Z3215 64)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u96 Z1589 96),Z2415,Z3519⟩,⟨Z894,Z1845,(R u120 (R u114 Z2684 114) 120),Z3752⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3969,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1145 21),(R u57 Z2080 57),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z429,Z4099,Z429,Z429⟩,(R u21 Z1449 21),Z2330,Z3317⟩,⟨Z651,(R u101 (R u65 Z1692 65) 101),(R u64 Z2443 64),Z3578⟩,⟨Z946,(R u101 Z1890 101),(R (R Z2776 u50 50) u56 56),Z3786⟩⟩,⟨⟨⟨Z151,Z3997,Z151,Z151⟩,(R u120 Z1215 120),(R Z2165 u108 108),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z479,Z4121,Z479,Z479⟩,Z1510,Z2365,Z3375⟩,⟨Z707,Z1756,(R u114 Z2591 114),Z3644⟩,⟨(R Z1013 u28 28),(R u101 Z1933 101),(R u120 Z2839 120),Z3861⟩⟩,⟨⟨⟨Z261,Z4028,Z261,Z261⟩,(R u121 Z1271 121),Z2214,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z524 27),Z4148,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u96 Z1542 96),Z2386,Z3467⟩,⟨(R Z771 u80 80),Z1799,(R Z2642 u123 123),Z3690⟩,⟨(R u21 Z1053 21),(R u101 Z1985 101),(R u120 Z2908 120),Z3892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3905,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u57 Z2921 57)⟩,⟨⟨Z288,Z4036,Z288,Z288⟩,Z1294,(R Z2222 u123 123),Z3168⟩,⟨⟨(R u27 Z531 27),Z4156,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1553,Z2394,Z3489⟩,⟨Z779,Z1811,Z2655,Z3715⟩⟩,⟨⟨⟨Z61,Z3954,Z61,Z61⟩,(R u85 Z1108 85),Z2052,(R u121 Z2942 121)⟩,⟨⟨Z370,Z4083,Z370,Z370⟩,(R Z1338 u92 92),Z2299,Z3237⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2421,Z3545⟩,⟨(R u114 Z922 114),(R Z1868 u108 108),(R u120 Z2691 120),Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3975,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1467 21),Z2342,Z3323⟩,⟨(R Z668 u69 69),Z1723,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3604⟩,⟨Z969,(R u101 Z1896 101),(R u120 Z2794 120),Z3820⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4011,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u96 Z1222 96),Z2170,Z3105⟩,⟨⟨Z495,Z4127,Z495,Z495⟩,(R Z1524 u32 32),Z2370,Z3408⟩,⟨Z724,Z1771,Z2604,Z3652⟩,⟨Z1027,(R u101 Z1938 101),Z2850,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z2011,(R u57 Z2925 57)⟩,⟨⟨(R Z298 u69 69),Z4040,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1311 u28 28) u58 58),Z2228,Z3204⟩,⟨⟨(R u76 Z542 76),Z4160,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u27 Z1571 27),Z2401,Z3505⟩,⟨(R (R Z800 u12 12) u32 32),Z1818,(R u120 (R u114 Z2674 114) 120),Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u120 Z2056 120),(R u121 Z2973 121)⟩,⟨⟨(R Z401 u80 80),Z4089,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u27 Z1358 27),(R u101 Z2311 101),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z640 u5 5),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2427,Z3566⟩,⟨(R u114 Z929 114),(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37),Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3980,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R Z2138 u58 58),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,(R u85 Z1487 85),Z2348,Z3330⟩,⟨Z681,Z1749,Z2488,Z3620⟩,⟨(R (R Z986 u81 81) u91 91),Z1905,Z2806,Z3833⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4020,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1235,Z2192,(R u57 Z3117 57)⟩,⟨⟨(R u76 Z499 76),Z4132,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1532,Z2374,Z3446⟩,⟨Z736,Z1782,Z2615,Z3661⟩,⟨Z1038,(R u37 Z1959 37),(R u120 Z2889 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),Z2042,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z326 u5 5),Z4045,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1320,Z2235,(R Z3208 u128 128)⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,(R u96 Z1583 96),Z2412,Z3514⟩,⟨(R u21 (R u1 Z847 1) 21),Z1842,(R u120 Z2679 120),Z3745⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3964,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R u57 Z2067 57),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u1 Z408 1),Z4094,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R u27 Z1365 27) u28 28),(R u101 Z2322 101),(R u64 Z3270 64)⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),Z2434,Z3572⟩,⟨Z943,(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101),Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1194,(R Z2143 u58 58),Z3052⟩,⟨⟨Z476,Z4115,Z476,Z476⟩,Z1500,Z2359,Z3341⟩,⟨Z696,Z1753,(R u114 Z2588 114),Z3639⟩,⟨Z993,(R u37 Z1911 37),(R Z2830 u56 56),Z3858⟩⟩,⟨⟨⟨Z190,Z4024,Z190,Z190⟩,(R u57 (R u27 Z1248 27) 57),Z2196,(R u121 Z3132 121)⟩,⟨⟨Z505,Z4138,Z505,Z505⟩,(R u96 Z1539 96),Z2380,Z3458⟩,⟨Z748,Z1791,Z2626,Z3668⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),(R u120 Z2904 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3949,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1104 85),(R u120 Z2047 120),(R u121 Z2934 121)⟩,⟨⟨Z344,Z4079,Z344,Z344⟩,Z1334,(R u37 Z2284 37),(R u64 Z3220 64)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1595,Z2416,Z3521⟩,⟨Z897,Z1854,(R u120 (R u114 Z2685 114) 120),Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3970,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,(R u121 Z2093 121),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1452 21),Z2335,Z3318⟩,⟨Z654,(R u101 (R u65 Z1698 65) 101),Z2457,Z3579⟩,⟨(R u27 Z954 27),(R u101 Z1891 101),(R u120 (R u114 Z2790 114) 120),Z3789⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,(R u96 Z1216 96),(R Z2166 u108 108),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z480 u12 12),Z4122,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1517,Z2366,Z3384⟩,⟨(R Z718 u80 80),(R u114 Z1758 114),(R u114 Z2592 114),Z3645⟩,⟨(R Z1014 u28 28),(R u101 Z1934 101),(R u120 Z2840 120),Z3862⟩⟩,⟨⟨⟨Z262,Z4029,Z262,Z262⟩,(R u121 Z1280 121),(R (R Z2217 u108 108) u123 123),(R u121 Z3144 121)⟩,⟨⟨Z525,Z4149,Z525,Z525⟩,Z1543,Z2387,Z3469⟩,⟨(R Z772 u80 80),Z1800,(R Z2644 u123 123),Z3707⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R (R u120 Z2909 120) u128 128),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3909,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u57 Z2922 57)⟩,⟨⟨Z290,Z4037,Z290,Z290⟩,Z1296,Z2224,(R u64 Z3174 64)⟩,⟨⟨(R u27 Z532 27),Z4157,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u27 Z1565 27),Z2395,Z3491⟩,⟨Z781,Z1813,Z2656,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u120 Z2053 120),(R u121 Z2943 121)⟩,⟨⟨Z375,Z4084,Z375,Z375⟩,Z1339,(R u101 Z2304 101),(R (R Z3258 u123 123) u128 128)⟩,⟨Z619,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2424,Z3546⟩,⟨(R u114 Z924 114),(R Z1869 u108 108),(R u120 Z2692 120),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3976,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),Z2112,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z447 65),Z4105,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1470,Z2345,Z3325⟩,⟨(R Z669 u69 69),Z1727,(R (R Z2485 u80 80) u128 128),Z3610⟩,⟨Z972,(R u101 Z1898 101),(R u120 Z2795 120),Z3823⟩⟩,⟨⟨⟨Z177,Z4013,Z177,Z177⟩,(R u120 (R u96 Z1223 96) 120),Z2174,(R u57 Z3106 57)⟩,⟨⟨(R u76 Z496 76),Z4128,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u96 Z1527 96),Z2371,Z3412⟩,⟨Z725,Z1773,Z2606,Z3653⟩,⟨Z1034,(R u101 Z1939 101),Z2852,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3917,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),Z2018,(R u57 Z2926 57)⟩,⟨⟨Z305,Z4041,Z305,Z305⟩,(R (R Z1312 u28 28) u58 58),Z2229,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z543 76),Z4161,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u27 Z1572 27),Z2406,Z3508⟩,⟨(R (R Z802 u12 12) u32 32),Z1820,(R u114 Z2676 114),Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3960,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R u120 Z2057 120),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z403 u80 80),Z4090,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R u27 Z1362 27) u28 28),(R u101 Z2313 101),(R Z3263 u123 123)⟩,⟨(R Z642 u5 5),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2428,Z3568⟩,⟨(R Z930 u81 81),(R u37 Z1876 37),(R u37 (R u21 Z2720 21) 37),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3981,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R Z2140 u58 58),(R u57 Z3013 57)⟩,⟨⟨Z465,Z4112,Z465,Z465⟩,(R u85 Z1488 85),Z2353,Z3335⟩,⟨Z692,(R u114 Z1750 114),(R Z2511 u50 50),Z3632⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1906 37),Z2823,Z3835⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4021,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 (R u27 Z1239 27) 57),Z2193,(R u57 Z3118 57)⟩,⟨⟨(R u76 Z500 76),Z4134,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1533,Z2375,Z3449⟩,⟨Z740,Z1785,Z2616,Z3663⟩,⟨(R Z1040 u92 92),(R u37 Z1960 37),(R u120 Z2892 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3944,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1084 21),(R u120 Z2043 120),(R u121 Z2931 121)⟩,⟨⟨Z331,Z4047,Z331,Z331⟩,Z1322,Z2237,(R Z3210 u128 128)⟩,⟨(R Z564 u91 91),(R u96 Z1587 96),Z2413,Z3515⟩,⟨(R u21 (R u1 Z849 1) 21),Z1843,(R u120 Z2680 120),Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1143 21),(R u57 Z2070 57),(R u121 Z2978 121)⟩,⟨⟨(R u1 Z414 1),Z4097,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R u27 Z1366 27) u28 28),Z2325,(R u64 Z3276 64)⟩,⟨Z648,(R u37 (R u1 Z1677 1) 37),Z2435,Z3574⟩,⟨(R u27 Z944 27),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z3774⟩⟩,⟨⟨⟨Z139,Z3993,Z139,Z139⟩,(R (R Z1206 u32 32) u56 56),Z2161,(R u64 Z3058 64)⟩,⟨⟨Z477,Z4117,Z477,Z477⟩,Z1506,Z2361,Z3351⟩,⟨Z697,(R u114 Z1754 114),(R u114 Z2589 114),Z3641⟩,⟨Z1001,(R u37 Z1912 37),(R u120 Z2837 120),Z3859⟩⟩,⟨⟨⟨Z247,Z4025,Z247,Z247⟩,(R u57 (R u27 Z1251 27) 57),Z2207,(R u121 Z3137 121)⟩,⟨⟨Z510,Z4139,Z510,Z510⟩,(R u96 Z1540 96),Z2382,Z3460⟩,⟨Z749,Z1796,Z2630,Z3670⟩,⟨(R u21 Z1049 21),(R u37 Z1972 37),(R (R u120 Z2906 120) u128 128),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3950,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),Z2048,(R u121 Z2939 121)⟩,⟨⟨(R Z349 u69 69),Z4080,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1335 u92 92),(R u37 Z2287 37),(R u64 Z3221 64)⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z1599,Z2417,Z3524⟩,⟨(R Z906 u50 50),Z1857,(R u120 (R u114 Z2686 114) 120),Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3971,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1156 85),(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1456 21),Z2336,Z3319⟩,⟨Z656,(R u101 (R u65 Z1703 65) 101),Z2463,Z3589⟩,⟨(R u27 Z956 27),(R u101 Z1892 101),(R u120 (R u114 Z2791 114) 120),Z3791⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4003,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u120 (R u96 Z1217 96) 120),(R Z2167 u108 108),(R (R (R (R Z3101 u92 92) u108 108) u123 123) u128 128)⟩,⟨⟨(R u76 Z486 76),Z4123,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1518,Z2367,Z3385⟩,⟨(R Z719 u80 80),Z1760,(R u114 Z2593 114),Z3647⟩,⟨(R Z1015 u28 28),(R u101 Z1935 101),(R u120 Z2841 120),Z3863⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4031,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1282 u81 81) u91 91),(R (R Z2219 u108 108) u123 123),Z3158⟩,⟨⟨(R u27 Z528 27),Z4151,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1544,Z2388,Z3470⟩,⟨(R Z773 u80 80),Z1801,(R Z2645 u123 123),Z3708⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R (R u120 Z2910 120) u128 128),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3913,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),(R u101 Z1999 101),(R u57 Z2923 57)⟩,⟨⟨Z291,Z4038,Z291,Z291⟩,Z1305,Z2225,(R Z3183 u58 58)⟩,⟨⟨(R Z534 u12 12),Z4158,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u27 Z1566 27),Z2399,Z3495⟩,⟨Z786,Z1814,Z2657,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3956,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1110 85),(R u120 Z2054 120),(R u121 Z2944 121)⟩,⟨⟨Z377,Z4085,Z377,Z377⟩,(R Z1340 u92 92),(R u101 Z2307 101),(R (R Z3259 u123 123) u128 128)⟩,⟨Z621,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2425,Z3563⟩,⟨(R u114 Z925 114),(R Z1870 u108 108),(R u37 (R u21 Z2710 21) 37),Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2117,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z450 65),Z4107,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1475 85),Z2346,Z3327⟩,⟨(R Z670 u69 69),(R Z1735 u50 50),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3612⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1901 101),(R u114 Z2796 114),Z3825⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4015,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 (R u96 Z1226 96) 120),Z2188,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z497 76),Z4130,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u96 Z1529 96),Z2372,Z3415⟩,⟨Z727,Z1774,Z2607,Z3656⟩,⟨(R Z1036 u92 92),(R u101 Z1940 101),Z2858,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),Z2029,(R u57 Z2927 57)⟩,⟨⟨Z308,Z4043,Z308,Z308⟩,(R Z1313 u58 58),Z2231,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z545 76),Z4165,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1577 u32 32),Z2409,Z3509⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,(R u114 Z2677 114),Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3961,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),Z2059,(R u121 Z2975 121)⟩,⟨⟨(R Z404 u80 80),Z4092,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R u27 Z1363 27) u28 28),(R u101 Z2317 101),(R u64 Z3265 64)⟩,⟨(R Z644 u5 5),Z1659,Z2430,Z3569⟩,⟨Z936,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R Z2141 u58 58),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z466,Z4113,Z466,Z466⟩,(R u85 Z1493 85),Z2356,Z3337⟩,⟨Z694,Z1751,(R u121 (R u114 Z2516 114) 121),Z3635⟩,⟨Z989,(R u37 Z1907 37),Z2824,Z3841⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4022,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1242 57),Z2194,(R u57 Z3124 57)⟩,⟨⟨(R u76 Z501 76),Z4135,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u96 Z1537 96),Z2377,Z3454⟩,⟨Z743,Z1787,Z2618,Z3665⟩,⟨(R Z1041 u92 92),(R u37 Z1969 37),(R u120 Z2895 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3947,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1086 21),(R u120 Z2045 120),(R u121 Z2932 121)⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,Z1332,Z2240,Z3211⟩,⟨(R u76 Z593 76),(R u96 Z1588 96),Z2414,Z3517⟩,⟨Z883,Z1844,Z2681,Z3749⟩⟩,⟨⟨⟨Z88,Z3968,Z88,Z88⟩,(R u21 Z1144 21),(R u57 Z2074 57),(R u121 Z2979 121)⟩,⟨⟨(R u1 Z420 1),Z4098,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u27 Z1367 27),Z2329,(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨Z650,(R u37 (R u1 Z1678 1) 37),(R u64 Z2438 64),Z3577⟩,⟨(R u27 Z945 27),(R u101 Z1889 101),Z2753,Z3784⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,(R u96 Z1213 96),(R Z2164 u108 108),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,Z1507,Z2362,Z3372⟩,⟨Z704,(R u114 Z1755 114),(R u114 Z2590 114),Z3642⟩,⟨(R Z1011 u28 28),(R u101 Z1932 101),(R u120 Z2838 120),Z3860⟩⟩,⟨⟨⟨Z258,Z4027,Z258,Z258⟩,(R u121 Z1268 121),Z2209,(R u121 Z3138 121)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R u96 Z1541 96),Z2383,Z3465⟩,⟨Z769,Z1797,(R Z2641 u123 123),Z3689⟩,⟨(R u21 Z1050 21),(R u37 Z1973 37),(R (R u120 Z2907 120) u128 128),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3951,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨⟨(R Z350 u69 69),Z4081,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1336 u92 92),(R u37 Z2290 37),Z3227⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z1605 u91 91),Z2418,Z3525⟩,⟨(R Z908 u50 50),(R Z1865 u108 108),(R u114 Z2689 114),Z3757⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3972,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R u121 Z2100 121),(R u57 Z3000 57)⟩,⟨⟨(R u65 Z441 65),Z4102,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1461 21),Z2340,Z3321⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1704 65) 101),(R (R Z2482 u108 108) u128 128),Z3598⟩,⟨Z959,(R u101 Z1894 101),(R u120 (R u114 Z2792 114) 120),Z3792⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4005,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u96 Z1219 96),Z2168,(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨(R u76 Z488 76),Z4124,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1519,Z2368,Z3399⟩,⟨(R Z720 u80 80),Z1765,Z2594,Z3649⟩,⟨Z1016,(R u101 Z1936 101),(R u120 Z2842 120),Z3864⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4032,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1288,(R (R Z2220 u108 108) u123 123),(R u64 Z3161 64)⟩,⟨⟨(R u27 Z529 27),Z4152,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1545,Z2389,Z3471⟩,⟨(R Z775 u80 80),Z1808,(R Z2646 u123 123),Z3712⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R (R u120 Z2911 120) u128 128),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
