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
private def s2570404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 55530505183301) (lf 17114718439) (lf 123159530176596)) (node (lf 29139004465171) (lf 14027448519) (lf 16980599003) (lf 29139004465171)) (node (lf 125906229436549) (lf 66526963769429) (lf 3244363) (lf 125906229436549)) (node (lf 1450153) (lf 9003074085041039229124) (lf 98966515908636) (lf 1450153))) (node (node (lf 11074183301) (lf 118211393167559) (lf 130857454665904) (lf 136354475212896)) (node (lf 2080563219) (lf 15101206733) (lf 115457101795695841518534718) (lf 2080563219)) (node (lf 3288670247) (lf 139103053766869) (lf 3391835) (lf 3288670247)) (node (lf 1098977826827436180) (lf 1044962122311188646) (lf 12080021539) (lf 1098977826827436180))) (node (node (lf 11342520455) (lf 99135754527527676485877768) (lf 2056419) (lf 139654620758136)) (node (lf 32437673631771) (lf 48933972369429) (lf 3383707) (lf 32437673631771)) (node (lf 1433773) (lf 69825364418591) (lf 3408231) (lf 1433773)) (node (lf 12685107381) (lf 128108608659625) (lf 136350717116456) (lf 12685107381))) (node (node (lf 43432789811215) (lf 1925339) (lf 16443416757) (lf 43432789811215)) (node (lf 999903581552459926) (lf 103366625961301253300994070) (lf 3424565) (lf 999903581552459926)) (node (lf 12819243183) (lf 9371950412022486253726) (lf 3441021) (lf 12819243183)) (node (lf 17114325179) (lf 1925347) (lf 13423370312) (lf 17114325179)))) (node (node (node (lf 1204359) (lf 125908377215173) (lf 17114718383) (lf 138552693194836)) (node (lf 12147925139) (lf 16040714439) (lf 2072701) (lf 12147925139)) (node (lf 1368103) (lf 14967087323) (lf 3391829) (lf 1368103)) (node (lf 12550840499) (lf 9003074083391570215076) (lf 15771861020) (lf 12550840499))) (node (node (lf 9597689991) (lf 127007083520135) (lf 974899) (lf 15772450916)) (node (lf 14429642899) (lf 1728595) (lf 140204511576254) (lf 14429642899)) (node (lf 7046832169) (lf 139103322218701) (lf 3408225) (lf 7046832169)) (node (lf 434217) (lf 66527500755045) (lf 17046683683) (lf 434217))) (node (node (lf 13490004101) (lf 936859236700815496) (lf 1859763) (lf 13490004101)) (node (lf 51129237069845) (lf 12544200348022960848916) (lf 3375389) (lf 51129237069845)) (node (lf 128655344124076) (lf 123710025162959) (lf 3539303) (lf 128655344124076)) (node (lf 12685058221) (lf 16712016101) (lf 13087703092) (lf 12685058221))) (node (node (lf 927837191354310790) (lf 7315496973) (lf 8523800663) (lf 927837191354310790)) (node (lf 53328528777233) (lf 122609976533143) (lf 3359031) (lf 53328528777233)) (node (lf 12819226767) (lf 106389051217826615441096736) (lf 3441023) (lf 12819226767)) (node (lf 140200551768223) (lf 68726792429613) (lf 16643981379) (lf 140200551768223)))) (node (node (node (lf 1089541) (lf 125908377182341) (lf 16040960177) (lf 126458199326806)) (node (lf 12147990677) (lf 53331750412361) (lf 139104127525053) (lf 12147990677)) (node (lf 96218610196615) (lf 1810525) (lf 3539285) (lf 96218610196615)) (node (lf 11363464594523139899412) (lf 61029808365607) (lf 92369580261406) (lf 11363464594523139899412))) (node (node (lf 10134610055) (lf 8486430125394151096454) (lf 811091) (lf 136354877866086)) (node (lf 963857191810515078) (lf 6107619411) (lf 8523817057) (lf 963857191810515078)) (node (lf 128104447385737) (lf 8265136760400524181660) (lf 3539297) (lf 128104447385737)) (node (lf 1531963) (lf 66527500754985) (lf 109962437656616) (lf 1531963))) (node (node (lf 15944059559941) (lf 12175328519692063703106) (lf 16712114405) (lf 15944059559941)) (node (lf 990895282651873428) (lf 1098999269653364932) (lf 3359007) (lf 990895282651873428)) (node (lf 15906250925) (lf 140202699612375) (lf 3424627) (lf 15906250925)) (node (lf 16980091053) (lf 128108474212521) (lf 123157382692916) (lf 16980091053))) (node (node (lf 936845489248256140) (lf 14027432077) (lf 974935) (lf 936845489248256140)) (node (lf 55528894341157) (lf 122060220711062) (lf 3522871) (lf 55528894341157)) (node (lf 11879702697) (lf 6913040483) (lf 92368640737296) (lf 11879702697)) (node (lf 12752224432) (lf 16980484301) (lf 123158724870216) (lf 12752224432)))) (node (node (node (lf 11074084997) (lf 1630279) (lf 15906709713) (lf 139652339056726)) (node (lf 14295670933) (lf 15101206735) (lf 1139548160517701820) (lf 14295670933)) (node (lf 126455515504774) (lf 68725718556701) (lf 3473751) (lf 126455515504774)) (node (lf 134702859460757) (lf 131407277777095) (lf 136350046027806) (lf 134702859460757))) (node (node (lf 1122313) (lf 48933166948361) (lf 2056437) (lf 16644923512)) (node (lf 10067542152) (lf 14698602707) (lf 3326211) (lf 10067542152)) (node (lf 1044928033423917192) (lf 69825498701911) (lf 3457381) (lf 1044928033423917192)) (node (lf 16845889723) (lf 57731139051561) (lf 125355600674856) (lf 16845889723))) (node (node (lf 112709673787525) (lf 1925325) (lf 16980549845) (lf 112709673787525)) (node (lf 86441664369572614550765582) (lf 9003002017000365523092) (lf 3424553) (lf 86441664369572614550765582)) (node (lf 12684992653) (lf 140202699514015) (lf 3187075) (lf 12684992653)) (node (lf 1564735) (lf 9150634525732254580904) (lf 15772057652) (lf 1564735))) (node (node (lf 10403094675) (lf 15906611405) (lf 2040052) (lf 10403094675)) (node (lf 125905692598437) (lf 53332287348809) (lf 3424585) (lf 125905692598437)) (node (lf 11879686313) (lf 13134568226422340206660) (lf 138548129792016) (lf 11879686313)) (node (lf 1630403) (lf 9298226494919463764140) (lf 136352864600136) (lf 1630403))))) (node (node (node (node (lf 1106053) (lf 55531042054213) (lf 16040911055) (lf 126458065109076)) (node (lf 46731190509587) (lf 14966989007) (lf 16980598971) (lf 46731190509587)) (node (lf 810742502202318980) (lf 66526963769417) (lf 3293515) (lf 810742502202318980)) (node (lf 1450129) (lf 9003074085041039229092) (lf 116558702215196) (lf 1450129))) (node (node (lf 13221666949) (lf 127007486189767) (lf 129757943038128) (lf 138553498501216)) (node (lf 2080563207) (lf 14027432081) (lf 140203773386943) (lf 2080563207)) (node (lf 3288670245) (lf 123709890928845) (lf 3440987) (lf 3288670245)) (node (lf 1098981675319459988) (lf 1071984270166769830) (lf 1925155) (lf 1098981675319459988))) (node (node (lf 13490004103) (lf 99135754527527676485861384) (lf 2056403) (lf 139654889193596)) (node (lf 50029859676187) (lf 12544200349672429731908) (lf 3522823) (lf 50029859676187)) (node (lf 1532077) (lf 123710025195735) (lf 3424615) (lf 1532077)) (node (lf 12685107357) (lf 16712016103) (lf 138549740404776) (lf 12685107357))) (node (node (lf 96217938927759) (lf 1053962173398220994) (lf 8121147479) (lf 96217938927759)) (node (lf 18144022470673) (lf 103367511432038939215151126) (lf 3473717) (lf 18144022470673)) (node (lf 16040468655) (lf 1843297) (lf 3506557) (lf 16040468655)) (node (lf 12819226783) (lf 2056427) (lf 15033983072) (lf 12819226783)))) (node (node (node (lf 1597575) (lf 117111478853765) (lf 16040714415) (lf 139652204838996)) (node (lf 14295408787) (lf 16040845519) (lf 8389501021) (lf 14295408787)) (node (lf 6912548903) (lf 14832853203) (lf 3424597) (lf 6912548903)) (node (lf 12148170899) (lf 9003074085041038983332) (lf 136349911810076) (lf 12148170899))) (node (node (lf 10134560903) (lf 127008023109831) (lf 1007715) (lf 136354743648356)) (node (lf 10671546503) (lf 5839167571) (lf 140203706269886) (lf 10671546503)) (node (lf 89464347790445215167578120) (lf 123709890863261) (lf 3440993) (lf 89464347790445215167578120)) (node (lf 991285) (lf 57731273498697) (lf 98967321215016) (lf 991285))) (node (node (lf 11342585993) (lf 1044945627757707400) (lf 1728691) (lf 11342585993)) (node (lf 51129505521685) (lf 12544200349672429617172) (lf 3440925) (lf 51129505521685)) (node (lf 7315234829) (lf 140202833862871) (lf 3482023) (lf 7315234829)) (node (lf 12685058205) (lf 15638241481) (lf 109963242962996) (lf 12685058205))) (node (node (lf 82209907429036952849072136) (lf 14027432133) (lf 1040503) (lf 82209907429036952849072136)) (node (lf 1351717) (lf 122060220809414) (lf 3424567) (lf 1351717)) (node (lf 16040583343) (lf 15101313244) (lf 3506559) (lf 16040583343)) (node (lf 1144019321196232862) (lf 16980484325) (lf 16644595832) (lf 1144019321196232862)))) (node (node (node (lf 2483134469) (lf 7822338331541218279556) (lf 16040927441) (lf 15772336214)) (node (lf 14295474325) (lf 53331750363153) (lf 1139548161054703836) (lf 14295474325)) (node (lf 127005338443943) (lf 68725987057749) (lf 3359063) (lf 127005338443943)) (node (lf 103915996995733) (lf 108203214782563847118798918) (lf 98966650126366) (lf 103915996995733))) (node (node (lf 11208417415) (lf 8486466157489704943750) (lf 811059) (lf 138553901154406)) (node (lf 10134659209) (lf 14430150867) (lf 8389599329) (lf 10134659209)) (node (lf 128104984289417) (lf 9298167940976811278492) (lf 3375461) (lf 128104984289417)) (node (lf 12819341499) (lf 57731273269289) (lf 116559507521576) (lf 12819341499))) (node (node (lf 24740957921293) (lf 1695949) (lf 16712114389) (lf 24740957921293)) (node (lf 990895282651824268) (lf 990909030104334484) (lf 3408159) (lf 990895282651824268)) (node (lf 12684992677) (lf 140202699612319) (lf 3506547) (lf 12684992677)) (node (lf 16980091037) (lf 16712016073) (lf 125356405981236) (lf 16980091037))) (node (node (lf 936845489248256136) (lf 14832738501) (lf 2039929) (lf 936845489248256136)) (node (lf 55528894275589) (lf 53332287348821) (lf 3547567) (lf 55528894275589)) (node (lf 11879702697) (lf 15504023779) (lf 98965710602256) (lf 11879702697)) (node (lf 1556656) (lf 16980484269) (lf 125357748158536) (lf 1556656)))) (node (node (node (lf 13221568645) (lf 56630151028807) (lf 15638077617) (lf 125359358771296)) (node (lf 117110136283269) (lf 123709085573265) (lf 1139544861982818492) (lf 117110136283269)) (node (lf 1384489) (lf 123709890978005) (lf 3490135) (lf 1384489)) (node (lf 846776247694688404) (lf 128108608413863) (lf 138549069316126) (lf 846776247694688404))) (node (node (lf 40133315338247) (lf 99135754527527676485877828) (lf 2007267) (lf 16913358972)) (node (lf 1228936) (lf 14430134419) (lf 3350935) (lf 1228936)) (node (lf 1044931881915957384) (lf 53332690001951) (lf 3506533) (lf 1044931881915957384)) (node (lf 1548349) (lf 66527500509225) (lf 126455112319016) (lf 1548349))) (node (node (lf 918828892453707908) (lf 1695939) (lf 16980549813) (lf 918828892453707908)) (node (lf 122606218043535) (lf 1098999269653250196) (lf 3244331) (lf 122606218043535)) (node (lf 15906349229) (lf 8265145767599913156766) (lf 3375485) (lf 15906349229)) (node (lf 4228243487) (lf 909419) (lf 136351522422836) (lf 4228243487))) (node (node (lf 14161207443) (lf 15906480269) (lf 2040040) (lf 14161207443)) (node (lf 125906229469349) (lf 66526963769431) (lf 3457353) (lf 125906229469349)) (node (lf 11879686313) (lf 13134568226422340206628) (lf 139647641436176) (lf 11879686313)) (node (lf 1728707) (lf 1957999) (lf 138551887888456) (lf 1728707))))) (node (node (node (node (lf 1204357) (lf 117111747322053) (lf 16040911023) (lf 15772319828)) (node (lf 46732801187861) (lf 16040730831) (lf 17114816731) (lf 46732801187861)) (node (lf 1026915284316102788) (lf 1794139) (lf 3342667) (lf 1026915284316102788)) (node (lf 1466419) (lf 8707908163813707907236) (lf 117658213859356) (lf 1466419))) (node (node (lf 13221798021) (lf 127008023060679) (lf 974947) (lf 139653010145376)) (node (lf 5838725143) (lf 15101206729) (lf 140204511707358) (lf 5838725143)) (node (lf 2751766537) (lf 139103322218709) (lf 3318163) (lf 2751766537)) (node (lf 516135) (lf 1071983720075411622) (lf 16643981347) (lf 516135))) (node (node (lf 9731907717) (lf 114912455614661) (lf 2056371) (lf 9731907717)) (node (lf 837756402579759250) (lf 12544200349672429731860) (lf 3178765) (lf 837756402579759250)) (node (lf 1532079) (lf 140202833862875) (lf 3457383) (lf 1532079)) (node (lf 16980091067) (lf 15638257865) (lf 139649252048936) (lf 16980091067))) (node (node (lf 113811198713999) (lf 1679437) (lf 991351) (lf 113811198713999)) (node (lf 53328528793629) (lf 103367511405016791359471638) (lf 3506485) (lf 53328528793629)) (node (lf 12819226791) (lf 6510338141) (lf 3359103) (lf 12819226791)) (node (lf 17114325167) (lf 1941613) (lf 15302418532) (lf 17114325167)))) (node (node (node (lf 1597587) (lf 125908377247941) (lf 140203773452495) (lf 123159664394326)) (node (lf 117110136283283) (lf 14966972559) (lf 8389500989) (lf 117110136283283)) (node (lf 6912598055) (lf 16846135515) (lf 3473749) (lf 6912598055)) (node (lf 1482805) (lf 1892455) (lf 138548935098396) (lf 1482805))) (node (node (lf 11208302727) (lf 127008023044231) (lf 1007699) (lf 138553766936676)) (node (lf 14429708439) (lf 6107603027) (lf 8523849849) (lf 14429708439)) (node (lf 92919941079177) (lf 139103322218653) (lf 3490145) (lf 92919941079177)) (node (lf 991273) (lf 57731273498665) (lf 11274838056) (lf 991273))) (node (node (lf 13490266249) (lf 1044949476249747592) (lf 1126034062429536434) (lf 13490266249)) (node (lf 85837127663781805736280084) (lf 134705007206597) (lf 3490077) (lf 85837127663781805736280084)) (node (lf 11879686309) (lf 123710025162911) (lf 3359091) (lf 11879686309)) (node (lf 16980091061) (lf 15638241449) (lf 116560312827956) (lf 16980091061))) (node (node (lf 792713258540826760) (lf 14832771277) (lf 7986798679) (lf 792713258540826760)) (node (lf 55528357437477) (lf 122060220809366) (lf 3473719) (lf 55528357437477)) (node (lf 8781505959783715618958) (lf 15101313232) (lf 85771570872336) (lf 8781505959783715618958)) (node (lf 12752224432) (lf 15906676941) (lf 16913031292) (lf 12752224432)))) (node (node (node (lf 9463472261) (lf 8412634141899923931268) (lf 16040927409) (lf 136353804124246)) (node (lf 12147925125) (lf 123709085573321) (lf 1139548161054703804) (lf 12147925125)) (node (lf 127004935774343) (lf 53332555767837) (lf 3408215) (lf 127004935774343)) (node (lf 103915996881045) (lf 108203214782563847118798886) (lf 117658348077086) (lf 103915996881045))) (node (node (lf 13355901063) (lf 1646665) (lf 679987) (lf 139653412798566)) (node (lf 10067542152) (lf 14698586323) (lf 3227907) (lf 10067542152)) (node (lf 792726454291169416) (lf 9298154428528259072156) (lf 3391845) (lf 792726454291169416)) (node (lf 12685107355) (lf 66527500738633) (lf 117659019165736) (lf 12685107355))) (node (node (lf 42333143965709) (lf 1679555) (lf 16712114357) (lf 42333143965709)) (node (lf 1302559) (lf 1098999269653364884) (lf 3440927) (lf 1302559)) (node (lf 11611185293) (lf 140202699579599) (lf 3252619) (lf 11611185293)) (node (lf 139100905971885) (lf 16712016041) (lf 126455917625396) (lf 139100905971885))) (node (node (lf 936845489248239752) (lf 15906480325) (lf 991337) (lf 936845489248239752)) (node (lf 99517413531813) (lf 48934106603593) (lf 3375433) (lf 99517413531813)) (node (lf 11879702673) (lf 1876069) (lf 123154966773776) (lf 11879702673)) (node (lf 1540272) (lf 15906480301) (lf 126457259802696) (lf 1540272)))) (node (node (node (lf 11074117765) (lf 56630687899719) (lf 130857723297968) (lf 126458870415456)) (node (lf 7822230220957683957892) (lf 123709085556937) (lf 2089087) (lf 7822230220957683957892)) (node (lf 2751782949) (lf 139103322218715) (lf 3539287) (lf 2751782949)) (node (lf 1098981675319574692) (lf 1071984270166999238) (lf 139648580960286) (lf 1098981675319574692))) (node (node (lf 40134926016521) (lf 99135754491495030974873608) (lf 2007251) (lf 17047576702)) (node (lf 1212552) (lf 8043744303020015894674) (lf 3514795) (lf 1212552)) (node (lf 1044931881915941000) (lf 69825498701855) (lf 3539301) (lf 1044931881915941000)) (node (lf 68723570810909) (lf 15638257893) (lf 11275165736) (lf 68723570810909))) (node (node (lf 17043571204103) (lf 1794255) (lf 16443547861) (lf 17043571204103)) (node (lf 122608365592727) (lf 1761367) (lf 3309867) (lf 122608365592727)) (node (lf 1433647) (lf 9371954918371161194654) (lf 3391869) (lf 1433647)) (node (lf 8523341855) (lf 1941739) (lf 138550545711156) (lf 8523341855))) (node (node (lf 7748434236364146507923) (lf 5436465223) (lf 8523849851) (lf 7748434236364146507923)) (node (lf 125905424130181) (lf 66526426882121) (lf 3490121) (lf 125905424130181)) (node (lf 11879686289) (lf 13134550210374361710628) (lf 86871887822876) (lf 11879686289)) (node (lf 1859779) (lf 69826438291535) (lf 139651399532616) (lf 1859779))))) (node (node (node (node (lf 1597573) (lf 125907840344261) (lf 17114718415) (lf 136353669906516)) (node (lf 10537312403) (lf 14966972615) (lf 17114816699) (lf 10537312403)) (node (lf 1026919682631049348) (lf 104576584825608357357961242) (lf 3375445) (lf 1026919682631049348)) (node (lf 434227) (lf 9003056068993060733092) (lf 123155772080156) (lf 434227))) (node (node (lf 79187223900077411688054791) (lf 118210990497927) (lf 974931) (lf 126459138850916)) (node (lf 10671546515) (lf 15101206673) (lf 140204511707326) (lf 10671546515)) (node (lf 3288670217) (lf 123709890928797) (lf 3375457) (lf 3288670217)) (node (lf 11437512784544167936022) (lf 1908841) (lf 16912449571) (lf 11437512784544167936022))) (node (node (lf 11342520453) (lf 114912455598217) (lf 1859795) (lf 11342520453)) (node (lf 981886983952629915) (lf 12544182333624451366932) (lf 3440913) (lf 981886983952629915)) (node (lf 1925295) (lf 123710025195679) (lf 3506535) (lf 1925295)) (node (lf 139100906021045) (lf 15638257833) (lf 12080144436) (lf 139100906021045))) (node (node (lf 927837190414786694) (lf 5167947789) (lf 8523800679) (lf 927837190414786694)) (node (lf 53328528793617) (lf 103367511432038939215052822) (lf 3522869) (lf 53328528793617)) (node (lf 16040452263) (lf 6510338129) (lf 3383707) (lf 16040452263)) (node (lf 17114325151) (lf 68726792429645) (lf 15436636262) (lf 17114325151)))) (node (node (node (lf 106662426886276) (lf 117111747289221) (lf 9372022478413690945710) (lf 125358687682646)) (node (lf 10537312389) (lf 1712209) (lf 14020088513050138345532) (lf 10537312389)) (node (lf 6912532487) (lf 9224371956933029675162) (lf 3490133) (lf 6912532487)) (node (lf 4094074917) (lf 61029942616163) (lf 139648446742556) (lf 4094074917))) (node (node (lf 13355786375) (lf 7896134315035445444742) (lf 1007667) (lf 139653278580836)) (node (lf 14429642887) (lf 5704933395) (lf 8523849825) (lf 14429642887)) (node (lf 97318121808009) (lf 139103053717709) (lf 3514795) (lf 97318121808009)) (node (lf 8120606761) (lf 66527500755017) (lf 13087604776) (lf 8120606761))) (node (node (lf 7379454313395251101828) (lf 1044949476249731208) (lf 16980582645) (lf 7379454313395251101828)) (node (lf 85837127663781805736230924) (lf 121510330671253) (lf 3522845) (lf 85837127663781805736230924)) (node (lf 12685025453) (lf 140202833862863) (lf 3391859) (lf 12685025453)) (node (lf 12684992669) (lf 136904835899561) (lf 117659824472116) (lf 12684992669))) (node (node (lf 7674638247921714299016) (lf 15906513101) (lf 974951) (lf 7674638247921714299016)) (node (lf 55528894308389) (lf 118211594469526) (lf 3506487) (lf 55528894308389)) (node (lf 1450033) (lf 15101296848) (lf 86871082516496) (lf 1450033)) (node (lf 1556668) (lf 15906676909) (lf 17047249022) (lf 1556668)))) (node (node (node (lf 10000343173) (lf 8412670172895966150788) (lf 16040730801) (lf 138552827412566)) (node (lf 14295408773) (lf 14027448521) (lf 1139548161054572732) (lf 14295408773)) (node (lf 95668787273862) (lf 68725987057693) (lf 3424599) (lf 95668787273862)) (node (lf 134702859460773) (lf 108203214755541699262988326) (lf 123155906297886) (lf 134702859460773))) (node (node (lf 13356032135) (lf 48933166964805) (lf 13651140118577370775602) (lf 16643981419)) (node (lf 1228948) (lf 14295916691) (lf 3293443) (lf 1228948)) (node (lf 1044931881915957412) (lf 1826911) (lf 3424613) (lf 1044931881915957412)) (node (lf 12819325083) (lf 66527500738601) (lf 123156577386536) (lf 12819325083))) (node (node (lf 9887797121270329483268) (lf 1794253) (lf 16980549861) (lf 9887797121270329483268)) (node (lf 86441664369572614550798358) (lf 1098995421161226388) (lf 3522847) (lf 86441664369572614550798358)) (node (lf 15906218149) (lf 140202699579551) (lf 3449251) (lf 15906218149)) (node (lf 9298010295745849426076) (lf 15638012073) (lf 12080472116) (lf 9298010295745849426076))) (node (node (lf 10134659219) (lf 13758931085) (lf 16712106216) (lf 10134659219)) (node (lf 95119098552453) (lf 66526426882133) (lf 3408201) (lf 95119098552453)) (node (lf 1450159) (lf 59930162520101) (lf 136349106503696) (lf 1450159)) (node (lf 1614019) (lf 139104127590573) (lf 15772221512) (lf 1614019)))) (node (node (node (lf 13221601413) (lf 56629748359175) (lf 130857723101360) (lf 15772418144)) (node (lf 1237015) (lf 14027432137) (lf 8523833455) (lf 1237015)) (node (lf 22542605918217) (lf 123709890977949) (lf 3359067) (lf 22542605918217)) (node (lf 1098981675319574676) (lf 1071984270166999206) (lf 11274616867) (lf 1098981675319574676))) (node (node (lf 9731907719) (lf 99135754527523827993837576) (lf 2007219) (lf 138555109113976)) (node (lf 17044376608787) (lf 1744981) (lf 3547567) (lf 17044376608787)) (node (lf 10994736881380318609442) (lf 52232909938719) (lf 3359079) (lf 10994736881380318609442)) (node (lf 68723570745373) (lf 128108608659657) (lf 15771959336) (lf 68723570745373))) (node (node (lf 25840603766799) (lf 1794243) (lf 16443547829) (lf 25840603766799)) (node (lf 855771350710796430) (lf 103367511432038939215151174) (lf 3375413) (lf 855771350710796430)) (node (lf 11879702695) (lf 9371954918370892693662) (lf 3416479) (lf 11879702695)) (node (lf 12819325087) (lf 1958123) (lf 139650057355316) (lf 12819325087))) (node (node (lf 1220629) (lf 7449747535) (lf 17114833147) (lf 1220629)) (node (lf 125906229502117) (lf 53332287332425) (lf 3162443) (lf 125906229502117)) (node (lf 1450157) (lf 13134568226422339960868) (lf 92369446043676) (lf 1450157)) (node (lf 1613893) (lf 69826438291503) (lf 117661971955796) (lf 1613893))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191610e82f905bd 0xfe01f8045001d 0x66e0cd843f0345 0x522323c2ab05c5) (w 0x3a324c1e103ca 0x14d2325c0430092 0x109c17045358abe 0x10e424c42e185ce)) (q (w 0x72c0cf42e78936 0x12661aa82ea884f 0x13d424dc5670a25 0x15762af855c8c9b) (w 0xe161c2843b0715 0x8521c5c4430949 0xb4416a83eb0046 0xad422c84810926))) (q (q (w 0x1e603c80c48c9f 0xb4e16d843d05a5 0xb6e22c847f0925 0x194615582f50589) (w 0x3a329c0ad05d9 0x159232ac089012a 0x2ac00745658ace 0x2941724657814e)) (q (w 0x1966155847105ea 0x196e1a4822105e1 0x26e04d820b05ad 0x19762ee83eb0ba5) (w 0x197e22a845b0c7d 0x19860ef81e30291 0x125a331c3710725 0x26416a466588fe)))) (q (q (q (w 0x144c2b385068ccf 0x13842ab84ca8cd3 0x1924204816c8cd7 0x113c23c466d8292) (w 0x37e0f380de8cdf 0x10da338c5670a4d 0x1382260c4c10a9a 0x152c28c44e18aae)) (q (w 0x157c284454d8a8a 0x19d629383688ce7 0x144a33bc3d10701 0x19ac0c846718ce2) (w 0x14bc296466b819e 0x19e611282ee8a5b 0x1252285c5570a15 0x1184333467b88fe))) (q (q (w 0x19f61e9847a8ccf 0x182a33fc1790291 0x7d2340c6050c92 0xa941b746838302) (w 0x16cc04c85aa8d0b 0x115422785dc8d0f 0x176c04c86068d13 0x1a361f582e68d17)) (q (w 0x181a25ec4bd0999 0x182a266c44f08b2 0x140a347c5df0132 0x4fc12884dd0a4a) (w 0xf7c20481488a07 0x176a348c1c503a2 0x172a349c45b089e 0x7b234ac5f908aa))))) (q (q (q (q (w 0x79c0f946978302 0x1a6e21e82ee8d33 0x190234ec43306f9 0x120c0a4469f88d2) (w 0xd5e1ab86528d43 0x194e125826b0499 0x3a351c14d0291 0x10d416446a58bd6)) (q (w 0x14bc28744358322 0x1a9e0c0813c8a1f 0x14fa354c34d05e1 0xfac20e46ab8ace) (w 0x137626e813e8d5b 0x98a357c31106dd 0xdbc143830904e6 0x2a400746b186da))) (q (q (w 0x24405e46b3815e 0x1ade18b80ce8d6b 0x4f435cc1570839 0x60409d46bb87ae) (w 0x74c0fa46bd87ae 0x1b062ab85608d7f 0x1b0e2e582ff0b99 0x1b162d882ff0b65)) (q (w 0x11ea363c08f0179 0x155c27c439b8736 0x11fc252452b8a56 0x13ae2ab84ea8d93) (w 0x426d85550969 0x1b2e0ea814889b7 0x1b2a26cc55709b1 0xce416f46cb838e)))) (q (q (q (w 0x14242af84f68d9b 0x1426077837c89ef 0x13fa25cc4bb0971 0x12ee12884c50ab2) (w 0x13bc262c52f0a35 0xc5404282c489ff 0x121e24381488ab3 0x1072367c52f09f9)) (q (w 0x73c33046d187ca 0xb0a369c1f503e6 0x115423b46d58406 0x1b6628585608daf) (w 0xe0225ac4b50001 0x19a436646db88a2 0x1b361558469058a 0x1b760b2815f03d9))) (q (q (w 0x1074210826f07f1 0x172c10185d28dbf 0x13c625f84f08dc3 0x522371c18b001d) (w 0x12fc27346e58226 0x4fe26d813e897f 0x67a26dc1c10291 0x152c27d44e782a6)) (q (w 0xfde1fb838289f7 0x129a243c3e3090d 0x6c00746e788fe 0x1bae10883868dd3) (w 0xb92376c04d0179 0x13fe23881a709fe 0x182a26dc1c909b5 0x12bc2ef46ef895e)))))) (q (q (q (q (q (w 0x1bce2b385328de3 0x1bd6210826f0839 0x7d237bc14d0209 0x67c0108105029a) (w 0xdf408e83968df3 0x13f4297853b0a8e 0x1b842e9823f06e2 0x136a08ec5cb0766)) (q (w 0x1bee0f981ef02ea 0x11e237ec3190ca1 0x5f432446ff88aa 0x672380c1ef03ea) (w 0x54424a8445029a 0x1c1618c82c48e07 0x1c1e06080c30a05 0x11e2384c2a50491))) (q (q (w 0xf0c23b470b88a6 0x13de27b82428e1b 0xbaa360c6c10a6d 0x5340cd470f8686) (w 0xd04320471183ea 0x191c33482c48e27 0x73431d84da8e2b 0x70c0e781488e2f)) (q (w 0x624082819c8387 0x1be40ce47198286 0xff41ff85028df3 0x1c6e21883968a07) (w 0xb92326c64d047d 0xbd4328871d8cd2 0x1c7e155846d043a 0x25405e80190341)))) (q (q (q (w 0x128421781a68e43 0x155c2a5856909da 0x7ca217c5430a8a 0x151633084ed82ee) (w 0x10cc2978547072d 0xc6421a44338a36 0x13fa21ac085037a 0x10ce23682e50866)) (q (w 0xc1a217c42f0729 0x1b6424743078186 0x14da28dc2c909ff 0x1b041bd45378aae) (w 0x1b661f480ed091e 0xb241f382ad0a05 0x11f42ad8507091e 0x147c2b384c88ab7))) (q (q (w 0xac40618307019a 0x7d40bf86608563 0xc6438f44c983de 0x1b8417a82c68a3f) (w 0xdb2391c2350556 0xd341b647258532 0x8f417a828f0b9e 0x14cc1be8125023a)) (q (w 0xe5c29f856709ea 0x174c1b882350dc2 0x173c1a682ea8e4f 0x1c9a394c219043a) (w 0x114421e87290216 0xc1a393c47908aa 0x6c42ad85030582 0x107c0bb817f0292))))) (q (q (q (q (w 0x1284246858107f6 0x98c23e81dd0656 0xd0c1a483110bbe 0xdb41b783370696) (w 0x8f417a828f0b9e 0x3b41f283e7023a 0x15a41be8379024a 0x155c27a85330a46)) (q (w 0x172429f85430ace 0x175c2e385a10bb2 0x174c1b882350dc2 0x3b4085839681db) (w 0x1b62076c5d306e2 0x157c269411d837e 0x30c18380d70a42 0x38c08e8503055a))) (q (q (w 0x60c0a485730362 0x107c2c0817702fe 0xfec188832b04f2 0x994150842f06de) (w 0x177c131847d03ba 0xd0c1a4809f0216 0xbac17783370696 0x3b410c821d0b9e)) (q (w 0xdc423787270b26 0x17642d085c70bae 0x10f434485d30b92 0x3b623c845508a2) (w 0x47614c834906d9 0x496150832b06dd 0xb061a1831f06d5 0x10be253841503e5)))) (q (q (q (w 0x3b61d381a901d9 0xdb420f828b081d 0x3b40d485cc881f 0x11e422a845308f6) (w 0xf4c0d48694891b 0x1c1a269c47908e6 0x1234269452180be 0x6a42ea448d88f6)) (q (w 0x1236246847908aa 0x185c32183410b35 0x1434271843489a7 0x14fe1e1847a8a67) (w 0x2da29cc54b0a71 0xfa2a5c0bb002e 0xfe05d80b70112 0x7ca246c53f0919))) (q (q (w 0x136c330855b82be 0x5f433045c78392 0x5b22ebc1ef03ea 0x171c330817500c6) (w 0x18e2eb81c909b6 0x5b600b80190335 0x171e1dd83b10be9 0x112c0c586e905ad)) (q (w 0x1b660bf81f48d2b 0x1ba60b28033022d 0x1c9e0fa817f0c91 0x144a394c3eb0929) (w 0x80c172837d0de6 0x18e2379c371043a 0x1ca437c472b835a 0x1c0c0a481890372))))))) (q (q (q (q (q (q (w 0x1a8a37cc1f502c2 0x6240fa86a382c2 0x1ca2396c19f0346 0x5340d141b98372) (w 0x136a0a6c1c903ea 0x68e0f781f302ee 0x7ba397c09905ad 0x6b431f81cd0df2)) (q (w 0x1be6246872b0236 0x1b8e0cf816d0dc5 0x72c04886b50056 0x107c13a82168e63) (w 0x191a384c2a50e12 0xbd432887338cd2 0x5ac38487358bf2 0x17ac1a0817703e6))) (q (q (w 0x13b632484ec8e13 0x72426d87090c82 0xc2413983348e13 0xa941b6836f0492) (w 0x12241a087350e6f 0x67239ac58b0632 0x7ba39cc43b0892 0xc6438487278e4e)) (q (w 0x11c439a86410b16 0xdcc20083a48e13 0x1cdc2fc871f0c62 0x122439a86410e12) (w 0x11c42c5831900fe 0xcc01a85990c2a 0x1a2c32a86570d66 0x2f404f80950132)))) (q (q (q (w 0x17ac0c680bb0d6a 0x1ad637b819a8caf 0x195a384c4010949 0x12d232bc48d0e56) (w 0x140406685550106 0x18402e82510e0e 0x123c03583e907ce 0x155c2b084c70996)) (q (w 0xcd411e830509f2 0xdb41b5828f0542 0x38c244821905d2 0x1ae1018319057e) (w 0x20e21d84490341 0x11f41ec806b0749 0x19240b586410dbe 0x12240bb81f30dd2))) (q (q (w 0x18ac2d285e90c6e 0x1ae2fc815d0b16 0xba623082b30e5d 0x1664174806b0c0d) (w 0x72c0dd8039015a 0x2c2035c4db0392 0xee4041806b0a8a 0x6c02485770bf2)) (q (w 0x140088019008a 0x18ac01580b30236 0xfe2035c4db0392 0xc1620f836f04f2) (w 0xc1415382a5009d 0xfe60bb81f302d6 0x58e0f98163094d 0x1ac1fc44498c92))))) (q (q (q (q (w 0x122408d81c909b6 0x5b435a406b8056 0x2cc08d806b03ea 0xdbc184833480d7) (w 0x1a541f6841906da 0x1c840418389070e 0xe2622f80190036 0x10661e582a50841)) (q (w 0x1c420f827b00b5 0x5ac20c804f054e 0x9ee0bb81f302d2 0x1c1a20cc4b90001) (w 0x38c06680cf00a6 0x136c1c4827a896b 0x117c39886e3029a 0x46c059802b00d6))) (q (q (w 0x12342f584890e56 0xd0c178406b8cae 0x194417a84f6829b 0xa84131814d0c2a) (w 0x12e62f5828f0532 0x5dc0f9816b083d 0x1c6434d8360898f 0x13240bf81490c92)) (q (w 0x131c26d81ef03ea 0xc2419a825304f2 0x80c25c836d06de 0x18ac1dc84b98c56) (w 0x162c18c84890236 0xfb426344f98bf2 0xd2413145018542 0x1cca2a2c2f1029a)))) (q (q (q (w 0x194417a8341014a 0x14042a285558c2a 0x1984320859908d6 0x136c0bb81f30cda) (w 0x14062f581c10392 0x17c38381bf0969 0x135406c80d700c2 0xe82328c0e30996)) (q (w 0xc1a1d0c373077a 0x12d40df8503055a 0x15a425083fd07fe 0x11f418c84cb0a46) (w 0xecc26c812a837f 0xe84318810b037e 0xbc42a2833704ca 0x16942f485eb0c6e))) (q (q (w 0x11ac075855508d6 0x6c40c48641033a 0x5fc2cc81490c92 0x7d426481d902c2) (w 0x117c18c850103de 0xbc01485f909f2 0x15dc2c5864b005a 0x22404c868b0caa)) (q (w 0x152c01f807f0122 0x1cac0c6806b016e 0x195c01c848d0bd6 0x1ae01e8242807f) (w 0x197a01fc1ad007d 0xfe01f86f9035a 0x13bc29d869d034d 0x86411e84fd0a5e)))))) (q (q (q (q (q (w 0xa3c2fc83a50406 0xc14024846b07b2 0x5ac1fc86410dbe 0x18ac30384db0c92) (w 0x115422f84610c72 0x7d40e481cd0876 0x7cc374809f03b2 0x13d411e412b8056)) (q (w 0xe9427482190ace 0xa3c3038203034e 0x17e40c2862b07b2 0x1b7c182808305d2) (w 0x124390838908d6 0x19040b580190036 0x7ac35286390bd6 0x76405680a908f2))) (q (q (w 0x2f401586e9013e 0x1413d83f8830b 0x73426d86610162 0x6fe01581c90396) (w 0x6fc11ec4790c71 0x72c0e681f3030a 0x2f40fa81c90382 0x61411e8648830b)) (q (w 0x7d40e481f30256 0x874219412b817a 0x49c08d812a830b 0x5bc09081290246) (w 0x11ac39a4121807e 0xd432085990c2a 0x1a9432486610d66 0x27c31c85eb0c0e)))) (q (q (q (w 0x264059819908f2 0x48403f80950112 0x7cc0fa81c90396 0x12e2090c03f02de) (w 0xb401485f90a02 0x1a943258319005e 0x18e42f5858b0c0e 0x152c05d81cb039a)) (q (w 0x2dc04c808900fe 0x7d40cc8478805b 0x49c08d802d02de 0x7d409080b70252) (w 0x11e2016c03f02de 0xb4090c63f0cbe 0xfc0b781f5039a 0x32406b402d835a))) (q (q (w 0x141c26a82c70586 0x144c28b85670aae 0xaac17a820305c6 0x3261b88394807f) (w 0x2c2091c4e70341 0xe5a093c0050006 0x4a6236821d06e2 0x412095c487094d)) (q (w 0x5be0d082d70412 0x6fe15283c50499 0x191a11ec66103e5 0x155c2a1427b85ea) (w 0xbdc1558704855b 0xc1e19b836a860b 0x5221c4c4ad0bbd 0x17721cac1d1038a))))) (q (q (q (q (w 0x2143824397895a 0x5040a281d68743 0xf661b9839c874b 0xb5a1fcc2ab0e29) (w 0xffe05e83fd8036 0x135a16fc21d05bd 0x6b42ed443389e6 0x3b42e5448d8352)) (q (w 0x11ec29f83d30baa 0x11e422985cd005a 0xc1a016c02d091a 0x6a401640ed8622) (w 0xc1e231869e805b 0x121a0dfc229037d 0x12d625584a90812 0x1b6225cc0a50b35))) (q (q (w 0xf7424a44cb8392 0x7bc0cf872d088a 0x62c05844d5839a 0x740aa810489af) (w 0x8ce0fc823289b3 0x8ba118c1f90461 0x7ec15e422f83f2 0x85e0fb8216857b)) (q (w 0x852109c1f70425 0x244213421583ee 0xfde22b83f6884f 0x1cba273c45d0dd5) (w 0xeac09444e988c2 0x13be23686448253 0x1aea27cc1d50e05 0x7dc35844fd82f6)))) (q (q (q (w 0x144e17986cc8a03 0xac228bc25f0c9d 0xf6c28142b1867e 0xf6e23686f2867f) (w 0x9a000c4b70001 0x141412840278986 0x12de2a7843684a3 0x10da261c551086d)) (q (w 0x159c26844378aa6 0x12de2af84b689a3 0x133a261c5570985 0x13cc01344cf89e6) (w 0x62928000804f 0x3a12dc25b001d 0x7dc00741fb83f6 0x7e60fc800e83ef))) (q (q (w 0x3a0fec1fd001d 0x97c007425584aa 0x13ce2d7800e84bf 0x3a281c5e5001d) (w 0x17b400745058bc2 0x14962f7800e8a47 0x3a297c5e7001d 0x172400745438bc6)) (q (w 0x360068262801f 0x98a003c00704c5 0x116c27c400b8016 0x95e12b851684c7) (w 0x6fa1edc3ab07b5 0x82412741bf8086 0x6408244f98796 0x1a9228bc1a10246)))))))) (q (q (q (q (q (q (q (w 0x18e4003800b001a 0xd141a7800a8a8b 0x22c04b84f28a9f 0xa941eb824c8aa3) (w 0xf1c200841c8aa7 0x17f41da862e8aab 0x118c17b86468aaf 0x159e15b81f68abf)) (q (w 0x174a2b4c2d30cce 0x17ea2d7c5cb076a 0x3622e4c62d076a 0x36403080d70a42) (w 0xfbc08984868a43 0x10042aa84a7073e 0x1b2243c3cd06e6 0x672036c16102d2))) (q (q (w 0x178638c81890042 0x7bc13181610292 0x34a2f1c4d503ea 0x190226cc19b09b2) (w 0x54435045e5895e 0x12a22f3c2e7092e 0x116c2f145eb88fe 0x55c08245e3839a)) (q (w 0x11140ce819f0042 0x67a2f6c2e7092e 0x5222f0c1890bc2 0x3220bec17d02ea) (w 0xd442a245ef8216 0x9de13b805a8c8b 0x26a110c2210931 0xfcc33d409b88c2)))) (q (q (q (w 0x7340e5858c8c97 0x195620084208c9f 0x182232bc37106f1 0x940fb466d88c2) (w 0x19b622d866c8d2b 0x1a6e16b82730665 0x75622d81d50c95 0x62c046812302dd)) (q (w 0x922091c09b08c2 0xac2a2829f040a 0x88417582ef06a2 0x17ba0b7c2270566) (w 0x192425a422188de 0x5dc324812a896b 0x100437a412b82fe 0x17be200812b078a))) (q (q (w 0x151234ec28f06d1 0x85234fc297053e 0x1a8616a82d704e6 0x1252002c005011a) (w 0xfcc24a46b18906 0x1a52359c1490d96 0x13c42a446b58016 0x1bec0b584da8d77)) (q (w 0x522031c5d700c6 0x19220bfc17f02ee 0x11140d041d583aa 0x1b360bf81ec8baf) (w 0x194e32982170495 0x7ea046c08d05ad 0xcbc16d46d98576 0x178436642db87e2))))) (q (q (q (q (w 0x8041f3837887e3 0x9fc13e83928403 0x9fe10c823a84fb 0xe7a366c35105d5) (w 0x8c21cdc39d0736 0x16e21ccc3990512 0xb0c10186e38792 0xaac32385150ce6)) (q (w 0x1cc00a805a8dd3 0xc4034401580e2 0x49c04e4031851a 0x16aa093c0bd0176) (w 0x16fc2f1828d8356 0x13ca375c67d0b82 0x2dc05d80890086 0x98c0dc81488de7))) (q (q (w 0x16fc0e681f502c2 0x1bac14681b988ae 0x1712375c67d0b82 0x25405e46f9895a) (w 0x1bce37987038092 0xd042e284cb0c91 0x2bc2da82f707f2 0x2242bf84f30632)) (q (w 0x16fc03f86870122 0x1c0c3798465013e 0x72438847058b56 0x1c1437c87118c92) (w 0x1bac2e181ab0b56 0x164433e85c10b7e 0x135622d84d48dd7 0x16fc0d581a30b55)))) (q (q (q (w 0x68e375867d0b82 0x1bcc05380ab09e5 0x68c0d585ab0e06 0x124a0d1c67d0b82) (w 0x6e40f746eb87d6 0x6e62df81cd0bc6 0x16ac0d5866f0b81 0x3b424741b98372)) (q (w 0x1094215818f0c8e 0x14e42b1837906fe 0x141c286850f0936 0x80c15582f5058e) (w 0x10ac218851a81db 0x14ec28782c886ff 0xdfc2478379085a 0x7cc1f786488593))) (q (q (w 0x11d42e04379883a 0x4aa1bfc3a708f6 0x6ac2e044258802 0x4ac20a847b0857) (w 0x7840f784db0b56 0x7862df817702fe 0xd2c17583990949 0x1dc04e81270006)) (q (w 0x2f405d8439087a 0x170423d84790e16 0x136c0e185ab0356 0x1a640f981f503ca) (w 0x49e0d185bf03c2 0x2b42bf851f0b69 0x6cc2df81eb0386 0x122c38f4399813e)))))) (q (q (q (q (q (w 0x13cc05785b501da 0x16c41cc83a5011e 0xdfc0dc85c30346 0x1fc0fa81f3024e) (w 0x2f405d8077013e 0x16ec22a85b90b56 0x14fc23c83c90b66 0x170a076c47b0e16)) (q (w 0x17141ccc1b9095a 0x3b42e04431824e 0x43c09f40ed8862 0x69c15780f1021a) (w 0x138427584c3086a 0x994328813f8a16 0x1c0ee81870afe 0x16442d58011011e))) (q (q (w 0x2b41a4845509e6 0x1c7c2da8479015e 0x80c19b83110612 0xdb41b7846706e2) (w 0xf2420d85bb0b72 0x16b42cf847b0a7e 0x60c2b8847d0b7a 0x1fc2df817f0362)) (q (w 0x170203bc09f00ee 0x16c403b808f895a 0x17140dc85c30346 0x2ec05e80ed024e) (w 0x804078833e80ef 0x138429b83930322 0x123a156c371055a 0xab42b0865107ce)))) (q (q (q (w 0xdbc10e83110562 0xf2420d85bb0b72 0xd042e0847b0a7e 0x6ac235818703ba) (w 0x16442da81bd01c6 0x24c05580af0afe 0x1dc2d986870aa2 0x2f405d807f013e)) (q (w 0x16c42de85ad0b3e 0x171423e837f0346 0x15c40dc85c3024e 0x3b40bf81b10306) (w 0x1abc24740778b7e 0x6441218377051e 0x12fc26084fb0ac6 0x1444283850d0a1e))) (q (q (w 0x6ec3718203058e 0xaac17a846908fa 0xe42df81870992 0x1bfc2d540ed8b62) (w 0xe642e0847b01da 0x170c0d180b700fe 0x1b8a076c0770372 0xb9428a84b706e2)) (q (w 0x14fc2dd4127843a 0x1bfc2d58187024e 0x6e42e1847d08f6 0x68c2d882f508d2) (w 0x23c076809f0556 0x8fa076c1b90b86 0x16e427d821d0406 0x14fc1e485190b76))))) (q (q (q (q (w 0x170423d80a50c8e 0x3b42c88341095a 0x68c2d8846905ea 0x1dc01c81b90b86) (w 0xd24017823081db 0x4fa093c2ed05de 0x2140bf86510362 0x9e42bf84c7081e)) (q (w 0xa841b783110656 0x16b42cf85bf04ca 0x61c23e849d0b7a 0x4fe0ee85bb06e2) (w 0x90e118870f000d 0x2b4121813f0b21 0x440228571023a 0x27c01580a909e6))) (q (q (w 0x16e410185bf024e 0x170c0d1853f0b62 0x114421e80770372 0x16d423c84550b56) (w 0x14fc118412781da 0xdb417680350502 0x4fe23c843d05d6 0x14fc09384670b75)) (q (w 0x16d40d1813f066e 0x6e42e1808f01da 0x3b61f68422811f 0xde2047c37f011d) (w 0x16ec2dc81e10802 0x11ec2e083af076a 0x68c2d885bf074e 0x79426d828c824f)))) (q (q (q (w 0x7842df81f303ea 0x11e2146c5c10487 0x171414682ad88a2 0x90c2e242af811e) (w 0x193432c42b1811e 0x16ec34c821d0b22 0xac42e0853f03c2 0xbd415785b90406)) (q (w 0x1dc01c81a30b62 0x1de04785c5024e 0x16d41a5813f0519 0x68c04785c500ee) (w 0x170412186f880ef 0x642047c1b90b86 0x4fe0758127897e 0x1dc2d9870b011d))) (q (q (w 0x6ac23c85c080ef 0x23c229842a811f 0x7b4208867a811f 0x68e3738409072a) (w 0x170a022c0450179 0x11ea0dcc66f095e 0x11e40f38439085e 0x90e1e985b083c3)) (q (w 0x17040f081b90b89 0x6e603b85b70356 0xc4c23d86e90485 0x29419d866f0b86) (w 0xbcc23881b90b22 0x16cc03b85b70b6a 0x6e60d585c1011e 0x1c9c0e784490385))))))) (q (q (q (q (q (q (w 0x17120f0c4390b7e 0x170c0f08243895e 0xbaa0f0c4790cde 0x9fe19b836704fe) (w 0xa4c14884bb00ad 0x3c4061827f06d2 0x1adc066820101e6 0x13ec29c85290322)) (q (w 0x143433984bf099e 0x80c1b882cb0a22 0xf0c2d886c50b76 0x61c2de85ad07a6) (w 0x16cc04283a70626 0x16e421e80e5037a 0xd5c121420188a2 0x7842bf82010b22))) (q (q (w 0x170c23d8479087a 0x10c0fd41e18cde 0x17040f081b88403 0x1dc2db808f0356) (w 0xbb41438230811f 0x78605580ba8373 0x75433d83eb07e1 0x17142e1845b039a)) (q (w 0x1bfc2e084b10966 0x19240f742438b7e 0x2942af427f8996 0x16c41d785ba850f) (w 0x23c12185aa851b 0x2f203bc0770b6e 0xe1a015c0b70056 0x11840cf40838106)))) (q (q (q (w 0x90e38d84ee811f 0x3fe1f780ff0705 0xfe2148c0a507f1 0x29413d42af810a) (w 0xac61b9838284f7 0x107a195c2b305dd 0x8741704349851e 0xde623483f886cf)) (q (w 0xb2a120c4f50481 0xdb21bfc2ff0406 0x6dc3514399854a 0xb520dbc1f503de) (w 0x1a521e9c2d10046 0xfc60cd819f0316 0xe72204c4090955 0x66a111c40d0446))) (q (q (w 0xacc1ab440f81f6 0x106e1a5836c8823 0x13a20dbc1b70335 0xfc60cf83f10896) (w 0x1afa215c1570205 0x60434c442f8302 0x10d602680b88863 0x12aa224c20905ad)) (q (w 0x12521acc40706b2 0x9cc16b445383a2 0x1a6c16a446785aa 0x122e02380bc88eb) (w 0x67a261c29f049d 0x7640f944c788aa 0xbac01a82ec89c3 0x13d601982ee89d7))))) (q (q (q (q (w 0x11dc21d84010735 0x10405d439b8786 0x78602181e08787 0x112221dc0410275) (w 0xf0c03b444988ba 0x11de04c84d48787 0x12da285c4570dd5 0x2bc05d4519830e)) (q (w 0x147e0e686828a37 0x14de04c820905a5 0x4dc29dc16503e5 0xfac358455182e6) (w 0x112615b84488abf 0xdba2b0c4570e51 0xacc17545718542 0x16461ea847a8aff))) (q (q (w 0x19e22d6c2b909d5 0xa5c21042bb8576 0x108c142841c8b7b 0x34604880d08c9b) (w 0xbb2328c18300e9 0x10ac1c046598572 0x19e621e8447070e 0x1122343c2a5049d)) (q (w 0x13435e44498116 0xc9422c82d08d37 0x26423081a08d5f 0x6c01180bc8d63) (w 0x3ec04481a08d6f 0x13405d46c588be 0x1ba61a584a48dc7 0xbc4176822d0db1)))) (q (q (q (w 0x3ec0c4819c8db3 0x19fe0b8867e8dd7 0x44e08981730275 0x5ce01182cf042d) (w 0x4a410e811f047d 0x40e0128102823f 0x4a614a829d0015 0x124c0ad81b30291)) (q (w 0x5c09a4217892e 0xae436640178042 0xf6e15583da847f 0x19bc2d281ad0b3d) (w 0x100437344938a3e 0x1bce13a82128d9b 0x48a37cc0990dd9 0x100436f4123856e))) (q (q (w 0x117c0e086ea8e0b 0x132c27684da8e1f 0x12b42d4827f84fe 0x169424985a70b46) (w 0x101c2de44938dfe 0x168e0d585a489db 0x169624981a90b41 0x169e1b5828306dd)) (q (w 0x167e2c885a50b3d 0x84a15dc0a90575 0x167c2d145a5804a 0xdb2249c4930b42) (w 0xca42b842a7854e 0x168604b84748b3f 0x5ca018c0db0061 0x113c33d40db84e6)))))) (q (q (q (q (q (w 0x157e22b855e82e7 0x342089c3c70225 0x117c37540d18396 0x95e19082568b47) (w 0xf6a002c4610009 0x2642b443db85ea 0x16a623183f88ad3 0x1aca2dec45b0bd9)) (q (w 0x9741af45ed88b6 0x62c362435d86ba 0x8861d6822086bf 0x17ba002c2b70009) (w 0xbdc2d445ef84b2 0xec41db86268b53 0x14261b885088d67 0xa3235ac00d0d69))) (q (q (w 0x13dc161428d8b8e 0x14e408f837c89ef 0x141c28686ab09f6 0xdc417a82ab0daa) (w 0x9d613a82e6823f 0x7ea2d2c2730b49 0x112c00c85170082 0xdc410e83928b8f)) (q (w 0x1b1625986428727 0x1bae05780a90a49 0x1c5600480030139 0xb96236821d05c9) (w 0x2da022c0950089 0x122a38cc0a90112 0x12bc30c471b8132 0x7dc19982d88e4f)))) (q (q (q (w 0x186212ac25504be 0x167212fc33d0676 0x97e12f85950672 0x9fc16cc4b10c85) (w 0x12cc16c45958c76 0x11842e382548e53 0x11c430a45c78132 0x19c4170446588ca)) (q (w 0x1cae08881348ce3 0x12396c4ad0c49 0x1bb410a472f86be 0x67c225846705ae) (w 0x1cc604c8461081e 0x4c604c81310179 0x1c6c09d843b0b8d 0x171e07d81cb039a))) (q (q (w 0x12399c12f0179 0x3ec09d85c7009a 0x2f22e3c0990e66 0x26409885c7025a) (w 0x522096c71b0e62 0x984020867f0e56 0x112c0c5847504aa 0x7040e5812d0342)) (q (w 0x118439881c9039a 0x15f2096c71b0132 0x15b2074c56f01d2 0x39e07480e501ce) (w 0xcfa074c4930e0d 0x124c20c41318926 0x624980008343 0x148212ac49309b9))))) (q (q (q (q (w 0x3bc2da433f8926 0x70c0fa40ef8c1e 0x9ce13982748833 0x125417384810661) (w 0x4ec00c813684eb 0xe8e37283a28663 0xbc636c823105e1 0x18e2249c6b70425)) (q (w 0xbc11744dd8356 0xe7e1de839e8a43 0x118404c802b07e1 0xd601a80ba87e3) (w 0xf741f1845b0929 0x15be0d485be8adb 0x17622bec1ad0b7d 0x18e42b7c56f0dfe))) (q (q (w 0x25c05e457d8afa 0x15f60c0857c8b7f 0x51c31d87170ad9 0x15b60168076828f) (w 0x171e054808b0171 0x18ee17e804d0bed 0x1ade1ef83e30dd1 0x90a284c2030a11)) (q (w 0xdc27a4243843a 0x126c355824289eb 0x1b661d9811e8487 0xf741ef857d0839) (w 0xf741ea856e87bb 0x18e4256814687bf 0x6ac2ec456f87be 0x15be1ef86390ade)))) (q (q (q (w 0x6640c982bd0899 0x9841f180890132 0xa3c27b419387c2 0xaac18c836f0333) (w 0x18a430283350406 0x18ec1af85f70e5e 0x2c401c856d0dda 0x64c01580b7017a)) (q (w 0x1a640fa81cb0b12 0x98412c81470912 0x187c1ef86390afa 0x64e16e856f0c7a) (w 0x64c2ec83df09b9 0x64c35b86128327 0x64e30f856f0c7a 0x64e0c983a707b9))) (q (q (w 0x64c2ec84b3028d 0x18e40d583df0c72 0x6c109414787be 0x2440e584d88327) (w 0x51c2f142598b1a 0xef420083d884c3 0xdcc200839e857b 0xf662208380873f)) (q (w 0x7ba1eec3bd0701 0xf721efc1470e22 0x51c32443dd86e6 0x5260a3814887c3) (w 0x19821f1c1470a01 0x51c369444d828e 0x13760a386de89b3 0x70a26dc14709b5))))))))) (q (q (q (q (q (q (q (q (w 0x51c26441c3828e 0x13de0a386a28993 0xe5211ec1470479 0x51c3654395828e) (w 0x15be0a386fa8a03 0x1c02003c147000d 0x51c2f3457d828e 0x5f60a3817c8b13)) (q (w 0x32005c1470015 0x51c2a7400d828e 0x4ae0a3812a8a9f 0x12d22c6c1470bd9) (w 0x51c0d144b5828e 0x18e0a380628347 0x9fa0bfc14702fd 0x51c0ea427f828e))) (q (q (w 0x10960a3842483ab 0x85a0dbc147036d 0x51c33f4217828e 0x4a60a381288bb3) (w 0x1c122f1c1470d69 0x51c20c45e7828e 0xe8e0a383a28833 0x148a0a3c1470dc9)) (q (w 0x1c00745ed814e 0x181622f84268bef 0x148a309c3990dc1 0x72c341461f801a) (w 0x1a640d585928c53 0x1bb42fd46398302 0x10c621885928c77 0x9fc0d6863900ed)))) (q (q (q (w 0x604265823c8c73 0x19260d685c50c7b 0x1924330c1ab0bbd 0x1da31cc6390b3a) (w 0x7241f04649835a 0x1a8e0f981f50cff 0x5e426d83e103dd 0x1924351c6a302e2)) (q (w 0x7d40e783e08d6b 0x1ade0c081cf83e6 0xb92365c1ab0ba1 0xb0c05286698cd2) (w 0xaac30985cb0baa 0x15540d586d385ee 0x6041ba83e102b6 0x1b2c0c081f303ea))) (q (q (w 0x155236fc07f0dda 0x184c36982c907ca 0xb14287856306ea 0x6ec0d582ab05ee) (w 0x1b7c0c0839903ea 0xf9619d83370d96 0xf94287c1ab0bb9 0xf9631c86b50c92)) (q (w 0xb9426e83c70c69 0x141c052816b0936 0x132c36a81f309b6 0x1bb42fe81810d06) (w 0x17141ba82f70556 0x59409a42e5835a 0x1a0c0f984db032a 0x25429280410302))))) (q (q (q (q (w 0x6b42e282e50112 0x18e41f2866105cb 0x1341eb868687cb 0xf3422f80828ac7) (w 0x2c2fb408381f6 0x5e41f04613801a 0x20a31cc1ef03ea 0x10408c408383fe)) (q (w 0xfbc09e81370aaa 0x174c1e683e101f2 0xe12369c1e50302 0x1b7e1e680f907de) (w 0x1b9607d855109b5 0x6041e681f50cc2 0x1b4c0f946e98c5e 0x1bee0d586a30302))) (q (q (w 0x108c0ff80390331 0x1ba201cc6df027a 0x6661f286490df6 0xf9610980470279) (w 0x7560e681d50d2d 0x13ce003800d09e5 0x7141f085d903e5 0x1924374c63903a2)) (q (w 0x147c2e246fb8332 0x147c3304701835a 0x6640d686fb0b8a 0x7a60f484088333) (w 0x1026003800b0c3d 0xdf22a9c04d0aa5 0xd940cc437d86e2 0x187e31d85c286cb)))) (q (q (q (w 0x24406881cb036d 0x6b435b85b681a3 0x66418983190b0e 0x16dc3748622836f) (w 0x6de0d681b706ca 0xcdc0cc831106d5 0x34433041b7836e 0x66418c858f0622)) (q (w 0x1c0432140d1836e 0x6dc33081b701a2 0x666061825081a3 0xd6a0dbc2890949) (w 0xa262f586e70516 0xdd416186ed0dc1 0x16a4369867300fe 0xa1c05281f30a2a))) (q (q (w 0x160418c84310302 0x1ad437486b70bba 0x34417b82ab0c92 0x5ec20e428b8356) (w 0x13ca0bdc3c70802 0x20c317435b8016 0xc64172807f0586 0x19cc2c7859d060a)) (q (w 0x191c28a86290c7a 0x171417b84630556 0x1672041c643035a 0x147c04180a50c7a) (w 0x6b42e280d10bbe 0x1352041c1ab0516 0x12b404140d18122 0x147c31e84d28517)))))) (q (q (q (q (q (w 0xf442ec813c85cb 0xb92182c0fb0e1e 0xa2c041849d05ba 0x5e422642e58c92) (w 0x8f21b2c1ef03ea 0x7440e284318bb2 0x164c1cb84d386ca 0x1924041834105ca)) (q (w 0x18cc1ed862c85cb 0x4d408980eb01f6 0x11c1af852287b7 0x15e4071803f0c5a) (w 0x12e41ed804b0082 0x8f40ec81650b36 0x1c5c30f85d903e6 0x73432781c90382))) (q (q (w 0xb94231828b0d06 0x4d21edc649035a 0x148c2ec81110082 0x7340e08717032a) (w 0x22404a828b0d06 0x1742088c64907b6 0xf3408343db8962 0x107225cc1350276)) (q (w 0x13ce2e9865d079a 0x1b5401f80cb0e45 0x145433984f306ea 0x7640b580a5050e) (w 0x7d40f98581072a 0x134c0c085930d7e 0x1bb42e584ad0bba 0x44417b84630556)))) (q (q (q (w 0xfe041864905ca 0x20e08883db0105 0xe540b5820309e5 0xb1c0fa81f30b96) (w 0xc4433981810d0a 0x29432385a90a2a 0x177404184d30b26 0x44401f807f0516)) (q (w 0x118c155864905ca 0x60426c403f85ee 0xfac22b83d88107 0xfa065c50b079a) (w 0x244376403f8356 0xc640de84fe8223 0x148409d42878742 0x29c05586a48517))) (q (q (w 0x29419d864685cb 0x17e438182e487b3 0x1b521edc5f90dc6 0xe0a231c2ab0cd2) (w 0x522279c3eb079a 0x147c31f43f787ee 0x168c39c83f689ff 0x4e409e815f0a02)) (q (w 0x57e02085248273 0xfde02380410a45 0xe4a09cc0fb0271 0x8c37943938a9a) (w 0x7d2011c3870706 0x1b5a280c23d02a6 0x1c7416143cf879e 0x8642cc8319014a))))) (q (q (q (q (w 0x154c1ed858b03fe 0x11c415581110ac6 0xf343724111846a 0x145433986d50c56) (w 0x16641a080a50c8e 0x1a8c341863d0c82 0x11c415581110bf2 0x446314858b0632)) (q (w 0x158c2a982a507c5 0x44417a85f90433 0x7f2088c03f0c42 0x4e427980470082) (w 0x4e607d835f079a 0x44601f811109fd 0xfc25786a30c81 0x103c39c80228587))) (q (q (w 0x44416184fe8047 0x176a088c591007e 0xfc08882c38b22 0xc7419486128223) (w 0xca605585ec863b 0x92c12782810465 0x2ac05385248467 0x2ae1c984ee814f)) (q (w 0xddc31583cd0071 0x141c26084bf0322 0xc6414381870a22 0x162c0ad80850742) (w 0x6ec041823d0a02 0x148201cc18103ea 0x44c1d184210532 0x12841c88631078e)))) (q (q (q (w 0x13c425b856b034e 0x191c28e8515098a 0x61c052814102d6 0xe42cc834103d6) (w 0xb74183864108fa 0x6cc11a803f0556 0x6040f981d903ea 0x5ec38f86308073)) (q (w 0x56c05280850632 0x1adc1f085990b16 0x7d40f980390d32 0x162a01cc181007e) (w 0x11940e180a5055e 0xcec0fa81f303ca 0x12bc32086990b32 0xb7401c86210626))) (q (q (w 0x188201cc181007e 0x5ee2fc80838432 0x147427884e1034d 0x11940c380a50c8e) (w 0x190434c85990676 0x1af4084817b095e 0x60401c85f9009a 0x18fc088803f05ba)) (q (w 0xbd40bd4039807e 0x164401f803905e6 0x1ba438985988073 0xfc01c810989a6) (w 0xabe217858a849f 0x80c0bd435f810a 0x1454339835f058e 0xaac37483070c8e))))))) (q (q (q (q (q (q (w 0xfc12780390222 0xe46052859886bf 0xe41af839389a6 0x1564157435f807e) (w 0xc1c32385150ce6 0x44437482af8556 0xd7c127803f0072 0x93e01f80390726)) (q (w 0x16221afc0850b15 0xe4e35f81d302e2 0x21416381ff0195 0x115c15583930b16) (w 0x19cc088824f0c56 0x166405286470a2a 0x424374830709a6 0xde2065c03f0072))) (q (q (w 0x32c188832d06be 0x1ba42cc8641014a 0x444310810909a6 0xaba065c03f0072) (w 0xce40ffc599014a 0x1adc0e9864106ca 0x166419d8290849f 0x162c042831509a6)) (q (w 0xb740658465049e 0xe601f80390222 0x4aa065c44d03dd 0xf840b1412b882a) (w 0x74423f839502c7 0xa4633e85ca849f 0x1082157c3f307c1 0x151434f817f0806)))) (q (q (q (w 0x40c22984810906 0xfac1c08383040e 0xb1e1df837308ae 0x40c10981d104e5) (w 0xef41c08383004a 0x40e1b9845707d6 0xe4196c1a90b81 0xd96337803f06bf)) (q (w 0xd961b282610bb5 0x19bc01f83798072 0xc542c5439386ea 0x103e016862087b7) (w 0x17e401c818d058d 0xfc31883930c56 0x157c0a442c78cde 0x7bc0fa816104c6))) (q (q (w 0x9d220ac1cd04c7 0xfac22b8381040e 0xb1c2ed81cd01a2 0xdcc15f85f9077e) (w 0x19bc31883930c56 0x40a068c363007e 0xb1e15f8235031a 0x34416384150bb5)) (q (w 0x18c41c9862b0072 0x1704207866f007e 0x346337803f0072 0x6a42e084d303fd) (w 0x7fe19c849d0cde 0x7fc310817b0ad9 0xabc20e417b8cde 0x190421284010d9a))))) (q (q (q (q (w 0x3441d3817b03ff 0x18aa0bdc66f0c62 0x8d42e081030772 0x154409f851c855f) (w 0x6ec1ca8647010a 0x1afc0fa80a50b16 0x134c08481810b32 0x6341d38187055e)) (q (w 0x7fc234866f057e 0x18c406883a702f6 0x105413041098cde 0x4242ed813f8a3e) (w 0x9cc10941098cde 0x1a0c2e041018202 0x178c14b842282f7 0xe04240817f040e))) (q (q (w 0xedc30d41ff8706 0x6bc03b42078b6e 0x84e2ec813a835f 0x15842af844103fd) (w 0x4220ffc3eb08ae 0xedc2d542738356 0xb1e13082af8ba6 0xe0c1c081010b95)) (q (w 0x115c1b983eb03fe 0x3441d382bf058e 0x1072163c2730212 0xe541f5817f080a) (w 0xb1c0e281cd055e 0x9cc08480d1074e 0x84a163c683055f 0x7340a385cb009a)))) (q (q (q (w 0xabc16381d1038a 0xabe13980d1074e 0xb1e1d381ff0d65 0x734163851f0b75) (w 0x34415785f50baa 0x402139c2730212 0x40c1c18381039a 0x16e422b837307d6)) (q (w 0x1a0c080c3a7051a 0xafc11a83bb076a 0xe8c140828a8207 0x6041ca84050842) (w 0xb740e281d1028e 0x10740b581f28517 0x6041ca82af87d6 0x404081828b0c4e))) (q (q (w 0x9cc11a83bb076a 0x42406883a7057e 0x4060c6848c81a3 0x40e2fc81ff06f1) (w 0x17e408183cb06c9 0x7fc31541038072 0x40c0bd83a7075a 0x40e33785f901a2)) (q (w 0x1a0c2d881ff0b71 0xec41d4803f074e 0x40e0688103007e 0x40c0e6835f0bb5) (w 0x5fc15741098cde 0x9ce1d383ad0c56 0x1764026853b0425 0xe9c2fc82730b82)))))) (q (q (q (q (q (w 0xe540e280d10212 0x1072084c66f0206 0x4220b3c21302ce 0x17640b342138356) (w 0x16ac32e804d072a 0x71424482130b96 0xec41d38103039a 0x344084803f0752)) (q (w 0x19bc080817a8207 0x16f4188811e8213 0xecc08d83750406 0x47c131862a823f) (w 0xeac09c862a823f 0x176c08f85c10222 0x40c06881090d26 0x15b431041098cde))) (q (q (w 0x18ac0b586ac823f 0x17641d383ab03e6 0xe5424685c10072 0x34408481c5039a) (w 0xfa084c66f0206 0x40c0848139875e 0x115c31540d181a2 0x4261e581fe8207)) (q (w 0x59e20e84050729 0x8a0bdc55f02fd 0xfcc0a4402381f6 0x84e1de82b083ff) (w 0x9da131c46d05bd 0xee4284401f803e 0x9de17a846284e7 0x8a121c46d0485)))) (q (q (q (w 0x38c19f402388be 0xabe10186d88517 0x125c173848303fd 0x344179811e83ff) (w 0x36c124411f8cde 0x20c08f40db817a 0x34417a82f30bf2 0xbd42f840838cde)) (q (w 0x71c2f0411f85e6 0xecc0c241c788b6 0x342fb41858216 0x9261a783450a9e) (w 0x34604182f701a1 0xac631783a90c69 0xb1e1da83a90be9 0xb1c2f983af0c4d))) (q (q (w 0x44c29083a2858f 0x7da089c145080a 0xee42e942df8082 0xcbc1ad42e78b56) (w 0x5dc0f842f78642 0xcc40ab810683e3 0xcbc2a2433f826e 0x5840a4432f8642)) (q (w 0x2c00681f682c3 0x1aba106c211041a 0x1c00681fb03ee 0x169c12b82a10016) (w 0x7de192868506de 0xe52108c4570425 0x84e0f981f502ca 0x60402683d70276))))) (q (q (q (q (w 0x17e408082578b82 0x40633782fb05f2 0x163404d81410209 0x67c0e384450896) (w 0x4b40e681090336 0x176c2fc868b08b2 0xbe417d836301a2 0xcb204dc70b0202)) (q (w 0x1a4425541018dd2 0xd6c17b83530cca 0x79c1ac82db08b2 0x12441a48368838f) (w 0x6ac08042f78622 0xbdc10e86708203 0xcbc12b840b0bf2 0xb5212bc6310672))) (q (q (w 0x120415a830f00f2 0x5fc0f9407988b2 0xb7a192c1c505ef 0xf4c16a84b90116) (w 0x127c21b42df85a2 0x18ac1b883ab0156 0xb7c22182a90a16 0x17e410e82e1098a)) (q (w 0xc940b282570d36 0x63422c81d1072a 0x39408d80a5030e 0xcb40c086bf0b16) (w 0xc1c32083390c62 0x1a0c2cc809b0202 0x113417b409b865a 0x46e0e881c50157)))) (q (q (q (w 0x26e04d84d30659 0x124414080790a89 0x107421083a30dea 0xb741ae832d078e) (w 0x5fc0e981d106c6 0x1e61ca8405038a 0x1e4269848d0b81 0x26c1968683031a)) (q (w 0xfac19f40798202 0x26e1e38147083a 0x90a03cc1ab00f1 0xf8414441018216) (w 0x19ec1f986650642 0x116416e8363049e 0x74e1b1812c8217 0x74c121c1ad0b89))) (q (q (w 0x12c403c810b0bbe 0x5241a981e88217 0x7340e881c50c26 0x71a0e2c1e706b2) (w 0xc8430981d5035a 0xb6c1ac81c50cca 0x90a0e2c1e708b2 0x71e2ef81cd0d2e)) (q (w 0x111412180f50339 0x11340ef81e30b1a 0x177c0e68459038e 0x42c2588079038a) (w 0x5040a181ea8217 0x42c23b85da833b 0xfcc0b9407980f2 0x1e2085c24f07c2)))))))) (q (q (q (q (q (q (q (w 0x6a403b40798cde 0x71617e85f082e7 0x1e42e881af0c41 0xd1438441af83ee) (w 0x74e13081ae838f 0x15842228099033d 0x6bc0e98459039a 0x74e1ca81fe835f)) (q (w 0x4b609686cb0c41 0xd620efc3950d05 0x4b40d741e383ce 0x1e638581f700f2) (w 0x1e406881ad0b65 0x7540d585cc825b 0x1e4258860b025a 0x46c264412d81a2))) (q (q (w 0x4b433786068237 0x15b406880790c02 0x6ac28f85cc825b 0x181c096807901a2) (w 0x1e6337807901a2 0x712096c1770729 0x56400a41af85f6 0x9ac1c0401580e2)) (q (w 0x1c0fd41c584de 0x18d41d785fc83ab 0x17541d785ca83d3 0x7fe04b867883f7) (w 0x17e20afc08b02bd 0x68a12bc62105f2 0x10f4175410b8216 0xb4c0ff82d08347)))) (q (q (q (w 0x15e134805683ff 0x986235834104f5 0x132411e81c102fd 0x1b4424742698996) (w 0x18fc257840e84f7 0x14642ed42898106 0x137431880fb071e 0x56c14c81130aa2)) (q (w 0x6cc20e842103d6 0xe40f981f5074e 0xfec14485c10302 0x1454262856b0942) (w 0x16640ee834104c2 0x119417a82350556 0x188423e849d05ba 0xe6041863f095e))) (q (q (w 0x8c2041c1650ab5 0xa8430941eb89d6 0x8c40a6800c84c3 0x26c38a809d0166) (w 0x50428f81f70972 0x5ac35f8083028a 0x167c2b6817103e6 0x1a940d5800e8137)) (q (w 0x26c05b802b0152 0x3e2b6851f0cde 0x20c00780170915 0x15b40ef856d02e2) (w 0x8642b6400f823a 0x18fa007c00f002f 0x26e03c8083895e 0x276206822b0739))))) (q (q (q (q (w 0x2ce15e8037073d 0x184a093c429024d 0x173a0a2c35506a2 0x10ac36d414d80f2) (w 0x77e1e48451070e 0x8ea0fbc3eb0421 0x8c2108c27d0436 0xc9c169421b8502)) (q (w 0x9f6136836a8477 0xd0c144c31b06d5 0xb4605686a88553 0xb7e0f784f703e9) (w 0xb5a170c34309d5 0x26404742f7812e 0xbee385860a811f 0x57c05b42fd8c82))) (q (q (w 0x2f2053c0a70176 0x29e05380970032 0x57e17e81ab0d1d 0xb5c01286eb016d) (w 0x182c0af845d0566 0xc1e22c86c482bf 0x178a190c24305f9 0xd0c17643258cb6)) (q (w 0x34c063432d8566 0x2e203ec52500fa 0x54c0aa807d005e 0xbb4083834d0286) (w 0x10fc23082cd05de 0x1f619682b3004a 0x1f423383250d41 0x1f601282b3065a)))) (q (q (q (w 0x189421a83070d41 0x1bac01282b300fa 0x57c190868f004a 0xbf40d5860b05fa) (w 0x1f6230808c804b 0x177a046c3230ae1 0x182c01281ab05d2 0xadc03e402585fa)) (q (w 0x189403c86c480fb 0xac00280b0818f 0x1a3c37c80fb016e 0x182c05381ab0bbe) (w 0x1862002c02505fa 0x15b417e8025018e 0x60409b4005800a 0x17f433e8640804b))) (q (q (w 0xbda053c2ff0602 0x13435340c78416 0xc0c2fe824307ae 0x29c00282fb0c82) (w 0x34e049823a814f 0x40a011c6e50045 0xd341784103889e 0xb5400d856682ab)) (q (w 0xc9c069802b017a 0xa0c13686128037 0x1a2423c40d38612 0x8ee2c8856c82bf) (w 0x90e2c8802d0b55 0x982166c16b0291 0x56c16642618532 0xb360d984230842)))))) (q (q (q (q (q (w 0x1d4203802900d1 0x56c0ac841f00e2 0x7d40f983e103ca 0x15cc014c1830d32) (w 0x90c2e8828f0526 0x15cc367806a80d3 0x104c11080290a8e 0x14ac035402987f6)) (q (w 0xa8c072857306d2 0xfd420c841f0b02 0xcdc0a283e103ca 0x4ac01484a5094e) (w 0x10e421e83570b26 0xabc2e7847908f6 0x173436183130dc2 0xb9c2ea80690e16))) (q (q (w 0x57c156839b0ba6 0x16ac12185d1046a 0x57c12185d10de2 0x176c14885db0586) (w 0x79424284a68053 0x1ae25985d080d3 0x123203ac4b30bb9 0x3b2095c02908e6)) (q (w 0xe540bd4145853e 0x16b4118417b82ee 0x117410a4221847e 0xb4c16a826b048e) (w 0x177c36485dc842b 0x532118c4b10966 0x8c42e8414d801e 0x90e0698285029a)))) (q (q (q (w 0x177c20b824f03e9 0x174406984b10462 0x1d4118c243063a 0x8ba121c5d100eb) (w 0x75a117c2bd0166 0x124c0f981b30dbe 0xc7c2d5818103ea 0x172c2d783bb04c2)) (q (w 0xa94121823104da 0xc6c13042478486 0x90e121824704d7 0x98418687090711) (w 0x1ac11885dd01a6 0x1742069c2310bba 0x1aa03ac07504d6 0x1ae11885dd054a))) (q (q (w 0x8fc18582e10435 0x12b42e885df04c2 0x34c11885dd0966 0xe2c24c406b80d6) (w 0xfc03a85cc81a7 0x1ae121806b0b9e 0x1d6142828101a5 0x92a035c06b0051)) (q (w 0x12410040d38d2a 0x57c25885da8093 0x5342e8415f8912 0xd54364414d82be) (w 0x18e42d5415f880e 0x5342ef812b049e 0xa425985dd0257 0xdb4035836a829b))))) (q (q (q (q (w 0x80611682ee80d7 0x1b2210dc09707f9 0x11fc254821702d6 0x894069416b88b2) (w 0x2b405d40d38576 0x6cc0a78160842f 0x3fe22f80fe829f 0x58630380d10c29)) (q (w 0x896045809704b5 0x7da102c2050985 0x7de1f583dd0b4a 0x15a0d7c1af04ad) (w 0xf2c0a240578296 0x1d61aa8074828b 0x42a0a5c14f0599 0x504089410b889e))) (q (q (w 0x53e22e81fe8227 0x7fe2fd83af0c65 0x8b631983a90c59 0x44c26d81ab0b5d) (w 0x7cc0fa814b0532 0xe9c00b82c70302 0xf9436f40178ada 0x6ac0fd423181f2)) (q (w 0xa8411881490226 0x7d40a581b30532 0x15b41d3818103e6 0x15b41d38023002e) (w 0xb742b68219002e 0x9200bc03f057e 0x3fc07d870f028e 0x12140e3402386e6)))) (q (q (q (w 0xe641848684804b 0x18b41db85c281ff 0x17ec1dd85c28227 0x52e2568556828f) (w 0x152c05d802f02a9 0xa22017c0ad05a2 0x16442e140ad868e 0x71e0f581a282ab)) (q (w 0x1a1a0aac02d02a9 0x19f42fd41eb87c6 0x55400b863e83f7 0x188c16c863e82ab) (w 0x3ec116421982aa 0xfdc291813d022a 0x6ac2ee80950112 0x2242874231874e))) (q (q (w 0x8c421d83310a46 0x60431f803f074e 0x73c1d286dc8463 0xc140c080330232) (w 0x7fc116804d0d36 0x121c1f783e083ff 0x8640ff81810aaa 0x179a116c63f007e)) (q (w 0x604200804d09fa 0xe9c0ff822d0b92 0x2dc10c863f007e 0x1a420441ff8462) (w 0x88c20085ef022e 0x18cc1b980b3073e 0x170c08981470762 0xfc1d3821903fe))))))) (q (q (q (q (q (q (w 0x5cc2ee40698c7e 0x2cc32f870c8167 0x44e319806908e6 0x45e188831504b1) (w 0x18b408b82af03f5 0x170c08981550c46 0x1a2059c0b300d2 0x1a42c880b3055a)) (q (w 0x1cbc1fb80bc80d3 0x182437c80690c12 0x165431140b380d2 0x45e385863e8227) (w 0x83414d806500e1 0x5d400f81130636 0x148c027856900fa 0x35426b85170e42))) (q (q (w 0x2cc05b866d05ba 0xfc40e487170056 0x7e05e80690c12 0x19610d844b0e41) (w 0x2f400f859b0652 0x2dc034866d0c12 0x1c0c0158522803f 0x7c08b40718246)) (q (w 0x2cc034860900e2 0x2bc0548522803f 0xad418d866680e3 0x135c213801e80fb) (w 0x19403883290c2e 0x26405b802b017a 0x1184032401f88c2 0x2ce21c85d680cb)))) (q (q (q (w 0x185c05e871907ed 0x35600f860900d2 0x22403883f70175 0x1a430b80d5012a) (w 0x188a00fc01f0c12 0x48400f85950ada 0x1c61e580da803f 0x356046824900d5)) (q (w 0x71a014c4730051 0x5342e840db887a 0x1aa06ac0d50227 0x173400b85cf0696) (w 0x44c01485db01aa 0x4ac1cb85de80d7 0xa601485db00d6 0x1b4039827100b5))) (q (q (w 0x1c9202dc14102ea 0x9fc014406b869e 0x3561a2836a80e7 0x15b435181ab0051) (w 0x45e26d80288227 0x185c37481ad0b69 0x44e089860d0966 0x6ac090c13f0051)) (q (w 0x44c30c84ad0c2e 0x4ae0e680288227 0x4fe03c84b30c11 0x8020a0c3550c89) (w 0x12bc0344147815e 0x6a42d8414d81a2 0x5d637f802882ab 0x19f423d83d502aa))))) (q (q (q (q (w 0x6b618982c482ab 0x462085c10b0c31 0xd4432c416582ca 0x13418241c788ea) (w 0x186400b860a839b 0xc4c18b858283f7 0x80603c811283ff 0x7aa10cc5390a65)) (q (w 0x1ae426e41eb854a 0xaac17981ac8437 0x15ba0d6c0d100d2 0xf62111c57d0cfe) (w 0x131c014422d88e2 0xa5409481d48463 0x2c0ea4129853a 0x68c0db80da83ab))) (q (q (w 0x1bf403440db8872 0x82c11941a381a2 0x72e0e58028836f 0xa2098c1310941) (w 0x88c014420b87e2 0x7cc09681ee8447 0x53e104814e825b 0x882048c0910051)) (q (w 0xa2110c25d06a2 0x1d420d418b8316 0x3d607a802880eb 0xa2119c4270051) (w 0x704014419f833e 0x7260e480288383 0xa204cc0990051 0x224014419b8336)))) (q (q (q (w 0x25604a80288113 0xa211fc4550051 0x117c014424388b6 0x75e0c681d6848f) (w 0xa20c4c1890051 0x63408340fb81f6 0x6560ca8028820f 0xa20cbc1970051)) (q (w 0x13a4014416d82da 0x95e2b780288493 0xa212cc18d0749 0x135c014425b89aa) (w 0x48e091802884c3 0xa2031c0630051 0x1ac4014426b8a6e 0x9fe38c802884e3))) (q (q (w 0xa2022c0450051 0x63438a42858e5e 0xa4638180288513 0xa214ac3df0051) (w 0x1a8c014429d8c0a 0xaee1e78028853f 0xa2047c08f0051 0x6340ef426984d2)) (q (w 0x8e011802883bf 0xa203ec07d0051 0x2cc014401f803e 0x19603280288167) (w 0x53a014c1cd0051 0x14fc301414f831a 0xe42fc418d8c0e 0x93201cc6150c82)))))) (q (q (q (q (q (w 0x1c6152868500e2 0x736184826d0a89 0x93632b86c10591 0x1292113c2270ca5) (w 0x1a2152c48506a2 0xb0e259806981a2 0x169a162c09b0c81 0x94e129825d066a)) (q (w 0x9761a5827d0835 0x9f6089870b0c29 0x1852164c59102e5 0x14e41be423b8476) (w 0xb462c88614859b 0xb442da81a90241 0xb86339837e85b3 0x8ec30680730e4d))) (q (q (w 0xb7a173c1210c2e 0x1c2c2ff42e98312 0x80c10c42ed8c2a 0x185c30780ef04e6) (w 0x14fc308810b055a 0xb6430b40ef8b6a 0xbb40aa80ef095e 0xb4411d860d05ce)) (q (w 0x5fc0fa40ef8c2a 0x8fc11981cb0312 0x161430a82d102e6 0x42e08980ef81de) (w 0x1852089c18b033d 0x12427c421980f2 0x9b419942338892 0x53e1e5814e8477)))) (q (q (q (w 0xad4136829703a9 0x53e0a782330892 0x92c137828103a9 0x82422e83d10cee) (w 0x112402482b5088e 0x1e407740498466 0x126024814e81df 0x9f403c829d0475)) (q (w 0x8cc094804904d6 0x112422582b50566 0x92c02681de8093 0x11240fc86a503fa) (w 0x12406382090492 0x92a094c3cb08ba 0xf2c0948043006a 0x12412481ab0412))) (q (q (w 0x1cb431140358412 0xf8434b40438e52 0xadc15a81d48093 0x17e41b386148253) (w 0x7560078200829f 0x3be0ea800f01dd 0x80c1d582cd0a19 0xffc35041d586fe)) (q (w 0x7e6256862083bf 0x5d431041fd82ea 0x4f609e80768403 0x1892104c0950179) (w 0x45c00f81fd02c6 0x5b4059812b0392 0x2ce04a82090032 0x182c0b1c4ad0c0d))))) (q (w 0x2cc245856c82db 0x8c28140b3812a 0xeec1da852f00ee 0x7a011c3a7075e) (w 0x1fd895a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(2,139649050722388),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,16980386007),(10,62871669742819887648219278),(11,123703179010133),(13,1099002018432000148),(15,16912449588),(17,44130736737887397350023220),(18,140203236532443),(19,130868802688602808906743815),(20,125907571646516),(21,1212551),(22,1843241),(23,1013428127484412063),(24,122607224676495),(26,15369674953),(28,76775940094469794555691093),(31,66527433515093),(33,139654889996409),(34,9731874868),(36,140200350417065),(43,1207024624592855044),(45,57732664949665607428669572),(49,10671497268),(50,117107183362100),(52,8322211925),(53,17114603727),(54,860283745827127432),(56,123708548628616),(57,2089012),(58,140202833797327),(59,1376296),(60,2072663),(62,123709756710964),(65,1135043454063018081),(68,10000425012),(70,15101239501),(71,117110606282804),(72,10537312308),(74,10000310324),(76,14295408692),(77,1116962534630105175),(78,9408884439714182652111),(83,139646433239129),(85,12483657887),(86,123709756711071),(89,8926265396),(99,1098995421161267333),(100,108203214782563847118823462),(101,12617875615),(104,16979255381),(105,70126220901794977823129734),(106,140202833838299),(109,9408942985959314219208),(111,1148505326489878670),(115,711654512695975969),(116,2150128559605231334346751075393563),(118,1044961021591658672),(119,2072801),(122,95119098552372),(125,125905424130100),(127,15101288649),(128,1022569908321500267456127115305),(129,139104663568484),(131,1026915284114505781),(132,139103590490300),(133,1753174),(136,761165517469425716),(137,1098981673104728116),(139,12685000756),(141,2072735),(142,15101255887),(143,1008916273667170389),(144,2072628),(145,959377232824000564),(146,15101173917),(147,15975416329177034686484),(148,117112150016204),(149,16980090932),(150,2072766),(152,4259615216634865371870020713575019373090258988),(156,544992185599828041),(158,1044931881580167208),(159,954829647966298196),(160,9408956492909435781240),(162,125907840344240),(163,127008023134343),(164,12483674284),(165,9371972920119045070953),(166,69825498636373),(167,6937198167393267421107041015103510),(170,2039880),(175,140204712845519),(176,1139547059529613432),(177,1117009264344277076),(178,126456656355462),(179,9335115478367945072816),(181,1148557008100360405),(182,1144050659022053460),(183,77078171553884201188122744),(185,1376309),(186,2039860),(189,16980418737),(190,12483698833),(191,1523889),(194,255042247670922662602304987158),(196,12550823988),(197,12013690932),(198,116556286443604),(201,954875284611965065),(202,103914923008052),(203,134702859329588),(204,1010191111469124477347149619227),(205,103365100077108),(206,139650795937950),(207,1098981675118002228),(208,1842008532686258180),(209,12544177830024219697172),(214,1531277205459083284),(215,1117015866312695895),(219,574473699359210129509103747205),(220,69521167673658758919274630),(223,127008694149255),(224,12685107252),(225,12685000861),(226,9003056068993060839629),(227,42374254137046760619979012013244465300),(228,12684992564),(229,12684861492),(230,9150589484786903531640),(231,17114202269),(233,139104597278894),(234,255046177048816334215395442708),(235,9298010295745312423989),(239,9003038045797384519828),(240,13490184327),(241,17114456223),(244,9371981927318366920809),(245,1044958822098591880),(248,12752224431),(251,76473561142190688398115016),(252,1117015861414043744),(253,9371959417022582866041),(254,138546988916788),(255,954848891298914397),(256,123153356161076),(258,1044952225297277064),(259,8412724196295184293984),(261,14295728180),(262,1031444175731146949),(264,59489605733910268203474826212166672452),(265,16979984551),(266,66498779337650835523969156),(267,14429708424),(268,139104865665144),(269,9298230997419579277477),(272,1148544363515273416),(273,17113948212),(274,117111881113734),(275,574473094933189306742308135044),(278,12618009843965539033119),(279,9408879935014238273736),(280,1121499673254854708),(286,11812569247),(288,124523196739434889154707464),(289,16980549684),(291,16443547700),(294,20771378191899166632398626289141383188),(295,17114833085),(296,15053020595190753755202),(297,1135030815384264860),(298,1819512527466643500),(299,12751872052),(300,1135011021691519029),(301,16979755060),(302,140202833797325),(303,1144031963700273247),(304,7896012694752540540980),(305,103366958029716727928602697),(308,1302580),(312,117109935079476),(314,626471413061271037147977580700),(315,31133566511758590756855830),(317,940906369503238031822543355964),(319,14429610036),(322,959376683135295540),(323,309521886043736398337828888605),(324,954848892909838389),(325,389300641935232441916208542080267184160785),(326,1035937876733272169),(328,13489971252),(330,140200350220340),(335,17114144820),(338,140203706245335),(339,15101313169),(340,123709756727509),(342,2040037),(343,31133566511758590756855849),(344,9371981942711529709673),(349,136904566972468),(350,140203236565190),(352,123709756727453),(353,66526963753045),(354,1144050652847808599),(355,1035953272043544681),(356,2039861),(361,120960574849172),(365,140204712829133),(367,12617990309),(368,126034243374027727887212564),(370,1116980128896811128),(372,103366106849332),(405,118211795796118),(407,9335169515514951745656),(446,13134550211474074664996),(447,102762421346446116274118676),(450,1062977070777794724),(456,1116979577060253719),(458,16980091054),(460,15101313225),(464,102763306749625409194074141),(481,10067435560),(489,1098999269653364869),(493,9150287688079015387221),(496,17114325164),(508,292182262422707962826025254932),(520,140202162692255),(530,17114652849),(536,102266125492383),(537,3547423),(550,12819202207),(562,16644751479),(563,1098995421161300116),(589,3383639),(602,17114579116),(605,9924825742699498405954),(606,3514653),(607,3547445),(608,15237560108916392214578),(612,1540255),(614,139104663568468),(615,3547421),(616,3383583),(620,11812462749),(627,8560320698775009263749),(630,1148545462221480112),(634,118211594215559),(637,3481929),(642,900800198816596040),(645,139105000005852),(649,38386973855493776128655380),(653,14429520007),(658,1143994578694602878),(662,3514721),(666,3416421),(668,3481957),(671,2040039),(673,1008886589873487968),(674,1117012568181407864),(680,127555094257828),(684,102762273731957281459183645),(686,3416445),(690,3383679),(694,1843368),(702,17114300561),(703,122060220833990),(712,2039977),(720,623995532539951397781544075397),(735,14295302277),(739,118211795378312),(754,1144050653183541345),(755,77078319204407881946759340),(804,1376377),(805,1148557009576493229),(806,129757943029936),(808,114358941221000),(810,1148545463832150192),(817,108203214782563847118823494),(821,1866130252360779871084523250941964),(825,3416405),(826,124522938512046053061689376),(830,2040009),(832,954868135906754644),(833,1540265),(837,1116974629257904180),(838,139103590645948),(844,17114202271),(845,13490266278),(846,106393183302011025042898976),(850,1116972980930379896),(851,127554691563656),(853,3383655),(859,17114144925),(861,2941239),(863,16979984541),(867,10537205893),(878,12617900199),(886,13490266260),(887,1144030861974052948),(890,130857454641328),(891,1026918033095172228),(900,140204511650014),(901,2040021),(918,1144037459044016224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1a9403984ad0a49 0x5d4007827f003e 0x90c095819e8413 0x8ee03986248467) (w 0x8cc11fc01f095a 0x8242a180890316 0x824100810b0166 0x8fa059c10b0166)) (q (w 0x5d431081ef0256 0x188434186488317 0xf8439641ef82ea 0x7bc09581c9003e) (w 0x62e0ba86210316 0x2bc05d80410ad9 0x2ce08580b30316 0x48400f410b8966))) (q (q (w 0x7a085c10b0317 0x12c429241ef8966 0x62e257818a8403 0x42c05981750c82) (w 0x42e04481128167 0x1a92089c6bb034d 0x2ca057c0a9015e 0x3d402440b380e6)) (q (w 0x7bc300803f040e 0x12cc30040498166 0x69e2f2862081eb 0x7be16e84ad03f5) (w 0x7bc104c0390c0d 0x23c05981ef85ba 0x96c00f82950462 0x186c0a6862e811f)))) (q (q (q (w 0x150c10086a48467 0x52e0a5803e8403 0x8240a584ad0009 0xac100810b048e) (w 0xa5405982dd0416 0x642648121003e 0xba411840198336 0x42c00c80bc8217)) (q (w 0x1e400f40198336 0x4860c286348217 0x12bc0a5c1f90c49 0x7e614a80190cfa) (w 0x19f40fc80430c81 0x42c24482950032 0xa4437b40198166 0x6240cf808f048e))) (q (q (w 0x9a416f81f50d06 0xd8200cc19b0032 0x48c039808f84a6 0x4ac05982dd0162) (w 0x9a407f83990396 0x1bb40158019016e 0x1413886808217 0x83414d8014800b)) (q (w 0x65c08282d708ce 0x56022807d04e2 0x7c0e481630009 0x5c01c40058256) (w 0x5a400a8005008b 0x45c111817d04ae 0xb74058826100f6 0x7040e481cb0166))))) (q (q (q (q (w 0xac0ba810b0032 0x3740f94005816e 0x2dc00282a70306 0x56039860a800b) (w 0x64095801f02c6 0xac027407b82ea 0xe2027c0bd00ca 0x5d403d801700e6)) (q (w 0x1402780b305ba 0x112002c2690216 0x724218804585ba 0x5b2027c0b30382) (w 0x4bc11e80b1050a 0x45a032c1c905ba 0xa140f7407b8aa2 0x7c05982dd0162))) (q (q (w 0x4cc0f9844d0256 0x2f405b806500f6 0x7c0e480b30056 0x140ba804f0256) (w 0x1414f80190216 0x126c1498674800b 0x161c07185748057 0x52a027c0e70b2e)) (q (w 0x1902032c6010e16 0x2f203dc4af0966 0x1c2c03d407d8096 0x4ac00f80650dde) (w 0x19603980050032 0x190429f812102a9 0x29c2ce80a50966 0x61203dc2ab0c4a)))) (q (q (q (w 0x19f40aa861d023e 0x29425686210a7e 0x1dc03d84af0b2e 0x60c0f981d900fa) (w 0x1400c812b003e 0x2cc03282ab00e6 0x724055406380c6 0x1cb2032c0190382)) (q (w 0x1cc095801f0966 0x7c0d38019000a 0x1cc00280190256 0x1674015822c80f7) (w 0x7fc257860b0af6 0xae16e825f05f2 0x61411982bb00ed 0xbd40ee80a504ee))) (q (q (w 0x165c30e83190556 0xac31285870c02 0x1ec29f81550e16 0x1cc0318065009e) (w 0x4ac00f81cb0166 0x23a002c0050032 0x7f200cc39901fe 0x1cc0fd402b81de)) (q (w 0x264015c2dd0056 0x1a2a031c0b3000a 0xabc317406582ea 0xab40aa831900ee) (w 0x244320858f0b22 0x14031806500d2 0x112032c0730166 0x58434582690032)))))) (q (q (q (q (q (w 0x24405982dd02ea 0x127403180050132 0x1cc2f2401980ca 0x6411a81550c42) (w 0xfa031c0b300d2 0x1dc05980630762 0x1a2c09f860080cb 0x2cc0aa806500f7)) (q (w 0x8d400c80050132 0x26403d80b280cb 0x8d400281550032 0x12425682b080f7) (w 0x1a406880630222 0xf5c353819500f6 0xe3400280990166 0x194014804d0032))) (q (q (w 0x640c586008053 0x26400a80050132 0x7fc2894015800a 0x9a42cb404980d2) (w 0x141c24d82630682 0x1fc02485870346 0xaac00280990122 0x640148015023e)) (q (w 0x1260598155043a 0x1672031c0190475 0x98c19d807304d2 0x18c0d685070936) (w 0xaac002807f0092 0x2cc0148015023e 0xfa024c1550032 0x1a9a031c64103d2)))) (q (q (q (w 0xb1c146804101f6 0x17e4282803f074e 0x1404480950166 0x12400a8029071a) (w 0x534039806280cb 0x2cc0148015071a 0x4e431040298092 0x5402480650052)) (q (w 0x189a00ac0b30032 0x1a9c09d80fb022a 0x1dc02080150302 0x2541da83bb0046) (w 0x661d380050112 0x1a400a84b30c39 0x1a6a011c0b3002e 0xaf40214029822a))) (q (q (w 0x8a401482c3040e 0x8c059801701a2 0xa602080768047 0x1a401184b30be1) (w 0x6605980170032 0x5c00c84b30a85 0x1a40028089012a 0x1cc32040178166)) (q (w 0x6600b80b30136 0x1a9400c81bf0c41 0x18c40028089012a 0x11200cc015002e) (w 0x64059826900e6 0x1a6411685988047 0x18840a68641084a 0x68c283849b0046))))) (q (q (q (q (w 0x18c400c85f905ea 0x24403f80170b16 0x5e0598015000a 0xfc16e82690071) (w 0x6603980b3002e 0x1a40df84af0c41 0x25435280150c62 0x190400c80050112)) (q (w 0x2cc00b803f00e6 0x63401580b2802f 0x540028099002e 0x63403c801f01ea) (w 0x1404c80150166 0x5ca002c175002e 0xb2400240158d6e 0x66049801a802f))) (q (q (w 0x108200dc23706d1 0x100411784250502 0x1c2200fc3bd057a 0x8e1aa809d0882) (w 0x5fa015c1ab0009 0xe621184950906 0xc6c06a80ad0339 0x5c0d586a4807f)) (q (w 0xf5c03b4041800a 0x12614181cc8087 0x7da031c1e503e1 0xecc080406588ae) (w 0x16e0b4805a80d3 0x1da039c17900ed 0x5c403b407981ee 0x1f60c0807680f7)))) (q (q (q (w 0x1da03fc3cd00ed 0xf1c03b40898782 0x12e0258076811f 0x1da026c04d00ed) (w 0x45403b4047808e 0x25607c80768123 0x1da04cc0fd00ed 0x4d403b409b826e)) (q (w 0x1de09d8076813b 0x29e021804d0495 0x75a055c07d039d 0xc0db40ad8366) (w 0x1f403f84228163 0x16fa059c2a107da 0xa428d40d1808e 0x376045804081ab))) (q (q (w 0xcaa071c4f50231 0x26427340e78372 0x322044c08906e6 0xacc07340998226) (w 0xfa4078837a81cf 0x108c12282ea81eb 0x12d404a83ef070a 0x1afa07bc2b906a2)) (q (w 0x1f40fa40f980fa 0x96403140fb849e 0x3f60e881f480c7 0x59c346810900c9) (w 0x1960bd83bd07d6 0x1c005800d0081 0x4c25d8056800f 0x2e06680cf0186))))))) (q (q (q (q (q (q (w 0x97403a8221000d 0xfc0358006801b 0x7cc04681b303ae 0x1f400281cf03ea) (w 0x1bd414c80068027 0x94047807d0caa 0x23400340258802 0x1a01fc11d0552)) (q (w 0x15e08e82c1024a 0x11e01480470081 0x1ae0a881570279 0x13b40a280f7000d) (w 0x1c203ac04300fa 0x1c6021804d03d6 0x10041528023000d 0x1f4200808f0dea))) (q (q (w 0x23604b80408047 0x3de021804d0409 0x1a076c07f01d9 0x1074220840b038a) (w 0xb6c0a040078846 0x51c02040ff82d6 0x1a080c2b30116 0x1fc240850b07d6)) (q (w 0x1e0e9807d0a16 0xb541e980d501b9 0x37630384cd0566 0x6a418880f907b6) (w 0x11a07cc6210c7e 0x6a405e80b70152 0xc5c303858b0126 0x3e631080f90626)))) (q (q (q (w 0x18fc18c803f0c0d 0x162a01fc0f9001e 0x5c07c803f00ae 0xfac326832e807f) (w 0x116403e800700fe 0xa8c02c806e800f 0x3fa018c1410062 0x4f202bc15f065e)) (q (w 0x2ba02cc3850326 0xacc07382210b42 0x2bc08081c680df 0xacc22e806f0112) (w 0x171c06380408113 0x181c26682b301aa 0x8940ef4041809a 0x35406e8007065e))) (q (q (w 0x6a426686070566 0x4c2003c6210106 0x3041338053085a 0x33c16585590186) (w 0x133c3398565019a 0xda429885290a4e 0x39417f80850526 0x8402d40c7867a)) (q (w 0x7d405a809d072a 0x1f40258213025a 0x9d413680388043 0x40c03f83eb0d1a) (w 0x6ec0c781d50c56 0x162c04282bf0c42 0xe5400e806c8073 0x4b40fa80af013a))))) (q (q (q (q (w 0x1f402580210426 0x15dc01c80c6803b 0x46c2cc81dd003a 0x162c23785e9007e) (w 0x6a431080830c42 0x1e31885f9000e 0x14b4331801b06f9 0x138c27286ab0a72)) (q (w 0x26200dc3ab09be 0x1840cc402188de 0x14f421980d901ae 0x40d0825501ea) (w 0x61c010810f021a 0x174013402186e2 0x8e412a82370002 0x14b41be80f506d2))) (q (q (w 0x15242a085470a6a 0x840ed81a50192 0xfec00d81910102 0x9e40a4841f0362) (w 0x3ac03c829304da 0x83c04e857705a6 0x4404b803104ca 0xeac19b8141008e)) (q (w 0x27c05480af06e2 0x39c315811901b6 0x354044806300de 0x17a431b803f00fa) (w 0x18c423781870bf2 0x39402b863f037a 0x1c32084110b32 0x460d4858b0c42)))) (q (q (q (w 0x26c09e80290231 0x14b434e80ec8037 0x12d427283370282 0x6c07580950322) (w 0x1f40c3803f00fe 0x87c01d80268043 0x68402f810d0146 0x2fc12880e90016)) (q (w 0xf9c06682110186 0x93426786ab09f6 0x3c428885070a1a 0xdfc10183ab01e6) (w 0x8431581d506e2 0x3ec31f8063037a 0x1f434c859901ca 0x11bc2f48637007e))) (q (q (w 0xbfc2c580850c62 0x190400886070352 0x1e31085f9000e 0x8ac21080490afd) (w 0x181c06e832f0806 0x14a2005c08f00fa 0x1941b4862b05c2 0x2c15f808505fe)) (q (w 0x15dc027833d0526 0xfc08d801d0b32 0x8c32086210b16 0x188401186410106) (w 0x1e2fc80070352 0xbc0fa819d0159 0x474007807d03e6 0x1c006802d0017)))))) (q (q (q (q (q (w 0xb4011800a801b 0x462003c007001a 0x4144825502ba 0x28c05080c10172) (w 0x12f414580cd013e 0x14c02a805109a2 0x64433584df09ca 0xc0b24001830e)) (q (w 0x6ec08481ed020e 0xafc04285770002 0x18fc020801d01fa 0x17a401f81dd095e) (w 0x4f407580770c6e 0x162c072804300fa 0x85c2cc8641067a 0x192a000c007009a))) (q (q (w 0x1b741f080e3087a 0x89a005c24f03da 0x18c08c800302de 0x1dc00080750016) (w 0x1c021807d009a 0x34a000c6210352 0x13409e80770122 0x40d483c500fa)) (q (w 0x6a40384001800e 0x11a000c0070002 0xe05d80b7010e 0x2a405780470d8d) (w 0x60d480010006 0xe26c80730195 0x18fa000c0170001 0x70a003c0010432)))) (q (q (q (w 0xe26c800300f6 0x2e00082c50c29 0x4f2006c07d0d32 0x23c200801f0436) (w 0x5641f0400f80fa 0x15dc2be865103e6 0x149c1b4828f0526 0x3c318814f0936)) (q (w 0x18540d785f900fa 0x100413d400f86c6 0xb8c318842d011e 0x149c2ae849b029e) (w 0x119414983690a52 0x2c007804b0aee 0x1f4244831701ca 0xcec1b181af0bf2))) (q (q (w 0x430a800d0b32 0x162c05582c4801f 0x3e0008615001e 0x1072008c6990589) (w 0x1f420085e700d6 0x29c167830e803b 0xcc01b80c50172 0x7b425181190012)) (q (w 0x50c0358153083a 0x121400e80b1020e 0xd407b85450252 0x13409e80770002) (w 0x18c021807d09da 0x49c1fc40098156 0xbcc2ac80850a22 0xc5c00486070556))))) (q (q (q (q (w 0xcec00580ab0b16 0x4f407580110b32 0x1f4007804d0086 0x1c24480010c2a) (w 0x29430a40098352 0x2400685990002 0xecc0348240801b 0xcdc149803d043a)) (q (w 0x15dc0da863101c2 0x13240c1817f084a 0x1664005869903ce 0x6bc2fc809f014a) (w 0x241b180010c2a 0x784033400d801a 0x5fc0bb81b501be 0x1a640f184c90306))) (q (q (w 0x27c006800b0722 0x2600086150012 0x1c0de80150b15 0x232003c0090016) (w 0xb941e180b70116 0x8541b7400981a2 0x24c00c80bd087a 0x2e310832701a2)) (q (w 0x162006c0ab0089 0xddc31580b300fe 0x141c25f84c10322 0xbd414383a10a22) (w 0x2430382ab010a 0x1854320819d08fa 0x18fc0c3800108ca 0x162c0dd80710bf2)))) (q (q (w 0x6cc0eb815302b6 0x1f40fa80ef03e6 0x18aa004c0070c42 0x1fc18c80a504ee) (w 0x18c400d86070b32 0x2401280130d32 0x162c12c81d702a6 0x3bc31f80010c2a)) (q (w 0x7cc0d980710bf2 0x1c310807d03ea 0xc00686068013 0x185403880090016) (w 0xb400386210002 0xac00b80070c42 0xa 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h58 h64 h76 h80 h81 h92 h96 h108 h120 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1724,(R u120 Z2837 120),Z4115⟩,⟨Z465,(R u101 Z1985 101),(R u121 Z3137 121),Z465⟩,⟨Z929,Z2235,Z3665,Z929⟩,⟨(R u120 (R u96 Z1226 96) 120),Z2588,Z3944,(R u120 (R u96 Z1226 96) 120)⟩⟩,⟨⟨(R u65 Z69 65),Z1796,(R (R u120 Z2910 120) u128 128),Z4138⟩,⟨(R u27 Z524 27),(R u120 Z2051 120),Z3237,(R u27 Z524 27)⟩,⟨(R u28 Z994 28),Z2361,Z3735,(R u28 Z994 28)⟩,⟨(R Z1338 u92 92),(R Z2644 u123 123),Z3983,(R Z1338 u92 92)⟩⟩,⟨⟨(R u76 Z175 76),Z1843,(R u121 Z2939 121),Z4166⟩,⟨Z621,Z2121,Z3341,Z621⟩,⟨(R u85 Z1060 85),Z2401,Z3786,(R u85 Z1060 85)⟩,⟨(R u96 Z1527 96),Z2677,Z4031,(R u96 Z1527 96)⟩⟩,⟨⟨Z309,(R u101 Z1901 101),(R u121 Z2982 121),Z309⟩,⟨(R Z773 u80 80),Z2192,Z3566,(R Z773 u80 80)⟩,⟨(R u85 Z1157 85),Z2434,Z3876,(R u85 Z1157 85)⟩,⟨(R u96 Z1583 96),(R u101 (R u85 Z2745 85) 101),Z4080,(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1752,(R u120 Z2841 120),Z4122⟩,⟨(R u76 Z488 76),(R u101 Z1996 101),Z3158,(R u76 Z488 76)⟩,⟨Z936,(R u101 Z2304 101),Z3708,Z936⟩,⟨(R u121 Z1268 121),Z2592,Z3956,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z115 65),Z1801,(R u57 Z2922 57),Z4143⟩,⟨(R u76 Z542 76),Z2064,(R (R Z3260 u123 123) u128 128),(R u76 Z542 76)⟩,⟨(R u28 Z1007 28),Z2369,Z3759,(R u28 Z1007 28)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z2649,Z4015,(R u28 (R u27 Z1396 27) 28)⟩⟩,⟨⟨(R u76 Z182 76),(R Z1866 u108 108),(R u121 Z2943 121),(R u76 Z182 76)⟩,⟨Z678,(R Z2142 u58 58),Z3451,Z678⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2413,Z3792,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u96 Z1537 96),(R u120 Z2684 120),Z4037,(R u96 Z1537 96)⟩⟩,⟨⟨(R Z352 u69 69),(R u37 Z1915 37),(R u57 Z3011 57),(R Z352 u69 69)⟩,⟨Z792,Z2214,Z3572,Z792⟩,⟨(R u85 Z1169 85),Z2457,Z3883,(R u85 Z1169 85)⟩,⟨Z1599,Z2771,Z4097,Z1599⟩⟩⟩,⟨⟨⟨Z35,Z1758,(R u120 Z2889 120),Z4126⟩,⟨(R u76 Z497 76),Z2016,Z3204,(R u76 Z497 76)⟩,⟨Z968,Z2329,Z3715,Z968⟩,⟨(R Z1313 u58 58),Z2607,Z3963,(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z125 65),Z1814,(R u57 Z2926 57),Z4151⟩,⟨(R Z564 u91 91),(R u57 Z2076 57),(R u64 Z3270 64),(R Z564 u91 91)⟩,⟨Z1031,Z2377,Z3764,Z1031⟩,⟨Z1447,Z2656,Z4022,Z1447⟩⟩,⟨⟨Z258,(R u37 (R Z1888 u5 5) 37),(R u121 Z2974 121),Z258⟩,⟨(R Z720 u80 80),(R Z2164 u108 108),Z3460,(R Z720 u80 80)⟩,⟨(R u85 Z1106 85),Z2420,Z3837,(R u85 Z1106 85)⟩,⟨(R u96 Z1541 96),Z2689,Z4041,(R u96 Z1541 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1935 101),(R u57 (R u27 Z3015 27) 57),(R Z403 u80 80)⟩,⟨Z901,(R (R Z2221 u108 108) u123 123),Z3579,Z901⟩,⟨(R u96 Z1213 96),(R u57 Z2490 57),Z3900,(R u96 Z1213 96)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u120 Z2793 120),Z4105,(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1765,(R u120 Z2897 120),Z4132⟩,⟨(R u76 Z501 76),(R u120 Z2045 120),(R Z3208 u128 128),(R u76 Z501 76)⟩,⟨(R (R Z988 u81 81) u91 91),Z2348,Z3721,(R (R Z988 u81 81) u91 91)⟩,⟨Z1333,Z2626,Z3978,Z1333⟩⟩,⟨⟨Z141,Z1833,(R u121 Z2931 121),Z4157⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u121 Z2102 121),Z3327,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1039 u92 92),Z2388,Z3780,(R Z1039 u92 92)⟩,⟨(R u85 Z1488 85),Z2663,Z4026,(R u85 Z1488 85)⟩⟩,⟨⟨Z286,(R u101 Z1892 101),(R u121 Z2978 121),Z286⟩,⟨Z749,Z2168,Z3510,Z749⟩,⟨(R u85 Z1110 85),Z2428,Z3866,(R u85 Z1110 85)⟩,⟨Z1553,Z2697,Z4045,Z1553⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1939 101),(R (R (R (R Z3101 u92 92) u108 108) u123 123) u128 128),(R u65 Z437 65)⟩,⟨Z922,Z2228,Z3654,Z922⟩,⟨(R u96 Z1219 96),(R Z2562 u58 58),Z3916,(R u96 Z1219 96)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2804,Z4111,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1726,(R u120 Z2838 120),Z4117⟩,⟨Z466,(R u101 Z1986 101),(R u121 Z3138 121),Z466⟩,⟨(R Z930 u81 81),Z2240,Z3668,(R Z930 u81 81)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z2589,Z3950,(R u120 (R u96 Z1228 96) 120)⟩⟩,⟨⟨(R u65 Z70 65),Z1797,(R (R u120 Z2911 120) u128 128),Z4139⟩,⟨(R u27 Z529 27),(R u120 Z2053 120),Z3257,(R u27 Z529 27)⟩,⟨(R u28 Z1000 28),Z2366,Z3737,(R u28 Z1000 28)⟩,⟨(R Z1340 u92 92),(R Z2645 u123 123),Z4006,(R Z1340 u92 92)⟩⟩,⟨⟨(R u76 Z176 76),Z1844,(R u121 Z2940 121),Z4167⟩,⟨Z622,(R Z2138 u58 58),Z3349,Z622⟩,⟨(R u85 Z1062 85),Z2409,Z3787,(R u85 Z1062 85)⟩,⟨(R u96 Z1529 96),(R u120 Z2678 120),Z4032,(R u96 Z1529 96)⟩⟩,⟨⟨Z334,(R u101 (R Z1904 u69 69) 101),(R u57 Z3002 57),Z334⟩,⟨Z779,Z2193,Z3568,Z779⟩,⟨(R u85 Z1159 85),Z2435,Z3878,(R u85 Z1159 85)⟩,⟨(R u96 Z1587 96),(R u101 (R u85 Z2746 85) 101),Z4086,(R u96 Z1587 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1753,(R u120 Z2842 120),Z4123⟩,⟨(R u76 Z489 76),(R u101 Z1998 101),(R u64 Z3172 64),(R u76 Z489 76)⟩,⟨(R u27 Z945 27),(R u101 Z2307 101),Z3710,(R u27 Z945 27)⟩,⟨(R u121 Z1271 121),Z2593,Z3958,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z116 65),Z1808,(R u57 Z2923 57),Z4145⟩,⟨(R u76 Z543 76),(R u57 Z2067 57),(R (R Z3262 u123 123) u128 128),(R u76 Z543 76)⟩,⟨Z1012,Z2370,Z3760,Z1012⟩,⟨(R u28 (R u27 Z1398 27) 28),Z2650,Z4017,(R u28 (R u27 Z1398 27) 28)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1868 u108 108),(R u121 Z2944 121),(R u76 Z184 76)⟩,⟨Z684,(R Z2143 u58 58),Z3454,Z684⟩,⟨(R u21 Z1086 21),Z2414,Z3830,(R u21 Z1086 21)⟩,⟨(R u96 Z1538 96),(R u120 Z2685 120),Z4038,(R u96 Z1538 96)⟩⟩,⟨⟨Z378,(R u101 Z1932 101),(R u57 (R u27 Z3012 27) 57),Z378⟩,⟨Z883,(R (R Z2217 u108 108) u123 123),Z3575,Z883⟩,⟨(R u85 Z1170 85),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3885,(R u85 Z1170 85)⟩,⟨(R Z1605 u91 91),(R u120 Z2790 120),Z4098,(R Z1605 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1760,(R u120 Z2891 120),Z4128⟩,⟨(R u76 Z498 76),Z2029,(R Z3205 u128 128),(R u76 Z498 76)⟩,⟨Z969,Z2341,Z3716,Z969⟩,⟨Z1320,Z2615,Z3964,Z1320⟩⟩,⟨⟨(R u65 Z128 65),Z1817,(R u57 Z2927 57),Z4152⟩,⟨(R u76 Z593 76),(R u121 Z2093 121),(R u64 Z3276 64),(R u76 Z593 76)⟩,⟨Z1034,Z2379,Z3775,Z1034⟩,⟨(R u85 Z1475 85),Z2657,Z4023,(R u85 Z1475 85)⟩⟩,⟨⟨Z261,(R u101 Z1889 101),(R u121 Z2975 121),Z261⟩,⟨(R Z723 u80 80),(R Z2165 u108 108),Z3462,(R Z723 u80 80)⟩,⟨(R u85 Z1107 85),Z2424,Z3840,(R u85 Z1107 85)⟩,⟨(R u96 Z1542 96),(R u120 Z2690 120),Z4042,(R u96 Z1542 96)⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1936 101),Z3052,(R Z404 u80 80)⟩,⟨Z903,Z2224,Z3620,Z903⟩,⟨(R u120 Z1215 120),(R u121 Z2516 121),Z3901,(R u120 Z1215 120)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R u120 Z2794 120),Z4106,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1771,(R u120 Z2904 120),Z4133⟩,⟨Z505,Z2046,(R Z3210 u128 128),Z505⟩,⟨Z989,Z2356,Z3722,Z989⟩,⟨(R Z1335 u92 92),Z2630,Z3979,(R Z1335 u92 92)⟩⟩,⟨⟨Z148,Z1839,(R u121 Z2932 121),Z4159⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u121 Z2106 121),Z3328,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,⟨(R Z1040 u92 92),Z2389,Z3782,(R Z1040 u92 92)⟩,⟨Z1500,Z2667,Z4027,Z1500⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1894 101),(R u121 Z2979 121),(R Z298 u69 69)⟩,⟨Z768,(R Z2169 u108 108),Z3521,Z768⟩,⟨(R u85 Z1111 85),Z2430,Z3873,(R u85 Z1111 85)⟩,⟨(R u27 Z1570 27),(R u37 (R u21 Z2716 21) 37),Z4047,(R u27 Z1570 27)⟩⟩,⟨⟨(R u65 Z447 65),(R u101 Z1941 101),(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z924,Z2229,Z3656,Z924⟩,⟨(R u120 Z1221 120),(R Z2563 u58 58),Z3917,(R u120 Z1221 120)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2806,Z4112,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1749,(R u120 Z2839 120),Z4119⟩,⟨Z478,(R u101 Z1987 101),(R u121 Z3143 121),Z478⟩,⟨(R Z932 u81 81),Z2276,Z3670,(R Z932 u81 81)⟩,⟨Z1235,Z2590,Z3951,Z1235⟩⟩,⟨⟨(R u65 Z71 65),Z1799,(R u57 Z2920 57),Z4140⟩,⟨(R u27 Z531 27),(R u120 Z2054 120),(R (R Z3258 u123 123) u128 128),(R u27 Z531 27)⟩,⟨(R u28 Z1003 28),Z2367,Z3756,(R u28 Z1003 28)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z2646 u123 123),Z4011,(R u28 (R u27 Z1346 27) 28)⟩⟩,⟨⟨(R u76 Z178 76),Z1845,(R u121 Z2941 121),(R u76 Z178 76)⟩,⟨(R Z665 u69 69),(R Z2140 u58 58),Z3372,(R Z665 u69 69)⟩,⟨(R u85 Z1066 85),Z2411,Z3789,(R u85 Z1066 85)⟩,⟨(R u96 Z1530 96),(R u120 Z2679 120),Z4033,(R u96 Z1530 96)⟩⟩,⟨⟨Z336,Z1905,(R u57 (R u27 Z3003 27) 57),Z336⟩,⟨Z781,Z2194,Z3569,Z781⟩,⟨(R u85 Z1166 85),(R u64 Z2438 64),Z3880,(R u85 Z1166 85)⟩,⟨(R u96 Z1588 96),Z2753,Z4088,(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1755,Z2849,Z4124⟩,⟨Z495,(R u101 Z1999 101),(R u64 Z3173 64),Z495⟩,⟨(R u27 Z954 27),(R u101 Z2310 101),Z3712,(R u27 Z954 27)⟩,⟨Z1288,Z2594,Z3959,Z1288⟩⟩,⟨⟨(R u65 Z117 65),Z1811,(R u57 Z2924 57),Z4146⟩,⟨(R u76 Z545 76),(R u57 Z2070 57),(R u64 Z3265 64),(R u76 Z545 76)⟩,⟨Z1018,Z2371,Z3762,Z1018⟩,⟨(R u28 (R u27 Z1403 27) 28),Z2651,Z4020,(R u28 (R u27 Z1403 27) 28)⟩⟩,⟨⟨(R u76 Z187 76),(R Z1869 u108 108),(R (R u121 Z2945 121) u123 123),(R u76 Z187 76)⟩,⟨Z694,Z2160,Z3456,Z694⟩,⟨(R u85 Z1103 85),Z2415,Z3833,(R u85 Z1103 85)⟩,⟨(R u96 Z1539 96),(R u120 Z2686 120),Z4039,(R u96 Z1539 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1933 101),(R u57 Z3013 57),(R Z400 u80 80)⟩,⟨Z896,(R (R Z2219 u108 108) u123 123),Z3577,Z896⟩,⟨Z1180,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3896,Z1180⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u120 Z2791 120),Z4100,(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1761,(R u120 Z2892 120),Z4130⟩,⟨(R u76 Z499 76),Z2042,(R Z3206 u128 128),(R u76 Z499 76)⟩,⟨Z972,Z2342,Z3718,Z972⟩,⟨Z1331,Z2616,Z3971,Z1331⟩⟩,⟨⟨(R u65 Z129 65),Z1818,(R u57 Z2928 57),Z4153⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u121 Z2096 121),Z3321,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R Z1036 u92 92),Z2380,Z3776,(R Z1036 u92 92)⟩,⟨(R u85 Z1481 85),Z2661,Z4024,(R u85 Z1481 85)⟩⟩,⟨⟨Z262,(R u101 Z1890 101),(R u121 Z2976 121),Z262⟩,⟨Z724,(R Z2166 u108 108),Z3463,Z724⟩,⟨(R u85 Z1108 85),Z2425,Z3854,(R u85 Z1108 85)⟩,⟨Z1544,(R u120 Z2691 120),Z4043,Z1544⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1937 101),(R u64 (R u28 Z3070 28) 64),(R Z405 u80 80)⟩,⟨Z920,Z2225,Z3652,Z920⟩,⟨(R u96 Z1216 96),Z2541,Z3909,(R u96 Z1216 96)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R u120 Z2795 120),Z4107,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1773,(R (R u120 Z2907 120) u128 128),Z4134⟩,⟨Z510,Z2048,Z3211,Z510⟩,⟨(R u28 Z991 28),Z2358,Z3724,(R u28 Z991 28)⟩,⟨(R Z1336 u92 92),(R Z2641 u123 123),Z3980,(R Z1336 u92 92)⟩⟩,⟨⟨Z160,Z1841,(R u121 Z2933 121),Z4161⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z2112,Z3337,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,⟨(R Z1041 u92 92),Z2392,Z3783,(R Z1041 u92 92)⟩,⟨Z1519,(R u120 Z2674 120),Z4028,Z1519⟩⟩,⟨⟨Z305,(R u101 Z1895 101),(R u121 Z2980 121),Z305⟩,⟨Z769,Z2170,Z3524,Z769⟩,⟨Z1129,Z2431,Z3874,Z1129⟩,⟨(R u27 Z1572 27),(R u101 (R u85 Z2736 85) 101),Z4048,(R u27 Z1572 27)⟩⟩,⟨⟨Z455,(R u37 Z1959 37),(R u57 Z3106 57),Z455⟩,⟨Z925,Z2231,Z3658,Z925⟩,⟨(R u96 Z1222 96),(R Z2565 u58 58),Z3940,(R u96 Z1222 96)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2823,Z4113,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1750,(R u120 Z2840 120),Z4121⟩,⟨(R u76 Z486 76),(R u101 Z1995 101),(R u121 Z3144 121),(R u76 Z486 76)⟩,⟨(R Z934 u81 81),Z2299,Z3707,(R Z934 u81 81)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2591,Z3952,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z113,Z1800,(R u57 Z2921 57),Z4141⟩,⟨(R u76 Z539 76),(R u120 Z2057 120),(R (R Z3259 u123 123) u128 128),(R u76 Z539 76)⟩,⟨(R u28 Z1006 28),Z2368,Z3758,(R u28 Z1006 28)⟩,⟨(R u27 Z1367 27),Z2647,Z4013,(R u27 Z1367 27)⟩⟩,⟨⟨(R u76 Z181 76),Z1857,(R u121 Z2942 121),(R u76 Z181 76)⟩,⟨(R Z668 u69 69),(R Z2141 u58 58),Z3394,(R Z668 u69 69)⟩,⟨(R u85 Z1068 85),Z2412,Z3791,(R u85 Z1068 85)⟩,⟨Z1533,(R u120 Z2680 120),Z4036,Z1533⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1912 37),(R u57 Z3010 57),(R Z349 u69 69)⟩,⟨Z786,Z2195,Z3570,Z786⟩,⟨(R u85 Z1168 85),(R u64 Z2443 64),Z3881,(R u85 Z1168 85)⟩,⟨(R u96 Z1589 96),Z2770,Z4090,(R u96 Z1589 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1756,Z2858,Z4125⟩,⟨(R u76 Z496 76),Z2011,(R Z3183 u58 58),(R u76 Z496 76)⟩,⟨(R u27 Z956 27),Z2325,Z3713,(R u27 Z956 27)⟩,⟨(R u28 Z1299 28),Z2595,Z3960,(R u28 Z1299 28)⟩⟩,⟨⟨(R u65 Z118 65),Z1813,(R u57 Z2925 57),Z4147⟩,⟨(R u76 Z547 76),(R u57 Z2074 57),(R u64 Z3267 64),(R u76 Z547 76)⟩,⟨Z1027,Z2372,Z3763,Z1027⟩,⟨(R u28 Z1409 28),Z2655,Z4021,(R u28 Z1409 28)⟩⟩,⟨⟨Z190,(R Z1870 u108 108),(R u121 Z2973 121),Z190⟩,⟨Z697,Z2161,Z3458,Z697⟩,⟨(R u85 Z1104 85),Z2416,Z3835,(R u85 Z1104 85)⟩,⟨(R u96 Z1540 96),Z2688,Z4040,(R u96 Z1540 96)⟩⟩,⟨⟨Z402,(R u101 Z1934 101),(R u57 (R u27 Z3014 27) 57),Z402⟩,⟨Z898,(R (R Z2220 u108 108) u123 123),Z3578,Z898⟩,⟨Z1182,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3897,Z1182⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R u120 Z2792 120),Z4102,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1763,(R u120 Z2895 120),Z4131⟩,⟨(R u76 Z500 76),(R u120 Z2043 120),(R Z3207 u128 128),(R u76 Z500 76)⟩,⟨(R (R Z983 u81 81) u91 91),Z2345,Z3719,(R (R Z983 u81 81) u91 91)⟩,⟨Z1332,Z2618,Z3972,Z1332⟩⟩,⟨⟨(R u65 Z130 65),Z1820,(R (R u57 Z2929 57) u58 58),Z4156⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R u121 Z2100 121),Z3325,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,⟨(R Z1037 u92 92),Z2382,Z3778,(R Z1037 u92 92)⟩,⟨(R u85 Z1487 85),Z2662,Z4025,(R u85 Z1487 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1891 101),(R u121 Z2977 121),(R Z270 u5 5)⟩,⟨Z747,(R Z2167 u108 108),Z3467,Z747⟩,⟨(R u85 Z1109 85),Z2427,Z3861,(R u85 Z1109 85)⟩,⟨Z1551,(R u120 Z2692 120),Z4044,Z1551⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1938 101),(R (R (R Z3100 u92 92) u123 123) u128 128),(R u65 Z434 65)⟩,⟨Z921,Z2226,Z3653,Z921⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2548,Z3915,(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2797,Z4109,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1775,(R (R u120 Z2909 120) u128 128),Z4136⟩,⟨Z512,(R u120 Z2049 120),(R u64 Z3213 64),Z512⟩,⟨Z992,Z2359,Z3733,Z992⟩,⟨(R Z1337 u92 92),(R Z2642 u123 123),Z3981,(R Z1337 u92 92)⟩⟩,⟨⟨(R u76 Z172 76),Z1842,(R u121 Z2934 121),Z4165⟩,⟨Z619,Z2117,Z3339,Z619⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2395,Z3784,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1520,Z2676,Z4029,Z1520⟩⟩,⟨⟨Z308,(R u101 Z1898 101),(R u121 Z2981 121),Z308⟩,⟨(R Z771 u80 80),Z2191,Z3563,(R Z771 u80 80)⟩,⟨(R u85 Z1156 85),Z2433,Z3875,(R u85 Z1156 85)⟩,⟨(R u96 Z1582 96),(R u101 (R u85 Z2742 85) 101),Z4049,(R u96 Z1582 96)⟩⟩,⟨⟨Z459,(R u37 Z1961 37),(R u121 Z3132 121),Z459⟩,⟨Z927,Z2234,Z3661,Z927⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z2567 u58 58),Z3943,(R u120 (R u96 Z1223 96) 120)⟩,⟨Z1712,Z2824,Z4114,Z1712⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
