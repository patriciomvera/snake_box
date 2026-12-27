import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2693902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855906) (lf 16107044971) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 125908377182341) (lf 57731273269289)) (node (node (lf 112710479093893) (lf 125353990062096) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 14027432133) (lf 7584211047)) (node (node (lf 47832446984211) (lf 1925283) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 14430134419) (lf 17249018103)) (node (node (lf 846764701413179532) (lf 13423370312) (lf 846764701413179532) (lf 846764701413179532)) (lf 139100905971885) (lf 123710025195679) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3506535) (lf 4630814725) (lf 4630814725)) (lf 127005338427527) (lf 118210990497927) (lf 128108608659625)) (node (node (lf 82209907429036952849055752) (lf 117658213859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226767) (lf 14027448519) (lf 62129856716849)) (node (node (lf 100615985488019) (lf 125355600674856) (lf 100615985488019) (lf 100615985488019)) (lf 16711606441) (lf 188022327394326) (lf 25636487230)) (node (node (lf 35736342749201) (lf 16644595832) (lf 35736342749201) (lf 35736342749201)) (lf 4228309023) (lf 12986944728738600452128) (lf 3440941))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (lf 11879653543) (lf 99135754491495030974873608) (lf 9150666052579048063144)) (node (node (lf 10403111059) (lf 116558836432926) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 53331750395977) (lf 9445818464107209818288)) (node (node (lf 32437673631771) (lf 12080472116) (lf 32437673631771) (lf 32437673631771)) (lf 12819341499) (lf 14967070931) (lf 1157563658807279808)) (node (node (lf 123705863954577) (lf 126458065109076) (lf 123705863954577) (lf 123705863954577)) (lf 11806208975238779502624) (lf 1062977070778040516) (lf 3375425))) (node (node (node (lf 13490004103) (lf 3473791) (lf 13490004103) (lf 13490004103)) (lf 1417261) (lf 1679555) (lf 62129722466349)) (node (node (lf 99516339626131) (lf 12886237248) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 132505178579145) (lf 991317)) (node (node (lf 33537319477269) (lf 136351656640566) (lf 33537319477269) (lf 33537319477269)) (lf 33538661785629) (lf 105181121531399715726983244) (lf 3383707)) (node (node (lf 1351717) (lf 15033262176) (lf 1351717) (lf 1351717)) (lf 1859779) (lf 9076870068535266394310) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (node (lf 30239321546759) (lf 16912449643) (lf 30239321546759) (lf 30239321546759)) (lf 8412670172895966150788) (lf 66527500738633)) (node (node (lf 918828892453707908) (lf 136349106503696) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 13758931085) (lf 7449927759)) (node (node (lf 47832446984199) (lf 16644333688) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036613654) (lf 6241820741) (lf 16980599003)) (node (node (lf 88521357615255) (lf 14362894422) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808194401697964) (lf 122610245099679) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 127007486173319) (lf 136904835915945)) (node (node (lf 7674566190327676371080) (lf 131951865233436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 118209782210711) (lf 136350717116456) (lf 118209782210711) (lf 118209782210711)) (lf 16711688373) (lf 122609976533143) (lf 141304224751857)) (node (node (lf 53330676293661) (lf 117661166649416) (lf 53330676293661) (lf 53330676293661)) (lf 105015642808479) (lf 140752589668560) (lf 3473717))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 114912455614661) (lf 9150666052578913616040)) (node (node (lf 14161240211) (lf 126454441230366) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 62128917192777) (lf 2023651)) (node (node (lf 102815008792731) (lf 138550545711156) (lf 102815008792731) (lf 102815008792731)) (lf 16845856923) (lf 16846119067) (lf 3195139)) (node (node (lf 15100813469) (lf 136353669906516) (lf 15100813469) (lf 15100813469)) (lf 12953575601) (lf 1062977070777794724) (lf 3506497))) (node (node (node (lf 13490004101) (lf 86871082516496) (lf 13490004101) (lf 13490004101)) (lf 7315234853) (lf 1794255) (lf 132507057823949)) (node (node (lf 12147990677) (lf 13423108168) (lf 12147990677) (lf 12147990677)) (lf 12282388627) (lf 132505178579089) (lf 1024053)) (node (node (lf 51131384569869) (lf 109964048269376) (lf 51131384569869) (lf 51131384569869)) (lf 106115557187765) (lf 53332690034775) (lf 3490067)) (node (node (lf 55528894308389) (lf 138553498501216) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692805) (lf 9076870068535266164902) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 56628540137479) (lf 138555109113976) (lf 56628540137479) (lf 56628540137479)) (lf 47833655336967) (lf 66528037642281)) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (lf 7449600047) (lf 5436465223) (lf 132507192058031)) (node (node (lf 12282159251) (lf 100066832859176) (lf 12282159251) (lf 12282159251)) (lf 12282290327) (lf 14295908500) (lf 141304224768189)) (node (node (lf 7010483411371519295630) (lf 15302418532) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356211759) (lf 1008928926708908190) (lf 3506473))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 8486466154191170060422) (lf 132506789388457)) (node (node (lf 7674638256168252833928) (lf 10940039198) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 14966972559) (lf 141303419363565)) (node (node (lf 1319063) (lf 12080144436) (lf 1319063) (lf 1319063)) (lf 1581225) (lf 1108007568553951382) (lf 141304224686273)) (node (node (lf 10805829789) (lf 13422649416) (lf 10805829789) (lf 10805829789)) (lf 1581121) (lf 1153045214564843680) (lf 3424567))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 936859236700815496) (lf 1958123)) (node (node (lf 46731190509587) (lf 138549069316126) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607917) (lf 101553310987325458780586000) (lf 2056403)) (node (node (lf 120409073901723) (lf 109963377180726) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 53332555816989) (lf 3293443)) (node (node (lf 15100813457) (lf 126458199326806) (lf 15100813457) (lf 15100813457)) (lf 17248559281) (lf 1612349146718330950) (lf 3162439))) (node (node (node (lf 13490266249) (lf 100065222246416) (lf 13490266249) (lf 13490266249)) (lf 11879686309) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 14295670933) (lf 14362632278) (lf 14295670933) (lf 14295670933)) (lf 1387141674136010772) (lf 132506252353681) (lf 16712130791)) (node (node (lf 86322065875085) (lf 125357211287616) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021045) (lf 53332690001951) (lf 3326231)) (node (node (lf 99517413531813) (lf 131956697071716) (lf 99517413531813) (lf 99517413531813)) (lf 125907840344261) (lf 66527500755045) (lf 3359055)))) (node (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 118211393167559) (lf 108807751488355205487820840)) (node (node (lf 113811198828687) (lf 105563585773596) (lf 113811198828687) (lf 113811198828687)) (lf 16040468655) (lf 7449731143) (lf 1080995317913600174)) (node (node (lf 14429708439) (lf 109962437656616) (lf 14429708439) (lf 14429708439)) (lf 1499317) (lf 1761367) (lf 140754468946108)) (node (node (lf 8191210140077751713934) (lf 1925315) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362592287) (lf 53332690051153) (lf 3244331))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (lf 10920940888539839889416) (lf 57729796874311) (lf 136905372803273)) (node (node (lf 1234000593027235859) (lf 105563719991326) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737416572945) (lf 53331750412361) (lf 141303419314385)) (node (node (lf 1220745) (lf 117659824472116) (lf 1220745) (lf 1220745)) (lf 1116998272919437480) (lf 1794139) (lf 141303956119745)) (node (node (lf 10805829777) (lf 138551887888456) (lf 10805829777) (lf 10805829777)) (lf 35738221944865) (lf 1876069) (lf 3391803))) (node (node (node (lf 9731907719) (lf 3359103) (lf 9731907719) (lf 9731907719)) (lf 1532079) (lf 647245) (lf 68727060930661)) (node (node (lf 10182981046450943836164) (lf 12080930868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 132504104607889) (lf 132506252353743) (lf 1728691)) (node (node (lf 981886983952621714) (lf 125356540198966) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977629) (lf 68725987057741) (lf 3449251)) (node (node (lf 1351843) (lf 136353804124246) (lf 1351843) (lf 1351843)) (lf 581699) (lf 1612349146650951718) (lf 3408201))) (node (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 7315497029) (lf 139104127393965)) (node (node (lf 117110136283269) (lf 15302156388) (lf 117110136283269) (lf 117110136283269)) (lf 12148056213) (lf 14430150867) (lf 16577781943)) (node (node (lf 720662262378037388) (lf 131954281152576) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115557073053) (lf 6376087583) (lf 3211553)) (node (node (lf 125905424130181) (lf 15772467302) (lf 125905424130181) (lf 125905424130181)) (lf 125907571875973) (lf 62129454243913) (lf 3408215))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 16108052592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7822338331541218279556) (lf 66528037642341)) (node (node (lf 112711552966797) (lf 126453501706256) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 15906513101) (lf 62129856897103)) (node (node (lf 30238650327047) (lf 16107044899) (lf 30238650327047) (lf 30238650327047)) (lf 170428463505446) (lf 14698569875) (lf 16712130793)) (node (node (lf 1302559) (lf 14227767363) (lf 1302559) (lf 1302559)) (lf 139100905971869) (lf 123710025162959) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (lf 127005875298439) (lf 127007083520135) (lf 136905372803303)) (node (node (lf 97316511015053) (lf 123155772080156) (lf 97316511015053) (lf 97316511015053)) (lf 16040583343) (lf 14966989007) (lf 13577312605488510992464)) (node (node (lf 118208171532435) (lf 126455112319016) (lf 118208171532435) (lf 118208171532435)) (lf 2039991) (lf 1540282755446259734) (lf 25636356158)) (node (node (lf 53330676293663) (lf 16912449603) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405471) (lf 1585320401457250336) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (lf 97318121824393) (lf 12101532526851584983048) (lf 8855486620552901755048)) (node (node (lf 12013723795) (lf 117658348077086) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 62127843418185) (lf 9445818464106941382832)) (node (node (lf 50029725442067) (lf 15772057652) (lf 50029725442067) (lf 50029725442067)) (lf 12685107355) (lf 16846151899) (lf 1157561459784024256)) (node (node (lf 123708011454623) (lf 14227955796) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3408193))) (node (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (lf 4094042157) (lf 1794253) (lf 110016824881924623630630956)) (node (node (lf 117108525670547) (lf 1335363) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 114912724066449) (lf 991285)) (node (node (lf 51129505521685) (lf 138550679928886) (lf 51129505521685) (lf 51129505521685)) (lf 68723570810925) (lf 105181121531399715726917660) (lf 3457297)) (node (node (lf 29140078370853) (lf 15772418144) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 9076870068535266394278) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 16913358972) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 66527500738601)) (node (node (lf 87420906365063) (lf 138548129792016) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 15906480269) (lf 7449927727)) (node (node (lf 10256632915856606773254) (lf 16912449571) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1396149973036613654) (lf 1531274456545656852) (lf 16980598971)) (node (node (lf 87421577519247) (lf 15033172035) (lf 87421577519247) (lf 87421577519247)) (lf 1564735) (lf 122609976598687) (lf 3375401))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 127008023044231) (lf 128108608430249)) (node (node (lf 7674638247921714299016) (lf 136349911810076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 16040714439) (lf 13577312605488242360368)) (node (node (lf 118209782145159) (lf 138549740404776) (lf 118209782145159) (lf 118209782145159)) (lf 1482921) (lf 135804653068439) (lf 141304224751841)) (node (node (lf 53330676293649) (lf 123158724870216) (lf 53330676293649) (lf 53330676293649)) (lf 864796144299327662) (lf 123709957996704) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 110514274869385) (lf 893035)) (node (node (lf 7748434236364146507923) (lf 15771877406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 53331750363153) (lf 2023635)) (node (node (lf 120407194837147) (lf 105565330604086) (lf 120407194837147) (lf 120407194837147)) (lf 9224227824150620029082) (lf 1126021967331868826) (lf 3227907)) (node (node (lf 106113677893777) (lf 138552693194836) (lf 106113677893777) (lf 106113677893777)) (lf 17248559295) (lf 1892455) (lf 3522881))) (node (node (node (lf 11342585993) (lf 10939924496) (lf 11342585993) (lf 11342585993)) (lf 7315365933) (lf 1925327) (lf 132507057823917)) (node (node (lf 14295474325) (lf 14227767331) (lf 14295474325) (lf 14295474325)) (lf 12550824083) (lf 132506252353737) (lf 827477)) (node (node (lf 85837127663780156267462668) (lf 116561118134336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115557187741) (lf 6510338139) (lf 3178773)) (node (node (lf 55528088969221) (lf 126459138850916) (lf 55528088969221) (lf 55528088969221)) (lf 55530236715013) (lf 9076870067985174806694) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 62129453998121)) (node (node (lf 113810124972175) (lf 92369446043676) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 6376005711) (lf 132507191861423)) (node (node (lf 14429642899) (lf 105564391079976) (lf 14429642899) (lf 14429642899)) (lf 9076653868811560468630) (lf 117112082825364) (lf 141304224653501)) (node (node (lf 8191075032088930599054) (lf 15435874371) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356211743) (lf 1008928926440472734) (lf 3522857))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727649128457) (lf 8486466157489704943750) (lf 136904835899593)) (node (node (lf 1204243) (lf 92369580261406) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 16040714383) (lf 141303419363537)) (node (node (lf 1237129) (lf 13087703092) (lf 1237129) (lf 1237129)) (lf 16711688361) (lf 1108003719927611542) (lf 141304224555201)) (node (node (lf 88521357631633) (lf 15772221512) (lf 88521357631633) (lf 88521357631633)) (lf 35738356260913) (lf 140752589553824) (lf 3473719))) (node (node (node (lf 40134925950983) (lf 3187075) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 1044945627757707400) (lf 1925347)) (node (node (lf 29139004465157) (lf 11274616867) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833297) (lf 123709085573321) (lf 2056371)) (node (node (lf 837756402579759250) (lf 116560447045686) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 53332555767885) (lf 3326211)) (node (node (lf 15101075617) (lf 14362173526) (lf 15101075617) (lf 15101075617)) (lf 9445602264933595480224) (lf 1612349146718330918) (lf 3227975))) (node (node (node (lf 7379454313395251101828) (lf 105562780467216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685025453) (lf 6241787981) (lf 139104127590605)) (node (node (lf 99516339626117) (lf 15033172003) (lf 99516339626117) (lf 99516339626117)) (lf 12148170901) (lf 8855446076609906966728) (lf 16712130775)) (node (node (lf 103914386186389) (lf 126456722931776) (lf 103914386186389) (lf 103914386186389)) (lf 139100906021021) (lf 6510338127) (lf 3277083)) (node (node (lf 95119098552453) (lf 136354743648356) (lf 95119098552453) (lf 95119098552453)) (lf 112713432342661) (lf 57731273498697) (lf 3211601)))) (node (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 127007486189767) (lf 132506789404901)) (node (node (lf 927837190414786694) (lf 13087506460) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 5302181903) (lf 1076488969238724782)) (node (node (lf 12282159239) (lf 116559507521576) (lf 12282159239) (lf 12282159239)) (lf 1581239) (lf 52232641372183) (lf 139105000063164)) (node (node (lf 1318945) (lf 16107044931) (lf 1318945) (lf 1318945)) (lf 4228341815) (lf 53332690051105) (lf 3260715))) (node (node (node (lf 4765048839) (lf 3441009) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331929608) (lf 44535120453641) (lf 136905372803241)) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 62127843434569) (lf 9445818464107210014928)) (node (node (lf 1319049) (lf 123157382692916) (lf 1319049) (lf 1319049)) (lf 4228358203) (lf 6376104027) (lf 141303419248833)) (node (node (lf 12953329823) (lf 117661971955796) (lf 12953329823) (lf 12953329823)) (lf 11806208975238779502624) (lf 130307766132933) (lf 3440955))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (lf 1925295) (lf 745551) (lf 62129722662989)) (node (node (lf 10537312403) (lf 12214255651) (lf 10537312403) (lf 10537312403)) (lf 7084346957107568115856) (lf 123709085573265) (lf 1126035161941164210)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 53332555702301) (lf 3482023)) (node (node (lf 1368227) (lf 138552827412566) (lf 1368227) (lf 1368227)) (lf 1614019) (lf 128108608413863) (lf 3424585))) (node (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 1237015) (lf 15435874339) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 14698586323) (lf 16577650871)) (node (node (lf 846764701413228692) (lf 136352327729216) (lf 846764701413228692) (lf 846764701413228692)) (lf 139101174472877) (lf 6376054863) (lf 3244321)) (node (node (lf 125906229502117) (lf 131956831289446) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 62129454243881) (lf 3424599))))) (node (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 16643981419) (lf 1368103) (lf 1368103)) (lf 8412634141899923931268) (lf 62129454227529)) (node (node (lf 774704907479523460) (lf 15771762704) (lf 774704907479523460) (lf 774704907479523460)) (lf 8707709976289488437388) (lf 14027432077) (lf 7584211023)) (node (node (lf 47830836371463) (lf 16107462768) (lf 47830836371463) (lf 47830836371463)) (lf 170428463505430) (lf 8043744303020015894674) (lf 17249018089)) (node (node (lf 34636831121431) (lf 14228676692) (lf 34636831121431) (lf 34636831121431)) (lf 139100905906333) (lf 123710025162911) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 127008023109831) (lf 132506789404873)) (node (node (lf 114908697043081) (lf 125354795368476) (lf 114908697043081) (lf 114908697043081)) (lf 16040452239) (lf 16040730831) (lf 13577312605488510992432)) (node (node (lf 118209782145171) (lf 15771959336) (lf 118209782145171) (lf 118209782145171)) (lf 12953493673) (lf 1540282755446259734) (lf 210014103650366)) (node (node (lf 35736342732817) (lf 16913031292) (lf 35736342732817) (lf 35736342732817)) (lf 106115691307167) (lf 1585320401323032608) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 128104984289447) (lf 12101532530700077023240) (lf 9150634525732254580904)) (node (node (lf 14161207443) (lf 123155906297886) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 62128917192781) (lf 9445818463007429755056)) (node (node (lf 10404369013426501156891) (lf 131953475846196) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819325083) (lf 14967070875) (lf 3162371)) (node (node (lf 10805813393) (lf 15772319828) (lf 10805813393) (lf 10805813393)) (lf 1441187618913386528) (lf 1044961022799544484) (lf 3440961))) (node (node (node (lf 110510650499205) (lf 3539327) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 1925325) (lf 110016824868412175078228012)) (node (node (lf 117110136283283) (lf 1597603) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 132506252353741) (lf 1024101)) (node (node (lf 51131384602653) (lf 12885450816) (lf 51131384602653) (lf 51131384602653)) (lf 95509714830349899919622172) (lf 105181121517887267174711324) (lf 3522833)) (node (node (lf 55528357437477) (lf 131956428636256) (lf 55528357437477) (lf 55528357437477)) (lf 46734412161093) (lf 8781695141208057757862) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 56627600613383) (lf 136355548954736) (lf 56627600613383) (lf 56627600613383)) (lf 47834058006599) (lf 57731139051561)) (node (node (lf 96216999387271) (lf 86871887822876) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 1062963875027648652) (lf 110620845065368920025317422)) (node (node (lf 10256777031044682629126) (lf 16912769148) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819292339) (lf 117112149942421) (lf 2072701)) (node (node (lf 122606218076311) (lf 15033983072) (lf 122606218076311) (lf 122606218076311)) (lf 35738356244535) (lf 1008928926708973774) (lf 3424553))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 7896134315035445444742) (lf 136905372803301)) (node (node (lf 7674638256168252850316) (lf 138548935098396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688745) (lf 13893165199) (lf 13577312604388730732592)) (node (node (lf 7896026205551422750854) (lf 100067638165556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711590057) (lf 1108007568553951430) (lf 141304224751809)) (node (node (lf 10625612834976808796176) (lf 125357748158536) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 864796144299327646) (lf 140752589668512) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 128107132035271) (lf 909419)) (node (node (lf 1220629) (lf 131951999451166) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 62127843385361) (lf 2023603)) (node (node (lf 102814874558611) (lf 12214362166) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 53332555817045) (lf 3252619)) (node (node (lf 123705863938193) (lf 123159664394326) (lf 123705863938193) (lf 123705863938193)) (lf 12953559217) (lf 61029942616135) (lf 3547567))) (node (node (node (lf 13490069641) (lf 92368640737296) (lf 13490069641) (lf 13490069641)) (lf 7315234829) (lf 1794243) (lf 139104396091597)) (node (node (lf 12147925125) (lf 14228414548) (lf 12147925125) (lf 12147925125)) (lf 6863008549520194945170) (lf 123709085524113) (lf 827445)) (node (node (lf 88521223397525) (lf 117660629778496) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472891) (lf 53332690001999) (lf 3211543)) (node (node (lf 88255274378863047984037892) (lf 15301697636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681115943859833552900) (lf 1908841) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 98530627489893313900199942) (lf 66527500509225)) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (lf 12819243183) (lf 7449747535) (lf 131407143362735)) (node (node (lf 10671546503) (lf 11274838056) (lf 10671546503) (lf 10671546503)) (lf 12953510069) (lf 117112082825364) (lf 140754468946156)) (node (node (lf 8191210140627843104918) (lf 15436636262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592311) (lf 1004422578034032798) (lf 3162411))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 1646665) (lf 136904835899561)) (node (node (lf 1543675923) (lf 98966650126366) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 8781650092566125265038) (lf 132507057856721)) (node (node (lf 10805747849) (lf 109963242962996) (lf 10805747849) (lf 10805747849)) (lf 2040001) (lf 1108007568553853078) (lf 141303956250849)) (node (node (lf 106113677910173) (lf 131954818023496) (lf 106113677910173) (lf 106113677910173)) (lf 35738356260897) (lf 15504023779) (lf 3506487))) (node (node (node (lf 40134925950981) (lf 3219847) (lf 40134925950981) (lf 40134925950981)) (lf 1925293) (lf 1044949476249747592) (lf 2056427)) (node (node (lf 46731190509573) (lf 11275624488) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607913) (lf 132505178595529) (lf 1859795)) (node (node (lf 981871590655615122) (lf 117659958689846) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 68725987057749) (lf 3350935)) (node (node (lf 303139) (lf 15772336214) (lf 303139) (lf 303139)) (lf 1597507) (lf 1612345848116068390) (lf 3293511))) (node (node (node (lf 1155085) (lf 9664225296) (lf 1155085) (lf 1155085)) (lf 11879686285) (lf 7315529805) (lf 139104127590573)) (node (node (lf 117108525670533) (lf 15033720928) (lf 117108525670533) (lf 117108525670533)) (lf 12685058213) (lf 8855378520966094717072) (lf 16712130743)) (node (node (lf 103914654638229) (lf 12885778496) (lf 103914654638229) (lf 103914654638229)) (lf 106115557138605) (lf 6510338079) (lf 3522845)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 125908377215173) (lf 57731273498665) (lf 3391829)))) (node (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 113812943986823) (lf 136904835916005)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 7449862223) (lf 1974385)) (node (node (lf 14429642887) (lf 117659019165736) (lf 14429642887) (lf 14429642887)) (lf 16711688375) (lf 188022797295686) (lf 140754468831420)) (node (node (lf 35736342749213) (lf 16107724912) (lf 35736342749213) (lf 35736342749213)) (lf 4228341791) (lf 1585320401457348688) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331913224) (lf 12101532530700077023300) (lf 132506789159081)) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 62128917192783) (lf 9445818464107210014896)) (node (node (lf 87970997764232) (lf 125356405981236) (lf 87970997764232) (lf 87970997764232)) (lf 4094124059) (lf 6241869851) (lf 1157563659344281792)) (node (node (lf 15100813471) (lf 123159530176596) (lf 15100813471) (lf 15100813471)) (lf 1441187619047702576) (lf 130307766132901) (lf 3277117))) (node (node (node (lf 110510650499207) (lf 3408255) (lf 110510650499207) (lf 110510650499207)) (lf 1925307) (lf 12175328519692063703106) (lf 62129722662957)) (node (node (lf 12147925139) (lf 12215148598) (lf 12147925139) (lf 12147925139)) (lf 8855301943827497320616) (lf 132505178595473) (lf 1024121)) (node (node (lf 33537319477275) (lf 15772074038) (lf 33537319477275) (lf 33537319477275)) (lf 35738221912093) (lf 68725987057693) (lf 3514795)) (node (node (lf 1466531) (lf 125359358771296) (lf 1466531) (lf 1466531)) (lf 1630403) (lf 127008828350631) (lf 3457353))) (node (node (node (lf 112711552868493) (lf 117657408552976) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 6241755149) (lf 9298240007368015970476)) (node (node (lf 30238650327059) (lf 15436374118) (lf 30238650327059) (lf 30238650327059)) (lf 846776247694688404) (lf 14295916691) (lf 2039929)) (node (node (lf 846764701413228684) (lf 138551351017536) (lf 846764701413228684) (lf 846764701413228684)) (lf 139101174472861) (lf 6376054815) (lf 3326241)) (node (node (lf 125906229436549) (lf 136354877866086) (lf 125906229436549) (lf 125906229436549)) (lf 117111747289221) (lf 66527500755017) (lf 3473751))))) (node (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 16644923512) (lf 30239724216359) (lf 30239724216359)) (lf 8412670170696942895236) (lf 62129454227497)) (node (node (lf 918828891648401540) (lf 131951059927056) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 15906480325) (lf 7584210991)) (node (node (lf 47832447049751) (lf 16643981347) (lf 47832447049751) (lf 47832447049751)) (lf 170427993604118) (lf 1744981) (lf 140754200477928)) (node (node (lf 86441664369572614550798358) (lf 14362001475) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084401006900703232156) (lf 123710025097375) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (lf 8486322024707362447522) (lf 118211393151111) (lf 136904835915977)) (node (node (lf 6493974569610265067656) (lf 126454307012636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 14027448463) (lf 111225344864161882050265136)) (node (node (lf 118208171532423) (lf 131952670539816) (lf 118208171532423) (lf 118208171532423)) (lf 1581237) (lf 135804653068487) (lf 210014103650366)) (node (node (lf 53328528777233) (lf 116561655005256) (lf 53328528777233) (lf 53328528777233)) (lf 105015911309471) (lf 123710025113761) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (lf 11879653541) (lf 12101532530700077006856) (lf 9150666052579047833768)) (node (node (lf 12013756563) (lf 125354929586206) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 53331750395921) (lf 2056439)) (node (node (lf 87421711769747) (lf 136351522422836) (lf 87421711769747) (lf 87421711769747)) (lf 12550824091) (lf 14698569883) (lf 3187075)) (node (node (lf 12953329821) (lf 131955623329876) (lf 12953329821) (lf 12953329821)) (lf 12953575613) (lf 1062975421309026468) (lf 3473729))) (node (node (node (lf 11342520453) (lf 85771570872336) (lf 11342520453) (lf 11342520453)) (lf 4094009381) (lf 1695939) (lf 139104396091621)) (node (node (lf 10537312389) (lf 13422362659) (lf 10537312389) (lf 10537312389)) (lf 12550856883) (lf 123709085556881) (lf 1024085)) (node (node (lf 33537050976269) (lf 13087801408) (lf 33537050976269) (lf 33537050976269)) (lf 95509714816837451367415836) (lf 1826911) (lf 3391763)) (node (node (lf 29139809902597) (lf 136354475212896) (lf 29139809902597) (lf 29139809902597)) (lf 55531042054213) (lf 9076843046387410583718) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 138554572243056) (lf 56628540203047) (lf 56628540203047)) (lf 56630687899719) (lf 66528037642313)) (node (node (lf 113809185431687) (lf 10469269532) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 1695823) (lf 132507192058063)) (node (node (lf 10671546515) (lf 98967321215016) (lf 10671546515) (lf 10671546515)) (lf 12819292327) (lf 14295908548) (lf 68726792364093)) (node (node (lf 122608365592731) (lf 15301640259) (lf 122608365592731) (lf 122608365592731)) (lf 4362592315) (lf 1008928926708973726) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 57727649128487) (lf 8486430125394151096454) (lf 132506789388489)) (node (node (lf 7674638256168252850312) (lf 10603487262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 16040845519) (lf 132507192107241)) (node (node (lf 1237141) (lf 105565196386356) (lf 1237141) (lf 1237141)) (lf 2039989) (lf 999917328870719638) (lf 141304224686305)) (node (node (lf 10625756950164884652048) (lf 126457259802696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 864796144030826654) (lf 1153045214564843680) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736881380318609442) (lf 1044949476249747652) (lf 1941739)) (node (node (lf 29139004465171) (lf 136350046027806) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 62128917192721) (lf 2056419)) (node (node (lf 120407194820755) (lf 13087719478) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 68725987057755) (lf 3260675)) (node (node (lf 12953329809) (lf 125358687682646) (lf 12953329809) (lf 12953329809)) (lf 12953559201) (lf 61029808136231) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 98965710602256) (lf 110512261177481) (lf 110512261177481)) (lf 90673421238059478307602444) (lf 1925339) (lf 139104396091565)) (node (node (lf 14295408773) (lf 14362001443) (lf 14295408773) (lf 14295408773)) (lf 1482805) (lf 132505178546321) (lf 696373)) (node (node (lf 103914654638235) (lf 123158187999296) (lf 103914654638235) (lf 103914654638235)) (lf 103916399665309) (lf 6510338135) (lf 3277079)) (node (node (lf 88255274414894044026257412) (lf 15772450916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 117111747322053) (lf 62129454243941) (lf 3391821)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 98531217785703672605851654) (lf 108807751488355205487820872)) (node (node (lf 113810124955783) (lf 100066027552796) (lf 113810124955783) (lf 113810124955783)) (lf 11879702671) (lf 6375989319) (lf 1080995317913796814)) (node (node (lf 12282224791) (lf 13087604776) (lf 12282224791) (lf 12282224791)) (lf 12282405033) (lf 14295793812) (lf 1153060609606910140)) (node (node (lf 8191210140627843072142) (lf 1925187) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4362592303) (lf 1843297) (lf 3195179))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929636) (lf 40136939708425) (lf 128108474212521)) (node (node (lf 1812127763) (lf 100066161770526) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 1712209) (lf 132507057856689)) (node (node (lf 1319061) (lf 116560312827956) (lf 1319061) (lf 1319061)) (lf 2039977) (lf 9076798001593970114710) (lf 141303956250817)) (node (node (lf 123705863954589) (lf 136352864600136) (lf 123705863954589) (lf 123705863954589)) (lf 35738356162593) (lf 8634112179769926238370) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (lf 1433763) (lf 1044949476249731208) (lf 1941613)) (node (node (lf 10182836931262867980292) (lf 12080021539) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030800529) (lf 114912858284177) (lf 1859763)) (node (node (lf 981886983818403986) (lf 123157516910646) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 53332555767837) (lf 3416479)) (node (node (lf 319523) (lf 131955757547606) (lf 319523) (lf 319523)) (lf 565315) (lf 13208364209916567142438) (lf 3375433))) (node (node (node (lf 86321394720901) (lf 13087408144) (lf 86321394720901) (lf 86321394720901)) (lf 15906250925) (lf 6241755205) (lf 130307497500845)) (node (node (lf 117110136348821) (lf 15301640227) (lf 117110136348821) (lf 117110136348821)) (lf 12685058197) (lf 8855446076609906966672) (lf 16577781975)) (node (node (lf 6936696433977169445004) (lf 15772155968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472885) (lf 6376087639) (lf 3522847)) (node (node (lf 125906229469349) (lf 15435915366) (lf 125906229469349) (lf 125906229469349)) (lf 117111478853765) (lf 66528037642343) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 127008023060679) (lf 128108608659657)) (node (node (lf 44532435656713) (lf 116558702215196) (lf 44532435656713) (lf 44532435656713)) (lf 16040452263) (lf 100949364644900102929432590) (lf 62129856946257)) (node (node (lf 14429905047) (lf 123156577386536) (lf 14429905047) (lf 14429905047)) (lf 1499305) (lf 188022797295638) (lf 25636487262)) (node (node (lf 53328528793629) (lf 16643981379) (lf 53328528793629) (lf 53328528793629)) (lf 4228309039) (lf 1585320401457348640) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (lf 11342766245) (lf 12101424440460528091144) (lf 136904835670185)) (node (node (lf 12013707411) (lf 109961766567966) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 53331750412305) (lf 8892402629997261095088)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 1414164371881811994) (lf 1558297154291458074) (lf 1157563659344150720)) (node (node (lf 106113677910161) (lf 125358553464916) (lf 106113677910161) (lf 106113677910161)) (lf 1441187619047702560) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 11342520455) (lf 3441023) (lf 11342520455) (lf 11342520455)) (lf 1053944579064430754) (lf 1695949) (lf 68727060930605)) (node (node (lf 14295408787) (lf 12885426211) (lf 14295408787) (lf 14295408787)) (lf 8855301943827497320592) (lf 123709085556937) (lf 991333)) (node (node (lf 51129505521691) (lf 131953610063926) (lf 51129505521691) (lf 51129505521691)) (lf 68723839311901) (lf 68725718556701) (lf 3547567)) (node (node (lf 1859747) (lf 126458870415456) (lf 1859747) (lf 1859747)) (lf 1728707) (lf 131407143297191) (lf 3490121))) (node (node (node (lf 95118293049477) (lf 123154966773776) (lf 95118293049477) (lf 95118293049477)) (lf 12684992653) (lf 100344827939109294114897932) (lf 1957999)) (node (node (lf 47830836371475) (lf 1925155) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 14698602707) (lf 25233924200)) (node (node (lf 846763051944411276) (lf 13422362691) (lf 846763051944411276) (lf 846763051944411276)) (lf 103915996946589) (lf 123710025195735) (lf 3178789)) (node (node (lf 6641602578041397330052) (lf 138553901154406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907840311429) (lf 66527500754985) (lf 3490135))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x284e0ce8393077d 0x5250ac40f0a39 0x1c8a50bc05900c6 0x9ec0bb4a198742) (w 0x12c25a4a1b84f2 0xa640ac8587032e 0x21a50ec259052a 0x216c3fb4a1f8912)) (q (w 0x1752511c7d71443 0x148c3fe875b103e 0x1d6e20786010416 0x2862512c85b0f59) (w 0x81c1814a278aea 0x7b41278a29873e 0x1d1c3a6877f0f32 0x1dfe00087450e96))) (q (q (w 0x1012515c6810e41 0x143c2888667005e 0x28b627d87090e2a 0x5b60b680bd02a5) (w 0x5e40c0834302b1 0x1d6442f8722945f 0x1b442884a318ff6 0xc1251ac7151467)) (q (w 0x216c42c4a37820e 0x43c08a80149473 0x28f608385209477 0x15f451fca310a3d) (w 0x1b2c29a4a41820e 0x160c20c852f8a5e 0xba417381568a6b 0x25ec19b89129487)))) (q (q (q (w 0x1d8442c8724948b 0x2524333893c948f 0x199c4df4a49928a 0x25ba525c9c71396) (w 0x25f2526c72d0e56 0x293e52689e90e72 0x244a528c6c70e29 0x97a529c32b064e)) (q (w 0x144252ac3a3074a 0xcbc4e44a5781e2 0x291c3e04a5994ae 0x1f0a52dc3bb148f) (w 0xcd45224a5d90ae 0x297c198892894bf 0x216c4064a45948a 0x168c531c85914c3))) (q (q (w 0x299e197892894cb 0x21643914a698656 0x29b63e08a6b8ec2 0x1aaa3d3c84b0f4d) (w 0x217c3934a6f8bee 0x1fd23acc81d0eb2 0x199c2e04a7190ae 0x170253ac3f514e7)) (q (w 0xc7c4a54a778c6e 0xcc44884a799226 0x1fda53cca790636 0x205c40a4a6194c2) (w 0x168c53ec7c914f7 0x1e92540c3c114ff 0x107c2994a5d94ba 0x2a162c285309507))))) (q (q (q (q (w 0x143a543c75d10c5 0xcdc4a34a8987de 0xf12534ca69121e 0x27bc12f4a8b94fe) (w 0x7c60ec81f103ee 0x1c8a546c4210a5d 0x216c3e04a8f872a 0x1d843e083c29523)) (q (w 0x2a563908a9390b2 0x1f023b6c76d0215 0xf0c1818a97944a 0x2a6e0d881909533) (w 0x2a7645583371125 0x2a7e44a80f1113d 0x64a550c3ef0a2d 0x1eb41814aa38362))) (q (q (w 0x2a9e27585b2954b 0x2aa648d80f1121d 0x206c555c85b1071 0x251c07889c8955b) (w 0x2ac6333871c955f 0x243a559c6d30e2d 0x294e529892f0662 0x2ad64a280f1138d)) (q (w 0x11743ce880b0fd5 0x126c28e4ab7849e 0x2ae621080148937 0x1e7a55dc3770e31) (w 0x14423cfc24f0eaa 0x102c28e4abd89f2 0x2b061c18718957f 0xf0a561c70b04bd)))) (q (q (q (w 0x298c50c4ac594fe 0x6c409e45a18b42 0x3a40758936958f 0x1a043924a9f953e) (w 0x2b2e0d888b29593 0x2b36487831f1259 0xcac567c3191221 0x120422a4acd959a)) (q (w 0x1d543b84ad188a6 0x1e9642b87a48ee3 0x205640a8a87151d 0x268648489a10029) (w 0x26da543c66d0e39 0x14ca569c919066e 0x2a4442c4ad58842 0x2b5e54987249523))) (q (q (w 0xf1256cca930e45 0x74c4974a5d94ba 0xf7455c4adb9276 0x26f40e9896a9573) (w 0x2b7e36c853295bb 0x2b860e481c712dd 0x2b8e0e481b11189 0x1f14424c84b1091)) (q (w 0x2b9e2bf8a8c95cb 0x14ba574c1c90279 0x216c40d4aeb8b0a 0x2bbe33386ba95db) (w 0x93a578c7090a95 0x2aac42c479d8f3a 0x1742555c72110b3 0x1a04579c7611036)))))) (q (q (q (q (q (w 0x2bde5498a2a95eb 0x2be63b087f70a3d 0x5257dc5a3101a 0x44c45ec8b1117a) (w 0x230a57ec119023a 0x2bf447889891476 0x23b451d88c095fb 0x15bc57d4a3b930a)) (q (w 0x2bfe54b83be95f7 0xbc2580c6ed1359 0x29760f482bb14ba 0x11c2581c395077d) (w 0xf7428884fb1542 0x3bc06f8014960b 0x2c161ee8b05160f 0x2a62584c06d0279))) (q (q (w 0x1ca44eb83950576 0x2bc09981969533 0x6ac0d1887d1186 0x10042894b0b8336) (w 0x2c1e5838510961b 0x2c1a587c147142d 0xcbc49b4b0789f2 0xc8c197892c9623)) (q (w 0x2c5619189529627 0x2a9258bc12f0a21 0xe541814aa58ec2 0x2c6e3b087ad1633) (w 0x5258ec7c1077d 0xc0a58fc0e701b6 0xd6457fc39515fe 0x212c3e24b218352)))) (q (q (q (w 0x15142c64b238f1a 0x65c0c884a9164b 0x14943af8800964f 0x2c6c3e04b298f6e) (w 0x76c20d8b049637 0xfd42e24b05809a 0x2cb62b7851c9657 0x1ed43ae87ff0a39)) (q (w 0x1d761ca856f0606 0x217c3fdc84b0ff5 0xf0a598c51d165f 0x1472599c1a30732) (w 0x1f6a59ac7610fee 0x2ce64088b379096 0x1ec259dc5a3088a 0xc0c59ec85f1096))) (q (q (w 0x19f25a0c723167f 0x2d0e2e085c504fa 0x1e325a2c38104bd 0x2d1e41d878d9096) (w 0x1f5a5a2c3711689 0x1f5a5a4c43d166a 0x52c2a54aa5954a 0x2d3633985c09697)) (q (w 0x1b6a5a7c6730b85 0x97a175c2eb0e16 0x1c8a1b9c373070a 0xd141d54b5194c6) (w 0x1d4a5a9c1970326 0xec43a047538eaa 0x218c53d859c8eab 0x1ffe40b87fe96ab))))) (q (q (q (q (w 0x19422b4b578f6a 0x2d6e1c5872296b3 0x8da5aec6ef1625 0x2d025afc60703d2) (w 0x1c2436d4b61872a 0x2d9626485a296c7 0x167c5b3ca7d077d 0x25c41f3896896d3)) (q (w 0xa4c120822496d7 0x2dbe5ab830696db 0x2dc636182a90789 0x1e443efc8170fbd) (w 0x132411d844516e7 0x2dde15d861316eb 0x25bcc4cf0b45 0x6523a5c74d0e96))) (q (q (w 0x15d4461474d8292 0xc40ff4b7b8ade 0x24d41f3893c96fb 0x2e063cf883696ff) (w 0x1eda3c9c75f0f25 0xe5455247b78ebe 0x2e0e10c825e954b 0x2e1626486130889)) (q (w 0x1eaa5c3c14902f9 0xf8c2e247ab8ebe 0x132421e4b8983c2 0x1e663cc824e9717) (w 0x11725c6c60d13e1 0xda412f47e78fce 0xdfc1b7825e86d3 0x20f641f883c86ff)))) (q (q (q (w 0x181421e4b8f9026 0x1b4c17e43e787ce 0xbae28082ea9723 0x80617a82790401) (w 0x210a5afc2bb16bd 0x1d7e3e586ad0ebe 0x2e4e37586ef1279 0xbb25cac83f0fb9)) (q (w 0x2a941f340c7818e 0xd3457f43e78992 0x2e5e03b8180954b 0x1d5e3ab87f50a15) (w 0x23fac6750b85 0x25223a2c7470e8a 0x2dbc29047478dde 0x1e3e41f878e9733))) (q (q (w 0x148a5cdc5570b3d 0x1d7444b4b9d81f6 0x2e861c98308973f 0x2e025b6c1db16d9) (w 0x1c8c148868d071e 0x1bb44ac4b818e3e 0x25c25d2c92d1747 0x1d7448e4ba78dda)) (q (w 0x2eae20085c49753 0x1d863b087ad060d 0x5ea5d6c6e912c5 0x29842d14baf828e) (w 0x2ec62b78a618a46 0x27d25d9c4010a2d 0x15d43914bb58dda 0x15bc48e4bb78732))))))) (q (q (q (q (q (q (w 0x2eee0a380ca9773 0x13f41748bbd81c6 0x2f063ae892e977f 0x24bc3ae8b071271) (w 0x814589832f066a 0x1341ee840b03b6 0x2bc03d84f29787 0x16925e2c1c5014e)) (q (w 0x6a42ab83c314fa 0x15c4378bc5112a 0x24d42648b7700a2 0xe5449c841f084a) (w 0xa744a282bb0eba 0x2524112892f0e52 0xcd45348b1116da 0xc8c589832f066e))) (q (q (w 0x102c37e81db040a 0x2f0e5e18597009a 0xcbc19a8bc11271 0x2f0c3834bc19626) (w 0x2e125e1c5db0de2 0x272a5e3cb2d1446 0x2f1c4bc4bc98dde 0x1ca4489896d12d2)) (q (w 0x1ff45964bc78e5a 0x1f7621e87dd107e 0x26fa5e5c0630151 0x2df42e04bcd8dda) (w 0x17125a7c673169e 0xbb400281ff0806 0x2d3c23887090db6 0x29c24284f296fb)))) (q (q (q (w 0x13fc2384bcf815e 0x1e2a5a7cb4f16fa 0x2f463d68b7d90b6 0x25ac4e38b1916be) (w 0x81437789bf162a 0x2c1c5a78729066a 0x94412c825b0e0e 0xbbc19b804d044a)) (q (w 0x24825e9c1db07ba 0x2444489892707ce 0x2d3c5e9891b15a6 0x94412c825b160e) (w 0xcdc19a8729044a 0x76c10284250e0e 0xf7420586f10dfa 0xbbc2ee85db009a))) (q (q (w 0x24421f3c3231786 0x1d744af4ad39752 0x1ac0574b4f93ae 0xd641cc8a809753) (w 0x7140dc8b9f116e 0x15c43880af0336 0x25445bb84c900a2 0x2a0615d856f0eba)) (q (w 0x25543838b0b1531 0x102c3788b4f1502 0x2a0625684a10952 0x2a0454cc7290d85) (w 0x89456982930536 0x102c0ed8205066e 0xc8c5e185df0bb6 0xf741f3842d0942))))) (q (q (q (q (w 0xa40ff4a81809a 0xf8c5b580ab0b8a 0x14402b87dd10e6 0xbbc0ed8bc712d6) (w 0x1cb44b4896d0456 0x2ec408388b88fbb 0x1442569c19b0372 0x4e450b8b0b89fa)) (q (w 0xf742058ad3015e 0x2dd250bc4ad0942 0x285c4398057057a 0x25e426486130fba) (w 0x1cb44b689691296 0x12b4250840b040a 0xa4c12883dd085a 0x1340ed822b044a))) (q (q (w 0x285e1d08a408fbb 0x1f743834a419172 0x8ac11282931532 0xf7421684a103b6) (w 0x1bbc4b547dd809a 0x2a043ee8a5e9533 0x17742ed86f10dfa 0xf9c1918bc30bbe)) (q (w 0x1d74377895287cf 0x2f0c37789ba8bbb 0x89412d8b05083e 0x1340ed8323066e) (w 0x1f760a5817a8bbf 0x2c1420585dd0bbd 0x1340ed822504b6 0x2f0c19183e7066e)))) (q (q (q (w 0x96c5828a99040a 0xf9c19b8335044a 0xc8c5e1804d03b6 0x644587813c87cf) (w 0x234444585dd8232 0x1a322efc1a30356 0x15d439285a3092a 0x215441785dd11a2)) (q (w 0xd3c445824f0f2e 0xf0c57f82b90566 0xf740ed8b1f0bbe 0xe54504890b009a) (w 0x1f04205875d13b6 0x217c3d6885b101a 0x81458c87b11096 0xf0c15c888a8bbb))) (q (q (w 0x22b42ee819b038a 0xa1c14e829b1642 0x1f0419b82251256 0x2c6434e87ad10b6) (w 0xcd44be8741072a 0x165c02681db040a 0xf9c5e185cb12c6 0x176c37887070646)) (q (w 0x14c22edc6e907cf 0xf7458345dd89f2 0xd241a386da8bbf 0xe261a183888f5b) (w 0x14823d8c2b90789 0x24da540c30b16ae 0x76c19786e70bbe 0xf9e2ed83e7009a)))))) (q (q (q (q (q (w 0x176c20582051781 0x1b9c49b43e787ce 0xda61ba83688bb7 0x1a921bac2d71751) (w 0xab42efc71f10b2 0x2dcc2214ad38d0e 0x2c1e25085aa960b 0x2d1c11d4b0f8952)) (q (w 0x2d1e27c8512963f 0x2d3e2be83990e45 0x1c7a5abc091015d 0x21643554b6b8d02) (w 0x2e7e425885e96eb 0x179a393cb2f0e4d 0x2ea6378861d0b6a 0x14b25d8c0790301))) (q (q (w 0x15fc2964bc18b06 0x4944d04bc389fe 0x1fde5be87f6824b 0xda61bb8a0b06d1) (w 0xdae1b5837904bd 0x6021bcc4ab0d31 0x1a2c55b4bc784f6 0x2ab42e8468b8d12)) (q (w 0x288c2214bd38d4a 0x2f56425883a9447 0xe6c1cf8577156d 0x1c7c24984750cbe) (w 0x217c35586a50e42 0x207442d884b1072 0x1a0410585d71036 0x2f5e41c86aa8cbf)))) (q (q (q (w 0xc2a50cc57d1431 0x1a042e8430b8f66 0x2f6e34086a497b3 0xc2e1d081070615) (w 0x55a5eec7590ba5 0x16ca5efc1910b02 0x10ec3554be189be 0x2e7e5cf881c97c7)) (q (w 0x207a5f2c7590ba1 0x160c2d8481f907e 0x2df440d4be789b2 0x2df620585ea9037) (w 0x2fa64ed857d11a1 0x1ab43edcbd50fb5 0x2f5602b84cd088e 0x211a5f5c091054d))) (q (q (w 0xd2a5f6c51f1442 0x2cbc28f4bef8292 0x2fce33f85e097e3 0x26ba5fac14902f5) (w 0x272a5fbc6150bfe 0x1c5a5fcc6dd0dc2 0x1c5c5054bfb8cce 0x271c34089c097fb)) (q (w 0x300634085d297ff 0x179a50ccbf11431 0x159c0cb4c038086 0x301e0788512980b) (w 0x301a604c4cd088d 0x120c2d94c0b89f2 0x303e2458088981b 0x27f23a9c7530001))))) (q (q (q (q (w 0x1b9c4e44c118416 0x30562bf852e9827 0x27c260bc057088d 0x2a0260cc6110c16) (w 0x285c4674c1b881e 0x307e0488196983b 0x111252dc68114b5 0x133434086ab0fb6)) (q (w 0x308621184548fb7 0x308e43187ff0a49 0x296a612c2bb14b5 0x221a52dc57d0732) (w 0x1f2a613c2bb0572 0x21941e087cb8f9a 0x30a601481808783 0x2d3a615c40f0ba9))) (q (q (w 0x283a5f8c57d17e2 0x1152616c88b057a 0x2072617c4eb0c4a 0xdb412f481d9096) (w 0x102c5f9484b86f6 0x30c62da85e097e7 0x30ce43982bd12f1 0xf061cc83c1169d)) (q (w 0x30ba3bbc7cd0eed 0x18444da4c358846 0x41c4b14c378c2a 0x1b3c2e34c3991a2) (w 0x80a61ec7151877 0x287a61fc02904f6 0x76461f4a1f8056 0x89e0ed8226987f)))) (q (q (q (w 0x1a6a176c1dd05d9 0x194434b469b8ca2 0x10ce1ee84328d2f 0x16da217c3dd085d) (w 0xf7421645b787c2 0x14161ef8504885b 0x100a204c3db0811 0xf6c202440387b6)) (q (w 0x101e1ed8406880b 0x8a2112c1db0449 0xf74218422983b6 0x1a6632886988863) (w 0x19f233dc64f0cf5 0x764101467d8c9e 0x7fe0ec81fe8407 0x1c1a100c1d90401))) (q (q (w 0xd1c0634c418de6 0xd1e3288378818f 0x198a1bcc64b0cc9 0x75c10a46638c96) (w 0x84e0eb8212842b 0x10521f6c3d707d9 0xf6420b441587b2 0x1996326868c882f)) (q (w 0x7ba0f6c1d503d9 0x17cc61541ef83aa 0x297e37e8a5e8d1b 0x28b25d0c1071741) (w 0x15ec24d4a2d88da 0x2f5615e8bd48937 0x2872345c64d0d15 0x17e43ed4297852e)))))))) (q (q (q (q (q (q (q (w 0x197e2fd865e8fb7 0x23bfc1d50efd 0x1d2400047518ea2 0x63a780008e93) (w 0x2e23a7c7670171 0x1e5412740b98ed2 0x1da63cb824e8ecf 0x9ba127c79b049d)) (q (w 0x1ee419f426f8f42 0xcfe3dd833e8f2b 0x11723cbc7e308b9 0x1fa422e479b8fca) (w 0x1ee63f5845c8f43 0x11fa22ec7ed08b9 0x1fc424f447f8fde 0x1eee401853e893f))) (q (q (w 0x14fa3f1c8050a7d 0x216c24f453f900e 0x1eee42d87ba893f 0x1e523a7c8570e9d) (w 0x215c23f479590ae 0x1f8e42b87e288ff 0x2e23b1c83f0ec5 0x1f343ba40b9902e)) (q (w 0x1d963e687648eeb 0x1d9a3e6c8530fa1 0x214c3cb476790a6 0x1d2642a87488f2f) (w 0x1e6a3b4c8550ed1 0x21143c0479b90aa 0x1f4642287d28f03 0x93a000c8330001)))) (q (q (q (w 0x20cc3d0424f9066 0x1f4e40587d48f43 0x1ee23a8c80b0ea1 0x1efc3c447b99016) (w 0x1df63df877c8f13 0x523dfc9990029 0xf7c00a446788ce 0xf6e1ed801487bf)) (q (w 0x521eac3d50029 0xf8400a43dd87ba 0x1186230801487c3 0x52236c46d0029) (w 0x264400a47d5922e 0x1fa64c080148fcb 0x523f5c9850029 0x269400a47ed92ce))) (q (q (w 0x1fc64ce80148fdf 0x52401c9890029 0x265400a4805929e 0x202e4c68014900f) (w 0x5240bc9330029 0x226c00a483390ee 0x4e0098470802b 0x11c241fc8e508e1)) (q (w 0x3c23840098012 0x11c6480883e801f 0x16da3dfc9010f7d 0x77406345b783be) (w 0x77647183d4818f 0x1f521eac1df07c1 0x23e43f243e191aa 0x1f9647487e88fab))))) (q (q (q (q (w 0x1fb23f4c8ed0fd5 0x24343f747eb91c2 0x1fbe48287f08fdb 0x20123f8c8f11005) (w 0x23f4403480391ba 0x201e47a880a900b 0x20ca405c8d9102d 0x224400a481790d6)) (q (w 0x20ce2318a2c802b 0xa5a41fc61317a9 0x2a5c1dd42978016 0x30d2422c393146e) (w 0xfdc1ef485380c2 0x2156288851709fa 0x215e1ac835b1159 0x216e30a860b1359))) (q (q (w 0x2400780131341 0xfe422b486b940e 0x268243bc62f09d6 0x28da44dc11b0222) (w 0x1edc18248e58726 0xa0438c491790ca 0x121c36889338cf6 0x253e51a85110a2e)) (q (w 0xefa4b3c3a1146d 0x3bc1f0498195ca 0x18f422a498581be 0x1b7c4df463d89d6) (w 0x24fa4c6c6e11313 0x24fa4c8c935081e 0x24f24cac9450d02 0x26b24ccc9450c06)))) (q (q (q (w 0x27ea4cec6030c1e 0x22524d2c5f10c06 0x1c5250ec35b06be 0x1b7c4fa49339266) (w 0x13642d44a2d8dba 0x295c27e83da97ab 0x1b8c49e4c358a2e 0xd644224c438dbe)) (q (w 0x46c088880a908b 0x311633f87208223 0x29a623c6cf0bd6 0x111a624c2950542) (w 0x9f433d4c4b8992 0x1c6413b8ac2989b 0xec43a142778e3a 0xb3c162825e9587))) (q (q (w 0x313e10585d2859f 0x15ac3914c518d02 0x12f4262845c98a7 0x315e369871a98ab) (w 0x272262cc2bb0789 0x19343524c5b931a 0x75411b4c5d8c96 0x13fc5a54c5f83ae)) (q (w 0x32a5a5c7090b12 0x51c17285010246 0x1bac4f94c6181c2 0x319662d898d18c7) (w 0x20ae3dc882b06f1 0x314c531ca630b3d 0x167a2a6c54d0ad6 0x85411b4c678ad6)))))) (q (q (q (q (q (w 0x31ae385871898d3 0x1ef2636c0930159 0x319a1b3c367049e 0x12240444c678aa2) (w 0x31c636f895898df 0x1c8a639c6df12e1 0x82c2ea4c758ace 0xe842ba872498ef)) (q (w 0x31ee36f898e98f3 0x144263ec6df139d 0x16244354c7f81ee 0x4c3f54c818b16) (w 0x1c7a641c009001e 0x8241834c858d0a 0x22c03c80a6990f 0x322e26285a49913))) (q (q (w 0x2a321cec39d0e45 0x1ddc0c34a8d824e 0x1dde1c583d2830f 0x1454244802b0809) (w 0x2b52646c0f70302 0x162c2974ad5824e 0x324637289f2991f 0x324e09181271341)) (q (w 0x1c92092c12b0249 0x2faa145c28b051a 0x132c4b4428d8752 0x325631286be97d7) (w 0x127624b849d0ba1 0x1f9a64bcb4505f9 0x1cc44af4c998972 0x259264dc9631296)))) (q (q (q (w 0x32764d1899b0e62 0x327e17e86d30e31 0x1c8a650c64d0e3d 0x107c2f04ca3871e) (w 0x168c24a871e994b 0xc41ed4ca78ae6 0x29ec2ba859e9953 0x4c00787d49957)) (q (w 0x13e45414cad8012 0xddc4868368995f 0x32a60ec8ca886d3 0xf14572cae50dfd) (w 0x32ce2b3852e9963 0x320a65ac8510dfd 0x102c6594c8392ee 0x24c26e80ac9967))) (q (q (w 0x32e600983dc996f 0x32ee15582b30f39 0x4c004800f0fe1 0x2ce42234cbd93aa) (w 0x2c8c11d4b398b46 0x4942984cbf8786 0x1f2c1df41258df6 0x330e53683be9983)) (q (w 0x2a3a662cca3156d 0x1c2c38d4cc79472 0x1d663ac8c4e9993 0x324e6498c810a5d) (w 0x332e3e08a250609 0x17ac6084ccd8786 0x333e40d823a9823 0x334616c81bf07a5))))) (q (q (q (q (w 0x21aa669c67f0e3d 0x144266ac4d509c2 0x1c2c38b4cd781ca 0x298e531872299b3) (w 0xc1266dc0090809 0x337e5128cdd872a 0x1ee2670c7b71045 0x1f9a671c5730ad6)) (q (w 0xc0a2b5c5730ad6 0x28e43904ce58f6e 0x2c8e59183ba99cf 0x17d41058ccf0ba9) (w 0x2e363098b8c999f 0x97a674c55d0b3d 0x179a168c2d1058e 0x14ca29bc5370daa))) (q (q (w 0x108465c4ceb8856 0x162c2964cb98832 0x17422a4ced8832 0x178414f822499df) (w 0x2b4427b4cf18bce 0x128c22a4cf388aa 0x9c2274cf399e6 0x10242274cf588aa)) (q (w 0x33361ca8ccc99ef 0x2b5a67cc39515b1 0x333267dc3990aea 0x3942894cfd8576) (w 0x34061058cbe99ff 0x314441187b71631 0x138c2284d038416 0x33e2032c06507e6)))) (q (q (q (w 0x14041ef43f38576 0x341603d818099f3 0x341e16480910159 0x342661f86d905f9) (w 0x342e1818bd10471 0x1012686c4a50d31 0x102c21f4d0f890e 0x127624e85a29a23)) (q (w 0x174220ac03b0829 0x127624e84950922 0x25fa689c40b0879 0x34561ec83d7087a) (w 0x345e05780230159 0x213a68cc48110d5 0xfd41014d1b94f6 0x347e26585a29a3b))) (q (q (w 0x2b405780230111 0x2e6e0d48b9a9a43 0x161c691c4d30b61 0x64c150809a9a4b) (w 0x26e2348581032a 0xeba693c4ad0865 0x10ca1d6c3ad04b2 0x1cbc38a43af8952)) (q (w 0x34ae33387149a53 0x10ba3edc40f0fb5 0x4645424d2d8086 0x300e0208c02950b) (w 0x168a697c11f0a61 0x180c4934d319a36 0x1841ef4d339242 0x14c4254842e9a6b))))))) (q (q (q (q (q (q (w 0xe642ba8ac89a6f 0x34ee4068a391a73 0x34f63558b8f0b49 0x147a69dcd3b0b49) (w 0x17f44914d3f820e 0xfdc68e4d419232 0x350e33a871a9a3b 0x170a6a2c6e3121d)) (q (w 0x249a6a3c66b03f6 0xf9c2f14d498c1e 0x1a0439343e78bc2 0x15c42d14727942a) (w 0x16d42e14d4b8346 0x353e2da85c09a9b 0x13e42994d518c3a 0x347668e85169aa7))) (q (q (w 0x355607c80e507c1 0xf9a6abcb9f0ba5 0x3566378861d0b6a 0x1a14206849b093d) (w 0x2164351449b9442 0x216627c850e893f 0x14826adc3f50a1d 0x2cbc5b54d5d9442)) (q (w 0x35865cf87209abf 0x1b6a095c12b1aa5 0x1bb44c74d638b6a 0x1cac37489a29acb) (w 0x35a637389829acf 0x16b26b5c6ef1305 0xbc2884d6d8e72 0x1b9c4d14d6f8a1e)))) (q (q (q (w 0x35ce19789309ae3 0xca46bac6ef1261 0x35e619689149aef 0x263a6bdc32d1261) (w 0x1cd44cd4d7d8dca 0x15f451885249aff 0x360e05e81dc9b03 0x36162b783951461)) (q (w 0xcbc6c3c6e91261 0x16b26c5c9a31b13 0x15f46114d8d826e 0x308e1ec8107169e) (w 0x1cac6c7c1bd0b59 0x2e6e2b78b9a9b23 0x267a6c1c0ef1b05 0x1b844c14d938dc6))) (q (q (w 0x365e36e89a29b2b 0x145a6ccc4eb0b51 0x24c26cdc0f507ee 0x6a45814d9d8dc6) (w 0x24c26cfc3591607 0x1b8c4c18da194ae 0x28f26d1c5470dc2 0x106c2f04a3d87b2)) (q (w 0x2cb42b78a309b4b 0x25946d3c39507b2 0x61e0c388009b53 0x36ae07380630279) (w 0x28ba583c583160d 0x6f40aa4dad8102 0x134c2d541558392 0x36c637b8ca49b5f))))) (q (q (q (q (w 0x360608383d91b01 0xf640c3c1870a49 0xf642904db38afa 0x30d4200898e9b6b) (w 0x238c37189310dbe 0x238e6ca8d830a2e 0x360e009800903b9 0x1bdc2994db789b2)) (q (w 0x36ee13e81fe9b73 0x31da541c6f71505 0x13946db4dbd87b2 0x36fe2df85149b6f) (w 0x33da6e0c3f50a25 0x35842e84cf799ea 0x1bb44984dc38d02 0x10046e2c98f065e))) (q (q (w 0x371e0ee80ef0a2e 0x263a6b9c6ef1ae5 0x8c09e4dc98dd6 0x260a011c0e70302) (w 0x238c4cf8dc71ae6 0x14c425485329ae7 0x372e37985309b8f 0x37364c786eb1305)) (q (w 0x260a6e7c1b91611 0x1c1a6e8c6ef157a 0x37563138dd38de2 0x35ac06480bd0a21) (w 0x35926b5c32f1262 0x35ac6b94dd78c3a 0x1afa471c8e3133e 0xca46c34d6b8d22)))) (q (q (q (w 0x361e3008dbc9ae7 0x167a6eccccb077d 0xae41e14ddb8346 0x107c3138ad09bbb) (w 0x36de4cb8db69bbf 0x370a6f0cb9f0ba1 0x37845b54dc387b2 0x1c1a6f0c3d90d02)) (q (w 0x36ca6f1c6f10c46 0x18746e94db38742 0x35ce6b989a29ba7 0x261a6f2cd7d1345) (w 0x28aa6f3c7070de6 0x12c2984de9872a 0x16dc3d64deb8a5a 0x3ac287815707f6))) (q (q (w 0x10ac213800f157a 0x1514005811d0a66 0x238c37984f91bd6 0x18746e445b7932e) (w 0x2e2a3d6c5b71306 0x14ba6f6c3d707b2 0x25926f7c127084e 0x1edc1058b191aee)) (q (w 0x17b448a8dbd1046 0x35dc31a8dc89aef 0x16dc4c187ad1326 0x2a3445d45b7929a) (w 0x25946f68d3912fe 0x1ca4396898b1336 0x218441087df0e56 0xcb46ba47ad903e)))))) (q (q (q (q (q (w 0x1bcc27c8dea9a73 0x17ec3d685d89aeb 0xf64394899b0d02 0x34e448a820b0e0e) (w 0x17666ba89830de6 0x35c23d6c5fb1b85 0x17666ba89830bb2 0x2594340839517c9)) (q (w 0x2f96394872d1336 0x245269cc3951b85 0x2f926bbc99b0bf6 0xcdc6bb4be587b2) (w 0x268c383872917ca 0x25342ec85671b12 0x17662db86f311c6 0x178411084af0d31))) (q (q (w 0x128c0074be58bce 0x128c27f800e9aef 0x115456885330a5e 0x2b4602080490de6) (w 0x1bcc6c4c7350e0d 0x370e5d48d7c9b7b 0x1b546e4c11d0a65 0x2f926f6c42b0de6)) (q (w 0x179c024852f1b7a 0x35c26f8c6f30856 0x13e438389830e52 0x170a6b8c6f30a66) (w 0x2f942974df38cce 0x37b42f380491ae2 0x16dc2ec89930856 0x14ca2dbc6f311c6)))) (q (q (q (w 0x19dc0ff45d98092 0x35ca5f2c5c50cef 0x2a3c4b24d718e5a 0x15bc3ff88631ae2) (w 0x11526b9c3d9165a 0x300c2f082211a1a 0x108c6f285b51752 0x362a6f6c6f10c4e)) (q (w 0x35cc4c58df58e56 0x1bc46eb87069bef 0x25346fb832f1262 0x34e26fbc5b7130e) (w 0x1ce44cd89650bf2 0xbd42e14d398e6a 0x1b2c2dd87069bf3 0x253c6fdca350a2e))) (q (q (w 0x19b42024dfd8a22 0x13940074dff8cce 0x16b42d985450946 0x266c2fc8de09c03) (w 0x6f42d68e010ace 0x128c2ca4de1932e 0x380e2d685b30a8a 0x74c611cc2312c9)) (q (w 0x34e46f08e031176 0x37864c389931316 0x4fc701819b1b65 0x261c45d81071316) (w 0x36cc39c8c229b67 0x308e4c589871176 0xe5449887ad1af1 0x268c4cd89650dd2))))) (q (q (q (q (w 0x35e639587350e72 0x16ca3d6c3950f59 0x24526d9c4eb037a 0x38163d68e03866e) (w 0x35e46118db31336 0x264c4c58de112fe 0x253447185b71bee 0x3c2a28d6c9b67)) (q (w 0x70e0e18d2517c2 0x265c0e18db312c9 0x37844bf8d791846 0x16dc6fb89931316) (w 0x35f20e1c94d11c6 0x1702611c9a30c66 0x82c3ae4d6d87ea 0x35f619a8da89af3))) (q (q (w 0x261a6d4c3d91659 0x70c4a685b71afa 0x16de2b78a8e8387 0x33726bec3f5168d) (w 0x13e45444db38f6e 0x70c370899e9bc3 0x1c2c2a481569bef 0x381e07585108a93)) (q (w 0x260c27c86e31b41 0x13e47034da18dc2 0x382e02f83389c13 0x267a706c6d10e31) (w 0x383e0e18da19b42 0x2592708c5470a21 0x369e4988da7064e 0x267c70789870dc6)))) (q (q (q (w 0x1bfa707c94d0386 0x161c5a94e13908e 0xfec01e8259001e 0x151c28b813d02ae) (w 0x263c4988a5701e2 0x2c4cb86df0dc6 0x262c0de81c3133e 0x22ec47181151c1e)) (q (w 0x25341d883951b02 0x1ccc55d8d9c807b 0x70c4cf803d12ca 0x2c2a48e0f1316) (w 0x70c4cf8d9511c6 0x16b42438d76807b 0x1c6a6bbc7150b66 0xce441f83830cae))) (q (q (w 0x17c4bf8875122a 0x45409e806100b2 0x266c1ca8d811176 0x35dc399872f12ca) (w 0x384428885170da2 0x7246fb898301d6 0x70c47183d7132e 0x383c4c5803d129a)) (q (w 0x35de3398c7a807b 0x38026c0c16f0e31 0x303438e4df78e5e 0xd246bb871a981b) (w 0x160c0ac800f0686 0x2c4cb85450b0a 0x17445568a6e8693 0x259443a8681057e))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc25b84e71336 0x3c2d685ab1bee 0x2c4cb83d902aa 0x10ac4c985fd084e) (w 0x474297842112fe 0x1ccc0e985ac82ab 0xd246d1815494df 0x267c471803d130e)) (q (w 0xf6707898b0386 0x3ec08e8db5130d 0xd2626f85aa82ab 0x238e26f83f108a1) (w 0x70c4cf803d1b2d 0x70e16a86c4807b 0x28f430a80571445 0x13e41fa898712fe))) (q (q (w 0x260c0788a570a2e 0x21d419589150dc2 0xf640de81d11176 0x365a511c94d07ae) (w 0x36da6bbc5b30e5e 0x1c543848d97801e 0x1b744d1872f0cce 0x265c6bb84e509b2)) (q (w 0x368e1fa85169aef 0x288c6bb4db781e2 0xb9428080ca9447 0x3a065c11301ba) (w 0x22ea573c53515ce 0x31ea6bbca3d037a 0x3c6c14a239446 0x33663338cd89b07)))) (q (q (q (w 0x365e26c89971b2d 0x21da6c1c9971b05 0x238c573487780d2 0x238e030811d0842) (w 0x2b9e3708db71305 0x37026fbc2830cf9 0x16d42e24e0189fa 0x38562bf8af09c1f)) (q (w 0x2aea573cae718f5 0x14409e4abb8e66 0x35dc6da844301f6 0x211c4278a210fbe) (w 0x144427c89870dfe 0x365430783d707b2 0x266c573897f129a 0x3c46ca4a239446))) (q (q (w 0x160c6c14a239446 0xe541de4ae78afe 0x288e5118d9c98f7 0x259e0838b2912cd) (w 0x120c28786d10e29 0x37d42d44b298902 0x36760de85949b2b 0x6f42ca81371ba1)) (q (w 0xcbc4988d670b66 0x267c231845f1b2a 0x361c4c94d959446 0x36d631c862312fe) (w 0x25925ecc5ef17b1 0x18d46b24dd18f5a 0xafc26686aa9c2f 0x259e4b388ba9c33))))) (q (q (q (q (w 0x386e2b383d90b02 0x386c6c1858712cd 0x2b9c4c3856707b2 0x259e4a68d950b52) (w 0x259a6cac2810cf9 0x259e511899f1bea 0x179a6fac4ff1bd5 0x22c02384f51b6a)) (q (w 0x22ec4c98193008a 0x35dc0aa8a3d1b0e 0x267c01e8a2115da 0x5564a6897f1446) (w 0x17b43098d7f0e0d 0x5543eb8d149177 0x259c6fa8987096e 0x37c0ee415588d2))) (q (q (w 0x35a427d8d6f0a22 0x267c4bf88bb02aa 0x112467841559446 0x37944c98b431bda) (w 0x1c1c39c89650f5a 0x554275899b1846 0x288c4cf894d132e 0x556386822b12ce)) (q (w 0x361c10285eb1325 0x1f5c3c98aed0476 0xaf402b84410fc2 0x266c4bf88750c26) (w 0x134c26d84a50942 0xf640aa8d831b2e 0x259c25b894d07ae 0x8146e1899282ab)))) (q (q (q (w 0x1e4c576823b1b0e 0x15c22087e10fae 0x25fc43a8613057a 0x134c26d84a11336) (w 0xf5c1ec8d831b2e 0x1b542a541dd896e 0x77401e81550d9e 0x2534511899f12ce)) (q (w 0x1b1c365854a82ab 0x25340ee8155007a 0x5564b38a23133e 0x2ea42f586cf1265) (w 0x8ec6c382051326 0x1f843eb879315da 0x21d415e80570882 0x1294250899b12fe))) (q (q (w 0x360c6cb84d309b6 0x1cac25b83d707b2 0x18cc0e884f483bb 0x1c5414086b50cf6) (w 0x77423487090e32 0x253438385ed0b5a 0x5544d1872b12ce 0x1a9a0eeca23133e)) (q (w 0xaf43408d87155a 0x266c4bf88750c26 0x360c6cb84d309b6 0x253438a854b0cae) (w 0x267c39584b7007a 0x1b2c37889931446 0x5544d181dd0d8e 0x5564b38a23133e)))))) (q (q (q (q (q (w 0x261c0eece1b1b05 0x25340aa8ae70946 0x385c383415592ce 0x288c4cf832d1262) (w 0x35ea196c155122a 0x288c4cf832d1ace 0x1f5a0aac155122a 0x1f7c68a432d95ea)) (q (w 0x17e42e886a79042 0x1a041ec84350f5b 0x360a410c6f11326 0x20844bf84d30a96) (w 0x1b1c4b384b7007a 0x288c4cf81550d96 0x266c2a58d969043 0x1b1c4b3803d1042))) (q (q (w 0x77201ec1550d96 0x1bcc4c3803d0946 0x288c4cf894d02aa 0xcdc4cf403d92ce) (w 0x2ca46e641559446 0x37942418481187a 0x361c0f089931aa2 0x1f5c3c98aed047a)) (q (w 0x15c15e84410fc2 0xf640aa89150c26 0x288c4cf894d07ae 0x25fc2418481096e) (w 0x21d4272899b09be 0x5564b3803d09ce 0x34e44c98d511bc9 0x120c4bf81550e56)))) (q (q (q (w 0x259c01e84df0902 0xf6511899f129a 0x361a0aac6331b89 0x25fc26485ed0d4e) (w 0x253401e898b02aa 0x7746eb899283bb 0x34520eec32f1262 0x13242f683d9065a)) (q (w 0xf44c5815512fe 0x77448a86291326 0xcd46e8899282ab 0x25340aa87070de2) (w 0x1aaa0aac337122a 0x35cc4c541dd8576 0xcb64a68155007a 0x55434e870d0ea9))) (q (q (w 0x35c44b246a7807a 0x2a0a353c1550d4e 0x2b442f347558a02 0x189c20f86f319e2) (w 0x20842da8d649043 0x265c19b832f1262 0x264a196c32d130e 0x1cb44b2832d1c0a)) (q (w 0x253435389a302aa 0xf6434087ac865b 0xe5439047ad92fe 0x371245dc94d10eb) (w 0x28e445d867f1ab2 0x1eb44c98d150fae 0xf44c5897f0992 0x268c3968965065a))))) (q (q (q (q (w 0xc120aac1550d4e 0x299439246a781f6 0x5543098e028f5b 0x20820aac32d12fe) (w 0x15bc50a432d8b6a 0x266c3168dc49177 0x1ca46c5496782aa 0x1c1c0aac1551336)) (q (w 0x35e44c9499792ce 0x25341ec89970de2 0xcd44b2803d1316 0x5546f38337122a) (w 0x1ec058415592ce 0xe0c558496789d2 0x265e6228d589327 0x353a511c5ed0dfd))) (q (q (w 0x1a4c35e4a3d87ea 0x2b9e1ac8cb095a3 0xefa57ac22b0c89 0x128c2284c238352) (w 0x311608e852f00c2 0x4f2586c0ef1619 0x8942f14d1580c2 0x369c0aa8d929a73)) (q (w 0xf601e898b129a 0x25361ac81a91639 0x216258ec0f11579 0x5546d04d4f87ea) (w 0x14c201ec03d130e 0x1b542e0415589fe 0x17146dd85c0930f 0x24c26b3c6d51acb)))) (q (q (q (w 0xf418c83231b26 0x35c606f8e009ad3 0x1c6c6b9c6570d59 0x35ee1c583bc9aef) (w 0xc4a6bfc72f1561 0x1c422b4d838df6 0x362e23185909b0f 0xeea2eec6fb0bb9)) (q (w 0x9ec0ff43bb8572 0x2400987e89b27 0x1fa26cbc9c5001e 0x33e26d0c0dd01da) (w 0x1bdc29785310856 0x369e14c869899f3 0x178c2f286f70859 0x32be37b8cae9b6b))) (q (q (w 0x9e46ddc03103fd 0x37162e18dc38b82 0x199c55887150d9e 0xe0c44c4dcd8e52) (w 0x97c1b98cc89ba3 0x379630786fe9baf 0x55a6f3c4ff1c29 0x137c0074ded868a)) (q (w 0x183c4fd4df589a6 0xd0412f4e018bfa 0x1c6438a82811c07 0x2fc17982ec9c0b) (w 0x17b45958c1885e7 0x385e08a8ac69c2b 0x14ba6f6cded0325 0x321c0f64e1b823e))))))) (q (q (q (q (q (q (w 0x1e643a887810212 0x124420b41ed8f3a 0x38762b7851e8f03 0x387e18387b50ffe) (w 0xaec2ea881b18bd 0x18b447d8903081e 0x38860eb85ed0c3a 0x1ed4711c7ff0a3d)) (q (w 0x389e51b81071c4b 0x235a714c6e711d5 0x13e47144e2b8dd2 0x15bc47786f30a62) (w 0x236c1ca8b410ace 0x38a646f81d70646 0xf0c028819b0279 0x28943c787c1046a))) (q (q (w 0xaec58c83950f66 0xcdc19188d311b6 0x334716c1d503ae 0x242c394890311be) (w 0x240a714c3351c52 0x38a447987351c5a 0x38a6066833511be 0x38b63db88651455)) (q (w 0x387a717c32f11ad 0x1ba47174e1f83ae 0x387c479872b1216 0x45c08c88db11de) (w 0x68c67e4e1f81f6 0x1cac39488f31206 0x234c46d86e91216 0x2d3a67ec3370646)))) (q (q (q (w 0x1ba44854e319472 0x387c67e88ae9c67 0x38bc19a88df01f6 0x38c43e048af9c52) (w 0x174a70fc3bf19fb 0x300447d4e299036 0x38be36e89069803 0x115a71ac19d077d)) (q (w 0x13ac35f4e3789de 0x38ee205804e9c73 0x23aa418c7d11061 0x1b74370890b14ea) (w 0x38f62b7871e94eb 0x38fe30882bb18bd 0x23ec0fb86671a99 0x17b430485fd11ee))) (q (q (w 0x1ecc40f85d29c83 0x183c72089029c87 0x390430a88d29c83 0x2dbe5b7851e9c83) (w 0x29d2722c1fb0fe9 0x239c47d88f70b6a 0x17b472085ff0c16 0x211c71f89030dfe)) (q (w 0x2c643d98a250f1e 0xcac19388d311be 0x236c197890703ae 0xd3438d4a758632) (w 0x32962da8ca49c7f 0x1d0a720c1a716f1 0x1a046ab4e478dfa 0x2cf43904d579456))))) (q (q (q (q (w 0x392e2b38b6a9c93 0x38ba726c56f16c1 0x29d653a890b065e 0x12ac2164e2b9c56) (w 0x393e33f86a29c5f 0x19ea483c6e3120d 0x322a33dc48b0506 0x1bbc46b45538aa6)) (q (w 0x15bc2ce4c8b94ea 0x388671088e69ca3 0x2c64729c33511bd 0x33417887a3144a) (w 0x1c6428888db069a 0x1c1c36386cb0dea 0x235c0ea81d70e56 0x242c64588eb14ea))) (q (q (w 0x1bb447b490b9c56 0x38ae36885149917 0x395653a86ed11ad 0x236a72bc1d716c1) (w 0x23cc2b78e570646 0x236e19a88df1216 0x29d446b86351915 0x3882485c8db11e7)) (q (w 0x23dc72988db0c66 0x236e48588d31caa 0x242e03582c116ad 0x16ca710ce0d0a21) (w 0xe641df4e538946 0x395e23985649cab 0x29d446b88db120d 0xb9e1738bee91b7)))) (q (q (q (w 0x147a72cc4b70b45 0x1ca47194e5b81f6 0x322a719ca7511ae 0x235c7198c410c5a) (w 0x322e46d88ef14ea 0x3002719c40b08a5 0x1e2c47b8aed0c3a 0x237c15d8c5f0dda)) (q (w 0x75c47988d3066a 0x322c4818a7511ae 0x381c44748f38bda 0x235c0ea82f106b2) (w 0x236c47784f914ea 0x239c19688fa83ab 0x2d7c30985fb11ee 0x7543d4878f18be))) (q (q (w 0x237c45788d30576 0x310419a83370646 0x235c47f81d711e6 0x240c46d88ef14ea) (w 0x1bbc47541d59916 0x75653a88d703aa 0x1a6a0ebc1130ea9 0x1d5635e86c5094a)) (q (w 0x16c60e884f10b61 0x2daa3d4c051088d 0x754483488f973e 0x37da0eaca7511ae) (w 0x13e46e548af8916 0x235e0788da091a7 0x358a1f3c6f107cd 0x1bec09548db8de2)))))) (q (q (q (q (q (w 0x237e2fd8c508257 0x30da422c19d1089 0x11a414b48e79c2a 0x23ae0788c34852f) (w 0x33ea415c64b1055 0x1b1c62348ef8346 0x126e2bd849a91e7 0x163e2c784690b25)) (q (w 0x164e2f286c90bd1 0x335a2f2c5f5189d 0x18b46e645e989fa 0x1c9e2b7872691ef) (w 0x27aa24dc4bb0935 0x220a47dc5ff0c16 0x36fa47fc8810be2 0x1c6438e8c9f0da2))) (q (q (w 0x3dc5198ac09207 0x29d65fb8d40920f 0x1c7433dc67b0301 0x140db815896bf) (w 0x30fc101817f0302 0x30063848ac097ef 0x174261ac4870e39 0x2cd44234c47881e)) (q (w 0x313e4f78cac966b 0x314633783810e39 0x65c0cc81b102ad 0x322e080830698bf) (w 0x7543a2876b01ad 0x27c430489b481af 0x1b7c503499d933a 0x15f428f4cad93de)))) (q (q (q (w 0x1b7c4ee4cd7820e 0x350636e89e899f7 0x358e26784cb1369 0x35a6d0ce530b59) (w 0x20aa6dfc1010212 0x99635186ab04ca 0xef2532ca6516d5 0x380a665c3951996)) (q (w 0x5e40bd82a104fe 0x432150c1951546 0x4361828303006e 0xfe01f80430a5d) (w 0x1c7a5bacb750e49 0x7040c94dcb8aee 0x139c26d80089b9b 0x24cc33a87149bef))) (q (q (w 0x385636a85149c07 0x394e2d184730b3d 0x397637987290e0d 0x197a5c0c1d51701) (w 0x754345465f83aa 0x1d160ea87448d17 0x1d22000c1d50001 0x7543a9474983aa)) (q (w 0x1d2e0ea874a8ea7 0x1e723a8c1d50ea1 0x7543cf479d83aa 0x1e660ea87988f3f) (w 0x1da23b3c1d50ecd 0x754127476983aa 0x33160ea8cc4849f 0x32ea55bc1d5156d))))) (q (q (q (q (w 0x7541b34cbb83aa 0x7560ea81ec86cf 0x395c0f6c7a11011 0x329630f8ca49caf) (w 0x178a082c1050a3d 0x86e2da821b0c42 0x397e4dc84cb1115 0x9ec35f84b30155)) (q (w 0x33044324e618cde 0x2ede0d18399176e 0x330613e82710d7d 0x1aaa731c4c916e9) (w 0x15bc3924e658992 0x2400788069ccf 0x1172734c9e30026 0xe3465d4e6b8ea6))) (q (q (w 0x33a2736c3bf078a 0x1b4c38a4ce98352 0x39c60e985b29cdf 0xa0614182810301) (w 0x164c5c1c1db1705 0x3242a381569ce7 0x47401f813c9ceb 0x177608f85dc9cef)) (q (w 0x39e667c842f0a5d 0x15ec73dc40d0a39 0x1db63a4876c9cfb 0x39fe1288259070d) (w 0x1bdc10e842b0bcd 0x35e05a80d69d03 0xe4c1828a971425 0x3a0e1f28e6a952f)))) (q (q (q (w 0x3a161fb80ef0a2d 0x282a743c6e3140d 0x195438b4e898dba 0x1be410d4e8b8c9e) (w 0x193c30f8d6c8437 0x1b845034e8d8ca6 0x178c02685e09d1f 0x3a4e32986511d23)) (q (w 0x105a74ac6e11389 0x250a74bc7e70fa2 0x2f4411d4e998dc6 0x82c1814bd18606) (w 0x3a7651c8a2a9d37 0x35b6329864f1ad9 0x282c4a183770e2d 0x193c32a86dd0dc6))) (q (q (w 0x37c3df4717940e 0x82c1d083088f7f 0x46408f88cb12ba 0x82c11d4e9f81f6) (w 0x3a8e3968e8a9d43 0x96c50583691d15 0x3a2e31b8d6c86d3 0x10f2752c8490dfd)) (q (w 0x1bec36d4ea7881e 0xb84329865509f2 0x250c3748a0a9d53 0xca61e683291d46) (w 0x17ac189840b1739 0xca438b4b9d8df2 0x1c5e1708e988653 0x282a194c3d10651)))))))) (q (q (q (q (q (q (q (w 0x1b7c6274ea38e36 0x119437089c51ada 0x1c52232c46f08d6 0x1702755c64f0caa) (w 0x954756c5c31b76 0x147a757c6530c9e 0x15c11d4eb18202 0x12c0238c5e9d67)) (q (w 0x13c435d4eb58016 0x19441f389e30e6a 0x2d4a75bc6530c9e 0x3a2275cc04b008e) (w 0x3a2627886bb0e5e 0x3adc503864f0ca2 0x96c12a82db05ba 0x68c6664ebb8652))) (q (q (w 0x6cc0ab4ccd820e 0x232c0cb81998332 0x2c0248045199a 0xeac11289d50b1a) (w 0x164c37c86f712ba 0x11ac12e86510bc2 0x278c154865308de 0x96c12a82db1d76)) (q (w 0x3ae2022c32912ee 0x2c02580470332 0x96c12e83ab08de 0xbc05e83dc8333) (w 0x15bc6c28522805f 0x6540178dce9d7b 0x1b422b8ebd01f6 0x6646da84ef0372)))) (q (q (q (w 0x33342c682051196 0x240432885190eba 0xaa4329846f08d6 0xb6c16e8ebb13c6) (w 0x114205897704aa 0x96c12e83ab12ba 0x10ac69c41998652 0x19440cc89d50dee)) (q (w 0x666022865304b6 0x250c0f48eaf13dd 0x21443c982370632 0x107c4d986150dfe) (w 0x3adc50389250552 0x96c12a82db05ba 0x178c10280450652 0x194432981990df2))) (q (q (w 0xbc18781948ebb 0x45c0dc84571b9e 0xb6c277890100da 0x96c194825505ba) (w 0xe640d18ad8861f 0x10b42b7830f1196 0x3a4c3ae89d50b1a 0x19440cc86f90bc6)) (q (w 0xaa4329846f08d6 0xca44bb8ebb13c6 0x36c1ee4045808a 0x6660e2813d01ce) (w 0x32b2187c6df13dd 0xb7402286230c36 0x116194825b04aa 0x96c4f781f10b85))))) (q (q (q (q (w 0x7c6329864f04ba 0x250a3aecce510a1 0x240637186df03e2 0x18841874cad808a) (w 0x178a656c045195a 0x281c37886290482 0x1143298651195a 0x32b627c8d6e808b)) (q (w 0x280a3dfc0ef0f7d 0x27e444282d71456 0x3a8a69cca39008a 0x193c32a834d06b6) (w 0x3a8e28d83089d27 0x17f44f78d6d1365 0xd5c3cf4d6d8be2 0x288450a4eb7869e))) (q (q (w 0x240419b8a069d77 0x3afe03684549d7b 0x27bc376832f1285 0x3b041978eae9d83) (w 0x1bb44f74eaf9d7a 0x3b161058b189d87 0x278a763c8510f6e 0xb6c32786511d12)) (q (w 0x3af412d825505ba 0x3a261948eaf140e 0x3b267578465140d 0x1c5e1c587171b05) (w 0xef418c8e931285 0xaa43e58e9f0e2e 0x17fc37f88510f6e 0x3abc5038ebd124a)))) (q (q (q (w 0x1144fc832912ee 0x1c5c762895c8e2f 0x17fc37f88510f6e 0x3af402289f9124a) (w 0xca44bb8eaf140e 0x1c5c45d89d48e2f 0x26cc37f88471442 0x281c2ff8e891d92)) (q (w 0x249402289f91d5e 0x18b476047179d7a 0x96c194825505ba 0x18b476148bb8e2e) (w 0x1c5c12488ba9b07 0xd341ad8bfc8493 0x4f245dc64f0caa 0x27125fec5331a5a))) (q (q (w 0x1b8c37089431d52 0x281c18c8e989a5b 0x34e44234e898492 0xb7c04e82dd0dfe) (w 0x1c5c2f6825504b6 0xe541248a070652 0xca44bb8e8912ba 0x1c5c318830e813b)) (q (w 0x27604e8249140e 0x1bfa16fc7b71d45 0x2744928d399d8e 0x1c5c2f68e8912ba) (w 0x924503804513f2 0x8a204ec32912ee 0x1762121c0410486 0x8146154249809a)))))) (q (q (q (q (q (w 0x1bfc4238aed013a 0x1144fc89b30bfa 0x81458c895c8bb3 0x1edc1948977013a) (w 0x17f437f8d2d10a2 0x275402289f91366 0xfd418745d98bb2 0xb6c277824308a2)) (q (w 0x8a4026825505ba 0xca404e825b0bb2 0x11942ec4229808a 0x3a54114809d048a) (w 0x906120809c8453 0x96c1208323044d 0x8a45038045013a 0x2760f082f0808b))) (q (q (w 0x2852113c40f17b1 0x15bc71e885f0ff6 0x9062648e508453 0x2ada121caad188d) (w 0x2a3a122c65d0cb6 0x2cc45b542559526 0xca61a683bc861f 0xc3a232c81d188d)) (q (w 0x1874761430f881e 0x1f045128e9b13f2 0x1c5e1ca8d008bb3 0xef2549ce2d1d35) (w 0x10ba548ca2b1522 0x360c7574b31808e 0xef2615c32f1286 0x30ac50182bb0bb2)))) (q (q (q (w 0x24944a183951176 0xcdc197897712ba 0x3abc38283350646 0x232a45dce870bb3) (w 0xb40ff4c2b8aea 0x7c60f889249a03 0x34b620785770a39 0x360e0f282b30479)) (q (w 0x13f417481211779 0xba62ec8e8e8243 0x130422384770b49 0x38b61c78720977b) (w 0x1aaa728c4910a39 0x27ba743c4930d0a 0x13b42d54e899d1a 0x1e64104874a9d1b))) (q (q (w 0x1a7e34f871e9d1f 0xef245dc8bb1285 0x1a1c3cc49438576 0x240651189009d27) (w 0x10b2511ca6b108d 0x28e45b54e958096 0x3a8e37f88471d3f 0x1e12511ca230dfd)) (q (w 0x11cc3564ea98ed2 0x3aa675482129d5f 0x3af61cb838f0f39 0xda2760caed1c25) (w 0xef21b4ca0b0e66 0x193c32a8e3f9c7e 0xaec19589248cab 0x25dc50587cb0caa))))) (q (q (q (q (w 0x3a244d9465586d2 0x176465a8a069d13 0xc644ae83950caa 0x3aaa1b4c36912ee) (w 0x282c1b48a030e5e 0xda62ec8a070dba 0x2eca32ac0270a2d 0xda474c4a0b81ea)) (q (w 0xda62ec8a0713c6 0x281c30a860903e1 0x38e265ac5ed0bb2 0x278c022864f0ca2) (w 0x7c24f1c3690bda 0x278c50186030c22 0x17645038cb51366 0x281c74c83690bda))) (q (q (w 0x331c42341f18bb2 0xda418c895c86d3 0x25762ec8a070dfe 0x25764ae832712ed) (w 0x22124f1c1f10ade 0x12dc27785a30356 0x278c74c488583e2 0x2ada4f1c5d9140e)) (q (w 0x6a42d24495892a 0x19444428c949c73 0x1d2a022c0450c9e 0x260437f48858212) (w 0x434000876e9303 0x43613586ac8003 0x1764503895d1d31 0x25760d58ddc8edf)))) (q (q (q (w 0x10bc36f8dc113dd 0x96c1d58eb50f7e 0x13e4237846b04ba 0x278c4ea85670bba) (w 0x15d446585d9140e 0x10ba12dc1f10ede 0x39dc289813d0896 0x1bdc12d81bb08d6)) (q (w 0x15d4465852f0a62 0x159c17489c509f2 0x7c43b789e313aa 0x55c0238192992b) (w 0x325407580df0f7e 0x15d4465825b0376 0x13e429785310dee 0x11bc12e82e9138a))) (q (q (w 0x159c4f189d503e2 0x30ac0f8425b8ede 0x275412d81190ede 0x288470e425b93c6) (w 0x182c30a8e8884bb 0xba44e28d6d13f2 0x96c2f685d9140e 0x280c2b7804488df)) (q (w 0x29ec74589ef0c06 0x35b44fc8901109e 0x96c2f682e9138a 0x281c237892503e2) (w 0x32d445d40458bb2 0x275412d80451366 0x25dc1938e98808b 0x1162ec8a07008a))))))) (q (q (q (q (q (q (w 0x18244f7823f0b85 0x3a046d88db51366 0x27e42378925008a 0x17b417489c51ada) (w 0x194c2ec8a0704b6 0x116328846b0c9e 0x1d4a0b0c1610779 0x99c3ce41f18212)) (q (w 0x147424c871e847f 0x1e84404856284b7 0x11ae3c0851c85d3 0x264a237c3771ba1) (w 0x99c11e45638e5e 0x193e0a481908bb3 0xd961b2824f0f79 0x1b12328c0610fd9))) (q (q (w 0x8da329c6670c5e 0xaec62e41ef83de 0x1e0618c894a8edf 0x1ef600c801d0479) (w 0x13a3dfc31912c5 0x21a245dc08b00b2 0xbc2465c1bd03a2 0x1c92480c1e306ae)) (q (w 0xe6c39149258d0e 0x7a40f1877e92ef 0x264e045804e8eff 0x1e6219dc33b0e45) (w 0x17224d9c2b5055a 0x8524e2c6670c5e 0x1034207845d0f12 0x238464b897c93ab)))) (q (q (q (w 0x30f24f1c045125e 0x199c558834d013a 0x27be0de888c813b 0x27e6397873112dd) (w 0xba6174847b1d5d 0x364a501c34d1af5 0x30ae2e38a078052 0xba6743853b05d1)) (q (w 0x32560f1836105e1 0x325e20880530885 0x170265ac20b0bad 0x186c2e04d6d8d9e) (w 0x364e08083049af7 0x1d4c010801b0471 0x19d40ff401b9916 0x35ee2da8d7a9917))) (q (q (w 0x24f449f8a49128a 0x97e022825e9b63 0xdca52ac04514a9 0x1141bf4373808a) (w 0x2d0e0228b4286ff 0x212a1b5c04506d5 0x1145a2484b808a 0x260228008968b)) (q (w 0xb3a13bc04504ed 0x11400742cf808a 0x4e0228012801f 0xb4266dc04519b5) (w 0x11465c42d1808a 0x238e02288e29973 0x20826dac0451c09 0x1141964821808a))))) (q (q (q (q (w 0x37460228df4865b 0x37da6ebc0451bad 0x1141504df5808a 0x37de0228e728543) (w 0x31a2022c0451705 0x2d43b6426784ce 0x244054b839ad2 0x381618c895698d3)) (q (w 0x1e72739c2bb0d59 0x4c4014e778722 0x1a441464e878012 0x772146c21f0592) (w 0x4c3f64e898d02 0x134c6e880091d17 0x3c4024e9989be 0x31a2755c0090026))) (q (q (w 0xf82634c013001e 0x65a757c0090026 0x25e08a80971bda 0x383a6f6c0770065) (w 0x3c7454e0f8c42 0xd5c3ce4e8b8012 0xd7c4494eb5869e 0x18f6038863c9d87)) (q (w 0x1482764c4110a41 0x3b22290c0fb1c66 0x27bc4514ec98212 0x6e443349ef95c6) (w 0x7144344ae38362 0x224a571cae3111a 0xb040534acb9596 0x6040c583731d97)))) (q (q (q (w 0x29a0c5c07702f2 0xb3412f4ecd8122 0x52412f4ecf8586 0xdcc0c0817b00f2) (w 0x21b474689189da3 0xea41d3825e9da7 0x244418c890e874f 0x85c04a804e9dab)) (q (w 0x3b66140871a9daf 0x24009800f0029 0xa860a382a09db7 0x3a1a757c00f1d5d) (w 0x2fd412f4e87801e 0xc544ab4bf586e6 0xa8608782a0862b 0xa82741c3e91d05))) (q (q (w 0x161c63442a18022 0x13642d74edd8b02 0x1d3412f4edf8e5e 0xdcc76c474d874e) (w 0x1b5c18983a9074e 0x199c6b64ed98d9e 0xf4a6b6cd2b0c62 0xd1c2f14ee185a2)) (q (w 0x2e3e5c786aa9dc7 0x2f72772c72b0e31 0x7d43fa4bdd8d02 0x43c08a89a09dcf) (w 0x3bae34885e29dd3 0x3bb614e829b032d 0x3bbe26d84e710d5 0x21aa778c4f10b65)))))) (q (q (q (q (q (w 0x161c76f4ef38b0e 0x26e0a7809a9deb 0x147a0a7c05f1341 0x22aa77bc56f1b0a) (w 0x322277cc5571582 0x1cbc6954c8980b6 0x199c31885c29df7 0x3bfe33a825e9dfb)) (q (w 0x2fc2780c295032d 0x3c0e4678bf1820e 0x16a2782c10f1005 0x118c24185b31b3a) (w 0x3c1e499871508be 0x178a784c7cb1085 0x3c363908f0b8cfe 0x258a114c6810451))) (q (q (w 0x8445404f0f8dce 0x1b9c4f444138826 0x32261658c889503 0x24f2788c10f1015) (w 0xdf44974f138dd6 0x164c4fe4f15912a 0x3c6615883c29e2f 0x3c6e11586e114d1)) (q (w 0x1722689c4b71a25 0x3c6a78ec66907e2 0x19fc2c94f1b8dde 0x3c860a389a09e3f) (w 0x3c12232c46510bd 0x35842e94f05822a 0x394c1ab868a9e47 0x3c9626c886a8d17)))) (q (q (q (w 0x16ca793c3a90625 0x52c0bc4f2989ca 0x18ec31489fa9e57 0x3c7e2058f1e8c53) (w 0x6ac796c2bf0785 0x1d7e3af83bc9e5f 0x3cc616582c104bd 0x133c0d58a7f1e5d)) (q (w 0x3cce34e87429e5f 0x10f279ac4a510d5 0x10b42f54f37896e 0x279c5f089b69e73) (w 0x34942c0886a9e77 0xe361c68e769a4b 0x2b2273bcd8f13cd 0x3cec6924f3d8732))) (q (q (w 0x279c0de89b71cee 0x39de0d58b789a4b 0x237478280e70315 0x4543f5418b80d6) (w 0xd1c6ac4f3b821e 0x3d06191895a9e7f 0x24123edc2bf0fb5 0x1dfa77ec1d91dfa)) (q (w 0x10445cc477f83ce 0x189c3834f438412 0x3d1e023842c9e8b 0x1a5425784b316a5) (w 0xa945938ba89e93 0x3d2e34c829f0546 0x305a604c0571811 0x18b44af4f4d8996))))) (q (q (q (q (w 0x18cc7894f4f92b2 0x24ec11489449ea3 0xcbc4974f53927e 0x1bbc7abc3351eab) (w 0x3d2e7a48f4a9eb3 0x21ca717ce2f19e1 0x3a0a7adcb3900ae 0x18cc38343d787ae)) (q (w 0x2e4661f8b909d07 0x24fa61fc68f0b25 0xddc6dd4f5d8dde 0x36ee2e085c306f6) (w 0x2dba7afc27903fd 0x251a104c1090412 0x1b841938b6f8dde 0x155c4554f619eb2))) (q (q (w 0x3d9614985929ec7 0x322e2e08c8b0b89 0x28327b3c107119d 0x17127b4c9f30c0a) (w 0x179a7b5c3f903fa 0x37cc47c4f6d8092 0x7640ef88d50c16 0x30646994f6f8bda)) (q (w 0x34ce61b89189833 0x3dc64a28611121d 0x3dce491861113f5 0x383e1fc81f91c1d) (w 0x30727bac86516d5 0x3b8c2f34f779a4a 0x6442c08a429ef3 0x390c1834a43832e)))) (q (q (q (w 0x194e27586529c87 0x18441158f6f1209 0x3b8652a8ee09edf 0x4c004800f0fc9) (w 0x27c42fb89ea9ef7 0x1af4348884a9efb 0x3e0666c82d09eff 0x1af4384868f1905)) (q (w 0x9e41388c3517f6 0x16d42e18ead0b82 0x25c44bc89730cce 0x8ac30586110bfe) (w 0x106c61f4f838bda 0x2d361f88b4c987f 0x320c34884d50d75 0x2fec66c870904be))) (q (q (w 0x3d927c2c66711c2 0x1a4435d86bd0892 0x17041f88f85168a 0x25a44b985b51c8a) (w 0x17b447086150bfe 0x1b844bd4f658cce 0x3d667ac8f611f0b 0x1a44635cc6b04bd)) (q (w 0x19bc12f4f619212 0x2d5e1648b569f0f 0x3e2635886911bad 0x1af26d2c68f1b49) (w 0x97a775ceeb0526 0x37145fd42e785ce 0x1ca433386c70d92 0x23dc5c94f8b8c5a)))))))))) (q (q (q (q (q (q (w 0x3ab413885c29727 0x2e4e5c98b6e9f1b 0x3c7a7c7c7090e35 0x103c6bc4f1f840a) (w 0x19fc10285929f23 0x2cb4392840b1632 0x2c4a7c9ca211472 0x3e4449d4f9585fe)) (q (w 0x3e6608b813c9f2f 0x17526a6c61b1a99 0xc8c4af481b9036 0x1c7432b85de9f37) (w 0x123c1438ab68bbf 0x3bfe3858efe9f3b 0x1c6c33a83a705cd 0x1c543678eac85cf))) (q (q (w 0x8d63fb82349f3f 0x1fde74d8b3d1591 0x17127d0cf4b1ab1 0x256a7d1c027004a) (w 0x3e9633f86811ab2 0x17ec3acc3950eb1 0xc8c4ca893f125a 0x251449a8dd51f4f)) (q (w 0x3b727d4c56f1eb2 0x24b27d5c5ad17c2 0x17ec7ac83230eb2 0x1d664878dd5127e) (w 0x15f445a81bd1f55 0x37544ca893b0eb2 0x2e4c4a289351f52 0x24f23acc6ef121e)))) (q (q (q (w 0x3ea6375867f1ab2 0x21bc0dc8fa11e25 0x3bdc79788b501f6 0xc8c5898395142e) (w 0x25147ac83b10a32 0x3d647d3893b0ade 0x1cac49d856f128a 0x2e4c377890f0eb2)) (q (w 0x3e8624189328eb3 0x1c727d3c1c90b65 0x3bfe1b987191dfe 0x39ca7d0cfa10e29) (w 0x87c7934fab8cae 0x3eb62018c8a9e4f 0x147d64faf8006 0x3ece13c85c69f63))) (q (q (w 0x12ec24d868517ad 0xac61588eb497af 0x19fc73183951625 0xaec375893d1ab2) (w 0x165c7a9856f1eb2 0x24f27a9c9450c26 0x24ec39586eb1ba6 0x3ed6377890f1ea6)) (q (w 0x3ede0de872b0b65 0x12dc65a8aad03b9 0x22d41918fb7125a 0x24fc4c8830f0afa) (w 0x3d4c49d8fb5132a 0x1bbc4a2890f0c26 0x2e4c7ac8759086a 0x138c03d848c8eb3))))) (q (q (q (q (w 0x2e5a556c67307e2 0xb42e24b9781ce 0x3d4e03483f9027a 0x3c9a7dac75916dd) (w 0x100c2e34f278df2 0x1fe041827b00fe 0x20e06485470a09 0x2682064c83d1ce5)) (q (w 0xa9479c450580b2 0x31ba2a3c099012a 0x1bdc6524c6f8056 0x3c1608b8f04994b) (w 0x30fa78ec62f1e39 0x18443b74c3f8c4a 0x3a360e88e8c8edf 0x194a77ec1df1df9))) (q (q (w 0x18946d246538e5e 0x2f6e2fb8bda8c4b 0x14da6d2c5ff1d41 0x35a43b645378dee) (w 0x35e6b480d68edb 0x26a6d8c70d1b61 0x184c604409b8016 0x3a5e1ec8e969813)) (q (w 0x91204bc00b012d 0x42420942458c96 0xa7614e85468827 0x3e0a2a3c2d31cc1) (w 0x10444ea4e619eca 0x124e2498e5093ab 0x2e020c5c1b30315 0x31741744b819942)))) (q (q (q (w 0x1486099852085d3 0x322262ec6c91db1 0x11a404b4c898366 0xa8606d82a0812f) (w 0x27522a3c4dd0a8d 0x45c0c549d587b2 0xb9e1b982e68317 0x375262ec1df18b9)) (q (w 0x16f438e4e518e56 0x3a861778b128b7b 0x2e823acc32f0eb1 0x2e86083857d1c4a) (w 0x389603180590fc9 0x39aa76ccf9113b9 0x27ea735c4c300aa 0x3aba79cc6130c02))) (q (q (w 0x1c2c7c34f6589b6 0xdcc7c1c7190e3a 0x217c3fd8b2c9f0f 0x3eee19b87589f73) (w 0x178a7dec57d1e79 0x2c6407d82051e96 0x16d437883b119ba 0x3efe3848f069e97)) (q (w 0xe5451b8b3d1f79 0x2dbe7dd8b6e967b 0x3ef636386d30625 0x1c6a779c5811de5) (w 0x129c34c4fc18d9e 0x13c76b84550b26 0x3a5276bc423043a 0xc645b74e958956)))))) (q (q (q (q (q (w 0x11527e1cfbb12c2 0x307c3a64fc580c2 0x20c4332474d874e 0x3454790817a9063) (w 0x6f407483830046 0x96414a8bde983f 0x2a413a82dd1d1a 0x3b44d0808b015e)) (q (w 0x1b46e784ed01ba 0x2ab443540ed837a 0x27f44ae8c3f1112 0x2194102820b0f96) (w 0xe0c7c78a8f1682 0x2dbc1958929072a 0x1bac4f986671f86 0x9d67ac8fbb0ade))) (q (q (w 0x9d445588151735 0x3f0c7dd8f590ade 0x279c3978f7684eb 0x3f0c7dd843504ea) (w 0x2ab47a4886a84eb 0x102c45585931802 0x27f428e8b9b0c3e 0x81410587fb14f6)) (q (w 0x2a3c5a0885f10c6 0x3cbc07d88890372 0x279c3a1856f1dee 0x283450b88cf072a) (w 0x27cc195892904ea 0xec417f8b6f0dd6 0x2f7e7dd8fc31eb2 0x52c0408daf0011)))) (q (q (q (w 0x6040bd8ee9031a 0x6f40748383183e 0xfc426f848c983f 0x268404d80130ce6) (w 0x3d4c20d8423010a 0x16d430f85931c8a 0x1c8410289fd0cfe 0x289451c83031456)) (q (w 0x22240d283c30f82 0xaec1d8839501da 0x6f41958929141a 0x27f2076cc1f1156) (w 0x21942908a2b0c3e 0xfe43da87b70ffe 0x3b407d8ee9060a 0x283450b88cf17be))) (q (q (w 0x2dbc37589f304ea 0x3eec7ac8fc3072a 0x39147c48f6081db 0x186c2da83830b26) (w 0x2e6c20589fd1156 0x1fec53d851d142a 0x27cc42f8863040a 0x24243758a8f1682)) (q (w 0x26dc7e1839516de 0x279c2b78f5901da 0x16f417e42759f76 0x1b4c07483830bce) (w 0x102c77c88ab0d8e 0x29ec28e82411736 0x217c43185b50ff6 0x2d0454789f3040a))))) (q (w 0x1d0c2b78b6f0dd6 0x283439389fd0762 0x3f0c1ca89e704ea 0x3eec07689b71eb2) (w 0x4eb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287759922768338584451925302886404),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,556753465871342752221904209435695251767302),(17,846764701413195909),(23,7342691439533838475398),(30,1491011),(31,122060220211335),(34,1040433780048076967),(50,923348437818286213),(63,584376917884755621673132335245),(65,117661972979867),(75,8191286701821508419719),(77,68010157747890537482051728),(78,762648444787387580319506276372),(92,1932058535269662739),(99,100067639189659),(100,128452537784660947901095977),(101,118209647952019),(107,1918587497101152796676),(118,1139521214697103445),(130,1540282755445940231),(134,111225344837124888237309997),(136,824257697989820468),(144,959367336615452819),(146,74961592138865116760277112),(149,968391031162069127),(167,9150346249170507038840),(170,1108007568822427798),(176,96716463925149483609071637),(182,837758051981418645),(195,232759024105051520956086042646),(197,76470793806280871677927478),(204,60150036978055297937506438),(225,77380144848956864553558185),(234,3456759802112935745219127549122165059881156612),(235,127008023060627),(238,111225344864159681416273961),(246,12876304794493026664514),(247,49187358565167906820731697376048496644),(248,123615875086332472095555588),(255,810742502202318980),(256,125357010518181),(257,1026915284316102788),(260,423386197419958279),(265,10847144907794660253702),(266,10847144912193109417990),(269,1071983720276615337),(274,819750800968704134),(275,13208377720165559361609),(276,508963389251969097),(282,12654682629889404993544),(287,14905446626656816316453),(288,12987016787981905879113),(289,13614192579538177417289),(290,279807395833728110513388732462),(292,1108003719927357575),(295,1806001728584532012),(298,3468280653921726627872),(301,1720563080452825167),(302,227055661408278),(303,102266259734690),(306,500916249433740747871160036878566971506754),(307,402943173672859393384863905456401867415558),(311,126941195826498353548787724),(314,1139533859080822869),(315,9445872479810987868322),(320,1067448230181314708),(325,210013029539887),(326,8892371075658985758865),(331,557135889458790364289495687303),(334,609136323133382041685091147919),(336,999887088878067859),(344,122105677222655503727239217),(359,869296994543485073),(360,1085473625552068770),(367,130869725246509817381969958),(371,626473226191561373581543989405),(372,61147003104702867452716371966354128924),(373,9335160511064610136211),(374,837769598330101906),(377,102266796662933),(389,1909574074452197407),(391,508963389050642505),(394,1008912431550562358),(404,1441255788969967664),(406,75264155698215245596508328),(413,210013029638203),(415,1891545932383084570),(419,131957435981998),(420,1013431975708008608),(434,307041168638452088749129302044),(435,307041168527758110209454997532),(436,207264250601527),(437,869298643609600157),(441,1139514621251829917),(442,8892267485169968095374),(444,13429788191944442740780),(447,851279847053607069),(452,9298023808193998979227),(454,14905446628856175190060),(462,210013029621791),(467,860288145685758111),(470,105565935550622),(471,1035950524204638342),(477,96716463925156081215733777),(480,3210026235789811384351),(490,124804368744580),(491,262470492295739760873408970758),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,756685010740740136),(499,9187550532977523703905),(502,11953940565911115702276),(505,4169387534761150717984),(513,954875284611965060),(514,1026932878649892996),(515,1026937276696404100),(516,1026937276964839556),(521,463918594536169479),(522,12027664488512367419431),(523,12027736546106405347334),(534,963883583378350214),(535,1035941177416278150),(536,1035945575462789254),(537,1035945575865442438),(558,15053020595190753755202),(560,923326993851793540),(562,14130701413602044862537),(563,932334193106534532),(565,846849518089057877544653094918),(566,986377388634980484),(567,1139514621720789020),(568,119860593524899),(575,126034501605920164077404172),(585,188022327484495),(586,2251609936497483573855380341899308),(589,1860048774350102601),(590,108211847831768195266109472),(591,14130714927699797540944),(642,9150242665829321703544),(663,122060220711062),(666,1013428127551529110),(667,70126220933327874010955926),(671,1891563526716874778),(675,626470506219255790949660500104),(676,1139548704904274066),(678,436899197338763296),(681,12987016787981436035104),(689,9335137994716411764893),(693,14610298741271156064322),(711,123160269340830),(713,1071984270166769830),(720,29319919527915764756774943),(728,1153054010859307153),(731,1720428389808480311),(748,89464347848995859083894792),(749,116560313163828),(750,122060220833975),(751,633901771608690064996455661616),(754,13208364209366676987945),(756,14295670931),(786,9076883578784056991945),(788,1121524411662205030),(798,1085491218744918185),(807,57430876234641815261855886),(808,9298064316948259307644),(809,9335137994716411928752),(810,117107921592453),(815,20771479608898944531284343423091736617),(817,13429788193594314358828),(818,13503521126143398363182),(827,71637304344289428509073540),(829,72544293960492768682025108),(830,1135039063399170220),(837,3925082257428080641810340881835256196526153760),(838,13208332683068834390054),(843,131957436235982),(844,131957436039342),(845,131407076245678),(847,1720437187378135121),(851,170434436251703),(907,257522660409538627833044402184),(930,1751936540138848260),(931,138550545711189),(932,1769950938648330244),(933,1787965337157812228),(934,4503148070054836992469201363058833),(935,1878015339741216787),(936,1823994134176776196),(937,1842008532686258180),(938,77380144848956866029813934),(939,1878051627853185044),(940,9335173989971278880853),(941,31133308234815862091358230),(942,207262103035942),(943,279807093712908628154984661040),(944,227052842434582),(945,3481873),(946,3547409),(947,1751958533056086060),(948,1769972931565568044),(950,1992383480595044417540),(951,13577348635934729969705),(952,3350807),(954,3547421),(955,9445602263833278414911),(958,3350817),(959,51509734935509093791522631834990166022),(960,105565263495222),(964,3350823),(966,3449129),(967,3481897),(969,3547433),(970,1878035133500973082),(971,14352044320389790793794),(972,1783483730447679532),(973,14499618272979467206722),(974,1819512527466643500),(975,1842030525603495980),(976,14794766178158820032578),(978,3416373),(979,3449141),(980,12101681162682389569604),(981,3547445),(982,4058720597062372016160),(984,11806208974137992675345),(987,3547447),(988,14942340130748496445506),(989,1860038329325281306),(990,10920940892388331790341),(991,138550612820022),(997,3547457),(998,3187015),(1000,3252551),(1001,3318087),(1002,1026900988382969956),(1005,34155954825245762470944776),(1006,8080520668986331078804),(1007,3514697),(1009,1878052727834763290),(1010,900800198816596040),(1011,14610298737421724516418),(1012,954843394345042004),(1013,864771401797632064),(1014,1134987379439861884),(1015,1080944183911415920),(1016,963850593599782998),(1018,9335097462319832473764),(1019,4169428083101185531945),(1021,3449175),(1025,819735405523927094),(1026,1035908187637710950),(1027,1008886589873487968),(1029,810728206269186100),(1034,194070111068215),(1035,657604719426961424),(1037,1337626270846468134),(1038,3449191),(1039,3481959),(1040,75264155684704446714396840),(1045,307042076661112988414421516332),(1048,12064675088394053337134),(1049,9445872508950864896200),(1054,3481969),(1055,4169450589554852831249),(1058,26296534901074886576562205),(1060,3449209),(1061,1139516821281816738),(1065,1085494518890438791),(1066,959377232421355654),(1067,1134992872366907445),(1068,14430150852),(1069,1026930674324283433),(1077,1117012568181407864),(1082,210014103412791),(1083,1085493419378811013),(1090,119989097627488584571437060),(1095,197369921331294),(1101,1116993323036344440),(1111,138554573168781),(1117,7305658338148367868039),(1118,711649014467035166),(1125,123705862897680),(1129,1121518367436087446),(1131,99515802632276),(1133,9224493560170953719986),(1135,1612350795918270505),(1137,1031448024156020871),(1138,1396163717603188767),(1139,72543888064555955904127017),(1141,959366237304963204),(1143,495449289687171103),(1145,14094443002827449352254),(1147,9335174030110768922792),(1149,1035953266741813289),(1151,8486529173794392449040),(1152,11363487112520941248532),(1153,77380587539278989488464020),(1155,1153060607123431581),(1157,7674633757517434577041),(1163,210560637919254),(1170,1720437186371239983),(1177,9445872513900076630220),(1185,11806425149670295044137),(1190,15200554001638814556189),(1191,9445872508401713062036),(1198,11806353092076256960529),(1203,72845344589573134576918664),(1211,210013029621815),(1216,4464580475937247166496),(1218,959359089606967336),(1219,1062977070777917636),(1220,125358553636948),(1222,15302557817),(1224,8486403092793753395252),(1225,59847953106111429574983815),(1226,1080990366486618164),(1227,14094433995630274420798),(1228,8855464075059792781364),(1230,1080989268317249641),(1232,1116972980930379896),(1234,1080990362527146085),(1241,14610330271413866733609),(1250,9335137994714801275044),(1258,2150158273491089243907087965470759),(1265,475422778704764485921533329460),(1271,88517128732700),(1276,1157564208629153856),(1281,1441256896803119152),(1283,98967322140813),(1285,125908376854661),(1289,11806208974138932191261),(1290,1540287703718486089),(1291,5838921759),(1292,423386197419876374),(1293,6383316631413488566420),(1294,810733703222796349),(1295,108313439240333),(1296,3383639),(1297,66527433572414),(1298,3383607),(1299,210013230915615),(1300,170427993677865),(1301,210014305050686),(1302,16913301625),(1303,65892360838755939798630540),(1304,23019110462),(1305,16846069908),(1306,1153060608667197588),(1307,1396163717401862175),(1308,3383679),(1309,954846142989500446),(1310,8707908164913421000905),(1311,51682885484566),(1312,864777995712725047),(1313,4564012633351515192303627992744078),(1314,8053588008),(1315,176478999003198),(1316,8744567407048492089396),(1317,8744711522236567945300),(1318,1157564209166024768),(1319,1157562001754161216),(1320,140754468921580),(1321,4295393320),(1322,869299742987010207),(1323,14295908533),(1324,115460868603988),(1325,279805581928377254618262143007),(1326,279804976653788186213557207060),(1327,16710631464),(1328,29319919505397767626555414),(1329,436900847075967008),(1330,4169428084752600662048),(1331,99517077585960),(1332,8053489704),(1333,27716730942),(1334,21542715454),(1335,139103322226881),(1336,3416405),(1337,9335137996365948010692),(1338,1035937876733272169),(1339,8707894651363880632489),(1340,4295409704),(1341,3514721),(1342,2892097),(1343,1445708813008764960),(1344,138553498271829),(1345,1040449725517078678),(1346,1108009217821393055),(1347,1153060609002676412),(1348,117112082899145),(1349,29319919473864323226796064),(1350,999917328266420359),(1351,210013029670967),(1352,4169428067158266970160),(1353,508963386902896681),(1354,495431697299800096),(1355,2398346975798534316054),(1356,116561117970485),(1357,7010478906672380297358),(1358,85769960357916),(1359,81919253839900),(1360,117111747322004),(1361,8191070527389791600782),(1362,851216067392225312),(1363,1153054010859135136),(1364,756686656652083240),(1365,24764071998),(1366,9335083938325132976273),(1367,1116974629257904180),(1368,1153060609002873020),(1369,1153060608666992819),(1370,1080945831702069300),(1371,262470492037476332793191841836),(1372,7933005284632488460420),(1373,1139548159779283125),(1374,14430150804),(1375,188029843783767),(1376,1153060609606459549),(1377,1157561459784024129),(1378,29319919473864323361013792),(1379,716158662482231432),(1380,1720437186975481918),(1381,756693250768879644),(1382,3624304680),(1383,99517077045288),(1384,77380144848956864486310063),(1385,4169450606599027941417),(1386,9076766473647195152519),(1387,4058707070319363227680),(1388,423374103261872160),(1389,810736450055700532),(1390,954851638131720256),(1391,1108003719122149526),(1392,88521222914112),(1393,88512699531280),(1394,21542936680),(1395,36573843258872980180303901),(1396,1013396237888684168),(1397,1013428126947205270),(1398,3383655),(1399,77380587593335931865440464),(1400,1139532766213980314),(1401,1860047126223708230),(1402,9150634525732254580777),(1403,4169428067158266871840),(1404,227055460081686),(1405,436896997979717654),(1406,83021986971678),(1407,292766964819214368),(1408,125357747929141),(1409,11806353092076122857501),(1410,10957834394281592782856),(1411,1013428127551512736),(1412,905311496099233937),(1413,14295400595),(1414,125908377288837),(1415,123708951290016),(1416,136903425425460),(1417,16710549556),(1418,136903425425462),(1419,14295908503),(1420,170428664832038),(1421,176475978784806),(1422,14430150837),(1423,13614165527149926465544),(1424,3578961114515558940701),(1425,10957658747848140128288),(1426,1008928926440472731),(1427,554661822473859659052858130574),(1428,1153060607123661005),(1429,8560320698775009566884),(1430,188022998622278),(1431,3137879),(1432,1035941177416278159),(1433,1441205211434975263),(1434,207264250781766),(1435,3449161),(1436,257520848090832965900827885576),(1437,257520848090832965900962103304),(1438,4169428079253096161311),(1439,210560637919270),(1440,51681207705638),(1441,76171182117838041390874820),(1442,1139514621721690274),(1443,118211795779732),(1444,31435539689723368883929156),(1445,1139531116677685405),(1446,9335097462319832735945),(1447,210012559908895),(1448,23690199102),(1449,549703412597448901392638066830),(1450,1724931989905834064),(1451,72845455265533977341075592),(1452,8560226109437798129797),(1453,25637150814),(1454,16710803510),(1455,633901773527669405504108732564),(1456,51681409032230),(1457,9335160511064878760114),(1458,12987016787982039982112),(1459,1589806406750928928),(1460,29319919527907518889558048),(1461,210014305050718),(1462,100067437764742),(1463,1139509669825011797),(1464,6491004971315210977273829407555616),(1465,2695465),(1466,34156213156235533949059120),(1467,279803768023161519357078847496),(1468,12987016787982039646225),(1469,117658348167263),(1470,9076870067985174544455),(1471,8412616116498780954676),(1472,115456548303288441397321772),(1473,1992383480595245744132),(1474,99136086609449551411879944),(1475,6936818032816711508108),(1476,1044961022798503973),(1477,99136086640987943144570948),(1478,1080989261941514281),(1479,13023910283276955811888),(1480,75868507742891839291818125),(1481,9335137967774551179349),(1482,3481929),(1483,846764701413154949),(1484,391851654179504150),(1485,12986944724889839869981),(1486,56829324605287432133439569433671221335),(1487,3137895),(1488,391848905400434719),(1489,125356539822133),(1490,125356540854326),(1491,125357210992693),(1492,1121523316177813670),(1493,8560320698775009263749),(1494,138550679355445),(1495,6936696435076882399379),(1496,6936754982421794029713),(1497,125908376780933),(1498,138553766936629),(1499,53330676514847),(1500,963862685744357416),(1501,63475173286816934754680979),(1502,871608923411475771952847912968),(1503,7859137221553789517971),(1504,9076811512392852299974),(1505,1108009218089869510),(1506,4868332964281059952613237246247048),(1507,6936754985170774499476),(1508,138552693194805),(1509,7674566190327676371077),(1510,125358553333813),(1511,4868332964281059952614886513688712),(1512,31434358953969869062979592),(1513,34156213174255431560249392),(1514,1153054010859307215),(1515,4169432582853663203376),(1516,1612350795918647366),(1517,13577348635934797389872),(1518,4169432591650762768422),(1520,1153045213423935648),(1521,911158025127196106314228301833),(1522,4807505549463016331527576549130372),(1523,9445818456958974943392),(1524,1135024764445753439),(1525,7379562373944026071057),(1526,207264250781718),(1527,75564874335441879278280861),(1528,47833118335007),(1529,9076843046387409870919),(1530,626450254497965287935378170004),(1531,37887561961829607508515083702670434452),(1532,16913170553),(1533,9445872513900143747260),(1534,4990042279903893563866238705385620),(1535,1080990368634101844),(1536,1153060607526084765),(1537,9076843046387410083975),(1538,7010483411371250794591),(1539,117112082825397),(1540,12101573059248096878609),(1541,118211795779765),(1542,9445872500153832145056),(1543,1067447680156934276),(1544,41211057931422660685249863994376003623),(1545,136353669947512),(1546,1013430327111630998),(1547,99135754491495030840434705),(1548,1080989266169765993),(1549,31133049917342388060471318),(1550,1116979577060253751),(1551,626472621581158682318662246520),(1552,8560329696077853819015),(1553,11806353092076257116189),(1554,279805582186631672750512873504),(1555,1080943079768596521),(1556,6936718953624775065733),(1557,71335072983970160288530573),(1558,9298239956233342033961),(1559,8892371098750475092104),(1560,9076870068535266418886),(1561,8855301925678172479529),(1562,1153060606586691772),(1563,1080973869852729385),(1564,9297978755151536250903),(1565,1130533264211607716),(1566,9445872506202756776100),(1567,1085494517682479270),(1568,140754200363223),(1569,15302295673),(1570,7933032307332180639879),(1571,13208364209916567281737),(1572,7047444454062500708488),(1573,99136086640987943144554504),(1574,1080994217999302821),(1575,1026940575633997924),(1576,1153060609002479789),(1577,210013231210558),(1578,123314603042287727034376258),(1579,139104060145843),(1580,11806425149670160670752),(1581,136354744402004),(1582,5132011709816189466968577182711956),(1583,549711270910478344306795102350),(1584,968373436358566035),(1585,136354743648341),(1586,16644866260),(1587,1585320401255530525),(1588,981897982156111924),(1589,9445872479810786525346),(1590,62871780364728738858016908),(1591,108313439338637),(1592,125356540370998),(1593,125357211459648),(1594,25637412926),(1595,13208337187766832390185),(1596,1720435537305067551),(1597,1441187618913443888),(1598,125358687854678),(1599,117112082702493),(1600,9150589481488032718968),(1601,981897982156210240),(1602,210014304976975),(1603,1396146123806261255),(1604,6383334645262242160775),(1605,626467786025566774630070681732),(1606,564565040962561218607280554141),(1607,968387732626989206),(1608,136354743689336),(1609,74961333834901890245099640),(1610,11363433064927097757716),(1611,99135754523020228232028167),(1612,980480551227314684194674253890),(1613,9482446177196128600118),(1614,1157493281471881280),(1615,9445872479811256221844),(1616,25636462686),(1617,210013029670971),(1618,1071983720276877513),(1619,1720568578212225056),(1620,108312969494662),(1621,1932097572630167583),(1622,14430150789),(1623,1040449725718405270),(1624,4464580475937112850464),(1625,118207567093831),(1626,108202919607636518030991401),(1627,72845418376549429549342860),(1628,65894390187793823386845316),(1629,14905446628855839596585),(1630,981902380337037398),(1631,257511175503540295367743766536),(1632,8892402627796626940069),(1633,423374103261970464),(1634,63472786966907651102848931733105393708),(1635,227055459901495),(1636,139104060145851),(1637,292766964819296278),(1638,3579060199205053530143),(1639,31133566412661804285370376),(1640,77380144655278989489987729),(1641,25637544030),(1642,9150670547930928717944),(1643,188022327271455),(1644,9445872508951535780027),(1645,8412697195593711812805),(1646,170428664832022),(1647,227053513662486),(1648,2941239),(1649,14942340134597927993410),(1650,238048428613670),(1651,27716862014),(1652,12987070831177568362525),(1653,9076838533990616055943),(1654,9076766473647598149791),(1655,8560226109437932347527),(1656,609136625549358428175966994566),(1657,594281344819665938696702656648),(1658,1044949476249747589),(1659,70126110207823587592184006),(1660,8523395679379461947524),(1661,125359358943328),(1662,176477455261727),(1663,959382182505652371),(1664,810742502202318997),(1665,4169432591648816554025),(1666,7564011834922329342097),(1667,72845455265533977341075596),(1668,68916557090809215412502669),(1669,31434358953966020570939400),(1670,131957436063918),(1671,1067478469435760772),(1672,12101960372664677203976),(1673,12102005474083973177412),(1674,905311496099233927),(1675,7674638256168252850309),(1676,9150566960191495512184),(1677,3088737),(1678,7859218293494646087828),(1679,12986944728737324990481),(1680,515044718053547161499015979150),(1681,9445746397715132653728),(1682,9445849945866106568776),(1683,1035945575395221638),(1684,1139548160853377249),(1685,1153060609606951141),(1686,1540287703517159497),(1687,1108007568553951415),(1688,1697910392141512736),(1689,8855337967673156640840),(1690,7785431311700773118084),(1691,609136020496080754009288392838),(1692,4464580496828169379881),(1693,279805582297433744278649307167),(1694,279807698175895011507852148768),(1695,1540282755446136863),(1696,138553498476640),(1697,1139548160047677613),(1698,98967321780264),(1699,8892375604550803300525),(1700,8855193826645483528232),(1701,12986944724889504325663),(1702,1085497268072390820),(1703,125908511531209),(1704,1121526065091354820),(1705,1108003720128938134),(1706,7859128219301800099880),(1707,508963939410231334),(1708,1121527164602982497),(1709,125908377288905),(1710,227054990180374),(1711,188573828309086),(1712,24092983358),(1713,1080973868241920017),(1714,70126147164355531113824388),(1715,70126147096801536703266948),(1716,67),(1717,72846488539946319787458735),(1718,9445872508951535845545),(1719,14295908485),(1720,125908377215123),(1721,13577871053491303743536),(1722,1121518367436087431),(1723,911200342696349283335164002352),(1724,31133418915278655752429609),(1725,1085497268072390852),(1726,1031442526463664276),(1727,1139543212245655740),(1728,9445872513894774448283),(1729,89464348029149190027550728),(1730,1544788004341030967),(1731,1044949476249731241),(1732,1121531563320606945),(1733,1008928925903593630),(1734,140752589668501),(1735,140752589668511),(1736,1139547610023706783),(1737,1396163717401862163),(1738,1135039063399170237),(1739,981901280825409620),(1740,1153054010859307209),(1741,117111478526085),(1742,8302039255747332260001),(1743,11806353092075787296797),(1744,140752589545632),(1745,125908377215124),(1746,89464975227449398050234376),(1747,131957436039345),(1748,188022998622275),(1749,720662262109577349),(1750,539803820480350808250998997125),(1752,76471790025011701868167220),(1753,238048629940246),(1754,9445872513896787853474),(1755,125908377215157),(1756,1040449725517054102),(1757,626468995062080380993931813032),(1758,1121528813937500375),(1759,215421516141055859897210675204),(1760,1031441426750709908),(1761,584377824689863841435209760933),(1762,71335183677961894706446504),(1763,1108003719927685270),(1764,1108003719927611527),(1765,210014103625815),(1766,68010268423848631332905102),(1767,905310946343420049),(1768,1013429776953188487),(1769,140754200355045),(1770,140754200355017),(1771,9335115446478148223133),(1772,2398355985748178763798),(1773,12986944728738600329247),(1774,11806208975237504303121),(1775,9187518998432538239112),(1776,118211795853513),(1777,140754200436967),(1778,206716307120201),(1779,1139534415481462938),(1780,1720437186975244343),(1781,1108007568553951367),(1782,59243416400319521383055493),(1783,999917328669073543),(1784,75264192600716641195188359),(1785,9335137996365948010660),(1786,1013429776952729733),(1787,71939646596761015184359593),(1788,8707908163813707849909),(1789,77380587629359779806863508),(1790,9445872513350320693396),(1791,9335137999112780685444),(1792,1080990362527146057),(1793,9445872513900076433581),(1794,123157449801782),(1795,14295908509),(1796,14430150813),(1797,9150449851756031582343),(1798,140754468626620),(1799,1040457421494231173),(1800,120410818699412),(1801,27649843304),(1802,124808865546388),(1803,716158662347915399),(1804,111225344864159680946511889),(1805,122060220711095),(1806,188022998622230),(1807,3210026236890128318495),(1808,1153060607123488916),(1809,235851553103894),(1810,900800199554834504),(1811,423386197889835039),(1812,1337629569448730662),(1813,138003005079700),(1814,210014103412795),(1815,40878608940755437874414784485063458950),(1816,227054990139423),(1817,1044945627622998087),(1818,11806208975238779363357),(1819,8892375589155626950792),(1820,12986944727638283395101),(1821,6124994650490130194503),(1822,210014103674967),(1823,96723400747701284586897456),(1824,12987016787982039621649),(1825,4058752127205888016406),(1826,9335097462319832539309),(1827,1157557060663509113),(1828,20871757886),(1829,210021687107687),(1830,436896996973273126),(1831,13577880060690827116624),(1832,1139547610426384585),(1833,1585320401457225760),(1834,1441187618913255455),(1835,20605184100368234344513846969725632540),(1836,1585381974309847072),(1837,188026622558295),(1838,1139547611097530583),(1839,9298059812248247607377),(1840,5192923329040936136274417992335401),(1841,279807698175895012606894129200),(1842,111225344864159682557190192),(1843,1720435537305329726),(1844,1008926177124515936),(1845,153825243944825769812522872142641324171270),(1846,1000352269719158943043713048608),(1847,140754468831411),(1848,140752589553857),(1849,111225344855152482161532969),(1850,116010960257179),(1851,12987016787982039916561),(1852,549710364806472495737670254724),(1853,1540282755446333513),(1854,188022327468105),(1855,864795044384989340),(1856,8560329705974398263431),(1857,1153058410315161801),(1858,14295834757),(1859,981897982156128310),(1860,111225344837137533896237097),(1861,1135026966690889852),(1862,123709957939345),(1863,17613609726801645310645872814238875652),(1864,9076870068535266394247),(1865,14610330274165867102252),(1866,1076477972109123735),(1867,262474119257666047147497807878),(1868,9298172442926567202940),(1869,1396172513494884393),(1870,227056735281214),(1871,227056735281246),(1872,16711589942),(1873,544997684298965086),(1874,28253823080),(1875,99135754595085519656919108),(1876,262474118076930293647676858374),(1877,1035947774888738918),(1878,71335183677961894102401192),(1879,981897982156013608),(1880,1540282755446136851),(1881,89464347903039054343880721),(1882,14905446628856040955950),(1883,15089914069593136472110),(1884,549705528586604144961552375943),(1885,1860043277261791305),(1886,1819512527936544812),(1887,1044949476249747601),(1888,24093073512),(1889,6198808639032118452264),(1890,1396172513696210985),(1891,1697913688730034217),(1892,1540278906215915527),(1893,52896740328292604724740232),(1894,53199193144132843315757192),(1895,1085469776657326242),(1896,626450254129021398712042291345),(1897,68010268464384321278771216),(1898,92362601037864),(1899,4868352778877511753253117848780935),(1900,4624944017903710302767875378044969),(1901,981897982155915292),(1902,8302039248048468779060),(1903,9335137992517187395744),(1904,5192893603971370791764669741924511),(1905,609139043437913678974176051366),(1906,1139548161390158012),(1907,9335097462319832473769),(1908,1116980128896811128),(1909,5192905997880718380563311133212847),(1910,8191142590481790394518),(1911,9150598490336890331256),(1912,1153054010858799249),(1913,9150598493085333971064),(1914,9335137992516180377759),(1915,436896996973273110),(1917,1139548160853319905),(1918,1139536611148849264),(1919,9445872502350774812829),(1920,67101913924231918769062030),(1921,9150296695277598810167),(1922,87421308928054),(1923,77380587633869427754934486),(1924,3023169),(1925,9076843046387410321519),(1926,115461492616243473594761278),(1927,138550679609398),(1928,6641544021898312056884),(1929,125356405858356),(1930,9334903780586948034588),(1931,74962182511230070920511590),(1932,11806425149670294937632),(1933,1384533),(1934,1085493418036633764),(1935,1044962114592628775),(1936,74959267587872811111186552),(1937,495453140528119846),(1938,74962293160180313788874872),(1939,8523220018653901873302),(1940,1153054010859167904),(1941,8080394567646874599564),(1942,11806425149670294814737),(1943,4169401061503622692881),(1944,837766848812695697),(1945,1157561458710020209),(1946,9150661540731674001528),(1947,12102005421855090458692),(1948,1080990361453142057),(1949,864778549764063296),(1950,14093821435703147896863),(1951,75264487748623468070289505),(1952,136904633532470),(1953,3210062261837581434887),(1954,1153058410315178185),(1955,963883583378350223),(1956,591805161882311353947127013526),(1957,28319370992773085644559865005227258489690900668471),(1958,99135754568056224505733137),(1959,9187527987483609169974),(1960,9187527997933532913716),(1962,136902083084340),(1963,16710631476),(1964,696384),(1965,261360786008815655985687623694267218993184),(1966,126455917625429),(1967,851279296895164548),(1969,9150287688079015387221),(1970,68010121075103512023670824),(1971,9150296695277598728215),(1972,9150666049822886010953),(1973,8560320698774204096645),(1974,74357498236005667501695111),(1975,1139500324043431977),(1976,8855247895680609230900),(1977,8855473075661977755750),(1978,237502095745118),(1980,74357793388417197140197542),(1981,981897982156275784),(1982,8855473108647326589028),(1983,42540427911505465924779328036943560866),(1984,633901773564567400001813487778),(1985,9445872508948784201890),(1986,136352327442496),(1987,9445872508947844579485),(1989,76473745681695617137934504),(1990,71335183677961894102442152),(1991,139104060399804),(1992,31133418915280305019871273),(1993,68627683403847411230081392020648607799),(1994,16711606324),(1995,4543705440765166829207185300815913),(1996,824246703410544776),(1997,136905304703030),(1998,512560070679870683213390626860),(1999,633901773380113489854272471208),(2000,9445872513900076630225),(2001,1044961022799061125),(2002,75264081699513687138377782),(2003,140752589553821),(2004,75264155477481682270593076),(2005,111229919670200760267186217),(2006,42041541452770861791971978035911262340),(2007,42041541452770861791971978035911262343),(2008,42041541452770861791971978035911262355),(2009,8707894651363545030829),(2010,9334863241596990316629),(2011,1139547610023592095),(2012,210562986991686),(2013,1139547602976170069),(2014,1130507972356915350),(2015,77380587588826834210087126),(2016,139104060465340),(2017,1139476682261569590),(2018,1044949476249747591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693902,get4 s2693902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30d435d86911689 0x17040fe840309ca 0x1cbc30d85b51a9a 0x33842ea45218cce) (w 0x1c9e10583030b7b 0x24a44fe840f0c02 0x1bac4f9832b0a42 0x2dbc4848507141a)) (q (w 0x26dc7ac8fc3072a 0x1ffe13a8fbb01da 0x1d4411e833d047d 0xfa41eb84370fc6) (w 0x22ec4d0423f8a12 0x5ec0c0814700ee 0x59444488ab01d2 0x102c11f850b1812))) (q (q (w 0xf0c1de851d069a 0x1e4c53887fb166e 0x217c10282070f96 0x3ec080886510ba) (w 0x8245478b41037a 0x2dbc4cf8a05147e 0x285c4678275072a 0x3d6415d8bd71f86)) (q (w 0x3b44db87ff0c26 0x59417442099f76 0x8fe28583c3077a 0x2894538883d0f82) (w 0x110a174c7af0f66 0xfa6309843d1cd6 0x1f2c5388841047d 0xfa43f087d90fbe)))) (q (q (q (w 0x404084851b07ae 0x51211fc2bb0c26 0x2e43b9815d067a 0xf5c1e183bd0f42) (w 0x289417487c107ca 0x8fc1828f430f6a 0xaec5eb82090aee 0x267c502870d0c26)) (q (w 0x285c13a8597072a 0x26dc7e18f590ffe 0x24a205ccfbb01da 0x2e67dd80b91e36) (w 0x1f1a076c1510695 0x1c92104c0a10ec6 0x8845d4423f97e6 0x82c5bb42758846))) (q (q (w 0x5860b083c285d3 0x8d219ec75918c5 0x1afc1028b2d0552 0x123c7a48c3f082e) (w 0x2d34412886b0f9a 0x16e42e585b50c2e 0x18bc21a86670d3a 0x2cfc392423599aa)) (q (w 0x27f41058d790b9a 0x28fc08480fb046a 0x233c0d8856f072a 0x3d641d88961142e) (w 0x2d0211ac6671f1e 0x2d344358c3f040a 0x3d641ca856f0b6a 0xd2e3338f8f0c5e))))) (q (q (q (q (w 0xd2c4fe820b1a15 0x35c00e8019046a 0xbbc05c815b0706 0x15bc1ca8a3f0212) (w 0x767ac831912c2 0x1f2c1a88cbb02c1 0x155c3a8881916d2 0x15bc06a8b9b0352)) (q (w 0x100c244818081ab 0x27f430d85b50b82 0x199c00e89b71f22 0x6c41c180cd0a0e) (w 0x5c50b88cf1156 0x267c05a80d501ae 0x2e408482ef140a 0x15bc4b08395147e))) (q (q (w 0x3c8200ecf590632 0xa4c5938191009e 0x2bc03c82dd052a 0x21ac04984d70152) (w 0x8d60d8806d155a 0x184c2238b730f79 0x222411a89b70992 0x1d0c15d8f2f1802)) (q (w 0x7c00c801d141a 0x35445580d7002e 0x2d408488cf067a 0xe5451f8a1701f6) (w 0x3ed4177831912c2 0x279c2b78f590762 0x1d64502899f1252 0x2fda00ec0b90a32)))) (q (q (q (w 0x1c7464f870b04fa 0xf5c1f4401f9802 0x35e0db85ae81ab 0x1fda11ac20b1835) (w 0x1a1c56b434b872a 0xe0c00f8ac087d3 0x6045c8871a803f 0x7c39783830cf6)) (q (w 0x10de7808b52803f 0x16cc2d684e51de5 0x3bcc2d7448f837a 0x339440041b7836e) (w 0x82c2de8b188a13 0x103c18c89610a17 0x2e4c29089fd0c02 0xcf449489090a0e))) (q (q (w 0x165c6928f59086a 0x21aa290c759003a 0x19cc04381b709b6 0x327c38e818103fa) (w 0x3bfc1c18c0104a2 0x146c06a41b79212 0x3b2418287230aee 0x28945108a39166e)) (q (w 0xe540b087c10f8a 0x34406ac31912c2 0x3ed45eb81b71156 0x148450682bb0c26) (w 0x3340de8d251eb2 0x281400e85970172 0xcf43ac8929133e 0x148618c8960836f)))))) (q (q (q (q (q (w 0x6dc2dec8cf142e 0x1e2a0dbcfb50eb2 0x28fc6df87bd14d6 0x19d403f45cd8c26) (w 0x185e41e87b280ff 0x133432b83051ce6 0xac6df88890b8e 0x267c00b81fd00ee)) (q (w 0x1d8e309815b05de 0xf5c00c8b050f79 0xf5e05a8dbf0a36 0x16ac0528485010d) (w 0x1fc3b18ee9027a 0x60419e85070b6a 0x159c06683830392 0x233c60f89b70b9a))) (q (q (w 0xc644b08395142e 0xaec7da82ef02b6 0x1cbc506873312f6 0x6dc05c899f1252) (w 0x8d203fc759003a 0x1fc4fe841307ae 0x184c5eb85cd0aee 0xe544678c1f136e)) (q (w 0x56c18c8961142e 0xaec4cf8a050172 0x2834494873312f6 0x1d6400e81b70e5e) (w 0x89203fcfb505de 0x106c25a85930132 0x26c00984d31e92 0x3bcc6e78d151342)))) (q (q (q (w 0x187c7b58b4d1dd2 0x26618c81bd0b6a 0x28e404c8a2b13f9 0x25841ca81610f82) (w 0x25ec15d80cd0632 0x2f5c06a40999252 0x281404c89b70c26 0x25ec15d833d133e)) (q (w 0x1cbc50689290e66 0x3447da801d036e 0x2e43ac807f1156 0x767da87590b7a) (w 0x7203fc7291bc5 0xe54392401d9e36 0x26e42d89188133 0x23ec49085f11245))) (q (q (w 0x247c2ff89de814b 0x17dc2ff89268173 0x247c30889e481a3 0x26c304892081ab) (w 0x3524699409b90b6 0x3dbc46a4161986e 0x182430a8920836f 0x1d7478f8724846b)) (q (w 0x28842b78b2d067b 0x100a1ebc8471472 0x373a209c4490902 0x6040438e8d031a) (w 0x6f4074838302f6 0x146e2c085ac831b 0xf5a00ec6e10039 0x370c6a645bd872a))))) (q (q (q (q (w 0x8fc28e45cd8b6a 0xf7211fc3990afa 0x17c449f47598846 0xe2c3924763927a) (w 0x164c36b867f0626 0x147c20580fb0bce 0x1be45108a39165a 0xe43b647af8ade)) (q (w 0x15bc2de8b2d0a3e 0x31aa3b6c8471442 0x17c44d747cd968a 0x17f44f545f18c12) (w 0x3df22f8c5f1135a 0x1b3c38c4609934a 0x25142fb893e8fc3 0x1ffe08a8f108fc7))) (q (q (w 0x26ba412c0711369 0x27ca42ec9b50bee 0x26964a388fb8dda 0x24f251fcb011269) (w 0x2e02538c90f0c1a 0x1bb44a34ac19472 0x3af41f4879c9603 0x2c1627e8bba87d3)) (q (w 0x2482235c7d308d5 0x1bb44f847d38dda 0x27cc72889dc967f 0x2dbe395870696d3) (w 0x34725b9c6ed1259 0x1704645827d005a 0x2e4e1fa8b919656 0x2e4a5cdc02d0a2d)))) (q (q (q (w 0x16aa5ddc5b50c3e 0x2e3c2d14bdf89b6 0x2fce0718b0a971f 0x24ba02ec05d1325) (w 0x306e4b88bf78dda 0x2cac645802d1851 0x307e2da861f07ea 0x2e6e2008b9b1755)) (q (w 0x9de1e982c504ed 0x24d2635c6e31259 0x310c6d8893707ea 0x24ba64fc6df0dc6) (w 0xb1c1e94ce58dc6 0x1bfc3088c9e87a7 0x347637189369a17 0x342a692cb3f1289))) (q (q (w 0xfb2685c6ff0c2a 0x108c02e4d3388ee 0x1b8c4a2405d8446 0xefc15883c29a93) (w 0x3d40c042b19d7a 0x24c0cb4daf80ee 0x16d430f8b2a9b7f 0x39ae25180ae9b87)) (q (w 0x171a764c093032e 0x24ea77cc67307f6 0xa5412f4f018dc6 0x3c4626186a2852b) (w 0x2eaa78dc2b71d79 0x1e720fcc5b503f2 0xf1278fc35106ba 0x14fa78dc3bf1e36))))))) (q (q (q (q (q (q (w 0x196c788453f8aee 0x1e7232dcdcb08ba 0x3ad21a9c35306c2 0x11ac1588f1b049a) (w 0x16042a5424d8ade 0x16e02d89928563 0xd861a683b91aed 0x2df633f8b7d0a39)) (q (w 0x365a071c0e3175d 0x3b8c5d44baf89b6 0x27cc310824a9aef 0x246275ac6ed03c2) (w 0x31a2771c6f11e8a 0x148a788cda11652 0xee08483070076 0x1012790c4230b25))) (q (q (w 0x120425084f51bea 0x3d1634a85ea9e87 0x3c3636386cf1e19 0x2e727a9c6e313cd) (w 0x2d6c36786d319a6 0xc4a5adca211472 0x1b8c4554b9d8db2 0x3c00983da9eb3)) (q (w 0x3d8620083fb08e2 0x336c00983df0a29 0x336e238800f0012 0x3bfa7b7c6e31391) (w 0x1bb44524f77843e 0xf661ec851c9efb 0x3e2605087651031 0x34c66f284c91a61)))) (q (q (q (w 0x39627dac21f16b5 0x337c4234fbb901a 0x7a40f181d49f87 0x24d46d18c4283ab) (w 0x374c4a74fc79bca 0x181c4d64fc98e56 0x2dc25c6cb8d136a 0x9744064b71869a)) (q (w 0x3f2603f8fc89f97 0xaec1ae835107d1 0xd344c043e99e36 0x3f3e27d8f609f9b) (w 0x75617f803d03a9 0x3627e8c40b11e5 0x3666b487450ed6 0x1ab435586611d25))) (q (q (w 0x19863f389b30986 0x362082c1050e95 0x6cc76840198032 0x168c6338c9881b3) (w 0xdc5bb476b9ca6 0xde20880530a46 0x3e4a4d9cb830a3d 0x2dde1ca856f144a)) (q (w 0x2a2a4a6c395129a 0x290a545c4c90576 0x16d42024a438116 0xc3427d86db0a1e) (w 0x65c2738eef0a92 0x22c37c85ab1b9a 0xe9c5ce45499342 0x2a4244807d0a1e))))) (q (q (q (q (w 0x1642a48ef309ce 0x69446788890116 0x3ac37c819b033a 0x2684111889b1212) (w 0x13d203ec0ef01be 0x6f404b85ab0a92 0x3ac2b3857d119e 0x3bc06f89a11136)) (q (w 0x15245be871e8a93 0x16d417881e11df2 0x27cc5108a390f4a 0xf1452e87c10f86) (w 0x24a411182bb00fa 0x10d437c86e31342 0x37c0778359063e 0x1b8c506407d819a))) (q (q (w 0x3ac7ac807d0a93 0x233c02e888880fb 0x2da452e819d034a 0x268449489b71776) (w 0xc7c3718a0d1136 0x3d4c03e8f5906b2 0x33406f80ef01d6 0x2f2c25885aa80bb)) (q (w 0xac2008df519b6 0x144427d851707fa 0x3d8425785aa80fb 0x111c32485eb096e) (w 0x4f40288c030086 0x10d437c811b0446 0x28ba5b4c51707c6 0x28be01580271f32)))) (q (q (q (w 0x133433f884103b9 0x2da444485eb0fbe 0x88c30980590086 0x226c4d08929027a) (w 0xc7c36a86f90dc6 0x13ec7ac81c9145e 0x152428b851109fa 0xaec15f886c945f)) (q (w 0x2da40e8888896fb 0xef43e28b371812 0x268411183130716 0x145c1f186f91136) (w 0x283449482bb0c26 0x2f2c20088fa9797 0x28bc1ac831f0dc6 0x1b6436a84fd09f6))) (q (q (w 0x3ef2517c5110a2e 0x2d7c38c8eff0752 0x52c257858c96bf 0x2c9c54d81970bd6) (w 0xe141b983a7053a 0x2d7e37c8c5d16be 0x28be02e8a2f1ea5 0x3c027c4b3009d)) (q (w 0x18408d82230bd6 0x26dc42a842307de 0x1b5427d86e31212 0x17437c85110a2e) (w 0x10a47b0405d945e 0x1c2478688f30c92 0x1c6c2da8d0e8237 0xc4c1c5811b0db6)))))) (q (q (q (q (q (w 0x17aa08dc2230df2 0x25ea027c429009e 0x17602e86e30636 0x159c537857d1171) (w 0x28be15e8eb291e7 0x1be408d8a030625 0x67456c411b8446 0x21ba501c57d0732)) (q (w 0x46c604830d1486 0x1f2c21a850f07c6 0x1f7c4238a3910a2 0xaec4a38de5109e) (w 0x19e471f411b928a 0x13c634838b074e 0x1b6436a84fb0626 0x280c45a811b0da2))) (q (q (w 0xc7c09c81370576 0x236437c82ff159a 0x88c00e8a9f01d6 0x1f2c06f80ef1016) (w 0x251c4a28de510a2 0xc7c5dd8c428237 0x46e4a3811b126a 0x4f4604823f1195)) (q (w 0x24d4566831f0c92 0x202c42a8401004e 0x251446c86f905fe 0xf8c28884fd0daa) (w 0x2da449a423f8a2e 0xaec1e1819b1a2a 0x2b3418f838b0c22 0x1f7c11f82230626)))) (q (q (q (w 0x213c3e58a211472 0x1b5427d8851108e 0x46c2888fc70db2 0x25144a386f905fe) (w 0x46c18d892e8237 0x2fb208dc05d1276 0x3bc45a8fc70afa 0x46c07d8111022e)) (q (w 0x17602e8947128a 0x10f427a840b00b5 0x25c2d584b70902 0x2a208dc3e3086a) (w 0x18ac76b423f8116 0xbc41548eb4861b 0x19e63e587ab077a 0x92c27a82c11d71))) (q (q (w 0x3be404b85ab0b26 0x159c33f85b50c42 0x1bb4547872113e6 0x21941d882f103c2) (w 0x258410e83950cf2 0x1c2427d82b09197 0x2bc19f8eef027e 0x1e1444487690116)) (q (w 0x84c15482bf056e 0x1f0c58c83bd0512 0x1e8c3d287a7144a 0x281411585cb1196) (w 0x25841ca8035141a 0x200466b88cf061a 0x8741ca83590cf2 0x1b8c4d08961153a))))) (q (q (q (q (w 0x3bc0758139026e 0xce411580cd01be 0xe644c040358762 0x2a7415f88448513) (w 0x6f40e48889119e 0x19c0a742b183a2 0x28344b082b1027a 0xd428884fd0dc6)) (q (w 0xec402e83390456 0x53e04680a6806b 0x233c158c3a11c4d 0x16cc59485671de6) (w 0x25840e9873314de 0xd402e86e312f6 0x253c6d08f60806b 0x4f401387eb0e66))) (q (q (w 0x144427d84fd0a2e 0x28d43998338867f 0x18460186490b76 0x145c09e833f00be) (w 0xcfe28886d50d96 0x46c1a28e750a1d 0x46e0458dcd032e 0x102c08d85670a39)) (q (w 0x694796411b80b6 0x28843ef811b10de 0x2144423884f0f96 0xc3449a8de50c1e) (w 0x4e419c821d128a 0x37c077880b01d6 0x2fc445a83950762 0x7454f8947125a)))) (q (q (q (w 0x24b45f888b5037a 0x88402c8e3a8237 0x13d45188523011a 0x356c1d081071096) (w 0x13ec7df88b50e32 0x159c6348edd0e12 0x29bc2d98da11652 0x46c4978adb0e66)) (q (w 0x146406f80ef1016 0x17401a892d11b2 0xec4705880a811b 0x6f409e833f004e) (w 0x211c5108cd7116a 0x144428b8fc709fa 0x251c4a2892d011a 0x268201ac05d006a))) (q (q (w 0xd6454b408d8dc6 0x1b8c4b088ab119e 0x3bc075808d022a 0xf0a08dc0fb01be) (w 0xafc2668ccb06c2 0x222441e87c10c0a 0x1ecc51289b713e6 0x21541ca840100fa)) (q (w 0x28344b089a119ba 0x4b40de86e31212 0x1b4428b80fb0a32 0x46e08d851109fa) (w 0x233c3da857d1c45 0x454371896119ba 0xd407d805d0236 0x258450c88ce8237)))))))) (q (q (q (q (q (q (q (w 0x4b608a88f30dc6 0x3ec06f80ef011a 0x1ccc200894e843b 0x145c371897b1342) (w 0x874096851109fa 0xd407d805d0236 0x145c2008c428237 0x43c08a880b01de)) (q (w 0x2c5a096cbf1116a 0x36845948c6909f6 0x24bc56d87330b66 0x46c4a3892d025a) (w 0x321a01ac05d006a 0x3d4c49d405d8212 0x143a01ac0350237 0x11c4096c3df07b6))) (q (q (w 0x139400780090026 0x2a9c2d98da11066 0xd6470f421d8e5e 0x25ec46788ab0732) (w 0x6f40e9819b0dc6 0xc3601a821d0392 0x3b8219fcf2704bd 0x1c6438e870b0cde)) (q (w 0xc361868f52868b 0x24b415c831f121d 0x7444378bf11406 0x72444a81bd116a) (w 0x24ec10e8adb043a 0x143a01ac035061a 0x2ca4368830d880a 0x4dc30e85b31e0e)))) (q (q (q (w 0x2dbc3958e5101de 0xd8603f86f11f92 0x2ea402c80490279 0xa0433d8429010e) (w 0x122438d88071cd2 0x145c70886d10056 0x5ec0c08e0717e6 0xd341ac88a301d6)) (q (w 0x19e619a896f00fe 0x1bb44ee861d1e95 0x41c3e088c5144a 0x255c1ca8ccb077a) (w 0xaec28c86790646 0xcd44b78337123e 0x386233cc07f13ca 0x178c4d5867f0c26))) (q (q (w 0x27742da861d1726 0x8140dc887f0dda 0x20f451b8b19118a 0xf0c3e087c7144a) (w 0x66c1918957072a 0xcdc48f82bb0cf2 0xd8449d89e512de 0xd4378807f066a)) (q (w 0x3dbc49b40358a32 0x2f3233cc01d006a 0x26f433c872b1ba6 0x19e600e8035126e) (w 0x19d4369870b067d 0x223408b871d0e32 0x76c7bb433f9122 0x15bc19f871916b6))))) (q (q (q (q (w 0x18bc4c38dc0867f 0x143a33dc66707ea 0x128c360478589f6 0x6442a281568f4f) (w 0x37c1ed8095032e 0x2562878d6f0a22 0x6540c884b10b19 0x199c30d85cc82af)) (q (w 0x25473a81909197 0xa9c102830701f6 0x6d60da8344812b 0xd1644184cb135d) (w 0x3b240c88b25032d 0xc9c46c49878122 0x290e51288e49407 0x2a7633782730d81))) (q (q (w 0x1c546b78d0f0a1d 0x2c9631c8706962f 0x2c5a5adc6ed13d5 0x3d8258bc6c70d96) (w 0x2da66958d6d0e12 0x143a5ddc1d30439 0x33404e4bcb8da2 0x12bc360409d8a2a)) (q (w 0x14525f6c4d91dbe 0xeea643c5c71a02 0x66c46788890732 0xeee10e848f03a2) (w 0x21fa346c20b0d19 0xaa415c86c109ba 0x332e36f89209933 0x41c18482051821)))) (q (q (q (w 0x28942d484a90a42 0x21ac3e084d90d26 0xd3433683990776 0x233c36586d509f6) (w 0x123c52b8e21146a 0x24243e6892901e2 0x212c7c143bb98a2 0x3b3c568825e891f)) (q (w 0x199c367870b1dce 0x1b7c47c4ad18c62 0x28d43368cda9823 0x1442680c0f11066) (w 0x165427d8d15826e 0x35bc1864d6d837a 0x2b465688b68861b 0x53a6e6c6df13e1))) (q (q (w 0x36820a7c46d00b2 0x10a42f54e0b83a6 0x387e34a82211c23 0x16a242ece0110b9) (w 0x1b3c6fc4e0189a6 0x199c6958ab111ee 0xcd45fb4df98c5a 0x388e191894a97ef)) (q (w 0xc325fbc32f17ed 0xf3c2d94e278da2 0x38fe38c8fa11c77 0x143c5948e3b1869) (w 0x2eec71f86d1061a 0x1a3440f830a9c77 0x1bb448788b50416 0xc2c37689348617)))))) (q (q (q (q (q (w 0x38fe15c88448617 0x24fc4648883114e 0x7440e4830b1246 0xc2e03f821d037a) (w 0x231c4408e3f1149 0x6f40e881c912b2 0x2852440c21d0646 0x22044b84e758ace)) (q (w 0x2484197893d1c76 0x3e845948e269103 0x3ace3638b6e9d27 0x144275ac62d1a56) (w 0x16ec5e54dfb9bf6 0xf7a2ddc71d0e32 0x16ec7594ecf88e2 0x17ec4d745bb8e32))) (q (q (w 0x248a759cf39136a 0x3acc49389190bf2 0x3b7e62887cc9daf 0x34820dac37d0369) (w 0x3c7a770c2510592 0x31443e68e6d050e 0x394c25c85510f72 0x3bfe0d485a30b3e)) (q (w 0x1692736cf1f1cd9 0xf0a796c4c10ab6 0x39b41c88f398556 0x3d2e02c880a9cdb) (w 0x32c27a9c3271279 0x3b7c65d82871e3e 0x168c63384b90f72 0x28e453d8ca31ca6)))) (q (q (q (w 0x6a437f8847109e 0x15bc4528f5312e2 0x248449e8235120e 0x27b447c898f135a) (w 0x263e37186df13ba 0x144409e84fd1a69 0x43c1ed49ed9d0a 0x3a144f68517022a)) (q (w 0x25c43718f52821f 0x6c40874f538dbe 0x126441884169eb3 0xc0c59685cf051e) (w 0x38741ca81090e4a 0x3ac087428f8ade 0x12663de89b2882f 0x6a446384171149))) (q (q (w 0x173e47c819b0346 0x28945108a39051d 0x1bfc1178b408f7b 0xe5456c87bd108e) (w 0xc644ac48318ade 0x24842e788311eef 0x1b8c49e869d086a 0x263e7a9898f0dbe)) (q (w 0x33ea79cc3971e71 0xddc6a2498f931e 0x3e4e1938d449f07 0x264479b4f999226) (w 0x18bc1f186c1126a 0x23647cf8c8705a2 0x199c1bb837b1196 0x1c2c36886cf1562))))) (q (q (q (q (w 0x13747b042d19a56 0x3c416485150d82 0x21ca79bc1a710e6 0x1aec164862f17d6) (w 0x3cdc2d184b70d82 0x23844978edf08de 0x1c7c33f86e305a2 0x34ac55886d10e12)) (q (w 0x211c51c856f0cce 0x1bfc4278a7b0fbe 0x2b413f8d2085a3 0x2ac43678dba815b) (w 0x17b473086671a56 0xb464c78f9905a2 0x65a5f5cdc112d1 0x128c26e88691e0a))) (q (q (w 0xbec28a4869894e 0x396436042fb987a 0x32c442782a914f6 0x3bac53a4d218dfe) (w 0x6a43498d210bda 0xbec44983f51ec2 0x235448789071dbe 0x1b4436786c70cce)) (q (w 0x2ac41a68d2b0e12 0x22526ddc6e30ade 0x19fc69081a91c0e 0x1bfc4238a390e3e) (w 0x199c465893f0bfe 0x2ac41a68d2b0da2 0x36ee6dd86e30ade 0x6a4730c319112d)))) (q (q (q (w 0x1c7c547867f1a42 0x15bc37f88471472 0x3b7c3478eea9a43 0x34842f681b714ea) (w 0x241c17d83f51ec2 0x1b44384834d1b76 0x34ac55886c70d9e 0xb464c782d10cce)) (q (w 0xb4437e83270235 0x3486164825e8237 0xe2c4348d0710fd 0x31ec1de819b034a) (w 0x2d3c4628c99078a 0x214442387cb1472 0x26ac34986150dfe 0x31bc1fa84011ec2))) (q (q (w 0x31445a282fb1146 0x1c24371893b120e 0x263c3338d2b0da2 0x46c4b7891f11ea) (w 0x19ea08dc34d05a2 0x46c55842d181e2 0x73c13b411b931e 0x21cc63688b885f7)) (q (w 0x66c0d3819f096e 0x11424c7c59f0b3a 0x1ee255fc06d157e 0xf1478d86a11b96) (w 0x168c7298ca71b9a 0x213c53d88510f96 0x15bc6508a211b52 0x306437f88471472))))))) (q (q (q (q (q (q (w 0x224c4838d448d43 0x3982636c1a918a3 0x1ee264ccc43120e 0xfa672983e918ce) (w 0x11ac1b3878704cd 0x2cb428f8039049a 0x34c45b583e9049b 0x1c8c54783b31b9a)) (q (w 0x1a8479c85a3194e 0x21443c987cb0e1a 0x36a4665884f14f6 0x15bc6518ca11442) (w 0x306437f88471472 0x28e45478c9884cf 0x6a42b786ff108e 0x46c60c8f5304ce))) (q (q (w 0xece2378f1484cf 0x345c33981ff1879 0x2b604881bf015a 0x24b20dfcf831225) (w 0x11be158846b8636 0xb1423780ad1169 0x168c5bc84b710de 0x24d442783f514f6)) (q (w 0x3dc4698884b0dfe 0x15bc371894511b2 0x2b61bb837b06fa 0x21443db80910129) (w 0x211c51c856f19a6 0xe9418d892d0dfe 0x212c43788b5058a 0x23647b881a7033e)))) (q (q (q (w 0xdb41be86e30766 0x99c056819b06ee 0xfd455f40958236 0x11be4398969015b) (w 0x29ec2d18b79096e 0x34c4423884f1442 0x1a86308856f0dfe 0x17aa3c3c21f16bd)) (q (w 0x6c28a82050d96 0x16d402a844707c6 0x104433f89730e96 0x1f9c22e840b081e) (w 0x25a424d8b3504ca 0x16742ad85511b6e 0x1edc4ba89650b72 0x29ec3ef88510f26))) (q (q (w 0x3c4426883d109e 0x211c510856f1d62 0x25a472d8dce92cb 0x13244b28780957f) (w 0x21cc45c80f1157e 0xecc49781a7033e 0x1bfc4238a210dc6 0x1a84308856f0e1a)) (q (w 0x46c0df809512f2 0xc9c4a2409584ce 0xece08d81bf8dc6 0x356c47482fb10f1) (w 0x1c8c1c587190da2 0x213c51c8a7b16f2 0x184469886ff108e 0x15bc1338f930766))))) (q (q (q (q (w 0x2f2c38c42fb812a 0x1c8c15487768767 0x132438e86570d5a 0xfd41d946a18ade) (w 0x24d255fc9510eef 0x20f435083270eee 0x1bfc423884d1472 0x66c3718a530c22)) (q (w 0x1dde70f800e8d43 0x99c08d86a1037d 0x259217dc2fb012a 0x3c444c8beb0992) (w 0x252c371892f120e 0x2dac12f89731f6a 0x1c6433a86d10e16 0x23842b7870d0e3a))) (q (q (w 0x184437f88471472 0x25417d891312f2 0x390a04ac2670236 0x329c3dc42fb8416) (w 0x28e453d8e5318ce 0xacc75e8847109e 0x15bc65889810dfe 0x16d417a88e68d43)) (q (w 0x22a435080d11ee6 0xd343718945120e 0x1a864938a011336 0x6a445489071a91) (w 0x254133811b0d42 0x246425b80ac8d43 0x32c2056cd310b46 0x243a473c2bb0c22)))) (q (q (q (w 0x34c448c86e31b6e 0x99c1a688e70ade 0x248a4b2c6a1012a 0x1e1c4ca499b861e) (w 0x45c08789351cca 0x22544968a9f06e6 0x146437188b511b2 0x31ec426883d003a)) (q (w 0x184437f88510f96 0x68c0d48c510576 0x46c1a689650336 0x229a3c3c0950d42) (w 0xb8408b8f271d3e 0x22444468897168a 0x15bc4238787120e 0x1bfc42887cb18f6))) (q (q (w 0x6a462882bb0c22 0x1a841a689650346 0xc646a442e1812a 0x28e454786a192be) (w 0x46c2b786ff108e 0x20c43504787812a 0x22a44838c1e9123 0x3dcc448819b0352)) (q (w 0x1e1c06881610c2a 0x254133811b124e 0x2884056478785c2 0x29ec73b886d108e) (w 0x31b42b786ff109e 0x355470f8eae815b 0x240c3e686c70e12 0x243c2da88d50e32)))))) (q (q (q (q (q (w 0x370c13e8b4d0dc6 0x3dcc1fa85b50b82 0x2b42f680d102c2 0xfa45ed824c815b) (w 0x168c1ca84bd0d3e 0x239c79c8d3115b2 0x1e4c3e582bb0e1a 0x20f44278a7b10a2)) (q (w 0x328c5108da9109a 0x1bfc4238a391942 0x26ba126c56f0c22 0x229c47e88c9082e) (w 0x13240cd8abf067e 0x195c3408e73151e 0x211c51c871d0bbe 0x1f2c599884d107a))) (q (q (w 0x184437f82bb10a2 0x2b412681a90ade 0x99c04a82e10f0e 0xddc78040958236) (w 0x25478040ad812a 0x2b9463d8e04849b 0xaec1a680d5049a 0x46c4f280ad12de)) (q (w 0x33ea056c095123e 0x20f45ed424d812a 0x387c37f89df109a 0x3e43e68e69100e) (w 0x19cc363870901ca 0x1f8448186570cea 0x39647a871d0e32 0x24ea07cc68105f5)))) (q (q (q (w 0x99e371896f064e 0x39449d42e1812a 0xaec05680d50dc6 0x247c08d89e505c2) (w 0xe3204ac24d012a 0x2b61e283bf056e 0x16400784dd015d 0x38c0a583e100f6)) (q (w 0x3ac0bd8b970302 0x147c07f810481ab 0x3234684818081cb 0x4160f6856481ff) (w 0xbc20f6ce5b13d9 0x312a126c16502c6 0x7c215bc05507d6 0x1d4a0f8c3d91d62))) (q (q (w 0xf6442887b70076 0xee4238a211d62 0xb86262855b0b39 0x29ec4238a39194d) (w 0x1dc7a542fb909e 0xb246838bbf130e 0x24b476881170752 0x225443788d9116a)) (q (w 0x23647ac8934867f 0x28021bbc8b5112a 0xc6449e43d98ede 0x3d4c54789590dc6) (w 0x211c51c86df0ade 0x342a1f5c6ff07d3 0x173c1f488311eee 0xfac11a885b0bfe))))) (q (q (q (q (w 0x1a747a98ccb003a 0x12447dc42358dbe 0xfa62b785a3194e 0x20345108a3904b5) (w 0xf1212dc56f07d2 0x1d0a1f4c35d0566 0x1bf47a983b1046a 0x2e4211ac597012a)) (q (w 0x1afa1f5c3f51b6e 0x16d47c6871f0cfe 0x3392248c6670c36 0x15962cb80950e62) (w 0x147a2efc56f1d75 0xec02a82390602 0x2884428879307ae 0x1a7e2b786ff108e))) (q (q (w 0x1a7c3a9c3191935 0x25cc30d8d4d03c2 0x15946db89690bbe 0x211c7cc8c6708ba) (w 0x25d464e82350cce 0x1c3434e82fb0e62 0x213c53d8597012a 0x19ec4b445658dfe)) (q (w 0x33041648dd68d3f 0x25cc30d8d4d0d7e 0x1a7c2658a1510e6 0x395c0758dcb0cfe) (w 0x288400e85651132 0x8d433388471472 0x1cc44ba88e1193a 0x168c25b859f05f6)))) (q (q (q (w 0x254386869d0ade 0x1bfc4278a7b0b2e 0x1c7c148866485f7 0x1a7e0df89788acb) (w 0x147428f80391d2d 0x12f46508ea30edf 0x168c2a8869f1a62 0x211c51c8a210b3e)) (q (w 0x1a7e37f884f14f6 0x2e1421e805507d9 0x187c22b43ed8992 0x1a7e2b7869e8f0f) (w 0x1bf42cb81bf0e85 0x213c53d85a30992 0x1bfc2cb809505f6 0x3ac0e389ec8f9b))) (q (q (w 0x3ec4548905136a 0x216e3718934838f 0x3ac4534891864e 0x113c28b861f11cf) (w 0x71c5b5889107ea 0x147428f840b0f9a 0x1bf42d184b70e86 0x29ec4238a391442)) (q (w 0xbec34f86ff109e 0x15bc2cb8095046a 0xbee0758516838f 0x29ec0e3856f1ca5) (w 0xfaa0e3c6ff109e 0x5847b9844f8b6a 0x28f44b9469f8bda 0x1f36398866712d2))))))))) (q (q (q (q (q (q (q (q (w 0x17b42ff86150d3e 0x165c04a8f99038e 0x1cc40df41c7846a 0x6c1808a6a837f) (w 0x1edc01d80551896 0x1f7c24d851f08ba 0x28844288793109e 0x11aa00dc6ff108e)) (q (w 0x240e371846b864e 0x1f3c1f684110036 0x7417085510f2e 0x28e46508d690fbe) (w 0x213c53d84c90b3a 0x6e37f88470936 0x1da402a82b50475 0x28bc0d643ed8e92))) (q (q (w 0xc041cd83ed0ef2 0x6160c28d691d62 0x171c2e485b50c8d 0x8f41f1865703c2) (w 0xaf402b8c170d5a 0x6143ae43ed886a 0x211c51088510f26 0xe7407286608e93)) (q (w 0xcec178846a81cb 0x6b45c187790ed2 0x8b402a874901ca 0x312c34382b50462) (w 0x11ec23b86a30d5a 0x35a442887ab020a 0x126c28f851d0822 0x328453d84c90b3a)))) (q (q (q (w 0x213c3ef884d107a 0x2884386801d1472 0x240a072c6ff108e 0x314c6e58291030a) (w 0x147c20883ed01ca 0x6fc264801b0a3a 0x8d42dc86fd1942 0x28844288793038e)) (q (w 0x213c3ef88471472 0x3e6437f884d107a 0x15bc2cb80950e62 0x24bc01d87528037) (w 0x156c126805508ba 0x1eac2ce84470aa2 0x213c53d87df10a2 0xee4ba8d690dfe))) (q (q (w 0x1ebc4a5830107ad 0xec21d8239040a 0x35342e081e107c6 0x147c4b9861b0b6a) (w 0x1e4c73e851d142a 0x1bfc4238a2110a2 0x1d2c3bd403b92f2 0x35a41588eb1035a)) (q (w 0x124435985e081cb 0x1c3464d87810df2 0x6162da89790c36 0xc0407280550471) (w 0xf8c7a6818507ae 0x16d46a685c103c2 0x102c20889730c36 0xec28e8a150a3e))))) (q (q (q (q (w 0x25438689790cce 0x1e4c0e382350b2e 0x211c51c8a2110a2 0x3e6437f884f0fbe) (w 0x25437e8f330036 0x6e2b7801b0b2e 0x28840f686e31569 0x24142b786ff108e)) (q (w 0xee398819b003a 0x26d2072c0eb03d9 0x320a01dc7310076 0x934138827b131e) (w 0x24bc0ff88991512 0xb407880eb0daa 0x199c3c285c103c2 0xfd431789c50cf6))) (q (q (w 0x15bc01d896912f2 0x71c11a8597012a 0x213c53d88510f56 0x1dba01dc01b0dfe) (w 0x28e45108551190a 0x213c53d82e1108e 0x4fc0ab41858dfe 0x14e4629853f0716)) (q (w 0x14642ce84bd0ede 0x147c07d8ca10b2e 0x66c45f8e9f030a 0x32840cf8a211092) (w 0x29ec17088471472 0x24fa0abc6ff109e 0x359c30f81858dc6 0xfd47428d5b1b6e)))) (q (q (q (w 0x6c01d81571d3e 0x71c11a86ff108e 0xfd417d41578ade 0x145c3718a9e835b) (w 0x55c448801d07ea 0x25200dc2350036 0x1a7400d85971c8e 0x15bc74f401b8076)) (q (w 0x346068869e8077 0x55e2cb80950e62 0x17fc30a87cd12f1 0x17b40ab89130c22) (w 0x8d42cb80950036 0x55e0f08d4c8037 0x6fe2b485510b3d 0x18440b84cf0fdd))) (q (q (w 0x18bc205845100da 0x356c6db8d670a3a 0x28842d184b71d0a 0xfd44278a7b108e) (w 0x8b62b781c79ae2 0x248c5478acf0921 0xacc2ec8cb08463 0x285421d82311702)) (q (w 0x1e4c11a84b90a3a 0xec43a18a2110a2 0x28e42cb80950dfa 0x168c25b801b108e) (w 0x93637f884f14f6 0x1ef44a8831910b5 0x6c37f8847049a 0x25437e8f330ade)))))) (q (q (q (q (q (w 0x93600d83b10b2e 0x22a4148c1b1082d 0x93215ac8cd120a 0x8b637f8235045a) (w 0xe0c4658a151245 0x288411a82c901aa 0x43c48c86ff108e 0x3ac06c80910336)) (q (w 0x22cc0d4889311aa 0x8b40d5886d0346 0x25437e87430036 0x93600d83b10b2e) (w 0x52170ce7b0209 0x100405987af0446 0x16f42e0876d112e 0x211c453861b0b6a))) (q (q (w 0x88c3d7433b881e 0x170405988b71952 0x16d46a6876d0b7a 0x2ce42388c90c36) (w 0xe9c235c2c9130d 0xce447e888305ce 0x1c6c1c283831196 0xbf419f42e78cce)) (q (w 0x9bc434890103c2 0xe2c1db83b51366 0x2a3c5c08f610802 0x1c2438885150e46) (w 0x2cc17386d10da6 0xcec075851f01f6 0x111c207805100aa 0x11f423b8c97087a)))) (q (q (q (w 0x1674170845908f6 0x1bf400e85190e1a 0x21443d588490762 0x213c53d87df1442) (w 0x6ac0d481a30336 0x93400d822d1ad2 0x25465082350cce 0x1bfc4238a390b2e)) (q (w 0x229c0ab823c8167 0x32ec28e840f0876 0x288442887931946 0x1bfc4238a391942) (w 0x199404c89d482af 0xd1446480d9050e 0x8f40f08d4d11fa 0x10ec6518cbb0476))) (q (q (w 0x199c4288793081e 0x1bfc4238a391942 0x3ac41a84c10972 0x13043dc81570a3a) (w 0x68c51080b30972 0x6c1168d690352 0x328411a8667049a 0x26637f88471472)) (q (w 0x35344ad83191321 0x1e2410a823703c2 0x12643328901106e 0x2a3c5c08397076e) (w 0x1eac3c987230e3e 0x199c0d18a3910a2 0x147c01c8a1508b6 0x1bfc4238a210a3a))))) (q (q (q (q (w 0x6c11682350132 0x38944c34039849a 0xb2408b8bbf074e 0x3ac06c895104a2) (w 0x23a445f88790f7a 0x211c28c8039113a 0x6a40d1819b0dfe 0x165c00d822d0356)) (q (w 0x1842a3800e8073 0xf540ff88671512 0x3c407780eb0daa 0x271433d87850b82) (w 0xe41fa8d710c5e 0x6ac0d482350cce 0x1bf43a1801b045a 0x6c1d88597012a))) (q (q (w 0x165c04a86fd1e66 0xe62b7801b0762 0x22cc3718bf11599 0x353417a85cc8133) (w 0x330412f40b38cce 0x24c26e868f1dc2 0x1c6c38587091ec2 0xfec6a681b90166)) (q (w 0x2ce33385b50b82 0x20343718b771599 0x132c059886c82af 0x29d404c81570b46) (w 0xe40db85ed086a 0x6c44981a9046a 0x19ec3718aa88133 0x8d400e80991232)))) (q (q (q (w 0x24d418c89508133 0x2ce30a86e31062 0x740e382d11a15 0x2cc01c85ff046a) (w 0xe404c869d0036 0x229c51e889c8167 0x17fc30a80b30352 0xe42f6801b0132)) (q (w 0x3b5204cc2350cce 0x8c2059cbf10dc6 0x12dc21c851d165e 0xe0c06a41c78b46) (w 0x94404882c91d5a 0x71c0d5886d01b2 0x2cc56588b302ae 0x56c0db801b1232))) (q (q (w 0x368c53a85b50b96 0x17b4333809901d6 0x2b02059c2350072 0x342c756884704c2) (w 0x96c41889510632 0x1a742f6801b003a 0x29d42da85cb0cce 0x2cc30a80eb1b46)) (q (w 0x35611a80990072 0xe0c26e8f8f1ef5 0xb243488ead0d7e 0x22fc43c80d904a2) (w 0x185406a81a30356 0x16d42e083fb0166 0x2640758da314ea 0x17b400d82350cce))))))) (q (q (q (q (q (q (w 0x8d40688039036e 0x315200dc56f0072 0xe62d1859f0aa2 0x266075890b1da1) (w 0x2ce11586e31599 0x8ac53c40d18036 0x22c4072888c81ab 0x105c4a840e5917e)) (q (w 0x55e18f88dd112e 0x22720e3c32b1289 0x26647488790132 0x43a10ac32b1169) (w 0x8b648289b5156a 0x2362118c32b1269 0x7b611881ed0656 0x2b478f83911e31))) (q (q (w 0x7b407889410f72 0x35a400e822d097a 0x133c195886e815b 0x85405681b9038e) (w 0x394c2d1801b037e 0x7b636f89ac815b 0x1bfa10ac31f12a1 0x8b60688f5306d2)) (q (w 0x25a445c84171131 0x1cc40e1423591c2 0x936198801a8387 0x6c195825b99ca) (w 0x16f2164c1a904df 0x2cd419589910c42 0x1bfc00d826f0dc6 0x3460688435045a)))) (q (q (q (w 0x361a168c33112f1 0x199c0e1896907ea 0x18dc22b42e18c62 0x20944da83f505cf) (w 0x2884448846e8677 0x29ec2d184b7108e 0x34411686ff109e 0xfd403882e6867f)) (q (w 0xcec267833e85cf 0x12dc17380d105c2 0x1bfc4278a7b0b46 0xa3a19dc01b045a) (w 0x1b8c056433f8d3a 0x1f2c19d8a43067e 0x28e451088510f6e 0x1bfc4278a7b108e))) (q (q (w 0xb82056c2c901a2 0x22fa164c01b067e 0x21e40e280991a7e 0xb9c44e82c91ac6) (w 0xb2600d85a3096e 0xac4126828f0469 0x2b4164819b0d3a 0x213c53d822d01a2)) (q (w 0x1edc4238a211472 0x3b6a126c6ff10a2 0xb9c271878509ae 0xa3e44e886707ea) (w 0x119c08a821700b5 0x128c25080770542 0x2441608bc5014e 0x26443c806b01b2))))) (q (q (q (q (w 0xa3c0758da311d2 0x39419882350356 0xb240cd824d0562 0x1edc00d8597015a) (w 0x211c51c8a2110a2 0x8b437f884f14f6 0xb9c10a405b81a2 0x29ec00d85a3096e)) (q (w 0x34411686ff109e 0x55c072409980b6 0x66c06a81a30352 0x2884068805b0132) (w 0x16e00d86ff108e 0x2664af83171289 0x1bfa056c1011109 0x1b545a640d19a36))) (q (q (w 0x16e2b7805a81ab 0x27aa072c6371655 0x1d6422941578dbe 0x7e40388d7107ea) (w 0x183c4b88969042b 0x85e47085ed0c06 0x852116c6e30fc5 0x24d211acdc303b2)) (q (w 0x26644a282150c1e 0x3eec173421591b2 0x1d8c49a856f0f7a 0x96c00d86e3125a) (w 0x16c2fe85f70b96 0x1fec21c8b2c849b 0x2a3c406885f0b46 0x24fc2b78c9f16ee)))) (q (q (q (w 0x7434e86e3125a 0x93412d805b0bda 0x614371821484b7 0x17b400d824d04b6) (w 0xcac00d421580b6 0x96e1928970849b 0x25ca10ac24d0429 0x290c423424d864a)) (q (w 0x17dc19289788563 0x85e10b89788593 0x25a2126c2c90499 0x11c69342c98662) (w 0x1c4277837508aa 0xb862f685f111fe 0x6c14781ad10b5 0xb840d481850bfa))) (q (q (w 0x16c10a819b0356 0xcac13785190036 0x3ee454741ad8036 0x9643488df70816) (w 0x1b8c44a856f1bae 0x199c77e85b51dce 0x16c2f6801b1886 0x9bc63581a90d3a)) (q (w 0x6c19581ad042a 0x3c06a8a88835b 0x1e1422984a10866 0x3561fa807105ce) (w 0x16c00d824d0459 0x183c454422d835a 0xcc410b424d913a 0x6b402d801b045a)))))) (q (q (q (q (q (w 0x182406a885c842f 0x180c15a422d8bda 0x68c0d4899d0b9e 0x71c307837684df) (w 0xcac12680eb0dc6 0x6a42f6826f046a 0x85410b822d0346 0x146400d805b035a)) (q (w 0x3c1ea85c080b7 0x12940098f610012 0x70c35e88331652 0x6b633382d50e62) (w 0x24d20e1c00907bd 0x16a10ac93f0bfa 0x31ca00dc01b063e 0x27e408d805b9776))) (q (q (w 0x34e44ab411b8036 0x85e00d89df123e 0x1a4c710819b16e1 0x3404078821d09b2) (w 0x1bfc42887cb0e5e 0x3b7c62180a5042e 0x46c62182170e5e 0x6c67d40a5814a)) (q (w 0x3f1420e85948237 0x295c0de885509f6 0x366455384eb01e2 0x294621811b0e5e) (w 0x46a052cc110a32 0x2bfc638405b80b6 0x165425882a7040a 0xeb41a686af0d6e)))) (q (q (q (w 0x6f47108a3509f6 0x66c28c80f114ae 0x85e3978edf0762 0x2a9a126c20b15fd) (w 0x16c6218d99042e 0x1cbc37e80a50c8a 0x27e202dcc110236 0x247c05c89571a72)) (q (w 0x29600d89df012a 0x6c10e86e315b5 0x34a43688a57014a 0x2e6052805b0cce) (w 0x31a2137c19b1301 0x16bc7b084e5013a 0x2a3c154856717da 0x1f2c3d58a3918f6))) (q (q (w 0x260442888470336 0x1c741a683950dfe 0x34a436887090e5e 0x356c53a8c6b0cce) (w 0x16c3338d290da2 0x1b4452b80b9014a 0x16c33380a51a52 0x27600d8f0080b7)) (q (w 0x1d4478f40a58632 0x296052805a8173 0x310c33381371469 0xc64052872f043a) (w 0x3ecc643405b80b6 0xc547608cb4814b 0x247c4b78681013a 0x2b0c00d89ab081e))))) (q (q (q (q (w 0x6c4ef809513ca 0x27637e805b02c2 0x2bb4147c681188d 0xad66f28847054f) (w 0x28840e98e750b59 0x58442d86ff108e 0x159c6c788f285ab 0xad44b442e1861e)) (q (w 0x58416a831592f2 0xb5604e805b030a 0xc56399831512e5 0x27402d816105aa) (w 0xc5e3688a5685ab 0xb5616a809d1576 0x25cc4bc82e112d1 0xc5404e805b05aa))) (q (q (w 0xb5604e805b02c2 0x249a170c0f1129d 0x2482147caed051e 0x257a18ac92717b2) (w 0xc544f8868d0632 0x103c37f884715da 0x3b1c1138f76864b 0x211c5768315064a)) (q (w 0x16c0b0840f0dfe 0x7b60f68c4305aa 0x1a8218ac0ef1acd 0x1bfc423828f1d8e) (w 0x5ac0d7432582c2 0x15841e280b5016e 0x2024135826d0216 0x1e8441587710efa)))) (q (q (q (w 0x77423a820d08ba 0x38646ae85d71b96 0xaec24d868117b6 0x35a47188ec7064a) (w 0x28e441e828f07b2 0x21343e5877515da 0x103c37f8851108e 0x58400d801d0e1a)) (q (w 0x27c11e40b58b72 0x9ac13484d1078a 0x124c3cd882b0fe6 0x372c5ed81dd08ea) (w 0x1e4c5108a39107a 0x2144423884d0f96 0x26c434082bb0dfe 0x2d448c897f136a))) (q (q (w 0x6c38681ed0b72 0x27e16a805b02c2 0x27c0c240b582ae 0xe0c14b817a816f) (w 0x2a4057808905ba 0x23c02c81d109b6 0x3d8460488eb1106 0xf8c1fd84011c8a)) (q (w 0x295c28b86d509f6 0x1bf432380b701e2 0x23f449182d50762 0x1bfc42787df13f6) (w 0x58404e809f135e 0x99a047c0b500b6 0x1bf4561809d8036 0x313a04fc05b012a)))))))) (q (q (q (q (q (w 0x37441f78fc5083a 0x295c475851709f6 0x3a14371893d01e2 0x23c04f86df11f2) (w 0x16e37e805b0c82 0x19cc77c8f5f0e35 0x3744228841d001e 0x3a146db880b00c2)) (q (w 0x1b5436883f50f0a 0x16c3718d5b09fa 0x24f202dc08f013e 0x16c37186df04b6) (w 0x23e1ac8e3480c3 0x8740de8bf1118d 0x27c6f489f0813f 0x211c51c811b0dbe))) (q (q (w 0x18f2030c0610dfe 0x16a04fcd99075e 0x10746b640b38166 0x1cbc6cc863d013e) (w 0x184059409f843a 0x182404f85f080c3 0x16c28c811b00c2 0x3bf45688efa80c3)) (q (w 0x18dc06a409f8d3a 0x357418085d68167 0x2de4fc809e816b 0xb443408aed0169) (w 0x146405982c9081e 0x6c02d8061016e 0x27e397809e816b 0x17f404f80d51355)))) (q (q (q (w 0x24ea05bc5ed045a 0x6c02d86e30656 0x35405a8e1281ab 0x18428c801b016e) (w 0x119439040b580b6 0x27c1688681016a 0x146400d80b701aa 0xb2453c805b00c2)) (q (w 0x16c03080b30456 0x28ac0e340b58a32 0x1bfc4238a39072a 0x42c15a80988217) (w 0x1b8c05980b50462 0x27c28c801b016e 0x18602d806101aa 0x16c371832b127d))) (q (q (w 0x6c33c805b80c2 0x1c4c6b58b4480c3 0x2ce601813c8133 0x295c3688abb18e5) (w 0x33c205ac11b00c2 0x1c00184a9042e 0x34a426c8d0f0b52 0x16c397821d1a02)) (q (w 0x1b2c07885170632 0x18452b86d50da2 0x16aa05bc0b50236 0x3d0c254834d04de) (w 0xc46788cdb05fa 0x1b2c078800307fa 0x295c27d86d50db2 0x3561ca86fd0c92))))) (q (q (q (q (w 0x16ac2b3833d0a39 0x211c0cd8a211472 0xd341ca86ff1302 0x343c202871b0902) (w 0x145c18c805b01aa 0x18452b86d101e2 0x2dc32480b50236 0x18418c8c710dfa)) (q (w 0x36643128d9c816b 0xbf205bc72f043a 0x2d1206ac71b189a 0x35460888550eee) (w 0x13ec05a83ef016e 0x1b2c36886d90daa 0x14640788a570a2e 0xcac08d806100b6))) (q (q (w 0xcac03040b580c2 0x26e05a809b016f 0x37c09a83dd185d 0x1cbc553885310aa) (w 0xcac74281b71832 0x46c621809b016a 0x1c4c6e2409b80b6 0x42e2df82fc816b)) (q (w 0x1ea4053411b8e36 0x2d1404c8091096e 0x26418b871a8133 0xaa415c887f0372) (w 0x2e204cc91f11ea 0x8f41de820700aa 0x31bc64b8099046e 0x23146c981e107c6)))) (q (q (w 0xe5472285c30b82 0x16d430d866719ae 0x27844c5805b0136 0x1edc3e58061012a) (w 0x211c51088510f26 0x185437f884f0fbe 0x1d0c0ad801b123e 0x2741d880950dfa)) (w 0x4cc01b1356 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287759922768338584451925302886404),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,3099179116718851170310),(13,1139527811834060887),(14,16979255381),(15,626466576951970530033482834068),(17,846764701413195909),(23,7342691439533838475398),(26,9335092949921024442455),(27,6936863888217669286326006142279687),(28,8276094662233603991441753449431069),(29,1860048775423991895),(30,1491011),(31,122060220211335),(34,1040433780048076967),(39,609136323133350497794323972231),(45,1139537163857109079),(46,1396163716931985415),(48,1139527815793680471),(50,923348437818286213),(62,68009936567106187683831941),(63,139104932995303),(65,117661972979867),(70,1116972980930379829),(71,11806208975238309601309),(74,77380587516760990008942679),(75,8191286701821508419719),(76,5132004291244151816401560447410205),(77,1139536064345481303),(78,9335061424719673352256),(79,9335137994716412027049),(82,4787215711311954991283090314657960),(86,14647106643980540108804),(89,609136625549358407283098419335),(90,636377653311096785366848798888),(91,1139527815055482967),(99,100067639189659),(100,128452537784660947901095977),(101,118209647952019),(104,23690420328),(106,5132068672287477118409156400136340),(107,9445746397715199418525),(108,76470978287233507569860753),(113,7859159740101816459411),(114,8449626716386238996644),(118,75565944255605904046964895),(124,4169432591648145350678),(127,4624916812542544200404156116344980),(130,2515281262251981731506388558430236),(133,71637304308265030409142420),(134,111225344837124888237309997),(135,7859218287996551028884),(136,824257697989820468),(141,626473226191624431674183794836),(144,959367336615452819),(146,74961592138865116760277112),(149,968391031162069127),(150,959355790870757508),(167,4442283510990026350577335271522436),(170,1108007568822427798),(176,1080973873006977129),(182,837758051981418645),(194,126455917781094),(195,232759024105051520956086042646),(197,76470793806280871677927478),(198,5132006764404184245092179556671620),(204,60150036978055297937506438),(214,626470506219354892134044410025),(218,77380587593311188155621533),(223,12986944727088997072925),(225,65894242622850079749456006),(234,421967749017621098016838501415330152333316),(235,127008023060627),(238,111225344864159681416273961),(247,49187358565167906820731697376048496644),(248,123625283051928447866822660),(252,8560329707623531487365),(255,810742502202318980),(256,125357010518181),(257,1026915284316102788),(260,97019248719316160239206408),(265,10847144907794660253702),(266,8486403092796035375156),(269,1071983720276615337),(270,1139543211977121952),(274,819750800968704134),(275,13208377720165559361609),(276,508963389251969097),(282,8560329707623531749545),(287,62870046294216368882516103),(288,12987016787981905879113),(289,13614192579538177417289),(290,279807395833728110513388732462),(292,1108003719927357575),(294,3800322046148986871840),(295,1806001728584532012),(298,3468280653921726627872),(302,227055661408278),(303,102266259734690),(306,500916249433740747871160036878566971506754),(314,9187519006128850985095),(315,633901771793504325789705044113),(320,1067448230181314708),(324,4464580475937112719391),(325,210013029539887),(326,8892371075658985758865),(328,959377232421445789),(330,860289795288826018),(334,609136323133382041685091147919),(336,999887088878067859),(339,15237519568823500070985),(344,1697904892637011999),(347,812122821762991257833175326725),(359,869296994543485073),(367,130869725246509817381969958),(368,9445872508401713062069),(371,1031441426616492201),(372,2292167330179876211819899431231496),(373,9335160511064610136211),(374,837769598330101906),(377,102266796662933),(381,14295793821),(389,2821383228899134524718199847808850963905126455),(390,1026937827123364040),(391,508963389050642505),(394,574473397090852727759310225557),(404,1441255788969967664),(406,75264155698215245596508328),(419,131957435981998),(420,1013431975708008608),(421,4169428083101386858537),(425,14905446626656480772125),(432,9335174024612942627029),(434,307041168638452088749129302044),(435,307041168527758110209454997532),(437,869298643609600157),(441,1139514621251829917),(444,13429788191944442740780),(447,851279847053607069),(452,9298023808193998979227),(454,14905446628856175190060),(462,210013029621791),(467,860288145685758111),(473,1153060607123554492),(477,348491185593042021365462480882022642016321),(480,3210026235789811384351),(489,77380144655278989490118816),(490,124804368744580),(491,113949818828313847023517751),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,756685010740740136),(499,9187550532977523703905),(500,11806208965891655467037),(501,76473118411324070309732520),(502,33618195383758859511485768336414239308130097111057),(505,4169387534761150717984),(513,954875284611965060),(514,1026932878649892996),(515,1026937276696404100),(516,1026937276964839556),(521,954878033323925636),(522,12027664488512367419431),(534,963883583378350214),(535,1035941177416278150),(536,1035945575462789254),(537,1035945575865442438),(539,549703412597462412191520178318),(551,76473118420332918831915176),(558,15053020595190753755202),(560,923326993851793540),(562,14130701413602044862537),(563,932334193106534532),(565,40047537162667575893057693577821429896),(566,986377388634980484),(568,119860593524899),(575,126034501605920164077404172),(583,9445872508949119746210),(586,2251609936497483573855380341899308),(589,1860048774350102601),(590,108211847831768195266109472),(591,14130714927699797540944),(642,9150242665829321703544),(644,188570405363750),(645,3837386676580475396137),(653,1153045214363123871),(656,136351589531702),(663,122060220711062),(666,1013428127551529110),(667,70126220933327874010955926),(671,1891562427138105370),(676,136355548889141),(678,436899197338763296),(681,12987016787981436035104),(689,9335137994716411764893),(690,115465919294318281243607103),(693,14610298741271156064322),(711,123160269340830),(713,1071984270166769830),(720,29319919527915764756774943),(728,1153054010859307153),(731,1720428389808480311),(733,77380587629359780612186300),(749,116560313163828),(750,122060220833975),(751,1860043277463117897),(754,13208364209366676987945),(756,14295670931),(779,3023159),(786,9076883578784056991945),(788,1121524411662205030),(807,57430876234641815261855886),(808,9298064316948259307644),(809,9335137994716411928752),(810,117107921592453),(813,4549872033103682305615650370734579180217376834),(815,20771479608898944531284343423091736617),(816,539068415982747392192498287055545553076265),(817,13429788193594314358828),(827,71637304344289428509073540),(828,1139537711398125655),(830,1135039063399170220),(837,3925082257428080641810340881835256196526153760),(838,108202661339699891323461673),(843,131957436235982),(844,131957436039342),(845,131407076245678),(851,170434436251703),(907,257522660409538627833044402184),(915,3837386676580274069545),(930,1751936540138848260),(931,138550545711189),(933,1787965337157812228),(934,4503148070054836992469201363058833),(935,1878015339741216787),(936,1823994134176776196),(938,77380144848956866029813934),(939,1878051627853185044),(941,31133308234815862091358230),(942,207262103035942),(943,279807093712908628154984661040),(944,227052842434582),(946,3547409),(947,1751958533056086060),(949,8032705744873831707113114852130845),(959,51509734935509093791522631834990166022),(962,14698586308),(963,8523427200731180466312),(964,3350823),(966,3449129),(967,3481897),(969,3547433),(970,1878035133500973082),(972,1783483730447679532),(973,14499618272979467206722),(974,1819512527466643500),(975,1842030525603495980),(978,3416373),(979,77380144857966263838302384),(981,3547445),(982,4058720597062372016160),(984,11806208974137992675345),(987,3547447),(988,14942340130748496445506),(989,1860038329325281306),(991,138550612820022),(997,3547457),(1000,3252551),(1001,125355600289832),(1002,1026900988382969956),(1005,34155954825245762470944776),(1006,8080520668986331078804),(1007,3514697),(1008,140754468757692),(1009,8855473082259047522356),(1010,900800198816596040),(1011,14610298737421724516418),(1012,954843394345042004),(1013,864771401797632064),(1014,1134987379439861884),(1015,1080944183911415920),(1016,963850593599782998),(1018,9335097462319832473764),(1019,4169428083101185531945),(1023,810735354235617332),(1025,819735405523927094),(1026,1035908187637710950),(1027,1008886589873487968),(1029,810728206269186100),(1034,194070111068215),(1035,657604719426961424),(1037,1337626270846468134),(1038,3449191),(1039,3481959),(1040,75264155684704446714396840),(1045,307042076661112988414421516332),(1049,9445872508950864896200),(1054,3481969),(1055,4169450589554852831249),(1058,26296534901074886576562205),(1060,3449209),(1061,1139516821281816738),(1067,1134992872366907445),(1068,14430150852),(1077,1117012568181407864),(1082,210014103412791),(1083,1085493419378811013),(1088,348491185613324431876251382007494286803031),(1095,197369921331294),(1101,1116993323036344440),(1111,138554573168781),(1117,7305658338148367868039),(1118,711649014467035166),(1129,1121518367436087446),(1131,99515802632276),(1133,9224493560170953719986),(1135,1612350795918270505),(1137,1031448024156020871),(1138,1396163717603188767),(1139,1035945022283628572),(1141,959366237304963204),(1143,495449289687171103),(1147,9335174030110768922792),(1149,136354743648309),(1152,11363487112520941248532),(1155,1153060607123431581),(1163,210560637919254),(1170,1720437186371239983),(1177,9445872513900076630220),(1185,11806425149670295044137),(1190,574473997273559391593086492701),(1191,9445872508401713062036),(1198,11806353092076256960529),(1203,72845344589573134576918664),(1211,210013029621815),(1218,959359089606967336),(1219,37222724788103240020365959704943403144),(1220,125358553636948),(1222,15302557817),(1224,8486403092793753395252),(1225,59847953106111429574983815),(1226,1080990366486618164),(1227,14094433995630274420798),(1228,8855464075059792781364),(1229,69519433242808384733388840),(1232,1116972980930379896),(1234,136354744139896),(1250,9335137994714801275044),(1265,475422778704764485921533329460),(1271,88517128732700),(1281,12953346100),(1283,98967322140813),(1285,125908376854661),(1289,11806208974138932191261),(1291,5838921759),(1292,423386197419876374),(1293,6383316631413488566420),(1294,810733703222796349),(1295,108313439240333),(1296,3383639),(1297,66527433572414),(1298,3383607),(1299,210013230915615),(1300,170427993677865),(1301,210014305050686),(1302,16913301625),(1304,23019110462),(1305,16846069908),(1306,1153060608667197588),(1307,1396163717401862175),(1308,3383679),(1309,954846142989500446),(1311,125357748813896),(1312,864777995712725047),(1313,1860034479222349855),(1314,8053588008),(1315,176478999003198),(1316,8744567407048492089396),(1317,8744711522236567945300),(1318,1157564209166024768),(1319,1157562001754161216),(1320,140754468921580),(1321,4295393320),(1322,869299742987010207),(1323,14295908533),(1324,115460868603988),(1325,279805581928377254618262143007),(1326,279804976653788186213557207060),(1327,16710631464),(1328,29319919505397767626555414),(1329,436900847075967008),(1330,4169428084752600662048),(1331,99517077585960),(1332,8053489704),(1334,21542715454),(1335,139103322226881),(1336,8412526037910505988148),(1337,9335137996365948010692),(1339,8707894651363880632489),(1341,3514721),(1342,2892097),(1343,1445708813008764960),(1344,138553498271829),(1345,1040449725517078678),(1346,1108009217821393055),(1347,1153060609002676412),(1348,117112082899145),(1349,279803768797938281253037219872),(1350,999917328266420359),(1351,210013029670967),(1352,4169428067158266970160),(1353,508963386902896681),(1354,495431697299800096),(1355,2398346975798534316054),(1356,116561117970485),(1357,7010478906672380297358),(1358,77380587593335930254500013),(1359,81919253839900),(1360,117111747322004),(1361,8191070527389791600782),(1362,851216067392225312),(1363,1153054010859135136),(1365,24764071998),(1366,9335083938325132976273),(1367,1116974629257904180),(1368,1153060609002873020),(1369,1153060608666992819),(1371,262470492037476332793191841836),(1372,7933005284632488460420),(1374,14430150804),(1376,124825723405301817501294636),(1378,29319919473864323361013792),(1379,716158662482231432),(1380,1720437186975481918),(1382,3624304680),(1385,4169450606599027941417),(1386,9076766473647195152519),(1387,4058707070319363227680),(1388,423374103261872160),(1390,954851638131720256),(1391,1108003719122149526),(1392,88521222914112),(1393,88512699531280),(1394,21542936680),(1395,36573843258872980180303901),(1396,1013396237888684168),(1397,1013428126947205270),(1398,3383655),(1399,77380587593335931865440464),(1400,1139532766213980314),(1401,1860047126223708230),(1402,9150634525732254580777),(1403,4169428067158266871840),(1404,227055460081686),(1405,436896997979717654),(1406,83021986971678),(1407,292766964819214368),(1408,136351522422885),(1409,11806353092076122857501),(1410,64381867651527906635710611),(1411,1013428127551512736),(1412,905311496099233937),(1413,14295400595),(1414,125908377288837),(1415,123708951290016),(1416,136903425425460),(1417,16710549556),(1418,136903425425462),(1419,9445872512250003759304),(1420,170428664832038),(1421,176475978784806),(1422,14430150837),(1423,13614165527149926465544),(1424,3578961114515558940701),(1425,10957658747848140128288),(1426,1153058410315260105),(1427,554661822473859659052858130574),(1428,1153060607123661005),(1429,8560320698775009566884),(1430,188022998622278),(1431,3137879),(1432,1035941177416278159),(1433,1441205211434975263),(1435,3449161),(1436,257520848090832965900827885576),(1437,257520848090832965900962103304),(1438,4169428079253096161311),(1439,131956697071669),(1440,51681207705638),(1441,76171182117838041390874820),(1442,1139514621721690274),(1443,118211795779732),(1444,31435539689723368883929156),(1445,1139531116677685405),(1446,9335097462319832735945),(1447,210012559908895),(1448,23690199102),(1449,549703412597448901392638066830),(1450,1724931989905834064),(1451,72845455265533977341075592),(1452,8560226109437798129797),(1453,126459138850869),(1454,16710803510),(1456,51681409032230),(1457,9335160511064878760114),(1458,12987016787982039982112),(1459,1589806406750928928),(1460,77380587593330982787858601),(1461,210014305050718),(1462,100067437764742),(1463,1139547611433074913),(1465,100067638550582),(1466,34156213156235533949059120),(1469,117658348167263),(1470,756683909819277361),(1471,8412616116498780954676),(1475,6936818032816711508108),(1476,1044961022798503973),(1477,99136086640987943144570948),(1478,1080989268317118505),(1479,279807698175895012607363776544),(1481,626467786025566783977328902312),(1482,3481929),(1483,846764701413154949),(1484,391851654179504150),(1485,1044961022799683717),(1486,9076748448252361490582),(1487,3137895),(1488,391848905400434719),(1489,125356539822133),(1490,125356540854326),(1491,125357210992693),(1492,1121523316177813670),(1493,8560320698775009263749),(1494,138550679355445),(1495,68010121088617062100770900),(1496,6936754982421794029713),(1497,125908376780933),(1498,138553766936629),(1499,53330676514847),(1500,963862685744357416),(1501,1139543211977121985),(1502,871608923411475771952847912968),(1504,9076811512392852299974),(1505,1108009218089869510),(1507,6936754985170774499476),(1508,138552693194805),(1510,125358553333813),(1511,4868332964281059952614886513688712),(1512,31434358953969869062979592),(1513,34156213174255431560249392),(1514,1153054010859307215),(1515,4169432582853663203376),(1516,1612350795918647366),(1518,4169432591650762768422),(1519,1013431975841890449),(1520,1153045213423935648),(1521,911158025127196106314228301833),(1522,4807505549463016331527576549130372),(1523,9445818456958974943392),(1524,1135024764445753439),(1527,75564874335441879278280861),(1528,47833118335007),(1529,14295474323),(1530,626450254497965287935378170004),(1531,16710934592),(1532,16913170553),(1533,9445872513900143747260),(1534,4990042279903893563866238705385620),(1535,1080990368634101844),(1536,1153060607526084765),(1537,9076843046387410083975),(1538,7010483411371250794591),(1539,117112082825397),(1541,118211795779765),(1542,9445872500153832145056),(1543,1067447680156934276),(1545,136353669947512),(1546,1013430327111630998),(1549,125357211942976),(1550,1116979577060253751),(1552,8560329696077853819015),(1553,11806353092076257116189),(1554,279805582186631672750512873504),(1555,1080943079768596521),(1556,6936718953624775065733),(1557,71335072983970160288530573),(1558,9298239956233342033961),(1560,9076870068535266418886),(1561,8855301925678172479529),(1562,1153060606586691772),(1563,1080973869852729385),(1564,9297978755151536250903),(1565,1130533264211607716),(1567,1085494517682479270),(1568,140754200363223),(1569,15302295673),(1570,7933032307332180639879),(1572,7047444454062500708488),(1573,99136086640987943144554504),(1575,1026940575633997924),(1577,210013231210558),(1579,139104060145843),(1580,11806425149670160670752),(1581,136354744402004),(1582,5132011709816189466968577182711956),(1583,549711270910478344306795102350),(1584,968373436358566035),(1585,136354743648341),(1586,16644866260),(1587,1585320401255530525),(1588,981897982156111924),(1594,25637412926),(1595,13208337187766832390185),(1596,1720435537305067551),(1597,1441187618913443888),(1598,125358687854678),(1599,117112082702493),(1600,9150589481488032718968),(1601,981897982156210240),(1604,6383334645262242160775),(1605,626467786025566774630070681732),(1606,564565040962561218607280554141),(1607,968387732626989206),(1608,136354743689336),(1609,74961333834901890245099640),(1610,11363433064927097757716),(1616,25636462686),(1618,1071983720276877513),(1620,108312969494662),(1621,1932097572630167583),(1622,14430150789),(1623,1040449725718405270),(1624,4464580475937112850464),(1625,118207567093831),(1626,108202919607636518030991401),(1627,72845418376549429549342860),(1628,65894390187793823386845316),(1630,981902380337037398),(1631,257511175503540295367743766536),(1632,8892402627796626940069),(1633,423374103261970464),(1634,63472786966907651102848931733105393708),(1635,227055459901495),(1636,139104060145851),(1637,125355600846888),(1638,3579060199205053530143),(1639,31133566412661804285370376),(1640,77380144655278989489987729),(1642,9150670547930928717944),(1643,188022327271455),(1644,9445872508951535780027),(1646,170428664832022),(1647,227053513662486),(1648,2941239),(1649,14942340134597927993410),(1651,27716862014),(1652,12987070831177568362525),(1653,9076838533990616055943),(1654,9076766473647598149791),(1655,8560226109437932347527),(1656,609136625549358428175966994566),(1657,594281344819665938696702656648),(1658,1044949476249747589),(1659,70126110207823587592184006),(1660,8523395679379461947524),(1662,176477455261727),(1663,959382182505652371),(1665,4169432591648816554025),(1666,7564011834922329342097),(1667,72845455265533977341075596),(1670,131957436063918),(1671,1067478469435760772),(1672,12101960372664677203976),(1673,12102005474083973177412),(1674,14295908513),(1676,9150566960191495512184),(1678,116560313131092),(1679,12986944728737324990481),(1680,8892168410377017901201),(1681,9445746397715132653728),(1682,131956697628784),(1684,1139548160853377249),(1685,1153060609606951141),(1686,1540287703517159497),(1687,1108007568553951415),(1688,4464621025928227135520),(1689,11953940570859454898180),(1690,7785431311700773118084),(1691,609136020496080754009288392838),(1692,4464580496828169379881),(1693,279805582297433744278649307167),(1694,279807698175895011507852148768),(1696,138553498476640),(1697,1139548160047677613),(1699,8892375604550803300525),(1701,12986944724889504325663),(1702,1085497268072390820),(1703,125908511531209),(1704,1121526065091354820),(1705,1108003720128938134),(1707,508963939410231334),(1708,1121527164602982497),(1709,125908377288905),(1711,188573828309086),(1712,24092983358),(1714,70126147164355531113824388),(1715,70126147096801536703266948),(1716,67),(1719,14295908485),(1720,125908377215123),(1721,13577871053491303743536),(1722,1121518367436087431),(1723,5050929130352703849243490825650342),(1724,31133418915278655752429609),(1725,1085497268072390852),(1726,1031442526463664276),(1727,1139543212245655740),(1728,9445872513894774448283),(1729,89464348029149190027550728),(1730,1544788004341030967),(1732,1121531563320606945),(1733,1008928925903593630),(1734,140752589668501),(1735,140752589668511),(1736,1139547610023706783),(1737,1396163717401862163),(1738,1135039063399170237),(1739,981901280825409620),(1740,1153054010859307209),(1741,117111478526085),(1743,11806353092075787296797),(1744,140752589545632),(1745,125908377215124),(1746,89464975227449398050234376),(1747,131957436039345),(1749,720662262109577349),(1750,539803820480350808250998997125),(1751,7859159740101682143365),(1752,76471790025011701868167220),(1753,238048629940246),(1754,9445872513896787853474),(1755,125908377215157),(1756,1040449725517054102),(1758,1121528813937500375),(1759,67103020796430335752716433),(1760,1031441426750709908),(1761,1040457422299799716),(1763,1108003719927685270),(1764,1108003719927611527),(1765,210014103625815),(1767,905310946343420049),(1768,1013429776953188487),(1769,140754200355045),(1770,140754200355017),(1771,9335115446478148223133),(1772,2398355985748178763798),(1773,12986944728738600329247),(1774,11806208975237504303121),(1775,9187518998432538239112),(1776,118211795853513),(1777,140754200436967),(1779,1139534415481462938),(1780,1720437186975244343),(1781,1108007568553951367),(1782,59243416400319521383055493),(1783,999917328669073543),(1784,75264192600716641195188359),(1785,9335137996365948010660),(1786,1013429776952729733),(1788,9445872513350387933352),(1789,9445872513349582495892),(1790,9445872513350320693396),(1791,9335137999112780685444),(1792,1153045214564835529),(1793,9445872513900076433581),(1794,123157449801782),(1795,14295908509),(1796,14430150813),(1797,140752589545665),(1798,140754468626620),(1799,1040457421494231173),(1800,74357719596934552620417159),(1802,124808865546388),(1803,716158662347915399),(1804,111225344864159680946511889),(1805,122060220711095),(1806,188022998622230),(1807,9076838540037728886919),(1809,136902083084342),(1811,1130528865091420360),(1812,1337629569448730662),(1813,138003005079700),(1814,210014103412795),(1815,40878608940755437874414784485063458950),(1816,227054990139423),(1817,1044945627622998087),(1819,8892375589155626950792),(1820,12986944727638283395101),(1821,77380587534781988608737473),(1822,210014103674967),(1823,215421213909605466986906886161),(1824,12987016787982039621649),(1826,9335097462319832539309),(1828,20871757886),(1829,210021687107687),(1830,436896996973273126),(1831,13577880060690827116624),(1832,1139547610426384585),(1833,1585320401457225760),(1834,1441187618913255455),(1835,20605184100368234344513846969725632540),(1836,1585381974309847072),(1838,1139547611097530583),(1839,9298059812248247607377),(1841,279807698175895012606894129200),(1842,111225344864159682557190192),(1843,1720435537305329726),(1844,1008926177124515936),(1845,67405252188283597323616392),(1846,1000352269719158940293994381341),(1847,140754468831411),(1848,140752589553857),(1849,111225344855152482161532969),(1852,549710364806472495737670254724),(1855,864795044384989340),(1856,8560329705974398263431),(1857,1153058410315161801),(1858,14295834757),(1859,981897982156128310),(1860,111225344837137533896237097),(1861,1135026966690889852),(1862,123709957939345),(1863,17613609726801645310645872814238875652),(1864,9076870068535266394247),(1865,77380587588826833404698824),(1866,1076477972109123735),(1868,9298172442926567202940),(1869,1396172513494884393),(1870,227056735281214),(1871,227056735281246),(1872,16711589942),(1873,544997684298965086),(1874,28253823080),(1875,99135754595085519656919108),(1876,262474118076930293647676858374),(1877,1035947774888738918),(1878,71335183677961894102401192),(1879,981897982156013608),(1880,1540282755446136851),(1881,1080990367828746281),(1882,9445872513350387933409),(1883,15089914069593136472110),(1884,549705528586604144961552375943),(1885,1860043277261791305),(1886,1819512527936544812),(1887,1044949476249747601),(1888,24093073512),(1889,6198808639032118452264),(1890,1396172513696210985),(1891,1697913688730034217),(1892,512564606734553706001419346056),(1893,52896740328292604724740232),(1894,53199193144132843315757192),(1895,65894242622850078675615876),(1897,68010268464384321278771216),(1899,1080990367829262441),(1900,4624944017903710302767875378044969),(1901,981897982155915292),(1902,8302039248048468779060),(1903,9445872508948314439842),(1905,9445854489051373568040),(1906,1139548161390158012),(1907,9335097462319832473769),(1908,1116980128896811128),(1910,8191142590481790394518),(1911,9150598490336890331256),(1912,1153054010858799249),(1913,9150598493085333971064),(1914,9335137992516180377759),(1915,436896996973273110),(1917,1139548160853319905),(1919,17678280272726256659062871672742953437620349178842547730325533),(1921,9150296695277598810167),(1923,77380587633869427754934486),(1924,3023169),(1925,9076843046387410321519),(1926,14094443003379419758654),(1927,138550679609398),(1928,5192923324204827124070255403728948),(1929,125356405858356),(1931,74962182511230070920511590),(1934,1085493418036633764),(1935,14905446628856040898589),(1936,8781695141206379774087),(1937,495453140528119846),(1938,74962293160180313788874872),(1939,8523220018653901873302),(1940,1153054010859167904),(1941,8080394567646874599564),(1942,12986944719391476154397),(1943,4169401061503622692881),(1944,837766848812695697),(1946,9150661540731674001528),(1948,1441187618040913952),(1949,864778549764063296),(1950,14093821435703147896863),(1951,75264487748623468070289505),(1952,136904633532470),(1954,74357461319989076585472166),(1955,963883583378350223),(1956,591805161882311353947127013526),(1959,9187527987483609169974),(1960,9187527997933532913716),(1962,136902083084340),(1963,16710631476),(1965,261360786008815655985687623694267218993184),(1966,126455917625429),(1967,851279296895164548),(1968,1031444175731146949),(1969,9150287688079015387221),(1970,68010121075103512023670824),(1971,9150296695277598728215),(1972,9150666049822886010953),(1973,8560320698774204096645),(1974,74357498236005667501695111),(1975,136353669611573),(1976,8855247895680609230900),(1978,237502095745118),(1980,74357793388417197140197542),(1982,125354794983452),(1983,42540427911505465924779328036943560866),(1984,633901773564567400001813487778),(1986,136352327442496),(1987,9445872508947844579485),(1988,106690655276233193636855816),(1989,76473745681695617137934504),(1990,71335183677961894102442152),(1991,139104060399804),(1992,31133418915280305019871273),(1994,16711606324),(1995,4543705440765166829207185300815913),(1997,136905304703030),(1998,512560070679870683213390626860),(2000,9445872513900076630225),(2001,1044961022799061125),(2002,75264081699513687138377782),(2003,140752589553821),(2004,75264155477481682270593076),(2005,111229919670200760267186217),(2006,42041541452770861791971978035911262340),(2007,42041541452770861791971978035911262343),(2008,42041541452770861791971978035911262355),(2011,1139547610023592095),(2015,77380587588826834210087126),(2016,139104060465340),(2017,207262304362518),(2021,194070312574998),(2022,6973414252596089569312),(2023,1031441426817859781),(2024,14094443002825301090366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c340718221100d 0x23144f78bf503fa 0xe5472285c30e36 0x16d430d866719ae) (w 0x16c04d8e0511ea 0x1d0c00d88a30706 0x28841d886fd0132 0x27437f88471472)) (q (w 0x184702891f0c2a 0x3c400d80951356 0x1c6a00dc0b700c2 0x387c5a289e30b7e) (w 0xfec20087eb1906 0x1b6427e84fb11c2 0xc9c28b86cb0da2 0x16d438680f114ae))) (q (q (w 0x16c04d806105de 0x26620085c6812b 0x2761ed8e1f1689 0xaec18c8c7b11b9) (w 0xd3404e88d5120a 0x1bfc42887cb0236 0x10047b08efb02c2 0x1b4436c84fd09f6)) (q (w 0x3c452b85170d96 0x7f404c409d8b6a 0x25404e80608133 0x2dc00d809b00b6) (w 0x187c11a844e8037 0x6e00d809b00b6 0x16e394873112f5 0x2694030c3351835)))) (q (q (q (w 0xc3c4bc40958036 0x27600d89a48137 0x15bc4b9809b12d1 0x2d6c3768ed88137) (w 0x2e658b8706816f 0x27f208dc01b134a 0x279c4db89291f22 0x2ee41878926826b)) (q (w 0x55e28c891f1246 0x55c05b8f97127d 0x26d42b7834a82af 0x55c4d789ab1232) (w 0x6c08d81350e52 0xc8c5d24095812a 0x2e9a04ac095013a 0x3d5c04a8645066a))) (q (q (w 0x1f4a08dc0950c8a 0x26446bc40b7816e 0x2dc49f893b121e 0x3d3a05bca3f0236) (w 0xc8c34e80b716e6 0x25604a86450c86 0x110a05bc01b11f5 0x2fdc4b8411b8fae)) (q (w 0x55e00d897b026b 0x6c47d86ed1101 0x117c2ca41618e5e 0x16cc36881bd061a) (w 0x3a4c7df8f070b52 0x5ac39588fa82d7 0x2540b0801b0a32 0x190c1858b1282c3))))) (q (q (q (q (w 0x2c5c71d8b6f125e 0x5844a3893d0e56 0x14820b0c01b012a 0x279c193897b1af2) (w 0x6c0b08a67081e 0x33120dbc161065e 0xcbc0b041c78972 0x6dc00d89fd03db)) (q (w 0x6c0f689b6836f 0x2eec0ab41b7836e 0x6c0db81610776 0x584197816105c2) (w 0x1ee475e872082af 0x372c26184bb0cba 0x20e443081dd0d4a 0x1a041138aed103e))) (q (q (w 0x25ec76b8a0d0576 0x26dc4f9892913fa 0x1ccc397899f140a 0x6c0db81570e56) (w 0x331421d8d8282af 0x288451c878d165a 0x394c3e087c50972 0x205477f8c670b46)) (q (w 0x6a43068edf050e 0x2424502899f0ade 0x148400d89071156 0x24a44f9832712f6) (w 0x6c4db809d0036 0x50c2a887ba82c3 0xadc739874b048a 0x2cdc41e8799006e)))) (q (q (q (w 0x1a1c1ae83511442 0x2a2c40688111026 0x13240d485a3171e 0x183415d8bd70ade) (w 0x22ac4838b00806f 0x27cc502899f006e 0x2c020a1c01b141a 0xc9c4bd41b78036)) (q (w 0x6dc00d89290286 0x279c0b0801b13e6 0x1d0a0a1c01b136e 0x2760a1809d064e) (w 0x145a0b0c28d01b1 0x15c59c81b787c6 0x66c0e288890996 0x183407b838301fe))) (q (q (w 0x6c4db892913e6 0x103456041ed8ade 0x18342d18b3b101a 0x2b04406420d8ade) (w 0x3ce478f83be842f 0x2be40f88520845b 0x3af411687c11442 0x85c63387b908ba)) (q (w 0x79410684b90982 0x24a40d4856f03d6 0x7964cf8a0513e6 0x168c63382ab038d) (w 0x29ec11e8d831e5a 0x1f143e48a390f1a 0x71e0d4860d0f82 0x319c3dc8ebd0459)))))) (q (q (q (q (q (w 0x83425c84c1042e 0x71c1f481a90ade 0x27cc502899f03ca 0x71e0d4856f1252) (w 0x3ac20f2c3950a41 0x15bc11687511b0a 0x2b43b541eb8352 0x1f043e48af914f6)) (q (w 0x79418c896103d6 0x172c0e3805500a6 0x15bc4948a05133e 0x55c0f688ab0352) (w 0x2dc4a3801b136e 0x50c04e869d00b6 0x55a04ec01b13ce 0x2b604e87291bc6))) (q (q (w 0x2de0d481ab10cd 0x22520a1c0eb129d 0x250449a8037806e 0x2a2a0e3cd690dda) (w 0x7ae45281a906b2 0x15bc0e389ad127a 0x20542d141c79a4a 0x224c48884c90352)) (q (w 0xc8c0e38ee3124e 0x55c04e80ad0286 0x50e04e832f0ade 0x277419786ed1275) (w 0x50e04e8143038f 0x2720f6ca430f81 0xe54488420d838e 0x1c6c24380d4842f)))) (q (q (q (w 0x31fc28b86d10db2 0x2c4a116c0f70706 0x19fc5ba83950dda 0x13242b7870507ce) (w 0x19fc1ca8b748463 0x1c1419183e712b2 0x15bc36a84c90462 0x8c6703822d1a4a)) (q (w 0x8b411882bb1a49 0x15bc37681ea845b 0xc8c4a6895e83d7 0x7ae0f588a90e0a) (w 0x24f44a080371289 0x35a45c6822d03d6 0xdc3e9890e806f 0x2b4106832f02ae))) (q (q (w 0xcbc51f809d0286 0xcbc0304037813a 0xd8201bc037013a 0x18601b81570a32) (w 0x27601b851902d5 0x2eec4bd83bb1349 0x27401b80610036 0x23ac77480b2813b)) (q (w 0x694467888900fa 0x66c00f88ab033a 0x1b5436580f11212 0x300c475401f94ae) (w 0x295c36a86cb004e 0x4f407d8cde80fb 0x290c46781bd00fa 0x258400f83c30f82))))) (q (q (q (q (w 0x3c418c81e50a2e 0xaec324890902ae 0x1cbc506873312f6 0x6c0308929013a) (w 0xdc2cb8035006e 0x18ac2f3401f82ae 0x1a3c6184035883e 0x27615d88ee806f)) (q (w 0x2eda056c6270bc1 0x2ce4be88d110ae 0x16d42f182050605 0x1b9449f867f127a) (w 0x1cd44a28a2b0e42 0x289c49d41438726 0x1f045128a390286 0x24fa0a1c35f1426))) (q (q (w 0x28e4181820b132e 0x24f41df87c1144a 0xcd449783950dca 0xcbc5898337121e) (w 0xcd4497835f0352 0x3ec7764157865e 0x8140268309044a 0x24f42da85e10bc6)) (q (w 0x1c8437285670cfe 0x1f045128a39151e 0xaec54883bd127e 0x1cd40de8945072a) (w 0x50c45a81571276 0x25244878b1306be 0xcd43808895125e 0xcbc1918705066e)))) (q (q (q (w 0x5ae1038e8e8287 0x1c9415182a51809 0x2ea42f1867f068e 0x337458c80fb040a) (w 0x23444ff85b5037a 0x1c0437489f513d2 0x28e4376869d0e0a 0xef43e08a251d36)) (q (w 0x7ae0a188570576 0x178c2b3867f15ad 0x2c6407d820511a6 0x1bbc0ce89cb19ba) (w 0x22b44ff89db0b6a 0x28dc382870113ea 0x215c1de87c1144a 0x289474d81eb0dd2))) (q (q (w 0xaec1de86ed0f82 0x283a0f5c14310ae 0x7ac37489e90e6a 0x1ba449541eb8286) (w 0x7ae0a1833703d6 0x83628b83150a1d 0x7aa116c58717bd 0x50c1918bad072a)) (q (w 0x8c63098e6483d7 0x50c19a86e90165 0x6ac2d140b383d6 0x14cc2c5842e846b) (w 0x134112425b8a62 0x2fba133c5e30bc2 0x54a134c6c70d9a 0x624060834302de))))))) (q (q (q (q (q (q (w 0x13d2136c7190313 0x9be23184691066 0x9bc2758d5b1f41 0x2724146c4fb0e12) (w 0xf0c78486a8851f 0x255434082bf072a 0x25b44eb887d13a2 0x3e8474186f30dea)) (q (w 0x195c25b8dd509d6 0x3bec4c642978e2a 0x24ca137c4f504de 0xe1a155c70908c6) (w 0x380c1a185c505ea 0x112422687191f42 0x9b4298852f0d92 0x1c2423184ff1bce))) (q (q (w 0x16b40e485a909d6 0x14bc005842e856b 0x1c641a1818902a6 0x16b46c08de682a7) (w 0x9b40aa41898e12 0x379c0a9c1530dee 0x1c24234815284db 0x6246f38d8f0b5a)) (q (w 0xa5c1e7871882a7 0x27620c4c4ed0336 0x16b43848189056a 0x29bc370801d0b52) (w 0x1bb419789388313 0x3bec14bc9d9139e 0x7440c484f504da 0x11a400e86e10392)))) (q (q (q (w 0x16a42d6870908c6 0x74413741899b1e 0x16b4384846308d2 0x6c4b6426d8b52) (w 0xd0c0b6426f92d6 0x1c2427d85110a96 0x246c15d8a5a82db 0x25ac6e986351382)) (q (w 0x1ad41e78fa1138e 0x16b40cd85a90e0e 0xad638c834d0e2a 0x15f4083840f030d) (w 0x254c4e0813f0742 0x1b2c37a86f10a96 0x26ec4d389c9056a 0x9b438c816d1182))) (q (q (w 0x16b40cd870902a6 0xe1a0a9c1891b1e 0x380c38c83cf14b2 0x5b6275870908c6) (w 0x246c3e386110191 0xafc064c32b078a 0x66c1e7896b070e 0x5bc0b6834d10f6)) (q (w 0x12dc2d6854b0686 0x624276828d138e 0x54c27584631c06 0x1c5432b87190b52) (w 0x86c4e0416d8e12 0x17dc4a98d0d1236 0x39fc57388450c22 0x32444f89c7126e))))) (q (q (q (q (w 0x29bc0e48add057e 0x13fc74189bb051e 0xd3432b816d0d96 0x1c2438c87151f42) (w 0x12dc2d6819b0b2e 0x271c6c788c110f6 0x54c27584ed051a 0xeaa064c1890b52)) (q (w 0xdec38e41538546 0x7449c416d8cde 0x743f4416f926e 0x1bb44e741878036) (w 0x86e20c852c8313 0x2682136c5831c01 0x9ec756428d8dc2 0x160c10d428f8b86))) (q (q (w 0xad667a83de8437 0x365a15bc5831a45 0x10ba164ccbd003a 0x2582168c4a1001e) (w 0x1b844a342d58dc2 0xb8602b8bd085bb 0xc2649b83351edd 0xcd418482dd0dde)) (q (w 0xf6c42c430b8a0e 0x365c007801308e2 0x13d2186c4e71bea 0xc34184821d1652) (w 0x39c42d68da10afe 0xc9c0e987330616 0xc2e37789c88613 0x365a186c57f0191)))) (q (q (q (w 0x21ac1ed850f0dc2 0x4c23883df066a 0xc345f08009001e 0x1ccc0e98309056e) (w 0xc263708d1c856f 0x14bc29985410b21 0xc5e2fc8ea6862b 0x251a192c7430e39)) (q (w 0x1b449a433b9eae 0x3d84287433d90de 0xd0e07b8abc867f 0xd161ee83df0a59) (w 0x1f521b0c7351bc5 0x1b843f443698dda 0x255400e895286eb 0xdee26683ec86ef))) (q (q (w 0xde63cf882d06f1 0x17121c3c359176d 0xd6c5db43ab8c3a 0xebe15c83c0875b) (w 0xae402b8b230479 0xeee1ad83bc876b 0xf0600e801b1379 0xf3e49c801b02dd)) (q (w 0x202a1ecc62d1ac9 0x1c006832f0dd2 0x397448683ed8022 0x4434087ef0c72) (w 0x2084402800d000e 0x1c00883370646 0x3a6a20bc1df001a 0x200c40283951c92)))))) (q (q (q (q (q (w 0xcdc19183e11042 0x1c00887eb03be 0x200a20bc417001a 0x3400380110646) (w 0xcbc376880a8873 0x4400680070877 0x76c79f8ba88887 0x185c0ee444984ae)) (q (w 0x112440286811d36 0x3400380110992 0x11264828613072a 0x20f411d8be30bad) (w 0x3a6c3d9878f103e 0x374c40286810416 0x23e422488f50e56 0x241430982bb0886))) (q (q (w 0xcdc1f08439072a 0x110e008800d000e 0x110c72e862d06d1 0xfb4486832f1016) (w 0x443f584170fca 0x1a321f6c00d000e 0x242220bce9b19c2 0x44003800d0876)) (q (w 0x199c374890c8877 0x10ec47c862d0b86 0xcbc40581df03b2 0x44003800d1212) (w 0x10ee19b890883b3 0xe5421d8a9307c1 0x1c00687eb0872 0x24240ec89050022)))) (q (q (q (w 0x76c3138f788873 0x10ee378825703be 0x184221c61d1aed 0x243400e87e90876) (w 0x23f437883370dd2 0xcbc40581d90872 0x76c48483ed11e2 0x1c008825703be)) (q (w 0x199c6a641d9801a 0x77e1ca880283b7 0x340c386dd1219 0x61e0ec80070022) (w 0x1fa43718b1d11b1 0x3400380110fe2 0x61e0ec81870dc2 0x347a0ecc6730b8d))) (q (q (w 0xcd404641a7834e 0x34003801104af 0x1e0c38a03030e 0x2682006ce4f0bd5) (w 0x1a0447740118dba 0x174c20a85d087db 0x10e61d087f6882b 0x16ca21dc6f10885)) (q (w 0x16b2221cc3502ea 0x1bcc29644498afe 0x113e08c8aea889b 0x202c07c832b07c1) (w 0x1f9430788050dc6 0x268440186f701f6 0x386c1a2852f1d1a 0x1c1ef83dd089a))))) (q (q (q (q (w 0xda430e880481f3 0xcdc40583e10696 0x21ac3958707065e 0x47c29588030dc2) (w 0x1fa4230846708da 0x159c00383db10b2 0x14cc379828c88b3 0x68440b80f908b2)) (q (w 0xf7c1ee844f117a 0x1c1ed88590fd2 0xf74226801081f3 0x3e43f6800707be) (w 0x46379801088b3 0x219222dc6e70fd1 0x47c4018a8f1b66 0x159c008853301f6))) (q (q (w 0xf7407c87ed08b2 0x14ca008c00707be 0x3e600383df07ba 0x1bcc4d08e0906e9) (w 0x6a476d8afd01f2 0x11b40088e690346 0x1464003846108ce 0x3e637d81de8023)) (q (w 0x39bc38e8f2706e5 0x541ac880a83bf 0x1fa200ace091816 0x1c1ed86e110b2) (w 0xaec19b83e088b3 0x21ac66f87c10786 0x3ec08f880308b2 0x441ef83dd0a66)))) (q (q (q (w 0x1c236846708c2 0xefc00a837488df 0x2b2400ac8650f96 0x1bcc37b89a1100a) (w 0x441ed856708de 0x245c5644375800e 0xf6c00a8de888df 0x21aa008c0070022)) (q (w 0x200c40280110de6 0xdd41a286fb0dee 0x1c236846708c2 0xe6457e85328023) (w 0xf7c1ee801101f2 0x200a008c519000e 0x146408f8afd0742 0x20142fb8ea2802b))) (q (q (w 0x14cc37986f71342 0x5400383df07ba 0xf7400a852f0ace 0xa7c34c4015800e) (w 0x1fa207cc5e70bc2 0x10521bac7d50dd6 0x3dd2238c7e70fa2 0xc7464144758f6e)) (q (w 0x118423684670022 0x245c3914011800e 0xf7429980fb063b 0x200c379801507be) (w 0xd12008c0070022 0x1c37980110ace 0x4422c89a08023 0x11663138cf0802b)))))))) (q (q (q (q (q (q (q (w 0x1fb2096c0070259 0x5409682c908b6 0x1c233846108da 0x11663788458825b) (w 0xa042e38279178d 0x161c0de809688b7 0x11f62c18dea88ef 0x144a248c57f1bd5)) (q (w 0x2c341ea449381de 0x1b242988deb0226 0x106c67b44998daa 0x6ac3d844a98c4e) (w 0x14762b687b889a3 0x1d5201bc425006d 0x1486128827104fa 0x129e05884a7014d))) (q (q (w 0x2e62295c58902a9 0xeea2a3c20b081e 0x12e453043bb8576 0xb428945618ada) (w 0x14b22b4c4f90062 0x165637b85e1095e 0x16be25584af0a5d 0x10f621e8cb30b39)) (q (w 0x2f022decf6d19e1 0x5da2dfc6f7084a 0x33fa2e6c0bb0182 0x6c415045cf89fa) (w 0x5e41c481808543 0x175e2bf81548713 0x176626c87350b51 0x3d821d5c5b50755)))) (q (q (q (w 0x10046f645f18b12 0x180e31c8e5c8bfb 0xc03487870865 0x182650d81fe8867) (w 0x24ac10585090a49 0x183620781070afa 0x1e72310c1a11bb9 0xcf2315cf3919c6)) (q (w 0x106400446358356 0xbac022463d9972 0x1bdc77380351016 0x1f8c2da8e0f1d02) (w 0xd62f689991ee2 0x129402480c50569 0x2ea407c85af0b2a 0x107c3798d590b6a))) (q (q (w 0x117c25284a8808b 0x29a2056c0ad01f2 0x2364022893d0c0e 0x3164a385ed0d3a) (w 0x31449f85fb14d1 0x1bcc383872b1276 0x1a740b78035128e 0x2a7c28840358bda)) (q (w 0xad6283855d018b 0x24b2175c6e51279 0xfec28b44a98646 0x3ca476e85ac8c83) (w 0x3edc28d8f108c8b 0x1912323c1bd0e56 0x18cc1754645837a 0x139c26d8c688cbb))))) (q (q (q (q (w 0x36f45d089388ccb 0x82c322862d116a 0xc8c4968337121e 0x16b233dcdd3127e) (w 0x2bdc5ee819b0ace 0x243c10582bb072a 0x24fc191892d066e 0x18b44a285ed1ba6)) (q (w 0xcea346c6fd0676 0x1284297433b8dfa 0x160c6d085a90262 0x197c16f88648d27) (w 0x17ec15d8a2b17ba 0x2504498867b128a 0x24fc19b890f0416 0x1c1c37989391ba6))) (q (q (w 0x24bc191892d072a 0x2f7216fc68d066a 0x191c2fd88b50afa 0x252447b816f128a) (w 0x24bc49c839505be 0x1a3438383350de6 0x24fc496890f0416 0xb7e6e98323066e)) (q (w 0x21943db8ec514d1 0x251437e83951456 0xb7c39c892f0e6a 0xca40c046479626) (w 0x1cc432807b0f96 0x36c2b3813d151e 0x561ca801519f2 0x2041ff845b0711)))) (q (q (q (w 0x31a400a80e700e7 0xaec2da88d90bae 0x560e4892f121e 0x602040c4631b59) (w 0x32a401585c31b2a 0x4bc00880811686 0x109400a81190226 0x1ce46f8882119e2)) (q (w 0xcdc3788735128a 0x2c4c30e83230b6a 0x191c49f81430392 0x99a00ac2df0e56) (w 0x170c255867d04a2 0x2d0c1fc8ca9085a 0x142da85bd0096 0x1732039c5b500e6))) (q (q (w 0x170c24388af1b2a 0x202c06086090756 0x16f4097804b00e6 0xcdc37887390e6a) (w 0x72430e83230b6a 0x1cac323893f0286 0x10b2039c01505be 0x300c678844b161e)) (q (w 0x115425280f88103 0x202c13a842304ce 0x4f407580db0806 0x1bc439a8b430102) (w 0x187419185b5066e 0x191c49f81430392 0x1cc00a82df0e56 0x134128843a8103)))))) (q (q (q (q (q (w 0xfc4243842d1d5a 0x30622f85b50c3a 0x3e40608be51aa1 0xb7c39a808108be) (w 0x16d430e83370de2 0x5600a8647127e 0x540738fa30279 0x16d40a181c900e6)) (q (w 0x1cac323893f0c3a 0x1b944a4401585be 0x1792040c72b00e7 0x4dc01940c19ac2) (w 0x50e00a82ea8067 0x1b2c3798d6f02dd 0x50c4a4872b0e0e 0x5bc742801e84eb))) (q (q (w 0x4ec01942df9272 0x121c24584830b66 0xce38c87150402 0x159c43782b904a9) (w 0x16cc2d4819b03a2 0x24b41ca86fd14d2 0x2524395833b0646 0x8147e884408277)) (q (w 0x1f1465f8a39166e 0x18840d080570f82 0x19943218c2710de 0x2dfc09d84b709ca) (w 0x1bf453485ed126a 0x2a1445a8cad126e 0xe5413a87030da2 0xc3463480330676)))) (q (q (q (w 0x1cac19b82df0d26 0x2524191892d002a 0x24fc4ca80c08277 0xe5409d88210c72) (w 0x1a4c63480330d9e 0x5449e82df061a 0xc8c496833b04ea 0x25243958a69066e)) (q (w 0x5449e86e50dfa 0x15c66784a88067 0x18e449f8991126a 0x243c00a893d0c46) (w 0x1bac49b413b866e 0x9d60e88ef08403 0x3e9c38e827f0109 0x101c272866d091a))) (q (q (w 0xc342c1860318d2 0x9d4019801502de 0xce0a189490e56 0x24e4365813b0e0d) (w 0x87409b8abd0a22 0x9d443782b90066 0x25243958a690676 0x31a2019c6fd0286)) (q (w 0x36847d08b290e12 0x546fe81370b66 0xcc0a189490e56 0xce00a893d0402) (w 0x4ee00a82011279 0x1d7a0a1cd8d1bf9 0x12dc45a8a1d0726 0x16b42d481bd0392))))) (q (q (q (q (w 0xaec0a189490cb2 0x1bf45348f570c0e 0x25140198015127a 0x4ee09d8323125a) (w 0x24fa0a1c1131015 0x29c402b871706c2 0x24d2194c90f0572 0x2c4c0d083291b32)) (q (w 0x16c445a886f1eae 0x5409d83370c8a 0x4740a140338066 0x24f404080328277) (w 0x12c4054015802a 0xce36a84fd0b7a 0x44419b86f10a22 0x12441e800c8103))) (q (q (w 0x196440587fd0096 0x252436a84fd0a3e 0x24d403085110992 0x17b43118627128a) (w 0x1bc407d893d0102 0x4ec49c8571066e 0x5449d87ff116a 0x16f46e08e94801b)) (q (w 0x356430e85b50066 0x24ec088813b001a 0x3619b86f1002a 0x3a1421640339ade) (w 0x13e42de83e70956 0x24ec19180330daa 0xc19b86f1002a 0xb7c0394033801a)))) (q (q (q (w 0xcc30e893d157a 0x24ba006c337001a 0xe5406040338376 0x29a47ab80498d02) (w 0x1c62030cb130dfa 0x22540d48aff069a 0x2c9436386cb1c0e 0x3d5c03089450e52)) (q (w 0x5419b80951276 0x25240b785b90b96 0x1bf4534820b0a32 0x20615d8d3c80e7) (w 0x243a04ac1191169 0x265404e80c1866e 0x141c0b78603128a 0x24b204ec949126a))) (q (q (w 0x1f042c98cdf0622 0xe6447783c30cfe 0x2d4472c411181f6 0x243c437806f08aa) (w 0x14cc08882bb057e 0x189c20f80ad0daa 0x251437985b9013a 0x24d4283816f0c06)) (q (w 0x1be1cc85751292 0x265456b82bb0181 0x1bc49e8633008a 0x180c4a288d90732) (w 0x252449a850702de 0xcd449781a30aea 0x1b5408c853280df 0x276379841f1042))))))) (q (q (q (q (q (q (w 0x28e404e8a2b127d 0xbfc1ca83c30f82 0x180c4a282bb0456 0x2daa060c94902de) (w 0x12f420a87d10ad6 0x28e441e81dd098a 0x24c43e087c715da 0x251401a801d1282)) (q (w 0x24d4283816f0c06 0x2b7c18941119292 0x174c2e882050816 0x9ac3158b6a8287) (w 0x20e40ee86a5098a 0x2504498814315da 0x2bdc1c7838b0de6 0x251415d83c5006a))) (q (q (w 0x9ae4a4816f0c06 0x9ac42f881d0285 0x265457b838b0222 0xaec01a86f3127e) (w 0x3044968129128a 0x1bc45a89350c06 0x4464a4850702de 0x2a0c02286d50159)) (q (w 0x4a40888627083e 0x1bcc46c80c1125a 0x24d4283816f0c06 0x30603788b51292) (w 0x11c2088c3951ac1 0x2032094c553093a 0xe542a6812919ce 0x24c449f89950222)))) (q (q (q (w 0x251401a801d1282 0x243c190892d0c06 0x141c0b789350182 0x19443741119292) (w 0x48c7978c690022 0x2b5467685670b12 0x2b436a852d0a66 0xe54088841f008a)) (q (w 0x243c190863f125a 0x251437988d90182 0x24d4283816f0c06 0x11603788b51292) (w 0x82c546856717b9 0x39c1ca893f0022 0x24b404e890f01b6 0x21bc19b81191612))) (q (q (w 0x6a40d588950646 0x251401a80450336 0x24d4283816f0c06 0x4603788b51292) (w 0x24bc3968f510e0d 0x141c0b786f30022 0x24ea008c9351292 0x460088035802a)) (q (w 0x234a022c7291649 0x15bc45a89390232 0x17ec5ee88ef0ace 0xe544a289950576) (w 0x24fc10580151276 0x24e4039893c80cb 0x24fc032860311ee 0x4449b89351292))))) (q (q (q (q (w 0x196589892f121e 0x952037ccc70f81 0x22d414888950352 0x24dc46c856f199a) (w 0x5449d8b13072a 0x1fc4a282bb126a 0x32039c9490022 0x1cc49c8caf025e)) (q (w 0x24dc49a892f00ca 0x4619a890f0022 0x42032c88f11bd 0x23dc4a24011866e) (w 0x14640b7801f0452 0x1ce00884351292 0x184c04ec2bb1cc5 0x1ca45898395128a))) (q (q (w 0x35646e98f570cfe 0x243c00f8073127e 0x5bc2b78011086a 0x1ce19b89490a32) (w 0x159c2ba809511a5 0x49c0918344812b 0x35bc09d40ad99f2 0x1cc49c80c189f2)) (q (w 0x25144ca809c8223 0xe64231840511ee 0x165c21a88b50b22 0x18044a48335125e) (w 0x4419b890f127e 0x2c4c1a6824c813b 0x2512094c729186a 0x3d8449e812900c2)))) (q (q (q (w 0x24fc04e858918d2 0x35bc06f880b0856 0x14cc6e38abd0a1e 0x13e404a811111a6) (w 0x24bc0d48337121e 0x24e43798949066a 0x772030c89500e6 0x18044a289950992)) (q (w 0x23dc7894095927e 0xcdc03089371292 0x26542648080813b 0x24fc300809d128a) (w 0x24bc0d48337121e 0x24dc2ab8011066a 0x34f2040c89500c2 0x184c26482bb1f52))) (q (q (w 0x155c040807f128a 0x24bc0d48061126e 0x444a48895066a 0x24da030c337121e) (w 0x19fc6ac8f131c12 0x18403989391a7a 0x132419b890f0c26 0x8a040c011128a)) (q (w 0x16d430e80ad016a 0x16745bf85671ba6 0x210459b8a7b087a 0x24dc7d481dd1076) (w 0x68c45a8e090232 0x252446c80810336 0x1cc49c86f3086a 0x44264861300c2)))))) (q (q (q (q (q (w 0xcdc48789450576 0x1c942cd83c28103 0x28e4191892d072a 0x77442188390f96) (w 0xaec00884c90c26 0x80204ec337121e 0x1cc49c81119c12 0x19fc6ac893d00c2)) (q (w 0x1fc4a28081013a 0x2c4a040c33b1292 0x464297840b196a 0x24fc30080731272) (w 0x4419b890f0102 0x2742b3834a813b 0x23bc57688b51626 0x265404a82bb1072))) (q (q (w 0xcdc48788f7128a 0x20449f89490022 0x182008c335125e 0x24e4008893d0222) (w 0x16ca008c03500e6 0x1b744a44035839a 0x1ce373801080c3 0x20611c83010e45)) (q (w 0x2db204ac335128d 0x1362f085e3009a 0x3e0204ec3cf00c1 0x5da088c2c71096) (w 0x150c36d41298292 0x2fe05d80bf0a62 0x16d437b84f90a22 0xde37b8036825f)))) (q (q (q (w 0x3d840a1c6691af5 0x202c097803718d2 0x243c4a28e8103f2 0x85430a860f0b6a) (w 0x310c6a785ed126a 0x5de6d8806082df 0x1b6c34c825905d9 0x10ac2a185eb0256)) (q (w 0x1bdc27c82491bd6 0x4ac586880a8257 0xcfc2da84f9025e 0x2c3409d412b89f2) (w 0x1bdc27c812b1b8e 0x4bc7b081768257 0xdc34e85cb0b72 0x186c74081f91016))) (q (q (w 0x144a0bbc5b50256 0x13e406f812f1ec2 0x7e636e8a48839b 0x4ec0e68ceb08d9) (w 0x13e446c84011ec2 0x186c10641cd8dee 0x186c01b8177039a 0x16e40fc40378256)) (q (w 0x34e4497412b8d3a 0x15c43780a7039e 0x82c0f0881b0472 0x24b414785c31f1a) (w 0x126401f840b008e 0x236473c852f0bba 0x243c01b893f02de 0x24d4200813b0256))))) (q (q (q (q (w 0x3954497417787ea 0x1c6c4198731069a 0x29ec2cf82b51292 0x1bfc428884f0f96) (w 0x141c2888a9f033e 0x150c49d88b5039b 0x5dc2b3857f0b12 0xfd40b784f90256)) (q (w 0xb4429741779ec2 0x170c7568cc10946 0x4ac6e385af0d92 0x13e40bb84690276) (w 0xfd41fd8401006e 0x170c12386be8257 0x16e42d784a103f2 0x14bc24c812b0d3a))) (q (q (w 0x3f320bbc4010276 0x225449d871b0352 0x5bc704809f0e12 0x294c566839500c2) (w 0x7e47b0812b0456 0x2b62030c69d0b72 0x225449782a90352 0x292470481ad0d7e)) (q (w 0x22d41d086dd1292 0x162c251892d1276 0x5dc37d85670b06 0x4ec0308dc70b5e) (w 0x100434e85b909f2 0x1692030c12b07ea 0x13e429640d181a2 0x100427c84928257)))) (q (q (q (w 0x5de37d8d2e8277 0x6b6379811902a9 0x1c92095c6f30255 0x31a20e7c5750732) (w 0x4420fcc5890b16 0x353c1e741118e62 0xc243868011128e 0x8063868011128e)) (q (w 0x16d430f829f0bcd 0x1a5c34c86f7083e 0x91e0348d34842b 0x123a124c45f1b15) (w 0x80462142558e62 0x8063868011128e 0x8fa135c5650e45 0x9fc044428f80b2))) (q (q (w 0xad61d087ac84ff 0x195215fc42b1b71 0x29240e642c781de 0x1c2436f8d31128a) (w 0x24d4621850f1ec2 0x67c36e89490402 0x15fc0fc893b116a 0x382444a816f0ace)) (q (w 0x310c2878f6107f6 0x18c403041cd89f2 0x17441058995121e 0xdc49f816f0baa) (w 0x102c76080619886 0x7342ee852f125a 0x5bc06084f90a1e 0x13240cf8a64839b))))))))) (q (q (q (q (q (q (q (q (w 0x160c2c5893b116a 0x37a401941f98ace 0xe2c1d088b5032e 0x174440f88610e42) (w 0x7e4297840b095a 0xce49f8945132a 0x82c2e08631121d 0x24fc0b785d500c2)) (q (w 0x1b744a48667006e 0x14bc2058ec11886 0x1bec49680330d92 0x22540e684f91b8e) (w 0x252410089351c12 0x5bc62180370dba 0xe8451140338182 0xcc2b3858b116a))) (q (q (w 0x7346e386fb125a 0xce0b780c109f2 0x2b1a01bc0eb15d1 0x312030c895153e) (w 0x5449d81570a0e 0x13e401989470022 0x30632e80108067 0x35d446980bb07b9)) (q (w 0x2d446ed40bb8256 0xbc2a540c58aea 0x3f0c37f402f8a1e 0xb3c1b58b8682df) (w 0x2ec55e41cd858a 0x21205dc4f91ade 0x25720fcca1f05f6 0xe546ab4201872a)))) (q (q (q (w 0x2bc0e28088858b 0xa8c34c40898156 0xac244840285bf 0x3cf45cf8bd88623) (w 0xc8619b892a8627 0x9ce1a082730529 0x6cc16783a30c9d 0xca630a86fe852b)) (q (w 0x198a19dcc2b0919 0x276a1a0c7671052 0x1b845084345908a 0xdae09687ee86c3) (w 0x2d8a1d1c6e11419 0xffc0ec43cf89fe 0xbf20ecc1fd0012 0x2b5a1c0c1fb0702))) (q (q (w 0x1b8448d44078afa 0x10ee370896a882b 0x10f648d801d1239 0x1702220cc271865) (w 0x1ba44ed444b9ec2 0x11c63748a1088b7 0x123e4e4801d13b1 0x3d8422586770755)) (q (w 0x35421d5c61d0b6a 0x119a225c48b0912 0x22d2233c0df01de 0x122e1af835b00c2) (w 0x170a249c4e108ad 0x6b224ec6670c5e 0x7145cb41ad8b12 0x13163958dfa8953))))) (q (q (q (q (w 0x1242270c72b0b75 0x1cac6fe449189fe 0x6d639881b48a97 0x17f21bcc64b06f1) (w 0x10942ca40f581ea 0x2b637b80ac8aa7 0x1d321a0c64b0681 0x17e415345658366)) (q (w 0x15862068560854f 0x395a0e5c1cb0399 0x371c5fe41cd88e6 0x3fe07b80fe88e7) (w 0x196a2b5c6130cc1 0x8ac1bd45718c0a 0x24ac3088a0e86f7 0xe2413c81808b2b))) (q (q (w 0xa041c44279940e 0x285c468459b915e 0x50e1f881428b3b 0x1afc2f1829304cd) (w 0x35e2c080d68527 0x16c64fa860b1255 0xdaa25ac4d90969 0x185449545bb8012)) (q (w 0x15d415a45cd9372 0x273c00e89be856b 0x175e37489fe8bab 0x17122f2c3830301) (w 0x201a2f3c61f07f2 0x1c722fec113023a 0x104c14946058e5e 0x1bdc2f081fd03ee)))) (q (q (q (w 0x186c6bd8d4d0b6a 0xa4e3168dbc83ef 0x16b2209c1a51bb9 0x6c4e046098b0a) (w 0xd0c0c2460b803a 0x1b844fe41859382 0x136c2c185aa8687 0x3aac2a08e068c47)) (q (w 0x27f43958da10b5a 0x274400e89c10c16 0x152c0ba84e08a83 0x3aac26984d91d26) (w 0x2ca42a085a70192 0x270430589fd0e56 0x2d6a064c9d1003a 0x241c49f817509c2))) (q (q (w 0x27f439580c90b66 0x274400e89c10c16 0x7c31487068193 0x1314365869d008a) (w 0x1cac06485110a96 0x7430589c113fa 0x2ca422140c993a2 0x2ec55e85831d56)) (q (w 0x1cac18688fd10b2 0xb4422644438192 0x3aac2c1826d0b52 0x27041c18f5c84db) (w 0x72460642d18886 0xb4477286d104da 0x9b6064872b061a 0x27f406486e10309)))))) (q (q (q (q (q (w 0xe6420340c984da 0x24ac00d891a830b 0xb46197801084db 0x27fc3768d5113e9) (w 0x13942408a0f0696 0x36842b38e8b0906 0x258c0de851b0b5a 0xcbc4a483210646)) (q (w 0xd12203c33512fa 0xbec28788ad09f2 0x13942738481185a 0x22b442b8a96868b) (w 0x14444ed80eb1872 0x368474584fb0afe 0x252419a897d0b5a 0x23441918963065e))) (q (q (w 0x222c71f89da8887 0x7442d388ad11a6 0xd1422181c90262 0xc84191896311a2) (w 0xcbc4a4833512fa 0x110e37782d0868b 0xbec0f584070b65 0x252437689f507f6)) (q (w 0x3a2c22189cb065e 0x16740de85810b0e 0x363c46844078b2e 0x27d46e989ff0c1a) (w 0x8ac2cb81eb0dda 0x25241ca84070642 0x105c4ff444d865e 0x12942e185e113ea)))) (q (q (q (w 0x1c14745859b0942 0x1b2c36a84fb0e6a 0x9e42d585ad0902 0x72407582fb0a22) (w 0xc84115832f089a 0x272c1ca84070762 0x105e6018e16880f 0x101e203832f0e8d)) (q (w 0x6f428d8e990b65 0x13860de8608889b 0xcd44b1840712f9 0x13844ed89b90646) (w 0x30e450c4407889a 0x2fa419188d112c6 0x16ca226c40713b6 0xd1455e8541826e))) (q (q (w 0x25245e4844d080e 0x17ec6814345865e 0x1b542e18bb4880f 0x3ac288859b04f2) (w 0x7ac38289490392 0x1ce422189cb065e 0x165c1a28a4f0e6a 0x2d1a0f5c3210456)) (q (w 0x1b8451689cb0802 0x272a13cc1eb1422 0xd163708a2d1afa 0x1a8a1a4c3490c79) (w 0x1f2c1004245848a 0x46470e89da889b 0xcbc1b0458781f6 0x2c9a2cdc74706c3))))) (q (q (q (q (w 0xa74151842d0096 0x33c214ec3470956 0x1a432842a3885a 0x10b615c8cbe80d3) (w 0x1fb22cec33512f9 0x37022f0c06300b2 0x3a2c3f684fb005a 0x115c22984d50846)) (q (w 0xfd46e18d7100d2 0x27fc2cd89cb0286 0x16c42e6892b0bfe 0x1fb226ac5ed0b2a) (w 0x1bfa2cac11d0226 0x1efa158c4d50562 0x17a42f045b1942e 0xbf22e6c1bd027a))) (q (q (w 0x3c42e641fb83f6 0x1b640fd81f88b9b 0x1444013818101fe 0x104c1a688ad05f6) (w 0xae475287c5077a 0x4f41ca85cd1116 0x24ac193897d0f7e 0x2844078832b09aa)) (q (w 0x5ba013c1bd065e 0xc9c4be802701f6 0x284419584d50f7e 0x2b942094027865e) (w 0x6f4486810e81ff 0x295a013c0f1004e 0x1904516416f89f6 0x7e60f58a1101e2)))) (q (q (q (w 0x27a401385b111a1 0x14bc13c859483f7 0x160c4ff87270816 0x7ec4ed84f90b7e) (w 0x24ac26a88d10726 0xc9c195802712fa 0x7ac50880f10f7e 0x27a40b781f91d16)) (q (w 0x7e658e89da804f 0xcac3df81fb8562 0xcbc508832712fa 0x211c510858684f3) (w 0x9c195892b0652 0x9e4468832f1422 0x5a408242799372 0x2845de84970a76))) (q (q (w 0x13442d184450b4a 0x222c72f81ab0572 0x4f40288b0b0bc2 0x1d943ef8a7b04f2) (w 0xca4428884f0f96 0x141c4d18a091372 0xc9c4be892b01e2 0xcbc50884d5004e)) (q (w 0x2c2c03440a18656 0x1a605080f1027a 0x3ec08c8ef713b5 0x9c193897d00d2) (w 0xd144ed40698f7e 0x28403488d10562 0xc9c197897d1422 0x1a6078832b0f7e))))))) (q (q (q (q (q (q (w 0xcbc4be81fb1421 0xcac3df88d1064e 0x14ec2ad851c8143 0x213c53d80d10b46) (w 0x6fc55b40d18dfe 0xe4406884c7097e 0x1f2c53d895d1cda 0xd741a88851109e)) (q (w 0x284426a8cb10dfe 0x9c4d18a09065e 0x24ac15c88ad0336 0x6ec4be81b10656) (w 0x1a405081b91116 0x3952013c1f90f7e 0xd844e5406999fa 0x1b6406a4027804e))) (q (q (w 0xe0c2888aa10da2 0x2dec2cf40a181ee 0x356373859a81a3 0x41600886df128d) (w 0x4120b4c42319dd 0xbec49b41058dca 0x82c79141bf8aaa 0x7ee1fe851683f3)) (q (w 0x348213cc073126d 0xcc13c42b185a6 0x3161cc80c484f3 0x666210806d0331) (w 0x308a1a2c44d10c9 0x3ec3e580610916 0x285c18e8865116a 0x24b42b783950b6e)))) (q (q (q (w 0x25449780110646 0x9e449c80510dfa 0x18603980151276 0x24bc49f899105d1) (w 0x24e400a893b012a 0x1bf4534806104f2 0x312a039c4351626 0x1e4c59b823d1712)) (q (w 0x19fc11888431076 0x1cc30e85b51ab2 0x18400a893b0c26 0x24f404a892f0576) (w 0x1ce37e8a69020a 0x1c3404a87411ba5 0x24f434e80150022 0x38ca174c6fd020a))) (q (q (w 0x6fc2d28c770c6a 0x29ec3c58aed0182 0x2c4c105823b0f22 0x24fc2fd80610576) (w 0x24ec039893505d2 0x2544978011002a 0x176a030c6fd14d2 0x115a0dfc01107ea)) (q (w 0x18425b84cf067a 0x1cc49a80c1037e 0x5449d8105127a 0x21bc19e8e3680c3) (w 0x21943e58201037e 0x24bc00a893b0b6e 0x2c4c13c8939012a 0x1bf453489350182))))) (q (q (q (q (w 0x3061a285b680e7 0x2514008807305d5 0x4f2030c89500c2 0x2a7c49f8ae3001a) (w 0x3e4450b80c1126e 0x4400a893b0dce 0x9e449c8095125e 0x18458986fd14d2)) (q (w 0x164585880a801b 0x30449b886f00c6 0x4400a893b0dce 0x9e449c8095125e) (w 0x4e458986fd14d2 0x82c5a0400d801a 0x55c0064061872a 0x3600880151276))) (q (q (w 0x4604180c70db5 0xb7200ac4b90b45 0xcc04e4073801a 0x344a38073126e) (w 0xce1418c0e801b 0x26ea039c4ad1661 0x128c04b40838dc2 0x2bc053848509e6)) (q (w 0x2bba04ac08b00b2 0x98c24a40978e5e 0x314c1ce8e530b46 0x29ec72a81cf0516) (w 0x211c42787cb1472 0xe640d18ad910a2 0x31e1ca81f8813b 0x4162da861b1a8d)))) (q (q (q (w 0x26fa0abc39b0f29 0x16a20dfc01b0dc2 0x1b744f942798e5e 0xa2e2518c4e8507) (w 0xdaa16ec6ef137d 0x13e42888cad01be 0xbae08e82be85d3 0x272a06ac01d01a9)) (q (w 0x1bbc4e3433d8b36 0xd86374833c868b 0x3704595802d07b1 0x26f21c8c63907ea) (w 0x1ba40f5439d8dde 0x26f400e8a8087fb 0x6c00e89c6888b 0x121619a8548889b))) (q (q (w 0x1214245c3270019 0x1256371800c890b 0x3224bc6e1113d 0x15fc6cc44bf8dd2) (w 0x133e37089bc898f 0x273226ac60b13a1 0x6fc4e743c18782 0x3a845d6800c837f)) (q (w 0x10ac2de82be8a3b 0x3d842e783aa857f 0x154c401812f1d0e 0x187419b84f9057e) (w 0x2eaa215c6f10b6a 0x18742da842b0ad2 0x33c407584168857 0x66c0d4829d112e)))))) (q (q (q (q (q (w 0x254430984c9171e 0x1bc458982ef1726 0x23bc45b85b507ce 0x3e9419b89110576) (w 0x1cb44a5872912be 0x254c21589550ade 0x374c395895716ba 0xf3a20bc61d0a3a)) (q (w 0x944756442b85da 0x134361451d8d32 0x14ee0258196809b 0x25f220bc323082d) (w 0x1cac18645498dd2 0xffe1ff80088ad3 0x1ba42c3c1eb13d1 0x36bc071812c8b3f))) (q (q (w 0x16965698ab6825b 0x105e20b8ba31625 0x14b4299813319e5 0x1bc4410841f0daa) (w 0x16c624f8e3c8b53 0x105a2dfc6e512e1 0x7445044178646 0x29fc59945cd913e)) (q (w 0x2a0a2e7c1a30aea 0xe641da45db8daa 0x1786394845a876b 0x343207cc29d01f1) (w 0xa7c02084550d66 0x105c17f8ba908b2 0x14215429d8b6a 0x33c422f8fae800b)))) (q (q (q (w 0xa7e2da83470d32 0x10ae36a8c0307bd 0x4f46d5805907bd 0x290c4068d4a88b3) (w 0x182651c88748bd3 0x2c6407d82050a6d 0x4741b5453799ba 0x99c1a3829c8c1b)) (q (w 0x16d420b82ff0de2 0x25aa133cdd30c3a 0x13844b6801d003e 0x25bc5268e511ba6) (w 0x12fe19784be868f 0xe8445c83470b0e 0xcd419b8417072a 0x18a6197800c868f))) (q (q (w 0x381c00b842b0279 0x3ec46280eb01c6 0x2c6447288a302d6 0xd641a7835719ba) (w 0x364c4de832f001a 0xbfc01e86f1003a 0x10ae1a6841713c2 0xd644518e090739)) (q (w 0x10ac4e6832f001a 0xaec1e1819b0f6e 0x18a2315c8650f96 0x18740e346358dda) (w 0x18ae48f862b0c7f 0x190e313861d003d 0x105c21588e513dd 0x10ae197800d06b2))))) (q (q (q (q (w 0xf7c22c804b0b79 0x604140802b010e 0x28943e083c30336 0x1b5438d84870856) (w 0x2fcc70385170da2 0x341ac88a301d6 0x744de8643065e 0x105c48f82ff0de2)) (q (w 0x12a443f404b869a 0x4642fe88c50c42 0x33e2215c91f12de 0x228c215802318ea) (w 0xd34197800d06b2 0x66c02589cd0c56 0xaec51287c10786 0x247c4b7807f13ca))) (q (q (w 0x5540048cf88047 0x1c9475685670ce6 0x3de4212867f04a2 0x27742da8ba90bc6) (w 0xcbc58c82050c6a 0x273401186a70c7e 0x105c378862b0096 0x25bc03f89e50576)) (q (w 0x19cc6a84023923e 0x55467c83ff1cd2 0x1bc429b86a7084a 0x12e30e841712de) (w 0x5561028f0b0e49 0x2c621ffc32f0cf1 0x2734025856702aa 0x1bc42da861d07fe)))) (q (q (q (w 0xef43e08a39144a 0x8c03f89e50576 0x71c20b891f12de 0x61c19b84bf0b0e) (w 0xb72011c347066a 0x4dc2a5804b8dda 0x71e74985b282ab 0x1fc72881550096)) (q (w 0x1c3439582d11ba6 0x33e2011c0230b3e 0x8c31441558c1a 0x152c09b81c68047) (w 0xd1e0cf85a085bb 0x35bc06f82eb07b5 0xffe27c8abd10b2 0x19cc7d680050011))) (q (q (w 0x94412c86951d5a 0x1bc41968e09053e 0x18742da841705fe 0x300c70b8a40800b) (w 0x25ac1f580eb1c5e 0xbfc002896d003a 0x35642da8337082e 0x1874197897d0046)) (q (w 0x3d6a002c1350de2 0x3e214fc19b0372 0xf8c79d829f1e92 0xc50b8c8b1172) (w 0x25a471784c90c26 0x742b7896b1726 0x105c17f86f112da 0x25e419b89130b2e)))))))) (q (q (q (q (q (q (w 0x8c6ac861d0b6a 0x9443398eac81f3 0x4642d786991906 0x67c15a429f835a) (w 0x25a4264829f1172 0x1444c80f9065a 0x18746ac832f0cfe 0xbfc4be81350b6a)) (q (w 0x25e40118337082e 0x1d046e985be800b 0x8c002870d0b2e 0x5540898cf8800b) (w 0x1fc2a48f5681f3 0x1b540998532826b 0x1bc4410841f1bbe 0x12099c41705fe))) (q (q (w 0x4646474005826a 0x1619a8004826b 0x154c7b080bf07b5 0x216455e8b9b057e) (w 0x105c17f86f109f2 0x2fe30e85b5066e 0xa3a0aac4fb0a21 0x1ac43a0419f8372)) (q (w 0x165c37885c30e0e 0x18742da80050762 0x3082147c0231ab2 0x13242f4429f9806) (w 0xbfc2ed882087d7 0x7c4df442b882e 0x184c5558e648a6f 0x1401182bb072a)))) (q (q (q (w 0x26a22a9c67f082e 0x66c56b856f015a 0x16f46788f490006 0x26b445f85b50c3a) (w 0x1bc415d88ef0aa6 0xcdc1d8818705fe 0x8c0028417072a 0x154e25584af0cfe)) (q (w 0x2df456b81351771 0xec47a4819b0372 0x19fc0118005072a 0x105c17f85b50b7a) (w 0x248430e84ab0de2 0x68c15a45a1866e 0x246426485a11166 0x1420b83370aa6))) (q (q (w 0x1fd215ac67f0046 0x309c055808904f6 0x4d44eb40898552 0x3d240cd8ad70ade) (w 0xc04488ef119a 0x2ea42de8cf10082 0x249c4f885b50c3a 0x12ac25282b5141e)) (q (w 0x1bc433f868f0966 0x12fc19b83b105fe 0x8c0028417072a 0x7429b404188be) (w 0x4d42e788c68113 0x132404489cf084a 0x26b403f89f10576 0x1046ac89f51242))))) (q (q (q (q (w 0x8c00284bf066e 0xad625f84428083 0x273c15a83ff137d 0x61c19b89f50112) (w 0x110e25f80050762 0x141d88187017d 0x19cc03f851c817f 0xcbc05f8d971396)) (q (w 0x16d402084bf066e 0x8c2218d590c3a 0x67c100887a817f 0x219424088c10f96) (w 0x19cc7338d51142e 0x12fc19e89bb087a 0x356433f8005072a 0x16d430e82a30046))) (q (q (w 0x105c17f8041066e 0xeaa225c44b0de2 0xc007844b065e 0xbfc37880bf0546) (w 0x16d40208337082e 0x10615a84430c3a 0x2fe7458b930591 0x2fc5a681430e81)) (q (w 0xcb46e9829d0956 0x105c17f85b51ab2 0xec40118597066e 0x2fe31384bf000a) (w 0x1b5420d8a89189d 0x19fc10283e70b26 0x6a41ac8ad715fe 0x26fc4638291114a)))) (q (q (q (w 0x61c00e856f199a 0x8c20b83950762 0x1fc4f882bb001a 0x248400284bf13ea) (w 0x104313832f017e 0xa2c29643ab866e 0x4cc2d486d51d7e 0xeac4e78821083e)) (q (w 0xcbc05f89f500fe 0xbfc37880410c4e 0x8c2cb8337082e 0x2d944d64041897e) (w 0x337c53d80fb0856 0x15d459987c10f92 0x105c0d688c70346 0x27c415d80410046))) (q (q (w 0x1425f89f500fe 0x3c8205fc3371242 0x2bfc236867f040a 0x6a41ac80df15ae) (w 0x341fb88a50a22 0x231c27d87850522 0x33344df8627065e 0x273c00e856f0112)) (q (w 0x1fc4f882bb017e 0xec40c389f51242 0x105c1ca84bf066e 0x2fe0208023000a) (w 0x13ec5c983911685 0x2b5a099c46307ea 0x2a6c6e78c27016e 0x30c17985670b1e)))))) (q (q (q (w 0x165c46d8af105da 0x10f433f8005072a 0xbfc384801105be 0xa9412c8469082e) (w 0x4cc19e807f04ce 0x1042da861d065e 0x356419b84bf0de2 0x230205bc023017e)) (q (w 0x29c1c381b90dde 0x281c0bf84f70b9a 0x179c1fc802d0866 0x2dc281824707be) (w 0x99c6d38011054a 0xcf403f8709016a 0xcbc211800d0266 0xbfc3788dd5053a))) (w 0xcdc1d881870b2e 0x11a40028417097e 0x18742da804108c6 0x4601180bf1ab2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287759922768338584451925302886404),(2,16711999552),(3,163),(4,119860593524869),(6,1474612),(7,119860593524871),(8,1121523315171205220),(9,119860593524883),(10,12986944728737727979552),(12,3099179116718851170310),(13,139102516093015),(14,16979255381),(15,9335079439123485098071),(17,16711999584),(19,16912916604),(23,5071152112486908197570549644435590),(25,130302598029444),(26,1153045213624901777),(27,1013427024684040328),(28,8276094662233603991441753449431069),(29,1860048775423991895),(30,1491011),(31,122060220211335),(32,136904701591652),(34,1139547611433148617),(36,4169428086949677555753),(37,15302557749),(38,5192905997880718362548362532225206),(39,609136323133350497794323972231),(45,1157564208629350464),(46,1396163716931985415),(48,463922443028193321),(50,508963389050380329),(52,391848905735929887),(55,176477925023799),(57,126457260597391),(62,70126220892785580619088009),(63,139104932995303),(64,7748613360533734592657328120717320),(65,117661972242518),(68,9335079431974511476823),(70,1116972980930379829),(71,11806208975238309601309),(74,4868332962466785707419261637632135),(75,76473450493253093336817872),(76,8707894651364685815941),(77,72544035579977141976752192),(78,113945169645323271472160799),(79,9335137994716412027049),(80,76473413554718502404137117),(82,4787215711311954991283090314657960),(86,8523395679379462021252),(89,9482761497892609032257),(92,77380587629361430080954568),(93,1121518367436087458),(95,136904701673572),(96,3579060199205053472785),(98,53332488495135),(99,4058752127206559244329),(100,1139537164662710374),(101,118209647952019),(104,12987471685079710531616),(106,712789),(107,9445746396065931976861),(108,76470978287233507569860753),(113,7859159740101816459411),(114,8449626716386238996644),(118,75565944255605904046964895),(122,69218862224589580804358277),(124,8855477608954727776388),(127,36573843258877927512842257),(130,1085494519158710445),(133,71637304308265030409142420),(134,111225344837124888237309997),(135,7859218287996551028884),(136,9335137994714264248482),(141,15200585531234789654536),(144,959367336615452819),(146,74961592138865116760277112),(148,56826413324834500674486412),(149,1121518367436087494),(150,527419282152768146927441199217),(151,8523427206779434082451),(154,118211393142943),(157,125908511531141),(161,1085494519158907081),(167,4442283510990026350577335271522436),(169,1076465876877131958),(170,14698586260),(171,1878034033922203674),(176,5132046386645026491297529834143889),(180,8560329696077853892743),(181,2150098843603716459575852614696964),(182,1153060609002578093),(183,14698586293),(187,122060220809399),(194,4058675545121031979039),(195,1573027),(196,125358687567925),(197,76470793806280871677927478),(198,5132006764404184245092179556671620),(204,64987179291709346206105745),(207,936836143399403655),(211,12986944728737324965905),(214,136903896260767),(218,9335137974920974426269),(219,14295400517),(223,1139536064412590180),(225,65894242622850079749456006),(227,633901773527669425848630968480),(229,58337201673478512206553228),(230,2515281262251981731508037960089628),(231,1720435537305149471),(234,421967749017621098016838501415330152333316),(235,127008023060627),(236,76473007717344430653874309),(237,1139543212379906212),(238,111225344864159681416273961),(239,5192923327529852608222573328834710),(242,1116992221443792959),(245,138555177050236),(246,1445703313504264223),(247,49187358565167906820731697376048496644),(248,123625283051928447866822660),(251,4888650045273899197649841059971253),(252,4058752127206357917737),(253,117111746887813),(255,810742502202318980),(256,11806353092075787198481),(257,1026915284316102788),(260,97019248719316160239206408),(262,8560320691627042963624),(265,10847144907794660253702),(266,8855513641600037798089),(267,819747495520755752),(269,9076811512392852299977),(270,1139543211977121952),(274,819750800968704134),(275,13208377720165559361609),(276,508963389251969097),(278,1013423726350557329),(280,111225344864155832655675433),(282,12986944728737795022865),(287,62870046294216368882516103),(288,12987016787981905879113),(289,13614192579538177417289),(290,500914421684384458613345013679175879835694),(291,950370033166598281),(292,123160269267102),(294,3800322046148986871840),(295,1806001728584532012),(298,1139543209829318818),(299,869275001425002549),(301,609136020496080754006604038278),(302,227055661408278),(303,102266259734690),(306,500916249433740747871160036878566971506754),(308,9113547359708362563741),(309,14094960851357212065870),(310,6198664521646495924264),(311,9335016377178527531072),(313,105016045478050),(314,140753663434897),(315,633901771793504325789705044113),(316,1139543211977195728),(319,918838238302544004),(320,1067448230181314708),(321,136354743689316),(324,4464580475937112719391),(326,1116972980930379861),(327,1135044010799046820),(328,959377232421445789),(329,1121528813736173783),(330,477898356109135971996419629198),(331,125358687846486),(335,74357498236005668173193351),(336,122056462278803),(337,40878466961410820634118651451989622918),(339,1860048775423909961),(341,1153060608935755995),(344,1085469776657268881),(346,2039893),(347,139103322169537),(351,4990047236500344320194109387374727),(354,4169432591648816554022),(355,14295310469),(356,9335034403677772824780),(359,869296994543485073),(360,16711122996),(362,136351656353846),(366,633901773859764864021004198088),(368,257513593355211053671976845329),(371,1031441426616492201),(372,131955825483910),(373,127008023134343),(374,837769598330101906),(381,14295793821),(388,14228553849),(389,136353669906485),(390,1153060607929049303),(391,508963389050642505),(392,116561655931021),(393,34155954888307702462160927),(394,74357203016031898994720918),(395,99136086636478846428848196),(398,51681207705622),(400,138555176222760),(402,76473708756679523212722364),(404,206716306792489),(406,75264155698215245596508328),(413,584376917884737610024945615016),(414,16913170556),(415,1031444175731179726),(416,37480832969673354212917292),(417,136354877718613),(418,131955623329845),(419,29319919527915764756766749),(420,557140121105158536195325837472),(421,4169428083101386858537),(425,14905446626656480772125),(432,16913170485),(434,307041168638452088749129302044),(435,307041168527758110209454997532),(436,1026900988382969909),(437,131951194325124),(441,1139514621251829917),(442,1026937273072009348),(443,1139528367697477686),(444,37480722248663321169739820),(445,500950148459655933253254766961217501470737),(447,851279847053607069),(448,9335083925129450070164),(451,436884901539864605),(452,623979814880775734392358338700),(454,14905446628856175190060),(462,123159530176565),(465,136355548889173),(467,860288145685758111),(470,563003284097769503),(471,26296534923586286569906193),(473,1153060607123554492),(474,2109551357672767752304596720279569),(477,96718677764131257546350633),(480,1139533865389334624),(487,9335160511064878801074),(489,77380144655278989490118816),(490,124804368744580),(491,113949818828313847023517751),(492,616566985794377865346520776836),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,756685010740740136),(500,11806208965891655467037),(501,34155733464316877956636703),(502,4169428084750654242847),(505,4169387534761150717984),(510,138555177050165),(511,127008023158946),(513,954875284611965060),(514,1026932878649892996),(515,508963387104223273),(516,1026937276964839556),(521,11806208975237504278545),(522,116559507824680),(523,16711999542),(534,257511175503508768520681955336),(535,1035941177416278150),(536,1035945575462789254),(539,549703412597462412191520178318),(540,4169428083100715655199),(541,116561118437440),(544,1080969473349263401),(546,123159530176599),(548,1153045214363574432),(550,1139542655241158743),(551,123709488152735),(556,522459663977790119690865098897),(557,138552827101237),(558,15053020595190753755202),(560,923326993851793540),(562,14130701413602044862537),(563,959380530956247174),(565,40047537162667575893057693577821429896),(567,4169428083101185531926),(568,138555109081141),(569,609136020496080754006671147156),(570,170981642264670),(571,1013423726283423879),(574,9076811512392852299911),(575,126034501605920164077404172),(578,16107708528),(581,1581108),(583,1139547059529613432),(584,1108009218089869447),(585,8892375591354986168456),(586,1474681),(587,116558702518300),(588,1031449124137525461),(589,1860048774350102601),(590,9335137994716479037604),(591,14130714927699797540944),(595,7637744768020833730696),(596,103364630290565),(602,72846562295392469364818062),(607,2039933),(610,9335174023513430990996),(611,9445818456959243444425),(615,123159530381408),(616,11806353092076122742801),(618,1139537163924217958),(624,140752589611167),(642,9150242665829321703544),(644,188570405363750),(645,3837386676580475396137),(653,1153045214363123871),(656,9445818460808271995045),(661,1108005919286091926),(663,122060220711062),(666,1013428127551529110),(669,67102725648525156399825031),(671,1891562427138105370),(672,140752589553813),(675,3800421132487614603286),(676,138551350526005),(677,9335174029560744943764),(678,436899197338763296),(688,3579060206902842753046),(689,9335137994716411764893),(690,549700692145365843257385468049),(692,1139547610023682263),(693,65804249997893968256935446047940362281),(696,555404300915976843947222932127814867558466),(707,138555176222816),(711,123160269340830),(713,1071984270166769830),(714,1135025313731870844),(717,16912449621),(718,138555176222784),(719,138555175993397),(722,1260139123313870600421830444561783207416397865),(728,34156213174255431157735504),(731,1720428389808480311),(733,8855419053362740609158),(735,125357211492416),(742,1139528367697264668),(743,436893148682518559),(746,1139536064413335652),(747,138553900974133),(748,1121528813467713743),(750,122060220833975),(751,1860043277463117897),(752,9482747982699437932597),(754,9334867740801054703756),(760,69219231389185426411004063),(766,1008924524165496928),(769,1139547611097391305),(770,1139543212715417788),(772,227056533643319),(773,1139537157682937943),(779,3023159),(784,11806208975237504294929),(785,1013428127551193233),(786,9076883578784056991945),(788,2039860),(794,2039909),(798,8043748802220925706402),(800,125908377247892),(809,9335137994716411928752),(828,1139537711398125655),(830,1135039063399170220),(837,3925082257428080641810340881835256196526153760),(841,140752589611215),(844,131957436039342),(845,131407076245678),(915,3837386676580274069545),(930,1751936540138848260),(933,1787965337157812228),(935,1878015339741216787),(936,1823994134176776196),(939,1878051627853185044),(941,31133308234815862091358230),(942,207262103035942),(944,227052842434582),(959,51509734935509093791522631834990166022),(964,3350823),(966,3449129),(969,3547433),(973,14499618272979467206722),(974,1819512527466643500),(975,1842030525603495980),(978,3416373),(979,77380144857966263838302384),(981,3547445),(982,4058720597062372016160),(987,3547447),(988,14942340130748496445506),(997,3547457),(1001,125355600289832),(1002,1026900988382969956),(1005,34155954825245762470944776),(1006,8080520668986331078804),(1007,3514697),(1008,140754468757692),(1012,954843394345042004),(1014,1134987379439861884),(1019,4169428083101185531945),(1025,819735405523927094),(1038,3449191),(1039,3481959),(1045,307042076661112988414421516332),(1049,9445872508950864896200),(1054,3481969),(1055,4169450589554852831249),(1060,3449209),(1061,1139516821281816738),(1068,14430150852),(1077,1117012568181407864),(1083,1085493419378811013),(1101,1116993323036344440),(1117,7305658338148367868039),(1129,1121518367436087446),(1131,99515802632276),(1133,9224493560170953719986),(1137,1031448024156020871),(1139,1035945022283628572),(1141,959366237304963204),(1149,136354743648309),(1152,11363487112520941248532),(1155,1153060607123431581),(1163,210560637919254),(1170,1720437186371239983),(1177,9445872513900076630220),(1185,11806425149670295044137),(1203,72845344589573134576918664),(1211,210013029621815),(1218,959359089606967336),(1219,37222724788103240020365959704943403144),(1220,125358553636948),(1222,15302557817),(1225,59847953106111429574983815),(1229,69519433242808384733388840),(1232,1116972980930379896),(1250,9335137994714801275044),(1283,98967322140813),(1285,125908376854661),(1291,5838921759),(1295,108313439240333),(1296,3383639),(1298,3383607),(1300,170427993677865),(1304,23019110462),(1305,16846069908),(1306,1153060608667197588),(1308,3383679),(1309,954846142989500446),(1313,1860034479222349855),(1314,8053588008),(1315,176478999003198),(1317,8744711522236567945300),(1319,1157562001754161216),(1320,140754468921580),(1322,869299742987010207),(1323,14295908533),(1326,279804976653788186213557207060),(1327,16710631464),(1329,436900847075967008),(1332,8053489704),(1334,21542715454),(1335,139103322226881),(1337,9335137996365948010692),(1339,8707894651363880632489),(1341,3514721),(1342,2892097),(1343,1445708813008764960),(1346,1108009217821393055),(1347,1153060609002676412),(1348,117112082899145),(1349,279803768797938281253037219872),(1351,210013029670967),(1354,495431697299800096),(1356,116561117970485),(1357,7010478906672380297358),(1358,77380587593335930254500013),(1359,81919253839900),(1361,8191070527389791600782),(1362,851216067392225312),(1363,1153054010859135136),(1366,9335083938325132976273),(1367,1116974629257904180),(1368,1153060609002873020),(1369,1153060608666992819),(1371,262470492037476332793191841836),(1372,7933005284632488460420),(1374,14430150804),(1378,29319919473864323361013792),(1380,1720437186975481918),(1386,9076766473647195152519),(1388,423374103261872160),(1392,88521222914112),(1393,88512699531280),(1398,3383655),(1401,1860047126223708230),(1402,9150634525732254580777),(1404,227055460081686),(1405,436896997979717654),(1406,83021986971678),(1407,292766964819214368),(1409,11806353092076122857501),(1410,64381867651527906635710611),(1411,1013428127551512736),(1416,136903425425460),(1418,136903425425462),(1420,170428664832038),(1421,176475978784806),(1422,14430150837),(1423,13614165527149926465544),(1424,3578961114515558940701),(1426,1153058410315260105),(1427,554661822473859659052858130574),(1428,1153060607123661005),(1430,188022998622278),(1431,3137879),(1435,3449161),(1437,257520848090832965900962103304),(1438,4169428079253096161311),(1439,131956697071669),(1440,51681207705638),(1444,31435539689723368883929156),(1445,1139531116677685405),(1446,9335097462319832735945),(1447,210012559908895),(1449,549703412597448901392638066830),(1450,1724931989905834064),(1451,72845455265533977341075592),(1452,8560226109437798129797),(1453,126459138850869),(1456,51681409032230),(1459,1589806406750928928),(1460,77380587593330982787858601),(1461,210014305050718),(1463,1139547611433074913),(1470,756683909819277361),(1477,99136086640987943144570948),(1482,3481929),(1486,9076748448252361490582),(1489,125356539822133),(1491,125357210992693),(1494,138550679355445),(1495,68010121088617062100770900),(1496,6936754982421794029713),(1497,125908376780933),(1499,53330676514847),(1500,963862685744357416),(1505,1108009218089869510),(1510,125358553333813),(1511,4868332964281059952614886513688712),(1513,34156213174255431560249392),(1514,1153054010859307215),(1516,1612350795918647366),(1520,1153045213423935648),(1523,9445818456958974943392),(1528,47833118335007),(1529,14295474323),(1530,626450254497965287935378170004),(1532,16913170553),(1533,9445872513900143747260),(1535,1080990368634101844),(1536,1153060607526084765),(1539,117112082825397),(1542,9445872500153832145056),(1545,136353669947512),(1546,1013430327111630998),(1550,1116979577060253751),(1553,11806353092076257116189),(1554,279805582186631672750512873504),(1556,6936718953624775065733),(1562,1153060606586691772),(1563,1080973869852729385),(1565,1130533264211607716),(1567,1085494517682479270),(1568,140754200363223),(1570,7933032307332180639879),(1572,7047444454062500708488),(1573,99136086640987943144554504),(1577,210013231210558),(1579,139104060145843),(1580,11806425149670160670752),(1581,136354744402004),(1582,5132011709816189466968577182711956),(1583,549711270910478344306795102350),(1584,968373436358566035),(1585,136354743648341),(1586,16644866260),(1587,1585320401255530525),(1596,1720435537305067551),(1597,1441187618913443888),(1598,125358687854678),(1600,9150589481488032718968),(1604,6383334645262242160775),(1606,564565040962561218607280554141),(1608,136354743689336),(1609,74961333834901890245099640),(1610,11363433064927097757716),(1616,25636462686),(1618,1071983720276877513),(1620,108312969494662),(1621,1932097572630167583),(1622,14430150789),(1623,1040449725718405270),(1626,108202919607636518030991401),(1627,72845418376549429549342860),(1633,423374103261970464),(1636,139104060145851),(1637,125355600846888),(1638,3579060199205053530143),(1640,77380144655278989489987729),(1642,9150670547930928717944),(1644,9445872508951535780027),(1646,170428664832022),(1649,14942340134597927993410),(1652,12987070831177568362525),(1654,9076766473647598149791),(1658,1044949476249747589),(1660,8523395679379461947524),(1665,4169432591648816554025),(1666,7564011834922329342097),(1667,72845455265533977341075596),(1671,1067478469435760772),(1672,12101960372664677203976),(1673,12102005474083973177412),(1674,14295908513),(1676,9150566960191495512184),(1684,1139548160853377249),(1685,1153060609606951141),(1686,1540287703517159497),(1689,11953940570859454898180),(1691,609136020496080754009288392838),(1692,4464580496828169379881),(1693,279805582297433744278649307167),(1696,138553498476640),(1697,1139548160047677613),(1701,12986944724889504325663),(1703,125908511531209),(1704,1121526065091354820),(1705,1108003720128938134),(1708,1121527164602982497),(1709,125908377288905),(1711,188573828309086),(1715,70126147096801536703266948),(1716,67),(1719,14295908485),(1720,125908377215123),(1721,13577871053491303743536),(1725,1085497268072390852),(1727,1139543212245655740),(1732,1121531563320606945),(1736,1139547610023706783),(1737,1396163717401862163),(1739,981901280825409620),(1741,117111478526085),(1743,11806353092075787296797),(1744,140752589545632),(1745,125908377215124),(1746,89464975227449398050234376),(1749,720662262109577349),(1754,9445872513896787853474),(1755,125908377215157),(1759,67103020796430335752716433),(1763,1108003719927685270),(1764,1108003719927611527),(1767,905310946343420049),(1768,1013429776953188487),(1769,140754200355045),(1771,9335115446478148223133),(1772,2398355985748178763798),(1776,118211795853513),(1781,1108007568553951367),(1783,999917328669073543),(1785,9335137996365948010660),(1788,9445872513350387933352),(1791,9335137999112780685444),(1795,14295908509),(1796,14430150813),(1797,140752589545665),(1798,140754468626620),(1800,74357719596934552620417159),(1802,124808865546388),(1803,716158662347915399),(1804,111225344864159680946511889),(1806,188022998622230),(1809,136902083084342),(1811,1130528865091420360),(1812,1337629569448730662),(1813,138003005079700),(1814,210014103412795),(1816,227054990139423),(1820,12986944727638283395101),(1824,12987016787982039621649),(1826,9335097462319832539309),(1829,210021687107687),(1830,436896996973273126),(1838,1139547611097530583),(1842,111225344864159682557190192),(1843,1720435537305329726),(1844,1008926177124515936),(1845,67405252188283597323616392),(1846,1000352269719158940293994381341),(1849,111225344855152482161532969),(1855,864795044384989340),(1857,1153058410315161801),(1858,14295834757),(1859,981897982156128310),(1860,111225344837137533896237097),(1864,9076870068535266394247),(1869,1396172513494884393),(1870,227056735281214),(1871,227056735281246),(1876,262474118076930293647676858374),(1879,981897982156013608),(1880,1540282755446136851),(1881,1080990367828746281),(1882,9445872513350387933409),(1883,15089914069593136472110),(1884,549705528586604144961552375943),(1885,1860043277261791305),(1887,1044949476249747601),(1889,6198808639032118452264),(1891,1697913688730034217),(1892,512564606734553706001419346056),(1893,52896740328292604724740232),(1894,53199193144132843315757192),(1895,65894242622850078675615876),(1897,68010268464384321278771216),(1903,9445872508948314439842),(1908,1116980128896811128),(1911,9150598490336890331256),(1913,9150598493085333971064),(1914,9335137992516180377759),(1915,436896996973273110),(1917,1139548160853319905),(1921,9150296695277598810167),(1927,138550679609398),(1931,74962182511230070920511590),(1934,1085493418036633764),(1935,14905446628856040898589),(1938,74962293160180313788874872),(1940,1153054010859167904),(1941,8080394567646874599564),(1942,12986944719391476154397),(1943,4169401061503622692881),(1944,837766848812695697),(1946,9150661540731674001528),(1948,1441187618040913952),(1952,136904633532470),(1954,74357461319989076585472166),(1955,963883583378350223),(1956,591805161882311353947127013526),(1959,9187527987483609169974),(1962,136902083084340),(1967,851279296895164548),(1968,1031444175731146949),(1969,9150287688079015387221),(1970,68010121075103512023670824),(1971,9150296695277598728215),(1972,9150666049822886010953),(1973,8560320698774204096645),(1980,74357793388417197140197542),(1982,125354794983452),(1983,42540427911505465924779328036943560866),(1986,136352327442496),(1987,9445872508947844579485),(1988,106690655276233193636855816),(1989,76473745681695617137934504),(1991,139104060399804),(1992,31133418915280305019871273),(1994,16711606324),(1997,136905304703030),(1998,512560070679870683213390626860),(2002,75264081699513687138377782),(2003,140752589553821),(2005,111229919670200760267186217),(2006,42041541452770861791971978035911262340),(2008,42041541452770861791971978035911262355),(2016,139104060465340),(2021,194070312574998),(2023,1031441426817859781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ec12c82ed11b5 0x1fc3848fad0d32 0x118c234841705fe 0x222a016c61d0b6a) (w 0x1f2c4688201033e 0x1acc5038865142e 0x24ac3a0828f1cce 0x374c197802d13b6)) (q (w 0xe5425f83b10b2e 0x8c6ac867f000a 0x4415180030016 0x11a405f85b50c3a) (w 0x105c17f83370082 0x3ec4176400b8de2 0xf3c34c825907fe 0xec40c386f100fe))) (q (q (w 0x1042318469000a 0xcb40118d590b6a 0xcbc19b841705fe 0x4605f800b0c3a) (w 0xc4654812f0805 0x1d0435885c31aa2 0x13fc6e982bf0022 0x18746ac800b065a)) (q (w 0x10423180bf0b6a 0xcdc20b82ff0de2 0x141d880230b2e 0x37440e140058c6a) (w 0x3b3a005c4df09a6 0x3b0c49540118012 0x1b64286810a8047 0x8e0118912805b)))) (q (q (q (w 0x106009800f0b75 0x1fe4b5801d12d9 0x4205ac6911dbd 0x18243e04011801e) (w 0x2fe26f8040816f 0x2f0a061c32b0019 0xbc288410b8de6 0x245c63c402f8e12)) (q (w 0x46448882171166 0x249c48f8681023e 0x1cb4394872b1226 0x3ec00289231256) (w 0x73c4bb868a825f 0x24542ba8bb718a6 0x4ce1c980051246 0x4bc09885290b59))) (q (q (w 0x68c099412f8e1a 0x29ec432812f123e 0xe4c18287b50f6e 0x46416889111166) (w 0x3ec37e8a450646 0xec4522412f8e1a 0x35bc1f041318dfa 0x5fe5aa8b6a8267)) (q (w 0x24a20cfcd5b1265 0x9b20e1c1310dba 0x73e48e86dd0dc2 0x332a133c4190269) (w 0x9b448e828b9a9e 0x4c449485070386 0x9b620c8c448387 0x9aa147cb1d0929))))) (q (q (q (q (w 0x27214ec79b105e 0x5547b2409d8aea 0x3ac1fd85ab02ab 0x674436889305f6) (w 0x246c48f819b0342 0x8361fa820c8547 0x24a4379811f1aa5 0x85c237411f8516)) (q (w 0x159c07d811f1222 0x1bcc09589231aa6 0x102c1458929000a 0x3208fc1c31226) (w 0x1c34011835b01ee 0x1449140239226 0x3de493873d0d02 0x4ae5f38f291d5d))) (q (q (w 0x9e20e1c5830bb1 0x15b400a427989ca 0xa9625f892a8517 0x3aba074c0e90019) (w 0xb9400642bf8b16 0xb7e37e8a6885a3 0x642172c6e914d1 0x7ea0b9c17304e6)) (q (w 0x6c4e141fb81de 0xc9c18442739412 0x1cc40b642ed8036 0x1ec683837282db) (w 0x3bd406b8d97150e 0x70447684f10e5e 0xe0c54f817a81af 0x2a7c2f242f3801a)))) (q (q (q (w 0xc9e2738bae8613 0x8b40208aad1311 0x1cac4e480d70382 0xd62c08327006a) (w 0x270433c82ef0611 0x1ec01a89a7061e 0x16042c280411376 0x35c4e385970ace)) (q (w 0xd60e0815b045a 0x16ac193814b05e5 0x1b8c01a81c102b6 0xd42d6872b1392) (w 0x47465740358382 0x3c6078800c81af 0x320e0c2fd0019 0x38400640f381e6))) (q (q (w 0x37606e800c81c3 0x32116c2f70019 0xc6400642f385f2 0xb8e171800c85ef) (w 0x3217cc36f0019 0x7f400642fd86e2 0xc26177833883fb 0x320ffc2ef03fd)) (q (w 0xe0c00642f585ea 0xc9e52b800c8633 0x32195c37f0019 0x3184006432d980e) (w 0xce6475800c865f 0x321b7cc8d0019 0x32c00643719b6e 0xdfe58e800c8197)))))) (q (q (q (q (q (w 0x359a1c1c8d70019 0x158c006439185de 0xf3e600800c8757 0x39fa1f0c9070019) (w 0x391400643e785de 0xffe1778f8a87ef 0x32201cf6b0019 0xbbc33c418d831a)) (q (w 0x29617780a4882f 0x3204cc0990019 0xbbc1ec41e583ca 0x1f603e800c87b3) (w 0x3d7a1c4c2ef0711 0x764006441985de 0xcee177833a83b3 0x321c0c3810019))) (q (q (w 0x7dc006416f82de 0x106e2f2800c83ef 0x32013c0270019 0x41400640a18142) (w 0xb6016800c820b 0x832006c0b50019 0x13a405840b585de 0x272400289c0841b)) (q (w 0x1a04714823885df 0xffc22d42398bf6 0x12dc24f8ac88847 0x1a042d685b30ace) (w 0x10ce19189d88857 0x1ccc6068da10081 0x230400e88c2887b 0xbbc00e89d08887)))) (q (q (q (w 0x2fe26980be8897 0xbe617182f90381 0x171a22fc4f9067d 0x145c36a80ef0832) (w 0x3bc5d944198a1e 0x14d460a800e88db 0x143c1ed811d0842 0x13e474280df000e)) (q (w 0x11be27c85111bc2 0x25e224ac6e308e1 0x18b45b74485890a 0xcdc5e6849f87fe) (w 0x12ae4e486291392 0x82c2ff875d0dfd 0xe54176896a8967 0xbbc371848a85db))) (q (q (w 0x32b46ff8858897f 0x166a269c46f0c0a 0x85465244df803a 0x13de37484de89d3) (w 0x36e07380db08c1 0x1c1a230c3591bb1 0xcd44b644ff8bc2 0x143619a89d88a07)) (q (w 0x127c4eb85fb0589 0x144e8891d0416 0xc8c4aa862908b6 0x276414b850d12da) (w 0x276214bc9d9066e 0x68c69d449f866e 0x147658d82008a1b 0x273c31683ff09fd))))) (q (q (q (q (w 0x82c16289d70dda 0x144e8843312aa 0x116c24f891d13b2 0x273c21184fe8867) (w 0x17b42fd85f513ae 0x276400289d10866 0x2282211c49f123a 0x108c31444338352)) (q (w 0x108e4ec850313b2 0x368a22dc2d11609 0x91c228841d08ce 0x10761fa8d71000e) (w 0xdc419d86730929 0x115c319841d0022 0x13ec36a83f505ce 0xb9e6b88007048e))) (q (q (w 0x2d605a863308e1 0x7d466a84830cf9 0xfd4072833714ee 0x2d417384fb0daa) (w 0x3962508008816b 0x4205ac6e30169 0x29dc22984830942 0x13ec36a83f50c6e)) (q (w 0xb9c6b88007048e 0xe445a680e483eb 0x1c6a072c6d508a6 0x44241833b8832) (w 0xcea1c8c4fb0da2 0xec41c433b8da2 0x27f444482bd0d5a 0x108c49489e7141a)))) (q (q (q (w 0x135c19d86570dc6 0x18cc317861f0722 0xfd405a80e50bda 0x2c25b824709f2) (w 0x35c427d800705ce 0x2e6ad837103ea 0x4627e84fb0021 0x3c5a01dc3c11a81)) (q (w 0x1ab205ac2050416 0x1e7c01c40e59056 0xefc1ac8a6883eb 0x4c448981a9042e) (w 0x73a123c01b1252 0x132c11a41cf851e 0xa3e2c482be846b 0xa3c020802f0a59))) (q (q (w 0x1145448ced15aa 0x24a437984f911aa 0x48c099402f839e 0x1bcc27c8533024e) (w 0x2aa091c1cf1252 0x3864732886d0552 0x1a045ec8aed1072 0x248c2f981311226)) (q (w 0x1bb411640ab800a 0x2ac49387290e3a 0x3d8424084871242 0x144428780430912) (w 0x162c147891f085e 0x246427c85850b12 0x1409180730816 0xbe01781cf1252))))))) (q (q (q (q (q (q (w 0x48c017812f0a61 0x73c49486f309f2 0x13e44c28510805f 0xc4c6a789208157) (w 0x248c0228927023e 0x22cc0988913000a 0x2ac6f58567005e 0x13e40e789290de6)) (q (w 0x68c26487ac823f 0x1a0408f83991232 0x159c0028923124e 0x13e437980ab1bd6) (w 0x73c49481311226 0xcfa091c02f1166 0x48c48f856908fa 0x73c49486f309f2))) (q (q (w 0x102c6e441238156 0x249c09189210626 0x4c448980051246 0x37ac2b3802f1166) (w 0x73c49486f30156 0x4746e3412389f2 0x2ac6f585970b22 0x20cc01784f90de6)) (q (w 0x47c0e789290e52 0x4dc095402f8246 0x20cc288802f123e 0x24a427c81230e52) (w 0x24a4152811f039e 0x73c172402f839e 0x2ac6c881ea8157 0x118208fc1cf1252)))) (q (q (q (w 0x2442091c393020e 0x72444981230646 0x4c4489819b05be 0x73c494802f123a) (w 0x552093c11f1166 0xefc5be802309ce 0x21943e58399030a 0x24ac017891d169e)) (q (w 0x73c49481311226 0x24841138ed28047 0x207401182a30342 0x3dc4938b4f10be) (w 0x16ac2d6872b0e6a 0x144918507024e 0xbc48e81311226 0x22cc0e789290b2e))) (q (q (w 0x6740344023823e 0x1c1c316801e81ef 0x24a208fc729008a 0x91a093c1cf0646) (w 0x248c56488650f96 0x2ee4152891d000a 0x85c011891f005e 0x24a40988913024e)) (q (w 0xffc3e94127839e 0x49c493811f0c52 0x24a4152802f123a 0x1b2c703411f839e) (w 0x1ca46fc801f008a 0x246414888b2808b 0x248c46a8229167a 0x249c4888913000a))))) (q (q (q (q (w 0xa9408f8893008a 0xbc48e8023123e 0xc8c0e789290262 0x1502011c1cf1252) (w 0x152c022c2ab017e 0x73c494869d0e56 0xd64314411f8016 0xa443e588931846)) (q (w 0xe542c78ac910ca 0x244c002892311aa 0x8c2b3802f0262 0x247c48881cf1252) (w 0x2c3e9411f823e 0x73c494811f1f2a 0x24a4002899a823f 0x24640118567039e))) (q (q (w 0x8e017891d023e 0x8c49387291bf1 0x2482011c1cf1252 0x73c49480230c6a) (w 0x8c055892a8047 0x24a2017c4150047 0x8c48d802f056a 0xbe1cb89248047)) (q (w 0x2ae03b80f30301 0x10ba08fc3110161 0x11a4379810b0922 0x1bcc5b74127800a) (w 0x74041412b8c66 0xaac020412f8a0e 0x2f840058e0b043a 0x2722098c73303a6)))) (q (q (q (w 0x10ac3fb85f714be 0x74c39983b1097e 0x7409782968267 0x195c1d08132825f) (w 0x1c2428d87150886 0x16cc2b38485017e 0x1ccc1d88a6f154e 0xadc098812f03a6)) (q (w 0x4c636f81be825f 0x8a099c7331c15 0xcd424741558662 0xbba0c2c6e3056e) (w 0x1bb42ea41cf8dde 0x8b600e84aa842f 0x1b443848f610149 0x199c6bf8efb0d9e))) (q (q (w 0x4bc14b822d003e 0x2da447d40a58266 0x2943998333091e 0x15fc43540a58266) (w 0x1b8c15b80a4848f 0x1c64384843c814b 0xa3e05281d30e66 0xb3c28880df029d)) (q (w 0x13d413f80410022 0x71c2d9846d1652 0xdb41be884b030a 0x29400381d3051e) (w 0x122c09787330266 0x2961158a448083 0x21841df8eb70ae1 0x83c40f87c11072)))))) (q (q (q (q (q (w 0x89c34082a70af6 0xe544fe830f058a 0x281417f803d082e 0x27cc2cb8f69141a) (w 0x4ce0de821c825f 0x9120a7ca17119e 0x16ac43084b71c5a 0x15dc107881f1072)) (q (w 0x1a0415385670af6 0x27f418782c5044e 0x2834097819b082e 0xbfc01e814f1ed2) (w 0x62419b89f30b2e 0x30c10b80a50186 0x389a052c0c30dc6 0x4be1d98719186a))) (q (q (w 0xbbc03f8049138d 0x7400f822d0112 0x8c21a8041052e 0x1352024c131014a) (w 0x1cbc27886c1001a 0xedc2268a4b0966 0x23b438682a90576 0x10400e826f0036)) (q (w 0x6c1768304801b 0x7419488510f6e 0xeac1bd89c680ff 0x22600e81a50b9a) (w 0x14fc22384c3156d 0xd443a880210936 0x3c7c0b2815d06ba 0xc040ed83bd138e)))) (q (q (q (w 0x8ec0f084d5040e 0xbfc01e823d1b4a 0x1c34139801b0092 0x1f2c42488470c2a) (w 0x213c3ef88510f26 0x10400e826f0652 0x8603f81090202 0x173401086e30019)) (q (w 0x7402485b9006a 0x6c03f81070886 0x21ec3718088801b 0x6c37e8049001a) (w 0x1f7c42887930c2a 0xca4426883d109e 0x36020801d04de 0x186c26a840f1969))) (q (q (w 0x13c436086c50cfe 0x1134525887b0e5e 0x1c3415482bb0572 0x185400d80490b72) (w 0x9bc194884715da 0x9ba010c041003a 0xd6020801d072a 0x3c7c1ae820703dd)) (q (w 0x1e0c3bd8a43035e 0x14c3a8874b082e 0x3426a805700aa 0x364c1e183bd0966) (w 0x1edc3c98021006a 0xca442888470f96 0x165c17f803d0c2a 0x1c3413980490b72))))) (q (q (q (q (w 0x36020801d04de 0x3401186e30185 0x8615389fc801b 0x3bbc13f80331f1d) (w 0xce05780a709ce 0x25201ac19d0245 0x1b400f40538372 0x22c0ac407f80d6)) (q (w 0x9c4129817d014e 0x5f405e846303fe 0x10b2044c07b0302 0x3d8c177409580ae) (w 0x254a052c5cb000a 0xc3c4fe40bd8dc2 0x7443e412393b2 0x1bf4211413190f6))) (q (q (w 0x10418d8954829f 0x2de34080b682b3 0x230a0aec0911d95 0x26a430a82890266) (w 0x66c558800b069a 0x20c4ec41858e5e 0x6be10e814f0313 0x25b404f81850045)) (q (w 0x20c0a789d902b2 0x27e0a789d9035e 0x36fa0acc42318fa 0x1b844f341858372) (w 0x71e624825e835f 0x44e089811d1341 0x27ca0f7c4dd10d5 0xc8c4e4420f8016)))) (q (q (q (w 0x17e02f8022842f 0x2542113ce9f1071 0x20ca116c9590016 0x1624734423b80b6) (w 0xacc3cf42458b16 0x3adc1df83c5071e 0x183c4fe42539e72 0x68c44642718bf2)) (q (w 0x1b84460427f8352 0x2224370887a8513 0x51c070817a851f 0x13ac317809681c3) (w 0xa5e37089a6812f 0xdda151c72f150d 0x2952152c9550036 0xa540cb80a700f2))) (q (q (w 0x12a440180590116 0xa840e288dd06fa 0xad608c83090557 0x2a8c0cb81711891) (w 0x3ae4023845900b2 0x14bc2988dab07ba 0xa8408c81c50de6 0xa6c2138992808f)) (q (w 0x1ec02c8c5f1d0e 0x60440182590122 0xc6407480ab01b2 0xa841558047056a) (w 0x4645a581c511ba 0x36c02c8c48808f 0x63c0be817906e6 0x1c6a055c07b038a)))))))) (q (q (q (q (q (q (q (w 0x1bb44ac817d9876 0x237407481730112 0x120c04580a70006 0x1ec0e2823f0902) (w 0x5247988e1700b2 0x16404580a70322 0x2ac03d8119038a 0x23745a5858b1d0e)) (q (w 0x4640e28daa8113 0x29c0a38802814f 0x237404480db02f2 0x162c743807b038a) (w 0x5c40e340899696 0x2a8c0cb8c890292 0x3ac1bb8089008e 0x16408a81c511ba))) (q (q (w 0x29e02c8e170116 0x200c200818b003d 0x381c5f9851708b2 0x25541bb829101d6) (w 0x7e05381c511ba 0x39c03b815d01b1 0xa84023880300d6 0x2374053801f0112)) (q (w 0x18c4539401f838a 0x22600383da808f 0x29e0c382570915 0xdac02383d90119) (w 0x1fb41b4808907aa 0x29c1ef8089065a 0x23626f8272808f 0x37ba053c4eb017d)))) (q (q (q (w 0x135422540ab8b16 0x36e2c28244817f 0x3e2073c0051e81 0x140f240f9800e) (w 0x4b60d9812c822b 0x11620aec5ff018d 0x79c0ea4171838a 0x5e619b802282e7)) (q (w 0x8a0c3c63b0045 0xb34011418b8596 0x6460f98022831f 0x8a0e3c6310045) (w 0xb0c01141d585ae 0x7ce160802283cb 0x8a035c06b0045 0x19c011407180e2))) (q (q (w 0x8fe18f802280cf 0x8a10cc2190045 0x92c01140c38186 0x89611582248047) (w 0x7fa101c22b0405 0x8ac16d41ff8456 0x92e1158648848b 0xdea115c22b0611)) (q (w 0x11c1ba42578d3a 0x1704316828c84e7 0x2241ea82730cce 0x1fb402387e906d6) (w 0x11a139c6dd008f 0x9f40ff428d8dd2 0x5e413ec5c10b8a 0x2c4b542ab8c52))))) (q (q (q (q (w 0x11a15ac97112d2 0x5e44d040478dca 0x9f41b442bf84e6 0x26841ea80890c52) (w 0x1f52044c2bf04e6 0xdac044862d008e 0xf02023c2731342 0x832044c519001a)) (q (w 0x144fb420d83aa 0x180c4b44273940a 0x121419a897d12da 0x1419a8972857f) (w 0x63c0f2825e8583 0xc942648faa83cb 0xb0e1d889e7141a 0x91a162c05b1561))) (q (q (w 0x2402342478b06 0x7fa004c013001e 0x171c246827b0052 0x11a009c4e50cd2) (w 0x87c111825f029a 0x9ee00d89a6829b 0x129414f8cf5008d 0x329430f85b5042a)) (q (w 0x354a10ac41f0dee 0x1cc0cb429f9a6e 0x37aa166c52f0597 0x1e9a167c4f914a2) (w 0x4441678591095e 0x18bc24942cf8cce 0x75c10a42d787e2 0x9f636a827c85b7)))) (q (q (q (w 0x354a14fc4f9053d 0x1427c825b0086 0x2c22240438de6 0x96e31486ed13ba) (w 0x277c20786010a15 0xc8c4ab42df800a 0x96c4d582df05cb 0x96e19a896f02f2)) (q (w 0x16d430d84dd0099 0x279c28c803a809b 0xe34181403b84b6 0x9f4287425b8566) (w 0x2ac213ec63307ea 0x44430d86671efe 0xb7e2c18bd48567 0x1a6c54e82450d81))) (q (q (w 0x10418d8952848b 0x2bd40f242e792d6 0x7fa0f2c6bb0d82 0xbdc0fb40318062) (w 0x63c36242ed8cce 0x11a0c7c1c70cd6 0x63a180c87711c6 0x3c436a80850026)) (q (w 0x1904334850f091a 0x13940fd82751ec2 0x1b02009cf290392 0x22042c4e50ce2) (w 0x63e5f384491e52 0x17e02f80670519 0x432033c03b1399 0x7c45b410d84c6)))))) (q (q (q (q (q (w 0x22131c89710e2 0x120c27943058126 0x1e405884a7050a 0xa1627280088163) (w 0x2d32184c1c51a09 0xbe2187c5b50c3e 0xa6c12f823703c2 0x30a40e042f9840a)) (q (w 0xeec17b40f381e6 0x1cc29d842e8623 0x1ee03d820c8627 0x259a077c0ef008d) (w 0x3824451420d838a 0xc14057431f86b2 0x22182c1b312ce 0x7544b3830509ba))) (q (q (w 0xee46b9871c860b 0x7c438432d869a 0x1324744401f92c6 0x77e00381de8663) (w 0xab634382ad0461 0x1eb20d9c1b30609 0xc162b984b90d12 0xcce3398fc11699)) (q (w 0x272219bc00b11f5 0x5e419dc6ef1c12 0x32041fd88fa86d3 0x71c0f08df286db) (w 0x1bb43d289f305e2 0x1b244b08b030f86 0x11c1b68deb024a 0x233c27c835901be)))) (q (q (q (w 0x23ea092c0cd070e 0x49428743719ec2 0x22ac27c8d6f0a22 0x258405b8b02824b) (w 0xdb41ac85dd016f 0x37c02382eb13fa 0x143c1c388cf09f2 0x4945068d6f0a22)) (q (w 0x4964e484f91156 0x9c42f7820f136d 0xbac023420f93fa 0x4921bac4f901be) (w 0x5e41b488ab0aae 0xd640378b02824b 0xda6092847080df 0x4941b486e90641))) (q (q (w 0xc862c585f0824b 0xda615d84c90b9d 0x1ab40ee86831055 0x1f1c3d2883d192a) (w 0xaec2648c590f86 0xdee30081a906b2 0xc840bb824d12c1 0x6a427c8387119e)) (q (w 0x22ac1ac86ed13e6 0x143c1ba89fd1c12 0x272427c85111ade 0x141c1854177824a) (w 0x20f4161417782ee 0x2a2c2d1834d1026 0x283426486130b2e 0x20f448080e48587))))) (q (q (q (q (w 0xaec3e187c70f4a 0x20f434181dc81cb 0x3962fd87c701ca 0x27ac1c383211191) (w 0x216455e88e70dda 0xe3600380050176 0x17020e7c177039e 0x34ac3678df30062)) (q (w 0x101c58a40318cce 0x85c4a9438f938e 0x33455e89c7080e 0x2cfa10bc1cf024a) (w 0xe3a1c8c8cd0642 0xc8c4ac438f9c12 0x14e42ad837a872f 0xc847b088bf111a))) (q (q (w 0x101c37683ed072e 0x35a442c80bb0576 0x4746a984211b8e 0x2af406f828d0de6) (w 0xdee00384f91ade 0xdec45483870721 0xdee00380bb10b2 0xbc7168c95156d)) (q (w 0x28e43d284bd0b32 0x29743e087c301ca 0x15441ac81a9078a 0x2ffc44f82bb0ab6) (w 0xdec4e18983138e 0x1ba40928217071e 0x1bbc0e78177000a 0x26fc3168e5c805f)))) (q (q (q (w 0x1ba43768e091396 0x2c82072c02f02ee 0x18b47a788a50416 0x85e34e8e5d0646) (w 0xc84059c0b31881 0x27d405d88590c5a 0x1bb400382171396 0x5dc374812501ca)) (q (w 0xc2017c02f039e 0xba018c7290c5a 0x5d4269402f8dde 0x27744df8abd031e) (w 0x3e1c12880310dda 0x277a072c0070e52 0x61c62040c98192 0x322072c72901ca))) (q (q (w 0x3940bc8005071e 0x131c09340e5805e 0x1cd47d382850e6a 0x3942cf41258386) (w 0x7a41da40e5805e 0x5d61ca8e9c824f 0x3920bbc40705c9 0x139c00440e58dde)) (q (w 0xac4042418789b6 0x914385825f0d36 0x13941518d2907ce 0x140e180090cda) (w 0x21600385690e56 0x27943168e5d0165 0x23140ce8399184a 0x277c37689dd0642))))))) (q (q (q (q (q (q (w 0x159c18f88a3000a 0x26f405d885902f2 0x3d8416e40b3800e 0x1a4c2b4885908de) (w 0x101c17741c38e56 0x2140e18b15138e 0x5e4059859f0762 0x21601780e50dde)) (q (w 0x16cc2d684e5048d 0x1ac03d40b38e5e 0x396042833a80f7 0x9e418682df0011) (w 0x1a6c0f241cf8e5e 0x4c69483750e16 0x27242378abd195a 0x169c2bf85830e5e))) (q (q (w 0x73c123866d0166 0xa8c1f386ef000e 0x4e1d881cf048e 0x160c185837110b1) (w 0xcc44440b38afe 0xef470c819b0552 0x1a043e08839077e 0x83c1ca817500e6)) (q (w 0xbac4b0852f13fa 0x32b44db811d007e 0x13e423782e90bba 0x2cc50683591392) (w 0x1bbc009c8ab0026 0x2144f380e50067 0xbe0428471005e 0x7e201fc1f31d99)))) (q (q (q (w 0x39aa042c6810716 0xc6c4b040b38962 0x117a0bac04101cb 0x11c20e7c57f0b06) (w 0xbc4bd81e582ea 0x2ec0e785be83d3 0x195c5e941cf800e 0x115c20580250b92)) (q (w 0x2bca012c3f919ea 0x1aac08588390816 0x18cc01284b7014e 0x29e1498ba6804b) (w 0x42e017815512f5 0xc8464980850625 0x83c4fe81bb0156 0x2c18d8961141a))) (q (q (w 0x15d421c408587f6 0x27cc04288cf0157 0x27f418d89610dda 0x143c06f8375008e) (w 0x272427c85111ade 0x1bbc506802f12f6 0x371a042c9e70216 0x35bc2878f610226)) (q (w 0x1c2445585571392 0x34ac1be8a510da2 0x16c4bd82c50cce 0x14c42a2886a8217) (w 0x42c47d41559b8e 0x279c0178a11010a 0x272470488aa810b 0x279c04285550aba))))) (q (q (q (q (w 0x42e15b8470810b 0x5e4042c1e90109 0x8ec055897883d3 0x25c41908f611172) (w 0x1084191894b0dda 0xa3408e8d531b8e 0x216455e8d6f01be 0x25ac4be84f90176)) (q (w 0x1bcc44c85570aba 0xcd4017896f0582 0x2ee00381e9010a 0x7a619a8e091531) (w 0x83e72e862d174d 0xbc04281e90175 0x157c0e7896a8177 0x161c0e18a98839f))) (q (q (w 0x29c19a8597039e 0xc4a053c3351132 0x113c0d68b070692 0xe2c1d088b90b0a) (w 0x252c2fd868103f2 0x2b84092832312f2 0x2ec2cb8179014e 0x21400283350582)) (q (w 0x21aa017c007005e 0xcdc1854085996e 0xa5405181ca814f 0x14ac00440a3800e) (w 0x496003825e8177 0xdca0e5c00714a9 0x1c19541cf800e 0x85e003884a83d3)))) (q (q (q (w 0x18f2123c00707bd 0x1c67c4251800e 0x9e60038db484bf 0xe9a142c0071bad) (w 0x1c5fa428d800e 0xa8e0038564852b 0x36212ac00704a9 0x1c13b40d9800e)) (q (w 0xa46003829084ef 0x6d2087c007021d 0x1c0b041b5800e 0x1f6003807c82c3) (w 0x442056c0070159 0x1c2334111800e 0xac600382b0856f 0x5c20ccc0070331))) (q (q (w 0x1c19c4171800e 0xb760038ab8858b 0xaca0a6c0070299 0x1c16742b3800e) (w 0x1e00382f8859f 0x1a041058b1f0461 0x14ac19f42318c26 0x143a16fc4f91b8e)) (q (w 0x46427c852f0642 0xb9429382ca85cb 0x27f434081f90716 0x4640dd82df0dee) (w 0x27244db8a0d0c26 0x233c2ba83468597 0x26dc264802f0596 0xb2e0728a0d13ce)))))) (q (q (q (q (q (w 0x13e42888d6f06e9 0xb2e16588fa85bf 0xab651486170559 0xb2a0bfc56702fd) (w 0x25ec4558a450dde 0xb9619b89c88597 0x2da165c0a70595 0x22ac4fe8359047e)) (q (w 0x2de4f38a0d0596 0xf143e3883d0661 0x27f413880b70576 0xb2c45583590352) (w 0x2de4f38a0d136e 0xb2e37782df1391 0x25ea05bc0a7016e 0xcc508410b8216))) (q (q (w 0x42c05b80338dd2 0xf1c5fd40b7816e 0x1b1c376819713e6 0x13e4297853100e6) (w 0x27ca085c1bb0232 0xb7e376850f07f6 0x42e05b8c810215 0xe8474d8cab0f69)) (q (w 0x199c15b8a3485d3 0x42c37689f3059e 0x16c11d82df10d6 0x272427c897b016e) (w 0x23ea085c6ef08e2 0x25ec05b805b0566 0x63a085c10b08e2 0x42c0e980b70e76)))) (q (q (q (w 0x12646f9410b92f6 0x1bc178856703c2 0xd6458187c30f4a 0x33c06980008477) (w 0x27cc0e3823a8003 0x84451280010dda 0xe545818aff0f82 0x2dc4cf8519070e)) (q (w 0x93445581a906b2 0x6a41ac86e91422 0x6085830b1156 0x4e23885070025) (w 0x44f380330215 0xdb4467400193fa 0x22ac085850f070e 0x44b085dd09f2))) (q (q (w 0x6165830b13ce 0xc2c00080130215 0x8c2000c30b066e 0x2009c057057a) (w 0x264c4d040018676 0x312405780770942 0x64c5a98437028e 0x6c42c58093030a)) (q (w 0x14040b840338232 0x3f43a540b788e6 0x4a409240cf8206 0x2c207ec03f039e) (w 0x3f40e7818b0322 0x95a058c077007e 0x3f63c98b37107a 0x40e51c8e4b11a5))))) (q (q (q (q (w 0x2d6a085c6ef1381 0x140854129800a 0x62e0bc8000828f 0x4640dc817f0599) (w 0x4c45c838b10e6 0xc8c4a580ab03f2 0x25cc34084c91d66 0xe32009c335000a)) (q (w 0x46408140ab880e 0x143419888b71072 0xc8c264800512b6 0x4c0028eb30156) (w 0x4c20381468157 0x1bbc58a40138156 0x4e05580130207 0x4c4ef817712dd))) (q (q (w 0xb32009c005066a 0x22e408c8585037a 0x25cc0fc838b0742 0x144b986811c46) (w 0x2ae0028eb3066a 0x42c0bbc1c307f9 0x62c0558407000a 0x5dc08140ab8002)) (q (w 0x40c580130156 0x38241a24013805e 0x28943e08d9f1152 0x144fd820b1632) (w 0x27947cd833512f2 0xff40e183448157 0x400980ab0002 0xc8c4a840138316)))) (q (q (q (w 0x144d784070157 0x4c4da833512d2 0x2d62009c0010316 0xfe4012844109da) (w 0x1102012c6330bf6 0x14411b845709c6 0x78441182390f26 0x17ec33985c90ba6)) (q (w 0xaaa081c3f10d02 0x1d040128a850daa 0x6b400483f10206 0x7e41d088b904ce) (w 0x3a0c319894b0416 0x1a042fd86f30646 0x2e9c1608485066a 0x51a012c33502f2))) (q (q (w 0x6a413141038016 0x208c3e58c5909a2 0x1b54299840b0ba2 0x99c0d68009169a) (w 0x3e941f688b70232 0x1bcc3198323080e 0x22085c5fb0576 0x22dc13381ad0666)) (q (w 0x42c1a6840707da 0xc8c19a85970e82 0xaec31986f31d06 0x4ac20389568217) (w 0xd14191810b0b0e 0x5e408186e90016 0x40e0008013004a 0x4a419184071745))))))))) (q (q (q (q (q (q (q (q (w 0x4c081802502f2 0x4e0818b3f0002 0x9634e86e9057d 0x40e19a820f0a91) (w 0x12241f380a90489 0x2ca409b850f0e3a 0xcd400287290cda 0x22b2054c51101d6)) (q (w 0xc8c374896300de 0x3c28880eb0152 0x10c6e3856700e6 0x13e44698d53053e) (w 0x5e408186f3000a 0x1c9a007c1ad0232 0x12a085c5330816 0x4a6007804b8c5a))) (q (q (w 0x3c0948e5d06c1 0x23241c388a6801f 0x2bfc1ac8f7c8253 0xe1c44b412b8416) (w 0x9fc094812b116e 0x381c72e83230c5a 0xba2095c4f9000a 0x51e37488d10346)) (q (w 0x51c45b83ad12c5 0x1409583230bae 0x3e00781790206 0x3c025c04b1cb9) (w 0x40c00783608207 0x40e39a84e0801f 0x36c03980a90b3d 0x234c6a980431b8e)))) (q (q (q (w 0x464379800509f2 0x40c1ce800f02f2 0x34540c74043801e 0x42a039c4f90e6a) (w 0x1bb44ee813b0bfa 0xc8c300839912ae 0x26ac4ef88c512de 0x1bcc00284f900e6)) (q (w 0x12c2cf4073866a 0x5e4007804300e6 0x10d428c8024801f 0xfe42ca4025801e) (w 0x13bc75f84570332 0x27d444588ad00da 0x1f0437682011b3e 0x27fc1058b19144a))) (q (q (w 0x18e430180050dd2 0x2eb40bc8025001e 0x167c00786030646 0x4009800f0c06) (w 0x7944f34001805e 0x4e06a89c8801f 0x15bc2a785590b49 0xbe19b848e804b)) (q (w 0x2762021c0011422 0x2ca479a404b8026 0x1ce41986bd0d8a 0xba034c069119d) (w 0x2bec4ec402f8002 0x28344db84c90002 0x57c29e81448153 0x1e743b987510e9e))))) (q (q (q (q (w 0x12b47a340db849e 0x25dc0b54103964e 0x288451c87611d62 0x28c41cd80da8217) (w 0x20341208e1d0ff2 0x15bc0f181e70216 0x2be43d140db855a 0x15bc20880db05e2)) (q (w 0x17406d82f08217 0x148c40087b70f56 0x22ea02ec56f0216 0x4b406c8ee90442) (w 0x58c455837d0952 0x20e412b82411112 0x184c3c587d7101a 0x123c205825d019a))) (q (q (w 0x258402e854713fa 0x276450881830636 0x36e4cf8a050002 0x1ff45ca81b71715) (w 0x184c24780db0a46 0x258402e80cd0ade 0x28444db81830636 0x267c502800113b2)) (q (w 0x2a44bd8a0d11f6 0x285c072405d948a 0x27644bd805d119e 0x284424783370002) (w 0x186c039405d8002 0x23ec054c1110cce 0x123c3ad80db93fa 0x3944db800113b2)))) (q (q (q (w 0xbc00089d90ade 0x284402e805b148a 0x2ec2017c6e912f6 0x3f44f9405d878e) (w 0x1bb440c88111026 0x15bc4db86131c82 0x21aa072c00113b2 0x350c339812501da)) (q (w 0x17ac36386cd0e36 0x1a642c9824b0b6a 0x261c7648225042e 0x6ec0818a1100a6) (w 0xf341e8827681db 0x6ec18d859701da 0x276411489fd1422 0x3de2076c9b7141a))) (q (q (w 0x1f8436386750496 0x14c11282790e3a 0xf2c0e583c70792 0x39444480ed074a) (w 0x291407d85971156 0xc6c4b08107119e 0x27f4508897b005e 0x283400089d90452)) (q (w 0x34cc41f4053936e 0x1d140be87cf0cae 0xa600b80290802 0x21e3398675010d) (w 0x1f6423d815706f1 0x287c625883f04c2 0x21c38d8e2b07c6 0x15c37689f30052)))))) (q (q (q (q (q (w 0x424080899f1112 0x2914156861309be 0x5ec09f8181136e 0x41c46781bb01d6) (w 0x25ec1be89d9005e 0x3b65088001091e 0x8f207ec98701b1 0x1edc3c981570efe)) (q (w 0xaf41208819101e 0x267c44480ed00ae 0x184c0848101140a 0x5ec09f8a45136e) (w 0x41c46781bb01d6 0x2764017831b12c2 0x4247897b06fa 0xe944c340ed9422))) (q (q (w 0x3ac07680a301b2 0x6ec07d859700a6 0xc6c4b08107119e 0x123c4bd89d9005e) (w 0x14e50680011422 0x42e02c8063048d 0x222407680e51155 0x4e428884fd0216)) (q (w 0x4508848f00a6 0x36a029ca45141a 0x2844247880d1d76 0x36e4db800113b2) (w 0xb646688987042d 0x3940b681ca81cb 0x3aec1f1811a81cb 0x27f428985ed081e)))) (q (q (q (w 0x199c05484fd00e6 0x14409c807f008e 0xb64072805900c6 0x15bc06d81a71112) (w 0x165c4ec89b70376 0x284424781b51156 0x3ec029805b0002 0xc6c4b08107119e)) (q (w 0x2764508802f12f6 0x284424783370002 0x72a017c6e90002 0x180459d405380ba) (w 0x15843dc405d881e 0x5941a9855b0aa2 0xe6c086836480e7 0x147c3fe8a31107a))) (q (q (w 0xbc502899f00e6 0xab430984c90ade 0xc6c4b08a0d148a 0x44ec89b712f6) (w 0x44ec8fcb0482 0x92039c9b7141a 0x1ba403940258e1e 0x1ee424d880c80e7)) (q (w 0xd4c2ad85510b46 0x2a6264856f02ca 0x267c25480291111 0x26dc37689f31392) (w 0xd344e480eb0302 0x28cc38d4029805e 0x60437689f3010e 0x424508802901d6))))) (q (q (q (q (w 0x2a445580730202 0x267c5028a0d055a 0x291450b88cf0376 0x3544e4802f069a) (w 0x26dc4bd831b12c2 0x3f2043c00113b2 0x21c051805300b2 0x3ac071802906d6)) (q (w 0x28144cf80a91156 0x3544e4802f069a 0x165c50b88cf0376 0x26dc5228a0d055a) (w 0x1cc084810101f6 0x27644bd831b12c2 0x202014ca110002 0x1e740b9875100aa))) (q (q (w 0x28e441e8977021a 0x203440987b70f26 0x13242b782411032 0x42408082ad0c26) (w 0x9434285b080a7 0xa41aa83630e1e 0x1324309807300a6 0xbc502899f141a)) (q (w 0x291400089d9136e 0x964bd831b12c2 0x5b412a81cb07a5 0x6ec017834d00b6) (w 0xc6c4b08a17119e 0x944bd800113b2 0xa6021802588e2 0xa401286e705c9)))) (q (q (q (w 0x6a453f8d9e804b 0x264c150836a8053 0x2bc5e784a10946 0x1ac05881f30432) (w 0x8ac06c80910372 0x222401488ab01d6 0x3cbc4fe88cf01f6 0x8a426483eb1dee)) (q (w 0xe5417f856f136e 0x44ec8a11091e 0x165c01283b1141a 0x4508848f066e) (w 0x10e2b7806e805f 0x14e0d58b670469 0x1f5c1788019087d 0x662078ebb0f46))) (q (q (w 0x2d2202ac3951985 0x84c3c488270c32 0x27f42c9840b16c2 0x71c01181e10032) (w 0x14541f184050b72 0xa6c03b84b709f6 0xfc5ab81b302a6 0x1ac07e8259050e)) (q (w 0x22240ea80d900f6 0xe5417f856f00a6 0x3ec017869d09be 0x3ac77b81090202) (w 0x22ac0d88a11091e 0x285c46789b70086 0xec400089d90b2e 0xabc7544019804a))))))) (q (q (q (q (q (q (w 0x1edc75d83c31632 0x8d440c880d0f96 0x17c0d988890356 0xd5c1a780e30fba) (w 0xe542b78019069a 0x3ac77b8109005e 0x22ac0d88a11091e 0x233c50289b70086)) (q (w 0x9400089d9142e 0x9417f83b10456 0x4508848f066e 0x2a2c11f40198dd2) (w 0x8e2b781a906b2 0x2a6c2a28f450b19 0x87c04882a318ba 0xa3414a88890206))) (q (q (w 0x77c16182810356 0x1be41d887430ade 0x6c408b822913fa 0x27645068369119e) (w 0xbe07589b70b2e 0x123a01fca6d0621 0x8fc3748a11005e 0x9450680231156)) (q (w 0x27644db801912c2 0x37c07740238002 0x6411f8960805f 0x15c265805c80a7) (w 0x27642ef89b680b3 0xa2c22e405b8002 0x20341298f2d18ce 0x134202ec1a90f82)))) (q (q (q (w 0xa72035c23514fa 0x15bc7968c670516 0x1be02e8a390352 0x15bc135840d1659) (w 0x288451c8253106e 0x16c03788190f96 0x2814011869d00ba 0x6a44db8053133e)) (q (w 0x16e00089d9004a 0x212031c0630a09 0x3cac1c482d312ce 0xea4235406f81d6) (w 0x941d8806e80e7 0x22c0a48a9a80df 0x1e44d0828d024a 0x1cc06c806f00ee))) (q (q (w 0x2724075812100c6 0x2224571811701aa 0x15bc5db806b119e 0x27644db801912c2) (w 0x14c01185970002 0x1ae02d88ab004a 0x6ac11a82b91f11 0x222403a80570996)) (q (w 0x1be0d881610302 0x1ce26582b90b9d 0x13f4008804f048d 0x1fc20285151c2a) (w 0x1e40ff814d03b6 0x12a40bd81811136 0x1cc44481c51a0a 0x15bc37c806f119e))))) (q (q (q (q (w 0x8c4db801912c2 0x3ac4ec834d00a6 0x1ac1ad8a11091e 0x16c4558001004a) (w 0x13e0d580588023 0x18c15883a9130d 0x38c0bd814901b2 0x123c07581170362)) (q (w 0x34b45978c5280b3 0x20340688d4b039a 0x68c1cc8e31060a 0x13c4448059119e) (w 0x284426f801113fa 0x22ac035834d06b6 0x26dc011805300b6 0x942cb8a05133e))) (q (q (w 0x258400089d90ade 0x492008c0a70032 0x654435809102a2 0x660dc8185032e) (w 0x25ec007c011001d 0x2ca477784f48047 0x146c23885b31b42 0x22ac01a88cf037a)) (q (w 0x444f3800113b2 0x1a8c23c8264804b 0x20e42d584b7062e 0x159c2bb857b0fae) (w 0x48c1388681054e 0x12420b85b913fa 0x2724012873d0e1a 0x28344cf89b709ee)))) (q (q (q (w 0x22ac01a88cf037a 0x279c00083b113b2 0xcdc00940258022 0x8c00089d9004a) (w 0x368468c402592c2 0xda029c51b0b66 0x2fcc505805f1dd2 0x4029873d0092)) (q (w 0x72401183b112c2 0x444f3802505f6 0x44b089d9183a 0x13dc4e44059936e) (w 0x44ec805900b7 0xdc7748f0280b3 0x279c4ec89c91b36 0x1c427b80010022))) (q (q (w 0x2584011802500b2 0x11c2012c00113b2 0x444f380250266 0x16401a88ce80b3) (w 0x2584011800113b2 0x3cac79285aa80b3 0x7240fd802b1de6 0x17a015c0eb05f6)) (q (w 0xac774803717e6 0x22ac781801113ce 0x258400089d900b2 0x276402d80250046) (w 0x105c01040238002 0x8600089d90022 0x8aa011c23f0045 0x11c2012c023001e)))))) (q (q (q (q (q (w 0x84508402b843a 0x66c0de80688043 0x444f3800113b2 0x12dc12181dc80b3) (w 0x48c34085670b56 0x184c4ec841713fa 0x16400889e70046 0x3c4bd800106b2)) (q (w 0x2e7202dc9b7141a 0x143c37c82230716 0x145c091803f005e 0x1cf42d680530ace) (w 0x94011805b1422 0xd6402c801113ce 0x2724007897b0002 0x1f02017c9b7141a))) (q (q (w 0x15f4047803f0042 0x944db80230732 0xba010c00113b2 0x25ec01088cf022e) (w 0x3e5068025001e 0x22243ed841713f9 0x48402980630e7a 0x72450689b713b2)) (q (w 0x9418d897b05f6 0x144000801113ce 0xfc20b8a108043 0x8c1cc857d0246) (w 0x276401289b70022 0x8401b402f8002 0x25ec01788cf022e 0x279c00788ab0636)))) (q (q (q (w 0x272450680250022 0xd641d7400f8dde 0x7444bd88cf1112 0x27640cd81d3037a) (w 0x444f380230002 0x13dc01589c88043 0x3c00889e70047 0x22ac010800113b2)) (q (w 0x72401189d88043 0x279c00780210002 0x25ea007c0a70022 0x2272008ca1102ea) (w 0x8645488a70452 0x220c43f822910f1 0x3d02011c87d110e 0x1411484c90052))) (q (q (w 0x4211856f001e 0x940218f9a804b 0x3c19a80050136 0x1401080010846) (w 0x960008423001e 0x2ac00080430845 0x8419a809b004a 0x3c00280010846)) (q (w 0x8600084230076 0x960078001029d 0x1b1c3658a89033d 0x2c5ad40298e0e) (w 0x3c0028001017e 0xbe37682b48057 0x1a041ca8a471b3d 0x25d201bc02b148a))))) (q (q (q (q (w 0x32540fa403f866a 0x1e8c406839f0736 0xe2028ce9f0fee 0x203418380d303e2) (w 0x3a7c23a8d5f00a2 0x101c105803d007e 0x3c01580370073 0x27fc01c8178806f)) (q (w 0x3c2b78005006e 0xe6376822c806f 0x137c21a803712a6 0x1401589fe806f) (w 0xdc012402b801e 0xd6402a40218042 0x15bc010848512be 0xcd44a54021804a))) (q (q (w 0x12142b78a4500ca 0x9401081a90582 0xcd44b84021801e 0xfe191800e806f) (w 0x82028c00b167d 0xcd44b54021807e 0x86374802080a7 0x101c02ac179001d)) (q (w 0x226400288a700b3 0x225a02dc00f066a 0x22a4007805b0646 0x4033802100b7) (w 0x159c03289788043 0xcd44a581370b5a 0x74173854b148a 0x42c38a4f029e)))) (q (q (q (w 0x1ba400782c10b2e 0x13d202fc03f0042 0x16cc6d08b29030e 0x232409b80658a36) (w 0x39c05f80350a96 0x1cac0008423000a 0x89c7394069801e 0x242a187150cae)) (q (w 0x368425b8b290ace 0x152c09b85b30b5a 0x101c1bb406b8e56 0x5e4759806900d6) (w 0x165c00780050b0e 0x17c01086e90002 0x194466403f807e 0x257c2a58035026e))) (q (q (w 0x137c3958323138e 0x1ba400785970b0e 0x17c0008423007e 0x18cc02240358042) (w 0xb9c01fc54b0052 0x1cac000814f003a 0x8400785970b0e 0xfe395803e808b)) (q (w 0xddc02fc407017d 0x140008055007e 0x3c01085970b0e 0x3c1918035008a) (w 0xa43198b3e807f 0x74395803f138e 0x165c0008587029e 0x1ba4010800f006a)))))))) (q (q (q (q (q (q (w 0x26c4b7401d80b6 0xa619a800e8043 0x3c0a780050042 0x9f45d340218002) (w 0x2914010800f1b36 0x137c0298029003a 0x86000800f029e 0xa60028ef71e81)) (q (w 0xc8c4648ccd12b5 0x3cba01ac0050522 0xc8c011895b072a 0xd401480fb02e2) (w 0x239c7038bf30ade 0xaec0ad800f000a 0x8e00e800100ce 0x7420382910155))) (q (q (w 0xc8c45b4029801e 0xaec20383ed0052 0x8402a802300ce 0x8a4000800f029e) (w 0x154007814f0046 0x8e010800100ce 0x272c05f80591629 0x53c26f80050046)) (q (w 0x8e0108001001e 0x257c7c880511369 0x27944e381790646 0x14010802313f6) (w 0x4007814f09be 0x7ac075854a8043 0x2c5420381788047 0x32401182e7138e)))) (q (q (q (w 0x137c010859703d6 0x3c0028001029e 0x27aa00ec6e9003a 0x1cdc4be4021880e) (w 0x13dc01240238e52 0x1c741c28030804b 0x74333800f0e52 0x19342328ca08053)) (q (w 0x18b46c489aa8063 0x1cd459240358016 0xd601a89ad13ba 0xfe4688a1712c5) (w 0x1704290840103fd 0x1c1c33386c90b86 0x18b400280230b3a 0xdc374801d001e))) (q (q (w 0x3c029800f0dda 0x3aec02e402380aa 0x145c1638d0e806f 0xa40d8813d146a) (w 0x10c07d88a711ce 0x1ca4191895b1dee 0x8c02a8435003a 0x3c00280010846)) (q (w 0xa600780050bae 0x35a400f8037112d 0x1804018804f1f22 0xc8c00084230ade) (w 0x15401486e9001e 0x3e4458a401f8046 0x3832014c0051382 0x27fc1a685110e52))))) (q (q (q (q (w 0x4a41d68bb701d6 0x7400780051192 0xd347068e068063 0x22dc1c38bb7112e) (w 0x3c00e87290646 0x3c191803e806f 0xdc37480010846 0xa400f80311f22)) (q (w 0x108c0118055001e 0x15bc211401f8002 0xcd401740238002 0xac4d74029801e) (w 0x152015c00f000a 0x8c014802b00c2 0xc8c01c4023803e 0x1ba4007801f0046))) (q (q (w 0x47268422803f 0x144e08b150416 0x15400f896b001e 0x3ad200fc00f066a) (w 0x66c09340238e6a 0x87445b887112b2 0x388c09982750646 0x2e4024834d0bda)) (q (w 0x161c19a8023025e 0x10d4007801d0e6a 0x154374800100ce 0x1bb401a4023803e) (w 0x87409b85110d96 0x4033801d0b0e 0x8c00f86e9001e 0x8c255859e8047)))) (q (q (q (w 0x74007801f00ce 0x637180250002 0x272a007c4d513fd 0x15fc004401d85ce) (w 0x8e1528962803f 0x319c67180150f71 0x26f200ac1a91e5a 0x137c4d34025803a)) (q (w 0x2344e940299352 0xbe13d89a88057 0x13a410a85010435 0x5644ed40318dee) (w 0x99c05d403580ce 0x329420440378232 0xc5412484af04da 0xc08e80d704be))) (q (q (w 0x4d2001c41f0dee 0x3f3c2884039884a 0x3414004403f8a2e 0x406140438fba) (w 0x13e0008628808b 0x34e2028c00106fd 0x1f409e40558c2a 0x2bf400081b901e2)) (q (w 0x186c2da8d7b0132 0x230c43e8055001e 0xac6b4809d0402 0x1f2c33380350046) (w 0x9bc17b86ff10a2 0x141c01786150916 0x9c00d80c30016 0x10ca015c00100a2)))))) (q (q (q (q (w 0xe543a183c307c2 0x1c6a02cc0010b2e 0x16202dc0010632 0x1bf437f88510f96) (w 0x275c15d802f0c2a 0xbe283826f0036 0x402d83190059 0x3c1028e10805b)) (q (w 0x289433f86810606 0xe541e187c1152a 0x228423b88c3033a 0x1b2c36a803f005a) (w 0x11b45198517058a 0xaec0178067064e 0xbdc011802b13ae 0x141c00d826f0186))) (q (q (w 0x2c013848b01e2 0x26da007c00100a2 0x32a2015c0010c52 0x38436386911d22) (w 0x16c18c82850362 0xd34661402f8002 0x1660d483950ade 0x15441ae83511f39)) (q (w 0x330c43581250ab6 0x1c6c384870b14c6 0xbc45581a900b2 0x4140ed8d7b07f6) (w 0x27f4467861b0b6a 0xe54333856f1ad2 0xac7c88273142e 0xbe00080450016)))) (q (q (w 0x258202cc00105ed 0x13c017805d85ee 0x6a4562402f8002 0xf844fe88ab022a) (w 0x1d0c15d84c90452 0x2c24589b7141a 0xbc2b78597008a 0x108c00086290002)) (q (w 0x258423b8c1c805f 0x11b416282f7005a 0xfc28b85111466 0x3c40178067098a) (w 0x16c0010846 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,8523404686581333999751),(2,2040039),(3,49185310210178036726575789556455833641),(4,14631420108),(5,15369674953),(6,76472860089295311148228663),(7,125908376584313),(8,1117016410968490048),(9,136353669906519),(10,1002837821204430742962548776989),(12,5030587288745284311781628219367544),(13,139102516093015),(14,1013426472713093184),(15,1013432526134952140),(16,69521646852100526937923625),(17,963870384137904182),(18,954831297166606400),(19,16912449588),(20,963886881912619080),(21,13422755912),(22,9335083943273740304449),(24,8855477612803689996489),(25,337595835186891887312983091826462546788472),(26,1085485166262747222),(27,1108003719524982943),(28,127008023109791),(29,15033172055),(30,1491011),(32,139103321989175),(33,62266616406588479379767441),(34,40),(35,9798992004),(36,9335079445721493610551),(37,136353804877944),(38,5192905997880718358043662117945489),(39,249),(40,1761493),(41,136903425425472),(42,4464575976735867592745),(44,183),(45,139105000063133),(46,136347495350324),(47,626467181009191549071962595369),(48,463922443028193321),(49,1116972981668618360),(65,117661972242518),(68,9334597489634342150199),(70,68177841971287),(74,257513593465923039463133675537),(75,9335137999664482885833),(79,9335137994716412035158),(80,76473413554718502403940404),(82,8523350610944776216669),(86,1040453574142976132),(89,8228180198765087563912),(90,614090199131996715687700930599),(91,4990042279903524421795541484208273),(94,116560447348790),(96,3579060199205053472785),(98,53332488495135),(99,4058752127206559244329),(101,118207835955252),(103,14647012062339440762884),(110,10000425012),(116,10537312308),(120,14295408692),(121,6936777500419930759220),(122,69218862224589580804358277),(123,391848905735921693),(124,1080990919061856388),(127,36573843258877927512842257),(130,1085494519158644788),(134,13577312602188096708653),(135,959377232287228052),(137,1117010915222388856),(143,524949448179206132652487876744),(146,12483674284),(152,1139528367697166352),(153,1139543211977121951),(161,1085494519158907081),(167,16711860310),(170,614092616356500735821654179960),(171,1878034033922203674),(172,1139543211977130070),(174,4464607518425933602857),(180,8560329696077853892743),(183,14698586164),(188,2039848),(196,136353804877910),(198,5132006764404184204552635950334004),(215,136354475016277),(223,1139536064412590180),(224,846774597487591476),(235,127008023060627),(236,76473007717344430653481012),(237,1139543212379906212),(238,111225344864159681416273961),(244,103915527053364),(246,1445703313504264223),(247,74962293128650168258928760),(251,4888650045273899197649841059971124),(254,125905155432500),(256,11806353092075787198481),(257,1026915284114505769),(260,97019248719316160239206408),(262,8892253978219175354504),(288,12987016787981905879113),(294,3800322046148986871840),(296,981902929958609095),(301,1000349247404609903721594560550),(308,9113547359708362563741),(314,140753663434897),(321,136354743689316),(324,116558836736030),(327,136353670103056),(329,1121528813736173783),(331,116561655308360),(344,132503634845841),(354,117106982027316),(356,9335034403677772824780),(360,12013690932),(362,136351656353846),(363,1085493418036633736),(365,1080990919531618505),(366,968384434159108228),(368,257513593355211053671976845329),(369,12550823988),(374,626470506440724837014913581108),(375,116556286443604),(377,11074183220),(378,12684927028),(382,139100906020916),(384,8892362091552159899794),(386,3800466171783631323168),(388,923341288241266833),(391,1139537714687353033),(396,139100905775156),(398,51681207705622),(402,76473708756679523212722364),(403,14295908404),(404,206716306792489),(406,7464560635912656353917636557905953),(407,968361341596360756),(408,911158024905830687024360202281),(414,16913170556),(416,37480832969673354212917292),(417,136354877718613),(421,4169428083101386858537),(435,307041168527758110209454997532),(436,4169401049958750429215),(439,564565040962561218605871243316),(443,1139528367697477686),(448,9335083923479846879284),(449,81922609545268),(465,136355548889173),(487,1153060607525888052),(491,113949818828313847023517751),(496,1153060607123234868),(500,11806208965891655467037),(505,4169387534761150717984),(507,9335097462319832473652),(513,8560320698774203703348),(515,508963387104223273),(521,11806208975237504278545),(525,9334773163559008436276),(529,14362280022),(536,1035945575462789254),(539,549703412597462412191520178318),(541,116561118437440),(550,1139542655241158743),(557,64381166666242057993084980),(571,1013423726283423879),(575,126034501605920164077404172),(581,1581108),(583,1139547059529613432),(587,116558702518300),(590,9335137994716479037604),(596,103364630290565),(602,72846562295392469364818062),(615,123159530381408),(623,8322211925),(644,188570405363750),(654,3578961114514753634321),(661,1108005919286091926),(663,122060220711062),(677,9335174029560744943764),(678,436899197338763296),(693,65804249997893968256935446047940362281),(707,138555176222816),(713,1071984270166769830),(731,1720428389808480311),(735,125357211492416),(746,1139536064413335652),(772,227056533643319),(773,1139537157682937943),(784,11806208975237504294929),(785,1013428127551193233),(786,9076883578784056991945),(788,2039860),(800,125908377247892),(809,9335137994716411928752),(915,3837386676580274069545),(939,1878051627853185044),(966,3449129),(969,3547433),(987,3547447),(988,14942340130748496445506),(997,3547457),(1054,3481969),(1185,11806425149670295044137),(1211,210013029621815),(1222,15302557817),(1250,9335137994714801275044),(1285,125908376854661),(1291,5838921759),(1298,3383607),(1308,3383679),(1309,954846142989500446),(1313,1860034479222349855),(1341,3514721),(1351,210013029670967),(1361,8191070527389791600782),(1362,851216067392225312),(1367,1116974629257904180),(1369,1153060608666992819),(1388,423374103261872160),(1409,11806353092076122857501),(1416,136903425425460),(1420,170428664832038),(1421,176475978784806),(1435,3449161),(1440,51681207705638),(1449,549703412597448901392638066830),(1451,72845455265533977341075592),(1528,47833118335007),(1532,16913170553),(1535,1080990368634101844),(1545,136353669947512),(1563,1080973869852729385),(1567,1085494517682479270),(1579,139104060145843),(1581,136354744402004),(1585,136354743648341),(1586,16644866260),(1597,1441187618913443888),(1598,125358687854678),(1600,9150589481488032718968),(1608,136354743689336),(1636,139104060145851),(1644,9445872508951535780027),(1646,170428664832022),(1652,12987070831177568362525),(1665,4169432591648816554025),(1672,12101960372664677203976),(1673,12102005474083973177412),(1692,4464580496828169379881),(1716,67),(1744,140752589545632),(1767,905310946343420049),(1785,9335137996365948010660),(1820,12986944727638283395101),(1846,1000352269719158940293994381341),(1849,111225344855152482161532969),(1864,9076870068535266394247),(1891,1697913688730034217),(1913,9150598493085333971064),(1927,138550679609398),(1934,1085493418036633764),(1948,1441187618040913952),(1956,591805161882311353947127013526),(1962,136902083084340),(1971,9150296695277598728215),(1986,136352327442496),(1991,139104060399804),(1992,31133418915280305019871273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3c0168f5512f5 0x4245802700a2 0x417e8cd8801f 0xbe36e897a805b) (w 0x108a01fc6dd001d 0x19600780510dba 0x7ba033c00108b5 0x10dc0a58b57041a)) (q (w 0x1a60dc8aa316a6 0xac42c9800704d1 0x13405984290552 0x186c08280431e92) (w 0x344c2c9404d8002 0x1a441108b5707c6 0x13417a81e90b8a 0x2c4db808b00d2))) (q (q (w 0x19c03185b50372 0x136000861b01e2 0x1a600081fd01e9 0x3d2421480b51631) (w 0x3442021c2ff0086 0x8cc1f18593096e 0x1714348822116ae 0xd3417a81e9077a)) (q (w 0xbfc30d804d0086 0x3c38685970e7e 0x6e400589b7072a 0x18c03480470b6a) (w 0x10e00080f100ce 0x9044a1870f1ce5 0x10c50686130992 0x3e4467489fd1156)))) (q (q (q (w 0x1e4c59b883d14f6 0x222407d87cb0f6e 0x218443189b7119e 0x30418e886510be) (w 0x15bc1ca85b70dba 0xbc007800b142e 0x1b2c748402f801e 0x3bcc7b385248087)) (q (w 0x1360e485ab0ace 0x93404981a51111 0x3bcc23b8431096a 0x22ac1af80f7119e) (w 0x31c284867f009a 0x14644fe840f0416 0x2426c89b7072a 0xb12026c00102de))) (q (q (w 0x16d450583270086 0x3bcc2d540438002 0xd7c07b88cf037a 0x186c021c0431156) (w 0xfc007804d0d1e 0x5bc00484d90016 0xbc01d80f10c82 0x1a3c021404d8002)) (q (w 0x1342f6860113fa 0x5bc004800f09b2 0xbc01d80f10c82 0x4005803f136e) (w 0x10e0e48da08017 0x3dc46781bd1b41 0x1cf402188ab06be 0x3c386803f0016))))) (q (q (q (q (w 0x3c4320816f0012 0x2e000802f0076 0x194005803f12f5 0x2e000848b008a) (w 0x172007c67f0c11 0x18a4000803f0016 0xc023400b8002 0x50c0eb8403006e)) (q (w 0x431785b50dee 0xbe0058bf88007 0xde4d380551381 0x2c013802f1825) (w 0x464460403f8002 0x2d042b385750a5e 0x17fc10587270816 0x10e37089c1072a))) (q (q (w 0x2f42cb80030016 0x3c42340478016 0x269c01b832905da 0x39b2007c0010016) (w 0x49201bc1a9002a 0x41434882f51992 0x199c00582ed03b6 0x1b84007404d8002)) (q (w 0x3e0058047017a 0x55429980cb05b9 0x1b2436a83f90226 0x424e8f1d138a) (w 0x15628e8888808f 0xb5c22a8f8f04a1 0x18bc333806d09de 0x82c02382f500aa)))) (q (q (q (w 0x42cb800313fa 0xc6462b81c08007 0x11e000866701d2 0x18c15886b9023d) (w 0xb8c5598df30b8e 0x199c00586d705a2 0x29ec01b40558002 0xf943ab405d8f96)) (q (w 0x39b401b87b9101e 0xe540d4854d0aae 0x19e0668b1b00cb 0x2a9400080550381) (w 0x25444481b900ce 0x6a418280c5119e 0x281402388ab0aae 0x82c00589c9072a))) (q (q (w 0x2da023c9b70c02 0x1560e2871b0d8e 0x152033c1ab0129 0x44c17a82f30cce) (w 0x222401e804703fa 0x27f4105860100ce 0x25841ca89b7009a 0x130423f40558002)) (q (w 0xd04407816707ca 0x3ce403283510f72 0x2c0c73683e9006e 0xe540d4854d0aae) (w 0x8dc00a825a806f 0x1f24512878d14f6 0xc1401b87c10f8a 0x78402a88ab0352)))))) (q (q (q (q (q (w 0x27f41058601008e 0xe54001804d136e 0x3c4e48a0512c2 0x2c2dc803f0e1a) (w 0x62434e8045007a 0xb6c02140038016 0x20c00180450016 0xcb41e1400f8016)) (q (w 0x271c15d89430992 0x21443e586e1134e 0x30dc37f884d107a 0x165c3a183950016) (w 0xec4001800f005e 0xc64192400f808a 0x3c05e40158002 0x101c4fe400f8016))) (q (q (w 0x25840228a0d05b6 0xbe001800f13b2 0x640198793000d 0x39cc64080091086) (w 0x18c32b86750ce6 0x3a41978015079e 0xf0c44481a91156 0xe5450682bb0402)) (q (w 0x165c1d8874312c2 0x38e2003c0010232 0x195c00a88ab014a 0x29ec1988e7313fa) (w 0x1c3e387c9107a 0xda446786e7004e 0x272430983b10b2e 0x450684c90016)))) (q (q (q (w 0x3c4ec802f136e 0x10ea001c0450006 0x4003c00b0916 0x40018006801f) (w 0x56245897a800f 0xe0008003000e 0x1bfc76383d70c15 0xd347c74007872a)) (q (w 0x30fc3e582c918f6 0x2a3c102822f10ca 0x17fc30581431682 0xe542b7862f000e) (w 0x146436e833d0cce 0x186c00340198016 0xa47c886150c16 0x2c36e833d0032))) (q (q (w 0x11400580bd0a32 0x4341b340198006 0xa463d89770992 0x6a43e58a39107a) (w 0x211c42682070c3e 0x2d040038ad910a2 0x184415d860b0dfe 0xcf4046844d0696)) (q (w 0x146400586dd072a 0x11405e80010ade 0x4c00580030032 0x3c001c0030016) (w 0xe0008003002a 0x1e000800b1621 0xe00086290005 0x34e2007c4df029d))))) (q (q (q (q (w 0x122c4b580450bfe 0xa2009c0010016 0xbb404b8159001a 0x1cbc01681250d22) (w 0x4082800b004e 0x272400989c10dba 0x2c4e389bd000e 0x40e040078006)) (q (w 0x4e00080dc801b 0xc6200ac00105a1 0x419340198002 0xbe0008aae8053) (w 0xf82019c00106dd 0x41fb40378002 0x10e0008402807f 0x762023c0010319))) (q (q (w 0x41c0404d8002 0x18e00081f680ab 0x282032c0010835 0x401340678002) (w 0x1a60008104804f 0x3a2035c0010705 0x4078406d8002 0x1c6000848a80df)) (q (w 0x492000c00101e5 0xa6400a801300aa 0x194c04b8301005a 0x4e02781af0e5e) (w 0xb8200ac72f04e9 0x180400a88890572 0x4c0d786e1136e 0xd4027820b072a)))) (q (q (q (w 0x9c001800709be 0x1c40278f85008a 0x13c5064013800e 0x1b9c00380130dc2) (w 0x140d74013800e 0x1c001801593be 0x1a4409240358026 0xd0c005806900c6)) (q (w 0x1cbc04f802d0526 0x1b9c01384df0cce 0xb601a8013000e 0x12a4184801f01f1) (w 0xe8a00fc62300da 0x4c01689fb000a 0x2c2674007800e 0x1b9c17740138006))) (q (q (w 0xd63708024805b 0xa4c16a40558016 0x255c4af800b12a6 0x3c3a031c003000e) (w 0x2c4a9806306ee 0x101c00a4007800e 0x4c0bc89e6802b 0x5400340638006)) (q (w 0xc031800b137a 0x4c19a89e6802b 0x4e001801512de 0x57200ac00b052d) (w 0x1b84031c9c117fe 0x114003869d0016 0xd6001800b006a 0x1a034c04f13f9))))))) (q (q (q (q (q (q (w 0x25ea039c045080e 0x1040348073009e 0xd601a8013004e 0x132034c5871421) (w 0x161401c80ad0a56 0xe637b85b50232 0x1a7400980310029 0x6841044015800e)) (q (w 0xaec02b84cd0c42 0x21ec00f889e809b 0xd340cd819d0dc2 0x1f2c4a183c30c42) (w 0x1a74005832910a2 0x1c15d83950026 0x5601a8015008a 0xd400580390511))) (q (q (w 0x5601380150026 0x1d4026801f1111 0x724036801900ca 0x55a00fc0050d3a) (w 0x33c66e404d8282 0x15e407c856b002e 0x289434e8a8f0ace 0x1f1c41e87c11472)) (q (w 0xaec1ca819d0786 0x12ec34281dc802f 0xd4402640578c26 0x1f1c41e8057002e) (w 0x22ac0ce83c30f86 0x26dc01c88cf003e 0xf40138015140a 0x4c01a8031000a)))) (q (q (q (w 0x1c15d83950d3a 0xc02a8015808a 0x1a4020897a802f 0xd40028015002e) (w 0x1b7400ac0130006 0x2c203802d002f 0x7e0038015008a 0xb64b583351391)) (q (w 0x5c01686e70029 0x123a00ac00b003e 0x3e373833d001e 0x13b46e7816900d5) (w 0x125c2098131002f 0x2fc44608a3b008e 0x7e4dd83950f82 0x125c00b80ff051d))) (q (q (w 0x290c4608a3b008e 0x187c01f8043003e 0xe5403185b5061e 0x4c34e833d003a) (w 0x11400386110dfa 0x2c4d380151376 0x14a00bc6e10dba 0x272400fc2ef080e)) (q (w 0x2c007402d8016 0x540228017005a 0x54041400f800e 0x2245fc40178016) (w 0x3c001800b002e 0xe00a800b0096 0xcf426f805f0039 0x114001814f000a))))) (q (q (q (q (w 0x2c0038013002a 0x1b9c37e801e801f 0x2c00380450006 0x6741e14003801e) (w 0x13c16a40078726 0x164001800b12a6 0x2e63e84228007 0x2a004c6250011)) (q (w 0x2722005c00300a2 0x2c62d400f8dbe 0x1b74648400b8006 0x1444c640138006) (w 0x6401940158006 0x1b8400540178006 0x13c001800b18c6 0x7602c89608017))) (q (q (w 0x80a00fc6cb0a21 0xfbc004402d8cde 0xa428b86d509f6 0x2603089fd003e) (w 0x16c00680010059 0x6400b86d10db2 0x218a000c1b10006 0x22ac547886500ba)) (q (w 0x233c00489b70002 0x2834502856f142e 0x2c00d84df005e 0x9c00d897b003a) (w 0x600580451ad2 0x264bd801b12f9 0x419e800f0ba9 0xc005851909be)))) (q (q (q (w 0x2582000c04f0026 0x1c4000400d8046 0x22ac0d483f28003 0x9c022801b006e) (w 0x1d0c005856f0012 0x137c62d80010d3a 0x27d2000c0030016 0x2600189f3037e)) (q (w 0x146400080590019 0x1c402780130016 0x401d800a8003 0xc00a89ce8003) (w 0x3402789f2801b 0x13c004400d8006 0xa0a004c00d0a32 0x260018009009e))) (q (q (w 0x1b94004400d8dbe 0x18840f689608013 0x233c44480590732 0x1cbc247813304ea) (w 0x1c44bd85190002 0x3c0048026801f 0x13c006800b008a 0x240068a0c8013)) (q (w 0x3e6818009809e 0x4e0de806f021d 0x1bac4a9800f05dd 0x240108958801f) (w 0xc00689f3000a 0x340bc89f2800b 0x1a200ac0050006 0x1f0400340178dca)))))) (q (q (q (w 0x4c45588cf1486 0x2584024802b00ce 0x3400585190d3a 0x2402282bb0002) (w 0x342cb80170006 0x1e0278001002a 0x4e0bc800318ca 0x4c0028607001d)) (q (w 0x160068009000e 0x44012806f0a95 0x42cb84df00d2 0x3400580090d3a) (w 0x346488001800a 0x142df40078006 0x1c19a80030002 0xb2))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h28 h44 h58 h59 h63 h64 h76 h92 h108 h110
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2693902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3724,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z4154,Z931,Z931⟩,Z1758,Z2657⟩,⟨⟨Z291,Z3910,Z291,Z291⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u63 Z2811 63)⟩,⟨⟨Z528,Z4008,Z528,Z528⟩,Z1358,(R u121 Z2106 121),(R u92 Z3085 92)⟩,⟨⟨(R Z723 u110 110),Z4080,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1544,Z2412,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3791,(R u1 Z45 1),(R u1 Z45 1)⟩,Z981,Z1800,Z2677⟩,⟨⟨Z379,Z3951,Z379,Z379⟩,(R u85 Z1169 85),(R u101 Z1985 101),Z2869⟩,⟨⟨Z550,Z4026,Z550,Z550⟩,(R u92 Z1429 92),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z785,Z4098,Z785,Z785⟩,(R u63 Z1572 63),(R Z2459 u64 64),Z3530⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1020 92),Z1841,Z2695⟩,⟨⟨(R u65 Z443 65),Z3970,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,Z2022,Z2909⟩,⟨⟨Z621,Z4044,Z621,Z621⟩,(R u85 Z1475 85),(R u101 Z2313 101),(R Z3314 u127 127)⟩,⟨⟨Z812,Z4117,Z812,Z812⟩,(R Z1630 u64 64),(R Z2588 u122 122),Z3614⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3884,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1076,(R u101 Z1890 101),Z2769⟩,⟨⟨Z491,Z3988,Z491,Z491⟩,(R u121 Z1265 121),Z2049,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z683,Z4062,Z683,Z683⟩,Z1517,Z2350,Z3341⟩,⟨⟨Z883,Z4135,Z883,Z883⟩,(R u101 (R u65 Z1704 65) 101),Z2641,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z944,Z4158,Z944,Z944⟩,Z1763,Z2661⟩,⟨⟨(R Z298 u69 69),Z3915,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1938 101),(R u63 Z2823 63)⟩,⟨⟨Z532,Z4012,Z532,Z532⟩,(R (R Z1366 u28 28) u59 59),(R u58 Z2134 58),(R u121 Z3137 121)⟩,⟨⟨Z751,Z4084,Z751,Z751⟩,Z1548,Z2421,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,Z985,Z1810,Z2682⟩,⟨⟨Z401,Z3957,Z401,Z401⟩,Z1182,(R u101 Z1995 101),(R Z2883 u64 64)⟩,⟨⟨Z557,Z4031,Z557,Z557⟩,(R u92 Z1433 92),Z2214,Z3301⟩,⟨⟨Z793,Z4104,Z793,Z793⟩,Z1596,(R (R Z2482 u108 108) u110 110),Z3568⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1033 92),Z1845,Z2699⟩,⟨⟨(R u65 Z450 65),Z3974,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,Z2028,(R u121 Z2936 121)⟩,⟨⟨Z647,Z4048,Z647,Z647⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3319⟩,⟨⟨(R u76 Z816 76),Z4121,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u92 Z1637 92),(R Z2593 u122 122),Z3618⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3897,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1083 21),(R u101 Z1895 101),Z2791⟩,⟨⟨(R u76 Z497 76),Z3994,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u121 Z1277 121),Z2053,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z691,Z4067,Z691,Z691⟩,Z1527,Z2383,Z3408⟩,⟨⟨Z898,Z4139,Z898,Z898⟩,Z1727,Z2645,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z4165,Z956,Z956⟩,Z1774,Z2665⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,(R u21 Z1144 21),(R u37 Z1959 37),Z2839⟩,⟨⟨(R u76 Z541 76),Z4018,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u92 Z1375 92),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3188⟩,⟨⟨Z771,Z4088,Z771,Z771⟩,Z1558,(R Z2432 u127 127),Z3514⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,Z1815,Z2686⟩,⟨⟨Z405,Z3962,Z405,Z405⟩,Z1191,(R u101 Z1999 101),Z2887⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4036,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u92 (R u76 Z1437 76) 92),(R Z2219 u108 108),Z3305⟩,⟨⟨(R u76 Z804 76),Z4108,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1606,(R Z2486 u108 108),Z3575⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,(R u85 Z1060 85),(R Z1866 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z466,Z3979,Z466,Z466⟩,Z1223,Z2033,(R u121 Z2940 121)⟩,⟨⟨Z660,Z4053,Z660,Z660⟩,Z1503,Z2333,Z3325⟩,⟨⟨(R u76 Z821 76),Z4126,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u92 Z1650 92),(R (R Z2615 u49 49) u59 59),Z3642⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3902,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨(R u76 Z501 76),Z3998,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1309 u25 25) u28 28),Z2057,(R u121 Z3027 121)⟩,⟨⟨Z702,Z4071,Z702,Z702⟩,Z1533,Z2389,Z3430⟩,⟨⟨Z920,Z4144,Z920,Z920⟩,Z1750,Z2649,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,Z1796,Z2669⟩,⟨⟨Z346,Z3946,Z346,Z346⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R Z2856 u127 127)⟩,⟨⟨(R u76 Z545 76),Z4022,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u92 (R u76 Z1423 76) 92),Z2170,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z776,Z4094,Z776,Z776⟩,(R u63 Z1563 63),Z2437,Z3521⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1013 u28 28),Z1824,Z2690⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3966,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1199,Z2016,Z2902⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4040,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u92 Z1442 92),Z2276,Z3309⟩,⟨⟨(R u76 Z808 76),Z4112,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1620,Z2541,Z3591⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3880,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1066 85),(R u37 Z1873 37),Z2764⟩,⟨⟨(R Z481 u12 12),Z3984,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1228,Z2045,(R u121 Z2944 121)⟩,⟨⟨(R Z670 u69 69),Z4057,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1512,Z2343,Z3333⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4130,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2620 u49 49) u59 59),Z3653⟩⟩,⟨⟨⟨Z287,Z3906,Z287,Z287⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2799⟩,⟨⟨Z505,Z4002,Z505,Z505⟩,(R u92 Z1328 92),(R u121 Z2093 121),(R u121 Z3040 121)⟩,⟨⟨(R Z719 u110 110),Z4075,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1540,(R u63 Z2398 63),Z3470⟩,⟨⟨Z925,Z4149,Z925,Z925⟩,Z1754,Z2653,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z4155,Z932,Z932⟩,Z1760,Z2658⟩,⟨⟨Z293,Z3911,Z293,Z293⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z2812⟩,⟨⟨Z529,Z4009,Z529,Z529⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u121 Z2109 121),(R u92 Z3087 92)⟩,⟨⟨Z724,Z4081,Z724,Z724⟩,Z1545,Z2413,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,Z1801,Z2678⟩,⟨⟨Z382,Z3952,Z382,Z382⟩,(R u85 Z1170 85),(R u101 Z1986 101),(R Z2880 u64 64)⟩,⟨⟨Z551,Z4027,Z551,Z551⟩,(R u92 (R u76 Z1430 76) 92),(R (R Z2195 u44 44) u59 59),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z787,Z4099,Z787,Z787⟩,Z1582,(R (R Z2460 u44 44) u64 64),Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,(R Z1842 u44 44),Z2696⟩,⟨⟨(R u65 Z446 65),Z3971,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1215,Z2023,Z2910⟩,⟨⟨Z625,Z4045,Z625,Z625⟩,(R u85 Z1481 85),(R u101 Z2316 101),(R Z3315 u127 127)⟩,⟨⟨Z813,Z4118,Z813,Z813⟩,(R (R Z1631 u28 28) u64 64),(R Z2589 u122 122),Z3615⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3885,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1078 21),(R u101 Z1891 101),Z2775⟩,⟨⟨Z492,Z3991,Z492,Z492⟩,(R u121 Z1268 121),Z2050,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z684,Z4063,Z684,Z684⟩,Z1518,Z2353,Z3395⟩,⟨⟨Z894,Z4136,Z894,Z894⟩,Z1712,Z2642,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z4159,Z945,Z945⟩,Z1765,Z2662⟩,⟨⟨Z331,Z3916,Z331,Z331⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u63 Z2824 63)⟩,⟨⟨(R Z533 u12 12),Z4013,(R Z533 u12 12),(R Z533 u12 12)⟩,(R (R Z1367 u25 25) u59 59),(R (R Z2139 u41 41) u44 44),(R u121 Z3138 121)⟩,⟨⟨Z761,Z4085,Z761,Z761⟩,Z1553,Z2426,Z3508⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,Z1811,Z2683⟩,⟨⟨Z402,Z3958,Z402,Z402⟩,Z1187,(R u101 Z1996 101),(R Z2884 u64 64)⟩,⟨⟨Z558,Z4032,Z558,Z558⟩,(R u92 (R u76 Z1434 76) 92),Z2215,Z3302⟩,⟨⟨Z797,Z4105,Z797,Z797⟩,(R Z1601 u127 127),(R (R Z2483 u108 108) u110 110),Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,Z1848,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z455,Z3976,Z455,Z455⟩,Z1220,Z2029,(R u121 Z2937 121)⟩,⟨⟨Z648,Z4050,Z648,Z648⟩,Z1496,(R Z2325 u110 110),Z3321⟩,⟨⟨Z817,Z4122,Z817,Z817⟩,(R u92 Z1639 92),Z2594,Z3619⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3899,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1085 21),(R u101 Z1896 101),Z2792⟩,⟨⟨(R u76 Z498 76),Z3995,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u121 Z1280 121),Z2054,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z696,Z4068,Z696,Z696⟩,Z1529,(R u63 Z2385 63),Z3412⟩,⟨⟨Z899,Z4141,Z899,Z899⟩,Z1728,Z2646,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,Z1785,Z2666⟩,⟨⟨Z335,Z3943,Z335,Z335⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z2842⟩,⟨⟨(R u76 Z542 76),Z4019,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1393,(R (R Z2167 u108 108) u122 122),Z3199⟩,⟨⟨Z772,Z4089,Z772,Z772⟩,Z1559,(R Z2433 u127 127),Z3515⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,Z1008,Z1817,Z2687⟩,⟨⟨Z406,Z3963,Z406,Z406⟩,Z1193,(R u101 Z2000 101),Z2893⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4037,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u92 Z1438 92),(R Z2220 u108 108),Z3306⟩,⟨⟨Z805,Z4109,Z805,Z805⟩,Z1608,(R (R Z2487 u108 108) u110 110),Z3577⟩⟩,⟨⟨⟨Z151,Z3866,Z151,Z151⟩,(R u85 Z1062 85),(R Z1868 u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z476,Z3981,Z476,Z476⟩,Z1224,Z2042,(R u121 Z2941 121)⟩,⟨⟨(R Z665 u69 69),Z4054,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1506,Z2340,Z3327⟩,⟨⟨(R u76 Z822 76),Z4127,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1656,(R (R Z2616 u49 49) u59 59),Z3645⟩⟩,⟨⟨⟨Z190,Z3903,Z190,Z190⟩,(R u85 Z1104 85),(R u37 Z1907 37),Z2796⟩,⟨⟨Z502,Z3999,Z502,Z502⟩,(R u92 Z1317 92),Z2058,(R u121 Z3028 121)⟩,⟨⟨Z703,Z4072,Z703,Z703⟩,Z1536,(R u63 Z2390 63),Z3446⟩,⟨⟨Z921,Z4145,Z921,Z921⟩,Z1751,Z2650,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,Z1797,Z2674⟩,⟨⟨(R Z349 u69 69),Z3948,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R u37 Z1971 37),(R Z2858 u127 127)⟩,⟨⟨(R u76 Z546 76),Z4023,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u92 (R u76 Z1426 76) 92),Z2188,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z777,Z4095,Z777,Z777⟩,(R u63 Z1566 63),Z2439,Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1014 u28 28),Z1825,Z2691⟩,⟨⟨(R u65 Z434 65),Z3967,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1200,Z2017,Z2906⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4041,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u21 Z1449 21),(R u37 Z2278 37),Z3310⟩,⟨⟨(R u76 Z809 76),Z4114,(R u76 Z809 76),(R u76 Z809 76)⟩,(R Z1627 u28 28),Z2579,Z3593⟩⟩,⟨⟨⟨Z173,Z3881,Z173,Z173⟩,(R u85 Z1068 85),(R u37 Z1879 37),Z2765⟩,⟨⟨(R u76 Z486 76),Z3985,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1229,Z2046,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z671,Z4058,Z671,Z671⟩,Z1513,Z2344,Z3335⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4131,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2630,Z3654⟩⟩,⟨⟨⟨Z288,Z3907,Z288,Z288⟩,(R u85 Z1108 85),(R u37 Z1913 37),Z2802⟩,⟨⟨Z512,Z4003,Z512,Z512⟩,Z1331,(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨⟨(R Z720 u110 110),Z4076,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1541,(R u63 Z2399 63),Z3471⟩,⟨⟨Z927,Z4150,Z927,Z927⟩,Z1755,Z2654,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4156,Z936,Z936⟩,Z1761,Z2659⟩,⟨⟨(R Z294 u69 69),Z3913,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1128,(R u101 Z1935 101),(R u63 Z2814 63)⟩,⟨⟨Z530,Z4010,Z530,Z530⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2112,(R u92 Z3096 92)⟩,⟨⟨Z730,Z4082,Z730,Z730⟩,Z1546,Z2415,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,Z983,Z1808,Z2679⟩,⟨⟨Z392,Z3953,Z392,Z392⟩,(R u85 Z1171 85),(R u101 Z1987 101),(R Z2881 u64 64)⟩,⟨⟨Z554,Z4029,Z554,Z554⟩,(R u92 Z1431 92),(R (R Z2196 u41 41) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z791,Z4100,Z791,Z791⟩,Z1587,(R (R Z2461 u44 44) u64 64),Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1022,(R Z1843 u44 44),Z2697⟩,⟨⟨(R u65 Z447 65),Z3972,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,Z2025,Z2911⟩,⟨⟨(R Z642 u5 5),Z4046,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3317⟩,⟨⟨(R u76 Z814 76),Z4119,(R u76 Z814 76),(R u76 Z814 76)⟩,(R (R Z1632 u28 28) u64 64),(R Z2591 u122 122),Z3616⟩⟩,⟨⟨⟨Z180,Z3886,Z180,Z180⟩,(R u21 Z1080 21),(R u101 Z1892 101),Z2778⟩,⟨⟨Z495,Z3992,Z495,Z495⟩,(R u121 Z1271 121),Z2051,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z687,Z4065,Z687,Z687⟩,Z1524,Z2354,Z3399⟩,⟨⟨Z896,Z4137,Z896,Z896⟩,Z1723,Z2643,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z946,Z4162,Z946,Z946⟩,Z1770,Z2663⟩,⟨⟨Z332,Z3940,Z332,Z332⟩,(R u21 Z1133 21),(R Z1957 u110 110),Z2829⟩,⟨⟨(R Z534 u12 12),Z4014,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u92 Z1368 92),Z2152,Z3158⟩,⟨⟨Z763,Z4086,Z763,Z763⟩,Z1554,(R Z2429 u127 127),Z3510⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,Z1813,Z2684⟩,⟨⟨Z403,Z3959,Z403,Z403⟩,Z1189,(R u101 Z1997 101),(R Z2885 u64 64)⟩,⟨⟨Z564,Z4034,Z564,Z564⟩,(R u92 Z1435 92),(R Z2217 u108 108),Z3303⟩,⟨⟨(R Z798 u12 12),Z4106,(R Z798 u12 12),(R Z798 u12 12)⟩,(R Z1602 u127 127),(R (R Z2484 u108 108) u110 110),Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z1850,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z459,Z3977,Z459,Z459⟩,Z1221,Z2030,(R u121 Z2938 121)⟩,⟨⟨Z650,Z4051,Z650,Z650⟩,Z1500,Z2330,Z3322⟩,⟨⟨Z818,Z4124,Z818,Z818⟩,(R u92 Z1643 92),Z2600,Z3620⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3900,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1086 21),(R u101 Z1898 101),Z2793⟩,⟨⟨(R u76 Z499 76),Z3996,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1282,Z2055,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z698,Z4069,Z698,Z698⟩,Z1530,Z2387,Z3424⟩,⟨⟨Z906,Z4142,Z906,Z906⟩,Z1737,Z2647,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z962,Z1787,Z2667⟩,⟨⟨Z343,Z3944,Z343,Z343⟩,(R u85 Z1157 85),(R u37 Z1961 37),Z2851⟩,⟨⟨(R u76 Z543 76),Z4020,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u92 Z1421 92),(R (R Z2168 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z773,Z4090,Z773,Z773⟩,(R u63 Z1560 63),(R Z2434 u127 127),Z3517⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,(R Z1010 u28 28),Z1818,Z2688⟩,⟨⟨(R u1 Z408 1),Z3964,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1195,Z2009,Z2897⟩,⟨⟨(R u76 Z602 76),Z4038,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u92 (R u76 Z1439 76) 92),(R Z2221 u108 108),Z3307⟩,⟨⟨Z806,Z4110,Z806,Z806⟩,Z1609,(R u121 Z2516 121),Z3578⟩⟩,⟨⟨⟨Z157,Z3868,Z157,Z157⟩,(R u85 Z1064 85),(R Z1869 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z477,Z3982,Z477,Z477⟩,Z1226,Z2043,(R u121 Z2942 121)⟩,⟨⟨(R Z666 u69 69),Z4055,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1507,Z2341,Z3328⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4128,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1659,(R (R Z2618 u49 49) u59 59),Z3649⟩⟩,⟨⟨⟨Z247,Z3904,Z247,Z247⟩,(R u85 Z1105 85),(R u37 Z1908 37),Z2797⟩,⟨⟨Z503,Z4000,Z503,Z503⟩,(R u92 Z1325 92),Z2060,(R u121 Z3029 121)⟩,⟨⟨Z709,Z4073,Z709,Z709⟩,Z1537,(R u63 Z2392 63),Z3458⟩,⟨⟨Z922,Z4146,Z922,Z922⟩,Z1752,Z2651,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,Z1798,Z2675⟩,⟨⟨Z353,Z3949,Z353,Z353⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z2859⟩,⟨⟨(R u76 Z547 76),Z4024,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u92 Z1427 92),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z780,Z4096,Z780,Z780⟩,(R u63 Z1569 63),(R (R Z2456 u44 44) u64 64),Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1015 u28 28),(R Z1839 u44 44),Z2692⟩,⟨⟨(R u65 Z437 65),Z3968,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1201,Z2019,Z2907⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4042,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u21 Z1455 21),(R u37 Z2285 37),(R Z3312 u127 127)⟩,⟨⟨(R u76 Z810 76),Z4115,(R u76 Z810 76),(R u76 Z810 76)⟩,(R (R Z1628 u28 28) u64 64),Z2580,Z3602⟩⟩,⟨⟨⟨Z174,Z3882,Z174,Z174⟩,(R u85 Z1073 85),(R u37 (R Z1888 u5 5) 37),Z2766⟩,⟨⟨(R u76 Z488 76),Z3986,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1230,Z2047,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z674,Z4060,Z674,Z674⟩,Z1514,Z2345,Z3337⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4133,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2636,Z3656⟩⟩,⟨⟨⟨Z289,Z3908,Z289,Z289⟩,(R u85 Z1109 85),(R u37 Z1914 37),Z2803⟩,⟨⟨Z524,Z4004,Z524,Z524⟩,(R Z1339 u122 122),(R u121 Z2100 121),Z3052⟩,⟨⟨(R Z721 u110 110),Z4077,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1542,(R u63 Z2401 63),Z3475⟩,⟨⟨Z929,Z4151,Z929,Z929⟩,Z1756,Z2655,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z4157,Z941,Z941⟩,Z1762,Z2660⟩,⟨⟨(R Z296 u69 69),Z3914,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,(R u101 Z1937 101),(R u63 Z2815 63)⟩,⟨⟨Z531,Z4011,Z531,Z531⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2117,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z747,Z4083,Z747,Z747⟩,Z1547,Z2417,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,Z984,Z1809,Z2681⟩,⟨⟨Z400,Z3954,Z400,Z400⟩,Z1180,(R u101 Z1988 101),Z2882⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,(R u92 (R u76 Z1432 76) 92),Z2213,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z792,Z4103,Z792,Z792⟩,Z1591,Z2470,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1026 92),(R Z1844 u44 44),Z2698⟩,⟨⟨(R u65 Z449 65),Z3973,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,Z2026,(R u121 Z2935 121)⟩,⟨⟨Z645,Z4047,Z645,Z645⟩,(R u85 Z1490 85),(R u101 Z2320 101),Z3318⟩,⟨⟨(R u76 Z815 76),Z4120,(R u76 Z815 76),(R u76 Z815 76)⟩,(R u92 Z1633 92),(R Z2592 u122 122),Z3617⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3896,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1081 21),(R u101 Z1894 101),Z2790⟩,⟨⟨(R u76 Z496 76),Z3993,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1274 121),Z2052,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z688,Z4066,Z688,Z688⟩,Z1525,Z2382,Z3403⟩,⟨⟨Z897,Z4138,Z897,Z897⟩,Z1726,Z2644,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z4163,Z954,Z954⟩,Z1773,Z2664⟩,⟨⟨Z333,Z3941,Z333,Z333⟩,(R u21 Z1142 21),Z1958,Z2838⟩,⟨⟨(R u76 Z539 76),Z4017,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u92 Z1372 92),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3178⟩,⟨⟨Z766,Z4087,Z766,Z766⟩,(R u63 Z1557 63),(R Z2431 u127 127),Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,Z996,Z1814,Z2685⟩,⟨⟨Z404,Z3961,Z404,Z404⟩,Z1190,(R u101 Z1998 101),Z2886⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4035,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u92 (R u76 Z1436 76) 92),(R Z2218 u108 108),Z3304⟩,⟨⟨(R Z799 u12 12),Z4107,(R Z799 u12 12),(R Z799 u12 12)⟩,(R Z1604 u127 127),(R Z2485 u110 110),Z3574⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,(R u21 (R Z1059 u5 5) 21),(R Z1865 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z465,Z3978,Z465,Z465⟩,Z1222,Z2031,(R u121 Z2939 121)⟩,⟨⟨Z657,Z4052,Z657,Z657⟩,Z1501,Z2332,Z3323⟩,⟨⟨(R u76 Z820 76),Z4125,(R u76 Z820 76),(R u76 Z820 76)⟩,(R u92 Z1644 92),Z2613,Z3632⟩⟩,⟨⟨⟨Z186,Z3901,Z186,Z186⟩,Z1102,(R u101 Z1901 101),Z2794⟩,⟨⟨(R u76 Z500 76),Z3997,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1288,Z2056,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z700,Z4070,Z700,Z700⟩,Z1532,(R u63 Z2388 63),Z3427⟩,⟨⟨Z908,Z4143,Z908,Z908⟩,Z1749,Z2648,Z3672⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,Z968,Z1788,Z2668⟩,⟨⟨Z344,Z3945,Z344,Z344⟩,(R u85 Z1158 85),(R u37 Z1969 37),(R Z2853 u127 127)⟩,⟨⟨(R u76 Z544 76),Z4021,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u92 Z1422 92),(R (R (R Z2169 u108 108) u110 110) u122 122),(R Z3206 u122 122)⟩,⟨⟨Z775,Z4092,Z775,Z775⟩,(R u63 Z1562 63),Z2435,Z3519⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1011 u28 28),Z1822,Z2689⟩,⟨⟨(R u1 Z417 1),Z3965,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,Z2011,Z2898⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4039,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u92 (R u76 Z1440 76) 92),Z2222,Z3308⟩,⟨⟨Z807,Z4111,Z807,Z807⟩,Z1614,Z2537,Z3579⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,(R u85 Z1065 85),(R Z1870 u108 108),Z2753⟩,⟨⟨(R Z480 u12 12),Z3983,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1227,Z2044,(R u121 Z2943 121)⟩,⟨⟨(R Z669 u69 69),Z4056,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1511,Z2342,Z3331⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4129,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3652⟩⟩,⟨⟨⟨Z284,Z3905,Z284,Z284⟩,(R u85 Z1106 85),(R u37 Z1910 37),Z2798⟩,⟨⟨Z504,Z4001,Z504,Z504⟩,(R u92 Z1326 92),Z2061,(R u121 Z3039 121)⟩,⟨⟨Z718,Z4074,Z718,Z718⟩,Z1539,(R u63 Z2394 63),Z3467⟩,⟨⟨Z924,Z4148,Z924,Z924⟩,Z1753,Z2652,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,Z1799,Z2676⟩,⟨⟨Z371,Z3950,Z371,Z371⟩,(R u85 Z1168 85),Z1983,Z2862⟩,⟨⟨(R u76 Z548 76),Z4025,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 (R u76 Z1428 76) 92),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z781,Z4097,Z781,Z781⟩,(R u63 Z1571 63),(R (R Z2458 u44 44) u64 64),Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1017 92),(R Z1840 u44 44),Z2693⟩,⟨⟨(R u65 Z440 65),Z3969,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1202,Z2020,Z2908⟩,⟨⟨Z618,Z4043,Z618,Z618⟩,(R (R Z1470 u25 25) u61 61),(R (R Z2299 u41 41) u61 61),(R Z3313 u127 127)⟩,⟨⟨Z811,Z4116,Z811,Z811⟩,(R (R Z1629 u28 28) u64 64),Z2586,Z3613⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3883,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),Z2768⟩,⟨⟨(R u76 Z489 76),Z3987,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1232,Z2048,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z675,Z4061,Z675,Z675⟩,Z1516,Z2348,Z3339⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4134,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2639,Z3658⟩⟩,⟨⟨⟨Z290,Z3909,Z290,Z290⟩,(R u85 Z1110 85),Z1931,Z2806⟩,⟨⟨Z525,Z4006,Z525,Z525⟩,Z1341,(R u121 Z2102 121),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R Z722 u110 110),Z4079,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1543,Z2409,Z3488⟩,⟨⟨Z930,Z4152,Z930,Z930⟩,Z1757,Z2656,Z3722⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
