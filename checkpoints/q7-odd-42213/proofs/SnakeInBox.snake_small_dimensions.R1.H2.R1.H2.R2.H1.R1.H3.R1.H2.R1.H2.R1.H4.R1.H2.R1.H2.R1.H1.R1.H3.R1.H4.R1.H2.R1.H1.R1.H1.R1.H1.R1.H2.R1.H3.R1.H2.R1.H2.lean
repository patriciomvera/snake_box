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
private def s2657307 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15772057652) (lf 548871) (lf 548871)) (lf 12684992677) (lf 123709085573265) (lf 25636487230)) (node (node (lf 113810124972175) (lf 14227955796) (lf 113810124972175) (lf 113810124972175)) (lf 1499317) (lf 1135030266031145164) (lf 3424567)) (node (lf 118209782145171) (lf 1441187618913386528) (lf 66527500755017) (lf 3375481)) (node (lf 303139) (lf 1044945627757707400) (lf 132507192058063) (lf 125354929586206))) (node (node (node (lf 2483200005) (lf 136351656640566) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 14698602707) (lf 1157563658807279808)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 4094124059) (lf 123710025162959) (lf 3375433)) (node (lf 50029725442067) (lf 46734143692805) (lf 128108608659657) (lf 3539327)) (node (lf 125906229502117) (lf 12249124497688531337228) (lf 141303419314353) (lf 1597603))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (lf 132504104607919) (lf 122609976533143) (lf 3547567)) (node (node (lf 12147925139) (lf 16912449643) (lf 12147925139) (lf 12147925139)) (lf 139101174472891) (lf 1876069) (lf 3490135)) (node (lf 12684894365) (lf 47834058006599) (lf 9150634525732254580904) (lf 138548129792016)) (node (lf 8486322024707362447522) (lf 7449731143) (lf 1728691) (lf 16107462768))) (node (node (node (lf 13490004103) (lf 16644595832) (lf 13490004103) (lf 13490004103)) (lf 6863008549520194945170) (lf 15101288661) (lf 3424553)) (node (lf 30238650327047) (lf 4228341815) (lf 1612349146650951718) (lf 3506535)) (node (lf 53328528777233) (lf 8486430125394151096454) (lf 132507057823949) (lf 15771861020)) (node (lf 1433773) (lf 53331750412361) (lf 16577650871) (lf 11275165736)))) (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 114912724066449) (lf 141304224751857)) (node (node (lf 927837190414786694) (lf 138552693194836) (lf 927837190414786694) (lf 927837190414786694)) (lf 16711606441) (lf 6510338139) (lf 3391803)) (node (lf 118209782145159) (lf 12953559217) (lf 62129454227529) (lf 3506553)) (node (lf 1466531) (lf 12175328519692063703106) (lf 1080995317913796814) (lf 136350046027806))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 14295916741) (lf 3195139)) (node (node (lf 14161207443) (lf 15772450916) (lf 14161207443) (lf 14161207443)) (lf 12550824091) (lf 122609976598687) (lf 3490121)) (node (lf 120407194837147) (lf 112713432342661) (lf 136904835915977) (lf 92368640737296)) (node (lf 8412490009117514285188) (lf 14027432077) (lf 9445818464107209818288) (lf 14228414548))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 132503030833297) (lf 1108003719927611542) (lf 3178773)) (node (node (lf 117110136283283) (lf 138555109113976) (lf 117110136283283) (lf 117110136283283)) (lf 139101174472877) (lf 1062977070778040516) (lf 3440987)) (node (lf 7010483411371519295630) (lf 98531217785703672605851654) (lf 1941739) (lf 92369446043676)) (node (lf 10920688686960707141640) (lf 14027448519) (lf 991317) (lf 16912769148))) (node (node (node (lf 11342585993) (lf 117661166649416) (lf 11342585993) (lf 11342585993)) (lf 846776247694688404) (lf 14698586269) (lf 3162411)) (node (lf 10256777031044682629126) (lf 106115691405471) (lf 9076870068535266394310) (lf 3211631)) (node (lf 10805829789) (lf 40136939708425) (lf 139104127590573) (lf 10603487262)) (node (lf 1433763) (lf 53331750395977) (lf 17249018089) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 116560447045686) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 123709085524113) (lf 141304224686273)) (node (node (lf 7674638247921714299016) (lf 15772336214) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16711688373) (lf 6510338127) (lf 3408193)) (node (lf 1319063) (lf 581699) (lf 57731139051561) (lf 3391869)) (node (lf 29139809902597) (lf 1925325) (lf 13577312605488510992464) (lf 12080021539))) (node (node (node (lf 13221601413) (lf 125357211287616) (lf 13221601413) (lf 13221601413)) (lf 62126769446959) (lf 1761367) (lf 3293443)) (node (node (lf 1220629) (lf 15772467302) (lf 1220629) (lf 1220629)) (lf 35738222026781) (lf 193520556818512) (lf 3293515)) (node (lf 981871590655615122) (lf 125908377247941) (lf 132506789388489) (lf 9664225296)) (node (lf 56628540153895) (lf 1941709) (lf 2023651) (lf 15033720928))) (node (node (node (lf 7305658333200028598407) (lf 15435874371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7084346957107568115856) (lf 190221820583962) (lf 3293463)) (node (lf 12147925125) (lf 1564735) (lf 1062977070777794724) (lf 3440993)) (node (lf 8191210140077751713934) (lf 127008023060679) (lf 1941613) (lf 10469531676)) (node (lf 10920940892388331913224) (lf 14966972615) (lf 1024053) (lf 11274838056))) (node (node (node (lf 7379454313395251101828) (lf 15772221512) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 170428463505446) (lf 15101239453) (lf 3309867)) (node (lf 10671546503) (lf 864796144299327662) (lf 9076870068535266164902) (lf 3375473)) (node (lf 15100813471) (lf 12101532526851584983048) (lf 1957999) (lf 100066161770526)) (node (lf 1925307) (lf 62128917192777) (lf 2072701) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 126456051843126) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 8855446076609906966672) (lf 141303956119745)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 1581225) (lf 6376054863) (lf 3522881)) (node (lf 1319049) (lf 1859779) (lf 66527500509225) (lf 3408255)) (node (lf 99517413531813) (lf 1794243) (lf 141303419363565) (lf 12885426211))) (node (node (node (lf 7231862348606289805445) (lf 136352327729216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446953) (lf 188022327394326) (lf 3416479)) (node (node (lf 46731190509573) (lf 16107044971) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311925) (lf 193520556703776) (lf 3391829)) (node (lf 33537319477275) (lf 7822338331541218279556) (lf 128108474212521) (lf 123154966773776)) (node (lf 127005338443943) (lf 5436465223) (lf 2056403) (lf 15436374118))) (node (node (node (lf 40134926016521) (lf 1925315) (lf 40134926016521) (lf 40134926016521)) (lf 12550840499) (lf 14967070931) (lf 3227941)) (node (lf 117110136283269) (lf 35738356211743) (lf 1612349146718330950) (lf 3539297)) (node (lf 35736342749201) (lf 118211393151111) (lf 68727060930605) (lf 117658213859356)) (node (lf 128104984289447) (lf 14966972559) (lf 16712130791) (lf 117659019165736))) (node (node (node (lf 918828892453707908) (lf 117661971955796) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819292327) (lf 16980287693) (lf 3473717)) (node (lf 14429642887) (lf 1441187619047702576) (lf 57731273498665) (lf 3482023)) (node (lf 15100813469) (lf 110514274869385) (lf 7584210991) (lf 109961766567966)) (node (lf 7315365933) (lf 123709085573321) (lf 17249050813) (lf 123157382692916))))) (node (node (node (node (node (lf 548883) (lf 131953475846196) (lf 548883) (lf 548883)) (lf 11611185293) (lf 132505178595473) (lf 25636356158)) (node (node (lf 96217938911367) (lf 15772319828) (lf 96217938911367) (lf 96217938911367)) (lf 1581239) (lf 1135030266031079580) (lf 3473719)) (node (lf 100615985488007) (lf 12953575613) (lf 66527500754985) (lf 3424633)) (node (lf 319523) (lf 1044949476249747592) (lf 132507192058031) (lf 126454441230366))) (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 14430134419) (lf 1157561459784024256)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 1414164371881811994) (lf 123710025162911) (lf 3408201)) (node (lf 10404369013426501156891) (lf 55530236715013) (lf 128108608659625) (lf 85771570872336)) (node (lf 125905692565637) (lf 14027432133) (lf 9445818464107210014928) (lf 13422362659))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (lf 132503030849681) (lf 1108007568553951430) (lf 3383707)) (node (node (lf 14295408787) (lf 16913358972) (lf 14295408787) (lf 14295408787)) (lf 103916399665309) (lf 59930162274341) (lf 3539287)) (node (lf 10537312397) (lf 56630687899719) (lf 9150666052579047833768) (lf 86871887822876)) (node (lf 8486285992611741450374) (lf 5302181903) (lf 1126035161941164210) (lf 16643981347))) (node (node (node (lf 9731907717) (lf 16912449603) (lf 9731907717) (lf 9731907717)) (lf 1482805) (lf 16980386011) (lf 3457321)) (node (lf 47832447049751) (lf 4228309039) (lf 128108608413863) (lf 3539303)) (node (lf 53330676293661) (lf 8486466154191170060422) (lf 132507057823917) (lf 131951865233436)) (node (lf 1417379) (lf 62127843434569) (lf 2039929) (lf 15771959336)))) (node (node (node (node (lf 1335429) (lf 12214362166) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 123709085556881) (lf 141304224751841)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 2039991) (lf 53332690001999) (lf 3277117)) (node (lf 7896026205551422750854) (lf 17248559281) (lf 62129454227497) (lf 3539321)) (node (lf 1859747) (lf 1695949) (lf 1080995317913600174) (lf 138549069316126))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 14295916693) (lf 3227907)) (node (node (lf 12013756563) (lf 131956697071716) (lf 12013756563) (lf 12013756563)) (lf 16845856923) (lf 1008928926708973774) (lf 3195211)) (node (lf 102815008776339) (lf 125908377215173) (lf 136904835915945) (lf 98965710602256)) (node (lf 1368103) (lf 1679557) (lf 9445818464106941382832) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 1108007568553853078) (lf 3211543)) (node (lf 10537312389) (lf 139100905971885) (lf 1062977070778040484) (lf 3318163)) (node (lf 8191075032088930599054) (lf 118211393167559) (lf 1958123) (lf 98966515908636)) (node (lf 10920940892388331929636) (lf 14966989007) (lf 991285) (lf 98967321215016))) (node (node (node (lf 13490069641) (lf 123158724870216) (lf 13490069641) (lf 13490069641)) (lf 1499191) (lf 16980336797) (lf 3195179)) (node (lf 10671546515) (lf 106115691307167) (lf 9076870068535266394278) (lf 3244399)) (node (lf 88521357631633) (lf 57729796874311) (lf 130307497500845) (lf 10940039198)) (node (lf 1532079) (lf 62127843418185) (lf 140754200477928) (lf 100067638165556)))) (node (node (node (node (lf 1597575) (lf 117659958689846) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 132505178546321) (lf 141304224555201)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482921) (lf 6510338079) (lf 3440961)) (node (lf 1237129) (lf 1614019) (lf 66528037642313) (lf 3416479)) (node (lf 55528894308389) (lf 1695939) (lf 13577312605488510992432) (lf 12080930868))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 35737416605737) (lf 52232641372183) (lf 3318163)) (node (node (lf 29139004465171) (lf 131956831289446) (lf 29139004465171) (lf 29139004465171)) (lf 68723839311931) (lf 193520556818464) (lf 3342667)) (node (lf 981886983952629915) (lf 117111747289221) (lf 132506789388457) (lf 13087408144)) (node (lf 56628540203047) (lf 1679501) (lf 2023635) (lf 15301640227))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 8855301943827497320616) (lf 1827035) (lf 3277083)) (node (lf 14295408773) (lf 35738356244535) (lf 1892455) (lf 3473761)) (node (lf 1318945) (lf 118210990497927) (lf 68727060930661) (lf 13087506460)) (node (lf 11342766245) (lf 16040714439) (lf 827477) (lf 13087604776))) (node (node (node (lf 86321394720901) (lf 131954818023496) (lf 86321394720901) (lf 86321394720901)) (lf 170428463505430) (lf 16980385997) (lf 3326251)) (node (lf 12282224791) (lf 1581121) (lf 9076870067985174806694) (lf 3408241)) (node (lf 123705863954577) (lf 12101532530700077023240) (lf 7584211047) (lf 105563719991326)) (node (lf 1053944579064430754) (lf 53331750363153) (lf 208915598770236) (lf 109963242962996)))) (node (node (node (node (lf 1089541) (lf 12214689846) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 14430150867) (lf 141303419248833)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 2040001) (lf 6376054815) (lf 3547567)) (node (lf 87970997764232) (lf 1613893) (lf 108807751488355205487820872) (lf 3441023)) (node (lf 125905692598437) (lf 1925339) (lf 141303419363537) (lf 12886237248))) (node (node (node (lf 2617434119) (lf 138551351017536) (lf 2617434119) (lf 2617434119)) (lf 62125695639569) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 10182836931262867980292) (lf 16108052592) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35738221912093) (lf 1153045214564843680) (lf 3359063)) (node (lf 33537319477269) (lf 8412634141899923931268) (lf 136905372803273) (lf 15771762704)) (node (lf 127004935774343) (lf 6376005711) (lf 2056371) (lf 1925155))) (node (node (node (lf 9740205138888510980100) (lf 16107044931) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12148170899) (lf 16846151899) (lf 3309861)) (node (lf 1237015) (lf 4362592311) (lf 1612349146718330918) (lf 3359079)) (node (lf 53328528793617) (lf 127007486173319) (lf 62129722466349) (lf 123155772080156)) (node (lf 11879653541) (lf 16040714383) (lf 16712130775) (lf 123156577386536))) (node (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 12282290327) (lf 14295867549) (lf 3522869)) (node (lf 14429905047) (lf 1441187619047702560) (lf 66528037642343) (lf 3506545)) (node (lf 12953329809) (lf 128107132035271) (lf 7449927759) (lf 116558836432926)) (node (lf 11879686309) (lf 132505178595529) (lf 16980484285) (lf 125356405981236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136351522422836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 123709085556937) (lf 210014103650366)) (node (node (lf 113810124955783) (lf 131955623329876) (lf 113810124955783) (lf 113810124955783)) (lf 16711688375) (lf 1826911) (lf 3506487)) (node (lf 118208171532423) (lf 12953575601) (lf 57731273269289) (lf 3449251)) (node (lf 1351843) (lf 1044949476249731208) (lf 132507191861423) (lf 15771877406))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 4630814725) (lf 4630814725)) (lf 12819226767) (lf 1744981) (lf 3162371)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 12685107355) (lf 123710025097375) (lf 3424585)) (node (lf 87421711769747) (lf 117111747322053) (lf 136905372803303) (lf 86871082516496)) (node (lf 125906229436549) (lf 1712333) (lf 9445818464107210014896) (lf 13423108168))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 999917328870719638) (lf 3178761)) (node (node (lf 99516339626131) (lf 136355548954736) (lf 99516339626131) (lf 99516339626131)) (lf 139100906021045) (lf 128108474179749) (lf 3359067)) (node (lf 6936696433977169445004) (lf 47833655336967) (lf 893035) (lf 10469269532)) (node (lf 1384489) (lf 7449862223) (lf 1024121) (lf 16644333688))) (node (node (node (lf 110510650499205) (lf 16913031292) (lf 110510650499205) (lf 110510650499205)) (lf 1387141674136010772) (lf 15101288605) (lf 3506473)) (node (lf 47832446984199) (lf 4228309023) (lf 127008828350631) (lf 3178857)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 139104396091565) (lf 136349911810076)) (node (lf 1532077) (lf 62128917192783) (lf 25233924200) (lf 131952670539816)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 132505178579089) (lf 141304224751809)) (node (node (lf 6493974569610265067656) (lf 125358687682646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953493673) (lf 6510338135) (lf 3350935)) (node (lf 10134659209) (lf 1597507) (lf 66527500738633) (lf 3187075)) (node (lf 1351717) (lf 1679555) (lf 1076488969238724782) (lf 11274616867))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (lf 35737416622121) (lf 14295802005) (lf 3252619)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 1548349) (lf 1008928926708908190) (lf 3244363)) (node (lf 120407194820755) (lf 117111478853765) (lf 128108608430249) (lf 100065222246416)) (node (lf 30239724216359) (lf 15906480325) (lf 9445818463007429755056) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 15301640259) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 9076798001593970114710) (lf 3227927)) (node (lf 12147990677) (lf 139100905971869) (lf 1044961022799544484) (lf 3375457)) (node (lf 8191210140627843104918) (lf 127007486189767) (lf 1925347) (lf 100066027552796)) (node (lf 10920940888539839889416) (lf 16040730831) (lf 1024101) (lf 100066832859176))) (node (node (node (lf 110512261177481) (lf 125357748158536) (lf 110512261177481) (lf 110512261177481)) (lf 34638307581975) (lf 15101239501) (lf 3244331)) (node (lf 12282159251) (lf 105015911309471) (lf 8781695141208057757862) (lf 3285391)) (node (lf 10805829777) (lf 44535120453641) (lf 9298240007368015970476) (lf 92369580261406)) (node (lf 1925295) (lf 62128917192781) (lf 16980599003) (lf 105565196386356)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 132506252353681) (lf 141303956250849)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711590057) (lf 6376087639) (lf 3473729)) (node (lf 1319061) (lf 1630403) (lf 66528037642281) (lf 3359103)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 13577312605488242360368) (lf 12214255651))) (node (node (node (lf 13221666949) (lf 15772155968) (lf 13221666949) (lf 13221666949)) (lf 62125695672361) (lf 188022797295686) (lf 3326211)) (node (node (lf 46731190509587) (lf 136354877866086) (lf 46731190509587) (lf 46731190509587)) (lf 35738221977645) (lf 1585320401457250336) (lf 3391821)) (node (lf 981886983818403986) (lf 125907840311429) (lf 136904835899593) (lf 116557896908816)) (node (lf 56628540137479) (lf 15906480269) (lf 2023603) (lf 15302156388))) (node (node (node (lf 40134925950983) (lf 876611) (lf 40134925950983) (lf 40134925950983)) (lf 8855301943827497320592) (lf 2056411) (lf 3244321)) (node (lf 14295670933) (lf 4362592315) (lf 61029942616135) (lf 3490145)) (node (lf 35736342749213) (lf 127007083520135) (lf 62129722662989) (lf 109961632350236)) (node (lf 11879653543) (lf 13893165199) (lf 827445) (lf 109962437656616))) (node (node (node (lf 95118293082253) (lf 136352864600136) (lf 95118293082253) (lf 95118293082253)) (lf 170427993604118) (lf 15101173917) (lf 3375413)) (node (lf 14429708439) (lf 35738356162593) (lf 1908841) (lf 3441009)) (node (lf 123708011454623) (lf 12101532530700077006856) (lf 62129856897071) (lf 10603749406)) (node (lf 4094042157) (lf 62127843385361) (lf 17249050875) (lf 116560312827956)))) (node (node (node (node (lf 1409359877) (lf 15772074038) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 14698586323) (lf 1157563659344281792)) (node (node (lf 1234000593027235859) (lf 15033262176) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 2039977) (lf 123710025195735) (lf 3162439)) (node (lf 1269787) (lf 46734412161093) (lf 132506789404901) (lf 3473791)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 141303419347121) (lf 548899))) (node (node (node (lf 4764917767) (lf 13422362691) (lf 4764917767) (lf 4764917767)) (lf 62126769446929) (lf 1540282755446259734) (lf 3482023)) (node (node (lf 10182981046450943836164) (lf 16643981419) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68723839311901) (lf 15504023779) (lf 3424599)) (node (lf 33537050976269) (lf 8412670172895966150788) (lf 136904835670185) (lf 131951059927056)) (node (lf 127005338427527) (lf 7449747535) (lf 1859795) (lf 1925283))) (node (node (node (lf 9731907719) (lf 16107724912) (lf 9731907719) (lf 9731907719)) (lf 12282388627) (lf 14967070875) (lf 3326247)) (node (lf 30238650327059) (lf 4362592303) (lf 1612345848116068390) (lf 3424615)) (node (lf 53330676293663) (lf 127008023044231) (lf 110016824881924623630630956) (lf 125354795368476)) (node (lf 15637815465) (lf 8781650092566125265038) (lf 16577781975) (lf 125355600674856))) (node (node (node (lf 113809185431687) (lf 125358553464916) (lf 113809185431687) (lf 113809185431687)) (lf 9076653868811560468630) (lf 16980287645) (lf 3359031)) (node (lf 100615985488019) (lf 11806208975238779502624) (lf 62129454243913) (lf 3539313)) (node (lf 15100813457) (lf 1044949476249747652) (lf 7449927727) (lf 117658348077086)) (node (lf 11879686285) (lf 114912858284177) (lf 1153060609606910140) (lf 126455917625396))))) (node (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 132505178579145) (lf 210014103650366)) (node (node (lf 113811198828687) (lf 136353669906516) (lf 113811198828687) (lf 113811198828687)) (lf 1499305) (lf 53332690034775) (lf 3522871)) (node (lf 118209782210711) (lf 17248559295) (lf 66528037642341) (lf 3473785)) (node (lf 1368227) (lf 745551) (lf 131407143362735) (lf 131951999451166))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 186922681532436) (lf 3187075)) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (lf 12819325083) (lf 122610245099679) (lf 3457353)) (node (lf 102815008792731) (lf 125907840344261) (lf 132506789404873) (lf 10939924496)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 8892402629997261095088) (lf 14227767331))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 132504104607917) (lf 1108007568553951382) (lf 3490067)) (node (node (lf 117108525670547) (lf 138554572243056) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472885) (lf 130307497435301) (lf 3391835)) (node (lf 1302559) (lf 98530627489893313900199942) (lf 909419) (lf 10940022812)) (node (lf 57727649128487) (lf 100949364644900102929432590) (lf 991333) (lf 16912449571))) (node (node (node (lf 13490004101) (lf 116561655005256) (lf 13490004101) (lf 13490004101)) (lf 12148056213) (lf 16980336853) (lf 3522857)) (node (lf 10256632915856606773254) (lf 4228243487) (lf 131407143297191) (lf 3178861)) (node (lf 10625756950164884652048) (lf 1646665) (lf 139104127590605) (lf 138548935098396)) (node (lf 1925293) (lf 53331750412305) (lf 17249018103) (lf 136350717116456)))) (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 132506252353737) (lf 141304224686305)) (node (node (lf 7674566190327676371080) (lf 126458199326806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1581237) (lf 53332690001951) (lf 3375425)) (node (lf 1237141) (lf 565315) (lf 66527500738601) (lf 3219847)) (node (lf 29140078370853) (lf 1794253) (lf 1974385) (lf 11275624488))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 62125695688745) (lf 117112082825364) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738222026805) (lf 1843297) (lf 3260747)) (node (lf 120409073901723) (lf 125907571875973) (lf 136905372803301) (lf 105562780467216)) (node (lf 30239321546759) (lf 13758931085) (lf 2056439) (lf 15033172003))) (node (node (node (lf 13356032135) (lf 15302418532) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 1794139) (lf 3277079)) (node (lf 14295474325) (lf 9298023808194401632412) (lf 1062975421309026468) (lf 3408225)) (node (lf 8191210140627843072142) (lf 113812943986823) (lf 2056427) (lf 105563585773596)) (node (lf 10920940892388331929608) (lf 14027448463) (lf 1024085) (lf 105564391079976))) (node (node (node (lf 13490266249) (lf 126457259802696) (lf 13490266249) (lf 13490266249)) (lf 1396149973036613654) (lf 16980386005) (lf 3260715)) (node (lf 14429642899) (lf 105015642808479) (lf 9076843046387410583718) (lf 3342703)) (node (lf 12953329823) (lf 12101532530700077023300) (lf 9298226494919463764140) (lf 98966650126366)) (node (lf 1532067) (lf 53331750395921) (lf 16980598971) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 125356540198966) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 8855446076609906966728) (lf 141303956250817)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2039989) (lf 6376087583) (lf 3506497)) (node (lf 1220745) (lf 1728707) (lf 62129453998121) (lf 3383707)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 13577312604388730732592) (lf 12215148598))) (node (node (node (lf 13221798021) (lf 131954281152576) (lf 13221798021) (lf 13221798021)) (lf 35737416572945) (lf 188022797295638) (lf 3350935)) (node (node (lf 29139004465157) (lf 138553901154406) (lf 29139004465157) (lf 29139004465157)) (lf 35738221977629) (lf 1585320401457250336) (lf 3359055)) (node (lf 1286173) (lf 125908377182341) (lf 136904835899561) (lf 117657408552976)) (node (lf 88859811120685952352403462) (lf 1695823) (lf 2056419) (lf 15435874339))) (node (node (node (lf 40134925950981) (lf 1925187) (lf 40134925950981) (lf 40134925950981)) (lf 12282405043) (lf 1794203) (lf 3178789)) (node (lf 117108525670533) (lf 35738356211759) (lf 61029808136231) (lf 3514795)) (node (lf 53328528793629) (lf 127008023109831) (lf 62129722662957) (lf 116558702215196)) (node (lf 97318121824393) (lf 16040845519) (lf 696373) (lf 116559507521576))) (node (node (node (lf 112710479126669) (lf 138551887888456) (lf 112710479126669) (lf 112710479126669)) (lf 1396149973036613654) (lf 16980385949) (lf 3391797)) (node (lf 12282159239) (lf 11806208975238779502624) (lf 66527500755045) (lf 3457393)) (node (lf 10805813393) (lf 114912455614661) (lf 7584211023) (lf 13087522846)) (node (lf 4094009381) (lf 62128917192721) (lf 17249050861) (lf 117659824472116)))) (node (node (node (node (lf 2483101701) (lf 131953610063926) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 14295916691) (lf 1157563659344150720)) (node (node (lf 10134659219) (lf 15772418144) (lf 10134659219) (lf 10134659219)) (lf 1116998272919437480) (lf 123710025195679) (lf 3227975)) (node (lf 32437673631771) (lf 55531042054213) (lf 136904835916005) (lf 3506559)) (node (lf 125905424130181) (lf 7315529805) (lf 141303419314385) (lf 1335363))) (node (node (node (lf 4765048839) (lf 13423370312) (lf 4765048839) (lf 4765048839)) (lf 106114751783057) (lf 135804653068487) (lf 3514795)) (node (node (lf 10537312403) (lf 16644923512) (lf 10537312403) (lf 10537312403)) (lf 95509714816837451367415836) (lf 8634112179769926238370) (lf 3473751)) (node (lf 12684861595) (lf 1630279) (lf 9150666052579048063144) (lf 136349106503696)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 1859763) (lf 16107044899))) (node (node (node (lf 110510650499207) (lf 16643981379) (lf 110510650499207) (lf 110510650499207)) (lf 12550824083) (lf 16846119067) (lf 3375401)) (node (lf 47832446984211) (lf 4362592287) (lf 13208364209916567142438) (lf 3457383)) (node (lf 35736342732817) (lf 7896134315035445444742) (lf 139104396091621) (lf 126454307012636)) (node (lf 10994736881380318609442) (lf 1712209) (lf 16577781943) (lf 126455112319016))) (node (node (node (lf 96217938927759) (lf 126458065109076) (lf 96217938927759) (lf 96217938927759)) (lf 12953510069) (lf 16980222109) (lf 3408183)) (node (lf 118208171532435) (lf 1441187619047604256) (lf 62129454243881) (lf 3252619)) (node (lf 8265006124671624773776) (lf 936859236700815496) (lf 110620845065368920025317422) (lf 123155906297886)) (node (lf 15906250925) (lf 132506252353743) (lf 25636487262) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x232e0aa82d905f5 0x62466c3430869 0x180a467c05d00c6 0x80c0a248d185ca) (w 0x19c00c48d38402 0x1c5c35d48d580c2 0x137246cc6a111af 0x10ec35f863d0dbe)) (q (w 0x18f61a185050362 0x234246dc7170cf9 0x1c4c38848dd8926 0x23862b9860091bf) (w 0xe7403c807d0121 0x18ec38d860280fb 0x127c1ce48e38d7a 0x38c13948e5894a))) (q (q (w 0x23a638b871491cf 0x23ae07580f10031 0x126c476c8e3086d 0x16cc22548ef81c6) (w 0x12841a58445888a 0x364196842e8897 0x20e414e87ce81b3 0x190c38a860491e3)) (q (w 0x201c2af87fa91e7 0x157c43e48f59006 0x20ba47bc8851112 0x20ea47cc60d0c16) (w 0x23ee47c88a50c32 0x23f6149828f0f9d 0xba617482eb03e5 0x23c247fc7130d21)))) (q (q (q (w 0xa643f349018536 0x1b32478c8f11202 0x241638a89038e2e 0xa5c3f34907896e) (w 0x180a485c2931213 0x1a3c486c6430e2a 0x24461a98050921f 0x1b7431d871b0c0d)) (q (w 0x18ee38986b88c0f 0xcac489c55f0991 0x245e29c84c8922b 0x10d4481c9030d75) (w 0x23ce47986cc9233 0x1a5c48dc6d70da9 0xbf448fc4b7123b 0x24861a8844885fb))) (q (q (w 0x1c7a491c4a3088d 0xa7440249258c7e 0xc02485c90b0f96 0x22a40f94927923e) (w 0x6660c28199033a 0x180a494c3530889 0x1c5c347492b85b6 0x190c34782fe925b)) (q (w 0x192c073492f8e2a 0x192e46d868e81cf 0x522498c2ff04e2 0x3543ab493382d2) (w 0x5a40a549358e96 0x24e633e8270926f 0x24ee3eb80d50f95 0x1b6c49ec7170de1))))) (q (q (q (q (w 0x201406a8886927f 0x18ce31986509283 0x1f2a328c5bb0bf9 0x23f647e87ed0532) (w 0xe2433886cb0d61 0xf0c21a494383be 0x25161a980188787 0x19ce0ef86370ce5)) (q (w 0xbfa4a3c33f0869 0x24144684949923e 0x5a408d494b896a 0x193637f864c929b) (w 0x24d406680cf0fe9 0x253e2b98604926b 0x25463e582870fd5 0x254414982810f99))) (q (q (w 0xe041d1838292a3 0x19de389867692a7 0x1b5636a89251255 0x21863e288610031) (w 0x24963ea829d10e9 0x1c524aac3530891 0x24bc302492d925a 0x2566497860292af)) (q (w 0x11224a2c3151289 0x1c14381495b8b82 0x24a24aec6930e07 0x128c222495f893a) (w 0x258e38b86da92c3 0x77a4b2c55f0b45 0x24f438a46718ce2 0xe724b3c601127b)))) (q (q (q (w 0x13624b4c4530756 0x15cc4b5c6430db6 0x25be49788e092db 0x1dae3b587770031) (w 0x1dde07a80f901de 0x1eb442388eb0ef9 0x23ac3bd49718eee 0xbea475c8430f52)) (q (w 0x175443649738c96 0x25de16d82fa92eb 0xc944bcc3a50709 0x107420f839d11aa) (w 0x15bc2d3862091ab 0xcac1bb839d08ce 0xc5446a842f064a 0x34c0618018864b))) (q (q (w 0xc9618a832511ab 0x24c24bdc06b0235 0x182444982db0472 0x254089814e92fb) (w 0x5940ae87370efa 0xcdc217497f82a6 0x23544b4842e9303 0x233e09288ce91ab)) (q (w 0x111a137c64b04dd 0x2372325c41b11aa 0x1c5634786430e2a 0x1faa46ac2970fe9) (w 0x20424b4c28b052e 0x17d42e149838516 0x106c32580ef04c2 0x24e632189388beb)))))) (q (q (q (q (q (w 0x9c2498c2db1261 0x190c33e898585b6 0x262634782fa930f 0x262e06580bf0031) (w 0x25ce16d897304e1 0x1c424c6c163056e 0x1c14349471191fe 0x117425548ff8cc2)) (q (w 0x53c0a483d1131f 0x261e4c3868e9323 0x13c0c3834d0649 0x1332192c4e709c6) (w 0x58c4b949938656 0x265e2468434932b 0x10d24ccc6430d76 0x9c4342863f0d82))) (q (q (w 0x1af231fc2db091a 0x266e38d86bd8e0a 0xb7c17f499d886a 0x1aec21a499f82ba) (w 0x1c1435246438c86 0xdcc4d0c6d10d4b 0x1c6c38286809347 0x180c4d3c271134b)) (q (w 0x1334102856c9353 0xb2c0f949ab8992 0x19863828660935b 0xb144d649af8dea) (w 0x24e649c86a0935b 0x132a4d8c5670991 0x17bc2e149b38ace 0x241430149b584be)))) (q (q (q (w 0x52c15382f0936f 0x18dc31a49b9829e 0x18de12d80ae8c6b 0x12c24ddc2f30c41) (w 0x26fe38f89bd9236 0x1a14360c6d70d81 0x270e03283849383 0x72a4e2c5d712d1)) (q (w 0x26a24e3c50b0326 0x17b42e149c985b6 0x124c17289a89397 0x273e1f884b6939b) (w 0x2746259891d05f5 0x20a248cc9190965 0x168a4e9c831063e 0x168c2b785ab03fe))) (q (q (w 0x8640ea81be8adf 0x27064e0827493ab 0x1994354c6d70d51 0x27660e7837313af) (w 0x8e428b89db87e2 0x277e1fb84b693bb 0x18ae316862b0009 0x69a316c0db04ed)) (q (w 0xc7c3fd49e1806e 0x19cc37749e38fe6 0x199e320866693cb 0x24e2343c6410d0d) (w 0x6e40f9493985b6 0xfc428b83728373 0x1906320867a86e7 0x133233dc9a10971))))) (q (q (q (q (w 0xdba4f3c18d0636 0x19b40ef49e987e2 0x1ab635683888cdb 0x1b4c37bc6f90ded) (w 0xdba4f6c59713d7 0x26d218fc31f0a12 0x8e44e345098846 0x174c2eb87fa936b)) (q (w 0x27be37c86a6938f 0xc7a055c0ab04c1 0x25ca18fc3f11272 0x1ae42134939855a) (w 0x15a426546398c72 0x189c31280048d73 0x189e2eb88068c4b 0x198a4f8c9c10871))) (q (q (w 0xcfc4cb46638df2 0x27d631f874c93e7 0x24624fbc2d904ed 0x61c4ea4919891a) (w 0x15fc16a89e493ab 0x27962ff8603042e 0x1fac4fcc5d5102d 0x27f62ea883093f7)) (q (w 0x13324ffc63f0fb1 0x17444114a01866e 0x10ec48184b69407 0x17544574903891a) (w 0xb7c2498602940b 0x282624687d8940f 0x31c505c125015d 0x283631f87ec818f)))) (q (q (q (w 0x23404a8077082d 0x247425c4a0f82ee 0x283c3a5816305fe 0x277402980590e56) (w 0xd441ab87f307e2 0x8e431f82db0fee 0x1fb430482211006 0x242c4ea8807037e)) (q (w 0x25a414b829d0536 0x178c0c381ab0516 0x283e257804f067e 0xa5c14d8a0d0fed) (w 0x283c2f54a0d92d2 0xdca507c4e30bb2 0x22221b9c99711b2 0xdcc41b48d98bae))) (q (q (w 0x18243e7882d1052 0x1afc4cb43738c1a 0x1a9e1b786a70df2 0x21f2508c063011d) (w 0x27842644a138baa 0x13324d9c5671366 0x98400481a70672 0x26cc1ce85ed0b86)) (q (w 0x2784210839c93c3 0x1c5c32f49b39366 0x26d450ac67d13c3 0x260c4158885130a) (w 0xa6c0d585d710fa 0x17ac2fa89b30c12 0x6fc0f081eb03da 0xc54131829d009e))))))) (q (q (q (q (q (q (w 0xc7c3ee4a17830e 0x24943e687cf0fca 0x17d44d98a170fae 0x6fc0f081eb03da) (w 0x17ac14e829b0c12 0x178c0c381ab06ae 0x13c18a833f0bb2 0x283c13184e509c6)) (q (w 0x27fc3e6431f8516 0x224c31f881e8beb 0xadc16f82fc924b 0x5dc0b689f50ee2) (w 0x164396809502a6 0x203c4ee83f100a6 0xbf611c848d0c7e 0x204c2f5897f12f9))) (q (q (w 0xcfc2ec892505fa 0xbf61ea83c907a2 0xbf4396c6090b55 0x6fc2fa8219043e) (w 0xcfc0c381ab053a 0xa2c50784e709c6 0xc5418f835f0792 0xbc0d342fd809e)) (q (w 0xc6c4e98091099a 0x14c02c86a70e5e 0x98c0c383731056 0x1834414882d038a) (w 0x240c071877286e7 0x1e22fac15302da 0x254049806308fa 0xf241c5833f0bea)))) (q (q (q (w 0x8ec4ed45f587aa 0xdcc2fa872f00b2 0x202441b83f10a2e 0x6ac306882d1052) (w 0xd7c1ea83c9067e 0x6fc10c81e1062a 0xdce0278187038a 0x17aa2fac2e511dd)) (q (w 0x6fc10c872d06e6 0xd7c1e48187038a 0x20aa1b9c04f062a 0xdcc48046a78bae) (w 0x138c2ec85e305fa 0xa2c50784e709ca 0x175c40842fd863e 0x175c43c431f8c7e))) (q (q (w 0x7841928351141e 0xa740df81ed13aa 0xa6c02781870516 0x176425784e30bd6) (w 0x784192833f063e 0x12bc14d81ed13aa 0xa740278187037e 0xbf427185d90bd6)) (q (w 0x1a9c0d58a0f0516 0x6fc0f081ed064a 0x17ac14e829b13aa 0x13c2ec818705fa) (w 0xa2c50784af09c6 0x524467811a85fb 0x1e2c3a0831f81ea 0x15fa192c15d02ca))))) (q (q (q (q (w 0x124c30284b7077a 0x1c3c374831f0f16 0xabc3a081df0cd6 0xbfc4b982370466) (w 0xc540c3898b064a 0xb6c46087c7009e 0x1a3c19f863f112e 0x1c6c33e87170d9a)) (q (w 0x6ac4c286810e0a 0xbfc11b8740863f 0x1d9c18f815302ee 0x83c110821f131a) (w 0x1a3c14e81bf0fd2 0x26142c7867d0e2e 0xa6c41d862105b6 0x12bc02781870356))) (q (q (w 0xbf450784d31046 0x138c2ec85eb0516 0x111a18fc5d105fb 0xd5c32543258836) (w 0xaa42e14373862a 0x1cc50842ab8556 0x139611b830089c7 0x25a407a89cd0edd)) (q (w 0x20042e787f506e6 0x17640c381ab052e 0xbf618f82fd009e 0xc7c19f81ab1419) (w 0x173c3fa42fd85fa 0x9be13782fe863f 0x10ba1b9c9af039d 0xb7c30144e78836)))) (q (q (q (w 0x1fc04a464b8936 0x19f62b985fe8cd7 0x1c6a340c93d0b29 0x12f427746a78e0a) (w 0x110a467c5d90a3e 0x127422148ef8942 0x108c22449018842 0x1aea080c5e10202)) (q (w 0xf4c2c546bb93c2 0x15ec2be89429207 0x164c49f84d88afb 0xb8c24a8942924b) (w 0xeec1cf855905c2 0x16542c986010bfe 0x1c5c38286f10e36 0x6c426f86db0dba))) (q (q (w 0x1bc42ca439f8ae6 0x24f622b81348777 0x164a468c49b11a1 0x181c26d497d8ae6) (w 0x262e1b6859492ff 0x1362353c6a70db9 0x23943b7498d8c0e 0x1b7a472c7f11002)) (q (w 0x128c25d46df8df2 0xffc25084ba8df3 0x1b6e4f086da935f 0x26ce44b849b0f15) (w 0x10da4e9c33f09b9 0x140c437499b9336 0x172444449d58a32 0x157c2fe49db8b8a)))))) (q (q (q (q (q (w 0x27d62fe88c293c3 0x27fe442857310fd 0x2342506c57309b5 0x11427748d19336) (w 0x285e242814e941f 0xdd250cc0d5085d 0x106c50c4a1b87ea 0x18d631a8004943b)) (q (w 0x133a50fc5cf110d 0x1641ba41ff83fe 0x145428788aa9443 0x28962fa87889447) (w 0x1cf2513c3550705 0x1a62514c239046e 0xd0c26e46998d36 0x126c4cd864a8d37))) (q (q (w 0x1b7638286dc9337 0xb2616482c103e5 0x10ba382c4bd09d1 0x8ec41b4a2b8056) (w 0xb7c4974a2d8e5e 0x14544394a2f8c96 0x38c4114a318a32 0x61c0e04a338f16)) (q (w 0x9860c482608383 0x16222c6c54b0b19 0xc541b245898a96 0xd8618a836086cb) (w 0xd7a25fc319097d 0xc4c19e435f862a 0xce61898338867b 0x6fa19dc3130675)))) (q (q (q (w 0x61c0e141bf830e 0xd8e18a83628387 0x15b22c5c54b0b15 0x6140d4456d8a92) (w 0x69e0c281a68353 0x2aa51ac5db0bd5 0x152c48140ab8552 0x15762a2855c8553)) (q (w 0xd1a0dbc183036d 0xc441a443478622 0x15fe2a3857e8693 0x65a0cac1810329) (w 0x5dc27141978302 0x240e07189f689c7 0x15f21e1c4990785 0x4c03e457d8a8e))) (q (q (w 0xe7e27f839e80fb 0x12318c6310009 0x18bc00246298c52 0x276323809c800b) (w 0x77a317c66903bd 0x1a2415141df8cde 0x191e35583888547 0xe22334c6af0711)) (q (w 0x1acc1c4466f8d62 0xe8635a83a08713 0x11421e3c6b7078d 0x1b1c22846898d8a) (w 0x114636484508d57 0x1a221e3c717078d 0x1c4c15146898e2e 0xe8638983a08547))))) (q (q (q (q (w 0x272355c7130d55 0x1c3434e409d8dae 0x18be386862e8d3b 0x191a314c70f0c51) (w 0x1bfc32c46478e1e 0x1a7e37f869e8cb3 0x77a002c6ed0009 0x1bb433441df8dda)) (q (w 0x18c636586308cd3 0x1972337c6cb0cdd 0x216400c465d8d1a 0xe4e1c980188d1b) (w 0x6218bc3170031 0xc3400c43138626 0xc5618a8018861b 0x6218cc3190031))) (q (q (w 0xe6400c438d871a 0x1abe3e980188733 0x62358c84f0031 0x210c00c46b3907e) (w 0x1ade41380188d6b 0x62362c8650031 0x211c00c46c790ba 0x1b2e40680188d93)) (q (w 0x6236bc8530031 0x1fc400c46ed9096 0x1c3639980188dff 0xe7200cc7530031) (w 0x1e841ce4017802e 0x36006839c8e1f 0x1c3a009c0130739 0x1ef4346439d8f7a)))) (q (q (q (w 0x12fe0c584be8d1b 0xc32055c1890155 0x62c18c430d8f3e 0x1abe3c786ae8633) (w 0x1aca358c7b50d61 0x1ea435a46b38f4a 0x1ade3cd86b68d6b 0x1b1a362c7c90d89)) (q (w 0x1eb436446c78f82 0x1b2e3cb86ca8d93 0x1bb236bc7b90dad 0x1e4c37f46ed8f62) (w 0x1c36393870c8dff 0x1f200cc7470031 0xae43b3407d800e 0x143c436470f856e))) (q (q (w 0x5c43047138a32 0x1c5e45f800d0026 0x14c4207832f0709 0x1cce16c88e68e4f) (w 0x1d4e390868704e5 0x1e8606180d30d5d 0x1e962e485c710f9 0x1ea63f983430ff9)) (q (w 0x1f4e40185730ff9 0x1fc640185070ff5 0x203615c82bd0e95 0x209e2e285c7115d) (w 0x20fe3bc82d9101d 0x210e2e385cb0ff5 0x3b607b80ed0dfd 0x180207bc8ff0395)))))))) (q (q (q (q (q (q (q (w 0x16dc27988478ae2 0x86c112808c9097 0x214e1f88374909f 0x188a33dc67b06e9) (w 0x8fc0f9485985e6 0x6c426d423f848a 0x180a42ec573048b 0x8e418048658912)) (q (w 0x28de3d2888693ef 0x28e62a285470b25 0x28ee0c181810395 0x28f621180ff015d) (w 0x316062812504b6 0x12ca51fc5d31159 0x12244328a41920a 0x145428588ac9487))) (q (q (w 0x291e24484b2948b 0x1a2a524c0810125 0x13720efc2bf03be 0x124c30242bf8362) (w 0x171c426468b85ca 0x29362e3888c9497 0x1c5a527c34f06fd 0x111c528c4a9094e)) (q (w 0x4c00b86b694a7 0x6bc13a4a55801a 0x29661f684b894af 0x12d2494c1051251) (w 0x4144aa4a5b936e 0x2976254844492ab 0x218252fc5cd1159 0x110a530c0ff020a)))) (q (q (q (w 0x169a531c5dd06a2 0xf1426c4a658a4e 0x184441243c5877e 0x17fa533c86310b6) (w 0xb543014a698a8e 0x29b61a884e894d7 0x12ca537c0370625 0x29ce48d8a718926)) (q (w 0x3400b80130d61 0x29de20d892094eb 0x29ba53cc6a90e11 0x25742f24a6f830a) (w 0x111253dc30112bb 0x20d452a4a7d890a 0x29f619f8a7c94ab 0x120a53fc4910c05))) (q (q (w 0x1d02540c42f0756 0xc52541c72308fa 0x1bbc2bf4a85802e 0x8b41198670950f) (w 0x3400986c89513 0xdd2545c891002e 0x2a3625b89a19342 0x2a3e17f88ff039d)) (q (w 0xbea548ca411255 0x174c4434a938d32 0x268e4d184b8952b 0x180a54bc90f05f5) (w 0x23a44954a998e42 0x11fc23587169537 0x181e3038244953b 0x29865308a510889))))) (q (q (q (q (w 0x2a7e34788db04e5 0x1b6c0e74aa185fe 0x2a961ab84f29547 0x1c5a531c41b14c5) (w 0x274a553c3fb080e 0xeac19d49d392c6 0x240648aa9885e 0x120c0b5808e9557)) (q (w 0x2ab61ca80810806 0x180a557c5ef0bf9 0x124c3c54a419482 0x26b42b285fc9563) (w 0x4c5374ab383e6 0xeac006833a956b 0xb6c1394ab7885e 0x1b8a55dc8db1573))) (q (q (w 0x12243374abd8d0e 0x12243564abf8922 0x1a1c13844898922 0x2b0e47486009583) (w 0x12ca17bc8ff05ed 0x2a8c26e48ff923a 0x7ca551c4f90362 0x13ba123c2470482)) (q (w 0x1122562c44d0b7a 0x26842584ac786ba 0xd2c1a98a849343 0x5c00986c6950b) (w 0x106c06c4ac99176 0xd2c25484429597 0x17e02f8382959b 0x13bc2748223037d)))) (q (q (q (w 0x8e40d88930959f 0xe0c4a984189263 0x2b4e1e5838295a3 0x153425f4ad195a2) (w 0xe0c015837c897f 0x2b5e19e837c95ab 0x2562550c2db1541 0x124c4ab4ad985b6)) (q (w 0x8e45504adb85be 0x2b7e064842e95bb 0x2612570c1b1151d 0x6c442e86e30d0e) (w 0xca4204837e95c7 0x8e456c406580ca 0x2b6621183168653 0x241625989050bfd))) (q (q (w 0x2902216c42d04d1 0x28540e64ae58926 0xf342c54ae784e2 0xdbc1df84b695d3) (w 0xf1425b43bf87c2 0xfe01f8346878b 0xd1e16b81b304e1 0xf141de83b909b1)) (q (w 0xc3c1b7883c8773 0x246c38443bd8622 0x2bae1f984b6878b 0x24c04a802700f1) (w 0x2bb60b184b2804f 0x12ea577c3ef0969 0x222578c4a507f2 0x127c0a6814b044a)))))) (q (q (q (q (q (w 0x50c03c4089872a 0x2540fe802d0766 0x3d4491402d811e 0x7f60218a0e8287) (w 0x1f92112c3c5096d 0xc5a491c7dd0a0e 0xf441b04a0f80c2 0x253a57ac44715e7)) (q (w 0x23a457bc2df0926 0x27ac25c4af98d9a 0x2be425c4afb8b2a 0x1f5428087de95f3) (w 0x2bfe2e587ca95fb 0x2c062b181a10995 0x13aa581c5130fc9 0x132a17ec4e905fa))) (q (q (w 0x12f42644b05897a 0x1122584c51f160f 0x1a9c26d4b0b8836 0x147c25e82fc961b) (w 0xf0c1e34b0f8bb2 0xf0e46b85770682 0x2c2a1e3c6a70c01 0x12f42e141098212)) (q (w 0x2c4e2ea884c9623 0x210258ac5d110c5 0x210258bc8630b9e 0x173c4314b198bae) (w 0x2c7614b87ee9637 0xa4458fc5d70fdd 0x123416d88e29643 0x2c962e887ee9647)))) (q (q (q (w 0x2ca64318b27852e 0x1c02595c48d15d9 0xa3c3f749999332 0x172c42f4b2d8b96) (w 0x2cc62e48840965f 0x1fba599c5c510c5 0x144c4f44b358b96 0x25da59bc30f0622)) (q (w 0x2ce615b897782c6 0x238a59dc34d09d1 0xb6c1888997091a 0x202c59ec82511c7) (w 0x172c14987ee967f 0x1c2448d84b29683 0x71c5a2c5e51687 0xbfc5a087d104e2))) (q (q (w 0x57416c86990d0e 0x1dd424982d91532 0x19b254cc8251092 0x7d415880e90c9a) (w 0xbec17f8273068e 0x179438586990d0e 0x11141ab88510a02 0xc3441e80170952)) (q (w 0xeac19b832b0ea2 0x21043f78a1d08fa 0x17242e58863109a 0x1e7442b85c50b8e) (w 0x51c001800110aa 0x46a000c84501ea 0xc34065800380c6 0x5943a88731024a))))) (q (q (q (q (w 0x193607a815302c6 0x2a6432682db0001 0x2cfc42288251092 0x622b880b1092) (w 0x19360bc81710261 0xc323cec5dd14d9 0x210242ac017001a 0x17142e4886308de)) (q (w 0x1122000c0011533 0x8140d34b3f8bba 0x2d1e09287509683 0xafa490c5dd1241) (w 0x2cb40004b498622 0x29e653c85e48003 0x2b5a596c32b085d 0xf1c26c4ad795aa))) (q (q (w 0x2d1c3ba4b4b8ae6 0x2d362ea87ee968f 0x2d325a7c84d052e 0xcdc537884d04d2) (w 0x21125a6c30d01a6 0x2d34217841b1232 0x1d4409a8163054a 0x11bc42480d308fa)) (q (w 0x2c725a6c30d0622 0x174c4264b1d8bae 0x2d3458e884096a3 0x115c000885f104a) (w 0x2d3414b80aa969b 0x12ea055c00110be 0xa6c0554b4d8802 0x1122055c00110be)))) (q (q (q (w 0x111a5a9c44707a2 0x5b44bd4b558bb6 0x2d66188891896af 0x2d640ae8163168d) (w 0x2d6623c8840968f 0x14a45adc5d90bd5 0x11bc5a3884896bb 0x209414b87ef1632)) (q (w 0x2d7e28f8b12968f 0xf4400b8b1d16b1 0x21142ed84470892 0x2b442b829b168e) (w 0x217c22b80ab014a 0xeac21740ab8002 0x217c0558b28815b 0xa4459240018002))) (q (q (w 0x2c762828b488157 0x12ca592ca9f05f5 0x8dc17f4b4782ba 0xd44294895296b3) (w 0x2d8e35384d896c3 0x19f25a5c3111695 0x2d8e188857316c6 0x2d962ec85250bd5)) (q (w 0x218a5adc51f16b5 0x176c42240ab8156 0xb6c4704b678bd6 0x110c026844696d3) (w 0x14bc5b1885a96d7 0x33c09a82ab097e 0xd644288013015a 0x1124242845d06ba))))))) (q (q (q (q (q (q (w 0x3e458b841b16d6 0x176c000800f10ae 0x11e400942ab89ea 0x117407c844906b2) (w 0xaac2ed841b16d6 0x2d42155c8570002 0x12fe15588410a3e 0x2c5e187831113d1)) (q (w 0x4145b1c3590889 0xb640ae82fe96db 0x2614590882496df 0x2d2437186870362) (w 0x2d42590c4f50fa2 0x12fc4288b210a6e 0xaae40582ab1082 0x2bdc41e89290ee9))) (q (q (w 0x212442d8825162e 0x1aa430586090c1a 0x12fe36f871d0dc2 0x2daa14ac295163d) (w 0x138257bc5db0836 0x216c2b984ff097e 0x6c42f583110c12 0x21042ed82950fa2)) (q (w 0x13fc5a5429595ee 0x210414a8b1a897f 0xb6c4c6429595ee 0x183442d88250ae6) (w 0x13fc3e844e18c12 0xc44270498d90b6 0x138414e898c89c3 0x2c9c43185eb0c12)))) (q (q (q (w 0x44058295090a 0x162a14ac2ab0bb6 0x13bc27481bd07ae 0xf2c210801289c3) (w 0xe0c4a98449088a 0x254e021804b0bb6 0x26362ed86150bd5 0x176c2de80f90891)) (q (w 0x26342704af786ba 0xd74277804b088a 0x182458d4b178bb6 0x112420d85eb1082) (w 0x157c2654b1b8bb6 0x2c6c2708444963f 0xd7457b84ef0096 0x4155829510a2))) (q (q (w 0x12c22442958bb6 0x13862b581a68557 0x1834055456b899a 0x2ac49588248157) (w 0x265c24686c10e3e 0x182c5944af78622 0x212257bcaf71092 0x1fbc58c8b1b88de)) (q (w 0x3c40a74b21852e 0x214153800f0c9a 0x4c0988135094a 0x173c420846d08e2) (w 0x2124007885708ae 0x12fa326cb2110c6 0xa743e844bf85b6 0x2593c4bf1643))))) (q (q (q (q (w 0xcac264464d8c9a 0x2d460d8863e9697 0xa54422829b1679 0x27c214ac64d1016) (w 0x1234495464d8362 0x145414687d0967b 0x17142e58a670fde 0x265c46b87010bca)) (q (w 0x217c47188250622 0x139a146c80b052a 0x1a1c55c4b718656 0x2cdc2898a7896e7) (w 0x2dd62548012966f 0x4d25bbc3590899 0x297222fc5ef08be 0x115c098801306b2))) (q (q (w 0x172c3f780d5015a 0x1724420841b08fa 0x211407c800f10ae 0x12bc42f82f30c3e) (w 0x11745ba813096f3 0x3c1a98479088a 0x4c459b883c8263 0x299c2e4884108fa)) (q (w 0x2ccc07c88570be2 0x2106422885f16f2 0x4c607c847d0261 0xa54000828d1081) (w 0x2106152893c851b 0x4c642b81311665 0x117c2af88410bf9 0x171c431884d08fa)))) (q (q (q (w 0x20f459b885b0b8a 0x4598800f0262 0x6146829510be 0x1fbc471828f1049) (w 0x217c00088450b96 0x1792000c80b052a 0xd541c041318e02 0x2cc40008b1a851b)) (q (w 0xdfa000c29510be 0x2cca22fc405064e 0x614a885f0002 0x2ba14ac24b0b59) (w 0x3bc060825b0846 0x112c4af80129083 0x215600988548897 0x2152471c55f155d))) (q (q (w 0x3e45b1485590ae 0x1c9e0338726927b 0x3e41a9845f0895 0x82c2b6444b80c2) (w 0x257e20f8b2c88bf 0xbe2557c4bd0999 0x258c5a44b1b85b6 0x20925a4c70110a2)) (q (w 0xfd42ca44bf897e 0x11bc58a4b63847a 0x217c14b87ef1632 0x8242b64a999532) (w 0x2c56061830c8413 0xef24b6c96d0d41 0x1364370c6e10d52 0x14d45a74b1989fa)))))) (q (q (q (q (q (w 0x13d43708b1c96eb 0x21245ba883d07e2 0x2142370c80b1532 0xa5c3f786e116be) (w 0xc444b683bc8dc3 0x2dd441e83f109ea 0x14ac4288a991092 0x2142370c6e10fa2)) (q (w 0x17ac2ec829b097e 0xa743e8880b0dc2 0x1b8611c8594897f 0x25b64058af7097d) (w 0x12fc2c785f11375 0x2ac41249bb9532 0x2482055c4bf1376 0x254c27749bb8846))) (q (q (w 0x14a41a885db159e 0x254c25e8b1292a7 0x215c14e82970fde 0x214242bc96d108a) (w 0x18344128857164e 0x202c0558863097e 0xc442b98b1890af 0xb6c300496d907a)) (q (w 0x2d3a589c80b15ef 0x23a45898571161e 0x25b442883bd0d42 0x2a64424883d07e2) (w 0x218c306882510ae 0x9ca055c4bf0156 0x241c30243bd81b6 0x2ac28b8b20897f)))) (q (q (q (w 0x254a055c857107a 0x12344664857897a 0x216c2978b4e92db 0x18245944b138156) (w 0x17ac055c0ab10b6 0x2d444284b199626 0x202c1888b190bb2 0xa6c4128a991092)) (q (w 0x2ac5b3829d0fa2 0x1dc04b40ab9626 0x211c5874077881a 0x209627a85e4881b) (w 0x217a423c32b160d 0x2cd2583c0ab0b8e 0x21341958b13943a 0x212459b883d160e))) (q (q (w 0x2c66055885f1532 0xfec298832b06f9 0x2c4c42f4b1d8696 0x6c43e84b138156) (w 0x2144172819d1352 0x16c42ee87750996 0x111422484850952 0x1fbc420839301f2)) (q (w 0x4405879f0b96 0x216c2af80ab10be 0x17945a487d08eeb 0x202c27a85330a3a) (w 0x29ea3cfc0ab10be 0x14043f78163056e 0x2144420822b14ce 0xd5c18685a70b46))))) (q (q (q (q (w 0x1dd41ac83d30792 0x20f458983370f3e 0x2124000855f163a 0x17c4055885f1532) (w 0x216c20d847d0ea2 0x11e423388551632 0xc360e285408003 0x2ac42f80011495)) (q (w 0xd664cc85e48003 0x2124188854189ea 0x1dd6055885f1532 0x2a64424831106b1) (w 0x2cd21acc0ab10be 0x214425e84cb033a 0xd6428c85010fa2 0x217c583884d0abe))) (q (q (w 0xd6642d87750156 0xd3c0148b151659 0x13441be83850b7a 0xfec2af832b0992) (w 0x1dd41ac883d1496 0xd66055885f10b6 0xe123bac16305f5 0x584398806b07fa)) (q (w 0x2c1c426832b1232 0xd6459b883d0622 0x11f43a88001108a 0x212423c846710aa) (w 0x1504055885f1532 0x21241888001108a 0x6055885f1532 0x111403083cb06fd)))) (q (q (q (w 0x34c4c0435981f2 0x1cc6030811a8a83 0x2ac42f80011665 0x6055885f1662) (w 0x2622055c1bf09d5 0x111a3a8c2b702c6 0x16f4264479f8842 0x20f653c83709017)) (q (w 0x21162668b410991 0x2cbc3f7484d8b7a 0x214600082810516 0x9f242ac0c312bd) (w 0x114c256485b8bc2 0x26061c784ac92bf 0x69a192c5e10649 0x5c35a49898406))) (q (q (w 0x26664418013001a 0x292e06080d10d69 0x1114223835d15b1 0x17741af4a678bba) (w 0x29da53cc4eb09da 0xdc0d34a778bba 0x2b6626482011533 0x144c2f24b078996)) (q (w 0xa9e15381349627 0x2c561fc84050025 0x2b2645d800d1591 0x52a58cc0f11299) (w 0x295c0ca42a7854e 0x19b4318865901ca 0x123421b41958ce2 0x9d434286c11643))))))))) (q (q (q (q (q (q (q (q (w 0x1a143608436964f 0x2cbe2e787a69653 0x2cba598c5d10f21 0x1eac2ed84470836) (w 0xb6c4d48485091a 0x1e640c1828b0f2a 0x14c0a9811a965f 0x198c34781c905fe)) (q (w 0x261416d868311b6 0xa2c3c687950472 0x2cce0c08183053a 0x18243df87990162) (w 0x2cbe14d8b2f0f8e 0x1ebc30a8b330f7d 0x2c414d8799165e 0x1a1c39088e0965f))) (q (q (w 0x2cd614b87909667 0x2cd2593c183164d 0x1ebc30587c70ba2 0x3d43ca87ab164e) (w 0x2b72593c0db01e6 0x18243d787bf02ba 0x1e542e887c70c16 0x2b7614e828b0f1a)) (q (w 0x1f1a59bc8e90c95 0x2b743b44b418ba2 0xa6c3cc80db164e 0x1a3a3b4cb2f166a) (w 0x1b6c26d4add966e 0x283650687b6964f 0xe12597c5c50f85 0x1a7c3754b358826)))) (q (q (q (w 0x1f1c48a87a68dd7 0x17fa48ac5c50b92 0x8e451d4b37891a 0x157c5824b498a2a) (w 0x14043d987b7033a 0x144c3df84f50a1a 0x2d7e46d8130969f 0x2d3e5a785190f19)) (q (w 0x1ae24e0c9c1086d 0x12f448a4b678342 0x143c3d187b70f66 0x179427a8b4f0a06) (w 0x198c3808b490f7e 0x1e644c2868311b6 0x60c149828f0f1a 0xa043ca82970f86))) (q (q (w 0x29b625e8a6c922b 0x188a5a4c16113bd 0x15cc5864b4f8bc6 0x26943004b0d91c2) (w 0x2de6242867c96eb 0x2cba5bdc48d1391 0x245648a87c7052e 0xf4c1af4b2f9662)) (q (w 0x16462b885909663 0x1e423e1c5cb0f85 0x12c25bec9150bae 0x11bc3d34b7f891a) (w 0x2df659787c716fa 0x27225c0c5d50f65 0xa2c3ca49c98306 0x2df43d7848d1392))))) (q (q (q (q (w 0x2e023cac29b0f32 0x14de48a87910a6e 0x1f0a3d7c2df05f5 0x1e5648a87910f2a) (w 0x10da4e4c3df096d 0x18245a04b7d81b6 0x2e025a0c9150f22 0x1e445a08a350a5e)) (q (w 0x2d063ca87ab122a 0x28325c0c33f0701 0x197c3d989630a3e 0x1e6411c8a3b0baa) (w 0x60c29b878d0536 0x2d043df89150f22 0x11f43a2453789ea 0x2cbc13287c7056e))) (q (q (w 0x60648a87910302 0x1ecc3d188570f6d 0x28ec4da851709fe 0x8e40c086790cc6) (w 0xa2c3cc87690f1a 0x14dc51a829b053a 0x24543c887bb0306 0x2d043df87950f56)) (q (w 0x6042eb87a68303 0x26ea0c0c9150f22 0xf342c6418381de 0xce229bc5a50b5a) (w 0x105425d458d806e 0x1a9c33e474582fa 0x1e440c087c28d4f 0xed422f4181922a)))) (q (q (q (w 0x1da620d8b5488bf 0xbf23c6c0d51495 0x176458842fd8bb2 0x4262f081088f23) (w 0x2b6a3cac4ff10b9 0x16bc425479982ba 0x1e9e27c86068f47 0xf0a3d5c38b1559)) (q (w 0x16c427843c38932 0x13e4122449989da 0x13c620f8aaa89db 0x229a1e1c3e30785) (w 0x2ad23d9c5030a1e 0x275457e47b7802e 0x1efe1d5858c8f77 0x131601b84c50675))) (q (q (w 0x1c023e1c34309b1 0x22a453a46438c86 0x5440b481348f8f 0x37c13a484b829e) (w 0x189432480ba84eb 0x171c45f40bb8302 0x171c44c485d9152 0x22924dac8a3122b)) (q (w 0x241c33e49bb8b8a 0xb6c54f82f8920f 0x9c401d80e8941b 0x1142224a3b84e6) (w 0x1a0430240418082 0x102c200800c8d03 0x176c30485ea9497 0x27960c089e494eb)))))) (q (q (q (q (q (w 0x15f21cfc181073d 0x604312457d8302 0x160c080048c4b 0x18d2314c1810c51) (w 0x60431546358302 0x18c60c086308c57 0x19ca338c1810ce1 0x60433646738302)) (q (w 0x18be0c0862e8cdb 0x2a224a1c1811285 0x6040ef4a898302 0x6060c0819483bf) (w 0x65622483d112bd 0x1d02536c52114d9 0x242555c87707e6 0x159410185a707b6))) (q (q (w 0x281c54987208acb 0x169a503c15d05be 0x1912549c20503f6 0xfc434046458c4a) (w 0x2ab61f885948d03 0x1bb255ac48d0c09 0x227c00b800d0026 0x18d631a838895b7)) (q (w 0xbec18082d31511 0x6e60c381b895fb 0x2c4607c80410235 0x1112192c0fb0649) (w 0x39a597ca6706c2 0xd7427740e78c52 0x2ea0ddc5dd0376 0xc7431a40bb8136)))) (q (q (q (w 0x2d062e588be8c53 0x17f25aac5c51185 0x132a5c1c5490a9e 0x15241c884c90b1a) (w 0x14845a5458d8a9a 0xd7a5c2c54d0a92 0x172445f4b87808a 0x13ac02784e89713)) (q (w 0x220a5c5c54d0a96 0x1a7c1a44b8d8b92 0x172c4004b8f8d5a 0x285650a81ce9723) (w 0x6c41384b9384e2 0x15342a48b4a972b 0x200416385fc9697 0x153c2e285cb1186))) (q (q (w 0x1a325cbc8bf0a92 0xb9413b468d8186 0x3ec3c2881d0362 0x73a5ccc0db01ea) (w 0x18345c14b9b8362 0x2e7629c8b4a9707 0x1bd45cfc7030bc9 0x106c2f085c29743)) (q (w 0x2e8e12b854d0a9e 0x2e0c40085d11185 0xa465cb83090522 0xa4212bc2571721) (w 0x11f43b042918616 0x171c3e347619186 0xe442e488831696 0x13221c8c39b072e))))) (q (q (q (q (w 0x79c54cc4cb1532 0x212a5c1c54d0a92 0x212e007804d0092 0x227c30a84150b45) (w 0x15342a4854b05fa 0x13402489b8972f 0x168c3078b54974b 0x15242a58b55882a)) (q (w 0x9441298b97117e 0x2e9e14881ed03ce 0x2a86071815d1541 0x5460a8816b0269) (w 0x11c5508785029e 0x2244255800f0096 0x177440e82f1037e 0x152c27484990bbe))) (q (q (w 0x15341cd839703e2 0x9445d3889f0456 0xa4441a81ed03ce 0x1240a88ba4808f) (w 0xbc41cd800f009a 0xc520a8c1ed03e2 0x10ea01ac0350142 0x2d5a050c48d1646)) (q (w 0x28406d814d006a 0x104c0b6806b070a 0x6ac3c2815114f2 0x10c431f8aa10956) (w 0xe6c1cb87bd0a96 0x2e9c44f822b0a9a 0x20d40f3825104a6 0xbc440e8047067e)))) (q (q (q (w 0x28614881ed03e2 0x22442ee835d0155 0x15340f6854b0142 0x2e0c45440a1808e) (w 0x72c14088010326 0x14642f2870b0cce 0x1f8c115835110e2 0x9441298b97117e)) (q (w 0x11c14881ed03ce 0x2842ef84eb0356 0x532055c54b0a9a 0xe145ab803504f2) (w 0x1ef403580f302da 0x79c12982510826 0x256201ac1ed0522 0xd43c282df02ba))) (q (q (w 0x2244255835f091a 0x177c2758b8b0156 0xe6c1cb854b0142 0x2e9c44f822b0a9a) (w 0xd60238291106a 0x46c06580bf0629 0x171c454404782ee 0x149428e885c8143)) (q (w 0x7b40f38253006a 0x66426540358522 0x15240f881ed1152 0x2b0438540ab8a9a) (w 0x171c055880082a3 0x66601a816b8b96 0xd40cc85230141 0x14ac0ea84ea8333))))))) (q (q (q (q (q (q (w 0x152c0cc88bf0bb2 0x1a3201ac0350a9a 0x238445d419981a6 0xd4458873b049a) (w 0xae43b0424d91d2 0x10cc13b4279856e 0x22a45a588708a57 0x19ca31fc4f70a02)) (q (w 0x2332157c2af056a 0xa7445f468d91ae 0x1ac1c1476182d6 0x175414b88008f7b) (w 0xa5c5c1485d9152 0x22a2550c76110ba 0x6c44c24b4b8baa 0x2e2e38586871707))) (q (q (w 0x15242a58b55113d 0x7b40f3825304a2 0xa4455088bf0ec2 0x2e5e06d8b2096ab) (w 0x2e965508391117d 0x95e168825710b5 0x9e42ea858d1151 0x95c17c82811002)) (q (w 0x1a1c11586991732 0x140c5d285e50e16 0x2a8445f87610fc6 0xd44588291106a) (w 0x95c5c1881c84af 0x140c2f2870b0d0e 0x1d8401a88b10fc6 0xa4441a8aa1117e)))) (q (q (q (w 0x95c4b6889084af 0x21c42f2870111ae 0x22fc2818b55174a 0x1f8c01a88b11542) (w 0x191402d42578ec2 0x9e632c866c80b7 0x79c129852f10b9 0x163612b81ed0522)) (q (w 0x1632322c52f1695 0x27d20eec25703ba 0x15242a782ad0572 0x20045d188828a9f) (w 0x2e422c6c5cb0b92 0x19660ee88bf0502 0x94c2f2824d0e01 0x79c0f682550116))) (q (q (w 0x22fc148825709ea 0x196440e82db03ba 0x282126c291106a 0x77445f82570a66) (w 0x1a1c295424d849a 0x14ae5c585e484ab 0x196440e824d0fc6 0xd4458825709ea)) (q (w 0xa4441a81dd117e 0x10c0eb81c283bb 0x93602782aa83af 0x258c0ee81ab0d35) (w 0x21c428085e50e02 0x207212bc0351162 0x20d40ee81ab130a 0x163438586870522))))) (q (q (q (q (w 0x22c443885010bca 0x95e12b8891006a 0x75c1bf832b0141 0x79c12982510826) (w 0x7b412b81c3009e 0x28601a829103ba 0x7740ec839104ad 0x772050cb8d0142)) (q (w 0xa2c0e041c383aa 0xd40ee81ed0386 0x233201ac0a1117e 0x123459b871b0d7a) (w 0x70e1f88b7e8143 0x75621780cf0905 0x250a0ebc8ff0601 0x24aa0ecc5570aaa))) (q (q (w 0x267433e41dd925e 0x94636e87c283cf 0x2d2a0f3c34303cd 0x236c5ca88b10a3e) (w 0xb6c57042578d1e 0xaae5998b948523 0xe46470892d05f1 0x2a822aac04906c1)) (q (w 0x155e14b88010c8a 0x22ec11c825705f1 0x200416d854f0aae 0xa5c41a881d0fc6) (w 0x17a414d828b053a 0x153e5a082579542 0x1f8a2abc4930f09 0x3f406340ab8156)))) (q (q (q (w 0x2e22063c41f04ba 0x11bc5c6425d84ae 0x19165c288a88b1b 0x19b22a7c54f1001) (w 0x20940b546598af2 0x1a6e486870082d7 0x19f23b0c04d06bd 0x179438087c391d2)) (q (w 0x209634d85e49003 0x22fa098c9630261 0x163646182570b1a 0x1632322c64510e1) (w 0x227c12b88bf0b8a 0x146428680aa8b1b 0x2ae27a8257117e 0x207242dca9b0e01))) (q (q (w 0x22fc2f2885b0502 0xa3c41a481d84ae 0x1634246881d903a 0x12dc0b2873a90bb) (w 0x1cee2c683df0826 0x95c45f885d1721 0x227e0b184b890bb 0x15242a5873b14c9)) (q (w 0x143274035806a 0x7e42cb40059476 0x1cee1f884b08c9f 0x95c45f881d1721) (w 0x230e0b28b58903b 0xd842e38b2d1151 0x7b4178884b0332 0x106c1cd839703e2)))))) (q (q (q (q (q (w 0x21744488485064a 0x124c3c28257117e 0xd820f6c58d103a 0x2c44217811b06f2) (w 0x17740f6816f072e 0x124c3c28445088e 0x121412e88830836 0x163440e885d1122)) (q (w 0x23fe024814a9097 0x33c0618199026a 0x1e140f6816f1096 0x111422385dd0926) (w 0x7c412e88830836 0x2174448858d0736 0x16320ccc81d090a 0x66407a881d0aae))) (q (q (w 0x2c820ccc85d1122 0x146432241ed91ae 0x220c31f88b10a1e 0x13d412b88bf04ba) (w 0x123401a41f18332 0x2e7445485071176 0x22c40b587091236 0x13d412e88830c7e)) (q (w 0x7c43f1858d0332 0x153a01ac257117e 0x66401a88710156 0xa3c5c840359122) (w 0x95c45f8035106a 0x22a40e984ca806b 0x1e7453c88710a1a 0x7c43f180350376)))) (q (q (q (w 0x974441863f1162 0x95c45f819909ea 0x152c1cb85490a9a 0x2ae09d82f8806b) (w 0x1b1209dc1f70ce1 0x14c42d6416b80c2 0x65c0e541998abe 0x7c611c8a3883a7)) (q (w 0x95e00e802103a1 0x99212ec2811045 0x180a15ac18f056a 0x1ec028439785c2) (w 0x8d4117866c8737 0x157c29884d0845f 0x183c308882e846b 0xbe01789888a0f))) (q (q (w 0x15261a2805506e1 0x13222a5c1b109bd 0x37c139454d8a3a 0x155e2b481a68a9f) (w 0x200c2a6c4bd0a99 0x16363fd87fd11ea 0x1f20f9c03503e5 0xd4174407d806a)) (q (w 0x18fe01a89aa85d3 0xb222b7c0350add 0xd44d642c9806a 0x3601a800c8c8b) (w 0x4a11fc035047d 0xd400b4013806a 0x1e1601a8ab2802f 0x91a3cec035156d))))) (q (q (q (q (w 0xd45424247806a 0x112e01a844a8fc7 0x215a40ec03512a5 0xd458a4835806a) (w 0x215e01a8a4a9097 0x6e23dbc0350f6d 0x26c0734035806a 0x3ac36240e790a2)) (q (w 0x217600686fe8373 0x165a438c2811029 0xb5c33848838472 0x3400b86ca9123) (w 0x22c62b986e09153 0x3445dc0170d89 0x22fe20283f91096 0x217600b801310b9))) (q (q (w 0x243600680170d5d 0x3c404282a7029d 0xa9e0398038810b 0x22ea496c523155d) (w 0x10e245dc00d0026 0x2e0421c492f868a 0x394497443981b6 0x5a40b68722925f)) (q (w 0x1d0c0bb872492a7 0xbb40f9495392a6 0x4c00c42ed85de 0x24324b6c00d002e) (w 0x4c454490d8026 0x18a619086289153 0x3f607e81030dd9 0x40e24f84a510b9)))) (q (q (q (w 0x13aa4c4c5790b25 0x117c01c499d8552 0x26b64f585949357 0x1ae24bfc57312fd) (w 0x3c443049eb8336 0x87c0a749f581d6 0x102c38b4a398442 0x14c1b8440b8802)) (q (w 0x292e25287169477 0x16a2044c12d0111 0x2c8c21b4a658b0a 0x86c0a74a79891a) (w 0x266e071899a950b 0x28254dc57109d5 0x173c41140a18ae6 0x2abe2e788a49543))) (q (q (w 0x6ce2ba81b309b5 0x201a2bac0eb0dfd 0x174c3fd4ab38b9e 0x23fe02688fe956f) (w 0x242a570c4991169 0x1342588c1c50b92 0x217258ac561064e 0x2c42591c46308e6)) (q (w 0x8c44c44b118bae 0x6e607881b88463 0xe041c283c906c9 0x2cce2b884989313) (w 0x1c6a59bc12510c1 0x16c4266425184a2 0x2d2e1e384da9683 0xbfa599c33f1665)))))))) (q (q (q (q (q (q (q (w 0x2525aac165047a 0x247c5aa4b7f8102 0x188a5c2c3f702ca 0x11cc38b4b898b1e) (w 0xf3438b4b8d88c6 0x2bc423187169723 0x13ca5ccc87508e6 0xb4c4484b9d86be)) (q (w 0x228c0b88b989123 0x277e0b289de9733 0x2e8e07580f10d6d 0x20625d2c2a9161d) (w 0xd144f84ba78516 0x14a42f549f1835e 0xf5c1ed89b89753 0x26444674bab8b0e))) (q (q (w 0x162c11182270452 0x286e02c8a1a975b 0x2ada5d7c3f31441 0x2844014bb18a6a) (w 0x1fb25d9c7fd0ff2 0x2ede14d8bb5852e 0x2eac5d64bb98bae 0x2cc65988ace975b)) (q (w 0x2a3654680590e5d 0x2172187c30f0c51 0x14d42f5462988a6 0x2ef62c084989777) (w 0x70a0bac1750ed9 0x6bc4e049ed93da 0x175c40241af81ca 0x2ee42e4828f1383)))) (q (q (q (w 0x2f0610c8498977f 0x155e26485570999 0x2f0e19781a50999 0x16925e2c04b09dd) (w 0xfec2d64bc78ae2 0x17b412383270f6e 0x1ed23dbc4cb0992 0x62c3c7850f163e)) (q (w 0x248a5e4c4f5030a 0x28c43ea49239446 0x1d2428a87629447 0x238c2db87b69797) (w 0x1f2a3dbc55f13c2 0x22ca5e6c8030a2a 0x24b25e7c7df0a2a 0x19f2496c32f033e))) (q (q (w 0x2e645124bd18e42 0x2f4e4ce84ee944b 0x6623dbc5310f6d 0x2f243e04199881e) (w 0x1aca5e4c515038a 0x2f5600b800d0026 0x29525ebc8e3048d 0x27842d285ed0b02)) (q (w 0x132410081fb0756 0x157c25e84cb1532 0x140c41888371066 0x13d40e2850f0a2a) (w 0x2ef61a68bbc8403 0x2f66231847314a9 0x168a4d8c3271361 0x7cc52a858307f6))))) (q (q (q (q (w 0x1e6c4f088e30bda 0xddc5e04bdb8abe 0x19142c185a30b4a 0x2d9c264832717b6) (w 0x140c4148833097a 0x157c27a879b0a32 0x2f062e4883896cf 0x21d25dccbb9177e)) (q (w 0x19aa5dfc5250a4e 0x160459d466b8486 0x2f6e2c285a29677 0x16bc2d88b0713c1) (w 0x2c1e29786090abe 0x2f76304852f0bd6 0x7ec26549c7938e 0x271c4e04bdf9532))) (q (q (w 0x2cce0d58b32938f 0x12625f0c34316a1 0xcfc4c285710356 0x235c47489970c0a) (w 0x2c1628e8b0497c7 0x207a36dc6db09b9 0x1aec0e44be58516 0x2e544d2894e8393)) (q (w 0x26965d68b0e8d77 0x2f9e01580290999 0x15c42b98b0f1031 0x181e16d860697d3) (w 0x1f4c3fe87eb09fe 0x1fcc5ae8beb8516 0x2fb62468bb91006 0x2ee414586070fd5)))) (q (q (q (w 0x1f2c5ae87fd09fe 0x5c45788b228c0f 0x1fe4303849b0ede 0x1fcc5f68b5d0fa6) (w 0x175c3e589c71006 0x15c458787fa8c0f 0x269455b4bed8ba6 0x1dbc06d872b02da)) (q (w 0xb6c2fa8a79170a 0xbcc218828b12d2 0x1fe424688031772 0x12344018bb917d6) (w 0x1f2c303860b0ff2 0x155a303c9c70bae 0x2fae00389a58672 0xf8c1e185770775))) (q (q (w 0x1a0416d89688777 0x174c3fd8b0f0ae2 0x2ecc2468bb90472 0x2ece4018517095e) (w 0x182c2e98b5b0ff5 0x175c3e58bb30ff2 0x12ec239810297df 0x1b825f8c1710c16)) (q (w 0x1fac1ef854b127e 0x126c3b7828b17e2 0x1f4c3fe87a903ce 0x145c5d987f917de) (w 0xd9c2eb88030f96 0x181e4e38bb90c0e 0xcbc08d80330999 0x181c4e0493f80ce)))))) (q (q (q (q (q (w 0x2fbe02e88609767 0x21c04182291739 0x29b62ee8a6c8107 0x2ef258ac5311629) (w 0x14540f84b9d8a4e 0x666307819883e3 0x25f2293c5271675 0x140c5cd497d89f6)) (q (w 0x2b162ee8ac49677 0x2ea02dc85100b5 0x17c42c640bb90a2 0x22600780888b1b) (w 0x2e3a50dc5171435 0x3c04243118622 0x7662a281d8810b 0x1592041c2210105))) (q (q (w 0x2d9c10042218492 0x159653489e48403 0x21221cc1130871 0x100c1104085872a) (w 0x27963058b5c8443 0x181a5b3c26312d1 0x2ca44814607852e 0x2262481c0e30936)) (q (w 0x15c31a4b2997c2 0x1414459463587d6 0x16142d54b8f8a2e 0x2e6e14e86068b57) (w 0x36c0d58bad09d5 0x17641798ab9130a 0x2e6c4e04bad897a 0x292e24f8a4a9383)))) (q (q (q (w 0x27023b0c3d30ec1 0x2ef65cd88210502 0x15fa5f9c0610705 0x1ec01646eb8dd6) (w 0x104406080d110c2 0x3460b8806b16ae 0x22d45ce847f0e2d 0x11ac4d481ab0362)) (q (w 0x270414987e705b6 0x2ee45cd848d177a 0x1d9436a8b2a97eb 0x2e6c5dc848d17ea) (w 0x183c5124bf5977a 0x2e6c1b38bf51146 0x2eac38b4a25977a 0x1d9424c846b08fe))) (q (q (w 0x10d45958521067e 0x6c435e891b116a 0x26a438d871f0356 0x36c39f816d1256) (w 0x228c2468a79170a 0x23142fa878905b6 0x22b414987e7144a 0xbcc13589c10ba6)) (q (w 0x2fd65cd8bbd1772 0x21840448473002d 0x126449f834d06aa 0x22d42b884bd0a42) (w 0x9c447086010356 0xbfc34788db11d2 0xb6c068873f02be 0xa4c3f388c50472))))) (q (q (q (q (w 0x34623b876502e2 0x10e447085211169 0x1a1434386c10e42 0x36c4fa8273065e) (w 0x17d43c48bf501a2 0x174c4568a25118a 0x2ee45de82db1382 0xeac19c40d19736)) (q (w 0x12f458284c9034a 0x137221cc55f0a3a 0x6c413886c1957a 0x22d41a18505127f) (w 0x22b414984390fce 0x270421288c50ba6 0x21d45dc8bbd05b6 0x4ea4e0cb9b01a2))) (q (q (w 0x1aac31881d10542 0x109c190830f06d2 0x18ec35e82f9086a 0x1c6c0d686990cce) (w 0x26a406f87210e32 0x22f447681af1256 0xeec5de82db10be 0x270428b8bb90472)) (q (w 0x4ee5cd80d110ea 0xdc20d7c6390cfd 0xc8628b836f0c6a 0xc3c19086390d45) (w 0xda606f80e50866 0x194c09c82a10245 0xbfc17c8669013a 0x6bc347831d061e)))) (q (q (q (w 0x9cc4f8868511b6 0xeec09d849506d2 0x217c45e85170472 0x2ee44e085f505b6) (w 0x2e6c0688875177a 0x27458887e6813b 0x13fc0e5409d9736 0x48e0d8899481a3)) (q (w 0x4ee1aa81bd119d 0xbfa0d7c1b113b9 0x181c51f40ab8156 0x265c11581c88543) (w 0x2e741a485a70356 0x1c5c34e83b71756 0x12f428d89b10dca 0x157c2c784c109a6))) (q (q (w 0x726553853106ce 0x2d4426a89a70c09 0x36c0e488b50362 0x123416d88ed01ca) (w 0x20842fa878902d2 0x7262358bb905e6 0x1c5c5ce81ab1351 0xb6c24684bd1362)) (q (w 0xda623585311772 0xda445a81b115cd 0x2ec010801d0392 0x394131809d026e) (w 0x208424682db11da 0x2aa010cbb90502 0x274434c82b11512 0x2cac0b186310db2))))))) (q (q (q (q (q (q (w 0xce205cc48d0172 0x147425e84c908fe 0x8443a8be1116a 0x6c3b284250abe) (w 0x217c04d80b90176 0x2740728263117a 0x123441082db11da 0x2cda010cbb90502)) (q (w 0x8644c8814900a2 0x25403a82530436 0x1c5c04083fd011e 0x1460b4806b08fe) (w 0x145c1ba89d704ad 0x1cfc028887507e2 0x231411c8b8508d6 0x6c011801d0042))) (q (q (w 0xa8405c87650176 0x36c04d80e50f12 0x208416d88ed0bea 0xbcc5d982630502) (w 0x1f9c451848d1772 0x10c430388bd10be 0xc3c190401d813a 0x8e16d86ba8043)) (q (w 0x1b0a028ca851371 0x1b044c2409b9582 0xa0441080b98362 0x10e445a85050686) (w 0xa843f38425138e 0x12bc5cc8bb906ce 0x8205dc607003a 0x9cc30184950866)))) (q (q (q (w 0x235c47486a5125e 0x2ac347869311b6 0x86140882105b6 0xeec23b8765016a) (w 0x231411c85171766 0x2745cc8bb90176 0x217c45e801d095e 0x208205dc6070fce)) (q (w 0x1e242fa81c98502 0x2ecc30380bb0437 0x94e37b86828177 0x6fa187c4770039) (w 0xd341ee8499010e 0x22400b83f91756 0x292c5ab873110c2 0x14845e189b113ea))) (q (q (w 0x2261408171097a 0x23a404488e11169 0x208416d80ab0d1e 0x20e411c80b10502) (w 0xeec01040898fce 0x22f404488750a2e 0x20e411c82a110be 0x183c46287e70c26)) (q (w 0x2d45d9801d0176 0x274303830f0eca 0x765d986070436 0x72010c60916c9) (w 0x1c4c3ea401d9622 0x1f7427b87de8113 0x140c44d409d8f66 0x140c3f240ab8fb6))))) (q (q (q (q (w 0x145445040b589f6 0x14343ee40bb8fb6 0x288a044c7130112 0x1e3a10dca311606) (w 0x14643ee42a19792 0x2ccc302430f8a1a 0x235c246899702a2 0xce2190c70111d2)) (q (w 0x721b4c3770746 0xb6c190401d8b92 0x12f456c8b0486ef 0x10ce1aa8314884f) (w 0x10e63fd84f70ff9 0x15c413e82d10c09 0x36c27784990b7e 0x23a44cb8437067e))) (q (q (w 0x135624685df11ae 0x13de40184fb0ff9 0x22b2078c0f10ae9 0x146e402850d8baa) (w 0x1fea2bac9750fe5 0x282a303c7cb0a22 0x17543ee4613883e 0x18ee2ea88aa8c6b)) (q (w 0x1322329c60b0bd5 0xcac2f586698bee 0x119c23c890c8cff 0x1a8e4d684b68d3b) (w 0x20c4355c5d50fd9 0x1fd419587f28d83 0x171c2e588430b1a 0x1b962e587ec8d87)))) (q (q (q (w 0x443a3847d0d69 0x1b0a389c0150016 0x1fd238cc5e50a2a 0x18ec40147318b96) (w 0x179428c87188e8f 0x1ece2e588028e33 0x1294476c081029d 0x118c2398998925f)) (q (w 0x12f4290899288e7 0x53c1e5809492eb 0x172c3fc49958102 0x119c23c8716934f) (w 0x119c23c896c935b 0x12f40cf8a009383 0x11bc23b8756833f 0xac415d8670938f))) (q (q (w 0x114624a845093af 0x1f5224ac99d119d 0x228a4cec5d91752 0x5c18949f18b96) (w 0xcdc198839d0026 0x288e2e588869417 0x892512c5d50eb9 0x2722112cb1307e2)) (q (w 0x2aec3804a858d9a 0x64c0c78180957b 0x21720c0c26b0002 0x2f20c7c46708f2) (w 0x2f642886250c92 0x165c2ca855b0cb1 0x64e356822f07d6 0x15421d803b13b9)))))) (q (q (q (q (q (w 0x39c21b403b868a 0x123446d8be281cf 0xb6c3a8822f85b6 0xfc411c8926868b) (w 0x156e2e588c48877 0x1ca2312c46f13e1 0x2562324c239047a 0x196624d82df02aa)) (q (w 0x1896312846f0ff1 0x2182047c07b011d 0xcdc42147518b96 0x27760728a56924f) (w 0x2a1a4f8c9f10ff1 0x11f43ad4a578ce6 0xa6c41782b7150f 0x226428f8bac9583))) (q (q (w 0x1a3c3bf88db0baa 0xb6c50682f901c6 0x10c4560828b102a 0x20bc14e87db0472) (w 0x283601088a10536 0x21ac2b8851716c5 0x12f428f867f09d6 0x5b439c85d51132)) (q (w 0x239c4c2877f0356 0x1a3c34a88db0dee 0xa2c40a82db05fe 0x1f6c11c8a0d02a6) (w 0x1fe4450882f053a 0x1764010829b08de 0x288c3fa46258c4a 0x284a506c01d0c4a)))) (q (q (q (w 0x21ec506860b16b6 0x189600e86250fea 0xcac298880b1659 0xf64255480b8abe) (w 0x53a255c14d0292 0x1fc4ca8149131e 0x263e14787928293 0x684216c42d099d)) (q (w 0x1cce46d8732941b 0x2b0640482b70e99 0x229a56cc53b0bd5 0x91c5324ae78baa) (w 0x1ce2123c2c10592 0x8dc2d482c18806 0x171c3ee4a658456 0x119c23c8ada9607))) (q (q (w 0x6f41ad84f29623 0xa6c35541bd8b0e 0x2c4e14588088d57 0xc5a355c2970d55) (w 0x13fc4374b2b873a 0x12ea599cb8f10e6 0x9a59bc3ff094a 0x2e3e0f08b638486)) (q (w 0x12e257ec9d715f9 0x8b417f4b9987d2 0x2bf657e82d7045b 0x2d125cdc28f0ff5) (w 0x1d745cd883102c6 0x21b4187847d091a 0x2ea62e585c71132 0x2e6a5d6c081004d))))) (q (q (q (q (w 0x2e6e2e388310b96 0x8541e086eb0691 0x1814138899709ae 0x123459082db01ca) (w 0x39e12b80e6842b 0x95e0b1847d0eb9 0x236c46b88e90429 0x17940e389a8842b)) (q (w 0xb6c4ac82150e02 0xa0440b4349891a 0x1f7412b83490783 0x172c3fd858f06ce) (w 0x135e5cd8ba90b8e 0x2452116c2dd0459 0xa3c57f44d789ae 0x81c01346eb8f9e))) (q (q (w 0x91c42e40278126 0x1e4a049c2c70f26 0x16a45eb8185085a 0x16dc2dd85ff0ae2) (w 0x119c2af809313c2 0x28340f9409388f2 0x278447185b70b76 0x1dcc0408b8f0c8a)) (q (w 0x29540b081570e5e 0x24c3cd87ed0e9e 0x12c40a983df0b96 0x11f423384790966) (w 0x1c0438488e91236 0x24e246855f0bca 0x157c16384270ff9 0x2f542c085a4840f)))) (q (q (q (w 0x81c3db8bd70f76 0xa8423384790b96 0x13d428185190402 0x135c2af86eb0126) (w 0x80602c89a28127 0x17fa103c2810e99 0x1c0c2f284f5178e 0x1b34368822b11d2)) (q (w 0x75e24684b303ae 0x21c2018243004d 0x27043a18a830c8a 0x58c0b2874b0e26) (w 0xab40eb815302ba 0x11e423e801d0be2 0xcac27487ba804f 0x13d448c84c9067e))) (q (q (w 0x1b442b887030bca 0x75e24684b3120a 0x2040d08b8f03e5 0x1d0c541842d0806) (w 0x5943a587131382 0x75c0a9815d02c6 0x238c2d785b70b76 0x11e42e5802713c2)) (q (w 0x742f8809308fa 0x27c2013c4d70abe 0x24e01385e3051e 0x202a0ebc24303e5) (w 0xfec435424781aa 0xa8627a85190b46 0x57c39c8403171d 0x1c2c34c830102a6)))))))))) (q (q (q (q (w 0x1dfc04382a10bca 0x19142c28a650cb2 0x11e4588875b134e 0x135c2af82ad08fa) (w 0x24c41787db0f62 0x16041504427804e 0x9f2150c7db0156 0xb4416d881501fa)) (q (w 0x1ce42018b6281fb 0x3f417f815302be 0x72c3bf81ab010e 0x199c4748a650c96) (w 0x1c2c38085850d32 0x6940d085e503e6 0x172c3fc842d031a 0x11e4588875b0542))) (q (q (w 0x16bc2db85bb08fa 0x20bc21389e111c6 0x9c3d887db0126 0x1db2013c4d70abe) (w 0x1dca049c4b302ae 0x55c1ef872f1492 0x12cc258815302c2 0x1ac4a3837e81fb)) (q (w 0x17942468b428543 0x1d2226bc923084f 0x1c4e0b1865988fa 0x24ac421847d040d) (w 0x12342f2870111d2 0x2e5c08d420782c6 0x2041ef806b005a 0x70c25887430eaa)))) (q (q (q (w 0x1e6e23e8a831382 0x248c5cd820709ad 0x1ac1bf4207804e 0xa8619582a089af) (w 0x2d5a3dbc9bd0e11 0x200a48cc82916fa 0x2d12491c5cb051e 0x27cc1bf49478a2a)) (q (w 0x1cac195806b1347 0xfdc1ef828f0fe6 0x246c0e1848d0962 0x1794380870911ae) (w 0x248c2e588fd0a2a 0x246247ec207004e 0x1dcc0358081005a 0xfdc41481570e5e))) (q (w 0x70c3a78a5507be 0x11f423384790962 0x246c259815311ae 0x14542f287010e12) (w 0x23f43e78837091a 0x2d804e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,720658413684662405),(2,6287759922768338584451925302886404),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,16979255381),(16,139104932995303),(17,4169428083101386858537),(19,633901773564544892997450276951),(22,5192923323902410999015493700608064),(23,98967322140813),(26,1040433780048076967),(29,6936863888217669286326006142279687),(31,12027664488512367419431),(32,122060220211335),(35,60150036978055297937506438),(40,549703412597462412191520178318),(45,2656412220204165152772),(47,8560226109437932347527),(50,923348437818286213),(59,72845344589573134576918664),(62,4422080338314117699579800034803847),(65,609136323133382041685091147919),(66,8191286701821508419719),(68,1026930677478531177),(71,62870046294216368882516103),(73,106391670943718207530532893),(77,188570405363750),(78,1035953269896061033),(80,508963389251969097),(85,8486511172590022500448),(86,117112082899092),(90,1080956277666685031),(92,3837386676580475396137),(93,8855446054064213532768),(94,3099179116718851145732),(98,968373436358566035),(99,959367336615452819),(104,89464680079540369936924708),(108,959382182841196677),(115,465555461493291217708482320583553752145926),(118,824257697989820468),(120,810735354235617332),(123,11843278096073809510436),(126,7139920745696585362636667292745757),(128,118210789040275),(129,8302039248048468779060),(132,968391031162069127),(145,31133418816193965720936477),(152,24093073512),(157,9187519006128850985095),(161,1108009217821393055),(164,37222724788103240020365959704943403144),(168,207262103035942),(181,9298064316948259307644),(186,8301904120267162320926),(192,421967749017621098016838501415330152333316),(193,127008023060627),(199,1139527817538994228),(201,539068415982747392192498287055545553076265),(202,74357203052065644621316246),(203,10773348927599370608644),(204,9335137994716411928752),(207,8560329707623531487365),(211,810742502202318980),(212,1026915284316102788),(215,2292167330179876211819899431231496),(217,13208377720715449131055),(219,10847144912193109417990),(220,1134994527406293116),(221,8560329705974398263431),(222,9076838540037728886919),(223,819750800968704134),(224,1035927981531660455),(225,1585329197751656521),(228,136351589531702),(233,49187358565167906820731697376048496644),(234,76170591758968490735272132),(235,8892168410377017901201),(236,279807395833728110513388732462),(238,3468280653921726627872),(239,307041168527758110209454997532),(243,508963389050642505),(246,227055661408278),(248,13577348635934729969705),(249,102266259734690),(254,9076843046387410083975),(255,8449626707038779580580),(256,257520847574292604988489465873),(259,5192923325111742849687567851069527),(260,1135039063399170237),(266,124825723382779970671091767),(269,1080973873006977129),(272,626470506219255790949660500104),(274,4464621025928227135520),(278,1441187618040913952),(279,124830151204845509595897911),(280,13577312604388730609711),(282,9335137994714801275044),(287,869296994543485073),(290,13208364209916567019561),(291,9335137994715606622389),(294,1108003719927357575),(296,14130701413602044862537),(297,3023159),(298,130869725246509817381969958),(299,76472970765244609577099297),(302,138550612820022),(304,837769598330101906),(311,19647332212727234408218646),(314,1396163716931960851),(316,1319612968828518444),(326,8560329692229227577479),(328,257522660409538627833044402184),(330,77380144848956864553558185),(336,846820205733622880184665096279),(337,1878035133500973082),(339,59243416400319521383055493),(340,131957435981998),(341,508963386902896681),(343,15089914069593136472110),(346,11363487112520941248532),(351,13208337187766832390185),(352,8892339564757392293904),(356,1139516821281816738),(372,869299742987010207),(374,860288145685758111),(379,10957658747848140128288),(382,9187550532977523703905),(390,9150634525732254580777),(391,1026913082138239049),(392,262474119257666047147497807878),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(399,116560313163828),(400,113949818828313847023517751),(402,122060220833975),(404,4169387534761150717984),(412,954875284611965060),(413,1026932878649892996),(414,1026937276964839556),(418,574473997273559391593086492701),(419,1396172513696210991),(420,2454448889930313229897688747941920),(428,7933032307332180639879),(431,963883583378350214),(432,1035941177416278150),(433,1035945575462789254),(434,1035945575865442438),(436,954878033323925636),(441,13614165527149926465544),(443,113949818828313847023542327),(452,15053020595190753755202),(454,923326993851793540),(456,4169428067158266970160),(457,932334193106534532),(459,210013029621815),(460,986377388634980484),(461,59847953106111429574983815),(462,119860593524899),(463,20771479608898944531284343423091736617),(464,15385070990219155111948),(476,108211847831768195266109472),(477,4169432582853663203376),(478,170434436251703),(479,871608923411475773052359835680),(480,125356473090102),(481,1860048774350102601),(482,3088737),(483,24092983358),(517,9150598490336890331256),(518,14094433995630274420798),(531,544992736026746912),(534,584376917884760118676226982052),(537,8523301094991194112132),(540,8486529193585601749044),(541,279803768797938281253037219872),(546,122060220711062),(549,1031448024156020871),(552,230903549452314),(559,138554573168781),(569,1139534415011627092),(580,14610298741271156064322),(586,5050929130352703849243490825650342),(588,1071984270166769830),(597,554663031953081595893319418006),(607,4058720597062372016160),(610,1049450876786745509),(618,124830151204892793897754711),(619,936859236700815505),(624,71637304344289428509073540),(625,936835043887792261),(626,11806208974137992675345),(627,118211795779732),(630,13208364209366676987945),(632,1026937826452086931),(635,8855473082259047522356),(643,1157564208629153856),(644,9335160511064610136211),(646,136354743648309),(653,136354744139896),(659,9076883578784056991945),(661,4464580496828169379881),(667,77380144848956866029813934),(672,125908377288837),(676,99135754523020228232028167),(677,108202919607636518030991401),(678,1085497268072390852),(679,1396163717401862163),(682,1035941177416278159),(683,626467786025566774630070681732),(685,136355548889141),(686,13429788193594314358828),(690,115456548303288441397321772),(693,4807505549463016331527576549130372),(694,1135039063399170220),(695,633901471333153050184327495884),(698,125357748813896),(702,33551491928950896100589612),(703,13503521126143398363182),(708,131957436235982),(709,131957436039342),(710,76471790025011701868167220),(712,13577880060690827116624),(725,77380144830929271837294767),(762,5838921759),(771,8412526037910505988148),(777,64381867651527906635710611),(786,1139537711398125655),(787,138550545711189),(788,1004415980292964404),(789,1787965337157812228),(790,1396198901773951014),(791,1751958533056086060),(792,1823994134176776196),(793,3318039),(794,125355600289832),(795,7748447747163028619411),(796,229253879201812),(797,131956697071669),(798,31133308234815862091358230),(799,76171182117838041390874820),(800,3547445),(801,207264250781766),(802,1139514621721690274),(803,14499618272979467206722),(804,756683909819277361),(805,210012559908895),(806,3800421130838347161622),(807,111225344837124888237309997),(808,1153060608666992819),(809,1139547611433074913),(812,1139527814987710492),(814,3350823),(816,3449129),(817,3481897),(819,3547433),(820,9482765992151152869572),(821,72845455265533977341075592),(822,1783483730447679532),(823,14942340130748496445506),(824,1819512527466643500),(825,1842030525603495980),(827,3416373),(829,31435650338658765123092488),(830,210014305050718),(831,626472924587516475052981395657),(832,279807698175895012606894129200),(835,3547447),(836,227055460114458),(837,1720435537305067551),(838,1860043277261791305),(844,3547457),(845,25300811838),(846,1139527817538895912),(847,3252551),(849,279807698175895012607363776544),(850,3449161),(851,197369921331294),(852,3514697),(853,16710934592),(854,14610298737421724516418),(855,756685010740740136),(856,1026900988382969956),(857,900800198816596040),(858,954843394345042004),(859,864771401797632064),(860,9335097462319832473764),(861,4169428083101185531945),(862,3449175),(864,125357211942976),(865,76471199463488965147525192),(866,1134987379439861884),(867,1080944183911415920),(868,963850593599782998),(869,819735405523927094),(874,194070111068215),(875,1035908187637710950),(877,1337626270846468134),(878,3449191),(879,3481959),(880,111225344864159681416273961),(882,105565196853312),(885,92367097430056),(886,1008886589873487968),(891,3481969),(892,9445746393866908729503),(895,810728206269186100),(897,3449209),(898,9076870068535266418886),(902,657604719426961424),(903,1134992872366907445),(904,3121473),(905,76472417160258763643748385),(906,176478126268447),(907,1117012568181407864),(908,113648361906990899681460265),(915,1085493419378811013),(918,76473745654672370307825840),(920,116560313131092),(921,1860034479222349855),(925,1585329197751713865),(930,1153054010859307153),(931,131956697628784),(936,1116972980930379829),(937,210560637919254),(944,1076477972109123735),(948,1121518367436087446),(949,711649014467035166),(954,11806353092076257116189),(955,118207634505758),(962,633901773896662832675353378978),(966,99515802632276),(968,9224493560170953719986),(970,1612350795918270505),(972,495449289687171103),(973,32156849793109962201908347207377553875682201927696),(974,68916815457832183499653268),(975,1108007568822427798),(976,959359089606967336),(977,14094443002827449352254),(978,15302557817),(979,33249260523596730044178473),(980,8486403092793753395252),(981,623994625845537117522585813128),(983,1441187618913255455),(985,131953475919984),(987,207264452165712),(989,1035937876733272169),(990,1044949476249747601),(991,116561655931045),(993,227056735281246),(995,1026940575633997924),(1001,1080990366486618164),(1009,65894390187793823386845316),(1016,8855464075059792781364),(1024,544997684298965086),(1029,9335137994715606622356),(1030,810733703222796349),(1038,75264155684704446714396840),(1042,66527433572414),(1043,16913301625),(1050,75264155698215245596508328),(1054,4464580480335830614024),(1055,7379517371482253041727),(1056,118209647952019),(1057,15302295673),(1058,70126147164355531113824388),(1059,8707908164913421000905),(1061,1013429776953188487),(1062,70126147096801536703266948),(1063,7047444454062500708488),(1064,67),(1065,99136086640987943144554504),(1066,125908377215123),(1067,1013429776952729733),(1068,1157561459784024129),(1069,207264250601527),(1070,981897982156111924),(1072,1116972980930379896),(1074,210013231210558),(1080,123157449801782),(1089,111225344855152482161532969),(1096,14905446628856175190060),(1103,1585320400517603357),(1108,981897982156128310),(1112,111225344837137533896237097),(1117,1135026966690889852),(1119,9298172442926567202940),(1121,11806353092076256960529),(1125,11806208974138932191261),(1126,1540287703718486089),(1127,1121523316177813670),(1128,423386197419876374),(1129,6383316631413488566420),(1130,136903425425460),(1131,3383639),(1132,138552693194805),(1133,3383607),(1134,210013230915615),(1135,3416445),(1136,210014305050686),(1137,9445872508951535780027),(1138,8302039248048467902494),(1139,1396163717401862175),(1140,3383679),(1141,954846142989500446),(1142,67103020796430335752716433),(1143,9076811512392852299974),(1144,8053588008),(1145,194071185047614),(1146,8744567407048492089396),(1147,8744711522236567945300),(1148,1157564209166024768),(1149,1157562001754161216),(1151,8191250673024489439367),(1152,1108009218089869510),(1153,391848905400434719),(1154,60479649857568),(1155,4169428084752600662048),(1156,99517077585960),(1157,8053489704),(1158,981897982156013608),(1159,21542715454),(1160,64987179143083960426365063),(1161,9335137996365948010692),(1162,125359358943328),(1163,8707894651363880632489),(1165,3514721),(1166,2892097),(1167,1445708813008764960),(1168,1040449725517078678),(1169,131954348335216),(1170,34156213174255431560249392),(1171,959375034605936761),(1172,999917328266420359),(1173,210013029670967),(1174,1040457421494231173),(1175,68009715161141307633746065),(1176,4169428067157797052448),(1177,7010478906672380297358),(1178,81919253839900),(1179,8191070527389791600782),(1180,851216067392225312),(1181,756686656652083240),(1182,122060220784775),(1183,3837386676580274069545),(1184,1116974629257904180),(1185,262470492037476332793191841836),(1186,7933005284632488460420),(1187,4464621025928226873376),(1188,29319919473864323361013792),(1189,3579091732648782200863),(1190,716158662482231432),(1191,1720437186975481918),(1192,3624304680),(1193,88512699531280),(1194,9076766473647195152519),(1195,4058707070319363227680),(1196,423374103261872160),(1197,1108003719122149526),(1198,21542936680),(1199,123160269275294),(1200,1013428126947205270),(1201,3383655),(1202,77380587593335931865440464),(1203,24764071998),(1204,16710549556),(1205,1860047126223708230),(1206,981897982155915292),(1207,4169428067158266871840),(1208,83021986971678),(1209,292766964819214368),(1210,1040457422299799716),(1211,11806353092076122857501),(1212,1044947826982289544),(1213,905311496099233937),(1214,13577348635934797389872),(1215,4169432591650762768422),(1216,1008928925903593630),(1217,136903425425462),(1218,170428664832038),(1219,176475978784806),(1220,70126184003803232857030790),(1221,911158025127196106314228301833),(1222,1121528813937500375),(1223,12953346100),(1224,554661822473859659052858130574),(1225,8560320698775009566884),(1226,512564606734553706001419346056),(1227,188022998622278),(1228,981901280825409620),(1229,47833118335007),(1230,9445854489051373568040),(1231,1441205211434975263),(1232,31435650401713008532815880),(1233,103370832327916743979442263),(1234,42041541452770861791971978035911262340),(1235,123157382897760),(1236,51681207705638),(1237,623994324093648022934819766405),(1238,1139547059462455416),(1239,9445818456958974943392),(1240,9335097462319832735945),(1241,1135024764445753439),(1242,136354744500320),(1243,23690199102),(1244,549703412597448901392638066830),(1245,138553498476640),(1247,210562987049040),(1248,1139527817538797596),(1249,8560226109437798129797),(1250,16710803510),(1251,139103321096220),(1252,1585381974309847072),(1253,9335160511064878760114),(1254,53330005245983),(1255,12987016787982039982112),(1256,3579091724402914983968),(1257,1860096054491144230),(1258,1035937873579024425),(1259,14905446628856040898589),(1260,257515709381291302889053274120),(1261,16913170553),(1262,1396163716931985415),(1263,12987016787982039916561),(1265,8412616116498780954676),(1266,1139547610426384585),(1267,1044961022798503973),(1268,99136086640987943144570948),(1269,9335097462319832473769),(1270,279807093712985201444485931056),(1271,3481929),(1274,1116980128896811128),(1275,11806425149670160670752),(1276,125356539822133),(1277,125356540854326),(1278,125357210992693),(1279,1080990368634101844),(1280,8560320698775009263749),(1281,138550679355445),(1282,138553766936629),(1283,53330676514847),(1284,963862685744357416),(1285,1031444175731146949),(1287,7785431311700773118084),(1288,7674566190327676371077),(1289,125358553333813),(1290,11474343214599618478088),(1291,7010483411371250794591),(1292,117112082825397),(1293,12101573059248096878609),(1294,118211795779765),(1295,136353669947512),(1296,99135754491495030840434705),(1297,136353669611573),(1298,125354794983452),(1299,8560329696077853819015),(1300,1080943079768596521),(1301,959382179284066437),(1302,8855301925678172479529),(1303,391848904930623519),(1304,1080973869852729385),(1305,9297978755151536250903),(1306,140754200363223),(1307,136354744402004),(1308,8191142590481790394518),(1309,12101681162681919782980),(1310,7932901679850289528979),(1311,136354743648341),(1312,53332622688288),(1313,53332421361696),(1314,1117018059497611305),(1315,193520556793888),(1317,9150598493085333971064),(1318,125358687854678),(1319,7674777890300112208007),(1320,9150589481488032718968),(1321,614092616356500735821922615416),(1322,981897982156210240),(1323,277332120402588641210264829996),(1324,1585329197751574560),(1325,436900846270660640),(1326,968387732626989206),(1327,136354743689336),(1328,74961333834901890245099640),(1329,1040453574143418569),(1331,8523395679379461947524),(1332,25636462686),(1333,210013029670971),(1334,1071983720276877513),(1335,108312969494662),(1336,193520556310559),(1337,235851753979935),(1338,1139547611097530583),(1339,1040449725718405270),(1340,436896996973273110),(1341,4464580475937112850464),(1342,118207567093831),(1343,210013231112254),(1344,76170591758968490734878868),(1345,959345893788844048),(1346,1855597951952076832),(1347,1139533865322020892),(1348,14905446628855839596585),(1349,981902380337037398),(1350,261360786008815655985687623694267218993184),(1351,257511175503540295367743766536),(1352,436900845263970336),(1353,8892402627796626940069),(1354,136353669906533),(1355,423374103261970464),(1356,71335183677961894102401192),(1357,9076843046387410321519),(1358,1139547058992291960),(1359,176475777458198),(1360,138550679609398),(1361,31133566412661804285370376),(1362,74357719596934553157623974),(1363,9150670547930928717944),(1364,8412674679794329354372),(1365,9298059812248247607377),(1366,111225344864159682557190192),(1367,138553498271829),(1368,1134993975838253151),(1369,138550545391668),(1370,1720435537305329726),(1371,125356405858356),(1372,170428664832022),(1373,227053513662486),(1374,207262304362518),(1375,14942340134597927993410),(1376,7084369465202650300469),(1377,27716862014),(1378,70126220933327874010955926),(1379,9076838533990616055943),(1380,1080983771162443888),(1381,968391031363379333),(1382,9076766473647598149791),(1383,609136625549358428175966994566),(1384,594281344819665938696702656648),(1385,8560293666731079549064),(1386,1044949476249747589),(1387,70126110207823587592184006),(1388,1153058410315260105),(1389,1008926177124515936),(1390,176477455261727),(1391,959382182505652371),(1392,74962182511230070920511590),(1393,4169432591648816554025),(1394,53330474958879),(1395,126459138850869),(1396,131957436063918),(1397,12986944728737324990481),(1398,1585320401457127453),(1399,12986944728737593425937),(1400,9445746389468392456351),(1401,1035950523265114246),(1402,609136020496080754009288392838),(1403,210014103412791),(1404,34155954870285607035469855),(1405,34156213156237183216386080),(1406,1000352269719158940293994381341),(1408,8892375604550803300525),(1409,125355600846888),(1410,1085497268072390820),(1411,76473745681695617137934504),(1412,1121526065091354820),(1413,1108003720128938134),(1414,508963939410231334),(1415,1121527164602982497),(1416,1139533865322922080),(1417,136902083084342),(1418,1085493418036633764),(1419,75264192600716641195188359),(1420,716158662347915399),(1421,1441187618913443888),(1422,8892362086054467592393),(1423,9335137996365948010660),(1424,188022998622230),(1425,1139534414608760884),(1426,2398355985748178763798),(1427,1337629569448730662),(1428,4624944017903710302767875378044969),(1429,65894242622850078675615876),(1430,1031441426750709908),(1431,549710364806472495737670254724),(1432,40878608940755437874414784485063458950),(1433,1080990367828746281),(1434,8892375589155626950792),(1435,9445818456958437687455),(1436,11806353092075787296797),(1437,89464975227449398050234376),(1438,1720428389808480311),(1439,1040449725517054102),(1440,1112516666678870180),(1441,207264452165664),(1442,544992736026804256),(1443,1585320401457127455),(1444,12987016787982039621649),(1445,495453140528119846),(1446,9445746397715132317841),(1447,1157557060663509113),(1448,31133418915278655752429609),(1449,1108003719927685270),(1450,11806425167262682431505),(1451,905310946343420049),(1452,11806208975237504303121),(1453,140754200355045),(1454,140754200355017),(1455,20871848040),(1456,9187518998432538239112),(1458,140754200436967),(1459,16711589942),(1460,1720437186975244343),(1461,1108007568553951367),(1462,999917328669073543),(1463,11806353092075787255839),(1464,1031442526463664276),(1465,238048629940246),(1466,20871757886),(1467,74357129229057803783684231),(1468,210021687107687),(1469,436896996973273126),(1471,62871780364728738858016904),(1472,1044945627622998087),(1473,1396172513696210985),(1474,4169401061503622692881),(1475,963883583378350217),(1476,1157561458710020209),(1477,1697913688730034217),(1478,1139547060267761784),(1479,596749970605233053198149886094),(1480,9150661540731674001528),(1481,31434358953969869062979592),(1482,1396172513494884393),(1484,1585320400316342304),(1485,15301812288),(1486,1085494517682479270),(1487,28253823080),(1488,24764162152),(1489,864778549764063296),(1490,75264487748623468070289505),(1491,136904633532470),(1493,591805161882311353947127013526),(1494,4219253766397522424581977686638737),(1495,99135754568056224505733137),(1496,9187527997933532913716),(1498,136902083084340),(1499,16710631476),(1501,1153058410315161801),(1503,1085495618804056136),(1504,136352327442496),(1505,8560320698774204096645),(1506,74357498236005667501695111),(1508,1139500324043431977),(1509,8855193845888011018268),(1510,8855247895680609230900),(1511,8855473075661977755750),(1512,237502095745118),(1513,74357793388417197140197542),(1514,981897982156275784),(1515,633901773564567400001813487778),(1516,1139534414608859200),(1517,77380144848956864553672879),(1518,9335174030110768922792),(1519,71335183677961894102442152),(1520,31133418915280305019871273),(1522,136905304703030),(1523,1044961022799061125),(1524,75264081699513687138377782),(1525,42041541452770861791971978035911262343),(1526,75264155477481682270593076),(1527,9150242665829321703544),(1528,76473745582598280105418804),(1529,1044949476249747591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2657307,get4 s2657307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2657307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58c47ec47d0ec5 0x1f541ef82a09233 0x1d2a112c225096e 0xa860b185cb08fa) (w 0x1ece40f82810f65 0x179438088e91256 0x26f60168027091a 0x146448c83490f65)) (q (w 0xb401387e5137a 0x1c0446b82248f67 0x1c2448d89df0e52 0x896389848d0bca) (w 0x1f342b885df09d1 0xd34366822f120a 0x12f4246869d0966 0x58c23e8bca8bbf))) (q (q (w 0x2d410d8bcf0bbe 0x251a112c22509ea 0x58c3cd45df891a 0x267c4ef85df02a6) (w 0x1c2434c88d71236 0x14542f2870b0e02 0x1ecc24682250472 0x9c2f88207005a)) (q (w 0xb416389a6805b 0x89601689a6840f 0x8944ae8b1b10e1 0x20bc11c82ad0176) (w 0x1f6c01388a1040e 0xb448a4207805a 0x20bc14787f8844b 0x177e01682c78b96)))) (q (q (q (w 0x21ac195834d09ad 0x1ce4228894307d6 0xaec158815f0272 0x1c0c34c82f905fe) (w 0xedc44e88490e16 0x25f444d85e507be 0x2e8411c82311106 0x8c6438855105b6)) (q (w 0x213c04380eb029d 0x1dfc24283930e72 0x6f40a9815f00a6 0xbfc0e8864b1256) (w 0x1a6433388e91136 0x1ec438587011716 0x1e443885e505b6 0x6340d081a503e6))) (q (q (w 0x16dc2dd85ef085a 0x2c4411885fd0b5e 0x4dc2e587f908f2 0x8e410380bb0f62) (w 0x1f6c01388a10bbe 0xb45438225005a 0xb61858094804f 0x21e02b832310a5)) (q (w 0x22e205dc3ed0961 0x1fc5c740eb83e2 0x172c14087fa837b 0x12345cd892b102e) (w 0x7c638088e90b8e 0xf0438c42078bca 0x140c12b81f10692 0x2c0c00e8207061e))))) (q (q (q (q (w 0x7c62e3858f1736 0x81e15d82330601 0x2e6c17981f10c45 0x7c625780270bc6) (w 0x15fa112c48d0d19 0xc4210bc5ff042e 0x8c621a8437007a 0x1fca12bc5210709)) (q (w 0x19a2187c28f0b96 0x86c5e7832b097a 0x211c419431189ea 0xc8e308855f1052) (w 0x13d428185190622 0x12bc01386eb084e 0x184449143c183e2 0x1c2448d873a885b))) (q (q (w 0x12f42a145b78bca 0x15440c684cf09a2 0x28842cb81d10636 0x150e1b3823b00b2) (w 0x12bc01385b70859 0x1edc2f2442d891a 0x202413683208b6f 0xdb40e681ab09aa)) (q (w 0x1474582818d0b6e 0x10d446684371066 0x1c0446b870b0cce 0x20dc2af88370bca) (w 0x2e2421686eb03e2 0x10b425780270bc6 0x204016442d891a 0x11e42588ac907be)))) (q (q (q (w 0x55c39e878700d6 0x1c2448d815302c2 0x119c308848d0bca 0xb6308887311fa) (w 0x7ec10180fd14a9 0x33c0d3874f08f2 0x202c233803301aa 0x20a441b832b046a)) (q (w 0x12bc013848d005a 0x1c2448d83c103e2 0x12aa016c42d0bca 0x219422882d1023a) (w 0x12c41f28231089e 0x36c53484af0862 0x1de43e180fd886e 0x55c46b870302a6))) (q (q (w 0x246c05d870111d2 0x1ff208ec5e50e12 0x135c39242318b96 0x1f0c25880fd07be) (w 0x4741958435067e 0x23a438181530176 0x10b401687091236 0x7c42f2870111ae)) (q (w 0x12341e0815702c2 0x1ac1fe89a28177 0x17c423e8a831382 0x12c207ec32b11ae) (w 0x246c18780fd07ee 0x1794380802d0e12 0x12340f8842d0176 0x12bc5a780268177)))))) (q (q (q (q (q (w 0xb6016858f0176 0xc4205dc48d0f85 0x9c30880b5816a 0xc8c41b40fd895e) (w 0x1f3c28a85030a32 0x9c01684f501fa 0x2c12016c1f1095e 0x121c25940fd831a)) (q (w 0xb43898426823b 0x5261218148861f 0xdb43af80fd03a1 0x29ac54484350686) (w 0x29a446b870b0cce 0x3f62f2870111d2 0x2c1440c82810f51 0x19740db81cb031a))) (q (q (w 0x39c2bf82b50dde 0x24ac2b282dd05ea 0x190433386030bfe 0x157c0ae88e90e16) (w 0x10dc01e88cd070e 0x179438088d7086a 0xf433780fc807b 0x270425883b707d2)) (q (w 0x58c384891b08fa 0xc3c016842710a2 0x23a453481f10abe 0x1d5201ec5e50e02) (w 0x109c0b1803d08fa 0x884009403d805a 0x69c391847900c2 0x35406980cf0632)))) (q (q (q (w 0x8d440584670992 0xf419588550a62 0x5940b181f10abe 0x178c311802d084e) (w 0xb417984af004e 0x12bc01385e31712 0xf6246802d05e6 0x1b342e5822f12a1)) (q (w 0x13d41b387bb0966 0xb43a48163007a 0x202c2e5893a81cf 0x7c400e80e70faa) (w 0x1fcc140880e81cf 0x3f628c85cb0692 0x745a182470e31 0x3f401e850303e2))) (q (q (w 0xf4073858f005a 0x1d7c423875481fb 0x140c28c80fd02c6 0xf427a802d01ce) (w 0x2d423e81f10abe 0xf40f884af004e 0xb9c302402d891a 0x7142e58950807b)) (q (w 0x216c2f240b5805a 0xa52073c0b51736 0xa6401640fd8c22 0xb414981b78dca) (w 0xdda110c16303e3 0x190c14987a90a46 0x179401681f10b96 0x2d605a836701ce))))) (q (q (q (q (w 0xcac03785390709 0x8861108b448487 0x12c43aa83df0485 0x246c016822108fa) (w 0x2d407385e50e12 0x39e1e285e4816b 0x264a05ac48d0169 0x10cc1c042218a72)) (q (w 0x67c03788550656 0xa564ba8185048f 0x200c12385130fe5 0x90a123c7930fe2) (w 0x1fcc2468215150a 0xb42e587eb0872 0x140427d84d3036e 0xdac4cb4215816a))) (q (q (w 0x1b3438d84b70d7a 0x1234361822f1256 0x163c2e587eb0ffa 0x6dc05a84f5003a) (w 0x172c12341b7842a 0xb410a81b70462 0xb205ac0b509ea 0x1c0205ac0b50526)) (q (w 0xa840f841b78e66 0x2d60168293016a 0xf241b284790025 0x1bc12184670702) (w 0xc6426441f18656 0x5c505800d0026 0x169423383a5079a 0x157c125861101fa)))) (q (q (q (w 0x856006831681fb 0x8be3fe85010fe5 0xb601682870169 0x25ca05ac46f122a) (w 0x14ac28342318362 0x9c3ed80ab102a 0x2ae237802d1136 0x91e140802d134d)) (q (w 0x2aa125c63113ad 0x1f3a055c46f048e 0xb4163417582ea 0x9c2f18859048f) (w 0x1fe2055c46f0156 0xb405585cb0526 0xb431280ab88de 0x92a150c2930533))) (q (q (w 0x72c0e881ad00ae 0x169a125c5191636 0x92c11582370582 0x6342a7831b0a92) (w 0x160458282db0992 0x227442484bd0a3a 0x1c2c33386870d32 0x14642f287090d52)) (q (w 0x2c442fb875b0c46 0x2d42f1887108fa 0xbcc14c80270156 0xb443587db048e) (w 0x133a016c46f0542 0x9a123c1a5066e 0xcac264846f0bee 0x2ac2908295097a))))))) (q (q (q (q (q (q (w 0x20e2013c02d016a 0x1b02016c6090c22 0x9c28d80ab8536 0x79e0f38836816b) (w 0x20a2125c0270a35 0x79e246883303ce 0x58c16d82b713a1 0x1f6c50487490533)) (q (w 0x2b9c2ea8b288543 0x1f2a150c4310542 0xa843fe87f917c2 0x2d605a847d0aea) (w 0x2d4125828b13f5 0xa863508370816b 0x2d2160c6ab1061 0x2d440e442c788de))) (q (q (w 0xd0c451828f1072 0xa5c01382c71212 0xa5c16342dd858e 0xb7401388b5058f) (w 0xb9e16a894285bb 0xb7401382c710e9 0x58c54842c788de 0x1234013847d0eca)) (q (w 0x9c14788390392 0x484344424b8496 0x21c441862b03b2 0x1a9437b866d0076) (w 0x15e415d82b111ae 0x10ec36686d10da6 0xfc40b184b70d46 0x144411c83bb091a)))) (q (q (q (w 0x9c12588a28077 0x48616d81c8810f 0x21c3048b65058d 0xee01d874a8393) (w 0x21442ea87ff0fe6 0x58c15b843a83b3 0x21b43fd824b8eba 0x7663a3848d03b2)) (q (w 0xfc40b186d5096d 0x26743f287490f9a 0x72423e828b03b2 0xa5c24682c7010e) (w 0x17543fc41d9810e 0x76416ec899052e 0xb7404341d9810e 0xc4616d87cc861f))) (q (q (w 0x92e24685d50495 0x17a41458345103d 0x200a125c24b0ec6 0x92c3fd87ff0076) (w 0x1f2a01dc85108fa 0xa5c163803b0c6a 0x21c0ec81c9061e 0xee04382970aea)) (q (w 0xec04382970155 0x14b4277403b88de 0x172c3ff408786a2 0x72611b8a7a8157) (w 0x22f440d82810155 0x1c12055c81b0516 0x8e43cc41d98b02 0xb1e29484e88497))))) (q (q (q (q (w 0x20ec3c5870f140d 0x13ac0d58270861f 0x1ff42b887fb097a 0x200c47086010b9a) (w 0x1fe2191c2d90c2a 0x236c474832311ba 0xc8e15e88cb0d1e 0x9c40d8840d0ff9)) (q (w 0xbec34788db11d2 0x1fb416d85cd0ff6 0x25a414e87cb0536 0x1fb415e8163052e) (w 0x28e21a2c2970536 0x13c13b81bf01b6 0x12f427484eb0356 0x173424285710ff6))) (q (q (w 0x236c474892b0c02 0xe4417c87fd0d1e 0x5c440182db0472 0x1dbc1a287f90c2a) (w 0x1f2c4b482bd0646 0x179c3a587ed100e 0xa2c2f4829d0536 0x8a450b4323852e)) (q (w 0x15c41548605044e 0x36c0d588cf09d6 0x12f40b88ab9130a 0x22bc452878b116e) (w 0x163c2f485e70ba2 0x236c5ca88e90baa 0x1c3c11c82f90d1e 0x15c44ab42298646)))) (q (q (q (w 0x6ac3b484eb090a 0x222455c898501b6 0x225c25e85d702aa 0x179c4578767116e) (w 0x1a3c46d88e70bd2 0x8a42e8870f05f2 0x175434788db172a 0xc8c387823905f2)) (q (w 0x229430a88c68453 0x8a619182290ba2 0xa7411485d10fd1 0xa2c50182db0646) (w 0x145c55642298646 0xa6c2e8830e8693 0x12da187c2290646 0x13c0df436b82ca))) (q (q (w 0x18fa1b6c4eb09d2 0xa5c3fb43718b62 0xdde44a888d0baa 0xe1e41580271059) (w 0xeee3fa801d0fed 0xf06013801d0d69 0x21821e2c34b0885 0xf4c2d4440d8b92)) (q (w 0x132c1018a98884f 0xf1625083c4885b 0x2662219cad5062d 0x1bfa21aca8b003a) (w 0x4c1b044398bae 0x1724410444f8792 0x12ae2e48804890f 0x288a26ac0591725)))))) (q (q (q (q (q (w 0x175c26bc7f50536 0x11bc14d84d70956 0x14062508b4c89af 0x221a26bc28f09ad) (w 0x172439845078bae 0x112422c84ac8a37 0xb6c5924459888a 0x14b65db88048a47)) (q (w 0x1526395806b0fe5 0x159618a83170885 0x1ac22bac61516c9 0x12a40a645798baa) (w 0x119c1788135073a 0x78c16785c90d6a 0xeac18981ef03d2 0x1714362413581ea))) (q (q (w 0x4d609a82cd073b 0xb640ae871505f5 0x1c345e481c88aff 0x54c0a0816d059e) (w 0x7bc0f182ad026a 0x1ad209ac6b70626 0x4d43b541c98b92 0x1abc36482ad0afe)) (q (w 0x204209ac6cb0d6e 0x150a2bfc813003a 0xadc503454387ea 0x177e28f84cc8b6f) (w 0x7422f3c2b9140d 0xbde11b805905ee 0x17a600e802710f5 0x19063fb80270775)))) (q (q (q (w 0x1bfa321c52f1089 0x2c00882970ba2 0x29d43e4864b802a 0x542b986c70a76) (w 0x207436b80110016 0x2c00a829d0516 0x1ac232ec18b0022 0x2dd45ca46698b9a)) (q (w 0x207436586d705b6 0x62c14e828b0d5e 0x4400580150d6e 0xa2c365465d8cba) (w 0x19b6008800b002a 0x1a2614b85d50dfd 0x1a8600a80110016 0x7a40c38ba5119d))) (q (q (w 0x2e5412986e08d57 0xfc435586d70ae6 0xb6c008800b002a 0x137a129c7c10a2e) (w 0x1b7c37b81cf1316 0x6c45ca86830cc6 0x182c5ad86d70ae6 0x1a843da82530f62)) (q (w 0xb6c3e085170472 0x2c14e86af0cda 0x15e2129c0150022 0x1bfc1298a750a5e) (w 0x1acc32587c9052e 0x2c00a86b70cba 0x1a243e242538022 0x192e00a800b0022))))) (q (q (q (q (w 0x132c2af85d10f91 0x61432587b50a5e 0x1f1414b86ff0316 0x192e00a800b0022) (w 0x1aba32ec29d0f89 0x19b416d865d0556 0x5400580110d6e 0xaae3e2864b0f82)) (q (w 0x62c0c3852917a5 0x125232ec5d903d2 0x197401d84958a3e 0x17443e4801d0d6a) (w 0xaac3dc85d9053a 0x1eb414b86ff0c96 0x62c0c387c504a6 0x44005801503d2))) (q (q (w 0x62e2af8b04830f 0xcea0f4c2db0d95 0x17143e442539416 0x2c00a80110782) (w 0x2bcc22442ab830e 0x106c2f080fb064a 0x11bc23882ce8c97 0x9a414081350f62)) (q (w 0x1e4c3c68a190526 0x78c35a841b0b96 0x1b240f781850312 0x1724008800b002a) (w 0x133a09ac1870556 0xf540a741858ace 0x6260b08aea830f 0x540f1c29b0ea1)))) (q (q (q (w 0x2e09a80110016 0x263a008c3c906c1 0x13ca005c1350016 0x171443040158b22) (w 0xaae2b9879883df 0xfe26d803f09b1 0x1252167c2e50d75 0x176c22144958bb2)) (q (w 0x6ac27986d68b23 0x180413b85710ae6 0x113406d81070d96 0x2c18b83150632) (w 0x197607a8960889b 0x1dac0aa847712d9 0xe4c18a83990cba 0x1b5a336c00b071a))) (q (q (w 0x16440f746898bba 0x1b140058317062a 0x176c0f746a18cda 0x1ace2e786b48d57) (w 0x1b2c4958b730e41 0x1aac22480db01f6 0x19b436286a1090a 0x19b60058317062a)) (q (w 0x2c18b83150891 0x1b1423e81c88d43 0x1a842ed88610b8a 0x5740b1896d12e2) (w 0xe4c1cc866d15b6 0x19b6218800b071a 0x1bfa0f4c5e103d1 0x11f450e8019056e)))))))) (q (q (q (q (q (q (q (w 0x1ad4237839c8033 0xa7435746a18b92 0x2aec34782ff0472 0x12b436586a10e2e) (w 0x112406d80f501f6 0xe343368317062a 0x1a8600583990726 0x1a6417d80190391)) (q (w 0x1b144a780198e42 0x177435588610dae 0xc4c24286a10bb6 0x2da2350c00b0cda) (w 0xc4c2e286c50032 0x1c5a00cc00b0cda 0x1b2c36b80190bb6 0x1a842b285e10bba))) (q (q (w 0x2c1cc8393071a 0xb7c4b884488033 0xc5c18a801903d2 0x1b2a00cc4310016) (w 0x10c407d897105ca 0x1b5c27d880083d3 0x11242ed85dd10c2 0x7a40058317062a)) (q (w 0xc540f48445090a 0x88c2c541e98016 0x1ad2336c4ef09d2 0xfa350c6b10ba6) (w 0x2f42355c6ad0d3e 0xa1452a46ad8d0e 0xe341cc83930032 0x1d4c30140198016)))) (q (q (q (w 0xc5422480db050b 0x1b2c2ed81e9062e 0x159200cc00b0032 0x2c2ed8019090a) (w 0x7be36281ef0033 0x64430846f0391 0x13d45af41c983de 0x1b5c2ee84e9089a)) (q (w 0x124c2b885730ed6 0xc643018601090a 0x72456d81e9062a 0xe4c1c6801910c2) (w 0x1b5a0e4c00b0732 0x163c27a84fb0cda 0x2c1c983150632 0x6443084fb0d12))) (q (q (w 0x1c0447481c883d3 0x7a400c88610bca 0x7a62948ace8393 0x155a0f7c5350c7d) (w 0x1b142ea87c70a6a 0x98c18983190ba2 0xe641c68393038a 0xe645ea87510016)) (q (w 0x1136005838d0726 0xdf41c0806d0831 0x106429c85788833 0x2f5418a83130b1e) (w 0x2c1c683930732 0x1b1220cc44d0d5e 0x1064226c46f0ba2 0x10d435986c48833))))) (q (q (q (q (w 0xe640e4841909f7 0x10660058393071a 0x7a21cec3c10739 0x7bc33441e98bb2) (w 0x2f542f885c50e2e 0xc4c1c683930732 0x7be2c783190016 0x7bc3628a190869)) (q (w 0xe640e483170626 0x1bfc005838d0726 0xc5c50c41ef8832 0x72427d800b0626) (w 0x2c1cc838d0726 0x7fa20cc4390783 0x113437f41ff83f6 0x106620c86b50782))) (q (q (w 0x1764336851f0af1 0xc642c780a10dae 0x2a2c1e086ff062a 0xe4c20c8adb0392) (w 0x7bc0058399071a 0x7241ce8a8a83df 0x2c1cc838d0726 0x2120e4c1ef10c2)) (q (w 0x2daa0f7c4a502e2 0x12745b5438d8942 0xf060ac8a2e873b 0x106600e85cf1191) (w 0xc6221cc0d3085d 0x111c5b580ef0a82 0x17ca226c5bd0b62 0x27da27dc69111be)))) (q (q (q (w 0x2b5a334c5f30e22 0x10ba344c529069a 0x1392262c0ad098a 0xd5c0ec44e582ca) (w 0x7ec102853683b3 0x1a544fb41fb83c2 0x213229bc663057a 0xf3c04646b38656)) (q (w 0x1acc59643cf812e 0x34611c80d08d67 0x2e1c35bc4a70f3d 0x7f45d58acf1416) (w 0x46619584bd0232 0x106c01b8033085d 0x114c1e88a0a8d77 0x177420d8a670892))) (q (q (w 0x13a41eb84428d7b 0xf5c22246c18bba 0x29f425846c387a6 0x2f14567436f86de) (w 0x17741ab88ee8963 0x27c05281448d93 0x1b5620f8ade828b 0x1b5e15e815f0601)) (q (w 0x282a2efc4bd0bbd 0xcb421c46e5894e 0xa9e19b82a68dd7 0xd92382c53b14e9) (w 0x95e003806704ae 0x10f2386c8d3034d 0x126c3f481b10136 0x2d6204dc34301c6)))))) (q (q (q (q (q (w 0x2034334443d82b2 0x8b455f86708937 0x19c607784488cd3 0x1c461c583950905) (w 0x32389c1650a91 0xd238ac7e30696 0x27ac04386ff0a12 0x12f449681bb0bba)) (q (w 0x13d43f88bcd09ee 0x12c0548432806b 0x19b436186c1079a 0x176c58784bd119e) (w 0xf34344408786a2 0x2a6163866d0716 0x21c3fd850b1215 0x201427a858f0f26))) (q (q (w 0x1ff427f890a858f 0x17ac30587f9058e 0xeec01a88050bb6 0x217201ac4f50b1e) (w 0xb1e22983cb074a 0xe42219c5cd0ff5 0x1ff411c839185b6 0x118442e450996b6)) (q (w 0x11b408184bb07fe 0xc8c28488030207 0x242c0b885f1101a 0x5c408145098bc6) (w 0x2c8c55941038c2a 0x142e08187f507fe 0x1fd42858bf11565 0x14d421941038206)))) (q (q (q (w 0x2edc23885088a17 0x10cc237880712d2 0x65a284c46f100e 0x7dc1a382b304f2) (w 0x73c0e585f3003e 0x1bcc343866711be 0x6c411c88830dfa 0x6cc31741f789fe)) (q (w 0x72c00f81970cae 0x1bc43338963039e 0x13fc0d882390dfa 0x13043ff82b31162) (w 0x15641c883df09fe 0x13043ff83df03ee 0x7e5ad87fd0472 0x121447282d912fd))) (q (q (w 0x13fc00f84bb08ea 0x1fac5ad87fd0362 0x1fda00fc1790516 0x14bc3b7898d1206) (w 0xa743e581b10206 0x2d6c3fe828b0fd6 0xe4400f880c832f 0x1fac14e87cb0472)) (q (w 0x200c5ad87fd0516 0x7e2f1852d0a5e 0xeea0d9c5e30a59 0x7c0fbc80708de) (w 0x12ec008844484f3 0x201a159c4a1127a 0xf2422243919646 0x1cac02c82908a5b))))) (q (q (q (q (w 0x1ff4159815302fa 0xace40182390fe6 0x1cac13b80591429 0x4443b7850105b2) (w 0xe4415980db01ea 0x7c0d9823904f2 0x14bc29a88030fe6 0xa743e581b109ea)) (q (w 0x2d6c3fe828b0fd6 0xe7c12a8720803f 0x13fc11c88e112fe 0x1ffc3f781971006) (w 0x1ff414e87cb0362 0x17ac2ed87f716b6 0x1fb414587eb05b6 0x176c0fb801f0536))) (q (q (w 0x242a00fc01f0bd6 0x238439086871706 0x185440185e305b6 0x25a400f86190fda) (w 0x11d4232885c832f 0x176458b8acf06ae 0x147c14584bd053a 0x182c0cb87fd0646)) (q (w 0x7841b641f7803e 0xd7c26583d30ada 0x13431f832f14de 0x11d400484bd0962) (w 0x117c104814484ab 0x1c342ef84cb075a 0x13412a86ff014a 0x176430a84b1021e)))) (q (q (q (w 0x147c14584bd053a 0x65c3fe832302f2 0x2960fb801f0c16 0x2b3c1bc84710671) (w 0xf34336414583fa 0x4ec1aa836d0706 0x33c05f83390dfe 0x185431f81450236)) (q (w 0xa2c25e829d0bb2 0x1ff419181790a3e 0x29400f860b032e 0x13c0f084948277) (w 0xc9c1d6835f1532 0x5161c584bd0a3e 0x19b40a2856b1611 0x7c30a813b0716))) (q (q (w 0x12f428f829d0bb2 0x4ee0fb81970ffa 0x4ec0658be70235 0x12f41918179014a) (w 0x182c0cb87fd0a3e 0x1734403401f803e 0x13b209dc60b014b 0x13ec36b4145878e)) (q (w 0x10c41dd80a482f3 0x65c23780a4832f 0x2920cbc01f0ff6 0x65c3fb84a11646) (w 0x1fd20cbc01f0ff6 0x7c3fd81f78ba6 0x126c0aa876e8413 0x154c23885090e96))))))) (q (q (q (q (q (q (w 0x242c5db846f100e 0x200c00f87fb0bc6 0x3bc37f42098412 0x40c1e0876e84ab) (w 0x1d143958bb7046e 0x82414e87cb032e 0x111446d862c84ef 0x2a8c0e7833f0cbe)) (q (w 0x13d43f981b100b2 0x8453a87050ffa 0x15d43fe4279900e 0x8dc30380590522) (w 0xec42b742b38f96 0x1fcc29d840f0b46 0x23a430085710566 0x1f2c11b82ff0d1e))) (q (q (w 0x9dc3fb82790be2 0x25a40ac823705b2 0x1f2c3b7872b176e 0x82414e81030e8a) (w 0x40e0cb801f0ff6 0x40a0acc0f904a9 0x7e00f87fb0276 0x107c258804d0dfd)) (q (w 0x11a419141038b7a 0x1a645aa413b88ce 0x12d439588030db2 0xe0c1ef83fd07f6) (w 0x2aa409d885d069a 0xb640ae8103015a 0xa6c2f587ed0226 0x3b43f5829d0bb2)))) (q (q (q (w 0x1dbc0ac87f7091e 0x65e00f87f901e2 0x13402586f70029 0x10dc2a986ff0d7e) (w 0xfc440385bd083e 0x200c3f9803b1552 0x65c27a85250a52 0xa742ec80db0ff6)) (q (w 0x1dbc0ac87f7091e 0x5600f87f901e2 0x40c2588b2d0ec1 0x54587851f097a) (w 0x7c3fc80ed02b2 0x80200ac29d0bb2 0x2844395816507e6 0x12e19f83d50792))) (q (q (w 0x3b60b280590cf5 0x3b2078c7ab0c41 0xec078872b07e6 0x1fb43fc87f70216) (w 0x1f2c3fd87f30a22 0x1a3c461872a81db 0xf6416c8abb1422 0x3d4221876f058e)) (q (w 0x1fcc288804b01da 0xc4196885d0ff6 0x2b409d831b066e 0x36c00f87f9085e) (w 0x1c004829d0f96 0xa6c3f6828b002a 0x44408989690bd6 0xccc4bc404b8bb2))))) (q (q (q (q (w 0xbf41e9885d06be 0x16f420d841d0962 0x1fe414581130096 0x1c14e85d9003e) (w 0xec0524015802a 0xa74273804b8fee 0x54294851f0ff6 0x14a414e804a81db)) (q (w 0x12e00a851f0ff6 0xd5c3ce84670149 0x58c52d40a58ff6 0xa6c23e87ed0e96) (w 0x12142e682e5100e 0x1fac3b780a50886 0x10a402580fb01ea 0x147c3fd85d901da))) (q (q (w 0x1fcc292880307e2 0x7c3fc80150a52 0x12e0b787ec802b 0x2962b982db0289) (w 0x25a42f1890b176e 0x1a3c4e9838281db 0x8ac14882ff00a6 0x119c42e83fb0e5a)) (q (w 0x1e9c3a5857102c6 0x14ec246847908fa 0x1fe45db80ed1006 0x134c00f829d016a) (w 0x10c440383bb0982 0x178c48581b109f2 0x2bea05acbb705b6 0x3d43b740ed8472)))) (q (q (q (w 0x40e14e87ca81e3 0x1c1440187d30496 0x201c3f984250776 0x2aec13d87ea8217) (w 0xbfc2b8868f0932 0x4ee06d82df0f32 0x1b41c189b71391 0x8e411e87cb0e56)) (q (w 0x2a42de84490276 0x1304085852906a2 0xeec38288030bb6 0x124c40387f3084a) (w 0x8e4081406d85be 0x14d404387d312ae 0x1e4c16f806d0ff6 0x10941dd87051006))) (q (q (w 0x57424988070fe6 0x1122036c29b0fda 0xd4440e85bd01ea 0x23843fe41038bb6) (w 0xbfc34788e90206 0x8e40e2826b05b6 0x201c1dd87051006 0x1a7c244867c8217)) (q (w 0x1b841f683e5007e 0x1a544b188e90dee 0x743ff87ef0d1e 0xeec3828803006a) (w 0xfe40387f3084a 0x6ac19f895b04f9 0x19f209dc4db09b2 0x164c1f681f90cd2)))))) (q (q (q (q (q (w 0x4ec4b186f10dc2 0xb442ed87ff0fde 0xc0401a896f05aa 0xeec38288030472) (w 0x1b7409d4145900e 0xb4401f81450e36 0x176c3fe87d312de 0x41c4018239006a)) (q (w 0x1fcc382810b0fd6 0x10941dd806d0ede 0x16f4054403f900e 0x14a41a88921010e) (w 0x42c3f58107007e 0xeec38285db0f26 0x1dbc40387f3084a 0xb6c1e3403f80da))) (q (q (w 0x29641dc86aa8217 0x4ec56186cc8277 0x1f4c08582db1486 0x743ff87ef0ffa) (w 0x1fac3828803006a 0x1fcc01f87cb0512 0x42e40384250776 0x217400c80650e55)) (q (w 0x121425380ff170a 0x110c2248955159a 0xd4404380a90b7a 0x14f43f582db0216) (w 0x1e4c01f87cb0512 0xeec38288030bb6 0x1dbc40387f3084a 0x12144bf403f80da)))) (q (q (q (w 0x1ff400c81b11252 0x1f2c05f80cb05b6 0x3d44bd87eb0206 0x1d2c145872b053a) (w 0xfc0a9816302ca 0xeec3828803006a 0x1dbc40387f3084a 0x2ec42f5401980da)) (q (w 0x176c00c87ed0c1a 0x1fcc40384250776 0xd600f87f88033 0x182456c40198032) (w 0x1fdc07a8768807f 0x1e64242848d0ede 0x1f4c11c84ff12fe 0x7c3fc82db1006))) (q (q (w 0x1fea032c7fd0362 0x1c145ee87f7016a 0x1fcc40387fd00ca 0x1fb43e580190fea) (w 0x58c0ee406592d2 0x1fd4246847d0e96 0x7c3fc896905b6 0x6401088030472)) (q (w 0x43c00a406d900e 0x19403687f714ee 0x643fa87f30fda 0x1e5200cc29b0f96) (w 0xa7400c40658d4e 0x2845ee88028033 0x201c21883bb0076 0x1a02036c01906ce))))) (q (q (q (q (w 0xb6c40185170472 0x2edc2b8860912d2 0x1b43fe8b0f16b6 0x641b387cb0076) (w 0x201c21883bb091a 0x3c43b4406d853a 0x1592043c4850926 0x2a6533810501fe)) (q (w 0x3d43b782df1481 0x1d2c14d87ed02c6 0x21e03687f7010e 0x106c0438b53031d) (w 0x1b43fb85db100e 0x1f4c1f886e0810f 0x2d63fe85051006 0x1fd44038bdd156d))) (q (q (w 0x3b205fc29d010e 0x2fc40187d307e2 0xa743e587fd0a0a 0x6414d87ed02c6) (w 0x2fb457d40bf8e96 0x200c28b83f10472 0x21c3fa80bf0042 0x1d2c14d87ed02c6)) (q (w 0xa743e58019100e 0x2adc23e87f4810f 0x201c57d8571161e 0xa743e58517010e) (w 0x2fe00c880307e2 0x278c5ad85f71611 0x1a9448d836f0636 0x2fb437086f50df6)))) (q (q (q (w 0x1dbc23e80f50fea 0xd9c40380bf02ba 0x145c043806d0fee 0x200c11c801907e2) (w 0x7da05fc29d0f96 0x8405f40cb88fa 0x25a205fc1b3100e 0x3d4222833f0a96)) (q (w 0x1ff4282806d0fee 0x6414e87cb017e 0x1b4242802280db 0x1e644b1876f12d2) (w 0x1f4c05a82390de2 0xa743e58bdd1006 0x2fc3fe88070032 0x21a00cc29b0fda))) (q (q (w 0x201c00c87fb0196 0x4425d4019806a 0x176c250838d0b22 0x1b62e28806806b) (w 0x62043c1070fd5 0xa6c40240b58b9e 0x32e320806c817f 0x3b612082c917ad)) (q (w 0x2dac5a985610c51 0x69c37f8b4109a2 0x10bc06980c302b2 0x116c2e141038836) (w 0x27e04f80a3088e 0x115435e80a70b85 0x177420d809f085e 0x17740ec409f897a))))))))) (q (q (q (q (q (q (q (q (w 0x29e2b0854c8147 0x28c42e810b9416 0x6ec0cf86ff013e 0x144c25e87cb1006) (w 0x1e4c3f9822f0a32 0xb1c1be410f89ea 0x1b209dca6306a2 0x13dc58e8145831e)) (q (w 0x13d4087832b0276 0x1634036410f9086 0x65e004809e8277 0x170c2c581eb04c1) (w 0xd7422d84f30212 0x177420d824d16d6 0x6cc2a086fe8367 0x12f420d8793032e))) (q (q (w 0xd740ac84488367 0xcc06185dd0dfe 0x282c05683b1099e 0x12f420d81b310ba) (w 0x2d4c2a081588367 0x6ce2ee841b0366 0x130404f8a0b0275 0x1bfc051858f09a6)) (q (w 0x6cc28e81bb033e 0x10ba09dc793097a 0x106c061809f1416 0x6ee2e288f4833f) (w 0x5640cf8ac70731 0x106c3c983371416 0x158c081419f8bba 0x4ec0cf851d0a9a)))) (q (q (q (w 0x40e0d9851d0146 0x4ee2c784c10375 0x2340bd852b0fd9 0x1b6c0e680590e56) (w 0x132c5ef81b1031a 0xcfc02487eb085a 0x1114192844d0082 0x1ff40878793165e)) (q (w 0x56409d87cb0206 0x114c19587f3066e 0x113c222419f9416 0x132c54c8a930796) (w 0x4ec5a986c30b62 0x106c0cf839502b2 0xcac19883370206 0x132c0ed85a68277))) (q (q (w 0x130436183c90376 0x1114226813b0b1e 0x25620cfc33702b2 0x1d2c3f6822b02c6) (w 0x23d423e80fd0b4e 0x1dbc17285c5100e 0x12a41e587eb0ff2 0x67c2f084850942)) (q (w 0x5640a28b530d86 0xcdc2c784c10836 0x2bdc3f540fd8276 0x39e07384b88277) (w 0x10e20cfc41b0885 0x146c0d9c3370836 0xb1c22281591086 0x146a0ddc3c90c82))))) (q (q (q (q (w 0x6ee0dd81d9831e 0x252a0edc5dd033d 0x6ec03641dd8926 0x6ec00f88048377) (w 0xb7c52d41f78ff2 0x3d43cf41f98926 0x176c0cf42018bb6 0x6ec4b488048413)) (q (w 0x12344df8b3c845f 0x2fc3f681f707be 0x1202117c22f0376 0xe941ca83c90412) (w 0x148c043876e847b 0x203406d816303f2 0x6423487690e96 0xf7c05f87ed063e))) (q (q (w 0x7dc257823d10ba 0xe9416380190be2 0x8bc3fb81bb100a 0x124c0788444810f) (w 0x12a442e40f1890a 0x43c28d41bb894e 0x17c400c88050c82 0x3b630880ec83ef)) (q (w 0x20143208b1d031d 0x201428d85f10032 0x1f4a0fcc5f10032 0x1fb2117c57114da) (w 0x41c3b7423d89ae 0x41e2428493088a 0x9062f880190955 0x1c7c48d8b490a91)))) (q (q (q (w 0xdfc3a580f10bfe 0x9043fa832b08fa 0x8f43fc8367045e 0x19041a581f91006) (w 0x21c2f88019100a 0x8f607a8b5681e3 0x6440280f103b1 0x8bc32040f18be2)) (q (w 0x7e42f88019100a 0x148411184ee83f3 0x162c2ee8351097a 0xd2c0ec422f8b12) (w 0x17c400c88050c82 0x1904083813a83b3 0x17fc2f88019100a 0x7642f2870111d2))) (q (q (w 0x7e407881f70ff2 0x3c62f88019100a 0x2014078846f0a35 0x283a078c5f10032) (w 0x6ec222410780ce 0xe2c4c0413b81ea 0x201407888428377 0x28a078c5f10032)) (q (w 0x85c30140a38a3a 0x23e02e808e83b3 0x2cfa0fbc2e5097d 0x3c403641f986ba) (w 0x906237806c842f 0x139a125c0d31455 0x4360ac810d0056 0x124c126c2e51481)))))) (q (q (q (q (q (w 0x11f43a5815704ab 0x20f213bc5c5100e 0x1bfc061842f0636 0x12a409d8041067e) (w 0x63c23c87f30496 0x43c029841b01e2 0x9dc020c06d0ede 0x85c3f9406d8fd6)) (q (w 0x4041ab895e8277 0x51c036864b064a 0x1bfc09d8367095e 0x114084806c8277) (w 0x1b4125813a80db 0x9043fc406d8836 0x94a020c04100da 0x139c056845306f2))) (q (q (w 0x2d4c02286ff0186 0x176c3b4824b0892 0x43420d8041100a 0x1cac1f981dc8083) (w 0x1c441ea804589c6 0x3ec3f580f906c2 0x6404380150be2 0x1fe405f87ed02ba)) (q (w 0x1fcc07a876f003e 0x34c40284e7065a 0xf64022406d82b2 0x110c22984ad0906) (w 0x21c0ae87f300da 0x17c405687f9065a 0x176c00f84e70fda 0x106c40280bf0032)))) (q (q (q (w 0x3d43b7815901a6 0x10ba022c0fb0fd6 0x564069841b124e 0x14cc07e4045808a) (w 0x13640d887d30f96 0x40c3fe810f09ba 0x55c483406d9086 0x12a43fc876f07e2)) (q (w 0x12a043c4850942 0xb943b7814f16d2 0x1b7c38e860105a2 0x111419f83d509b2) (w 0x1ff440187d3010e 0x132429987ca8097 0x43c26e806d0362 0x201c2af81030ffa))) (q (q (w 0xcfc09888430b8a 0x1fac02585b1088a 0x51420d8b530bc2 0x3c43f9847d0e96) (w 0x210c08185c5100e 0x2092025c045021e 0x1214254876f05ca 0x2d4c2f087eb0096)) (q (w 0x43c022841b028a 0x1d2c49a894c8097 0x21e2ee844680db 0xd14212806d12bd) (w 0x1da400f8b530ff2 0x12c40280190bb6 0x10620d8041008a 0x2d1a022c50b0031))))) (q (q (q (q (w 0x28f2025c493136e 0x2af42f240f18256 0x40e16d88c281fb 0x1e2084c2db1619) (w 0x1e6048809502ee 0x43601883af0671 0x1792087c29d0fd1 0x1b9c2ae41318a32)) (q (w 0x1724464413b8c5e 0x5660e486c6828b 0x272a0c7c5c91189 0xcd40c241c98842) (w 0x20ea0c2c1a5001a 0x17143f442178b8a 0x68416582688483 0x92e2e487d68343))) (q (q (w 0x1f62129c5c91055 0x28b213bc7d7003a 0x282c26442799452 0xa262e8889684f7) (w 0x2252159c5d11191 0x177a163c887003a 0x12f4505827b09c2 0xebc58442c98a3e)) (q (w 0x34c1c942cb876a 0x11b448640c38186 0x1b43b740d388c2 0xe12191c2bd0572) (w 0x1efc0c54333880e 0x132a1b7c55f0a9a 0x10621bcc55f0a62 0x11bc239438d8b92)))) (q (q (q (w 0x80625382008723 0x24ba078c25f01e1 0x14e414a417382e6 0xa56210839c84bf) (w 0xa9a1c9c4230ce1 0xd5c36040d781ae 0x2a62ee80a8854f 0x295a09dc5450275)) (q (w 0x97c0f843998a8e 0x5e615e817883e3 0x150a0c9c5170325 0x178c1c6425f838a) (w 0x1fa428a88c6871b 0xeb62fa878a873b 0xdb2053c327014d 0xdb62d384eb0432))) (q (q (w 0xebe457850f0fd1 0x5621dac3ff07b9 0x14643f443b9801a 0x124c0fb43bb90ee) (w 0x223400e887c83ef 0xf1e2e888b68783 0xf7607780f90dd9 0x6940ce836906d9)) (q (w 0x2c1425e85dd09d2 0x26320cec51d0a9a 0x57c5ac43698a5e 0xf961d286f886db) (w 0xfb600e802710fd 0x1f5a203c5c91169 0x6220cc7e9004e 0x14d45024429852e))))))) (q (q (q (q (q (q (w 0x10de2eb8428885b 0x22ec21b846d1111 0xeb61d6849f094a 0x15cc45d83ff118d) (w 0x118425d84df08da 0x1e2c34181710dbe 0x14141a1809b172a 0x22bc5ad88b70362)) (q (w 0x71425782290baa 0x201c16d83ad021e 0x26e4448471052e 0x189a087c1fd1631) (w 0x26e04d83ad852e 0x2224230846d1175 0xeb60b88af1075a 0xf9437c83c91175))) (q (q (w 0x10e60b8865d0402 0xa6c411809b1075 0x10e444b88770516 0xa2c411409b875a) (w 0x208c51988d0875b 0x225c4d9828b0f16 0x4445a9409b8136 0x11b445d86c9006a)) (q (w 0x106c51a842d08c2 0x26c2ed8297100e 0xd614b880711b2 0x8a204dc4ff15c5) (w 0x23ec21b888908e2 0x139a01ac4af006a 0x17244138889066e 0x2222114c0351192)))) (q (q (q (w 0x10b62e4882716e2 0x225a21cc6990205 0x115606d80f51642 0x189c0a2c2970289) (w 0xd7c026899088b7 0xaa41e98083044e 0x89e1af8ace8107 0x7340e5823b00b5)) (q (w 0x19e033816a80b7 0x20ea0b5c237151d 0x174362435f8536 0xcc596445f80c6) (w 0xd5445d86c5083a 0x19c1c2838107f6 0x29c195897510aa 0x140c45b845b1112))) (q (q (w 0xe741d783bb0fd2 0x3bc362439d89ea 0x6dc2f243af81f2 0x17d412e41b7873a) (w 0x6f417881728777 0x18dc23688bb0256 0x105422f8461083e 0x5c408d828f0502)) (q (w 0x1a4c16d836c8257 0xe74147883b173e 0xa4c3f482971192 0x11c43b3417384ba) (w 0x12ea0b9c17305e3 0x1004232c4a50c3a 0x1b5431b812d1416 0x2d5c22f84f1083e))))) (q (q (q (q (w 0x46c14781730e82 0x5ce06a829702e2 0x4ae06a84710255 0x2e7c349836d05e1) (w 0x97416d812b0e82 0xe743f4828f1076 0x4ae14b88c90526 0x20ec09580db01f9)) (q (w 0xa4c1ce825d051e 0xdb207ec2971192 0x130c457412b92ba 0x1aa40e88a1b04be) (w 0x1c2c38485970cce 0xfd45cf85e50dea 0xbc646388c900b2 0x14fc0d289ab048d))) (q (q (w 0x22fc1bf8385069a 0x11b423085bd1176 0x354149832d01b2 0x5cc08981b9052e) (w 0x215c23240d981fa 0x1d0423684611176 0x6e406c887705e2 0x3f446381730472)) (q (w 0x1fa4147883b02e2 0xa5c4648293073a 0x3641dd878a81b3 0x8a41d740fd914a) (w 0x22dc49f833f088a 0x225c20d86c90942 0xe743c582d901fa 0xa4c06c883b0fd2)))) (q (q (q (w 0x232406a825d051e 0x118423688bb006a 0x2ac425940d9914a 0x246c0a3815d01fb) (w 0xa4c3f481310e12 0x232406c828f1076 0x235c22a4147852e 0xa4c3f481310e02)) (q (w 0x1e2c14b88c901b2 0x2a020b9c877028e 0x107c31b812d024a 0x2aac0b284b8825b) (w 0x46c096845f0e82 0x246c0a3878b02e6 0x35443b81310e12 0xa3c41d87e9095e))) (q (q (w 0xa4c14b88c901b2 0x46c0968066828f 0x51c06c84af01aa 0x3d453c889680cf) (w 0xa3c41d806701b6 0x225a033c25d01b2 0x19c3c581b7085a 0xa5c41d88c9028e)) (q (w 0x354149825d051e 0x225c06a842c80cf 0x2324147883b036e 0x4b612e8293052e) (w 0x4c4384891b01f9 0x54c06c82971192 0x1e2c096887700ce 0x19a07ec2930fd2)))))) (q (q (q (q (q (w 0x4744a1412d8222 0xb5c07383ef07ce 0x1c2434c891b1186 0x179415d82b10e16) (w 0xa5c464839d14f6 0x54c06c88631182 0xa4c3f482370ece 0x1d040b7883b02d2)) (q (w 0x97403380fd02da 0x1fa41ce893e823b 0xcfc45b82db0526 0xc9422285dd1046) (w 0x80422986b71192 0x47444b841b1502 0x5a40b7883b025a 0x12bc06a806701fa))) (q (q (w 0x2b743d7406781b2 0x19c0a2888881b3 0x4762e7845a81fb 0x4b600c85c71009) (w 0x4b202fc35500bd 0x6c45a5412d8b9a 0x51e05a87f4828b 0x51a0b9c24903ad)) (q (w 0xb7c02541478082 0xd4c03580468097 0x6de21c8720808f 0x1a6403683230ee9) (w 0xa14390876f01b6 0x123416d8b3d0bea 0x1fb400c828b0fd6 0x1fdc02985e3017e)))) (q (q (q (w 0x2d400f87f9028e 0x1ff43d481ae80db 0x7c3fc80bf0fda 0x242c03681470fee) (w 0x2d61b389690bc6 0x1a940e889e710a5 0xd2437e86f50cce 0x147c25e8b0f0ae2)) (q (w 0x7c3fc8517016a 0x2fc3f6823900da 0x178c485812d0ff6 0x2fc3108b5a816b) (w 0x163c00f80190be2 0x6be2f1812d0ff6 0x12e415f87131701 0x246c32f8963008a))) (q (q (w 0x25a40d881cf0cca 0x1ff427f806d0472 0x1fe405a87f3035e 0x242c05f87ed003e) (w 0xcac18f406d8bc6 0x15241c241af8032 0x6bc03683df07ee 0x1fec05a87f3008a)) (q (w 0x1b600f87f9025a 0x6bc39585491669 0x2cf439086990206 0x2fc3f6801f0ff2) (w 0x1144b481470fee 0x1162f1890b0fe6 0x10ca05ac1b71679 0x1b44018019008a))))) (q (q (q (q (w 0x254c00a811a808b 0x2d43fa89350ffa 0x1fe42e78be10bea 0x2fc3f68019003e) (w 0x178c48581470fee 0x2c3a00ac04512d2 0x107c554842f0232 0x1494031805d0dfe)) (q (w 0x1ff43b7872b0bb2 0x2f842fa80b50fea 0x6400f87f90b9e 0x51c3fb80bf0fda) (w 0xa2c2f1890b053a 0x45c089836712d2 0x1b44018045002a 0xb6c0d889a8802b))) (q (q (w 0x1fe41a28014808b 0x12da00ac019003e 0x54255401987c2 0x1fd402080ca803f) (w 0x5600a8805003e 0x7e108821309bd 0x135c07a818717b1 0x1b61ea85548083)) (q (w 0x21205fc5c910f1 0x2341d484170796 0x21603d805d012a 0x2d0a046c60f12c9) (w 0xb6c0a240cb82ba 0x12f428e8b008233 0x51e17082a2825b 0x61e01385c910f9)))) (q (q (q (w 0x1f1a0d7c5c51159 0x175c43e41b78796 0x75e07c81f88373 0x222208ec01d0239) (w 0x175c442421188b6 0x8a62e882108427 0x2cb44c980330c85 0x21ea124c53b0656)) (q (w 0x174401a425d8bae 0x21ec00e8aae8547 0x9c00e8884857f 0xbc614d855a85af) (w 0xbc418fc28f0029 0x22ac2e388c485e3 0x9fc2e580148647 0x13c021837e84ff))) (q (q (w 0xd162e48756809f 0x521aac5d10029 0x172443d439d8f0a 0xeee1f6888e8753) (w 0x22321f3c5e91115 0x280c00a4187830e 0x12c40fc43ef96ce 0x1b5416441f986ba)) (q (w 0x1b2c04f88a91416 0x106c0fc82a70f2e 0x176425e851f053a 0xa9c35d8a00854f) (w 0x43a153c51f097a 0x20c3a68acf019e 0xfc4351815302c6 0x176433f880f0a2e)))))))) (q (q (q (q (q (q (w 0x1e643b884bd05fa 0x2fa414e87cd0472 0x18344048609103e 0x20441538813091a) (w 0x2d6c3058815138a 0x722087c51f07de 0x78454c41c984c2 0xa2c08742a78b16)) (q (w 0xbf62e8883a821f 0x229219ac3350019 0xfbe2e8835d806a 0x25a21fac8f30965) (w 0x2b42087c10f13f2 0x16f422184490226 0xfde2ec881d06a2 0x43a200c5cd1061))) (q (q (w 0x743ac410f8516 0x247c4cf44178eae 0x2842216c15d0926 0x16f4490417b82f6) (w 0x16041ab84988867 0x115630482888873 0x2ba2041c0830cd9 0x88c02183830b36)) (q (w 0x43c13588cf03d2 0x240e441e9897a 0x2b3c1c58bea8013 0x72625e82a90b16) (w 0x32612d80c904d1 0x2b12111c8e915ed 0x2ae44c280db0356 0x117e07c81588553)))) (q (q (q (w 0x5c432e84a30081 0x7401d882a8083 0x27945ad8041105a 0xd52020c82f11f2) (w 0x1041ae8355852e 0x43c16d82e50ee6 0xe9425d404185a2 0xa6c14e804088cb)) (q (w 0x11ce14b80148083 0xadc3ad847d04b9 0x11ca23ac297002a 0x11d441744818baa) (w 0x2b6c2b38b0888eb 0xd5c3cf8a67066a 0x20bc2ec82a9077a 0x1812154c51f021e))) (q (q (w 0x189219ac1ab1536 0xcd44c243bd852e 0xef444582a9090a 0x236c2ec84bd0a3e) (w 0x8e417c868f11d2 0x20bc23a80211142 0xd7416e810f0fb6 0xa6c09a829d06aa)) (q (w 0x17540dc40418082 0x10a45ad846f0373 0x1041f785f10c16 0xaa622f8a668083) (w 0x252a020c04108e5 0x2400642dd82ae 0x161c54c8567134a 0x11f40e481e103d6))))) (q (q (q (q (w 0x43c13585d9106a 0x20aa004c51f097a 0x24416801d08fa 0x20ec0208b0f053a) (w 0x2a32004c2c1052e 0x20a0e4c15302da 0xc6c5d181c91756 0x1c2fa85570ee6)) (q (w 0x20a459883f10a2e 0x74246882b0cfe 0x43c13585d9105a 0x20dc14e87cf095e) (w 0x104587851f097a 0x7842b38a988107 0x3d4361858b14aa 0x55c0fb41c98402))) (q (q (w 0x20a41f881c90ee6 0x243a78083106a 0x147c58782970ae2 0x9ac41d82c1097a) (w 0x20dc020829d021e 0x18845ad84008013 0x10400485f1095e 0xaa40778a668013)) (q (w 0x8417e8bb68107 0x16f408984488393 0x176440e835116c2 0x22089c10f04d6) (w 0x3d452e40098392 0x2614d80088393 0x23a154c0db16a5 0x1664310408f82da)))) (q (q (q (w 0x12bc2ec84cb0bd6 0x147c25e800905e6 0x289a160c041161e 0x10cc40e41fd83fa) (w 0x21f219ac10f04d6 0x259c55643bd8076 0x10411c82db0a2e 0x10062b8810f0012)) (q (w 0x255c24680a910d1 0x2b3c5d5800702a6 0x1de425e851f0962 0x8e43cc840110da) (w 0xbcc09a826b0bb2 0x2408782db053a 0xf4c1eb85710082 0x255c0e48a088803))) (q (q (w 0x2eac0a9816d0c92 0x10400482db05e6 0x9ac25e84b10ae2 0x147c1e985d9021e) (w 0x7da214c29d0fba 0xfc4214876d02ba 0x43c14e84010faa 0x7de2b880410012)) (q (w 0x24403c82030d71 0x224a03cc22b1452 0x54c4ab848d0392 0x1e43cc87871756) (w 0x12c45678043000e 0x22ac25e851f119e 0xf340fb88c70fca 0x15c42c083db07a6)))))) (q (q (q (w 0xa74179826b0bb2 0x2408782db06aa 0xef2021c38b0082 0x10b43c04079803a) (w 0x1e444683570392 0x84455823907e2 0x2c3c45787dd10da 0x241aa829d0086)) (q (w 0xd5421b40438082 0x7dc23c887c83ef 0x10c1aa88af0f8e 0x17dc1d881d48407) (w 0x12bc505827b0836 0x2d6c28f84bd0082 0x9ee01082a683ab 0x7544cc88890ace))) (q (q (w 0x10c1aa829d052e 0x80c587851f097a 0x40c39a41d58082 0xe8c3bd8699011e) (w 0x2ad458485f50e42 0x84443c82770ace 0x15c400482db06aa 0x147c1138041161e)) (q (w 0x9ac021829d097a 0x9de16585d9021e 0x4c13b82970591 0x17640ea8227000e) (w 0x10c14e810f04d6 0x10e101851f097a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,720658413684662405),(2,6287759922768338584451925302886404),(4,16711999552),(5,163),(6,119860593524869),(8,1035942826683719814),(9,119860593524871),(10,1474612),(11,119860593524883),(12,12986944728737727979552),(14,16979255381),(15,13208337187766832341039),(16,139104932995303),(17,4169428083101386858537),(19,139102516093015),(22,1157564208629350464),(23,98967322140813),(26,138555177050236),(29,9335079439123485098071),(30,1720435537103675423),(31,1139547611433148617),(32,16711999584),(33,9187519000081469309012),(34,463922443028193321),(35,64987179291709346206105745),(37,6510092319),(39,936859236566360199),(40,549703412597462412191520178318),(45,49183728013840390285115098396371238916),(47,8560329696077853892743),(50,508963389050380329),(51,138552760770684),(54,126457260597391),(59,72845344589573134576918664),(60,9335079431974511476823),(62,4422080338314117699579800034803847),(65,8855477608954727776388),(66,4868332962466785707419261637632135),(67,1040453574143393942),(68,1026930677478531177),(70,76473450493253093336817872),(71,936836143399403655),(73,106391670943718207530532893),(77,508963387104223273),(78,1035953269896061033),(79,571997517233660919837176782980),(80,508963389251969097),(81,1085494519158989007),(82,4169428086949677555753),(83,1085494519158907081),(84,8523395679379462021252),(85,876598),(86,117112082899092),(90,3579060199205053472785),(92,3837386676580475396137),(93,1860048775423991895),(94,3099179116718851145732),(95,117661972242518),(97,959380530956247174),(98,968373436358566035),(99,959367336615452819),(100,959370086870974611),(101,1697910392141389855),(104,89464680079549715785760804),(105,1013427027972522024),(107,69218862224589580804358277),(108,391848905735929887),(115,544992736026689568),(117,13577884568688433569833),(118,9335137994714264248482),(120,968376734893375635),(123,11843278096073809510436),(126,16912916604),(128,118210789040275),(129,11806353092075787198481),(131,950370033166598281),(132,4169432591648816554022),(133,72846304058987637320040653),(134,116561655931021),(135,16711999542),(137,9187518998432538239144),(140,4058752127206559244329),(142,712789),(144,1116992221443792959),(145,31133418816193965720936477),(149,36573843258877927512842257),(150,1085494519158710445),(152,206716306792489),(154,1573027),(157,37480832969673354212917292),(161,1108009217821393055),(162,4058752127206357917737),(163,1878034033922203674),(164,40047537162667575893057693577821429896),(168,207262103035942),(172,131951194325124),(181,257511175503508768520681955336),(185,1085469776657268881),(186,8301791526421677801502),(188,4612172442924493283345),(189,7674714809115379597445),(192,421967749017621098016838501415330152333316),(193,127008023060627),(194,76473007717344430653874309),(195,1139536064412590180),(196,12986944728737324965905),(197,1139543212379906212),(199,136355548889173),(201,65804249997893968256935446047940362281),(202,74357203052065644621316246),(203,69823915677937124003561619),(204,9335137994716411928752),(206,4888650045273899197649841059971253),(207,1108007568553976006),(208,9335083925129450070164),(211,810742502202318980),(212,1026915284316102788),(215,136354743689316),(217,125908511531141),(219,8412719720189254008932),(220,15302557749),(221,123160269267102),(222,596749970605233053198351302801),(223,819750800968704134),(224,1035927981531660455),(225,1585329197751656521),(228,118211393142943),(233,49187358565167906820731697376048496644),(235,127008023134343),(236,14094960851357212065870),(237,1040453574143418566),(238,436893148011298847),(239,307041168527758110209454997532),(241,869275001425002549),(243,72544035579977141976752192),(244,5213195834519921470013059259482280),(246,227055661408278),(247,1013423726283423879),(248,76473118411317473239965865),(249,102266259734690),(251,2039893),(252,4990047236500344320194109387374727),(253,9445818460808271995045),(254,74357498236005668173193351),(255,1031448572636569773),(256,136903896260767),(259,11806208965891655467037),(260,1121518367436087494),(264,16913170556),(265,131955623329845),(266,65894242622850079749456006),(267,138551350992960),(269,1080973873006977129),(272,8449626716386238996644),(273,227056533643319),(274,1860043277463117897),(275,40878466961410820634118651451989622918),(276,16913170485),(278,1441187618040913952),(279,8855513641600037798089),(280,3800322046148986871840),(282,9335137994714801275044),(286,968384431474770065),(287,869296994543485073),(288,138549740380200),(289,1031441426616492201),(290,13208364209916567019561),(291,8707894651364685815941),(292,5050916747627543549496386758541480),(293,116559507824680),(294,436900844592693279),(296,14130701413602044862537),(297,116561118437440),(298,53330005196831),(299,567041223198826935265332330629),(302,123159530176565),(303,500950148459655933253254766961217501470737),(304,837769598330101906),(311,19647332212727234408218646),(314,1396163716931960851),(316,1080969473349263401),(317,344407132393438803628992129387965353197736),(319,12953510009),(322,51681207705622),(324,138552827101237),(326,8560329692229227577479),(328,257522660409538627833044402184),(330,1108009218089869447),(332,3579091724402445164573),(336,15200585531234789654536),(337,138555177050165),(340,1108003719927685143),(341,4169428084750654242847),(343,15089914069593136472110),(345,138555109081141),(346,11363487112520941248532),(351,123159530176599),(352,1135044010799046820),(355,1139547059529613432),(359,4169428083100715655199),(363,1139542655241158743),(366,3579091732648782192669),(371,2150158270771006118245676999884844),(372,869299742987010207),(374,860288145685758111),(376,16107708528),(379,2109551357672841624852033526038545),(382,138551350526005),(390,9150634525732254580777),(391,9482761497892609032257),(392,819747495520755752),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(399,1581108),(400,113949818828313847023517751),(401,136355549839472),(402,122060220833975),(404,4169387534761150717984),(409,8892375591354986168456),(410,9187518998432269533334),(412,954875284611965060),(413,1026932878649892996),(414,1026937276964839556),(418,116558702518300),(419,1396172513696210991),(420,111225344864155832655675433),(426,2039933),(428,7933032307332180639879),(430,138555176222816),(431,138555176222784),(432,1035941177416278150),(433,1035945575462789254),(434,1035945575865442438),(436,1121528813736173783),(437,12986944728737795022865),(438,11806208975237504278545),(439,9335137995816192082120),(440,76171440408285519812329668),(441,13614165527149926465544),(443,125358687846486),(444,9335137994716479037604),(451,9335016377178527531072),(452,15053020595190753755202),(454,8120885333),(456,139103322095700),(457,135254360244371),(459,210013029621815),(460,33854018585804027250196524),(461,59847953106111429574983815),(462,633901773896662832674883518516),(463,20771479608898944531284343423091736617),(464,15385070990219155111948),(468,123159530381408),(470,138555176222774),(471,1135025313731870844),(474,72846562295392469364818062),(476,8855419053362740609158),(477,1139537163924217958),(479,871608923411475773052359835680),(480,1139536064413335652),(481,1860048774350102601),(482,9076811512392852299977),(483,138553900974133),(487,7637744768020833730696),(494,1008924524165496928),(498,9445746393866707402911),(499,1139533865389334624),(502,1139537157682937943),(503,138555175993397),(506,495449291633442848),(507,41377089721584384904641663934464852112),(515,136354877718613),(517,9150598490336890331256),(518,1116972980930379861),(523,1139528367697264668),(524,6198664521646495924264),(531,77380144848943670346965168),(534,436893148682518559),(538,9335034403677772824780),(540,8892375605649576943782),(541,279803768797938281253037219872),(542,11806208975237504294929),(546,122060220711062),(549,1031448024156020871),(550,1031449124137525461),(551,8486484173537817460935),(552,230903549452314),(554,9482747982699437932597),(556,74357203016031898994720918),(557,16912449621),(562,1153045214564819104),(569,2039860),(576,2039909),(579,136351656353846),(588,1071984270166769830),(607,4058720597062372016160),(610,8597142120531425009812),(618,257513593355211053671976845329),(619,16980385985),(626,11806353092076122742801),(627,118211795779732),(643,136353669906485),(646,136354743648309),(653,14228553849),(657,292766964819165206),(659,9076883578784056991945),(661,4464580496828169379881),(662,999917328803684502),(667,89767354301347138382331933),(677,108202919607636518030991401),(678,1085497268072390852),(679,1396163717401862163),(694,1135039063399170220),(700,1026900988382969909),(702,33551491928950896100589612),(703,1139528367697477686),(709,131957436039342),(725,77380144830929271837294767),(731,436884901539864605),(755,563003284097769503),(762,5838921759),(777,64381867651527906635710611),(786,1139537711398125655),(789,1787965337157812228),(792,1823994134176776196),(793,3318039),(794,125355600289832),(795,7748447747163028619411),(796,229253879201812),(797,131956697071669),(798,31133308234815862091358230),(799,76171182117838041390874820),(801,616566985794377865346520776836),(802,1139514621721690274),(803,14499618272979467206722),(805,8486470664937690030214),(806,3800421130838347161622),(807,111225344837124888237309997),(808,1153060608666992819),(809,1139547611433074913),(812,1139527814987710492),(814,123709488152735),(816,3449129),(817,3481897),(819,3547433),(821,72845455265533977341075592),(823,14942340130748496445506),(825,1842030525603495980),(827,3416373),(830,210014305050718),(831,626472924587516475052981395657),(835,3547447),(837,1720435537305067551),(838,1860043277261791305),(844,3547457),(845,25300811838),(846,1139527817538895912),(848,1026937273072009348),(849,279807698175895012607363776544),(850,3449161),(852,3514697),(854,170981642264670),(855,756685010740740136),(856,1026900988382969956),(857,574473397090807682966138028164),(858,954843394345042004),(859,1108005919286091926),(865,131406069620886),(866,1134987379439861884),(880,111225344864159681416273961),(882,69219231389185426411004063),(885,117112082866309),(891,3481969),(892,9445746393866908729503),(897,3449209),(898,1139547611097391305),(903,1134992872366907445),(906,8043748802220925706402),(907,1117012568181407864),(915,1085493419378811013),(921,1860034479222349855),(925,1585329197751713865),(936,1116972980930379829),(937,210560637919254),(948,1121518367436087446),(954,11806353092076257116189),(955,118207634505758),(966,99515802632276),(968,9224493560170953719986),(972,495449289687171103),(974,68916815457832183499653268),(976,959359089606967336),(977,14094443002827449352254),(978,15302557817),(981,623994625845537117522585813128),(989,1035937876733272169),(990,1044949476249747601),(993,227056735281246),(995,1026940575633997924),(1038,75264155684704446714396840),(1043,16913301625),(1050,75264155698215245596508328),(1055,7379517371482253041727),(1056,118209647952019),(1061,1013429776953188487),(1062,70126147096801536703266948),(1063,7047444454062500708488),(1064,67),(1066,125908377215123),(1072,1116972980930379896),(1074,210013231210558),(1089,111225344855152482161532969),(1096,14905446628856175190060),(1103,1585320400517603357),(1108,981897982156128310),(1112,111225344837137533896237097),(1117,1135026966690889852),(1130,136903425425460),(1131,3383639),(1133,3383607),(1137,9445872508951535780027),(1140,3383679),(1141,954846142989500446),(1142,67103020796430335752716433),(1144,8053588008),(1147,8744711522236567945300),(1151,8191250673024489439367),(1152,1108009218089869510),(1157,8053489704),(1158,981897982156013608),(1159,21542715454),(1160,64987179143083960426365063),(1161,9335137996365948010692),(1163,8707894651363880632489),(1165,3514721),(1166,2892097),(1167,1445708813008764960),(1170,34156213174255431560249392),(1173,210013029670967),(1176,4169428067157797052448),(1177,7010478906672380297358),(1179,8191070527389791600782),(1180,851216067392225312),(1181,756686656652083240),(1182,122060220784775),(1183,3837386676580274069545),(1184,1116974629257904180),(1185,262470492037476332793191841836),(1186,7933005284632488460420),(1188,29319919473864323361013792),(1191,1720437186975481918),(1193,88512699531280),(1195,4058707070319363227680),(1196,423374103261872160),(1199,123160269275294),(1201,3383655),(1205,1860047126223708230),(1208,83021986971678),(1209,292766964819214368),(1211,11806353092076122857501),(1217,136903425425462),(1218,170428664832038),(1219,176475978784806),(1220,70126184003803232857030790),(1226,512564606734553706001419346056),(1227,188022998622278),(1229,47833118335007),(1231,1441205211434975263),(1232,31435650401713008532815880),(1234,42041541452770861791971978035911262340),(1236,51681207705638),(1238,1139547059462455416),(1239,9445818456958974943392),(1240,9335097462319832735945),(1242,136354744500320),(1244,549703412597448901392638066830),(1245,138553498476640),(1247,210562987049040),(1249,8560226109437798129797),(1251,139103321096220),(1254,53330005245983),(1255,12987016787982039982112),(1256,3579091724402914983968),(1258,1035937873579024425),(1259,14905446628856040898589),(1260,257515709381291302889053274120),(1261,16913170553),(1262,1396163716931985415),(1268,99136086640987943144570948),(1270,279807093712985201444485931056),(1271,3481929),(1274,1116980128896811128),(1275,11806425149670160670752),(1276,125356539822133),(1278,125357210992693),(1279,1080990368634101844),(1281,138550679355445),(1283,53330676514847),(1284,963862685744357416),(1285,1031444175731146949),(1289,125358553333813),(1292,117112082825397),(1294,118211795779765),(1295,136353669947512),(1298,125354794983452),(1304,1080973869852729385),(1307,136354744402004),(1309,12101681162681919782980),(1311,136354743648341),(1313,53332421361696),(1314,1117018059497611305),(1315,193520556793888),(1317,9150598493085333971064),(1318,125358687854678),(1319,7674777890300112208007),(1320,9150589481488032718968),(1321,614092616356500735821922615416),(1327,136354743689336),(1328,74961333834901890245099640),(1329,1040453574143418569),(1331,8523395679379461947524),(1332,25636462686),(1334,1071983720276877513),(1335,108312969494662),(1336,193520556310559),(1337,235851753979935),(1338,1139547611097530583),(1339,1040449725718405270),(1343,210013231112254),(1352,436900845263970336),(1354,136353669906533),(1355,423374103261970464),(1358,1139547058992291960),(1359,176475777458198),(1360,138550679609398),(1362,74357719596934553157623974),(1363,9150670547930928717944),(1364,8412674679794329354372),(1370,1720435537305329726),(1372,170428664832022),(1373,227053513662486),(1375,14942340134597927993410),(1376,7084369465202650300469),(1381,968391031363379333),(1385,8560293666731079549064),(1386,1044949476249747589),(1392,74962182511230070920511590),(1393,4169432591648816554025),(1394,53330474958879),(1395,126459138850869),(1398,1585320401457127453),(1399,12986944728737593425937),(1402,609136020496080754009288392838),(1403,210014103412791),(1404,34155954870285607035469855),(1406,1000352269719158940293994381341),(1409,125355600846888),(1410,1085497268072390820),(1411,76473745681695617137934504),(1412,1121526065091354820),(1413,1108003720128938134),(1415,1121527164602982497),(1417,136902083084342),(1418,1085493418036633764),(1421,1441187618913443888),(1422,8892362086054467592393),(1423,9335137996365948010660),(1426,2398355985748178763798),(1427,1337629569448730662),(1429,65894242622850078675615876),(1430,1031441426750709908),(1433,1080990367828746281),(1435,9445818456958437687455),(1436,11806353092075787296797),(1437,89464975227449398050234376),(1438,1720428389808480311),(1440,1112516666678870180),(1444,12987016787982039621649),(1445,495453140528119846),(1449,1108003719927685270),(1451,905310946343420049),(1453,140754200355045),(1454,140754200355017),(1462,999917328669073543),(1463,11806353092075787255839),(1464,1031442526463664276),(1467,74357129229057803783684231),(1468,210021687107687),(1469,436896996973273126),(1471,62871780364728738858016904),(1477,1697913688730034217),(1478,1139547060267761784),(1480,9150661540731674001528),(1482,1396172513494884393),(1484,1585320400316342304),(1486,1085494517682479270),(1491,136904633532470),(1493,591805161882311353947127013526),(1494,4219253766397522424581977686638737),(1495,99135754568056224505733137),(1498,136902083084340),(1501,1153058410315161801),(1503,1085495618804056136),(1504,136352327442496),(1505,8560320698774204096645),(1517,77380144848956864553672879),(1520,31133418915280305019871273),(1522,136905304703030),(1524,75264081699513687138377782),(1527,9150242665829321703544),(1529,1044949476249747591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2657307 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147c25e829704f5 0x10e0fb804283ab 0x80e45d867f0869 0x80c4d880a70c41) (w 0x20d45ad81e907a6 0x9ac2ec84bd161e 0x104257829d021e 0x14a41aa800905e6)) (q (w 0xd3423c87c683d3 0x25cc2b881ab0932 0x1d740b182b712ae 0x74246887d08fa) (w 0x54020810f05b6 0x22bc01088ab0472 0x7a43ee800906aa 0xa740218529052e))) (q (q (w 0x1ef40db84428407 0xd4408983f70b7a 0x84101888d103a 0x10c29481e9115e) (w 0xa74087826b0bb2 0x10e1aa8041095e 0x36c19a89cf10d9 0x1a3c34b8abb1236)) (q (w 0x1e040ae8493133e 0x10c020810f0402 0x22bc01088ab0472 0xa743ee800906aa) (w 0x74233887c8227 0xd544578113111a 0x92431f41138086 0xe3c195841d0cfe)))) (q (q (q (w 0x7562fb81d4836f 0x2d7414b81b70422 0xe541aa829d0bb2 0x2c3c28f84bd0086) (w 0x1e420dbc0410226 0x162c20e81eb04c2 0x9ac01085ed134a 0x12f41c78395021e)) (q (w 0x23c3a040218a3e 0x17d434c878b0206 0x2ad42cd802f0e42 0x225c3f486210582) (w 0x12bc5ad82970042 0x2416d835505e6 0x3c0208b0f0ae2 0x147c0db8227000e))) (q (q (w 0x10c1ca8113097a 0x1764087826b053a 0x10c1ca81d4801f 0x2d6c14e8041161e) (w 0x27c19c40218226 0x132c584803714de 0x7e401086210b32 0x3c41a842116b6)) (q (w 0x44c25e851f161e 0x9ac2ec8043071e 0x104257829d021e 0x120400482f3026a) (w 0x267c0b187428013 0x212c10a400f85fe 0x2caa010c40507f2 0x4c1dc4041801a))))) (q (q (q (q (w 0x744164043802e 0x16041c8408f9056 0x1060098040813f 0x10a087c2230d1d) (w 0x10a089c46b08fe 0x1e020dbc46708f2 0x101402141d58b9a 0x7ae149801483d3)) (q (w 0x1aca068c1b101a1 0x41c14b8989000e 0xcac29a8009085e 0x176c48041f990aa) (w 0x1db43a9868a8407 0x3ec07a87cd0622 0x1f3c3f287db0ae6 0x1fa430686090c16))) (q (q (w 0x85606d80090fbe 0x12ec23283c91219 0x854088844108c6 0x57453842158be2) (w 0x1a1448d82150fb6 0x1f343b682d904e6 0x178c478828b01ea 0xbcc478421581b6)) (q (w 0x2cdc48642278bc6 0x1db40ba846108da 0x23fc1b2417585e6 0x9864df867c8493) (w 0x9de11385c50fcd 0x9ee2e285c90831 0xe343eb85f502e9 0xa0c3e6861b0fb2)))) (q (q (q (w 0x1f9a0bac2270fce 0x1f5a149c2270b92 0x209a069c29301a6 0xa4c3eb8b1d08de) (w 0x5d406982270fce 0x2c74531809c81a7 0x27611387e70496 0x1f620bac5c50831)) (q (w 0x1f9c04e829384f6 0x9343e6409d844e 0x56c03086af0202 0x1ef43948ad50706) (w 0x13d41fd80d30fb6 0x12a43b683d1090a 0x89c3f38293013a 0xb9413f87cc813b))) (q (q (w 0x124c11387e70d36 0x1f9c2f280d30fb6 0x72204ec09d044e 0x1db414980d38696) (w 0x27611387e7013a 0x29dc0c180f90d5d 0x1f9c34e82408203 0x17243eb809d044e)) (q (w 0x2b4a04ec2270fce 0x404030893d0a7e 0x10643ec809d0696 0x109411387e704ee) (w 0x3fe07f8444813b 0x1f643d08b711605 0x109411387e70832 0xd2c1ac410184ee)))))) (q (q (q (q (q (w 0x1c04e832b02b7 0x1f643f4869d0202 0x89c3f382770832 0x28c044409d884a) (w 0x7c4eb41018f76 0x76200fc77505fe 0x32a120c6470dd2 0x5d43ec40cb8926)) (q (w 0x172c49d8b7082eb 0x5d421285c70fba 0x282c2a64175884a 0x122c00c424d8abe) (w 0x9fe1aa87e884ef 0xa066c0cd0029 0x12a4486400382da 0x96e12d80148527))) (q (q (w 0x220214bc5d11215 0x146a153c8c1004e 0x271a147c027051e 0x3e453b42c1826e) (w 0x35606a80148593 0x52134c2690029 0x99c00a40c18182 0xa06140801484cf)) (q (w 0x5212cc2590029 0xb1400a42c38586 0x6960d28014858b 0x69a14fc263053d) (w 0xb3400a41a784c6 0xb3650c80148597 0x5216cca1d0029 0x31400a43358c8a)))) (q (q (q (w 0xd2e4208014818b 0x521aac78d0029 0x98c42643598c6e 0xe3e5658014871b) (w 0x521c8c263160d 0x98c31243a39786 0x91e12380148773 0x190a090c1210029)) (q (w 0x98c01743bd84c6 0x6160c28014805f 0x520d0c1a10029 0x3f400a419d833a) (w 0x19e033801481fb 0x52064c0c90029 0x2443f4015825a 0x2c9c0e6412d910e))) (q (q (w 0xa220e6c4ff0ae6 0xa2c44a42638722 0x4b400e888e87a7 0x7a61fc81e887b7) (w 0xb0e12c82c304d1 0x1c5a099c4570265 0x20da1fbc453074a 0x14bc32943f985e2)) (q (w 0xa7450984018722 0x10164438473110e 0x6c428181510bc9 0xb6c147882a82a3) (w 0x106600e845a851f 0x1062210c22f14d9 0x55c53844298ba2 0x10de4d78b8c8867))))) (q (q (q (q (w 0x110603080f90235 0x69a221c2b71649 0x13242178033040a 0xce2d885b31682) (w 0x20b222ac4550bd5 0x6c44e6445b863e 0x118e14d882c88bf 0x422232c29b1129)) (q (w 0x6c4200889309fe 0xa24004888f0fb2 0x20b4145881308e6 0xa7444a837708ca) (w 0xa7444a4377912a 0x11960ae8af88803 0x115223ac9870205 0x1754446852f0722))) (q (q (w 0x204c0d881091126 0x2254004888f07a6 0x42614484010fb2 0x224c446826308a9) (w 0x42427a84ff09f2 0x1f6444a8009111e 0x81c17341098802 0x98e0b18775045a)) (q (w 0x11ca144c1630eb1 0x225423188950212 0xb9e12d86128213 0x22521e9c5fb0ad9) (w 0x33c5964401949a 0x133c105803888ab 0x8ec1cf40398346 0x22d4410873f1192)))) (q (q (q (w 0x68e2e588bd112a 0x15b4267802f02f6 0x106c2de803910a2 0x27740c0805a805f) (w 0xb8c170865f04ea 0x12340a280bb0d5a 0x208445185730362 0x172c45e8895116a)) (q (w 0x274178802f08de 0x6c19f84f506ce 0xd3c06183150836 0x14841c5837f07aa) (w 0x90c1c285350a62 0x2c1958855020e 0xcac1c28535053e 0x2c42a81070486))) (q (q (w 0x27dc05d868e805f 0x228c3b28163056e 0x20e4159846f08fa 0x225445a87e7118a) (w 0x14d429085310b96 0x41c121832b070a 0xa0c005841b10aa 0xf4c134402f805e)) (q (w 0xe401781a5048e 0xe2c1a780c3062a 0x14c41bf85bd0b82 0x21540058107070a) (w 0x14dc068402f8656 0x1f9c46288390eca 0x6342e288b51042 0x19c2678153063e))))))) (q (q (q (q (q (q (w 0x11ec23c83b10236 0x90c2de828101aa 0x107402085310a6a 0x106c0178365009a) (w 0xcac1bf83850a42 0xe642a800b020e 0x214414f81a30139 0x85c41c405b8836)) (q (w 0x16e1fc805b0506 0x174444b89971149 0xb4417d868f11ae 0xbcc387829f04fa) (w 0x69c0ff809100b6 0xec408d84cf02a6 0x10ac23d847908da 0x14c429a85c10b66))) (q (q (w 0x1340278257067e 0x148420d83650092 0x41c195837f070a 0x10401c83b30016) (w 0x16f442a841d005e 0xe94241402f8486 0x107401780210073 0x15b2027c00b10aa)) (q (w 0x245c0cd8aa7074e 0x16f41958221053a 0xaca02dc02f083a 0x2c02780cf03f2) (w 0x32027c05b0836 0x172c027405b8792 0xe9c1e48040809f 0xcac29c89170702)))) (q (q (q (w 0x2c083841d0b7a 0x16a048c02f10aa 0x16f41c0838d1362 0x15cc24686a280b7) (w 0x1d940b0823b013b 0x228c46288b50e7e 0x172c05dc1090fce 0x6dc1fe841b08fa)) (q (w 0x13d429a85310a42 0x41c195804f00b6 0x2c017802107be 0x13e0488855083a) (w 0xc7c41c81650139 0x22d4451810907be 0x1f9c462873f0476 0x9c2e2806680b7))) (q (q (w 0x15cc08c8812813b 0x1f6444788930502 0x148402d809d08b6 0xff41e4838109ea) (w 0xe940fc804107f6 0x84048804f01aa 0x107420d8107005e 0x8642a832b0016)) (q (w 0x11b44258a4f0085 0x564030832b08c2 0xbe01086eb10aa 0xe2020c5210519) (w 0x11141bf81b708a6 0x18407c835302b6 0x842e582cc8073 0xa74159404f8656))))) (q (q (q (q (w 0xe4166853903e2 0x1bac42a8159005e 0x13c195802108aa 0x2465dd82b280b7) (w 0xacc14d830f05f9 0x115c08a814b0122 0x6dc021837108a6 0xdec1e4804d0092)) (q (w 0x21540ac8b2d059a 0x13c19584550dd6 0xaca021c021074a 0xff405d4049836e) (w 0xe0427a85350092 0x10416683df0086 0xbc01c804f00c2 0x1154375885502b2))) (q (q (w 0xbe02d832b0042 0xdfc29a834f0091 0x184027802f070a 0xcac166885502b2) (w 0xc52017c0210dd6 0xe61c2837d00c2 0xc641c0806f0779 0x2154005831510c2)) (q (w 0x84375832b059a 0x20ba021c02f0a62 0x20243b9883308be 0x454124830f0f9e) (w 0xa2c14e80330bd6 0x2cb422a82cd0536 0x115c2298041081e 0xfec1d2801308ce)))) (q (q (q (w 0x2c42a86eb0072 0x1841c083530042 0xacc195802f0a62 0xb34021801308ce) (w 0x14c401c83fb074a 0xcac42a80210dd6 0xb342e5802f0016 0xf9a010c32b0042)) (q (w 0xf9c4dd402f88de 0x6ac0d88ae08067 0x17e45ed83348073 0x10e23782b28083) (w 0xc4417d82b71215 0x1f9c11387cf02c6 0x42c4864049804e 0x1363dd80890202))) (q (q (w 0x172c2e2846f00cd 0x16e1f9836a809f 0xa4a026c04d0435 0x1343ec4067894e) (w 0x11f43f4404d84f6 0x7c3ef406f8b8a 0xc942ee833f0622 0x19c5a981c90cde)) (q (w 0xc6c1d5869d077e 0x17143f4841b05b2 0x1c044b1870b0d32 0x58c5238b990d52) (w 0x1c2448d806f0e92 0x1794065876d01ea 0x13c3ed87d50fc2 0x172c13d87d90fa2)))))) (q (q (q (q (q (w 0x1fa4233804c803f 0x12a4049404d8b8a 0xcfc51d4067890a 0x3d40b781c90236) (w 0x139c18d84330eda 0x1a74033893d0186 0x1c243e786a91236 0x1d2402685e5003e)) (q (w 0x1f6c3c787d500de 0x1fa413d87d9009e 0x1a7200fc1750b8a 0x1f9c104804d8952) (w 0x854223404f803e 0x176c20d804f009a 0x11ca026c01f0fce 0x1f3c23e87490b6e))) (q (q (w 0x1f9c026876d044e 0x9fc23787db003e 0xa5a026c01f0fce 0x11bc01a404f803e) (w 0x7c3f3804f00cf 0x1be0aa80d8809f 0xfc2f5852f0075 0xa2c3f3403f8c12)) (q (w 0x1a640244089803e 0x243ef894f0e42 0x134504827f0fb2 0x224188804f0fb6) (w 0x7c3f382270f9e 0x11cc1c886348093 0x1f6402487e5007e 0x7c3f3827f009a)))) (q (q (q (w 0x7c3f3827f0cb2 0x1f9a01fc24b003f 0x7c3eb803f03ee 0xfe0868096803f) (w 0x176c101829506c1 0x194a024c009072a 0x61a026c5350bb6 0x17541e0404f8b8e)) (q (w 0x24600e84048113 0x222049c49d0e2d 0x2212044c1eb08de 0x1e4096808f014a) (w 0xddc00e803b0122 0x22400f836709ae 0x27c1dd404f809e 0x54430784150b52))) (q (q (w 0x8e417a82d711ee 0xe1c01385f10456 0x9ca03cc4d7003a 0x1c2c3438027051e) (w 0x105a044c01d0262 0x250a047c15f08ee 0xf0c228837507d6 0xaec1588631004a)) (q (w 0xbe444289d70272 0xeec0d6826d0316 0x74459d81cf031a 0x9c027826b0002) (w 0x1c0428c85f1054e 0x1c2c33386990e06 0xe1c09887090d52 0x39406f84d7003a))))) (q (q (q (q (w 0xb0420b80790112 0x9c00e804f0982 0x940478734804b 0x135c00e8387004e) (w 0xeec1a1854a804b 0x16a42d685710a3a 0x23dc39a860f082a 0x8ac11c823705ae)) (q (w 0x9c02784c10be2 0x4c438089630a32 0x1e626b801d070e 0x135c00e82db070d) (w 0xaec0d681d28113 0x1954399816713ae 0x18c431583b90cb6 0xeec02c805700aa))) (q (q (w 0xbfc17c8151004a 0x199c03c80890a9e 0x1c2c38086990d0e 0x9ac00085190262) (w 0xa9c02784c1095e 0x135c00e83870be2 0x7c2e581ea804b 0x5b40424025804a)) (q (w 0x1a4035803a809f 0x1a602c816a8077 0x1cda03cc5c91021 0x422042c735003a) (w 0x15cc08740898bc6 0x24605f8894811f 0x23b204bc46f0112 0x1724451409d82da)))) (q (q (q (w 0x3bc07c8860813f 0x30e20187168177 0x203a06cc1b113b1 0x4a080c8170042) (w 0x19ca083c47908ce 0xbec18082d50466 0x22d2087c22d055e 0x1d0a09cc4fd0a26)) (q (w 0x1dea0a8c16302ba 0x172439a41618b92 0x14c404641678e7e 0xb7c572408d881e) (w 0x5d62e4886682d7 0x5ee40980270afd 0x61e23f846b1151 0xc4a0cdc5331225))) (q (q (w 0x78c18f41a38016 0xef43a84135826a 0x68c18c81590336 0x68c16686c50af2) (w 0xa9a09ac135062e 0x103c0f4419b8832 0x74e2548b6c839f 0xf6a0f1c3cb07ed)) (q (w 0xe2c08541e98776 0x20e00580828217 0x462090c0090241 0x17ec02041f18a06) (w 0x6060c881808083 0x7a0c8c29d003d 0xa1c00f41f78a66 0x7e0f5801e83f3)))))))) (q (q (q (q (q (q (q (w 0x6fa0e0c1c50381 0x7140d441bf838a 0x69e0e281a68353 0x97a038c1c500e1) (w 0x4d435041c58b1e 0x1324297840c83d7 0x68c18c81eb0abe 0x1b1409a86b502b2)) (q (w 0x69a0f5c5c5026b 0x7fe26484cd040a 0x20aa102c4730322 0x82641888290042) (w 0x218209ac5cd0269 0x15e210ac1eb0322 0xc640d1847303fe 0x68e10a81eb10c2))) (q (q (w 0x68c29781350d61 0x4d60f5886102b2 0x566218802507cd 0x68e004829b1065) (w 0x4d2049c4a10125 0x3600b8013001a 0x4d200bc02710cd 0x8bc1e681fd15aa)) (q (w 0x17745368521097a 0xb4c0c041eb86a2 0x9c413a834701a2 0x19d433c88db0cc6) (w 0x2bd458540d18362 0x7f6036814e8303 0x14c419941ff888a 0x60c0f54215864e)))) (q (q (q (w 0x86e19b82d8842f 0x2e520c0c41b0301 0x8415f422191b6 0x89e23985d51132) (w 0x226c1a185050171 0xa2c40a40b98012 0x89c43580b9045f 0x2e614d882f0322)) (q (w 0x2e445184310065 0x8cc44882708067 0x89e1e484268173 0x8ce38089630489) (w 0x672121c4d71055 0x4d2122c55f0502 0x32124c7270896 0x92e4d7846108da))) (q (q (w 0x193a12bc0331115 0x61c3a641f583ea 0x72c0c682c2830f 0x87e0d5821f03e6) (w 0x202212fcaa50225 0x4145bb426d863e 0x9c6233800c820b 0x2b203bc17700ed)) (q (w 0x1dca139c41b01aa 0x55e0a8874f02ae 0x2ae2a38af70155 0x250a13ac3f11161) (w 0x12fa01ec57d007a 0x9ee24883e10af6 0x221a13ec0210a19 0x25da13fc5d708fa))))) (q (q (q (q (w 0x1c5a047c821011e 0x1b92085c0a30216 0xfc421642878952 0x8640e0428d8472) (w 0xa3e23b889a8433 0x2082117c09b045d 0x154449242938506 0xe1419f802909a2)) (q (w 0x25aa014c32f15aa 0x165410186f1067e 0x14d401483df039e 0x73e24982ce8053) (w 0x2d4c223845d0e2d 0x29d429789fc8407 0x11ec234800c852b 0xa7613e8506852f))) (q (q (w 0x7ca14fc6b70019 0x2c17441f38016 0x8fe005823e854f 0xe72157c00b062d) (w 0x2c38a42bf8016 0xb0e0058a668583 0x2a2166c00b05d9 0x2c0cb40a98016)) (q (w 0x3b600580ec832f 0x11a0b9c00b02e5 0x2c02040478016 0xb3e00589448083) (w 0xd22005c00b043d 0x145c2b981b106e6 0xb4e5a981b6843f 0x7240db42d58836)))) (q (q (q (w 0xb8421f81fc85c3 0x22d42b9814505a2 0x3d40b782d50bba 0x221c43a88c50a2e) (w 0xb560cb813483fb 0x7f43c4849305b9 0x2314451887507e2 0x177416941fd8526)) (q (w 0x982169c0f50836 0x175c0fe4261890a 0xacc41c876511e2 0x7e404741fd853a) (w 0x7f43b288b5056e 0x9d2047c8a3118a 0x8e418086950dee 0x58c45a8139011e))) (q (q (w 0x21d40fe8765056e 0x221a047c8a3118a 0x175c3c488c905a6 0x7f43b285b70ba2) (w 0x23e14e808f1146 0x23242eb846f110d 0x23e04781398ba2 0xb945ca8a730d09)) (q (w 0x11140f185a883fb 0x157c05d82270d86 0x175445681b301da 0xb423384790e2e) (w 0xacc4438839011e 0x6cc16a42278bae 0x42e20d81d70216 0x12140c6844d163d)))))) (q (q (q (q (q (w 0x1a4433b829904ca 0x12132c2b712ee 0x992002c0b3016e 0x142ea88ad03ee) (w 0x25cc34781b511b6 0x10c42db82db12ee 0x58c15b808f10be 0x174446482310eca)) (q (w 0x141c3b28163056e 0x4e44514005844e 0xaca002c8b5000a 0x3ec20d8b53020e) (w 0x14410864b0bc2 0x10e44d640058a0e 0x175c4b988870356 0x58c00282b7011e))) (q (q (w 0xacc11387651146 0x2cc28e850c8167 0x26b2047c005011e 0x221c1928b0b07a2) (w 0x3ec00285dd0bae 0x10c159808f1042 0x16283827d0a0e 0x16602c823b043d)) (q (w 0x16159827f0009 0x1cc1e4839b10c1 0x144092884f012a 0x20404e814b1372) (w 0x23e07a81690952 0x2ce07080dd0c55 0x246c4328aef0079 0x1a3c34b857b11d2)))) (q (q (q (w 0x57411b843d0f32 0x71201ec2df0926 0x2de33386a50dee 0x3764748b790ed1) (w 0x2b9a070c5d710fd 0x2407040fb8012 0x4e60c88004824b 0x3d40b6826103fd)) (q (w 0x1643b982d10e5e 0xa2c40481cf028a 0x20cc2b983f11666 0x110a02cc29b0012) (w 0x1d7c0db81630552 0x106c2ed800908fa 0x26c00482db078e 0x1bc407a80dc8297))) (q (q (w 0x206423282750ee2 0x52c14583f10012 0x37602c80091666 0x37402c809b0249) (w 0x52e2eb898280b3 0x20ba02cc0dd00b2 0xa6c02c889b045e 0x5c40ff40598012)) (q (w 0xb943b980f50946 0x2c4c419814505a2 0xa6c00488330ae6 0x1be41f2844e81bb) (w 0x2ccc06e41698cba 0x11bc15140dd8012 0x38600480e1036b 0x3820b4c17102d1))))) (q (q (q (q (w 0x1409c80dd0136 0x3740da814a81bb 0x166002813900b2 0x2ce43b1847d0425) (w 0x231c4c288db0d1e 0x2445985d10362 0x22845f2829b106e 0xa8c237821281bb)) (q (w 0x1402c80dd000a 0xa2c40740598272 0x24437809b01bb 0x164439829b1052) (w 0x270a02cc0050272 0xcbc01482790822 0x9e2014c53509fe 0x14c0e583850812))) (q (q (w 0x63437181cd0cce 0x13fc2b384d109b6 0x812070c3270ae6 0x188401481430b7a) (w 0x804006832701c2 0x514172877301a6 0x2eec29a88090362 0x15cc27f85db0516)) (q (w 0x27f40d183f90536 0x492014c29b0322 0x58c0c340e18042 0x1364371869913ee) (w 0x26c42de8449067e 0x3d40698201001a 0x26c5f482ab0ee2 0x8e42ed85350516)))) (q (q (q (w 0x34c089412589fe 0x26c56082ab0ee2 0xa6c2578621024a 0x8e42ed8bbb0516) (w 0x13404d8814824b 0x84c145812506ba 0x64407085d10042 0x13600280590052)) (q (w 0x386249815d0651 0x3ec145809b13f1 0x16402680290322 0xa6026863b000a) (w 0xbf2026cb530f39 0x1d9a02cc29b052a 0xa2c2e888230532 0x4c05680cf020e))) (q (q (w 0x1da40c08b53090a 0x1642ed80090836 0x24fa009c20101ea 0x6e2056c449067e) (w 0x3ee00980cf8a5e 0x4c07d8a750451 0x1e0c2db875e8027 0x25cc15b8a2481f7)) (q (w 0x16dc3a641258362 0x54407d81250ee2 0x11f453a828b0a5e 0x5740fe40fb8012) (w 0x208a092c5d10f16 0xf1c09287710bce 0x16400480fb0516 0x29d2009c0130322))))))) (q (q (q (q (q (q (w 0x3ee00980cf819e 0x4e07d80130451 0x804004861502d1 0x2d4c08383ee81f7) (w 0x176c004841b0302 0x3ec12e801301ea 0x45402640fb8026 0xda430a824b0222)) (q (w 0x12620d85db0092 0x22640d983dd0159 0x141416f88150baa 0x226c3bf882f0516) (w 0x2420d804910d6 0xfba024c29b0bb6 0x4c07d8049019e 0xcbc1d740138322))) (q (q (w 0x104c3de8385008e 0x22bc3a0876700d6 0x1a3c2ea81031672 0x22dc0d8898511b6) (w 0x14ec38280090ba2 0x280c0c880590026 0xfbc00987050516 0x1401480130e0a)) (q (w 0x4e08e8886800b 0x2252014c27d058d 0xe945c840478026 0x12623385a50b5a) (w 0x70a014c0050051 0x1444a81ed0d9a 0xb1c13e88c510ea 0x122026c0051192)))) (q (q (q (w 0x166076855f0a3a 0x18f4056c8b50a1a 0x21d40028895058e 0x1444a848d0526) (w 0x13401688f10052 0xa62e888391192 0x1b4436980b71159 0x145c5a485d50db2)) (q (w 0x1444a848d10ea 0xb1c4ca89ac809b 0x27b205bc16f1192 0xc2c2f785fd0aa2) (w 0x2dc115823f0612 0x225428b83f11192 0x1e8a05bc875118a 0x25447485fd0792))) (q (q (w 0xf3c04086cd0416 0x13c0df89ad0386 0xc1c1538303060a 0x1cfc05b82d105d6) (w 0x36c2578765009a 0x38c3c4816f11e2 0x20e401482831042 0x28445a88c9058e)) (q (w 0x21d44628005112a 0x25623e82c6809f 0x13a05bc27f1191 0x1446482c708fa) (w 0x10bc18d89a0809f 0x17403182ae819f 0x2dc026876481db 0x33c20f80ed0e7e))))) (q (q (q (q (w 0x12340278053022e 0x1444a88c9058e 0x21d4462851707e2 0x1a34056404d91e2) (w 0x225446482c70d9a 0x2dfa027c875000a 0x93c16389ad0806 0x1a3418d82a0815b)) (q (w 0x22d421784f50686 0x157c02c841f0092 0x14c08b803b026a 0x93c056805d00c6) (w 0x123402781890e7e 0x1d9444a887502de 0x1446482c708fa 0x38c3c4804d005a))) (q (q (w 0xa441c82831042 0x9f400288951192 0x174400288c9058e 0x58c48f8b388053) (w 0xee2468298805b 0x2322024c2db152d 0xec3b2804d812a 0x17440148005112a)) (q (w 0xadc21d81f8809f 0x13202cc48d02c6 0x231402c87650ba2 0x21d402788210052) (w 0x208202cc005112a 0x21d202ec04f03f2 0x2560028895044a 0x2e6452382770711)))) (q (q (q (w 0x58c34786cd021e 0x16c48e84e4815b 0x291c13b824080b7 0x23a40b1848d1732) (w 0xd044cb40b7815a 0x43c377848d03b2 0x1b6434c88d711d2 0x163c0568095016e)) (q (w 0x17442f88bd00b2 0x2254014816310ea 0x18c5f74095800a 0x2de3d5829680c7) (w 0x2da067c2ef0291 0x49c49940b7895e 0x218416681f300f6 0x11f405b807300ea))) (q (q (w 0x221c0638063019e 0x1cfc4a980f3023a 0x1234503805b0f12 0x225443a804f1042) (w 0x17402c84af000a 0x13e04a87650052 0xa402782b90099 0xa7404a8765000a)) (q (w 0x1fc09781f28053 0x2740a7814d0e2e 0x100c5d6404d82da 0xa402188a2809f) (w 0x1444a8429110e 0x14141a180d88053 0x16626b88388087 0x1d8c3af80a10ea9)))))) (q (q (q (q (q (w 0xfc40168ba680b7 0x123401480090142 0x2f92016c0050212 0x240f3802d0076) (w 0x1408480290536 0x424014800900b6 0xec084402d800a 0x79c01680dd000a)) (q (w 0x14084805b0536 0x42401980290012 0x14044402d800a 0x84573405b8052) (w 0xa4004800503d2 0x1ce2ea820880bb 0x1d63e186cd0965 0x1d445b407f80ba))) (q (q (w 0xa4246800900fe 0x1fe2ea810080eb 0xa4004805d116d 0xb403a805a80bb) (w 0x207c15b8048805b 0x16c246802d07f2 0x19414d8808805b 0x68c1fc848d11e2)) (q (w 0xa402d802d02c6 0x12614d8830805b 0xa2032c021115d 0x8431d40758516) (w 0xb603a802c812b 0xb204ec29b1055 0x644014402d8ba2 0x1d7c063c09b016f)))) (q (q (q (w 0xa414d874f0012 0x33c145874c819f 0x95c01687630052 0x11bc121402d800a) (w 0x141ae8089003a 0xb42e88029095e 0x2423781e8803b 0x15fa067c029000a)) (q (w 0x644067846f0136 0x14257802906ba 0x1d400e802d0ba2 0x10642378884803b) (w 0x174401484af06ba 0xb40028109003a 0xb604d81e8803b 0x20ea03ac29b0051))) (q (q (w 0x27403a801d08fa 0x1401480890832 0x33e23e801c80eb 0x18c415a8891127d) (w 0x37c0688057017a 0x214411c80e50086 0x10e1f8834309fe 0x22dc1a1864d0759)) (q (w 0x10c1d640578012 0x22dc20c813700ae 0x192021c8c10012 0x33c02188770baa) (w 0x22400e80b704ae 0x10e03a80050052 0x22240f480c71305 0x22420c80090086))))) (q (q (q (q (w 0x10e03a80050052 0x207c5f0809510e5 0x228444281910516 0x2403a80431166) (w 0x1401480890832 0x260c04d81908087 0xa3c0338243110a 0x106402184af006a)) (q (w 0xa400480050112 0x20ea00ec5d1003a 0x16a01ac6090c2e 0x94453440438852) (w 0xcdc0d340578a8e 0x16c426584c903f6 0xd41af85eb0abe 0x74014852f0012))) (q (q (w 0xa42ea80490ba2 0xd605b8029013a 0x1d7a024c68d0159 0xa2c40c803b08fa) (w 0x240028109006a 0xa400483c70052 0x16e23e88228077 0x214402d80490e99)) (q (w 0x1234282805717c2 0xa414580050212 0xd405b803b0ba2 0x21fc5f089828077) (w 0x2dc014803b0012 0xd60028109006a 0xee002848d0211 0x126014829b00e5)))) (q (q (q (w 0xa4004805d10dd 0x15c02280b680af 0xee01a803b0092 0xd401d828b00fd) (w 0x42201ac5d10052 0x260c0d8800516f6 0x20ac014800910fe 0xa414d80b7006a)) (q (w 0xa4237835c806b 0xd42e8800504ae 0xec20283ee8077 0x74014803504ae) (w 0x162e58043000a 0x222200ec3bb116d 0x5ec41140298486 0x2afc00c866e806b))) (q (q (w 0x660b18b99148e 0x9c201dc0a30499 0xa443d404388f2 0x229c5b8887e8093) (w 0x4d202bc86f003a 0x1064433405b820a 0x5c434405d90d2 0x74c07f8134802f)) (q (w 0x10c19682c10952 0x19620d842f08ce 0x10840f584230789 0x25c44b40678bba) (w 0x106c043407384ae 0x3d4069829e80eb 0x56c536833c80ff 0xb0c22c81bb07ae))))))))) (q (q (q (q (q (q (q (q (w 0x177400380f90592 0x11e4032400786a2 0x21e1ab81c880cb 0x2563bc80210f01) (w 0x1d7a051c005003d 0x2b64ea874d0a56 0x72404a84931351 0xb6c0d8893f067e)) (q (w 0x354212810100ae 0x15e00280fd0086 0x6404ac9d704c5 0x246c11680ab148e) (w 0x1c241f4869911d2 0x1794073870b0e02 0x2144056816300ae 0x3f402183b708fa))) (q (q (w 0x26e2055c00513aa 0x5b404080ad837a 0x1ddc3b98403050e 0x246c5d784330e5e) (w 0x1d3c2f287090d52 0x28c4ea80ab1052 0x8418f84c10076 0x119c23e821b04e6)) (q (w 0xb6418d80fd0086 0x14ac44d40b7800a 0x2dc4ea882f102a 0x119c23780210076) (w 0x1418f80fd0146 0xd5c1c981348077 0x179205bc5dd03ae 0x20dc41985730466)))) (q (q (q (w 0xc7c4ea80ab1012 0x15cc0f840bd800a 0x20bc40a88a11136 0xc7c260803b017a) (w 0x2dc051846f0042 0x106c10d80fd0086 0xee0028281000a 0x2dba05ec00508e5)) (q (w 0x100c2d3822b01ee 0xf40c684c50e7e 0xab415d82b104d2 0x14140d888bd12e6) (w 0xf6002816310ea 0x9bc148805501d1 0x18cc26285a70456 0x6c415689d704d2))) (q (q (w 0x25cc00282db0a0a 0x26407881f3041e 0x29840e9801110c2 0x21440b1803d0f12) (w 0x6c445e841b0862 0x68441c88b510ea 0x20845a986c30b6a 0x157c05e87650176)) (q (w 0x9cc010831f01aa 0x10c05b80a308fa 0x46002841b0436 0x208400889311189) (w 0x20e423e876502c6 0x28c23788a3063e 0x10c10d80b7116a 0x178400280bd0836))))) (q (q (q (q (w 0xec05e80bb16a6 0x3f420d821b0086 0x14642954011800a 0x10c115804e8077) (w 0x46c02981d108fa 0x25c4002816d01aa 0x1534123818d0662 0x7425e80150316)) (q (w 0x40c3be87370076 0x157c03980350196 0x179438586670d32 0x146418f83870502) (w 0x7c0108425002e 0x1400880fd004e 0xbfc23e8288803b 0x1794385869905b6))) (q (q (w 0x224c11c80170a32 0xbc2128387004e 0x7c1408035003a 0x4401080fd063e) (w 0x11cc43a4017800a 0x1a64116401d800a 0xaec15886d90732 0x27441fa84b3076e)) (q (w 0x11f43b281630086 0x2f8416d858f091a 0x760518021003a 0x208200fc0050501) (w 0x2f400e802f8502 0x58c4a4401d800a 0x11f445a87650242 0x231411c83f10142)))) (q (q (q (w 0x1234051802110ea 0x142398005003a 0xf612389f4803b 0x95a00ec01d0211) (w 0x20e200ec01d08de 0x4400b801d176a 0x46002831f01fa 0x5e00282c511c5)) (q (w 0x1cfa00ec5c51071 0x46c057816500c6 0xab40a0813f0462 0xa5c5a985b504d2) (w 0x14e002841b01aa 0x14b202ac2bd0245 0x131426385a303c6 0x1543b2829700a6))) (q (q (w 0x6c42828b4b0ae2 0x21d405d810b116a 0xb6416d802101aa 0x14008841b0436) (w 0x42029c0110b8a 0x29444af40558b8a 0x2b8c45a8083016e 0x15443a88c50a2e)) (q (w 0x106c139821b00a6 0x14e00284af0042 0x14c04cc5c50211 0x17c4257861f0146) (w 0x14e008801d0022 0x4d40cb80b71415 0x86c16c841b03ae 0x2b43c440a1800a)))))) (q (q (q (q (q (w 0x54c0af81550e7e 0x1b446282bd0462 0x14145718765089e 0x22d42388461088a) (w 0x21d445180930176 0x9cc10d80a10b8a 0x14008802104d6 0x14c05180110132)) (q (w 0xb9a029c011003a 0x1dc061406d800a 0x26e402881290cd6 0x35a03bc16d126e) (w 0x2612049c005034a 0xa5c5d5835b0072 0x4d40b6851d04d6 0x35403680630126))) (q (q (w 0x70c4624039800a 0x2bb445a87650072 0x36c343891b17c2 0x1c7c43a87890e7e) (w 0x171405a82850e42 0x17d424682db167a 0x4400e80110042 0x2040af873e803b)) (q (w 0x7bc1b183b50462 0xaf403787891496 0x4642b884710eca 0x11840068431116a) (w 0x6342a88b048073 0x57c11b82f702f2 0x167401e406d857a 0x20402781bd1372)))) (q (q (q (w 0x292c25d806d0e7e 0xaf4037878902e2 0x12f400a84710eca 0xb6c008826b0072) (w 0xffc010805510ea 0xcc2368461001a 0x1c201cc005003a 0x36c2a8811b048e)) (q (w 0x57c11b852302f2 0xaf401080d50116 0x142036c0050022 0x204027859d007a) (w 0x7bc25d806d0e7e 0x1bc3c481711496 0x542388765057a 0xe428288b5097a))) (q (q (w 0x34135801107fe 0x74019846d08c2 0x14010805510ea 0x102c036873e8073) (w 0x5c452581ef0976 0x1d9415e806f0f12 0x2b8c45a84bd08e2 0xe430e88c50a2e)) (q (w 0x442f8805510ea 0x11b4230800d0042 0x20e2008c01d0066 0x28c029801100aa) (w 0x88a008c005063e 0x44017401d8ae2 0x14239800500aa 0x1fc00381348023))))) (q (q (q (q (w 0x177405381830746 0x1e0028531097a 0x21fa010c01113b5 0x287a017c8670076) (w 0x1400880fd0042 0x111407a877a8073 0xcfc4d484850926 0xb6c28181b1127e)) (q (w 0x4401dc5c910fe 0x4403c84af000e 0x91400e8700807b 0x44433802f0262) (w 0x6457e401d800a 0x441b7402f82c6 0x762e4801c809f 0x2e64523822d0129))) (q (q (w 0x1e2028c1630032 0x76008803d003a 0x80c224834b059d 0x16c42de832f0176) (w 0x141bc8b15046a 0x14e23a873e807b 0xb04211845706b1 0x104c10a8383059e)) (q (w 0x14c002853100d6 0xf40d282670176 0x12bc00388b50362 0x5dc1e74007800a) (w 0x27bc5d7802b0e7e 0x1a0c18d810d0672 0x133c2d0847f153a 0x16fc3288985163e)))) (q (q (q (w 0x157c06682cb04d2 0xf6002801110ea 0x18c0b9859f007d 0x9643288b1f099e) (w 0x157c00885bf04b6 0x246c017403f800a 0xc7431c40538d32 0x2bf4017866f0d9e)) (q (w 0x15616d81631486 0x9a2035c0b1130e 0x1ac49c8005007e 0x1e24034873f02da) (w 0x1d940b1827b0096 0x221c16d88bd007a 0x21d428281b10022 0xfe0b28068807b))) (q (q (w 0x1ec23f8a5100ed 0x1e24062813500c6 0xf40d280bb0096 0x141401f873f0002) (w 0x21d402788b50362 0x14179882105b6 0xc741f483a0807f 0x19bc09d86cf027a)) (q (w 0xbc11680550562 0x290c4bb8afd040e 0x2e2017c2db02c6 0x198448d81cb0032) (w 0x1a3c349869711b6 0x1d940b1827b005e 0x141401e818d007e 0x13c43a88b50362))))))) (q (q (q (q (q (q (w 0x22f441082db000e 0xe42f8801d110e 0x28c00080110982 0x1e00880910b1e) (w 0x28c00882170075 0x6600880bf000e 0x12f42ee825f0ead 0x6ac2b889ff00a2)) (q (w 0x26143008a7f10ce 0x1c2c34386990b92 0x1c2448d870111d2 0x179438386f701d6) (w 0x416d80111462 0x28c00380190042 0x12a40d2805a8033 0x44c13485af0b72))) (q (q (w 0xb2c06286510bfa 0x2fa00ec005019a 0x4403c80110032 0x85c04d88b48033) (w 0x225441080a3118a 0x2a010c0070032 0x1bf4026808f0cce 0x159c4418a51001a)) (q (w 0x11ac03185510ad2 0x1d9406680c5003a 0x40c17f873f02c6 0x208416d88c50472) (w 0x3d425782f30c46 0x227c3b2400b800a 0x246c4418551003a 0x2c34a86970dee)))) (q (q (q (w 0x188c3c485cf01fa 0x145c17984af051a 0x23141f88011110e 0x22540108875000a) (w 0x1e05180070032 0x2e008831f04a5 0x1c005400d800a 0xc7c41c400b800a)) (q (w 0x14003800b0033 0x2e2c19083ec800f 0x105a005c2db0bca 0x256421a816308d6) (w 0x26a40d581c7173a 0x2c28183ed014e 0x84416d848d0a62 0x7600884310b8a))) (q (q (w 0x14641f6851d0015 0x84400e805d17c2 0x1e421880110b8a 0x7600380a30022) (w 0xe5c1f881f503bd 0x23a437b805d1636 0x6b429081630d32 0x256438587010e0e)) (q (w 0xfb42f289a90016 0xb5c01185150472 0x171416d82110336 0x1424684310022) (w 0x1c00e80a300f2 0x1c00880130022 0x1c00c800d000f 0x4446a4007800a))))) (q (q (q (q (w 0x11cc003400b800a 0x10640444007800a 0x28c281852a801b 0x14008831f1056) (w 0x25c012805c8027 0x7cc2c18245011a 0x4407e860f002e 0x21fc2e28005002a)) (q (w 0x21ec00588870026 0x2e0038011110a 0x302009c00504d1 0x1412d4019800a) (w 0x860028258803b 0xb62011c0051281 0x1415f4025800a 0xe6002834a805f))) (q (q (w 0xe8a01dc005071d 0x140c2403d800a 0x13600281a0807f 0x3f2027c0050339) (w 0x140644051800a 0x56002801480ab 0x35202dc00506a9 0x14020405d800a)) (q (w 0x18e002831e8083 0x9ca034c00504d9 0x1340f94005800a 0x5c10e801d0032) (w 0x183c0cc808d0492 0x10da00cc0bd013e 0x7630780bd02fa 0x7439f823709a9)))) (q (q (q (w 0x27c2e488750a0a 0x2f40d882db0032 0x1c005841900e6 0x2f45e080a300a2) (w 0x231200cc00b00c6 0x2c00c85c9017a 0x27a00cc00b0b9e 0x1c00ec89b0012)) (q (w 0x7ca026c0190016 0x4400a804f0b06 0x25c00b8369080e 0x14420c855f0c1e) (w 0x13400c800b0b9e 0x22cc004818e802b 0x2e0058019002a 0x5600380110751))) (q (q (w 0x12200bc5cf0259 0x12600880198b92 0x444088369090d 0x1c0058815103e) (w 0x1342bf8aa0809b 0x2e00580111022 0x228a00ec09b0039 0x13600380150322)) (q (w 0x4443d801d0015 0x228a00ec007009a 0x7441780150536 0x440ba4015800e) (w 0x21fc4ff81f0803b 0x163c00885c9009b 0x4400c80a30016 0x2f445a4019800e)))))) (q (q (q (q (q (w 0x28c04d800a809f 0x1ac05e883880d7 0x5402884d7009e 0xd7446440198032) (w 0x2a435b803e809f 0x12f407a84a3010e 0x19c00e403f8bba 0x76005858f002a)) (q (w 0xbfc0aa85c9138d 0x54098870b0d32 0x28c005823905b6 0x7600c8051003a) (w 0x64008803f02c1 0x76028801d002a 0x2ae2035c11f028d 0x20c0c9801b0166))) (q (q (w 0x163c4958485092e 0x1bdc34788e911b6 0xb6c0aa82ff0d2a 0x15dc370401b8472) (w 0x1aa036c51707c6 0x1bdc036801b0562 0x55417f86910d2a 0xfc3c484770eca)) (q (w 0x14400e88bd10ea 0x6403380090002 0x8e416d858f002a 0x124000c0a30016) (w 0x164027401b800e 0x6400480010036 0x1714000c015000e 0x4404d80170033)))) (q (q (q (w 0x5e00580010146 0x6e415829b110d 0x6400d85cf0001 0xb1a000c011002e) (w 0x362e78211001a 0x10445ab805f00b5 0xd141b68085002f 0x266c3bd88eb08ee)) (q (w 0x6643c82db0d1e 0xd1400b812b02cd 0x1ccc3bd88eb08ee 0x12f4290803d0032) (w 0x84401482db009a 0x14542f180150b1e 0x443c80a30016 0x17242e2801110ce))) (q (q (w 0x4b404d809c802f 0x6e00888870033 0x5c00d80110019 0x3600580010146) (w 0x5e0088001017d 0x4400b815913b5 0x44023800d000e 0xb401440078002)) (q (w 0x22400482110832 0x5400080a3000e 0x62000c0110016 0x28c00385cf0bc6) (w 0x600080110016 0x4440880bd090d 0x422000c01f0002 0x78403e4007949a))))) (q (q (q (q (w 0x24440bf81c10432 0x152004c44100c2 0x4cc0f282a50352 0x22005c0010072) (w 0x4d407c893d07b2 0x17401d83fb0016 0x171c4104009800a 0x41ef81dd102e)) (q (w 0x362d5802e8017 0x169c106858503e5 0x36020800d0bee 0x34115890f001d) (w 0x10400985bb0042 0xc3416f84930016 0x1e22005c00109a6 0xc400587810b8e))) (q (q (w 0x10c0048aa9006e 0x17401280a308ce 0x4269841b02ae 0x2e00081d48013) (w 0x3641885c71071 0x12c005400f8002 0x46028800b801e 0x24007401588fa)) (q (w 0x55c0b587828013 0x5ac5488770802f 0x17741ab819f090a 0x5e0218157002e) (w 0x5c03482550ee5 0x5400881570012 0x400380010646 0x221a004c001136a)))) (q (q (q (w 0x2451b40118b8e 0x171452f40098002 0x441340158002 0x21c2e380aa802f) (w 0x17405180650086 0x1e9400bc0170be2 0xc55440198002 0x1a3c081873f047a)) (q (w 0x28c03a88b50442 0x17400280f514a2 0x208444382db0836 0x1a001c0010032) (w 0x400680030002 0x7c00089b50012 0x2c2e380568007 0x1d2003c001148a))) (q (q (w 0x1c20d85dd032a 0x2dba003c0030146 0x1de4407883f153e 0x3e407781350076) (w 0x8e400b800701b6 0x1e0a003c0030146 0x3d419f848503b6 0x46c4f4873b04ea)) (q (w 0x54c354891b0dee 0x39c38487070056 0xfc4098833b051a 0xc6c522800706ce) (w 0x17401280050146 0x294a003c0010006 0x1774070878901ea 0x1405180a5116a)))))))) (q (q (q (q (w 0x445688210836 0x451b8003000e 0x44da80010802 0x1724001c01f001e) (w 0x18c0008003147e 0x7c4104003817a 0x4c0f081a8800b 0x1e5f98041037e)) (q (w 0x10c5ce834d07f6 0x42d985b50dd6 0x16fc56a80068013 0x2e741a6852707f6) (w 0x2efc00080090086 0x9ac1b38045116a 0x1c84029871e800f 0x21d423e87651256))) (q (q (w 0x231445e848d000e 0xc01384190046 0x1440138839000a 0x1600180a310a2) (w 0x1e41c80271075 0x1410880110781 0x400184310832 0x2082002c0bd002a)) (q (w 0x18c0024009806a 0x1d940b18328800b 0x144051802708fa 0x14001848d000e) (w 0x40018419146e 0x1400f8008800b 0x2f400a80030862 0xcc001400580c6)))) (q (q (w 0x11bc3d24003800a 0x22b2002c0010006 0x22bc0008005017a 0x2f40d740058002) (w 0x171c000c001000a 0x11bc05e8a94800b 0x173400080510006 0x50002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2657307 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4045,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1107 85),Z2046,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z335,Z4118,Z335,Z335⟩,(R u92 (R u76 Z1423 76) 92),(R u110 Z2376 110),Z3575⟩,⟨Z554,(R (R Z1632 u28 28) u64 64),Z2655,Z3858⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1868 u108 108),Z2838,Z3973⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4062,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),(R u121 Z2102 121),(R Z3314 u127 127)⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1455 21),Z2413,Z3652⟩,⟨Z625,Z1727,Z2676,Z3886⟩,⟨Z927,(R Z1931 u46 46),Z2903,Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4081,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1217,Z2214,Z3339⟩,⟨⟨(R u76 Z488 76),Z4158,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1530,Z2541,Z3722⟩,⟨(R u110 Z713 110),Z1770,Z2697,Z3916⟩,⟨Z984,(R u37 Z1970 37),(R u121 Z2944 121),Z4010⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4098,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1282,(R u110 Z2356 110),Z3510⟩,⟨Z529,(R u63 Z1566 63),(R (R Z2620 u49 49) u59 59),Z3791⟩,⟨Z792,Z1814,Z2791,Z3956⟩,⟨(R u85 Z1060 85),Z2016,(R u121 Z3041 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),Z2050,Z3301⟩,⟨⟨(R Z349 u69 69),Z4122,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1429 92),(R u63 Z2385 63),Z3591⟩,⟨Z558,(R u92 Z1643 92),Z2659,Z3863⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R Z2853 u127 127),Z3978⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),(R u110 Z2148 110),Z3319⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1490 85),Z2426,Z3658⟩,⟨Z648,Z1751,Z2681,Z3900⟩,⟨Z932,(R u101 Z1935 101),Z2909,Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1224,(R Z2220 u108 108),Z3412⟩,⟨⟨Z495,Z4165,Z495,Z495⟩,Z1541,(R Z2588 u122 122),Z3737⟩,⟨Z771,Z1788,(R u101 (R u85 Z2736 85) 101),Z3943⟩,⟨(R Z1010 u28 28),(R u101 Z1985 101),(R u58 (R u57 Z2949 57) 58),Z4014⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4104,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1339 u122 122),(R u110 Z2362 110),Z3517⟩,⟨(R Z534 u12 12),Z1582,Z2641,Z3820⟩,⟨(R u76 Z804 76),Z1822,Z2797,Z3961⟩,⟨(R u85 Z1065 85),Z2022,(R u92 Z3096 92),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),Z2055,Z3305⟩,⟨⟨Z402,Z4128,Z402,Z402⟩,(R u92 Z1433 92),(R u63 Z2390 63),Z3615⟩,⟨(R u92 (R u76 Z597 76) 92),(R u37 (R u1 Z1672 1) 37),Z2663,Z3874⟩,⟨Z897,(R u101 Z1892 101),(R Z2880 u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1191,Z2170,Z3325⟩,⟨⟨Z459,Z4149,Z459,Z459⟩,Z1503,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3668⟩,⟨(R Z666 u69 69),Z1755,Z2685,Z3904⟩,⟨Z945,(R u110 (R u101 Z1939 101) 110),(R u121 Z2936 121),Z4000⟩⟩,⟨⟨⟨Z139,Z4089,Z139,Z139⟩,Z1229,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3428⟩,⟨(R u76 Z499 76),Z1553,(R Z2593 u122 122),Z3760⟩,⟨Z776,Z1799,Z2753,Z3947⟩,⟨(R Z1015 u28 28),(R u101 Z1995 101),(R u58 (R u57 Z2953 57) 58),Z4020⟩⟩,⟨⟨⟨Z190,Z4109,Z190,Z190⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u110 Z2368 110),Z3524⟩,⟨(R u76 Z543 76),(R Z1601 u127 127),Z2645,Z3826⟩,⟨(R u76 Z810 76),(R Z1842 u44 44),Z2806,Z3965⟩,⟨(R u85 Z1073 85),Z2028,Z3158,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4058,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),Z2061,Z3309⟩,⟨⟨Z406,Z4133,Z406,Z406⟩,(R u92 (R u76 Z1437 76) 92),(R u63 Z2399 63),Z3619⟩,⟨(R u92 (R u76 Z608 76) 92),(R u101 (R u65 Z1704 65) 101),Z2667,Z3882⟩,⟨Z920,(R u101 Z1898 101),Z2887,Z3987⟩⟩,⟨⟨⟨Z87,Z4076,Z87,Z87⟩,Z1200,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3331⟩,⟨⟨Z477,Z4154,Z477,Z477⟩,Z1513,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3708⟩,⟨Z674,Z1760,Z2689,Z3909⟩,⟨Z969,(R u37 Z1959 37),(R u121 Z2940 121),Z4004⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,(R u121 Z1268 121),(R u101 Z2313 101),Z3491⟩,⟨Z505,Z1559,(R (R Z2615 u49 49) u59 59),Z3764⟩,⟨Z785,Z1809,Z2768,Z3951⟩,⟨Z1022,(R u101 Z1999 101),(R u121 Z3027 121),Z4024⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4114,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1372 92),(R u110 Z2372 110),Z3568⟩,⟨(R u76 Z547 76),(R (R Z1628 u28 28) u64 64),Z2651,Z3830⟩,⟨(R u76 Z816 76),Z1848,(R u63 Z2815 63),Z3969⟩,⟨(R u21 Z1085 21),Z2042,(R u110 Z3200 110),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4046,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1108 85),Z2047,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z343,Z4119,Z343,Z343⟩,(R u92 (R u76 Z1426 76) 92),(R u110 Z2379 110),Z3577⟩,⟨Z555,(R u92 Z1633 92),Z2656,Z3860⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1869 u108 108),Z2839,Z3974⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4063,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R Z3315 u127 127)⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1470 u25 25) u61 61),Z2415,Z3653⟩,⟨(R Z642 u5 5),Z1728,Z2677,Z3896⟩,⟨Z928,(R u101 Z1932 101),Z2906,Z3993⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1218,(R Z2217 u108 108),Z3341⟩,⟨⟨(R u76 Z489 76),Z4159,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1532,Z2560,Z3724⟩,⟨(R u110 Z715 110),Z1773,Z2698,Z3940⟩,⟨Z985,(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122),Z4011⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4099,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1288,(R u110 Z2358 110),Z3512⟩,⟨Z531,(R u63 Z1571 63),Z2630,Z3792⟩,⟨Z793,Z1815,Z2792,Z3957⟩,⟨(R u85 Z1061 85),Z2017,Z3052,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4051,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),Z2052,Z3302⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R u92 (R u76 Z1430 76) 92),Z2387,Z3602⟩,⟨Z564,(R u92 Z1650 92),Z2660,Z3864⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R Z2856 u127 127),Z3979⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u110 Z2150 110),Z3321⟩,⟨⟨(R u65 Z449 65),Z4144,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1493 85),(R Z2429 u127 127),Z3663⟩,⟨Z656,Z1752,Z2682,Z3901⟩,⟨Z936,(R u110 (R u101 Z1936 101) 110),Z2910,Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,(R Z2221 u108 108),Z3424⟩,⟨(R u76 Z496 76),Z1544,(R Z2589 u122 122),Z3756⟩,⟨Z772,Z1796,(R u101 (R u85 Z2742 85) 101),Z3944⟩,⟨(R Z1011 u28 28),(R u101 Z1986 101),(R u58 (R u57 Z2950 57) 58),Z4017⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4105,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1341,(R u110 Z2365 110),Z3519⟩,⟨(R u76 Z539 76),Z1587,Z2642,Z3821⟩,⟨Z805,Z1824,Z2798,Z3962⟩,⟨(R u85 Z1066 85),Z2023,(R (R Z3099 u108 108) u122 122),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),Z2056,Z3306⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,(R u92 (R u76 Z1434 76) 92),(R u63 Z2392 63),Z3616⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 (R u65 Z1692 65) 101),Z2664,Z3875⟩,⟨Z898,(R u101 Z1894 101),(R Z2881 u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,Z2188,Z3326⟩,⟨⟨Z465,Z4150,Z465,Z465⟩,Z1504,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3670⟩,⟨(R Z668 u69 69),Z1756,Z2686,Z3905⟩,⟨Z954,(R u110 (R u101 Z1940 101) 110),(R u121 Z2937 121),Z4001⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,Z1230,(R u110 (R u101 Z2304 101) 110),Z3446⟩,⟨(R u76 Z500 76),Z1554,Z2594,Z3761⟩,⟨Z777,Z1800,Z2764,Z3948⟩,⟨(R u92 Z1017 92),(R u101 Z1996 101),(R u58 (R u57 Z2954 57) 58),Z4021⟩⟩,⟨⟨⟨Z284,Z4110,Z284,Z284⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u110 Z2369 110),Z3525⟩,⟨(R u76 Z544 76),Z1606,Z2646,Z3827⟩,⟨Z812,(R Z1843 u44 44),(R u63 Z2811 63),Z3966⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2029,(R (R (R Z3182 u46 46) u61 61) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4059,Z35,Z35⟩,(R u85 Z1157 85),(R u121 Z2093 121),Z3310⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 (R u76 Z1439 76) 92),(R u63 Z2401 63),Z3620⟩,⟨(R (R u76 Z613 76) u108 108),Z1712,Z2668,Z3883⟩,⟨Z922,(R u101 Z1901 101),Z2893,Z3988⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4077,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1201,(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨(R Z480 u12 12),Z4155,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1514,(R Z2486 u108 108),Z3716⟩,⟨Z683,Z1761,Z2690,Z3913⟩,⟨Z972,(R u37 Z1960 37),(R u121 Z2941 121),Z4006⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4095,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u121 Z1271 121),(R u101 Z2316 101),Z3495⟩,⟨Z512,(R u63 Z1560 63),(R (R Z2616 u49 49) u59 59),Z3784⟩,⟨Z786,Z1810,Z2769,Z3952⟩,⟨(R u92 Z1026 92),(R u101 Z2000 101),(R u121 Z3028 121),Z4025⟩⟩,⟨⟨⟨Z331,Z4115,Z331,Z331⟩,(R u92 Z1375 92),(R u110 Z2373 110),Z3570⟩,⟨(R u76 Z548 76),(R (R Z1629 u28 28) u64 64),Z2652,Z3831⟩,⟨(R u76 Z820 76),Z1850,(R u63 Z2823 63),Z3970⟩,⟨(R u85 Z1103 85),Z2043,(R u110 Z3204 110),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4047,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),Z2048,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z344,Z4120,Z344,Z344⟩,(R u92 Z1427 92),Z2382,Z3578⟩,⟨Z556,(R u92 Z1637 92),Z2657,Z3861⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1870 u108 108),Z2842,Z3976⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4065,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1169 85),Z2117,Z3317⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1481 85),Z2417,Z3654⟩,⟨Z645,Z1749,Z2678,Z3897⟩,⟨Z929,(R u110 (R u101 Z1933 101) 110),Z2907,Z3994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,(R Z2218 u108 108),Z3351⟩,⟨⟨Z491,Z4162,Z491,Z491⟩,Z1533,Z2583,Z3733⟩,⟨Z718,Z1774,(R u37 (R u21 Z2710 21) 37),Z3941⟩,⟨Z989,(R u37 Z1972 37),(R u58 (R u57 Z2947 57) 58),Z4012⟩⟩,⟨⟨⟨Z180,Z4100,Z180,Z180⟩,(R (R Z1309 u25 25) u28 28),(R u110 Z2359 110),Z3514⟩,⟨Z532,(R u63 Z1572 63),Z2636,Z3793⟩,⟨Z797,Z1817,Z2794,Z3958⟩,⟨(R u85 Z1062 85),Z2019,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,Z2053,Z3303⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,(R u92 Z1431 92),(R u63 Z2388 63),Z3613⟩,⟨(R u76 Z593 76),Z1659,Z2661,Z3866⟩,⟨Z883,(R u101 Z1890 101),(R Z2858 u127 127),Z3981⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4069,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1187,(R u110 Z2161 110),Z3322⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1500,(R Z2432 u127 127),Z3665⟩,⟨Z657,Z1753,Z2683,Z3902⟩,⟨Z941,(R u101 Z1937 101),Z2911,Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4087,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,Z2222,Z3425⟩,⟨(R u76 Z497 76),Z1545,(R Z2591 u122 122),Z3758⟩,⟨Z773,Z1797,(R u101 (R u85 Z2745 85) 101),Z3945⟩,⟨(R Z1013 u28 28),(R u101 Z1987 101),(R u58 (R u57 Z2951 57) 58),Z4018⟩⟩,⟨⟨⟨Z186,Z4106,Z186,Z186⟩,Z1358,(R u110 Z2366 110),Z3521⟩,⟨(R u76 Z541 76),Z1591,Z2643,Z3823⟩,⟨(R u76 Z808 76),Z1825,Z2803,Z3963⟩,⟨(R u85 Z1068 85),Z2025,(R u121 Z3137 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),Z2057,Z3307⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,(R u92 Z1435 92),(R u63 Z2394 63),Z3617⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 (R u65 Z1698 65) 101),Z2665,Z3880⟩,⟨Z906,(R u101 Z1895 101),(R Z2884 u64 64),Z3985⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1195,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3327⟩,⟨⟨Z466,Z4151,Z466,Z466⟩,Z1511,(R (R Z2459 u46 46) u64 64),Z3672⟩,⟨(R Z669 u69 69),Z1757,Z2687,Z3907⟩,⟨Z956,(R u101 Z1941 101),(R u121 Z2938 121),Z4002⟩⟩,⟨⟨⟨Z151,Z4091,Z151,Z151⟩,Z1232,(R u110 (R u101 Z2310 101) 110),Z3471⟩,⟨(R u76 Z501 76),(R u63 Z1557 63),Z2600,Z3762⟩,⟨Z780,Z1801,Z2765,Z3949⟩,⟨(R u92 Z1020 92),(R u101 Z1997 101),(R u58 (R u57 Z2955 57) 58),Z4022⟩⟩,⟨⟨⟨Z287,Z4111,Z287,Z287⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u110 Z2370 110),Z3563⟩,⟨(R u76 Z545 76),Z1614,Z2647,Z3828⟩,⟨Z813,(R Z1844 u44 44),Z2813,Z3967⟩,⟨(R u21 Z1078 21),Z2030,(R u110 Z3187 110),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R u121 Z2096 121),(R Z3312 u127 127)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4135,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u92 (R u76 Z1440 76) 92),Z2409,Z3642⟩,⟨Z618,Z1723,Z2674,Z3884⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2900,Z3989⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4079,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1202,(R (R Z2196 u41 41) u59 59),Z3335⟩,⟨⟨(R Z481 u12 12),Z4156,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1516,(R u121 Z2516 121),Z3719⟩,⟨Z688,Z1763,Z2693,Z3914⟩,⟨Z981,(R u37 Z1961 37),(R u121 Z2942 121),Z4008⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4096,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3506⟩,⟨Z524,(R u63 Z1562 63),(R (R Z2618 u49 49) u59 59),Z3787⟩,⟨Z787,Z1811,Z2775,Z3953⟩,⟨(R u92 Z1033 92),Z2009,(R u121 Z3039 121),Z4026⟩⟩,⟨⟨⟨Z333,Z4116,Z333,Z333⟩,Z1393,(R u110 Z2374 110),Z3572⟩,⟨Z550,(R Z1630 u64 64),Z2653,Z3832⟩,⟨(R u76 Z821 76),(R Z1865 u108 108),(R u63 Z2824 63),Z3971⟩,⟨(R u85 Z1105 85),Z2044,(R Z3206 u122 122),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4048,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),Z2049,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z346,Z4121,Z346,Z346⟩,(R u92 (R u76 Z1428 76) 92),Z2383,Z3579⟩,⟨Z557,(R u92 Z1639 92),Z2658,Z3862⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),Z2851,Z3977⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),(R (R (R Z2139 u41 41) u44 44) u46 46),Z3318⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1487 85),Z2421,Z3656⟩,⟨Z647,Z1750,Z2679,Z3899⟩,⟨Z930,(R u101 Z1934 101),Z2908,Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1223,(R Z2219 u108 108),Z3408⟩,⟨⟨Z492,Z4163,Z492,Z492⟩,Z1539,Z2586,Z3735⟩,⟨Z724,Z1787,(R u37 (R u21 Z2716 21) 37),Z3942⟩,⟨Z996,Z1983,(R u58 (R u57 Z2948 57) 58),Z4013⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4103,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u92 Z1328 92),(R u110 Z2361 110),Z3515⟩,⟨(R Z533 u12 12),(R u63 Z1573 63),Z2639,Z3810⟩,⟨(R Z799 u12 12),Z1818,Z2796,Z3959⟩,⟨(R u85 Z1064 85),Z2020,(R u92 Z3085 92),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2054,Z3304⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,(R u92 (R u76 Z1432 76) 92),Z2389,Z3614⟩,⟨(R u92 (R u76 Z594 76) 92),(R u37 (R u1 Z1666 1) 37),Z2662,Z3868⟩,⟨Z894,(R u101 Z1891 101),Z2859,Z3982⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1189,(R (R Z2167 u108 108) u122 122),Z3323⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,Z1501,Z2435,Z3666⟩,⟨Z660,Z1754,Z2684,Z3903⟩,⟨Z944,(R u101 Z1938 101),(R u121 Z2935 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1228,Z2276,Z3427⟩,⟨(R u76 Z498 76),Z1550,(R Z2592 u122 122),Z3759⟩,⟨Z775,Z1798,(R u101 (R u85 Z2746 85) 101),Z3946⟩,⟨(R Z1014 u28 28),(R u101 Z1988 101),(R u58 (R u57 Z2952 57) 58),Z4019⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4107,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1362 u25 25) u28 28),(R u110 Z2367 110),Z3522⟩,⟨(R u76 Z542 76),Z1596,Z2644,Z3825⟩,⟨(R u76 Z809 76),(R Z1839 u44 44),Z2804,Z3964⟩,⟨(R u85 Z1069 85),Z2026,(R u121 Z3138 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),Z2058,Z3308⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,(R u92 (R u76 Z1436 76) 92),(R u63 Z2398 63),Z3618⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 (R u65 Z1703 65) 101),Z2666,Z3881⟩,⟨Z908,(R u101 Z1896 101),(R Z2885 u64 64),Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4075,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1199,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3328⟩,⟨⟨Z476,Z4152,Z476,Z476⟩,Z1512,(R (R Z2460 u44 44) u64 64),Z3680⟩,⟨Z671,Z1758,Z2688,Z3908⟩,⟨Z962,Z1958,(R u121 Z2939 121),Z4003⟩⟩,⟨⟨⟨Z157,Z4092,Z157,Z157⟩,(R u121 Z1265 121),(R u110 (R u101 Z2311 101) 110),Z3488⟩,⟨Z503,Z1558,Z2613,Z3763⟩,⟨Z781,Z1808,Z2766,Z3950⟩,⟨Z1021,(R u101 Z1998 101),(R u58 (R u57 Z2956 57) 58),Z4023⟩⟩,⟨⟨⟨Z288,Z4112,Z288,Z288⟩,(R (R Z1366 u28 28) u59 59),(R u110 Z2371 110),Z3564⟩,⟨(R u76 Z546 76),(R Z1627 u28 28),Z2649,Z3829⟩,⟨(R u76 Z814 76),Z1845,(R u63 Z2814 63),Z3968⟩,⟨(R u21 Z1081 21),Z2031,(R u110 Z3198 110),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4061,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),(R u121 Z2100 121),(R Z3313 u127 127)⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1442 92),Z2412,Z3645⟩,⟨Z621,Z1726,Z2675,Z3885⟩,⟨Z925,(R u37 Z1908 37),Z2902,Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1216,Z2213,Z3337⟩,⟨⟨(R u76 Z486 76),Z4157,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1525,Z2537,Z3721⟩,⟨(R u110 Z707 110),Z1765,Z2695,Z3915⟩,⟨Z983,(R u37 Z1969 37),(R u121 Z2943 121),Z4009⟩⟩,⟨⟨⟨Z174,Z4097,Z174,Z174⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3508⟩,⟨Z528,(R u63 Z1563 63),(R Z2619 u59 59),Z3789⟩,⟨Z791,Z1813,Z2790,Z3954⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R u121 Z3040 121),Z4027⟩⟩,⟨⟨⟨Z334,Z4117,Z334,Z334⟩,(R u92 Z1421 92),(R u110 Z2375 110),Z3574⟩,⟨Z551,(R (R Z1631 u28 28) u64 64),Z2654,Z3854⟩,⟨Z827,(R Z1866 u108 108),Z2829,Z3972⟩,⟨(R u85 Z1106 85),Z2045,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
