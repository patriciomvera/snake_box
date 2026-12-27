import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 335897) (lf 8389500973) (lf 126458065109076)) (node (lf 46732801122323) (lf 125358017388676) (lf 14020088509751603462204) (lf 46732801122323)) (node (lf 8191075032088930599054) (lf 120960574963860) (lf 3424597) (lf 8191075032088930599054)) (node (lf 12483674284) (lf 6376087583) (lf 123154966773776) (lf 12483674284))) (node (node (lf 2617368583) (lf 106115557187765) (lf 1657385142991847472) (lf 2617368583)) (node (lf 99516071190661) (lf 5436448837) (lf 141303956119745) (lf 99516071190661)) (node (lf 106113677910169) (lf 1108007568553853078) (lf 3375461) (lf 106113677910169)) (node (lf 12819243183) (lf 12986944728738332016672) (lf 105563585773596) (lf 12819243183))) (node (node (lf 92919001325701) (lf 532543) (lf 1859795) (lf 92919001325701)) (node (lf 118207768879239) (lf 6375989319) (lf 3522845) (lf 118207768879239)) (node (lf 125905692598437) (lf 53332555817045) (lf 3359091) (lf 125905692598437)) (node (lf 106114751766697) (lf 130307766132901) (lf 126454441230366) (lf 106114751766697))) (node (node (lf 113811198697607) (lf 141300197728433) (lf 140754200477928) (lf 113811198697607)) (node (lf 981871590655615122) (lf 6107603027) (lf 3227973) (lf 981871590655615122)) (node (lf 26940786663461) (lf 123709890928797) (lf 3473789) (lf 26940786663461)) (node (lf 103366241173668) (lf 57731273498665) (lf 117660629778496) (lf 103366241173668)))) (node (node (node (lf 9798992004) (lf 94905178124558541550665754) (lf 138554371571884) (lf 125358687682646)) (node (lf 46732801187861) (lf 1468220762757849094) (lf 1153060609606910140) (lf 46732801187861)) (node (lf 18144022470681) (lf 1761367) (lf 3473751) (lf 18144022470681)) (node (lf 7315365933) (lf 123710025195735) (lf 98966247473176) (lf 7315365933))) (node (node (lf 10134560903) (lf 106115557138605) (lf 1007715) (lf 10134560903)) (node (lf 117110136348821) (lf 14832771277) (lf 3187075) (lf 117110136348821)) (node (lf 88521223381137) (lf 66526963769431) (lf 3539301) (lf 88521223381137)) (node (lf 16040452263) (lf 1153045214564843680) (lf 123155772080156) (lf 16040452263))) (node (node (lf 42333143965709) (lf 516143) (lf 8121131109) (lf 42333143965709)) (node (lf 2214797333) (lf 14966989007) (lf 3326257) (lf 2214797333)) (node (lf 125906229502117) (lf 51133398294557) (lf 3375481) (lf 125906229502117)) (node (lf 1466419) (lf 1044961022799544484) (lf 1376296) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 1153027620231151792) (lf 2056315) (lf 7674638256168252850312)) (node (lf 51131384569883) (lf 14430150867) (lf 3227975) (lf 51131384569883)) (node (lf 128104984289445) (lf 139103053717661) (lf 3383707) (lf 128104984289445)) (node (lf 516119) (lf 8121032745) (lf 136352327729216) (lf 516119)))) (node (node (node (lf 11074084997) (lf 1548349) (lf 909391) (lf 136354475212896)) (node (lf 99516071190675) (lf 117661570228358) (lf 210014909087838) (lf 99516071190675)) (node (lf 53328528777241) (lf 12617996333166656897094) (lf 3318163) (lf 53328528777241)) (node (lf 11611185293) (lf 1008928926708908190) (lf 117657945423896) (lf 11611185293))) (node (node (lf 13355835527) (lf 139101174472877) (lf 811059) (lf 13355835527)) (node (lf 5838675991) (lf 15906480325) (lf 3350935) (lf 5838675991)) (node (lf 106113677861009) (lf 1794139) (lf 3457383) (lf 106113677861009)) (node (lf 1450033) (lf 15504023779) (lf 138548935098396) (lf 1450033))) (node (node (lf 918828892453707908) (lf 105015844126878) (lf 8389566517) (lf 918828892453707908)) (node (lf 87971199107208) (lf 6510223439) (lf 3522871) (lf 87971199107208)) (node (lf 1368103) (lf 68725987057741) (lf 3473785) (lf 1368103)) (node (lf 12550840499) (lf 13208364209916567371814) (lf 116560312827956) (lf 12550840499))) (node (node (lf 10134659219) (lf 1153027620096835744) (lf 1007707) (lf 10134659219)) (node (lf 85837127663781805736280076) (lf 14430134419) (lf 3195211) (lf 85837127663781805736280076)) (node (lf 1044931881915957412) (lf 6510338139) (lf 3506559) (lf 1044931881915957412)) (node (lf 1396149972701069334) (lf 136904835899561) (lf 1835104) (lf 1396149972701069334)))) (node (node (node (lf 11074183301) (lf 68723839311901) (lf 16040902862) (lf 138553766936676)) (node (lf 117110136283283) (lf 1794253) (lf 1720442135247568958) (lf 117110136283283)) (node (lf 53330676293649) (lf 1108007568553951430) (lf 3473761) (lf 53330676293649)) (node (lf 8707709976289488437388) (lf 53332287299617) (lf 136349643374616) (lf 8707709976289488437388))) (node (node (lf 7305658333200028598407) (lf 139100905971869) (lf 2023635) (lf 7305658333200028598407)) (node (lf 87421443301523) (lf 15906480269) (lf 3326223) (lf 87421443301523)) (node (lf 1351717) (lf 14832853147) (lf 3375473) (lf 1351717)) (node (lf 91880723694654925561987088) (lf 107598678076773038304280612) (lf 116558836432926) (lf 91880723694654925561987088))) (node (node (lf 96216999387271) (lf 11806208975238779502624) (lf 16712130775) (lf 96216999387271)) (node (lf 32437673631771) (lf 123159329751244) (lf 3375425) (lf 32437673631771)) (node (lf 96218610196615) (lf 68725718491165) (lf 3375485) (lf 96218610196615)) (node (lf 4094074901) (lf 9076843046387410583718) (lf 136351522422836) (lf 4094074901))) (node (node (lf 7748434236364146507923) (lf 1459221259950268420) (lf 2072701) (lf 7748434236364146507923)) (node (lf 86441664369572614550798358) (lf 102762974726248130400632852) (lf 3342667) (lf 86441664369572614550798358)) (node (lf 163831125229612) (lf 6510338127) (lf 86871082516496) (lf 163831125229612)) (node (lf 991285) (lf 8389501029) (lf 2064508) (lf 991285))))) (node (node (node (node (lf 1106053) (lf 991273) (lf 68726792429645) (lf 136353669906516)) (node (lf 46731190542357) (lf 1630279) (lf 141304224522429) (lf 46731190542357)) (node (lf 8191210140627843104910) (lf 117112082825364) (lf 3359063) (lf 8191210140627843104910)) (node (lf 3288703013) (lf 6376054863) (lf 136349106503696) (lf 3288703013))) (node (node (lf 4764917767) (lf 139101174472891) (lf 1657384043480219696) (lf 4764917767)) (node (lf 117108257235077) (lf 7315497029) (lf 141304157634784) (lf 117108257235077)) (node (lf 123705863954585) (lf 53332287348821) (lf 3391845) (lf 123705863954585)) (node (lf 11879702671) (lf 12986944727638820388896) (lf 1277980) (lf 11879702671))) (node (node (lf 92919001391241) (lf 4362592303) (lf 1859763) (lf 92919001391241)) (node (lf 963857191810515078) (lf 7449731143) (lf 3522847) (lf 963857191810515078)) (node (lf 99517145063557) (lf 68725987057755) (lf 3391859) (lf 99517145063557)) (node (lf 106114751766673) (lf 128108474179749) (lf 136350046027806) (lf 106114751766673))) (node (node (lf 927828394321764486) (lf 141300197728417) (lf 17181909238) (lf 927828394321764486)) (node (lf 981886983952629915) (lf 5704933395) (lf 3342661) (lf 981886983952629915)) (node (lf 92919941079177) (lf 139103322218701) (lf 3506557) (lf 92919941079177)) (node (lf 103366241173652) (lf 8121032807) (lf 123158187999296) (lf 103366241173652)))) (node (node (node (lf 4630683653) (lf 12685107355) (lf 1957999) (lf 138552827412566)) (node (lf 46732801122309) (lf 1468229558850871302) (lf 1153060609606779068) (lf 46732801122309)) (node (lf 35736342749213) (lf 52232775721031) (lf 3490135) (lf 35736342749213)) (node (lf 11879686309) (lf 123710025195679) (lf 105563317338136) (lf 11879686309))) (node (node (lf 11208302727) (lf 106115557138589) (lf 1007699) (lf 11208302727)) (node (lf 117110136283269) (lf 15906513101) (lf 3227907) (lf 117110136283269)) (node (lf 106113677893785) (lf 53332287348761) (lf 3359079) (lf 106113677893785)) (node (lf 12819226767) (lf 1153045214430625952) (lf 125354795368476) (lf 12819226767))) (node (node (lf 95118293082253) (lf 516127) (lf 8121131093) (lf 95118293082253)) (node (lf 720660063086346376) (lf 14966972615) (lf 3375413) (lf 720660063086346376)) (node (lf 125906229436549) (lf 68725718605853) (lf 3408249) (lf 125906229436549)) (node (lf 434227) (lf 1062975421309026468) (lf 123156577386536) (lf 434227))) (node (node (lf 1204243) (lf 1153027620231151776) (lf 1024123) (lf 1204243)) (node (lf 33537319477269) (lf 14698586323) (lf 3293511) (lf 33537319477269)) (node (lf 128104447385737) (lf 9298167940976811278492) (lf 3408255) (lf 128104447385737)) (node (lf 4228276263) (lf 136904835916005) (lf 138551351017536) (lf 4228276263)))) (node (node (node (lf 13221568645) (lf 68723839311931) (lf 909359) (lf 138553498501216)) (node (lf 117108257235091) (lf 126457663250566) (lf 210014909087806) (lf 117108257235091)) (node (lf 35736342732817) (lf 12617996333166656897046) (lf 3375457) (lf 35736342732817)) (node (lf 15906218149) (lf 1004422578034032798) (lf 123155503644696) (lf 15906218149))) (node (node (lf 11208417415) (lf 139101174472861) (lf 13651140117477859147826) (lf 11208417415)) (node (lf 5838659603) (lf 13758931085) (lf 3416479) (lf 5838659603)) (node (lf 123705863905425) (lf 6107586587) (lf 3506535) (lf 123705863905425)) (node (lf 4362477615) (lf 1876069) (lf 98966650126366) (lf 4362477615))) (node (node (lf 43432789811215) (lf 1581121) (lf 7852564565) (lf 43432789811215)) (node (lf 87971199090824) (lf 6510223437) (lf 3359035) (lf 87971199090824)) (node (lf 6912548903) (lf 68725987057693) (lf 3506553) (lf 6912548903)) (node (lf 12148170899) (lf 128108608413863) (lf 123157382692916) (lf 12148170899))) (node (node (lf 10403111059) (lf 1613893) (lf 1007675) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 1744981) (lf 3244363) (lf 6936696433977169445004)) (node (lf 1044928033423917192) (lf 53332690001999) (lf 3539327) (lf 1044928033423917192)) (node (lf 532533) (lf 136355080093924) (lf 1867876) (lf 532533)))) (node (node (node (lf 13221666949) (lf 68723570810909) (lf 7449976913) (lf 138555109113976)) (node (lf 86321931657349) (lf 1794255) (lf 141304224751841) (lf 86321931657349)) (node (lf 88521357631641) (lf 999917328870719638) (lf 3490145) (lf 88521357631641)) (node (lf 1433647) (lf 12986944728738600517712) (lf 138548666662936) (lf 1433647))) (node (node (lf 84122371432583) (lf 1564735) (lf 2023603) (lf 84122371432583)) (node (lf 118207768879251) (lf 1695823) (lf 3522835) (lf 118207768879251)) (node (lf 55528894341157) (lf 14967070875) (lf 3408241) (lf 55528894341157)) (node (lf 106114751783081) (lf 107598678058756990325784612) (lf 117658348077086) (lf 106114751783081))) (node (node (lf 96217938927759) (lf 106115691421857) (lf 16577781975) (lf 96217938927759)) (node (lf 50029859676187) (lf 114912791199888) (lf 3522881) (lf 50029859676187)) (node (lf 127005338443943) (lf 139103322218715) (lf 3391869) (lf 127005338443943)) (node (lf 93091568025196665124454420) (lf 9076870067985174806694) (lf 138550545711156) (lf 93091568025196665124454420))) (node (node (lf 1220629) (lf 125908377247941) (lf 14020088513050675347548) (lf 1220629)) (node (lf 86441664369572614550798350) (lf 102762974726246480931749908) (lf 3178833) (lf 86441664369572614550798350)) (node (lf 1433773) (lf 53332689936415) (lf 1179664) (lf 1433773)) (node (lf 532521) (lf 7315693645) (lf 117661971955796) (lf 532521))))) (node (node (node (node (lf 1204357) (lf 991257) (lf 139104127590573) (lf 138552693194836)) (node (lf 46730922074117) (lf 56630687948871) (lf 139104127525053) (lf 46730922074117)) (node (lf 8191210140627843072142) (lf 990909030104334484) (lf 3408215) (lf 8191210140627843072142)) (node (lf 4094042157) (lf 6376054815) (lf 85772107743256) (lf 4094042157))) (node (node (lf 4765048839) (lf 103916399665309) (lf 1007733) (lf 4765048839)) (node (lf 117110136316053) (lf 7315628109) (lf 141304157438144) (lf 117110136316053)) (node (lf 106113677910161) (lf 66526426882133) (lf 3424613) (lf 106113677910161)) (node (lf 16040468655) (lf 1153045214564942032) (lf 116558702215196) (lf 16040468655))) (node (node (lf 756683911430455428) (lf 4362592287) (lf 1728691) (lf 756683911430455428)) (node (lf 1253401) (lf 7449731087) (lf 3162411) (lf 1253401)) (node (lf 125906229469349) (lf 53332555816989) (lf 3424627) (lf 125906229469349)) (node (lf 106114751733905) (lf 1062977070778040516) (lf 138549069316126) (lf 106114751733905))) (node (node (lf 1187857) (lf 141300197630113) (lf 16712122600) (lf 1187857)) (node (lf 981886983818403986) (lf 6107619411) (lf 3162439) (lf 981886983818403986)) (node (lf 128104447402149) (lf 139103322218653) (lf 3539325) (lf 128104447402149)) (node (lf 99517749035156) (lf 7047274537) (lf 125357211287616) (lf 99517749035156)))) (node (node (node (lf 4630814725) (lf 12819325083) (lf 909415) (lf 125359358771296)) (node (lf 83417800140907063963435012) (lf 118211393151111) (lf 1139548160517701820) (lf 83417800140907063963435012)) (node (lf 53328528793629) (lf 48934106488855) (lf 3539287) (lf 53328528793629)) (node (lf 15906250925) (lf 123710025162959) (lf 1245208) (lf 15906250925))) (node (node (lf 13355786375) (lf 139101174472885) (lf 1007667) (lf 13355786375)) (node (lf 6641530511650192507012) (lf 14027432077) (lf 3293443) (lf 6641530511650192507012)) (node (lf 123705863938201) (lf 66526963769429) (lf 3408231) (lf 123705863938201)) (node (lf 16040583343) (lf 6913040483) (lf 126454307012636) (lf 16040583343))) (node (node (lf 112710479126669) (lf 106115691405471) (lf 8389566565) (lf 112710479126669)) (node (lf 87971199107220) (lf 16040714439) (lf 3522869) (lf 87971199107220)) (node (lf 1026915284316102788) (lf 68725987057749) (lf 3424633) (lf 1026915284316102788)) (node (lf 3557187603) (lf 61029808365639) (lf 105565196386356) (lf 3557187603))) (node (node (lf 1543675923) (lf 9445602264933595480224) (lf 8389615707) (lf 1543675923)) (node (lf 51131384602653) (lf 14295916691) (lf 3342663) (lf 51131384602653)) (node (lf 128104984289417) (lf 1826911) (lf 3441023) (lf 128104984289417)) (node (lf 4228276247) (lf 128108608659625) (lf 1736788) (lf 4228276247)))) (node (node (node (lf 11074117765) (lf 68723570860061) (lf 7449927759) (lf 126459138850916)) (node (lf 99516339626131) (lf 181425459019852) (lf 210014908956734) (lf 99516339626131)) (node (lf 53328528777233) (lf 12617996333166656798742) (lf 3408225) (lf 53328528777233)) (node (lf 12684992653) (lf 1843297) (lf 125354526933016) (lf 12684992653))) (node (node (lf 13355901063) (lf 103915996946589) (lf 2056439) (lf 13355901063)) (node (lf 5838725143) (lf 15906611405) (lf 3547567) (lf 5838725143)) (node (lf 123708011454617) (lf 104576584825608357357961242) (lf 3539303) (lf 123708011454617)) (node (lf 4362477613) (lf 59930162520133) (lf 105563719991326) (lf 4362477613))) (node (node (lf 9961593105863934074886) (lf 35738356260913) (lf 7852433461) (lf 9961593105863934074886)) (node (lf 1269787) (lf 6510223377) (lf 3178813) (lf 1269787)) (node (lf 6912598055) (lf 68725718556749) (lf 3187075) (lf 6912598055)) (node (lf 1482805) (lf 9076870068535266394310) (lf 125356405981236) (lf 1482805))) (node (node (lf 12013723795) (lf 55531042086981) (lf 16980599003) (lf 12013723795)) (node (lf 8117414157133615939732) (lf 102762974726248130400632900) (lf 3260747) (lf 8117414157133615939732)) (node (lf 1044931881915957384) (lf 6510338135) (lf 83572547584016) (lf 1044931881915957384)) (node (lf 434217) (lf 128108541542568) (lf 1884262) (lf 434217)))) (node (node (node (lf 13221798021) (lf 68723570745373) (lf 1657385143260479568) (lf 13221798021)) (node (lf 99516339658901) (lf 14631420108) (lf 141304224751809) (lf 99516339658901)) (node (lf 106113677910173) (lf 1108007568553951382) (lf 3514795) (lf 106113677910173)) (node (lf 7449600047) (lf 12986944728738600517664) (lf 86871887822876) (lf 7449600047))) (node (node (lf 92919001325703) (lf 4362592315) (lf 2056403) (lf 92919001325703)) (node (lf 87421443301511) (lf 5436465223) (lf 3178773) (lf 87421443301511)) (node (lf 55528894275589) (lf 14698569883) (lf 3457393) (lf 55528894275589)) (node (lf 97318524493969) (lf 107598678076773038304034852) (lf 123155906297886) (lf 97318524493969))) (node (node (lf 96217938911367) (lf 141300197744801) (lf 2039929) (lf 96217938911367)) (node (lf 10404369013426501148690) (lf 1728595) (lf 3547567) (lf 10404369013426501148690)) (node (lf 127004935774343) (lf 139103053766869) (lf 3416479) (lf 127004935774343)) (node (lf 103915996995749) (lf 1908841) (lf 1572928) (lf 103915996995749))) (node (node (lf 29139004465171) (lf 125908377182341) (lf 14020088513050675347516) (lf 29139004465171)) (node (lf 86441664369572614550765582) (lf 102762974726248130400518164) (lf 3375445) (lf 86441664369572614550765582)) (node (lf 1532077) (lf 6510338079) (lf 116557896908816) (lf 1532077)) (node (lf 532505) (lf 7315693613) (lf 123159530176596) (lf 532505))))) (node (node (node (node (lf 1204359) (lf 4228358203) (lf 130307430383788) (lf 123159664394326)) (node (lf 46731190509573) (lf 56630687883271) (lf 1153060609606910172) (lf 46731190509573)) (node (lf 1318945) (lf 120960574849172) (lf 3424599) (lf 1318945)) (node (lf 4094009381) (lf 6375989279) (lf 86871619387416) (lf 4094009381))) (node (node (lf 9597689991) (lf 139100906021045) (lf 958547) (lf 9597689991)) (node (lf 99516339626117) (lf 14027432133) (lf 3162371) (lf 99516339626117)) (node (lf 123708011454623) (lf 48934106603545) (lf 3457381) (lf 123708011454623)) (node (lf 12819226791) (lf 1153045214564941984) (lf 117658213859356) (lf 12819226791))) (node (node (lf 24740957921293) (lf 516155) (lf 8389599349) (lf 24740957921293)) (node (lf 18143619768341) (lf 14027448519) (lf 3309867) (lf 18143619768341)) (node (lf 99517413499013) (lf 68725718605909) (lf 3252619) (lf 99517413499013)) (node (lf 797232803100295312) (lf 1062977070778040484) (lf 98967321215016) (lf 797232803100295312))) (node (node (lf 6493974569610265067656) (lf 869299194305052832) (lf 17181909224) (lf 6493974569610265067656)) (node (lf 981886983952621714) (lf 5839151123) (lf 3211591) (lf 981886983952621714)) (node (lf 97318121808009) (lf 139103053717709) (lf 3359103) (lf 97318121808009)) (node (lf 103366241058964) (lf 8121032805) (lf 126456722931776) (lf 103366241058964)))) (node (node (node (lf 10000343173) (lf 9224227824150620029082) (lf 7449927759) (lf 126458870415456)) (node (lf 86321931657363) (lf 127008023044231) (lf 1153060608667254972) (lf 86321931657363)) (node (lf 53328528793617) (lf 52232641470535) (lf 3391835) (lf 53328528793617)) (node (lf 12684992677) (lf 123710025162911) (lf 116558433779736) (lf 12684992677))) (node (node (lf 10134610055) (lf 106115557073053) (lf 811091) (lf 10134610055)) (node (lf 1237015) (lf 14832738501) (lf 3326211) (lf 1237015)) (node (lf 123708011454621) (lf 53332287332377) (lf 3424615) (lf 123708011454621)) (node (lf 8781505959783715618958) (lf 194620404039779) (lf 136349911810076) (lf 8781505959783715618958))) (node (node (lf 918828891648401540) (lf 106115691307167) (lf 8389566549) (lf 918828891648401540)) (node (lf 84122707067016) (lf 1712209) (lf 3473719) (lf 84122707067016)) (node (lf 1026919682631049348) (lf 53332555767837) (lf 3449251) (lf 1026919682631049348)) (node (lf 483379) (lf 13208364209916567371846) (lf 1474612) (lf 483379))) (node (node (lf 82814444134824463330082835) (lf 1153027620231053472) (lf 8389615675) (lf 82814444134824463330082835)) (node (lf 85837127663781805736280084) (lf 14698602707) (lf 3162443) (lf 85837127663781805736280084)) (node (lf 792726454291169416) (lf 53332690034775) (lf 3473791) (lf 792726454291169416)) (node (lf 4228177943) (lf 136904835915945) (lf 1753174) (lf 4228177943)))) (node (node (node (lf 13221601413) (lf 68723839311925) (lf 7449927727) (lf 136354743648356)) (node (lf 117108525670547) (lf 1695949) (lf 210014103650366) (lf 117108525670547)) (node (lf 53330676293661) (lf 12617996332616565440534) (lf 3440993) (lf 53330676293661)) (node (lf 15906349229) (lf 53332690051153) (lf 126454038577176) (lf 15906349229))) (node (node (lf 13356032135) (lf 139100905971885) (lf 2023651) (lf 13356032135)) (node (lf 5838659591) (lf 14832738445) (lf 3383707) (lf 5838659591)) (node (lf 8265006124671624773776) (lf 14967087323) (lf 3285391) (lf 8265006124671624773776)) (node (lf 4362477585) (lf 107598678076773038304280644) (lf 1294366) (lf 4362477585))) (node (node (lf 87420906365063) (lf 4362575905) (lf 16712130791) (lf 87420906365063)) (node (lf 17044376608787) (lf 12396644407632502292496) (lf 3350935) (lf 17044376608787)) (node (lf 6912532487) (lf 68725718556701) (lf 3219847) (lf 6912532487)) (node (lf 33538661834773) (lf 9076870068535266394278) (lf 126455917625396) (lf 33538661834773))) (node (node (lf 14161240211) (lf 1459212463857246212) (lf 16980598971) (lf 14161240211)) (node (lf 8117414157133615890572) (lf 102762089264516544363790356) (lf 3293515) (lf 8117414157133615890572)) (node (lf 1044931881915941000) (lf 53332690001951) (lf 85771570872336) (lf 1044931881915941000)) (node (lf 434201) (lf 1941613) (lf 2031736) (lf 434201)))) (node (node (node (lf 1105927) (lf 95507501207548606221221916) (lf 1657385143260479536) (lf 1105927)) (node (lf 117108525703317) (lf 1679437) (lf 141304224555201) (lf 117108525703317)) (node (lf 88521357598865) (lf 1108003719927611542) (lf 3309923) (lf 88521357598865)) (node (lf 11879702695) (lf 12986944728738600452128) (lf 98966515908636) (lf 11879702695))) (node (node (lf 84122371432581) (lf 4362592287) (lf 2056371) (lf 84122371432581)) (node (lf 118208171548823) (lf 7449747535) (lf 3277083) (lf 118208171548823)) (node (lf 99517413531813) (lf 1810525) (lf 3482023) (lf 99517413531813)) (node (lf 106114751783057) (lf 130307766132933) (lf 125354929586206) (lf 106114751783057))) (node (node (lf 113810124955783) (lf 106115557105825) (lf 1693419988130267224) (lf 113810124955783)) (node (lf 102815008792731) (lf 5839167571) (lf 3178821) (lf 102815008792731)) (node (lf 1384489) (lf 139103322218709) (lf 3441021) (lf 1384489)) (node (lf 103915996881045) (lf 7047274597) (lf 116561118134336) (lf 103915996881045))) (node (node (lf 46731190509587) (lf 116561924366468) (lf 14020088513050675216444) (lf 46731190509587)) (node (lf 7010483411371519295630) (lf 120960574963908) (lf 3391829) (lf 7010483411371519295630)) (node (lf 1532079) (lf 6376087639) (lf 117657408552976) (lf 1532079)) (node (lf 991297) (lf 8389501005) (lf 125358553464916) (lf 991297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4230ec32d0bd9 0x17f21b9c28506e6 0x181a2fdc5fb0652 0x17ee2fd832d064a) (w 0x79a30fc03f0011 0x1252310c0a70286 0x1896125862388d6 0x1252313c2df0625)) (q (w 0x157429146298856 0x13a316c53b0c57 0x15a4281462f8566 0x18ce1be86248c63) (w 0x145431ac55d0ab5 0x18e61ce847b0c6f 0x124a201c40306a2 0x15a42b3463b881a))) (q (q (w 0x125431fc5590c7b 0x1906235838508fe 0x190e05c80bd0011 0xc6e18d84390641) (w 0x11ec190c6350a75 0x159c24b4645883a 0x126c2f14647896e 0x48c0684649893a)) (q (w 0x93412781808c97 0x93e09080d0849b 0x1522326c3ad079d 0xc02327c5670ad2) (w 0x191c26c4651814a 0x140c2b484fc89b3 0x4d409085bc8c8f 0x144a32ac0d10ca7)))) (q (q (q (w 0x19662b386578ad2 0x150625b85410865 0x178a32dc45708c9 0x48c2da46558caa) (w 0x19560688655026a 0x1976298853f0a11 0x145432fc55d09fd 0x195e32b85028cc3)) (q (w 0x147428d46638622 0x199623584908a37 0x1252280c54f0a01 0x90424a41e983d2) (w 0x19a6095859c8ccf 0x1692335c5690ab1 0x602336c59f014a 0xae4246466f8382))) (q (q (w 0x19c605285ce8573 0x15a429c46738bda 0x180a33bc52b0ceb 0x13da2ecc5d9014a) (w 0x5e414a84c70a22 0x19ee22c84628cf3 0x19fe2fb867d8bde 0x264340c1d303c5)) (q (w 0x1a1609f81e68d07 0xbf2343c22d0915 0xc0217bc2f7084e 0x8e424542fd85d2) (w 0x1a2e23b81808d13 0x1a361cf86590c49 0x19b404e809f0ba1 0x19b60c581808ba3))))) (q (q (q (q (w 0x78a19dc33b0721 0xd342cd468f8472 0x174c09a85cc8b37 0x4b409585e28d23) (w 0x4b408d85bc8d27 0x1a5e2a7854c8d2b 0xc6a34cc65f0a95 0x15a4295438f871e)) (q (w 0x1a7623884948d37 0x159a263c4c702f1 0x19d624985678cea 0x117a344c3650d11) (w 0x4fc0bb469f8d32 0x18a418946a18382 0x30405d80088c53 0xcc0dd81748d47))) (q (q (w 0x1d40e880c30302 0x27406940758d42 0x190c2dd46a58256 0x153c2af46a78d46) (w 0xf4e1e9865a8d53 0x11fa32dc35308fd 0x4541cf46ab88d6 0x1abe31f847c8d5b)) (q (w 0x1022358c09b01a5 0xdd418846b38562 0x141e2a785068d6b 0x1ae618886b78ada) (w 0x602255c5470955 0x120c18246bb846e 0xc160f281e7088a 0x13ca35dc2270d75)))) (q (q (q (w 0x12ae14a80010956 0x156e259855b08fd 0xe8c35ec63708fd 0x1b062a384f28d7f) (w 0x13f425b85030d69 0x140e32c8494896f 0x1aca257c4b1095d 0xf1c0bb83c9031a)) (q (w 0x10bc1db44b1828a 0x12cc27f852305ea 0x15c428d839a8967 0x142e28e850a89ff) (w 0x11ea28ec0950d01 0x115c230452388d6 0x18de31b83a28d87 0xe72362c3f908f5))) (q (q (w 0x1af41ce46638cc6 0x1b2632b839c8d8f 0x9c4137822f0499 0xb541d0422f823a) (w 0x1b36280855e8d97 0xfdc139847b05ee 0xbde22783c70792 0x12de16f84b705f1)) (q (w 0x16ea367c3f90be5 0x11ea2ddc37506fa 0x12d426846d18546 0x1b560e980088da7) (w 0x133236bc15b0301 0x1b3417c44b5896a 0x13cc14a44cd88f6 0x1b66110818089e7)))))) (q (q (q (q (q (w 0x60236dc13903cd 0x14f2112c235044a 0x146628c82358a7e 0x78a29ec0830b45) (w 0x1274230418f831e 0x1b7e16a857a8dbb 0x2370c405078d 0x1ad2253c4a9094e)) (q (w 0xdd433144a985be 0x1ec19f83008d6b 0x1b9600980088dc7 0x22373c24b0c81) (w 0x9f418346e9803a 0x1bb608f80d08dd7 0x1b1a36cc2290db1 0x159c20f46ef822a))) (q (q (w 0xba418146f18922 0x1b36366847e8de7 0x9c4134812704a1 0x5340c5817b02fa) (w 0x107a00cc1e30032 0x6fc36c46758cea 0x78237ac26f04d6 0x10d421d84890782)) (q (w 0x7821e0c46708c6 0x634244843f0316 0x640a4824c8317 0xbe237bc1e104d6) (w 0x1242366c3570d9a 0xd5c17c46f9881a 0x36406d86788df7 0x1bf62a7856c81b3)))) (q (q (q (w 0x19ea37fc4a108c5 0x10a423d47018942 0x189c32382f88e07 0x11f4335852a8c8f) (w 0x11341d683f907a2 0x792295c46b081a 0x19ae05080d30022 0x190a382c3850c49)) (q (w 0x7c2383c1230cd6 0x15b42678499085a 0x14bc298854f0a7e 0x133e316841e885b) (w 0xf3a316c4a108cd 0x10a41e74709881a 0x93411486f68e17 0x13440f8470d824e))) (q (q (w 0x15cc1e884dd0862 0x2d41c28705085a 0xe2c07244318496 0x2440d1810501fe) (w 0x1c1c38680cd04de 0x17e40c084310b6e 0x10ec09a83dd0942 0x8ac1108229081a)) (q (w 0x16da0d1c5cf045a 0xf042fc86f70862 0x68c2e781e10032 0x4d41ee84a1081a) (w 0x10b41e840198876 0xe2e2a785248347 0x19f40a9815f0031 0x163431681f50942))))) (q (q (q (q (w 0x1bf429740198402 0x134629f8530885b 0x177437f80190bb9 0x14961e182808033) (w 0x17d2298c3f908f9 0x115c37f40198032 0x182c1c285c48def 0x149e29f85268b8b)) (q (w 0x14fe068800f0199 0xfae22b83eb08c9 0x177237ec09d03cd 0x9ba00cc0190dee) (w 0x8a436c824d033e 0x9c40e1824c8def 0x16c0d746ff84d6 0x1b6437b824d037e))) (q (q (w 0x78a02dc6ff0452 0x1aa42a646f7887e 0x111c235845f08fe 0x1aa631885488a9b) (w 0xc4a327c64f08bd 0xb7c354c45f0d52 0x1adc3134707864a 0x193e32786228d6f)) (q (w 0x3e007801103cd 0x1a6622f869905f1 0x1c12336c1a10cd9 0x1ade05a83850d6e) (w 0x78c0f381d10cd9 0x294181470d84e2 0x1c4622587068e1f 0x1c4e12980190bed)))) (q (q (q (w 0x1c4a383c3850e0d 0x110c0f047138406 0x1c5e22181e48e2b 0x238cc2e90e1d) (w 0xd5c37344af895e 0x84411d826a8e37 0x14ee29d841c8e3b 0x532218c40d0861)) (q (w 0x91432043c38786 0xb3e16783a88c83 0xea620684d904b1 0x136638981fb0bd1) (w 0x1bea389c3ad07a1 0x112c16f83250d3e 0x63e0c781e48d3f 0x30a26cc20309b1))) (q (q (w 0x6237dc0050006 0xea200cc4d903f6 0x1b6a26cc385048a 0x113c32046db8422) (w 0x17a2320c21906ae 0x136a38fc1fb0406 0x93413744db89ba 0x10b424b4721824e)) (q (w 0x14be2a7852e8e47 0x602392c35f0601 0x193a393c2310446 0xb7c323464f888e) (w 0x1ca600983028c8f 0x1cae21c80a301a6 0x188a261c4dd0985 0x8642d146af8d5e))))))) (q (q (q (q (q (q (w 0x1b04270472d8bf2 0x9aa270c279052a 0x30a360c22d0e1a 0x6440a6470d83a6) (w 0x5c3174015802a 0x18be22c84648323 0x12a2397c43b03c5 0x8dc0c544a98646)) (q (w 0x8de19184b68317 0x14aa25bc1250dfd 0x112c383452b87be 0x100e22684028dff) (w 0x16a266c44f0999 0x12b4000405b824a 0x1be25d806e8003 0x8220bcc4c502f1))) (q (q (w 0x13bc14a420989a6 0x12ee2788294895b 0xa52262c4f50529 0x13e414a44d389ee) (w 0xcd62878334852b 0x10ca1d7c51f075d 0x151421944ef8a86 0x8262b482088867)) (q (w 0x13ba19ac55d0669 0x153c21944ef8aba 0x130626e84c08867 0x1392037c4dd00dd) (w 0x15540bc44dd8aaa 0x12b62aa84ac82f3 0x13a225dc5570975 0x14dc26244e58a8e)))) (q (q (q (w 0x13a628884ea898b 0x134a000c5110001 0x135c25c44d38a22 0x132626b84c88973) (w 0x14c2258c3f10961 0x65c24544d7889a 0x3a423d44eb880e 0x130c31a80f909ae)) (q (w 0x92c38285730ad6 0x3a61fc846b070a 0x13c60a281d303c9 0x13d622584490bfd) (w 0x17ca27bc14303c9 0xc9431344f987ce 0x144619286b68a1f 0x1862275c4eb090d))) (q (q (w 0x2228fc4470892 0x14de328853185da 0x13aa11fc23f0b6d 0x3a22a1c2ff0562) (w 0x6ac03340e9889a 0x137c13b41ab8342 0x79c00a80f684ef 0x18d438183b889bf)) (q (w 0x101a2a2c44d0c56 0x122c0f082b50326 0x64e21a843b0912 0x123c245818d0d15) (w 0x70c0df8180856b 0x10340a983d08387 0xdc434e4547875a 0xb4416982948a9f))))) (q (q (q (q (w 0x155e1fd841c8aab 0x153c2aec6590739 0x125a1a0c34106e2 0xc022a7c24b06fa) (w 0xeb438445698152 0x1a761fc83b68d17 0x87a381c46b09ad 0xfe4291421f89aa)) (q (w 0x6a435d44d5889a 0x1c1e1d683b68353 0xeda384c4730929 0xba42b442a5854a) (w 0x1cce1be839c8e63 0x1cd6141836d0635 0xdaa39bc4730925 0x13ca39cc303055e))) (q (q (w 0xabc140473b89ca 0x26439ec3010606 0x15743114005800a 0x1cfe23586c68abb) (w 0x1b4c29a474186fa 0xde41b884f28a6b 0x1bd40d686d88e87 0x16e09284b700b6)) (q (w 0x15f2092c22b03cd 0x11ea0d6c5b900b6 0x198417c446d88da 0x222dcc39d096f) (w 0x1964248466185e2 0x941444659873a 0xafc15e83ce8e8b 0x1d1e28d8552857f)))) (q (q (q (w 0x18e23a4c0a503c5 0x1be231cc11106a6 0x1a3a3a5c3130856 0x78a3a6c43b013a) (w 0x13bc2b5474f813a 0x103423586f08ea3 0x1d4e24d84628de3 0x1d562b5863509ad)) (q (w 0x19d2074c0b501d1 0x1a6233ac3f908d6 0x191a34cc32505be 0xefc2754757870a) (w 0x1d660168292877f 0x195e1ce86570625 0x15aa3adc2b1080d 0x156e311846b0ab6))) (q (q (w 0x118a01fc03f01a5 0x7a4189475d893a 0xbe20f4c6310c7a 0x156427e847f03b2) (w 0x11541a6846b03d2 0x108a0ecc32305be 0xb2c14941e985aa 0x1164178831f063a)) (q (w 0x47c05e80d08847 0x2d432b475f8076 0x1d8e20684968ec3 0x3423b2c24506fa) (w 0x143a3b3c03b0182 0x244340450f816a 0xf0e00e83c28d03 0x3343b4c02901a5)))))) (q (q (q (q (q (w 0x34c13181e68ed7 0x195a3b6c013003a 0x12023b7c6c70856 0x63c0a646378c6e) (w 0xf541e983d6829b 0xf56174831e87a7 0x1dc605580990011 0x19ea3b9c5030739)) (q (w 0x19741e74775893a 0x113434e465d862a 0x159c20e469d875a 0x1dde20686f90acf) (w 0x123a0c7c18f0785 0x10b424943c386be 0xeb41ef83b88ef3 0xb9617286568ef7))) (q (q (w 0x9c4135820d0cd9 0xbfc00d83008cdb 0x1ac602086b08efb 0x79c0f181d30dd1) (w 0x1dfe31e863a8dd3 0xdd41a781170739 0x127434347818646 0xddc08686568f07)) (q (w 0x5140f34785816a 0x82c11580e48f0f 0x1e2609080cc8417 0x386095812101c1) (w 0x79a3c5c45b063d 0x126c344466d8cda 0x14a625a85288d13 0x1e3618e82cb063d)))) (q (q (q (w 0x32a3c7c4590639 0xc0a3c8c11f0086 0xc023c9c301055e 0x11ac33347398e72) (w 0x1e5e1ee84668f2b 0xd618c80350639 0xd2146c28d0635 0x1e523ccc45905d2)) (q (w 0xf40ba479b86ea 0x1e7e12682668f3b 0x1e8621a843d0069 0x1e23d1c1cb09dd) (w 0x2ec04881d305e2 0x1e96176830080f3 0x69e0b881a704dd 0x121a146c0c10519))) (q (q (w 0xa9c15582ff087a 0xe4e09183928f4f 0x1022345c3df0d15 0xbbc01a47a9832e) (w 0x1eb61f784648f57 0xa6c19b82930631 0x3d23d7c79306d6 0x117a3d8c12b013a)) (q (w 0x29417e47b387ce 0x1ed604884f085fb 0xbfa3dbc12d0199 0x2940f247b986be) (w 0x4c00d80ce8f77 0xe4614c83908f7b 0xc6c18e828f0cc1 0x7440f0445b88b6))))) (q (q (q (q (w 0x6ec3374661828a 0x91c12486788cdf 0x1f0623586588f7f 0x22c25747c3869a) (w 0x83407240818102 0x86c32d41018202 0x864363420d88d6 0x2ac27b465b86a6)) (q (w 0x13de22281e48157 0x1f161b184070911 0x9aa3e3c3f108cd 0x115c3d647c98242) (w 0x1f3605081e68f97 0x9fa391c72307a1 0xdd437c47cf8562 0x10ec3dd47d188d6))) (q (q (w 0xdd424847d388ca 0x4843cf47d588d6 0x1f5e11086608f3f 0xa461eb82cd0521) (w 0x135a166c03d0195 0x1f6623585410ab2 0x101a3edc2c90755 0x104069418d831a)) (q (w 0x1f7e21686f88fbb 0xf4a3c7c2e90f1d 0xaa43d343d388ae 0x1e9e11587b08553) (w 0x108a2a3c3e50a8d 0x11441064423800e 0x12ce22984b2841b 0x7623b6c01b0ed9)))) (q (q (q (w 0x6ec0d341d986ea 0x161768004834f 0x1a3a34cc44b0d31 0x63c3dd468f887e) (w 0x118c21c843b0e1e 0x74292418f814a 0x29438787930a4b 0x1f8601e80088f63)) (q (w 0xc7c18e82cb0675 0x117c3a383a28597 0xcee1fd83b6863b 0x197c1aa86d105e9) (w 0x12f404643b78c6a 0x28401f408d894e 0x2ec04880cc807f 0x2940a687ba894f))) (q (q (w 0x12f609a80d2829b 0x5bc36c815b0f5d 0x33c090825f0df6 0x10400180d30efa) (w 0x79c115822d0876 0x2ac22280a50286 0x18243b085be8da3 0x1a5c22f84270892)) (q (w 0x18a23a3c39d0a2e 0x18a605a83850496 0x223b0c15902dd 0x1ed400247af8172) (w 0x2943b580090f77 0x11143d880748fc7 0x48406081e303ce 0x29401e80cf0fc6)))))))) (q (q (q (q (q (q (q (w 0x1d636887bb0012 0x5bc0a280e90c19 0x1d4116825f0c26 0x16f409585a9020e) (w 0x181c01987e30242 0x29401e80cf0182 0x181e36887bb0012 0x5bc23184390f61)) (q (w 0x5d612f826302ea 0x78c309c4450e79 0x17da3d8c0a50f0e 0x5940b580d302ea) (w 0x59636887b1014a 0x5d6368879d0011 0x97e12f816701a5 0x97c0a2800502e9))) (q (q (w 0x140044175814a 0x58c06780330f77 0x2940a2816502ea 0x6020b2c6d10f62) (w 0x2401e866f0ec2 0x5940f2876183a6 0x2943d882290442 0x8843b041658da2)) (q (w 0x2940f381e50452 0x1b443dd47618da2 0x58c0678033028a 0x14ea0b1c0a50ec2) (w 0x15fc16a83f90a8a 0x152c1fc85448a77 0x14ee29d832908be 0x60429d840b035d)))) (q (q (q (w 0x14ee28f86090c16 0xc741bb82d50af1 0x147c29d83290e8e 0x15fe19486a88a77) (w 0x15fc2d383530c15 0xcfc32882dd0b76 0x304017851f0a76 0x88409f81390c0e)) (q (w 0x594116825f0456 0x4c408383dd028a 0x2bc069825b0242 0x1d40ba816b019e) (w 0xbe052876102c6 0x1ce414d80630a75 0x2419f82ed0176 0x48412d802f0a6e))) (q (q (w 0x34c06781070262 0x97c0ba83dd02d6 0x1d411682210456 0x4e40a2813f02c6) (w 0x1b4430381650ec2 0x4542ce402f814a 0x43c2bb40638af2 0xe9a031c063021a)) (q (w 0x2dc04640758fb6 0x120b1c0b10166 0xc6a04cc09909e2 0xc6a019c033006e) (w 0x19e2014c029005a 0xeec1dc82a307fa 0x11c41bf8490806f 0x5d6276828a82cb))))) (q (q (q (q (w 0x96e1bf83830cf1 0x1c8a12fc04302dd 0xa8e1d6840d07be 0x23216ec03d01a1) (w 0x1b401184ef03ae 0x189c00580eb076a 0xbd423f847b0622 0x197c31a850705f2)) (q (w 0x1f0c3ea856b0ada 0xdd422982df08d6 0x8c15e84aa811b 0xe6c005827500da) (w 0xbe417a83110c4e 0x15c432f85070a36 0x114c16f856b0ada 0xcf4072406d86ea))) (q (q (w 0x1394145407780ee 0x11ac31d41d789e6 0x19d219ec63d0517 0x100433c43b5881a) (w 0x13b6141868a8777 0x5d2278c3f10c5d 0x11243d94175895e 0x14de05983128a3f)) (q (w 0x172229dc0b90199 0xba43be45778032 0x67433c457986be 0xed61ef83b48aff) (w 0xe722d3c43b03c1 0xf42303c34d0646 0x18ac297877b02c2 0x18f411d828a82c3)))) (q (q (q (w 0x1d5424946098a42 0x18ea305c40d08d6 0x15bc26b841f04aa 0x1a6c26886350a72) (w 0x11ac20683f90a5a 0x194604f80cc84ab 0x1aa61fe83fb0cf1 0x1be22a3c69b0a8d)) (q (w 0x105424846b98d72 0x11ac37c441586f2 0x90c11e84c68da3 0x90e385863a847b) (w 0x12f21dbc2df076d 0x10a41e8463b8082 0x332391c40d0df2 0x4ac3284739815e))) (q (q (w 0x9d415282f48ca3 0x1d1e1208492854b 0x137e04e822b09bd 0x1d56116849f04e1) (w 0x107226fc12b09bd 0xa523b0c2bd0586 0x125c24a82c308e2 0x1c261238708852b)) (q (w 0x13ce1aa834709e5 0xd962f883650b45 0x15023d8c1230b39 0x194c06547b3839e) (w 0x11be23787b28f77 0x194c2c981270b0d 0x4ac09a85a88f67 0x151436d84808f87)))))) (q (q (q (q (q (w 0x5e60bc821e8903 0x1202037c0d700dd 0xfe422f854b0c6a 0x5140d386d881af) (w 0x9343378266843f 0x15160e8866e8903 0x19a236dc66f04dd 0x11dc3e246698242)) (q (w 0x62c33782b50fae 0x62e11687550376 0x2f402f81010209 0x12c026840680bf) (w 0x16a2025c0f7091a 0xef2026c6950f62 0x514025410187f2 0x8e40f181e7087e))) (q (q (w 0xe7408380cc8097 0x1a642a9807b0a36 0x2bc192844b08be 0x17401c41058e22) (w 0x1ed4004403982b2 0x1be0e6806e80bb 0xae20e6c2030b91 0x12c09f804f087e)) (q (w 0x18840f380f703c6 0x3de102858c8097 0x3d415cc0df0901 0xadc0e2804e877b) (w 0x9341de80f304ce 0x127c0c5404f8572 0xade05a86fe8317 0x7b42a083cd03ad)))) (q (q (q (w 0xc4424880230586 0xd541a386310c7a 0x117c34c87110a92 0x112c16f846b0c9e) (w 0x1bdc34341d7864a 0x190c2de41ed845a 0x190c3dd42b9819a 0x50c09f879f02ce)) (q (w 0x11ba188c5b703ce 0x1efc12d828b075e 0x11f40cd83f90802 0xb7c18882110db2) (w 0x134c2a4863d0c6a 0xc9422f854b076e 0xe0c1bf844b08d6 0x17e212dc375070a))) (q (q (w 0x79c0a182b90316 0x96c1ba83850ca6 0xae411685f88573 0xc4603d825b0573) (w 0xf41bfc0bd0ca9 0x284004859d075f 0x1a7c12d809d0122 0x96e188838506ea)) (q (w 0xebc00442b98572 0xdd41c285bd0623 0xebe15c80a10122 0xc240c583110b89) (w 0x96c1ba83850ca6 0xebc15c80a10122 0x32a12dc0f7039a 0x177215cc03d017a))))) (q (q (q (q (w 0x93212dc5cf04b6 0x1f2413883118382 0xede3378720875f 0x127c1d782310446) (w 0x19a4318850e877b 0x41422f834f0a92 0x194a1e6c3250896 0x96c07b83cd056e)) (q (w 0xb7616e8008879b 0x11be0f3816704cd 0xf3423bc7390e21 0x342240c0f704b6) (w 0x2401e8711015e 0x56401e816e891b 0x1232287c66f09a7 0xf3424080910142))) (q (q (w 0xf3612d80f7039a 0x1772082c34f0209 0x4142cf43cd879a 0x12062e686910256) (w 0xf3407b825b08ee 0x26c04782dc88ef 0x414388859f015e 0x73407b84810ba6)) (q (w 0x23e1e6825b08ee 0x23c1de82b70b65 0x11dc03d81d70bb6 0x96c1e685cd0902) (w 0x22047c1cd01ee 0x6840b7409b8082 0xeb415241058d76 0x23a0ebc62b0cbe)))) (q (q (q (w 0x104c20f408f83fe 0x23e0fc808e84b7 0xf6215bc16b01a5 0x1082148c3ef0522) (w 0x6240bc42dd8a32 0x11ec103819d0313 0xd34311866508fe 0x84437743bd88d6)) (q (w 0x1e041a784b6879b 0x77c08243d985be 0x11ac10c86cc820b 0x11de1f786c28827) (w 0x135a240c1410dc1 0x23c2fb43218642 0x1e5407583bc891b 0x142c31a857108fe))) (q (q (w 0x191c31386570a0a 0x11ac16f8375069a 0x1884342804e81d7 0x75c14a404f8456) (w 0xdd403686b50a2a 0xb7c12087810682 0xa521dec117069e 0x12bc32f862b054a)) (q (w 0x125404385150852 0xd041ba806d0d6a 0xb7c12083d90f02 0x2dc14ac117069e) (w 0x6d416280d8854b 0x96407e80f9092e 0x142c26d84c30ae2 0x42c1c286270a1a))))))) (q (q (q (q (q (q (w 0xfec25985048217 0xe14085862704ea 0x13e04e804e8217 0x1bf212cc40d0e15) (w 0x1b840c042c58472 0x125609a818a8853 0x1aec33087150851 0x67e0b98177033e)) (q (w 0x1ac40f2876b0da9 0x192a214c12d013a 0x26a259c03d017a 0x34c3b5809b83a6) (w 0x16dc03d812303ca 0x11ac35b8357099a 0xecc16f85a30d9e 0x16da214c4290bf2))) (q (q (w 0x17e435b80090172 0x4b404e80cd0ed6 0x9343e444b78286 0x3343b587ae89b7) (w 0xd5c266812300f6 0x1adc2d186cf0b6e 0x17e41d982df08d6 0x10a62148143096e)) (q (w 0xdd423f863f0f29 0x8ac2f885dd069a 0x11ac04e81e70422 0x15ec08c86c6896f) (w 0x177428e87910422 0xae402780af0012 0x46c1a6837501d6 0x12dc0a185b70be2)))) (q (q (q (w 0x274214846b0d6e 0xae404d80ca809f 0x1b3c266409b83ca 0xb7c04d84b780f6) (w 0x1436090846b0766 0x32c2bd83cd08dd 0x93425b81210f22 0xa542ee850d027e)) (q (w 0x3ac05780b3016e 0x17c42db834f06ea 0xb7c23586b70b46 0x13e214804f0766) (w 0x1d3a059c0410fc1 0x32e112818103a2 0x16fa027c04f0bf1 0x1adc02e80090172))) (q (q (w 0x4b43db876b0d62 0x104258405d813a 0x1ed415c87170012 0x183434a85bd028a) (w 0x46c04d4225813a 0x17cc2db80af028a 0x27435b822501d6 0x176027848d00ba)) (q (w 0xf241e381970d65 0x5141f887870e2e 0x46e19e85588137 0x16fa0cbc09b0be5) (w 0xf435b841306fe 0x89616f85ab0012 0x10dc1e487cf078d 0xe5411283f108ca))))) (q (q (q (q (w 0x98410f422585e6 0x178c0bb87150ca6 0xd5c209803d05ee 0x5de23585a90012) (w 0xf401c86d90bb9 0x2bc14187150826 0xbdc2d180090b6e 0x5dc1a680eb046e)) (q (w 0xfc416f846b0d6e 0x24405082250be6 0x13c02e819700f6 0x5142f94039891a) (w 0x12c201cc04f0072 0x2cc1f88465086e 0x5de30c805d8f6a 0xe6246804f0072))) (q (q (w 0xe4227845302ed 0x1b43b14039891a 0xd3c08b82410682 0xdd42d185dd0bea) (w 0xb141f7804f8be2 0x10ec3a981e7045a 0xf4148406d83ca 0x1b4027815b02e6)) (q (w 0x1aec116843b0ea6 0xc240f3871703ca 0xe4c1d2406d858a 0xa5c14c82ab0756) (w 0x16da0b9c4eb090e 0x18f431480090966 0xcfc17c84fd0c62 0x126c3a9843502e6)))) (q (q (q (w 0x5de22982df0612 0xb143ae87ad009d 0x169c116804e832f 0x5dc162819708ae) (w 0x1b403d80910142 0x6943ce406d8be6 0x56c22183d70522 0x65e11c80cb0e9e)) (q (w 0x11cc2388373006d 0x15b4277862b0a0e 0x125c0cd81c90ad6 0x90411c80cb0e9e) (w 0xb7c0278375081a 0xeb4229813f0272 0x1d4c2f8806d0bba 0x1e142db404f8bea))) (q (q (w 0xcfc09581210b46 0x13c24e81ed0d82 0xe43a982df0be2 0x4fc0cb404f891a) (w 0x1fc15240cb87de 0x45c1ec83750cae 0x168c2f885dd069e 0xfbc230849d0196)) (q (w 0xb7c1848753009e 0x114c246803900da 0x48c08585b6809f 0xcfc06780d3015e) (w 0x126c233817302d6 0x12ba085c3090be2 0x198c043807f050e 0xd3c08b83d9077a)))))) (q (q (q (q (q (w 0x168c120810b06ea 0x1aec0cd85f50bba 0x1cbc108822d0472 0xb7c027843508ae) (w 0x114c246803900da 0x16dc24e84da809f 0xd3c1ec87850bba 0x114c16f85a30be2)) (q (w 0x27404881df02ee 0x50c09f804f00f6 0x17cc246803900da 0x2cc0a2819e809f) (w 0x13c1f8806d8f6a 0x15ea01cc039091a 0x6c40db815104be 0x90412a86750e26))) (q (q (w 0x12842fa85dd081a 0x13e232846307de 0x1504059c1eb0515 0x135c29585590c7a) (w 0x169c2fa8211075a 0x13e235804f08ae 0x1dec120877f0a41 0xfbc25085f50bba)) (q (w 0x1c4a085c46508c6 0x1a6c31e85410166 0xeb4206877b0a42 0x4e408584570bea) (w 0x11ac2f986cf009e 0x17e42f8844f00ba 0x40a027c32305be 0x13641b685b70246)))) (q (q (q (w 0x6f42bd81130752 0x56426981050362 0xf414e86bb00c2 0x244050800901ca) (w 0x89c10885a303ca 0x136202ec22d0bba 0x48c2bd85b7036e 0x77c06981070266)) (q (w 0x1774120805d02d6 0x844116835b06c6 0x1a242fa819302e6 0x10d421d845707e2) (w 0x17c424d875308ce 0xc8c027805d8612 0x165a01cc48d0072 0x17e2027c5e703fa))) (q (q (w 0x72402783ad0fb2 0x13e0f381e50422 0x1634030c1fd0bb9 0x16da072c4a10167) (w 0x19bc39085f90d6e 0x7940e8804f0452 0x13e22982df03ce 0x8ac117854503c1)) (q (w 0x13342db83570b46 0x17e4367846b0d6e 0x394027807b0166 0x17cc01c848d05be) (w 0x128401c80b2809f 0x123402783ef0d86 0x17c405880ea809f 0x2ce229858d0bf2))))) (q (q (q (q (w 0x13e01c804f0be6 0x15041e881eb0925 0x1dec290869b0c7a 0x182072c3ad081a) (w 0x17d41f786c30942 0x114c16f846b01ca 0x12342c685f90d9e 0x17cc02781390072)) (q (w 0x13e2f980390166 0x20c2d1868f0d11 0x4e407240b380f6 0x11a424781e107ee) (w 0xcfc1168783087e 0x49c2db83850c8e 0xb7c0fe85dd0316 0x11dc2fa80b108a6))) (q (q (w 0x107a059c0b30936 0x1efc01b83fd0306 0x1d8c0b28155048e 0x134411a857107a2) (w 0x142c142862b03ae 0x189c32e85050a12 0x17d41ba840d075a 0x2c405985f10f96)) (q (w 0x123416f84530b1a 0xde2f9804f0072 0xf241e3801b0f9d 0x13e0fe858c8037) (w 0x10dc21d801b03c9 0x3960a284650167 0x1234179803707e2 0x3ae290877a806f)))) (q (q (q (w 0x11cc0e787510e6d 0x6a40d281708207 0x1c5c0f383d30d76 0x42e1ff83ba820b) (w 0xdc089c3270b19 0x1ef201bc5cf0072 0x1c5400d40398df6 0x7cc01b41338f0e)) (q (w 0x5de0d9825a82b3 0x1034326830b0df1 0x67e21b83c8832f 0x1c4a0d2c3ef0be9) (w 0x12842ee41a98ef2 0x56424685f10367 0x77e0fb859883af 0x7b61aa83470cf1))) (q (q (w 0x133210fc3f108c9 0xb7c23587d50836 0x18f428a839b069a 0x89617c84fd0cbe) (w 0x75e01b81d903ad 0x7661a682df0449 0x17e2112c24b0ec5 0xdd40ec41d783ae)) (q (w 0x1aac31f879a83b3 0x8be0ac85dc844f 0x135a11bc1a508cd 0x16dc2ac83af0422) (w 0xb7c23586b70a82 0x115409a81cb075a 0x163401b822f03ae 0x12340eb82370be2))))))))) (q (q (q (q (q (q (q (q (w 0x10341a6808c84b7 0x12340eb825b046e 0x17ca046c03703ee 0x12340eb825b8f8e) (w 0x12aa046c5f9011a 0x65a12fc287050a 0x11ac277852d0ad6 0x1ac0044197875a)) (q (w 0x131c020803d0002 0x5440aa815702de 0x6940e581968003 0x115416f846704b6) (w 0x23424681d7006e 0xb54210406b8bf2 0x88c12686da811b 0x55e09083af0462))) (q (q (w 0x1b2a0cbc2450ec5 0x6dc16e81198232 0x7cc2ee41a585aa 0x1ac24e822e83af) (w 0x10d40b9406b891a 0x118c2f883650766 0x15c4112422f84b6 0x2d41bb83130a16)) (q (w 0xb7c2ee81570b6e 0x1ac23b85f50b1a 0x16dc05a8756844b 0x5cc0ab8089067e) (w 0x16342f885dd045e 0x96c23183b3086a 0x1ac11284550612 0xc441354225806e)))) (q (q (q (w 0x892122c12704e2 0x1722112c03703ee 0x98611281f583ea 0x173a0d0c1a10569) (w 0x8b42e7429183c6 0x10ec14cc291052b 0xa96130807b0eba 0x114c17c854709f9)) (q (w 0x64c2ea85c70bae 0x10d4245833f08ae 0xad41e085ce856b 0xa9414a875d05be) (w 0x8962ee8261044a 0x896112849d0bb9 0x1e8a130c2010b91 0x12743cb42a588aa))) (q (q (w 0x1234112c5dd044a 0x89611285f6856b 0x172216ec3e70c19 0x89415a82f787d2) (w 0x19bc36b81708623 0xec43eb81450902 0xd060fc85ce867b 0x8941a0833d09f1)) (q (w 0x17d415a83dd0622 0x1a6c31e8722856b 0x8941f1808e8623 0x5140994225856a) (w 0x89611285dc8267 0x1dea15ac5c903f6 0xaac275433d899e 0x11643a942ab890e))))) (q (q (q (q (w 0xd962238522868f 0x40212ac3df04a9 0x1f40374101889a 0x1f622686c480df) (w 0x17a1bbc32307b1 0x4841d74007800e 0x12e11c804a80bf 0xcf2081c2470205)) (q (w 0x112406b433d87be 0xdfe11c851c81af 0xda40f184450601 0x119a1b4c2390152) (w 0x10e417f82b1077e 0x118c21a835f090e 0xa6c00342b18936 0x4161f78104800f))) (q (q (w 0xdda06bc3e701ad 0xa6e2f985a308a6 0x5621bbc3df00d5 0x7f4112415987ba) (w 0x173c0f982248727 0x32c1ef85f48753 0xa6c2f982c50e9a 0x1b40ea80370612)) (q (w 0x1b611281590b1a 0x1b4233849b0be1 0x8940ac83a90726 0xd6c0b9406d856a) (w 0x634138429b88ea 0xc8c2f8418d8912 0xe4e0368577058b 0x19221d7c11300d9)))) (q (q (q (w 0xb1403643b183e6 0x4f413a825e8777 0x76c17d8471062e 0x1bc32f82a50a0e) (w 0x15cc2b5856d096a 0xeb40e5845505be 0x2037c385016a 0x609c813d0276)) (q (w 0x43bd852903b5 0x126423884730d52 0x66c0dd81a300de 0x1c9c05a83850496) (w 0x55c0c685b70422 0xaec0f985dd026a 0x103419f8363053a 0x72c1d6829b02e6))) (q (q (w 0x8bc21a83dd07e2 0x1d4c233823704b6 0x173c22a83bb0936 0x1b41918309075e) (w 0x1742c640018726 0xc8c1c9800100bb 0x5d2000c06d064e 0x17da036c411081a)) (q (w 0x7ec2e440018002 0x4ee16282b480df 0x4ea09ec53d0b19 0x7f42c4413b8aee) (w 0x44e089822503e6 0x8ba0b9c15908cd 0xc8c2e780890762 0x418481130752)))))) (q (q (q (q (q (w 0x1b424b40898276 0x195c35a863d016e 0x1e0408b834f0a26 0x44e0278224816f) (w 0x168c043807f016d 0x17d422b81050196 0xdd42f9824107be 0x5642f880e5006e)) (q (w 0x75416f82f30612 0x224000807b0276 0x892000c113044a 0x4ec000849b02e6) (w 0xc9c191805c8003 0x17dc09d80890002 0xc940ff82248003 0xf9c2d540018002))) (q (q (w 0x1fe1f185f480bb 0xa72043c2c30afd 0x9c2044c35b06c6 0xa0205bc26b0342) (w 0xb9c29b40cb854e 0x24c051800881cb 0x44e02c8066820b 0x1ee205bc49f016d)) (q (w 0x63c233413b8502 0x5ce09f81e082b3 0x5d60bd817d04a1 0x4ea0c6c43d05fd) (w 0xa7209dc35f0efa 0x4d41d5829b0552 0xec089418f86be 0x4d403a41138012)))) (q (q (q (w 0x51421f81e080eb 0x2b20d0c22d0d0e 0x1d40c740ad80e2 0x10f409d418f86be) (w 0x4ee1af82ab0552 0x17c20d1c3e50be9 0x80c2e541bb8652 0x8be0ff85e2844b)) (q (w 0x9a41ce823b0a05 0x6360c6848a846f 0x97e20782850c99 0xe841ce83450aa9) (w 0xa6e01785ce84d7 0x7341ca82a58bba 0x8142c681ff03f2 0x10bc18783ce854f))) (q (q (w 0xa960fc82a48557 0x8962bb82a70449 0x164a0c7c49f031d 0xa9611282a7054a) (w 0xa94184818f0bb9 0x63e0ff82050b1a 0x18f4345830b0ec5 0xbc11742a58d36)) (q (w 0x8940fc85930ba6 0x12542ee402f854e 0x89401781f90b9e 0x127c0d0422f83fe) (w 0xad60ff858a854f 0xd7c1178589054e 0x63c11281f9005e 0x63e2fb802f840a))))) (q (q (q (q (w 0x1b92112c32b0b19 0xe7a117c0d30ed6 0x5540d442a786f6 0x11041ed41a98492) (w 0x173c0fc85f68493 0x127c33d81350316 0x5842b6418b8aee 0x1b4420686f10ad6)) (q (w 0x5861fc844d075a 0x16dc2bd80b90c3d 0xaee06980cd0ed6 0x5f60be817f038d) (w 0x9141148221076d 0x111418c417f8aee 0xb4c2ab41c78876 0x8642e881e2848b))) (q (q (w 0xa020f1c1d50422 0xf840b042198f26 0x6e626481b882c3 0xf3a123c2470e6d) (w 0x11b2161c3d10e8a 0xd8418342e78686 0x11ac190841e85f7 0xc2e1fc83df081a)) (q (w 0xe3a0c8c0430321 0x1494181430f817e 0xc860f383178f26 0x19e210cc2190e1d) (w 0x85410e834b06b2 0x1c403980f2842b 0x39e19c80e680e7 0x17e217dc09f05f5)))) (q (q (q (w 0xf42bb43258562 0x4c298435981a2 0xbec3b580d30602 0x1cfa009c12d06c2) (w 0x174418042fb86ea 0xd6e179833f06a6 0xc2e185871d0769 0x84411d811b08f9)) (q (w 0xc2c0d8827104de 0x46e235844d07f2 0x11ac312863f00f9 0x32e06582fe8617) (w 0x3e217fc2550d15 0x90415140d981b2 0x1d0c23886f881f3 0xa8e27384e50976))) (q (q (w 0x195a1b1c3df0e0d 0x1af41cd40c98192 0xb0a1bdc44f069a 0x1a6c31e82a38546) (w 0xe4e1be868c871f 0x103434d863d0485 0xe7616a86ac8487 0x822127c0bf049d)) (q (w 0xa5c1c841cf839e 0x6560ca80508413 0x1e2a185c3850615 0x28c3944391851e) (w 0x199420d839a8743 0xea633b841c8737 0xebe12a83df0c99 0x1e643c780710011))))))) (q (q (q (q (q (q (w 0x5c159827e80e3 0x65c216868a802f 0xa2426e84fa832f 0x9415e81b705ae) (w 0xf441d787770de2 0xeb420683df04aa 0xc7a012c3f908d6 0x196a13fc78d0eb2)) (q (w 0x113417342b3822e 0x16dc32085a2857b 0x29c00442d78bba 0x5c1e54095812a) (w 0x163c0008590802f 0xb9e17b85f6814f 0x19920c4c2070311 0x17da0cec623033a))) (q (q (w 0x8a40b941bb8376 0xae609082b882e7 0x177210cc0a50431 0x56c03f42f783fe) (w 0x4cc33786d902e2 0xf741a081450fae 0xbcc17b84f90aee 0x141c189415b811e)) (q (w 0x1be432c856d018e 0x31e1958375081a 0xbd400581f302c5 0x16e432b85150cbe) (w 0xd3419182df0c0e 0x177c0ad85e082c7 0x2843ee43138bd2 0xebe08a857a8683)))) (q (q (q (w 0x8621d8c0c10011 0xdc3e385ed0156 0x10ec21c845d0cfe 0x173c23383dd08c6) (w 0x1d8410981ec8157 0x18d411a870300fa 0xed42b5856f036a 0xc3c11f87470352)) (q (w 0x17cc36782ff0506 0xdc2f7862f07e2 0x17e423584a10bba 0x1f2c2fa840d0936) (w 0x17cc0a280b2806f 0xdc1ee83df08ca 0x173c3e585f50bda 0x156431e8746806f))) (q (q (w 0x26c39685f30e06 0x103401b80a50026 0x12842ee87cb0bea 0x173c24d85f908d6) (w 0x2ac2bb40138aee 0x16342fb80138026 0x1e9201bc1fd03fe 0x19bc0b84097812e)) (q (w 0x53204dc1450fae 0x2ae1f58219088a 0x2941d0801109ed 0x53603e8278814b) (w 0x6720b8c09f01a5 0x12b413b419d86ea 0xfe415e855483db 0xd940c4847e8427))))) (q (q (q (q (w 0x1a0c4c46b088e 0x19c15682d90592 0x1e02b803b00d2 0x6ac03482ad00a1) (w 0x1dca028c17b037e 0x173a02bc10d0496 0x1f5c2e740678db2 0x5ee1a7860480d3)) (q (w 0x1be20d5c2050c2d 0x32432341bf84b2 0x8fe23586ae8193 0x9660978361074d) (w 0x1bca13bc76b0011 0xdf41cd42798dd2 0x154c28d85490c7a 0x117c2a5863506ca))) (q (q (w 0xa0e1a6832d0896 0x18f428d839b06c9 0x152c2a485530c6a 0xd4c223832908be) (w 0x51e0a387cc855b 0xaf61a683530b49 0xc52164c1f70b19 0x1d042fc42d98d92)) (q (w 0x1b2116c211045a 0x12a43ea86270046 0x1c0a011c32306ea 0x113c0ec406d8ac2) (w 0x113c22685fe83b3 0xc563b685ce861f 0x4962e780a90249 0x8a196c7af0199)))) (q (q (q (w 0x140407282f50016 0x15642af86310c7a 0x76416f834d089e 0x58a005c3750646) (w 0x113c1ba822704ae 0x15dc2f84023869a 0x1d742fc40e58f96 0xd7c09d83aa82c7)) (q (w 0x89e3b380088277 0x173a12bc3b108b5 0x2ec22d427984f2 0x9c07f425784ae) (w 0x93c253820b0012 0x82e09080bf0a7e 0x1c62015c02b0491 0x92633d80ab0eda))) (q (q (w 0xd9619f84df0579 0x8ac253800f04ed 0xe6e09586a5013a 0x24147802b0721) (w 0xe7a015c4a701a2 0xa3e08381310dbe 0xae18486a70055 0x2fc36f8063073d)) (q (w 0xa3c015853f007e 0xae1cd86650816 0x16dc09080bf0a7d 0x18cc015836d04ae) (w 0x15642b1863d0a36 0xdf402b402b89aa 0xd9401585f280af 0x115c0fa85cf0492)))))) (q (q (q (q (q (w 0x17e41f587cb01ca 0x115c0b1402b8eea 0x2c26a41638bba 0x17cc0728249869a) (w 0x294069425787d6 0x7d42e786730156 0x95c2f687cb0242 0x30a055c02b0bde)) (q (w 0x194404f80970ed2 0xcfc1a985a30256 0x17b405585b70616 0x3942f785f304ae) (w 0x17740b183eb0056 0xfc196402b8b1a 0xaa04bc11f0ebe 0x1332015c7cb00de))) (q (q (w 0xaa037c3570106 0x3a2015c7cb04c2 0x85426a40838212 0xb92055c46b09ae) (w 0xa72072c36f068a 0x7b2084c35d06ce 0x6a4055400d801a 0x11ac20683df04be)) (q (w 0x47e25087c68157 0x17720b1c1f30bba 0x58c23384a1006e 0x2ac01bc5f307e2) (w 0x15b4297856b0c6a 0xac2fa846b0df2 0x1d84006416386da 0xd8c1dc83570696)))) (q (q (q (w 0xeb422684d50d16 0x87c2f986cf07be 0xe241c6829d053e 0x8d40b185ef08b2) (w 0x15bc31586350a5e 0x11ac37c856b0ada 0xdb401585f50b46 0x1b4431f8702801b)) (q (w 0x3600685f882c7 0x4bc0f6c11b04b5 0x340fe85dd0942 0x8562fc802b0bea) (w 0x7cc2ee84a103d9 0x8542c68013025a 0xac2fc800d0bea 0x17b400085ee801b))) (q (q (w 0x856158834703db 0x4bc08d400d801a 0x7f403785dd0b46 0xecc01585f50d9e) (w 0x17e4235832705be 0x17d41bb85ed0002 0x8f212bc5ed0056 0x1dec20f84e90306)) (q (w 0xe2c11a82c30516 0x157c2b082bf0c7a 0xeb426a86450ab2 0xf7c1fc840d04aa) (w 0x1394279418388d6 0xd5401282c10586 0xbfc20683df0306 0x126c2ee85f904aa))))) (q (q (q (q (w 0xeb422983950942 0x9633e802b0bea 0xe9a0c1c5ed04ae 0xe1419f8357009a) (w 0x10341ca87770c8a 0x48c16b404d88d6 0x132096c135025a 0x94096806b059e)) (q (w 0x8542fc83df0d9e 0xecc22981830b1a 0x17b401585f5001a 0x4c31681d6804b) (w 0x9401b404d87e2 0x49c07485b6804b 0x168c2f9811b020e 0x128412c867f0f8e))) (q (q (w 0xac42fc81fd0bba 0xac2fa800d08ba 0x4d408d400d804a 0x17cc0eb80378942) (w 0x1634009804d064a 0xac2fa8025001a 0x96087839e801b 0x19142ac82d3071d)) (q (w 0x10341fc83df00fa 0xa8a026c46b075a 0x1341a883970752 0xf7c1d686d1082a) (w 0x762026c3f908d6 0xd3419782df018e 0x1034026406b88d6 0xc8c1a682f4809b)))) (q (q (q (w 0x8ac2e7407d85be 0x43e27f86d0818f 0x4b60a4822903c1 0x1a720a4c1590b9d) (w 0x18fc26a415987be 0x1e22026c44d009a 0x2a42e74183817e 0x27604e85ce8153)) (q (w 0x75e16983ff0c6d 0x173a0e9c1d30b9d 0x7942e7413f827e 0x79611085ce83c3) (w 0x173a10ac2290b9d 0x2442e741e783ce 0x28605085ce8123 0x173a0a1c1430b9d))) (q (q (w 0x7442e741dd83ba 0x5160a285ce83a3 0x53a0a5c14b0b9d 0x8e42e7414f83aa) (w 0x8a635085ce8443 0x173a115c3050b9d 0x1c642e7400f801e 0x8f635d85ce8473)) (q (w 0x173a12ac66b0b9d 0x1c542e742578dea 0x64e0c985ce84b7 0x173a130c70d0b9d) (w 0x6b42e74005800a 0x16e02d85ce835b 0x173a147c7310b9d 0x1ba42e7429f8f0e)))))))) (q (q (q (q (q (q (q (w 0xafe33685ce8547 0x173a160c6870b9d 0x1e9c2e7407980f2 0xb3e17e85ce8587) (w 0x173a16bc72f0b9d 0x129c2e742e58fa6 0xfe01f85ce85fb 0x173a04cc0990b9d)) (q (w 0x137c2e742ff8b4e 0x35e06b85ce860b 0x173a025c04b0b9d 0x2cc2e74325892a) (w 0xcb61b485ce8167 0x173a099c1330b9d 0x1d242e7434586fe 0x6860d085ce8697))) (q (q (w 0x173a0b9c1730b9d 0x5fc2e741e383c6 0x2b60ea80ac82ff 0x173a0eac2190b9d) (w 0x1a0c2e742198642 0xd563b885ce8643 0x173a04ac0950b9d 0x26c2e743418682)) (q (w 0xd7627b85ce8137 0x173a1b1c7cd0b9d 0x51c2e740a5814a 0xd9634085ce828f) (w 0x173a116c22d0b9d 0xe6c2e7420b8416 0x25e04b85ce86d3 0x173a1b7c5690b9d)))) (q (q (q (w 0xac300412d825a 0xce407143778c06 0xc461ba83108673 0x1baa0ebc35103ad) (w 0x7fc2f243518146 0xe2600085f886ff 0x7821c5c2050bd1 0x434399438f8876)) (q (w 0x86610c84648723 0x1cf21cbc38f08c5 0xc5a1cdc09f0d62 0x118c23383970872) (w 0xd3402643178ce2 0xea637d853e874f 0x1dac1cb80110089 0xbac14e43b181a6))) (q (q (w 0xdd420687c0853b 0x18f41ba874a85d7 0xdd415643b58c62 0xa8404284e0855b) (w 0xe22042c2f505f2 0x5d413440238046 0xb1c056831a82eb 0xba412c83a50602)) (q (w 0xbc2c8838d0af2 0x1d40fb82b10b32 0x166203ac49f06be 0x1d405380ad868e) (w 0x62c0f6425983f2 0x1d60fb807504b2 0x42f7818b0591 0x7dc053418b8bda))))) (q (q (q (q (w 0x7e415881de814f 0x7e40fb80ac83bf 0x2da053c1df014e 0x1d40538089026a) (w 0x1c940498112815b 0xb6c0ca829d0386 0x4ec1d583510552 0x88c11987270316)) (q (w 0x29c09a8089015a 0x15da03ac49f00ea 0x180a044c075064a 0x1d6c0c640a7840a) (w 0xa541e181a102e6 0x1d41af82c1087e 0x1d62bb85ed093e 0x1c0404480f70bed))) (q (q (w 0x2b60e982988113 0x13e205bc14303cd 0x17ba07bc3dd0266 0x603a80010112) (w 0x26a03ac7df0d15 0x2261f680690dae 0x26e15e817b0b61 0xf1a089c5670925)) (q (w 0x14c07d413387e2 0x80c3084053870e 0x12f41c7846301f7 0x1cf41d0801d062a) (w 0x17bc11c82e90ce2 0x79419c8078803b 0xb3c1518009018e 0x4ee33881830472)))) (q (q (q (w 0xcdc16b829506d5 0x4d4016802907aa 0x3043b580cf0ca2 0xb3c11c82af0ce2) (w 0x7414d85c882e7 0x4ec1d0827d097a 0x19c411c82e902e6 0x734308401d8bde)) (q (w 0x17c431d857682f7 0xbf4004418b8142 0x6320cac135031b 0x19e20c6c5ef0316) (w 0x3c40248047039e 0x156426184c100a6 0x11ac125847f0aca 0x19c071819b0662))) (q (q (w 0x41c06a821103ca 0xb5c17882ca808f 0x4c42c08357008e 0x1a4c09086530f86) (w 0x17f4225818d04a6 0x1a8c03c82990bf2 0x654004809103a6 0x762f7801d0316)) (q (w 0x19ec1b2826305f9 0x654004801d0c22 0x172200ec5ef0316 0x4d41ac4047828a) (w 0x17bc00e80c10be2 0x1262228290803b 0x14e04881d303c1 0x16da03cc215028d)))))) (q (q (q (q (q (w 0xe442d140d58506 0x24405640e38b6e 0x2b60a583628123 0x1c128805900a1) (w 0xee09880030076 0x145c34b80f708bd 0x14630e86df0746 0xc7403f808909f1)) (q (w 0x187436f8051042a 0x8b41be823680a3 0x166223846b0b6e 0x17b2078c3af0b45) (w 0xafc16140d581aa 0x26c04e80c70256 0x3de19f83950946 0xb32025c09d0095))) (q (q (w 0xa5405b80090182 0xd3c2d141458122 0x5741f941478bda 0x1e7c09f822902de) (w 0x12c0a3414b807a 0xe5414d80f7067e 0xa6c0a340f788ba 0x3de07b812b072a)) (q (w 0xa6c028844b0ce5 0x13e418e415d872a 0x1b7c0ae829f09ea 0xa5407b81070262) (w 0x62e1ca829b0c3a 0x57604e806302b9 0x117c2a9851b01c5 0xec03484f509f2)))) (q (q (q (w 0xa540ae81c504ce 0x2741ca829b0c3a 0xee04880a10012 0x662003c1c5000d) (w 0x4fc202825b002e 0x5e14a879f0296 0x1a427a80f100a1 0xec00380170cde)) (q (w 0x514050809d0012 0xe5414d80910316 0x352003c0f708ba 0x794034805f09f2) (w 0x17e422e84a30cde 0x5e1ca829b000e 0x17c138810700b1 0x187427c854d0422))) (q (q (w 0x14201dc3950536 0xa6c13881070262 0x18742a64051872a 0x84410a808900fe) (w 0xa6c00b803b00a2 0x11741ca84a301ee 0x73400385f9088e 0x17d2003c01d0bde)) (q (w 0x17dc2f9802b009a 0xee00e8007002f 0x17da028c53f0fc1 0x17bc003803b09e2) (w 0x17e43ba85f68077 0xee2f780070076 0xd3c2d7812b0095 0xe5414d87750c06))))) (q (q (q (q (w 0xda404d404b867e 0x1c2f7803b0096 0xee00e83950536 0x4ea003c0070bed) (w 0x14d40f8404b82e6 0xbf401f822680b3 0x18cc2db403f8262 0x18c1cf85130c7a)) (q (w 0x1da02fc6df0136 0x82c07f879f02fa 0xdb4096805f049a 0x9fc014844505de) (w 0x2406080d1004e 0xda42fc82fd07ea 0x74410740278096 0x6bc09681808053))) (q (q (w 0x38422280290062 0xcc3d0831b0832 0xdb414687ab006a 0x17e4015845900be) (w 0x12c01f83690eea 0x30412e82650242 0x19ec13183650012 0x1dd422c802707ea)) (q (w 0x9e01f802b0c5e 0xac31780ad07e9 0x82414981c68053 0x7741e58409052e) (w 0x98c12a83f50886 0x1e418a81830052 0x18bc01380030142 0x1c01587750cf6)))) (q (q (q (w 0x741ca85ef0076 0xb4024831e8007 0x95a003c0c1019e 0x7614a81210946) (w 0xbec21387390cad 0x8441ba83950376 0x17642d7811506a6 0x186c06380030242)) (q (w 0xc8c17d4027852a 0xc08a8027089e 0x31c2d783530422 0x160a013c2950c36) (w 0x8541268027003a 0xdd4327401d872a 0x48413b40278652 0x34a014c1210a76))) (q (q (w 0x3e0908029001e 0x17f42ff809b01ad 0x1e1406b85be8053 0x23c16e805d0136) (w 0xc242fd802905be 0x3cc07383048053 0xc01785ec805b 0xb5c3ae85f68063)) (q (w 0x17e400183890062 0x111416b82188063 0xac2fa40338696 0xee0a98430806b) (w 0xd4c2f6832305d5 0x16dc2d18033021a 0xce2fb8003006a 0x183401fc21f0b91))))))) (q (q (q (q (q (q (w 0x14bc0f880ab02a6 0x15ac2b686d30c6a 0x92c30781c90ae6 0xa4405a83850c4a) (w 0x18442d485bd0056 0xc416b80030066 0xa414d81cc8067 0xc01884790066)) (q (w 0xa414f81cc8053 0x2dc13b40298066 0xb2018c3650256 0x5609581e7002a) (w 0xc400a80ad04ed 0x4ac148836503a2 0x98414840158052 0xc184876b019a))) (q (q (w 0x3e0078015026a 0x1dac06980110011 0x16bc1a980568023 0x1dca00ac46b0b86) (w 0xa623585bb0136 0x14442e4829b0bf9 0xc2de861101f6 0xc60ad85f6805b)) (q (w 0x12f404c80a50fc1 0x12601885ec8067 0x15dc00184a10066 0xc601880028067) (w 0x4d431682b7072d 0x30c04c85ec8097 0x85418481670e42 0x1760d3806680af)))) (q (q (q (w 0xc2406180990091 0x5b4137824d0006 0x34c066805700ba 0x4d410a80030ed6) (w 0x15dc019804b0062 0x111c1bb4033801e 0x18d431e847f0df2 0xdd41ce85150a26)) (q (w 0x16942be82bd08d6 0xca41f4831c8093 0xe4c2e1404b888e 0xb5408a804b003a) (w 0xa542fc83530006 0x741018582803b 0x7410185ae803b 0x12414d81490b92))) (q (q (w 0x17e406382110006 0x5240bd401d852a 0x7600e85fd0536 0x1842025c3e9011d) (w 0x19bc2e4804b0762 0x16f43d9824d04de 0x3142d483570dce 0x85406382110006)) (q (w 0xcc00e844f03ca 0x12e00782950bf2 0x113c235800b08fd 0x74025834d0017) (w 0xa542fc82110006 0x156a00ec00f0066 0x113c184834d0b76 0x16a438d85bc8097))))) (q (q (q (q (w 0xb2025c44f0096 0xb62fe829b0292 0x10c0dd81490bd9 0xf9401d405781a6) (w 0xac0a48601035a 0x5202ec5c90006 0x31c02e82e70c9e 0x8ec03282950bf2)) (q (w 0x16c2dd813104ae 0xa200ac0030612 0xa6c2d281ad021a 0x12c0168057002a) (w 0x4c402d82570476 0xc184801d00ca 0xa542fc80c70422 0x17c200ac033001e))) (q (q (w 0xec2fa401d8066 0x11403281a30576 0x17243b580d30752 0xc2413185f90536) (w 0xcc251802b0006 0xa60078295002a 0xa415e800b0bd9 0xa542fc80c70422)) (q (w 0x2e001801d001e 0x1dac06980a50089 0x2c0078263012e 0xdec024401d802a) (w 0x11ac10880970dbe 0xa542fc800306ea 0x3c005801d018e 0xa419185ec8053)))) (q (q (q (w 0x1eba00ec003003a 0x5413187890682 0x7400582b9001e 0x19ca005c0330be2) (w 0x3e005800302b6 0x3c00580310bb1 0x19cc005400f8026 0xe240ec85f0802b)) (q (w 0x3c005807b058a 0x1722001c003002a 0x46c2d5400b807a 0x53403e400f8b5a) (w 0x20432f863509c6 0x43c143856b05a6 0xb7c22a86b90df2 0x22c1ba846b069a))) (q (q (w 0x17d4001832303b2 0x342f840158056 0x5600181f5002a 0x11742f8834d002d) (w 0xc0fa84f1001a 0xa006c0150bde 0x108c028401583ea 0xac09080bf049e)) (q (w 0xac05d8422802f 0x170401b85bc803b 0x5c2df40298056 0x1dd42fc401789e2) (w 0x341c485ef005b 0xc62a18486801b 0x5d2019c0390501 0xde24284070382)))))) (q (q (q (q (q (w 0x88c393814f0a1d 0x41401b84890462 0xd9c01983030146 0xc0ab87c70062) (w 0x10e421a849d005a 0x17b400a85f90eba 0x342f6402d801a 0x15ec36f8024801b)) (q (w 0x2e419f80430b6e 0x27c117830101a6 0xf142d1812b0ca2 0x146c21b8439041a) (w 0x15c410f83f10c6a 0xdd43ea85f30ad6 0xfdc206800d0006 0xe6a012c02d07f2))) (q (q (w 0x18d410685ab0256 0xba41be86d10ad6 0x942f784f1002e 0xb41fc800d0006) (w 0x13c4380860c804b 0xcfc06583aa8063 0x12cc10d85bf0dce 0x24c04f8009001e)) (q (w 0x118c39584390e7a 0xac30681350942 0x17bc006800308a2 0x3e01683f90062) (w 0x1b440b283830f7d 0xce206863d0516 0x114423f86e303b5 0x34c0c88072806f)))) (q (q (q (w 0x16a4328809f0022 0xdc108821b0f86 0x50401985590996 0x4cc1e281cb0272) (w 0xfc425084370872 0x17bc00787c7043e 0xffc20080250062 0x3400183f707f2)) (q (w 0x17ca007c02d08d6 0x9cc21c8159043e 0x3401683070602 0x4404f85a28023) (w 0x11f423d821b067e 0xb422885590a42 0x16fa008c00d0006 0x16f4014862d07e2))) (q (q (w 0xf43ea8655017a 0x28c03880090bde 0x3401682530126 0x16f408f873c804b) (w 0x33400480b905da 0x3143d987dd0ed6 0x13b418c4029801a 0x17bc22c801705d2)) (q (w 0x34012802906ea 0x18f4368836d0d36 0x11ac206800f0022 0x18f4145824b005a) (w 0xb4235800f0022 0x17dc006c035002a 0x97a007c00303f2 0x9241c4401187be))))) (q (q (q (w 0x5e10b81e2802b 0x1722012c4170351 0x6f42e4402987e2 0xc60b485c8805b) (w 0x1722019c0410b91 0x5ac2e440378286 0xee0b785c88073 0x37201ec15f07e9)) (q (w 0x342f340418666 0x6fa021c02b0b2e 0xa9a022c5710a66 0x8402a404985a2) (w 0x12e014862e8043 0x18f43b187350485 0x15613e823880a3 0x15e050803703cd))) (w 0x78202cc0590e25 0x1600281d3008e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980385985),(1,12953264180),(2,959348094355800104),(3,74356870853012241870020660),(5,84121834545192),(6,16711688345),(7,1581209),(8,1612345298226176079),(9,136904298405940),(10,55531847475285),(11,6567730009708702474301),(12,1843241),(13,8560320698774942154901),(14,136903627317395),(16,9961593105865477586959),(17,436896998315532316),(18,549496336056885295),(19,4612231011163414650942),(20,136904835899432),(21,2040039),(22,97318524297256),(23,139102516093015),(24,128104984256552),(25,84121834528808),(26,2039910),(27,90718635196456),(28,128104178720808),(29,792724804889280552),(30,128108541542441),(31,136905708314664),(32,10404337488229109555218),(33,136896043286552),(34,1927597822032199750),(35,125905154768936),(36,12986944727638216015903),(37,136904567349288),(38,4612149944720854581334),(39,1245249),(40,15237978961274326540350),(41,90170222338100),(42,8449577176787116400692),(43,846760851511083048),(44,272378244514577817671097958422),(48,1572889),(53,4612149942521160179737),(54,233104854523964),(55,309521886043736398337828691993),(58,549495786166796358),(65,4612140929820588744729),(66,462803294846883960126820074812068451696665),(67,33551012250551835888664620),(70,13577299091390355341329),(74,86321663098932),(75,716156463324733492),(77,1135023664799686749),(78,86321931657268),(80,84122639835188),(83,136353669611545),(84,117108525670452),(89,9113736533434378256436),(99,106115556941876),(100,19275773565373370295657770284702965782),(107,44734867556750793275801652),(108,389298647768720209674456344162082752798742),(114,29319808829440770737152022),(116,4612140929820655869981),(117,15200639593673986449444),(124,463926293265129510),(128,13134644787616005259300),(129,522478036491845691),(132,139103053717710),(133,4612176960270029504558),(137,4501501009324749226046),(140,12986944728738331893777),(141,9445602248436692607077),(146,959372834509135924),(158,85772108210197),(163,116558702321757),(173,123703179010133),(176,563006585048907817),(177,563006585048907836),(184,959354692097482888),(187,1657384043480096815),(188,19345063877848428137775132),(191,1153045212618285108),(196,7707625170970856638685789620125724),(199,139104865656919),(201,9445872512250003554356),(203,3800484194428276711455),(206,1720443783642538031),(207,1112516666678870180),(210,33249297399070480698712081),(213,136354743484441),(217,141303956119616),(220,123615026459538941398024208),(225,106115355779217),(234,8412674679791175106612),(235,37783211944479809859977248),(236,4612122915975593631764),(240,97867541938228),(243,103365100077108),(244,13577290084191100600337),(265,15054254600731650433105),(272,139100905775156),(274,83569393999959),(277,77682818922115705284493364),(282,3481969),(286,139100905914420),(287,4612208495364099522620),(290,13577299091390624178253),(291,25636487227),(301,124807187562548),(309,123323420545420914151653405),(316,7933059321779763331124),(327,990910129816969268),(328,103366039601204),(330,139101174472756),(338,15237474531177019400254),(341,108202919607636519708975187),(342,4612231011163414650909),(345,309521886338924840862033125405),(346,105563317805080),(356,1245237),(359,990910129816936500),(364,240188780772721991279255486486),(370,9187523500929902125108),(379,1572985),(383,135802303840308),(389,563005484933242911),(391,125358553669749),(392,15237479035876695269414),(393,9150598488138068787264),(395,1153058408099946548),(400,117110606028852),(406,139102516387892),(410,126035018123768025208995866),(413,107598678058756990325858372),(414,35062907538965853551067172),(418,139098758209588),(426,117107988676660),(429,64383048216109430539526196),(430,116009483796532),(439,990909030104014900),(441,103366958043227526810714191),(447,125357211459684),(452,8322211925),(453,136352327270425),(455,135800693096500),(459,1153058404811571252),(467,4612149944720854532181),(474,15237474528977929035798),(513,309521885785522518650746675232),(537,15532708012996233412658),(604,3350799),(608,3547421),(609,3547423),(610,220458121805900),(618,208915598712924),(640,3449173),(645,3514711),(653,3514721),(655,206716307021912),(659,3481957),(661,563006585048629286),(663,3449191),(679,210014103674911),(686,37782510954696409776373792),(717,9297843613625530097688),(772,196275644375143),(773,563006585048645692),(777,1026937825042530436),(790,136904768757953),(791,16712007895),(794,3416445),(796,2535603292888878138225495933952025),(798,3383679),(812,36876296218843253006073888),(819,210014908956737),(824,117108257234996),(829,17181909207),(830,17181909078),(837,196819494412358),(845,3383655),(863,2535603292888472287334577115463712),(872,210015110357086),(878,1139547611433074881),(879,9664471121),(886,716156463458951304),(888,4612172464368661545008),(896,136904298913985),(897,208915598712892),(898,210015110225951),(899,107598678076773038438522948),(900,25636356155),(911,16644571177),(925,179776191578188),(942,139104933036225),(945,210013633888318),(946,1720431689014452255),(951,20771540433842114880613154476613959702),(955,4501491999926404235344),(957,13134604257418516668452),(966,1108003719927685270),(970,210015110283329),(980,138554371571901),(985,869283245211238424),(1000,1720443784045273175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xcc01c80530011 0x149c03640398016 0x2c019800880a7 0x16e0db808c8067) (w 0xca02ec2750675 0x6a019c0d30172 0xc2ca401b84b6 0x1c13c405f8bca)) (q (w 0x18e16786710906 0x17aa032c02908c1 0x19e2ef85e3069a 0x163a034c40d0225) (w 0x3c164406d8b36 0x1772038c1f30bd2 0xb240388073801a 0x3043c6407183e6))) (q (q (w 0x142c1b940778012 0xa1403a80450856 0x8942f7404586ea 0xc440f7876280f3) (w 0x163203ec63d076a 0x342c3407380e6 0xcac2f8400d8b6a 0x1c60fc807080ff)) (q (w 0x20620883790921 0x17b2044c1c30ae9 0x42f8408b8712 0xe3c03b40018bba) (w 0xba43388047000a 0x1c7a002c07100aa 0xb3c08480050006 0x19ec22c8062800b)))) (q (q (q (w 0x1c4002805580e2 0xbc2f740058bf2 0x17da002c0050bf2 0x19c4023838f007e) (w 0x142ee81fb00e2 0x162c680710006 0x12c2fb402f840a 0xbe01785f680c7)) (q (w 0x1c414a82ff0db9 0x11c014806100ef 0x1c4002802f0bf2 0xbc1008004805f) (w 0xbe15a8598800b 0x6c406f81e90111 0xd0c13680f50216 0x2a4063811d067e))) (q (q (w 0x1c2411d85850312 0xab40ce80810946 0x11e41ca8375004e 0x161c2cc825308d6) (w 0x9e03880030e0a 0xc2ee81ff0bed 0x492044c58d00e2 0x8142fb408d80e2)) (q (w 0x1ea2044c089011f 0x10dc0cf83c704f6 0x11c014803f05fe 0x1c4044800508f2) (w 0x1c41b0836e800b 0x2460398088807f 0x24e04881fb0009 0x1604982010009))))) (q (q (q (q (w 0x24e03880030bb9 0x90401181170ab9 0xe241a6832306ea 0x1c400182f68047) (w 0x8c03940038b1a 0x6e00d81e68047 0x6a04cc0050bd9 0x17ba00dc071000a)) (q (w 0x2640fd83890096 0x7ec032409f8112 0x129401185ef08b2 0x27c23c8253072a) (w 0x6a04fc0890132 0x6e03880470052 0x7f4048c09f0121 0x31c11084a4813f))) (q (q (w 0xb8c02040a380e2 0x131404280ef097e 0x75c35f85a3027a 0x1594260832f018a) (w 0x113c23f855f0a02 0x4442d1404188d6 0x91c04083710082 0x156431e86d10a9e)) (q (w 0x17e4227846b08fe 0x28c2ee80770136 0x2641ca83b3081a 0x2cc032801b0422) (w 0x1c40028029008e 0x22404f802b0bea 0x6e04882010122 0x782020c1ff0c05)))) (q (q (q (w 0x1c4148407780e2 0x21603881e68103 0x282048c0710151 0x1c414a409980e2) (w 0x27e03882208137 0x8f2050c0710455 0x1c40c940a380e2 0x2a6038828e814b)) (q (w 0xbfa055c07105c9 0x1c406b40ad80e2 0x2de0388178816b 0xd12059c0710165) (w 0x1c40bf40b980e2 0x2f6038832c8177 0xd6a061c07103a9 0x1c419040c580e2))) (q (q (w 0x34603883548197 0xd72009c0710025 0x1c404b40d580e2 0x276038809c812f) (w 0x31a06bc0710ce1 0x1c404a40c780e2 0x3760388396812b 0x1a023c071008d)) (q (w 0x1c401b400780e2 0x37e0388316806f 0x15a01cc0710071 0x1c402f405780e2) (w 0x179c015831280bf 0x31e063808080e3 0x18a00dc01b0be1 0x12c2fb82050006)))))) (q (q (q (q (q (w 0x163400985f68007 0x600085f88027 0xd2417080db0669 0x163a025c4710702) (w 0xa031c0050126 0x18a001c01b0032 0x17bc2fb81ff02b6 0x6cc0324063811e)) (q (w 0xa400980b303fa 0x64023806308ba 0xe001801b000a 0x177a002c02d0075) (w 0x7f41c5401b8082 0xb6007858c8053 0xee00480370109 0xb2020c0cb01a2))) (q (q (w 0x25401d402d840a 0x11e04880c68077 0x18e04484a50cf9 0x2242f78055009d) (w 0x1a02ac0630bba 0x17ca003c459013a 0x1c02740658006 0x17bc04f80b90076)) (q (w 0x1e2ee808900c6 0x1cea01dc0bf0dd9 0x65c2b582890096 0x16dc1be80490eca) (w 0x17402d857b0076 0x14428985210a72 0xf7c1d6801f0182 0x7e08b8453081a)))) (q (q (q (w 0x16409b81510009 0x28c05780bf0392 0x15c06980cf00ee 0x7c0048099006e) (w 0x103403283df0482 0x168c02a81470bda 0x18bc01c801d000e 0x163404480630bde)) (q (w 0x7f4044802b0bea 0x17b2002c5f10bba 0x1341d3833f0152 0xac2f985f90bea) (w 0x132003c0890006 0x17e42fa85a306a6 0x22401580030be6 0x11643ae85f1000e))) (q (q (w 0x162f780050112 0xc015803d0c5d 0x162f78089000a 0x1e001837f0c2d) (w 0x2625c802101f9 0x177c03382df0191 0xdd403f80b103fa 0xc1878479000a)) (q (w 0x10e401b80c2803b 0x7e00184650156 0xb64103821d010d 0x1dbc201855d0cb2) (w 0xdd4088835301ca 0x184a010c44d08d6 0x2340488047006e 0x63c2fc40378006))))) (q (q (q (q (w 0xe2400d803b800a 0x1114062403d800a 0x8fc31a801709aa 0x17a43ca82410ad6) (w 0x113417983750652 0x4a40b8401787f2 0x46402085830016 0x8fc2d7851b0422)) (q (w 0x1e5412082b30ae2 0xfe400b82f70bd2 0xdd40178007089a 0xf4002802908d6) (w 0x54003400b8e3e 0x1e002800b0036 0x4e413980a101b9 0xa94290877b0e0e))) (q (q (w 0x1e401585f501ae 0x3642db400b8612 0x1b7c2d18017812e 0x9141868399036a) (w 0x1d40348011083e 0x17d40bb8375081a 0x1e405e802b01ae 0x15bc261852f046a)) (q (w 0x109433385730ada 0x9041ba83090016 0xc3400b857a8017 0x130c29780110d16) (w 0x14e42b9856d00b6 0x3e4152876302aa 0x45c1208375081a 0xac06b85a30bea)))) (q (q (q (w 0xfec1fe8079017a 0xf7c2ee83090016 0x140038065006a 0x460fd85dc8017) (w 0x22005c00b0bf1 0x33c13585b7015e 0x15ec01c8117012e 0x2f406b801f0b46)) (q (w 0x15cc28984c30b1a 0x11403e81a502aa 0xf7c20680f90ec6 0xd4120800506ea) (w 0x1c2fc80650bba 0x2600880610016 0x1c03080df0b19 0x260048479094a))) (q (q (w 0x24005c08b0009 0x7401185ec8023 0x440048007000a 0x1274052875c800f) (w 0xec00185f90136 0x8d40134009800e 0x15242a886350c7a 0xca428f83e70a96)) (q (w 0x3c129859900be 0x842d740118006 0x1fc01b8065040a 0x1c00480110162) (w 0x240088201000a 0x6e2008c005000e 0x156416a8213030a 0x941da87770de2))))))) (q (q (q (q (q (w 0x16b400bc16307be 0x6e1fc846b06ea 0x4e42fa83b501d5 0xfe431c801b011a) (w 0x11ac1ba8065089a 0x3c2c680b10056 0x3c2c6820104a6 0x24008858d00fe)) (q (w 0x26003800f000a 0x1f44021400b8016 0x156405a863d0b32 0xc8c0ec84d500f6) (w 0x94c02f858f00da 0x460018479001e 0x29a00dc0030355 0x2c008801b002a))) (q (q (w 0x6e00280070012 0xc2ff806b0c29 0x18040b08016803b 0x11ac1ba80b1002a) (w 0x6c015801d07f2 0x24005801100fe 0x17c4002800704a6 0x35c01980cc800b)) (q (w 0x3c2d040078246 0x7fc00940098b0a 0x1774005c1fd000a 0x4638085f6801f) (w 0x600283950001 0x3a009c02d001d 0x17bc00280130022 0x3a4076830a8023)))) (q (q (q (w 0x14c08040138022 0x20409c83dd0422 0x111406a827308ca 0x24401f83070872) (w 0x10ca00ac00506c2 0x157c0f5869b0556 0x182c0b1852b0ab2 0x4c0b140178e06)) (q (w 0x46a009c011070a 0x1c2c584a10f66 0x540048013001a 0x141ca805f0086) (w 0x42003c0030002 0x1134206846b002e 0x9a2004c3ad07be 0x4e4018877b0c12))) (q (q (w 0xfe40048211015a 0x18b42318065089a 0x14000800f0942 0x42006c00b0112) (w 0x2ec2e0400f8106 0x5425085ad001e 0x1c00686150bce 0x224015800b0002)) (q (w 0xcf2003c003000a 0x1bc05b8185030e 0xc9c20680250206 0xf7c1d6800905be) (w 0x17942ef807107f2 0x11ac0088309000a 0x16da001c003061e 0x4bc09385a30026))))) (q (w 0x17d400280650236 0x1403980030942 0x224003802b0002 0x280190016) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h36 h56 h63 h64 h91 h100 h108 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u28 (R u27 Z1402 27) 28),(R u56 Z2768 56),Z4117⟩,⟨Z469,(R (R Z1761 u97 97) u100 100),(R Z3184 u64 64),Z469⟩,⟨Z772,(R (R Z2166 u108 108) u122 122),Z3710,Z772⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u63 Z2398 63),Z3909,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z100 1),Z1527,(R (R u56 Z2884 56) u64 64),(R u1 Z100 1)⟩,⟨Z499,(R u37 Z1906 37),Z3309,Z499⟩,⟨Z809,(R Z2221 u108 108),Z3775,Z809⟩,⟨(R u85 Z1157 85),(R Z2460 u64 64),Z3946,(R u85 Z1157 85)⟩⟩,⟨⟨Z181,(R u63 (R u27 Z1560 27) 63),(R u121 Z2942 121),Z181⟩,⟨Z547,(R u37 Z1969 37),Z3458,Z547⟩,⟨Z922,Z2330,Z3833,Z922⟩,⟨Z1219,Z2580,Z3974,Z1219⟩⟩,⟨⟨Z345,Z1647,(R (R Z3100 u92 92) u122 122),Z345⟩,⟨(R Z666 u69 69),(R u57 Z2070 57),Z3635,(R Z666 u69 69)⟩,⟨Z990,Z2368,Z3877,Z990⟩,⟨(R (R Z1336 u92 92) u122 122),Z2651,Z4069,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1470,(R (R Z2803 u117 117) u120 120),Z4125⟩,⟨Z478,(R (R Z1787 u33 33) u36 36),(R Z3206 u122 122),Z478⟩,⟨Z778,Z2170,Z3721,Z778⟩,⟨(R u21 Z1085 21),Z2409,Z3923,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1537,(R u57 Z2923 57),(R u65 Z116 65)⟩,⟨Z504,(R u101 Z1933 101),Z3318,Z504⟩,⟨Z814,Z2229,Z3783,Z814⟩,⟨(R u85 Z1168 85),(R Z2486 u108 108),Z3952,(R u85 Z1168 85)⟩⟩,⟨⟨Z262,(R u63 (R u27 Z1571 27) 63),(R u57 Z2948 57),Z262⟩,⟨(R u28 Z577 28),(R u101 Z1986 101),Z3551,(R u28 Z577 28)⟩,⟨Z927,Z2336,Z3858,Z927⟩,⟨Z1235,(R Z2591 u122 122),(R (R Z4022 u36 36) u100 100),Z1235⟩⟩,⟨⟨Z404,(R Z1654 u92 92),Z3105,Z404⟩,⟨Z681,(R u121 Z2093 121),Z3645,Z681⟩,⟨Z1028,Z2374,Z3881,Z1028⟩,⟨(R u28 (R u27 Z1347 27) 28),(R u56 Z2665 56),Z4076,(R u28 (R u27 Z1347 27) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1500,(R u63 (R u56 Z2814 56) 63),Z4138⟩,⟨Z488,(R (R Z1813 u97 97) u100 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z488⟩,⟨Z790,(R Z2191 u59 59),Z3756,Z790⟩,⟨(R u85 Z1108 85),(R Z2432 u127 127),Z3930,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1541,(R u57 Z2927 57),(R u65 Z127 65)⟩,⟨(R u27 Z522 27),(R u101 Z1937 101),Z3328,(R u27 Z522 27)⟩,⟨Z820,Z2276,Z3789,Z820⟩,⟨Z1182,(R u121 Z2516 121),Z3959,Z1182⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1605 u91 91) u127 127),(R u57 Z2953 57),(R Z298 u69 69)⟩,⟨(R (R Z616 u92 92) u108 108),(R u56 Z2019 56),Z3579,(R (R Z616 u92 92) u108 108)⟩,⟨Z936,Z2343,Z3862,Z936⟩,⟨(R u121 Z1268 121),(R Z2616 u59 59),Z4039,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1658 u92 92),(R u63 (R u57 Z3117 57) 63),(R u65 Z434 65)⟩,⟨Z695,(R u121 Z2106 121),Z3663,Z695⟩,⟨(R Z1037 u92 92),(R u63 Z2385 63),Z3885,(R Z1037 u92 92)⟩,⟨(R (R u27 Z1367 27) u59 59),Z2688,(R (R Z4105 u36 36) u100 100),(R (R u27 Z1367 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1516,(R (R (R Z2853 u117 117) u120 120) u127 127),Z4146⟩,⟨Z495,(R u101 Z1891 101),(R u63 (R Z3237 u59 59) 63),Z495⟩,⟨Z797,(R Z2217 u108 108),Z3761,Z797⟩,⟨Z1128,Z2453,Z3937,Z1128⟩⟩,⟨⟨Z139,Z1545,(R u121 Z2937 121),Z139⟩,⟨Z539,(R u101 Z1941 101),Z3390,Z539⟩,⟨Z883,(R u101 Z2311 101),Z3826,Z883⟩,⟨Z1203,Z2563,Z3970,Z1203⟩⟩,⟨⟨Z332,(R Z1630 u64 64),(R u121 Z3028 121),Z332⟩,⟨Z621,(R (R Z2058 u100 100) u120 120),Z3614,Z621⟩,⟨Z968,Z2349,Z3873,Z968⟩,⟨(R u28 Z1300 28),Z2644,Z4047,(R u28 Z1300 28)⟩⟩,⟨⟨Z455,(R (R Z1735 u33 33) u36 36),Z3158,Z455⟩,⟨Z747,Z2140,Z3670,Z747⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u63 Z2390 63),Z3897,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R u56 Z2764 56),(R (R Z4112 u36 36) u100 100),(R u28 (R u27 Z1398 27) 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 (R u27 Z1403 27) 28),Z2770,Z4121⟩,⟨Z472,Z1765,Z3200,Z472⟩,⟨Z774,(R (R Z2167 u108 108) u122 122),Z3716,Z774⟩,⟨(R u21 Z1077 21),(R u63 Z2399 63),Z3915,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1530,(R (R u56 Z2885 56) u64 64),(R u1 Z103 1)⟩,⟨Z500,(R u37 Z1911 37),(R (R Z3311 u120 120) u127 127),Z500⟩,⟨Z810,Z2224,Z3776,Z810⟩,⟨(R u85 Z1158 85),(R Z2461 u64 64),(R (R Z3949 u36 36) u100 100),(R u85 Z1158 85)⟩⟩,⟨⟨Z184,(R u63 Z1562 63),(R u121 Z2943 121),Z184⟩,⟨(R Z564 u91 91),(R u37 Z1970 37),Z3467,(R Z564 u91 91)⟩,⟨Z923,Z2332,Z3835,Z923⟩,⟨Z1222,Z2583,Z3978,Z1222⟩⟩,⟨⟨(R Z348 u69 69),Z1648,(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z348 u69 69)⟩,⟨(R Z668 u69 69),(R u57 Z2074 57),Z3641,(R Z668 u69 69)⟩,⟨Z1018,Z2369,Z3878,Z1018⟩,⟨(R (R Z1337 u92 92) u122 122),(R u56 Z2652 56),Z4070,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1481 85),Z2806,Z4131⟩,⟨Z479,(R (R Z1788 u33 33) u36 36),(R Z3207 u122 122),Z479⟩,⟨Z780,Z2175,Z3722,Z780⟩,⟨(R u85 Z1103 85),Z2412,Z3925,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1538,(R u57 Z2924 57),(R u65 Z117 65)⟩,⟨Z505,(R u101 Z1934 101),Z3321,Z505⟩,⟨Z815,Z2230,Z3784,Z815⟩,⟨(R u85 Z1169 85),(R Z2487 u108 108),Z3953,(R u85 Z1169 85)⟩⟩,⟨⟨Z287,(R u63 (R u27 Z1572 27) 63),(R u57 Z2949 57),Z287⟩,⟨(R Z612 u92 92),(R u101 Z1995 101),Z3563,(R Z612 u92 92)⟩,⟨Z929,Z2339,Z3859,Z929⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2592 u122 122),Z4025,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z406,(R Z1655 u92 92),(R u63 (R u57 Z3106 57) 63),Z406⟩,⟨Z683,(R u121 Z2096 121),Z3649,Z683⟩,⟨Z1031,Z2379,Z3882,Z1031⟩,⟨(R u27 Z1352 27),Z2675,Z4077,(R u27 Z1352 27)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1504,(R u63 (R u56 Z2815 56) 63),Z4139⟩,⟨Z489,(R (R Z1814 u97 97) u100 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z489⟩,⟨Z791,(R Z2193 u59 59),Z3758,Z791⟩,⟨(R u85 Z1109 85),(R Z2434 u127 127),Z3931,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1542,(R (R u57 Z2929 57) u59 59),(R u65 Z128 65)⟩,⟨(R u27 Z528 27),(R u101 Z1938 101),Z3331,(R u27 Z528 27)⟩,⟨Z821,(R u37 Z2294 37),Z3791,Z821⟩,⟨(R u56 Z1191 56),Z2541,Z3964,(R u56 Z1191 56)⟩⟩,⟨⟨Z309,Z1606,(R u57 Z2954 57),Z309⟩,⟨(R (R Z617 u92 92) u108 108),(R u56 Z2025 56),Z3589,(R (R Z617 u92 92) u108 108)⟩,⟨(R u27 Z945 27),Z2345,Z3863,(R u27 Z945 27)⟩,⟨(R u121 Z1271 121),Z2630,Z4041,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z443 65),Z1712,(R u63 (R u57 Z3118 57) 63),(R u65 Z443 65)⟩,⟨Z718,Z2117,Z3665,Z718⟩,⟨(R Z1039 u92 92),Z2387,Z3886,(R Z1039 u92 92)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R (R Z2694 u100 100) u120 120),(R (R Z4106 u36 36) u100 100),(R u28 (R u27 Z1395 27) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1519,(R u56 Z2862 56),Z4165⟩,⟨Z496,(R u101 Z1895 101),Z3302,Z496⟩,⟨Z804,(R Z2218 u108 108),Z3762,Z804⟩,⟨Z1129,(R Z2456 u64 64),Z3938,Z1129⟩⟩,⟨⟨Z172,Z1553,(R u121 Z2938 121),Z172⟩,⟨Z542,Z1958,Z3410,Z542⟩,⟨Z901,(R u101 Z2317 101),Z3827,Z901⟩,⟨Z1213,Z2565,Z3971,Z1213⟩⟩,⟨⟨Z334,Z1635,(R u121 Z3039 121),Z334⟩,⟨Z622,(R (R Z2060 u100 100) u120 120),Z3619,Z622⟩,⟨Z969,Z2358,Z3874,Z969⟩,⟨Z1313,Z2646,Z4048,Z1313⟩⟩,⟨⟨Z459,Z1755,(R Z3179 u64 64),Z459⟩,⟨Z748,Z2142,Z3689,Z748⟩,⟨(R u85 Z1060 85),Z2391,(R (R Z3906 u36 36) u100 100),(R u85 Z1060 85)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R u56 Z2765 56),Z4114,(R u28 (R u27 Z1399 27) 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u28 (R u27 Z1404 27) 28),Z2797,Z4122⟩,⟨Z474,Z1782,Z3204,Z474⟩,⟨Z775,(R Z2168 u122 122),Z3718,Z775⟩,⟨(R u21 Z1078 21),(R u63 Z2401 63),Z3918,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1532,(R u57 Z2915 57),(R u1 Z104 1)⟩,⟨Z501,(R u37 Z1913 37),(R (R Z3314 u120 120) u127 127),Z501⟩,⟨Z811,Z2226,Z3778,Z811⟩,⟨(R u85 Z1159 85),(R Z2482 u108 108),Z3950,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u63 Z1563 63),(R u121 Z2944 121),(R Z190 u100 100)⟩,⟨Z565,(R u37 Z1974 37),Z3517,Z565⟩,⟨Z924,Z2333,Z3837,Z924⟩,⟨Z1225,(R Z2588 u122 122),Z3979,Z1225⟩⟩,⟨⟨Z353,Z1652,(R (R (R Z3102 u92 92) u108 108) u122 122),Z353⟩,⟨(R Z669 u69 69),(R u57 Z2076 57),Z3642,(R Z669 u69 69)⟩,⟨Z1019,Z2371,Z3879,Z1019⟩,⟨(R (R Z1338 u92 92) u122 122),(R u56 Z2654 56),Z4071,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1487 85),(R u63 (R u56 Z2811 56) 63),Z4133⟩,⟨Z480,Z1809,(R Z3209 u122 122),Z480⟩,⟨Z781,Z2179,Z3724,Z781⟩,⟨(R u85 Z1106 85),Z2413,(R (R Z3928 u36 36) u100 100),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1539,(R u57 Z2925 57),(R u65 Z118 65)⟩,⟨Z506,(R u101 Z1935 101),Z3325,Z506⟩,⟨Z816,Z2235,Z3786,Z816⟩,⟨(R u85 Z1170 85),(R u57 Z2490 57),Z3954,(R u85 Z1170 85)⟩⟩,⟨⟨Z288,Z1582,(R u57 Z2951 57),Z288⟩,⟨(R (R Z614 u92 92) u108 108),(R u101 Z1996 101),Z3570,(R (R Z614 u92 92) u108 108)⟩,⟨(R Z932 u81 81),Z2341,Z3860,(R Z932 u81 81)⟩,⟨(R u57 Z1245 57),Z2606,Z4035,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1656,(R u57 Z3111 57),(R u1 Z408 1)⟩,⟨Z687,(R u121 Z2100 121),Z3651,Z687⟩,⟨Z1034,Z2382,Z3883,Z1034⟩,⟨(R u27 Z1353 27),Z2677,(R (R Z4103 u36 36) u100 100),(R u27 Z1353 27)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1510,(R u63 Z2823 63),Z4141⟩,⟨Z491,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z491⟩,⟨Z792,(R Z2195 u59 59),Z3759,Z792⟩,⟨(R u85 Z1110 85),Z2435,Z3932,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1543,(R u121 Z2935 121),(R u65 Z129 65)⟩,⟨(R u27 Z531 27),(R u101 Z1939 101),Z3339,(R u27 Z531 27)⟩,⟨Z822,Z2299,Z3792,Z822⟩,⟨(R u56 Z1197 56),Z2547,Z3966,(R u56 Z1197 56)⟩⟩,⟨⟨(R Z323 u5 5),Z1608,(R u57 Z2956 57),(R Z323 u5 5)⟩,⟨Z618,(R u56 Z2031 56),Z3598,Z618⟩,⟨(R u27 Z954 27),Z2346,Z3866,(R u27 Z954 27)⟩,⟨Z1288,Z2641,Z4042,Z1288⟩⟩,⟨⟨(R u65 Z446 65),Z1729,(R u121 Z3137 121),(R u65 Z446 65)⟩,⟨Z720,Z2138,Z3666,Z720⟩,⟨(R Z1040 u92 92),(R u63 Z2388 63),Z3895,(R Z1040 u92 92)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R (R Z2696 u100 100) u120 120),(R (R Z4107 u36 36) u100 100),(R u28 (R u27 Z1396 27) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1520,(R (R u56 Z2880 56) u64 64),(R u65 Z71 65)⟩,⟨Z497,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3303,Z497⟩,⟨Z806,(R Z2219 u108 108),Z3763,Z806⟩,⟨(R u21 Z1144 21),(R Z2458 u64 64),Z3940,(R u21 Z1144 21)⟩⟩,⟨⟨Z175,(R u63 Z1557 63),(R u121 Z2940 121),Z175⟩,⟨Z543,(R u37 Z1959 37),Z3412,Z543⟩,⟨Z903,(R u101 Z2320 101),Z3829,Z903⟩,⟨Z1214,Z2567,Z3972,Z1214⟩⟩,⟨⟨Z343,Z1642,Z3052,Z343⟩,⟨(R Z644 u5 5),Z2064,Z3620,(R Z644 u5 5)⟩,⟨Z972,Z2361,Z3875,Z972⟩,⟨Z1319,Z2647,(R (R Z4067 u36 36) u100 100),Z1319⟩⟩,⟨⟨Z465,Z1758,(R Z3180 u64 64),Z465⟩,⟨Z749,Z2143,Z3707,Z749⟩,⟨(R u85 Z1062 85),(R u63 Z2392 63),Z3907,(R u85 Z1062 85)⟩,⟨(R u28 (R u27 Z1400 27) 28),(R u56 Z2766 56),Z4115,(R u28 (R u27 Z1400 27) 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1449 21),(R (R Z2802 u117 117) u120 120),Z4124⟩,⟨Z477,Z1785,(R Z3205 u122 122),Z477⟩,⟨Z777,(R (R Z2169 u108 108) u122 122),Z3719,Z777⟩,⟨(R u21 Z1081 21),(R u63 Z2402 63),Z3919,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1533,(R u57 Z2917 57),(R u65 Z115 65)⟩,⟨Z502,(R u101 Z1932 101),Z3317,Z502⟩,⟨Z813,Z2227,Z3780,Z813⟩,⟨(R u85 Z1166 85),(R Z2484 u108 108),Z3951,(R u85 Z1166 85)⟩⟩,⟨⟨Z261,(R u63 (R u27 Z1566 27) 63),(R u57 Z2947 57),Z261⟩,⟨Z566,(R u101 Z1985 101),Z3524,Z566⟩,⟨Z926,Z2335,Z3854,Z926⟩,⟨(R Z1231 u120 120),(R Z2589 u122 122),Z4017,(R Z1231 u120 120)⟩⟩,⟨⟨Z400,(R Z1653 u92 92),(R (R (R Z3104 u92 92) u108 108) u122 122),Z400⟩,⟨(R Z670 u69 69),(R u57 Z2080 57),Z3644,(R Z670 u69 69)⟩,⟨Z1027,Z2372,Z3880,Z1027⟩,⟨(R (R Z1340 u92 92) u122 122),(R u56 Z2658 56),Z4072,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1496,(R u56 Z2812 56),Z4134⟩,⟨Z486,Z1811,(R Z3210 u122 122),Z486⟩,⟨Z786,Z2181,Z3735,Z786⟩,⟨(R u85 Z1107 85),Z2415,Z3929,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1540,(R u57 Z2926 57),(R u65 Z125 65)⟩,⟨Z512,(R u101 Z1936 101),Z3327,Z512⟩,⟨Z819,Z2236,Z3787,Z819⟩,⟨Z1180,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3958,Z1180⟩⟩,⟨⟨(R Z296 u69 69),Z1587,(R u57 Z2952 57),(R Z296 u69 69)⟩,⟨(R (R Z615 u92 92) u108 108),Z2011,Z3577,(R (R Z615 u92 92) u108 108)⟩,⟨(R Z934 u81 81),Z2342,Z3861,(R Z934 u81 81)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2615 u59 59),(R (R Z4038 u36 36) u100 100),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z429,(R Z1657 u92 92),(R u57 Z3112 57),Z429⟩,⟨Z694,(R u121 Z2102 121),Z3661,Z694⟩,⟨(R Z1036 u92 92),Z2383,Z3884,(R Z1036 u92 92)⟩,⟨(R u27 Z1358 27),Z2682,(R (R Z4104 u36 36) u100 100),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1513,(R u63 Z2824 63),Z4145⟩,⟨Z492,(R u101 Z1889 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z492⟩,⟨Z793,(R Z2196 u59 59),Z3760,Z793⟩,⟨(R u85 Z1111 85),Z2437,Z3933,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1544,(R u121 Z2936 121),(R u65 Z130 65)⟩,⟨(R u27 Z532 27),(R u101 Z1940 101),Z3341,(R u27 Z532 27)⟩,⟨Z827,(R u101 Z2304 101),Z3823,Z827⟩,⟨(R u56 Z1202 56),Z2562,(R (R Z3969 u36 36) u100 100),(R u56 Z1202 56)⟩⟩,⟨⟨Z331,(R u28 Z1618 28),(R u121 Z3027 121),Z331⟩,⟨Z619,(R Z2033 u36 36),Z3613,Z619⟩,⟨(R u27 Z956 27),Z2348,Z3868,(R u27 Z956 27)⟩,⟨Z1294,Z2642,Z4043,Z1294⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1734 u33 33) u36 36),(R u121 Z3138 121),(R u65 Z450 65)⟩,⟨Z723,Z2139,Z3668,Z723⟩,⟨(R Z1041 u92 92),Z2389,Z3896,(R Z1041 u92 92)⟩,⟨(R u28 (R u27 Z1397 27) 28),Z2753,(R (R Z4111 u36 36) u100 100),(R u28 (R u27 Z1397 27) 28)⟩⟩⟩,⟨⟨⟨Z88,Z1521,(R (R u56 Z2881 56) u64 64),Z88⟩,⟨Z498,Z1905,Z3306,Z498⟩,⟨Z808,(R Z2220 u108 108),Z3773,Z808⟩,⟨(R u85 Z1156 85),(R Z2459 u64 64),Z3944,(R u85 Z1156 85)⟩⟩,⟨⟨Z178,(R u27 Z1559 27),(R u121 Z2941 121),Z178⟩,⟨Z545,(R u37 Z1961 37),Z3446,Z545⟩,⟨Z920,Z2329,Z3830,Z920⟩,⟨Z1216,Z2579,Z3973,Z1216⟩⟩,⟨⟨Z344,Z1646,(R (R Z3073 u59 59) u64 64),Z344⟩,⟨Z647,(R u57 Z2067 57),Z3632,Z647⟩,⟨Z989,Z2367,Z3876,Z989⟩,⟨Z1331,(R u56 Z2648 56),Z4068,Z1331⟩⟩,⟨⟨Z466,(R (R Z1760 u97 97) u100 100),(R Z3181 u64 64),Z466⟩,⟨Z771,(R (R Z2164 u108 108) u122 122),Z3708,Z771⟩,⟨(R u85 Z1066 85),(R u63 Z2394 63),Z3908,(R u85 Z1066 85)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R u56 Z2767 56),Z4116,(R u28 (R u27 Z1401 27) 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
