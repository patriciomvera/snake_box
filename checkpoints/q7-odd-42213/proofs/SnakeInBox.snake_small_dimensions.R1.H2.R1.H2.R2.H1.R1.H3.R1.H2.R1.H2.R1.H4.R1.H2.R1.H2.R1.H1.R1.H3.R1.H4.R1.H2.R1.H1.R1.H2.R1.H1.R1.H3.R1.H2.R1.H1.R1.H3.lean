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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 116557896908816) (lf 286727) (lf 286727)) (lf 1044928033423917192) (lf 6510223439) (lf 1007733)) (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (lf 33538661834789) (lf 6510288981) (lf 1139548160517701820)) (node (node (lf 5838659603) (lf 15033983072) (lf 5838659603) (lf 5838659603)) (lf 68723570745373) (lf 6510338135) (lf 3473717)) (node (lf 12953313425) (lf 5839052807) (lf 7047274597) (lf 3309923))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 5704933395) (lf 1859795)) (node (node (lf 82814444134824463330082835) (lf 1925155) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 516119) (lf 14967087323) (lf 3187075)) (node (node (lf 1677893641) (lf 14227955796) (lf 1677893641) (lf 1677893641)) (lf 1564735) (lf 1843297) (lf 3408193)) (node (lf 319523) (lf 5973352517) (lf 860201) (lf 3342701))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 102762974726248130400518164) (lf 16577781975)) (node (node (lf 46732801155093) (lf 11275165736) (lf 46732801155093) (lf 46732801155093)) (lf 4362510377) (lf 53332555767885) (lf 3178773)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953575613) (lf 8634112179769926238370) (lf 3260747)) (node (lf 125905692598437) (lf 1925339) (lf 2056427) (lf 3408249))) (node (node (node (lf 2751602697) (lf 10603749406) (lf 2751602697) (lf 2751602697)) (lf 4362477585) (lf 12617996332616565440534) (lf 16980598971)) (node (node (lf 117110136316053) (lf 12885450816) (lf 117110136316053) (lf 117110136316053)) (lf 16845856923) (lf 139103053766813) (lf 3178789)) (node (lf 14832607389) (lf 1613893) (lf 1062975421309026468) (lf 3490135)) (node (lf 127005338427527) (lf 5436465223) (lf 7449927759) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 126453501706256) (lf 1204357) (lf 1204357)) (lf 483373) (lf 663629) (lf 1007699)) (node (node (lf 113809185431687) (lf 1597603) (lf 113809185431687) (lf 113809185431687)) (lf 4094074901) (lf 5973385241) (lf 210014908956734)) (node (node (lf 84023517438318590189256710) (lf 15436636262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139101174472891) (lf 6376087639) (lf 3473719)) (node (lf 12953297049) (lf 98531217821735768159698950) (lf 8121032807) (lf 3424613))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 14698586323) (lf 8389599349)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 4228177943) (lf 16846151899) (lf 3326211)) (node (node (lf 84122707067016) (lf 123159664394326) (lf 84122707067016) (lf 84122707067016)) (lf 4362592287) (lf 1585320401457348688) (lf 3547567)) (node (lf 1368227) (lf 12101532535097922191368) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 120960574963860) (lf 140754200477928)) (node (node (lf 83417800140907063963435012) (lf 105565196386356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362412057) (lf 53332555702301) (lf 3408153)) (node (node (lf 1286173) (lf 136354743648356) (lf 1286173) (lf 1286173)) (lf 17248559293) (lf 107598678076773038304280612) (lf 3359055)) (node (lf 125906229502117) (lf 6241755205) (lf 7315693613) (lf 3506553))) (node (node (node (lf 92918464454791) (lf 123155906297886) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766697) (lf 1108003719927611542) (lf 14020088513050675347548)) (node (node (lf 117110136283269) (lf 123158187999296) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311931) (lf 139103322218701) (lf 3211559)) (node (lf 10551960982613777399822) (lf 5704818693) (lf 13208364209916567371814) (lf 3490139)) (node (lf 26940786663461) (lf 7449731143) (lf 7449927759) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 6510223377) (lf 679987)) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (lf 99517816152213) (lf 8120901657) (lf 141304224751809)) (node (node (lf 118208171548823) (lf 16643981379) (lf 118208171548823) (lf 118208171548823)) (lf 106115557138589) (lf 6375989279) (lf 3309881)) (node (lf 15101075613) (lf 127008023044231) (lf 7047274537) (lf 3359079))) (node (node (node (lf 13221666949) (lf 136349643374616) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 1744981) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 105564391079976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 434201) (lf 9224371956933029675162) (lf 3482023)) (node (node (lf 50029859676187) (lf 15772336214) (lf 50029859676187) (lf 50029859676187)) (lf 516127) (lf 15101321437) (lf 3375433)) (node (lf 55528894308389) (lf 1695949) (lf 136355080077480) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 15771861020) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 1761367) (lf 17181909224)) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (lf 1531963) (lf 68725718556701) (lf 3277083)) (node (node (lf 10478164998020038606868) (lf 136354877866086) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 565315) (lf 125909316706469) (lf 3424597)) (node (lf 1368103) (lf 7315496973) (lf 68726792429613) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 15771877406) (lf 92919001391241) (lf 92919001391241)) (lf 434227) (lf 5973401685) (lf 14020088509751603462204)) (node (node (lf 1237015) (lf 15772155968) (lf 1237015) (lf 1237015)) (lf 35738221977629) (lf 139103053717661) (lf 3244331)) (node (lf 12819095703) (lf 125908377247941) (lf 128108608413863) (lf 3408225)) (node (lf 2751766537) (lf 100949364644900102929432590) (lf 131407344681134) (lf 86871082516496)))) (node (node (node (node (lf 873787397950718084) (lf 92369177608216) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 114912791199888) (lf 2023635)) (node (node (lf 7674638247921714299016) (lf 15302156388) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 99517749035156) (lf 8255152219) (lf 1157563659344150720)) (node (node (lf 711652314142883974) (lf 117661971955796) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996946589) (lf 122610245099679) (lf 3178813)) (node (lf 15101075601) (lf 5973270597) (lf 8121032805) (lf 3506535))) (node (node (node (lf 4764803079) (lf 10940022812) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 102762089264516544363790356) (lf 7852564533)) (node (node (lf 46731190509587) (lf 117659019165736) (lf 46731190509587) (lf 46731190509587)) (lf 991297) (lf 53332555816989) (lf 3293449)) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (lf 1581121) (lf 1859683) (lf 3490121)) (node (lf 55528894275589) (lf 1695939) (lf 1007723) (lf 3473779))) (node (node (node (lf 2751537159) (lf 10940039198) (lf 2751537159) (lf 2751537159)) (lf 3288703017) (lf 12617996333166656897094) (lf 8389615675)) (node (node (lf 99516339658901) (lf 12080472116) (lf 99516339658901) (lf 99516339658901)) (lf 94905178124558541550665754) (lf 123709890978005) (lf 3522845)) (node (node (lf 12684861595) (lf 16912449643) (lf 12684861595) (lf 12684861595)) (lf 1614019) (lf 130307497435301) (lf 3359063)) (node (lf 88859811084653856798556166) (lf 14832738501) (lf 1067481769849749676) (lf 3473789))) (node (node (node (lf 9887797121270329483268) (lf 11275624488) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550840499) (lf 66526963769431) (lf 139104127525053)) (node (node (lf 1677910023) (lf 14228676692) (lf 1677910023) (lf 1677910023)) (lf 68723839311901) (lf 1826911) (lf 3178801)) (node (lf 15100797085) (lf 1630279) (lf 9076843046387410583718) (lf 3514795)) (node (lf 128104984289445) (lf 16040714439) (lf 1657385143260479568) (lf 98965710602256))))) (node (node (node (node (node (lf 286739) (lf 117657408552976) (lf 286739) (lf 286739)) (lf 1044931881915957384) (lf 663631) (lf 958563)) (node (node (lf 43432789811215) (lf 548899) (lf 43432789811215) (lf 43432789811215)) (lf 33538661834773) (lf 66526963769429) (lf 1153060608667254972)) (node (node (lf 2080563207) (lf 15301640259) (lf 2080563207) (lf 2080563207)) (lf 95507501207548606221221916) (lf 53332690001951) (lf 3506485)) (node (lf 15100797073) (lf 6912794631) (lf 66527500755045) (lf 3342691))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 6107619411) (lf 1859763)) (node (node (lf 10134659219) (lf 1335403) (lf 10134659219) (lf 10134659219)) (lf 319511) (lf 16846135515) (lf 3227907)) (node (node (lf 10330573011789929414664) (lf 15772319828) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4362592315) (lf 12986944728738600517712) (lf 3473729)) (node (lf 417827) (lf 12101532535098593296452) (lf 8121032745) (lf 3285391))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 121510330785989) (lf 2039929)) (node (node (lf 46731190509573) (lf 15771959336) (lf 46731190509573) (lf 46731190509573)) (lf 4362510361) (lf 68725987057749) (lf 3227925)) (node (node (lf 981886983952629915) (lf 126459138850916) (lf 981886983952629915) (lf 981886983952629915)) (lf 17248559295) (lf 1876069) (lf 3293515)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 1941613) (lf 3424633))) (node (node (node (lf 2751668233) (lf 13087522846) (lf 2751668233) (lf 2751668233)) (lf 91880723694654925561987088) (lf 1108007568553951430) (lf 1135045110511911098)) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (lf 9224227824150620029082) (lf 123709890928845) (lf 3227941)) (node (lf 1302559) (lf 5704884293) (lf 1062977070777794724) (lf 3539287)) (node (lf 783718705347707014) (lf 6376005711) (lf 7449927727) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 15771762704) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 6510223437) (lf 1007667)) (node (node (lf 96217938911367) (lf 14227767331) (lf 96217938911367) (lf 96217938911367)) (lf 3557072917) (lf 8120967257) (lf 210014103650366)) (node (node (lf 87421443301523) (lf 1925187) (lf 87421443301523) (lf 87421443301523)) (lf 103916399665309) (lf 6376087583) (lf 3506487)) (node (lf 15100780697) (lf 127008023109831) (lf 860263) (lf 3457381))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 14295916691) (lf 8121131109)) (node (node (lf 12013723795) (lf 16912449571) (lf 12013723795) (lf 12013723795)) (lf 1396149972701069334) (lf 14967070875) (lf 3350935)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (lf 516155) (lf 1585320401457315920) (lf 3162439)) (node (lf 1466531) (lf 12101532535098593296392) (lf 136904835899561) (lf 3457393))) (node (node (node (lf 11208417415) (lf 125354795368476) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 117112082825364) (lf 140754200477928)) (node (node (lf 86321931657363) (lf 12080144436) (lf 86321931657363) (lf 86321931657363)) (lf 8120705049) (lf 68725987057693) (lf 3473689)) (node (node (lf 33537051025429) (lf 138553766936676) (lf 33537051025429) (lf 33537051025429)) (lf 17248559281) (lf 107598382910851810972958756) (lf 3490127)) (node (lf 125906229436549) (lf 7315497029) (lf 8389501005) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 125354929586206) (lf 92919001325703) (lf 92919001325703)) (lf 97318390276241) (lf 1108007568553853078) (lf 14020088513050675347516)) (node (node (lf 6641530511650192507012) (lf 125357211287616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33539064504349) (lf 139103322218653) (lf 3227943)) (node (lf 10551960982613777367054) (lf 6778560517) (lf 13208337187768711561254) (lf 3277149)) (node (lf 22542605918217) (lf 5302181903) (lf 7449927727) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 86871619387416) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 663569) (lf 13651140117477859147826)) (node (node (lf 26939175854089) (lf 15033172003) (lf 26939175854089) (lf 26939175854089)) (lf 103915996881045) (lf 1794139) (lf 141304224555201)) (node (node (lf 118207768879239) (lf 16644595832) (lf 118207768879239) (lf 118207768879239)) (lf 139101174472885) (lf 123710025195735) (lf 3326265)) (node (lf 12953264273) (lf 963883583311200390) (lf 8121032805) (lf 3408231))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 51132995510293) (lf 8389566549)) (node (node (lf 1220629) (lf 11274838056) (lf 1220629) (lf 1220629)) (lf 991285) (lf 1810525) (lf 3547567)) (node (node (lf 10404224882845128286226) (lf 136353804124246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105565935583390) (lf 17248821471) (lf 3408201)) (node (lf 55528088969221) (lf 1679555) (lf 893035) (lf 3359091))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 52232775721043) (lf 2056315)) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (lf 4228358203) (lf 68725718491165) (lf 3293467)) (node (node (lf 10478164998020038606860) (lf 138553901154406) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 581699) (lf 130307766132933) (lf 3473749)) (node (lf 6912548903) (lf 100344827939109294114897932) (lf 110016824868412175078228012) (lf 3391869))) (node (node (node (lf 756683911430455428) (lf 136350046027806) (lf 756683911430455428) (lf 756683911430455428)) (lf 3557187603) (lf 66526426882133) (lf 141304224768189)) (node (node (lf 1677910035) (lf 136352327729216) (lf 1677910035) (lf 1677910035)) (lf 68723839311925) (lf 139103053652125) (lf 3260715)) (node (lf 122606218076311) (lf 125908377182341) (lf 9076870068535266394310) (lf 3440993)) (node (lf 3288670217) (lf 14027448519) (lf 7449976937) (lf 9663963152)))) (node (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 1728595) (lf 2023603)) (node (node (lf 1204243) (lf 15435874339) (lf 1204243) (lf 1204243)) (lf 846776247694688404) (lf 8255168603) (lf 141304157438144)) (node (node (lf 963857191810515078) (lf 123159530176596) (lf 963857191810515078) (lf 963857191810515078)) (lf 139100905971885) (lf 122609976598687) (lf 3277117)) (node (lf 1008911880251736208) (lf 7047012421) (lf 7047258153) (lf 3539303))) (node (node (node (lf 2617368583) (lf 92369446043676) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 102762974726248130400632852) (lf 7852433461)) (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 335897) (lf 68725718605909) (lf 3326217)) (node (node (lf 120407194837147) (lf 15033262176) (lf 120407194837147) (lf 120407194837147)) (lf 35738356260913) (lf 6913040483) (lf 3162443)) (node (lf 88253503491431971867082756) (lf 1794255) (lf 1941739) (lf 3506547))) (node (node (node (lf 1677795333) (lf 92369580261406) (lf 1677795333) (lf 1677795333)) (lf 4362477613) (lf 12617996333166656897046) (lf 1007707)) (node (node (lf 117108525703317) (lf 15772057652) (lf 117108525703317) (lf 117108525703317)) (lf 12685107355) (lf 139103322218715) (lf 3440927)) (node (node (lf 14832345243) (lf 16913358972) (lf 14832345243) (lf 14832345243)) (lf 1630403) (lf 1062977070778040516) (lf 3408215)) (node (lf 96218610196615) (lf 15906480325) (lf 1135037413930401964) (lf 3506557))) (node (node (node (lf 918820095555379332) (lf 12080021539) (lf 918820095555379332) (lf 918820095555379332)) (lf 12148170899) (lf 53332287348761) (lf 1153060609606910172)) (node (node (lf 47830433718279) (lf 14362001475) (lf 47830433718279) (lf 47830433718279)) (lf 33538661785629) (lf 53332690034775) (lf 3326257)) (node (lf 10671562897) (lf 5839118407) (lf 9076870068535266164902) (lf 3539297)) (node (lf 128104447385737) (lf 16040845519) (lf 1657385143260479536) (lf 105562780467216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123154966773776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915941000) (lf 6510223439) (lf 958547)) (node (node (lf 87420906365063) (lf 1597475) (lf 87420906365063) (lf 87420906365063)) (lf 29140480991253) (lf 53332287332377) (lf 210014909087838)) (node (node (lf 5838725143) (lf 15302418532) (lf 5838725143) (lf 5838725143)) (lf 95509714816837451367415836) (lf 6510338127) (lf 3522869)) (node (lf 15101075615) (lf 56630687948871) (lf 7047274597) (lf 3375461))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 5839151123) (lf 1728691)) (node (node (lf 10403094675) (lf 1925283) (lf 10403094675) (lf 10403094675)) (lf 4228276263) (lf 14832853147) (lf 3252619)) (node (node (lf 84122774184073) (lf 136353669906516) (lf 84122774184073) (lf 84122774184073)) (lf 4362592287) (lf 12986944728738600517712) (lf 3506497)) (node (lf 811043) (lf 12101460473105837752328) (lf 136904835916005) (lf 3375473))) (node (node (node (lf 13355786375) (lf 116558702215196) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 117112149942421) (lf 1693419988130267224)) (node (node (lf 46732801187861) (lf 136350717116456) (lf 46732801187861) (lf 46732801187861)) (lf 3557105689) (lf 53332555767837) (lf 3211543)) (node (node (lf 981886983818403986) (lf 15301697636) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953559217) (lf 59930162520101) (lf 3342667)) (node (lf 125906229469349) (lf 6241787981) (lf 8389501029) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 116558836432926) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751783081) (lf 999917328870719638) (lf 2072701)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (lf 1548349) (lf 139103322218709) (lf 3309861)) (node (lf 52228882915351) (lf 6778626117) (lf 1892455) (lf 3391835)) (node (lf 1035923583015338118) (lf 7449747535) (lf 909391) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 136349106503696) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 5436448785) (lf 811091)) (node (node (lf 927828394321764486) (lf 14228414548) (lf 927828394321764486) (lf 927828394321764486)) (lf 33538661720085) (lf 6510288921) (lf 1720442135247568958)) (node (node (lf 118207768879251) (lf 1597547) (lf 118207768879251) (lf 118207768879251)) (lf 139100906021045) (lf 6376054863) (lf 3522871)) (node (lf 12953297041) (lf 118211393151111) (lf 7047274537) (lf 3506533))) (node (node (node (lf 13221601413) (lf 10201423896) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 14698602707) (lf 8121131093)) (node (node (lf 12013756563) (lf 16912769148) (lf 12013756563) (lf 12013756563)) (lf 532533) (lf 14698569883) (lf 3416479)) (node (node (lf 17044376608787) (lf 126458199326806) (lf 17044376608787) (lf 17044376608787)) (lf 4228341791) (lf 1585320401323098192) (lf 3227975)) (node (lf 1859747) (lf 12101532535098593280008) (lf 136355080093924) (lf 3482023))) (node (node (node (lf 13355901063) (lf 126454307012636) (lf 13355901063) (lf 13355901063)) (lf 16040468655) (lf 990909030104334484) (lf 17181909238)) (node (node (lf 99516071190675) (lf 13087703092) (lf 99516071190675) (lf 99516071190675)) (lf 8120508441) (lf 68725718556749) (lf 3490073)) (node (node (lf 51129237069845) (lf 15435915366) (lf 51129237069845) (lf 51129237069845)) (lf 1153027620231151792) (lf 107598678058756990325784612) (lf 3375445)) (node (lf 8412490009117514285188) (lf 5167947789) (lf 8389500973) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 126454441230366) (lf 84122371432581) (lf 84122371432581)) (lf 106114751733905) (lf 9076798001593970114710) (lf 14020088513050675216444)) (node (node (lf 7822122132367603810436) (lf 126456722931776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570860085) (lf 139103053717709) (lf 3326247)) (node (lf 10671579287) (lf 55531042086981) (lf 13208364209916567142438) (lf 3318163)) (node (lf 3288670247) (lf 7449862223) (lf 131407143362735) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 10200834072) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 6510223377) (lf 2056439)) (node (node (lf 44531361882121) (lf 15033720928) (lf 44531361882121) (lf 44531361882121)) (lf 103366241173668) (lf 6376104027) (lf 141303956119745)) (node (node (lf 118208171532435) (lf 16912449603) (lf 118208171532435) (lf 118208171532435)) (lf 139101174472877) (lf 123710025162959) (lf 3359035)) (node (lf 15100747921) (lf 1035941177349128326) (lf 860261) (lf 3424615))) (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 64327672045589) (lf 8389566517)) (node (node (lf 15944596496403) (lf 13087604776) (lf 15944596496403) (lf 15944596496403)) (lf 532521) (lf 53332555817045) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 138552827412566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105565935485086) (lf 17248821469) (lf 3424585)) (node (lf 55528894341157) (lf 1794253) (lf 909419) (lf 3391859))) (node (node (node (lf 1140924423) (lf 138548935098396) (lf 1140924423) (lf 1140924423)) (lf 1450033) (lf 52232641470535) (lf 1024123)) (node (node (lf 117110136283283) (lf 125356405981236) (lf 117110136283283) (lf 117110136283283)) (lf 8254906427) (lf 105181121531399715726917660) (lf 3326235)) (node (node (lf 10478164998020038557708) (lf 16643981419) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 680003) (lf 130307766132901) (lf 3490133)) (node (lf 6912598055) (lf 14027432133) (lf 139104127590605) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 138549069316126) (lf 24740957921293) (lf 24740957921293)) (lf 483379) (lf 48934106603545) (lf 141304224653501)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 35738221912093) (lf 8265136760400524181660) (lf 3309867)) (node (lf 10671595673) (lf 954875284410613892) (lf 9076870068535266394278) (lf 3473761)) (node (lf 92919941079177) (lf 16040730831) (lf 7449976913) (lf 10939924496)))) (node (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 5839167571) (lf 2056403)) (node (node (lf 1543675923) (lf 15436374118) (lf 1543675923) (lf 1543675923)) (lf 103366241058964) (lf 8255135771) (lf 141303889002688)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 139100905971869) (lf 1008928926708908190) (lf 3350935)) (node (lf 1335331) (lf 4765294601) (lf 991337) (lf 3178861))) (node (node (node (lf 4764917767) (lf 98966515908636) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 102762974708232082422267924) (lf 16712130791)) (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 991273) (lf 51133398294557) (lf 3178765)) (node (node (lf 120407060603027) (lf 15772418144) (lf 120407060603027) (lf 120407060603027)) (lf 4362575921) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 88255274378863047984037892) (lf 1925327) (lf 1958123) (lf 3252619))) (node (node (node (lf 2751537157) (lf 98966650126366) (lf 2751537157) (lf 2751537157)) (lf 3288702993) (lf 12617969311018801217558) (lf 1007675)) (node (node (lf 99516071190661) (lf 136351522422836) (lf 99516071190661) (lf 99516071190661)) (lf 12819325083) (lf 139103053766869) (lf 3490079)) (node (node (lf 103914386186389) (lf 138555109113976) (lf 103914386186389) (lf 103914386186389)) (lf 1728707) (lf 1062977070778040484) (lf 3424599)) (node (lf 127005338443943) (lf 15906611405) (lf 1957999) (lf 3539325))) (node (node (node (lf 918828892453707908) (lf 12080930868) (lf 918828892453707908) (lf 918828892453707908)) (lf 837768498751226002) (lf 8120901719) (lf 1153060609606910140)) (node (node (lf 5838675991) (lf 14362894422) (lf 5838675991) (lf 5838675991)) (lf 68723570810925) (lf 6510338139) (lf 3375413)) (node (lf 12953313433) (lf 6912860231) (lf 9076870067985174806694) (lf 3195235)) (node (lf 792726454291169416) (lf 14966972559) (lf 1657385142991847472) (lf 9664225296))))) (node (node (node (node (node (lf 1106053) (lf 125353990062096) (lf 1106053) (lf 1106053)) (lf 385069) (lf 6510223437) (lf 1007715)) (node (node (lf 96216999387271) (lf 1335363) (lf 96216999387271) (lf 96216999387271)) (lf 4094074917) (lf 8120901717) (lf 210014909087806)) (node (node (lf 5838659591) (lf 15435874371) (lf 5838659591) (lf 5838659591)) (lf 106115557187765) (lf 6510338079) (lf 3408183)) (node (lf 10537345169) (lf 56630687883271) (lf 57731273498665) (lf 3391845))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (lf 3020201997) (lf 14430150867) (lf 1126035161941164210)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 4228276247) (lf 14967070931) (lf 3293443)) (node (node (lf 10268893321) (lf 138552693194836) (lf 10268893321) (lf 10268893321)) (lf 532543) (lf 1585320401457348696) (lf 3522881)) (node (lf 1351843) (lf 12101532530699875680264) (lf 128108608659625) (lf 3408241))) (node (node (node (lf 10134610055) (lf 117658213859356) (lf 10134610055) (lf 10134610055)) (lf 7449468967) (lf 120960574963908) (lf 141303956300009)) (node (node (lf 46732801122309) (lf 138549740404776) (lf 46732801122309) (lf 46732801122309)) (lf 8120606745) (lf 68725987057741) (lf 3326231)) (node (node (lf 981886983952621714) (lf 15772450916) (lf 981886983952621714) (lf 981886983952621714)) (lf 141300197728433) (lf 107598678076773038304280644) (lf 3457357)) (node (lf 125905424130181) (lf 7315529805) (lf 7315693645) (lf 3473785))) (node (node (node (lf 84122371432583) (lf 117658348077086) (lf 84122371432583) (lf 84122371432583)) (lf 97318524493969) (lf 1108007568553951382) (lf 68727732019293)) (node (node (lf 117110136348821) (lf 117660629778496) (lf 117110136348821) (lf 117110136348821)) (lf 35738222026781) (lf 123709890928797) (lf 3326245)) (node (lf 10551960982613777399830) (lf 6778691653) (lf 13208364209916567371846) (lf 3440987)) (node (lf 1384489) (lf 6375989319) (lf 909359) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 794705) (lf 811059)) (node (node (lf 927837191354310790) (lf 14362001443) (lf 927837191354310790) (lf 927837191354310790)) (lf 93091568025196665124454420) (lf 66526963769369) (lf 141304224751841)) (node (node (lf 87421443301511) (lf 1925315) (lf 87421443301511) (lf 87421443301511)) (lf 106115557138605) (lf 6376054815) (lf 3227961)) (node (lf 15100780689) (lf 127007486173319) (lf 8121032807) (lf 3539301))) (node (node (node (lf 11074183301) (lf 15771828248) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 14430134419) (lf 8121131061)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 434217) (lf 16846119067) (lf 3449251)) (node (node (lf 32437673631771) (lf 14362173526) (lf 32437673631771) (lf 32437673631771)) (lf 516143) (lf 141302345490653) (lf 3342663)) (node (lf 1351717) (lf 12175328519692063703106) (lf 128108541542568) (lf 3506545))) (node (node (node (lf 13356032135) (lf 10469859356) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 120960574849172) (lf 16712122600)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (lf 11511308769137906745368) (lf 51132995575837) (lf 3522841)) (node (node (lf 51131384569883) (lf 15772467302) (lf 51131384569883) (lf 51131384569883)) (lf 1597507) (lf 107598678076773038304034852) (lf 3391829)) (node (lf 8412526040113556504708) (lf 7315628109) (lf 68726792429645) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 10604077086) (lf 92919001325701) (lf 92919001325701)) (lf 1466419) (lf 53332287348821) (lf 14020088513050138345532)) (node (node (lf 7822230220957683957892) (lf 12885778496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723570860061) (lf 121510330736797) (lf 3162411)) (node (lf 14966579355) (lf 55531042021381) (lf 13208364209366475784230) (lf 3375457)) (node (lf 3288670245) (lf 7449731087) (lf 131407344877774) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 10939990040) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 123159329751244) (lf 2023651)) (node (node (lf 11879456905) (lf 15301640227) (lf 11879456905) (lf 11879456905)) (lf 103366241173652) (lf 6241869907) (lf 141304157634784)) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (lf 139101174472861) (lf 123710025162911) (lf 3391803)) (node (lf 15101075609) (lf 5436399685) (lf 7047258153) (lf 3457383))) (node (node (node (lf 2617319431) (lf 10469269532) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 102762974726248130400632900) (lf 7852564565)) (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 532505) (lf 68725987057755) (lf 3178761)) (node (node (lf 10404369013426501148690) (lf 125359358771296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015844126878) (lf 1153045214564942032) (lf 3457353)) (node (lf 55528357404677) (lf 1925325) (lf 876643) (lf 3424627))) (node (node (node (lf 1677795335) (lf 10603487262) (lf 1677795335) (lf 1677795335)) (lf 4362477615) (lf 52232641470487) (lf 8389615707)) (node (node (lf 86321931657349) (lf 126455917625396) (lf 86321931657349) (lf 86321931657349)) (lf 8254873627) (lf 105181121517887267174711324) (lf 3440925)) (node (node (lf 10537361557) (lf 16644923512) (lf 10537361557) (lf 10537361557)) (lf 811075) (lf 128108474179749) (lf 3539285)) (node (lf 6912532487) (lf 15906513101) (lf 139104127590573) (lf 3441021))) (node (node (node (lf 42333143965709) (lf 11274616867) (lf 42333143965709) (lf 42333143965709)) (lf 417811) (lf 6510288983) (lf 141304224522429)) (node (node (lf 2080579607) (lf 14227767363) (lf 2080579607) (lf 2080579607)) (lf 68723839311917) (lf 9298167940976811278492) (lf 3326251)) (node (lf 12953313437) (lf 1026932878448541828) (lf 8781695141208057757862) (lf 3490145)) (node (lf 128104447402149) (lf 14966972615) (lf 7449944145) (lf 92368640737296)))) (node (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 6107603027) (lf 2056371)) (node (node (lf 1812111379) (lf 876579) (lf 1812111379) (lf 1812111379)) (lf 516135) (lf 104576584825608357357961242) (lf 3162371)) (node (node (lf 1677910025) (lf 126458065109076) (lf 1677910025) (lf 1677910025)) (lf 9298023808194401632412) (lf 1004422578034032798) (lf 3375425)) (node (lf 303139) (lf 5973352519) (lf 8121032745) (lf 3309933))) (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 102762974726246480931749908) (lf 16712130775)) (node (node (lf 46730922074117) (lf 126455112319016) (lf 46730922074117) (lf 46730922074117)) (lf 991257) (lf 68725718605853) (lf 3522835)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 1441187619047702576) (lf 15504023779) (lf 3244363)) (node (lf 99517413531813) (lf 1794243) (lf 1925347) (lf 3375481))) (node (node (node (lf 1677860873) (lf 105563719991326) (lf 1677860873) (lf 1677860873)) (lf 3288670225) (lf 12617996333166656798742) (lf 16980599003)) (node (node (lf 117108257235077) (lf 138550545711156) (lf 117108257235077) (lf 117108257235077)) (lf 12550824091) (lf 121510733455517) (lf 3522847)) (node (lf 121508719730843) (lf 1859779) (lf 1044961022799544484) (lf 3473751)) (node (lf 127004935774343) (lf 1695823) (lf 909415) (lf 3359103))) (node (node (node (lf 17043571204103) (lf 12885426211) (lf 17043571204103) (lf 17043571204103)) (lf 1482805) (lf 5973401625) (lf 1153060609606779068)) (node (node (lf 2080563219) (lf 15033172035) (lf 2080563219) (lf 2080563219)) (lf 68723570810909) (lf 53332690001999) (lf 3391797)) (node (lf 15100797081) (lf 6912925767) (lf 1908841) (lf 3228003)) (node (lf 1044931881915957412) (lf 1712209) (lf 1657384043480219696) (lf 13087408144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257e1bf847708b1 0x25861c284ff08b1 0x258e48c84791235 0x258c24184731251) (w 0x38c0e1829c92c7 0x259e32a868892cb 0x107422d49698662 0x19a4304843692d7)) (q (w 0x1ac43eb875312db 0x153c3c4878b0d5e 0x1abe2e283670b2a 0x1e1a358c6090d11) (w 0x25c63d3896f8faa 0x1d624b9c311052d 0x25de39889758fc2 0x1f4a4bcc50712d1))) (q (q (w 0x25f63b8897b8faa 0x2606293897f8cd2 0x15d24c1c5cf098e 0x1a1a4c2c61b0c46) (w 0x22404c49878bbe 0x4fa03ec3c300fa 0x1122044c157014a 0x10ea0abc67b0c3a)) (q (w 0x1f7a4c4c41d08e2 0x26363e8898b8fc2 0x1954287866d0d12 0x42c0878018931f) (w 0x264e082845c9323 0x11aa4cac41d08e2 0x1e9a232c4650c32 0x17e4334899792f6)))) (q (q (q (w 0x266e303868c9333 0x267635a87df0d15 0x267e348868f11d1 0x267c4a0869511e9) (w 0x23d40c288749343 0x14ec2b349a39282 0x1f7c3f087be934b 0x26a60708448934f)) (q (w 0x1d324cec99d0e3d 0x23ca4d5c7590fc2 0x26b649f8873030a 0x1c824cdc99b0acd) (w 0x5f443449af8faa 0x1f843b749b1832e 0x14ac4dac7df1367 0x26e64d5843c936f))) (q (q (w 0x1ece35a87b30c25 0x17f24ddc63d0c9d 0x26c447449bd8b12 0x27060bf885e937f) (w 0x1d7a4e1c9bf032e 0x1d024e2c7970f5a 0x271e1d786d10f46 0x1d3a4e4c60d0a99)) (q (w 0x27363b889cb8faa 0x22c447985ab11d5 0x26ce4d98758939f 0x1de43bb49d188b2) (w 0xcfc29587250eef 0x274e3bb85288e4b 0xb5c09b49d58fd2 0x195434242d7893a))))) (q (q (q (q (w 0x275e3e28750893b 0x1a124ecc51708cd 0x277622c89db8c12 0x1ab44efc7710a59) (w 0x273429249e18e9e 0x278e15086888a4b 0x8724f2c6550d0d 0x69c0df81c5128e)) (q (w 0x27a6193868893cf 0x1f424f5c1891069 0x38442249ed8fc2 0x140429449ef907a) (w 0x27ce134821c93e3 0x1e924fac5c30d01 0x38449249f78fc2 0x38409449f991ba))) (q (q (w 0x249c07088de93f7 0x27fe300868893fb 0xebc37a876d0e85 0x18fc3264a018416) (w 0x281613d82969407 0xfbc4ee4a0781aa 0xc4c33f43eb87d6 0x10e4302844093bb)) (q (w 0x82c35586f68873 0x2826358843c8def 0x19fa505c4270891 0x14042954a0d863a) (w 0x14a44da8968941f 0x36406d88ce9423 0x1aac36349ef93de 0x1bfe3ea86fe8d8f)))) (q (q (q (w 0x244e45489130031 0x1e2c509c7ad0ea5 0x285e2a6843d142b 0x147250cc5931051) (w 0xc7414b4a1b8956 0xa3c308843e943b 0x11064f08440943f 0x20ca510c7790ea9)) (q (w 0x65c4644a238986 0x65c4724a2591a6 0x65c4734a279236 0x6244744a299252) (w 0x14cc33f4a2b8316 0x62c0ba8868945b 0x69c0d48200945f 0x28ce3e287c29463))) (q (q (w 0x119251ac9cb0f81 0x1f843c84a378a2e 0x1a2251dc7851473 0x182c3444a3d8cb6) (w 0x290632f84b0947f 0x1f7a37ac6f50415 0x290e34389f793ee 0x1912506c4eb1419)) (q (w 0x1e442b34a35946a 0x291629d85df0d6a 0x291e13481bf0409 0x1f7c524c6b108b5) (w 0x1dbc525c6b50eb2 0x80a526c4790a56 0x46c10e804b04ca 0x291c51880ab04f2)))))) (q (q (q (q (q (w 0x216443180188157 0x444089810d10c7 0x23f44c88866949f 0x5524c8ca4f1122) (w 0x14045264a4f8996 0x29463e287d6949b 0x19b22b8c5711375 0x19543364a538996)) (q (w 0x295e32a866a94ab 0x249a52cc4b30cd9 0x12044674a5b8902 0x297e4c6866a94bb) (w 0x22da530c4811045 0x26bc3e94a638902 0x29961ed85da935f 0xe8a533c50108b1))) (q (q (w 0x1f143ae4a6986c2 0x1164536c7e514d7 0x29c63e2873494df 0x29d61d58a738ee6) (w 0x1ef43514a778a56 0x29ee00286f114f3 0x156c2af82350bb5 0x8c411a820494fb)) (q (w 0xc6c10e4a7f8bb6 0x29e439f4a81861a 0x148a53cc3af000a 0x1f4c3364a8392fe) (w 0x25f43364a858d5a 0x299a544c52d150f 0x1ad63a686b50eb2 0x2a2e3a787d50e65)))) (q (q (q (w 0x1572546c2790439 0x26d43444a8f8baa 0xca4283852b1523 0x1aa635586a89527) (w 0x2992355c27b0161 0x1574102855f0462 0xab440e4a65838a 0x2a5e0598440952b)) (q (w 0x10dc54cc60d0a8d 0x2a6e356874f0f0e 0x20720f1c1a903c5 0xce434d4a9d856a) (w 0x2a863bb8522953f 0x25e42838aa38fd2 0x2a9e3bc8760954b 0x344502470b8e16))) (q (q (w 0x2aae32a86689553 0x10ea556c65f0c4d 0x2abe31d84c5018a 0x14b2558c63d0c95) (w 0x1532559c66912fa 0x19a255ac1b10b36 0x27442934ab78b8a 0x2ae61b388ea93a3)) (q (w 0x14b255dc41d08b1 0x2a1c2934abd881e 0x2afe4d98526950f 0x1ce2560c5cd0cd5) (w 0x1acc3674ac38ef2 0x2b1620a852a8d9f 0x20f2563c367086d 0x275c3eb4ac9817a))))) (q (q (q (q (w 0x1a9435180049597 0x107435a843a8d47 0x140428388668d4b 0x2b3e1b388d4959b) (w 0x10e2568c3cb0cd1 0x1acc3864ad38166 0x2b5e0ee821c95ab 0x22f256cc5c511a9)) (q (w 0x16841d54adb8b8a 0x1acc3824add881e 0x1c1653d820a8d67 0xe8a53dca730a59) (w 0x1bc41054adf881e 0x19a4565843a8de3 0x2b8e303854695c3 0x87239fc73f075d))) (q (q (w 0x6bc14e4ae5860e 0x872574c54d15cf 0x19c2185c3190616 0x18243364319935e) (w 0x1ab43a787d3086e 0x1eae3d687aa935f 0x14b42ff8aeb8eea 0x2bbe53983a295db)) (q (w 0xd9c2ca8af18a5a 0x16541d14af3881e 0x25bc3994af586ce 0x8ce119829695ef) (w 0x2be615d82b71161 0x2bee15b82b11191 0x192a504c4f91411 0xb9414a4afd8d22)))) (q (q (q (w 0x1eb439b4aff84de 0x2b22365c6cb1603 0x2b413e4ac98182 0x1ab43a784389607) (w 0x175c2ae46ad86c2 0x1b264e586c8960b 0x1a7e350869f0009 0x149a350c41d14cd)) (q (w 0xaec4634b07898a 0x2c2e1b084369613 0x2742586c2bb1171 0x12cc2244b0f8a02) (w 0xadc4784b118166 0x2c561b9855e9627 0x149a58bc331131d 0x13e42334b198a02))) (q (q (w 0x26cc2954b1b81e2 0xdcc2274b1d88be 0x2c8628088b8963f 0x239a591c6550cdd) (w 0x2c3a592c8b9056a 0x13143524b27898a 0x1e342a746a58c76 0x3143524b298ef2)) (q (w 0x2cae15688f48d4b 0x2cb631a82ff150d 0x189a597c42708cd 0x19aa598c2e105be) (w 0xcfa599c5cd05fa 0x1c2c22e4b3584c2 0xc3c572470b8556 0x2cde15a88b895cb))))))) (q (q (q (q (q (q (w 0x2ce634289f70bf5 0x2cee2af83db0ab9 0x1e1259ec4270895 0xca43444b3f8fc2) (w 0x2b2c3364b418a1e 0x31426889891687 0x17ea5a2c63505fe 0x18342b34a439486)) (q (w 0x177c2fe4b4788ba 0x2d2e26889889693 0x18642234b4d817a 0xa525a7c4e50c9a) (w 0x185430d867d0aaa 0xa522aac6510c9a 0x8c433e861f045a 0x8c620983aa845b))) (q (q (w 0x2d0e2688b430875 0x2d4e3198b518caa 0x10ea5aac5df0d09 0x4c45004b5789a2) (w 0x2cfc3ef4b59825e 0x2d764fb85fc96b7 0x1b240914b5f8d0a 0x2d863e287e48d93)) (q (w 0x2d8e4b58a6d0d19 0x15e25b2c6950c99 0x2d9e31e85a50a7e 0x10f25b4ca8b0759) (w 0x280a364c0bd0d92 0x29443c44b6b8d2a 0x153c5b7c66b16db 0x2dce28a846296e3)))) (q (q (q (w 0x10f25bac51308c5 0x2dde31b83671392 0x2d425bcc6070cd1 0x10ea5a8c633017a) (w 0x2d325bdc96b1356 0x256c5724b4d8c66 0x1de43cc4b7d8626 0x2e061b0856096ff)) (q (w 0x2ae45c1c6370879 0x177c2b64b8591d6 0x19ac4f68790970f 0x27b629d85c50ad2) (w 0x2e262b689c508b9 0x27b25bfcb7f0e71 0x73414a49ed8c62 0x48a5c5c21104f2))) (q (q (w 0x2e361d586cb8d96 0x17c25c7c7d50f25 0x2bdc1d44b9187f2 0x17a42f58a009727) (w 0x2e5e2688a54972b 0x1ea25ccc9770751 0xcc44e04b9b8f8a 0x1f143f28687173b)) (q (w 0x15fc0e9856d0f2a 0x28025cfc37911da 0x1734195832f0a12 0x1a1c34283e3078e) (w 0x1e943f285fd0bf6 0x1e443ca87e10f8a 0x177c32a81d30ada 0xaec5cf881c8f23))))) (q (q (q (q (w 0x14844cf88f50caa 0x15a25cfc8ed0bbe 0xdfc3c84ba183a2 0x1e4647788e110fe) (w 0x14844cf88f50afe 0x217c088846a9747 0x1a1c342833109f2 0x104c0ca87fa88d7)) (q (w 0x1f843d285fd174b 0x19542bf846b0fbe 0x2e7c5d188e70bbe 0x23b4290899f11ea) (w 0x27b2235c2bb103a 0x11723efc6550bbe 0xdfc23889891356 0xabc46449ed883a))) (q (q (w 0x11ae235864c973f 0x11825d1c50f12d1 0x1c243af82ab0c22 0x1a3430582aa974f) (w 0x1f143d687e50e12 0x15b2305c7950f2e 0x177c3058ba986fe 0x15fc19881050a1e)) (q (w 0x18fc47381d31382 0xaec40e88ed08d6 0x267c3c888f488d7 0x11ac328858d0a42) (w 0x28ec2a4479191da 0x2eae4b885fa9477 0x193c3c8863f11cd 0x1e642b5446b88d6)))) (q (q (q (w 0x1d863b0860f0ef2 0x159a3c8c6950ca1 0x134450f4bad8bbe 0x17ea50fc0c505fe) (w 0x181c2b34baf8bbe 0x11743b0870a9763 0x1d862bf8b868e17 0xcc4082850f174d)) (q (w 0x2e9e0c28812970f 0x1d843cb87ad170e 0x18fc412837f03a6 0xaaa3b0c79116ca) (w 0x15a4394860f0e1a 0x143c5d1860b0fd6 0x1e22305c331020a 0x155c14c470d8f8a))) (q (q (w 0x1e323c4c0e10896 0x28542a34b878ef2 0xaec0cb87609767 0x2ed62e1867c8ec3) (w 0x2d7a5b0cb610f29 0x1d7c22c4b5f8caa 0x2ee61498560976f 0x1d3a3cbc7ad0f2d)) (q (w 0x11c421e4b8f971e 0x11aa5ddc41d159e 0x13e44b447618ec2 0x2efe0e9856a977b) (w 0x1c125e0c2af11a9 0x4bc096807f0102 0x19aa03fc16702d6 0x65c41540818b8a)))))) (q (q (q (q (q (w 0xaec23587611787 0x1d861bc857c88d7 0x2dc25b2c63d16c9 0x21d25b8c3670b8a) (w 0x1d525e2c9350a1e 0x287a594c5c51652 0x1e2a50fc7530e02 0xd9c4724bc78f5a)) (q (w 0x2f2e259844e9793 0x2f3631e85a50c9d 0x2e963d38ba50bfd 0x6bc0708bc90a9d) (w 0x19ac1728295052e 0x2e943ea87870fa6 0x2f3e06c829c9793 0x13442a7883f035e))) (q (q (w 0xb944d488e51572 0x1f4c334866b0966 0x1e1e47586310f0e 0x18943c387d51749) (w 0x19545e488eb0b8a 0x267c47a86310b8a 0x165c15788c90c9a 0x14845b28bcd11d6)) (q (w 0x1cd23c3c46b0c7a 0x104c1d685ff1736 0x187c14b473580c2 0x10f425980b30cfe) (w 0x2ed42a747d3886e 0xa7414b81af0c3e 0x2ed631e864c974b 0x1de43078703051d)))) (q (q (q (w 0x10dc3c58755156a 0x287c26880c50f5a 0x2072381c1b106ce 0xaec235878716ca) (w 0x19b452887c288d7 0x18a432a87558c8a 0x287e4ba87be8f17 0x11f41bf864508be)) (q (w 0x269e4d3864494a3 0x2ad63228a1f08b5 0x25aa5b2c473083a 0x269c4b34bc994da) (w 0x9c014829c97a3 0x2f560598ae697a7 0x11ac15d82bd1061 0x2f5e15e895688d7))) (q (q (w 0x15a25ecc5df123d 0x2cfc3ac4bdb8bbe 0xd9c22e8b3f8a9a 0x28325eec53b06fe) (w 0x2f245d14bdf8d26 0x214a5f0c1050a1e 0x18cc05980d916ae 0x2f96022857897c7)) (q (w 0x1ce43bc87c90c89 0x2f9e50f86448e73 0x2d925f4c0e10895 0xaf44ae4beb8c5a) (w 0x19a44cb85fe97db 0x2d962878b64932f 0xeb25f7c6230529 0x188c14c4bf18826))))) (q (q (q (q (w 0x2fd6320857c97e7 0x125fbc42717d1 0x1d45ac46a98d52 0x2f825fcc15102aa) (w 0x19544cb4bfb88e2 0x1cdc5098436932f 0x284e03083ac8e6f 0x182a5fec7a70bf1)) (q (w 0x5940a8460b8bbe 0x1f143ad86d708b2 0x5963a787510faa 0x19b236bc329131d) (w 0x85418f474f89a2 0x263e0e582988ea3 0x10f421b814d02cd 0x1f843e2874d0db6))) (q (q (w 0xd9c22d87590eba 0x1d6631b841d08e2 0x1d762ef899d067d 0x26760cb82b511e5) (w 0x19125ffc53b0ad1 0x28d45ab4c018f7e 0x300e316841d08e6 0x1f0a119c2330531)) (q (w 0xaf44ce47c39736 0x24003811a933b 0x1fa455384609737 0x8d427485d8980b) (w 0x185433e867f0aaa 0x301e326861b052a 0x1e1c0ca825f0ff5 0x1d723c3c99d032e)))) (q (q (q (w 0x1e1a3aec50f0652 0xb945734787856a 0x134431986d6933b 0xaf44794c0985f2) (w 0xbe436b4c0b856a 0x1ca439346d789a2 0x2d4a606c33f0e4f 0xca419f4c0f88e2)) (q (w 0x304e20985fe9823 0x30561bf853b0ad5 0x305e2e186530d01 0x1fb260cca6d08b5) (w 0xdfc5c44c1b84be 0x97c4074c1d8bbe 0x1b345c3854c983f 0x18dc36481230c1a))) (q (q (w 0x1b3657c881c8d93 0x306a5c3c2bb1061 0x11ac36682bb0332 0x2dc2235c78703ce) (w 0x2d8434546cd8c66 0x2ca6594843c8f0f 0x1e525b8c47112d5 0xad423547958f8a)) (q (w 0x11cc20e8b5688d7 0x10746074c218c52 0x308e2728448981f 0x309618a83090439) (w 0x2d5a5e8c62917a1 0x2dea613c63b018a 0xac2254b7b883a 0x171418c833e9853)))))))) (q (q (q (q (q (q (q (w 0x1b3632a86cc8633 0x259a36fc7290dbd 0xaf446e4a5f94be 0x154c33d4c2b855e) (w 0x2d02616c4e5169e 0xbe44264c2f8caa 0x15642ec4c3192a6 0x18941ed82990466)) (q (w 0x13944d4844f02ae 0x16ec0ab4c3381c2 0x30ce07084e51866 0x21b261ac10510e9) (w 0xd9c4a54c37820a 0x30ee13d811a9873 0x9f261ec50f12cd 0x1704331427d8356))) (q (q (w 0x17be2de85ee8cc7 0x15021cac35b0729 0xd6c1c9454186be 0xdd61ac83748727) (w 0x7921bbc35906ed 0x16f42f841e58352 0x17662dd85d88be3 0x7322edc5bb0bb5)) (q (w 0x69c0e741cd834e 0x2c0e16f8b02839f 0x2e4261fc63f0c9d 0x3644b94b918b7a) (w 0x174e2d985d29883 0x762621c61b052d 0xd4c1c441d98342 0x6ee0cf81ba8713)))) (q (q (q (w 0x6f229ec5b70a79 0x11bc35041bd833e 0x30562c28c148d43 0x2d5a5a7c68f169d) (w 0xc6c1164b578c66 0x29fe2dd8a7e845b 0x1f7a5c5c2191715 0x165436647df8b02)) (q (w 0x30b63478c2c8d9b 0x260a5b2c62d16c9 0x18c435749838c62 0xfae28683ea8d5f) (w 0x2cb2579c48115e5 0x18cc5704b2d8996 0x1cd612f873495c3 0x307218cc6310631))) (q (q (w 0x16d45ca4c1d8b16 0x1c0e31a8702972b 0x1b2203ec01300f9 0x1a9c00246c9817a) (w 0x28635f80a0800b 0x82a353c6ef0415 0x1c5416c420b8de6 0xb6638b82d88d7f)) (q (w 0xeba377c73b075d 0x1d041d746f38e7a 0x1c5e3a183ae8e2b 0xf4a1d7c745075d) (w 0x1d241f843d38e8e 0xfc63a583f08e77 0x127a39ec765093d 0x1d9c24f47418ed2))))) (q (q (q (q (w 0x1d0e3bf853c893f 0x14f23a2c7830a79 0x1e0429e47478efa 0x1d263da86128a7b) (w 0x184a3a5c7b70c25 0x1ee430947658f76 0x1afe3f086be8c27 0xb6239dc7e10e75)) (q (w 0x1f5439e42d98faa 0x1d263ea87488e7b 0x1d2a1e9c7ad07a5 0x1de436e474b8f8a) (w 0xfc63bc83f08dbb 0x1b623a0c7790e81 0x1ca405046d98e52 0x1ca63e6872a8143))) (q (q (w 0x1bba353c7cd0d4d 0x1f3c37946ef8f9a 0x1cae3e787468de7 0x1b8a361c7bd0d85) (w 0x1ef437546e38f7a 0x1c3e3de870e8dd7 0x1d0a396c7bd0e59 0x1e8c10547438f7a)) (q (w 0x1c563d187148417 0x1b4a35cc76d0d71 0x1db400246d38eda 0x1c5e3b68716800b) (w 0x1b52373c71d0dcd 0x1c7437646d58e3a 0x1aee38e86ba8ddb 0x1c4a37dc71d0df5)))) (q (q (q (w 0x243c00c47138e3a 0xee61dc80188e3b 0x621aec35d0031 0x221400c435986b2) (w 0x1d9e48680188e8f 0x621a7c34f0031 0xd7c00c435b86b6 0xece1d9801886bf)) (q (w 0x621dfc3bf0031 0x241400c4769916a 0x1de647c80188edb 0x623bec8e30031) (w 0x23f400c477f922e 0x1e0e48480188f03 0x623d1c8210031 0x233400c47ad9202))) (q (q (w 0x1ede3ff80188f6b 0xf0a00cc8430031 0x22241e14017802e 0x3600683c28f73) (w 0x1ee2009c0130785 0x229438e43c3914a 0x15060d685408e3b 0x1d1a3dcc1ab1605)) (q (w 0x228c3b34747833a 0xd3e443834e8ecf 0x1d121afc1ad06bd 0x69429e4745834a) (w 0x1cae0d2872a8a7b 0x1da23a1c1a50e85 0x22643b6476990f2 0x1de644687788edb)))))) (q (q (q (q (q (w 0x1dfa3bec8810ef9 0x22443c0477f915a 0x1e0e44e87828f03 0x1eb23d1c8170f45) (w 0x21f43da47ad912a 0x1ede3fa87b68f6b 0x1a9200cc8390031 0x163c52846a588de)) (q (w 0x1cd62d087348f77 0x1c0a3dec5ab14c9 0x1c03e470385fe 0x1f162c28bdc80fb) (w 0x153a3e6c5c30ac1 0xa40e647cf8362 0x244a3eac2990466 0x255c0068013002e))) (q (q (w 0x20631880808fc3 0x1fd60158b9b0251 0xbfc613816513d9 0x13441bf841d018a) (w 0x176411b867e82cb 0x113c1ed861d0fff 0x208627281570892 0x59c040814f0cd1)) (q (w 0x1fac3f186df12f6 0x195428783311746 0x9ec14c48438b8a 0x17146094885838a) (w 0x18ac48e488984c2 0xdfc46b48a58c5a 0x10941c086a2916b 0x235a466c45b08be)))) (q (q (q (w 0x70c14c48e38bbe 0x23f6239896a91f3 0x20f2480c47317c1 0x19ea482c2f305f2) (w 0x18ac4a547ff8ffe 0x10ac1ac49098c52 0x2352486c44f1352 0x1ffa487c62b0c5e)) (q (w 0x59248bc44707b6 0x18c4421416588e2 0x19143e185fe9087 0x14a23e1c59d0826) (w 0x12144924a518966 0x2af62468abc94cb 0x1522581c02f0529 0x18c44b7897b16f2))) (q (q (w 0x108420f8a7896f3 0x2f7605e843894f3 0x1102609c40f0759 0xeb2622c4c5017a) (w 0x18345744a7b94f6 0x18dc21c84370166 0x311e11a85d895d3 0x31264e5896f15d1)) (q (w 0x19fc14a83dd188d 0x312e30a861b0cfa 0xa5c01782350399 0x1a0c33f861f052a) (w 0x313e19c869c989b 0x28f2079c0f30d45 0x102c1d74c5189fa 0x187c3404405880a))))) (q (q (q (q (w 0x314e30e84688817 0x3b262ac1d317fd 0x194c33f4c578062 0x316629186890966) (w 0x9ec21781150161 0x174a62dc0d10272 0xeba3cfc7170f3e 0x14b429584c10a0a)) (q (w 0x26d42934c5d880a 0x12d427e8c5118bf 0x318e25a843698c3 0x12d4632c4fd0a4d) (w 0x31a61ee85d898cf 0x272c4c586b10875 0x31ae29387710ede 0x1c6a62ecc6718b9))) (q (q (w 0x3192105c3050416 0xcc1bb43058972 0xcc4283868a8e37 0x354074834e98cb) (w 0x31be073844898db 0x3a42244c7189e2 0x31d629d8bac98e7 0x3400980170ef9)) (q (w 0x17e460b868498ef 0x31e62e185f8982f 0x225a63dc32d0d11 0x31f60cf81a50a92) (w 0x21ca079c0f901e5 0x1b7c0b34c7f8a0e 0x151a641c7eb1903 0x240c48a8c858b8a)))) (q (q (q (w 0x202643c35106ae 0x1c641814c898caa 0x17142618b788607 0x322e2dc86688e33) (w 0x1c5c37a82d30d0d 0x323e32c866c991b 0x17145554c9185de 0x128427b4c938c62)) (q (w 0x8fc1208686992b 0xd541a88436992f 0x8fc120868a9933 0x326e2db8548847f) (w 0x6a42de82511501 0x322e2d98c8a993b 0x1f1a647c2e9191d 0xc4442a4c9f978e))) (q (q (w 0x14ec2a34ca18626 0x2dc05a84d69947 0x1cfc38a86a30ed6 0xa6c30f867e816b) (w 0x16d434244d78626 0x19743444ca58b72 0x32a61e78546994f 0x19ea655c4270899)) (q (w 0x16cc64d4cad8b86 0x1744110866a9937 0x32c62138c6e995f 0xd62659cae30cd5) (w 0x141c2934cb58066 0x32e63e48777196f 0x3400b80130ed9 0x32f6074877e9977))))))) (q (q (q (q (q (q (w 0x2df618988ad16f9 0x32fe21380e70899 0x119265ac1a71969 0x23c463b4cc189f2) (w 0x330e312846698ef 0x151a662c3791981 0x1a1a663c5b30b6e 0xf6427b4cc98cba)) (q (w 0x1e5c3e34ccb8896 0x340098780999b 0xeb2667c931002e 0x33462958a7394e6) (w 0x14b2669c2e514a9 0x107c21b4a7594ea 0x13cc27087e099ab 0x33661c5857c99af))) (q (q (w 0x151a66dc36b0751 0x31243b84cdd96da 0x338619786f499bf 0xdda671c5dd0d09) (w 0x11242258ce587b2 0x33a600480d519cf 0x21d262fcc5f12cd 0x13408c4ceb8a0e)) (q (w 0x2a1a676c46708c6 0x341bb4cef8caa 0x33c6224844b07b2 0x1c5a679cad50f35) (w 0x1cfa67ac50509fa 0x152a67bc50509fa 0x2f4635454b8c06 0x107c6314cf9898a)))) (q (q (q (w 0x33ee4b78cc698c7 0x334267ec36119a1 0xfcc20b4cff86ce 0x340e26585269a03) (w 0xa52682c41119a1 0x11a2683c1ab034e 0x29cc2914d098722 0x312417289ae94e7)) (q (w 0x130c2e28a9a9a17 0xc4414e4d0d8c6e 0x34464b785469a1f 0x344e41c83111a0d) (w 0xf0a68ac6570cd1 0xd7c1ad81ab155a 0x15cc12881e2955b 0x273421c41e38af2))) (q (q (w 0x34664e6843a9a2f 0x2c0c14b4d1b8a4e 0x3476217835c9607 0x347e29389b50d09) (w 0x219a690c9b512cd 0x130c3574d2381ee 0x1cbe39783889a4b 0x349e45b8cb11075)) (q (w 0x18c41b285cf0a8d 0x34ae64c88f69a53 0x10da696c3db06ed 0x159a697c78d1442) (w 0xe8a1f2c3e507c2 0xd441d14d3186f2 0x18c46854d3386a6 0x34d62e186709a17))))) (q (q (q (q (w 0x1d5269bc2290375 0x28cc32247558c12 0x1f2269dc7731a73 0x38414b4d3d8eee) (w 0xcc40828a489a7f 0x350e26589809a83 0x351622d860916a9 0x29ac238837f1575)) (q (w 0x22dc2ef868b0fca 0x22fc31f88b91866 0x231434783270c7a 0x351e06c82969867) (w 0xbcc17c88af1076 0x26626a4c61b05ca 0x17146a5c5df0caa 0x353e15688b09a9b))) (q (q (w 0x2ce26a8c7490fc5 0x193259cc5df0caa 0x25ec0404d538d1e 0x85419a4d558fc6) (w 0x41442142158666 0x171432a8a428667 0x210e2878b7a866b 0x1912298c5311459)) (q (w 0x13942274a2d8b1e 0x355e2a987fe9487 0x1a2a6acc7ab0bf1 0x143c6194d5b8fd2) (w 0x1a3c6a98a031172 0xae415688c5115e 0x5fc0cb885b1162 0x35763e086449867)))) (q (q (q (w 0x22c26afc2b91189 0x2f3445e4d618572 0x25ec4c38081117e 0xcfc38f87211316) (w 0x358e32a832904c2 0x357a6b2c0330399 0x1fdc45882f91ac6 0x6540cb885b1076)) (q (w 0x30cc463817f0316 0x17142b088bc9867 0x121c3224d638b86 0x35764b78d5c9acf) (w 0xea26b4c2b31189 0x1141ca4d6b86ce 0xe545ba800c9adb 0x276608889d896eb))) (q (q (w 0x216a5f2c04317c9 0x10443fb817b1a82 0x3c40948053074a 0x262c538837f08be) (w 0x1dbc3b988bf12ea 0x11dc1bb8527179a 0x11241ec84b306c2 0x30cc45d83a58896)) (q (w 0x25f64be85289a83 0x195417f84150cda 0x20ec3fb88c70c6a 0x35be0c481930d22) (w 0x35bc41d84cb118d 0xab445881890d22 0x35046b8c6190c9a 0x22ea6a0cc331176)))))) (q (q (q (q (q (w 0x35ce2288c331642 0x12cc6a7cd6f1a9d 0x35be45c8a031416 0x350661988bb1a82) (w 0x119c089810d0ed1 0x35cc45c84270c7e 0x216a6a0cd4109f2 0x18fc23381110a0e)) (q (w 0x13e461988bb084e 0x35ce61988bb1642 0x35d6156817d1161 0x11446a0844b0fea) (w 0x149c4d9845a8feb 0x35063cb8c749367 0x1fd26bbc37f13a1 0x35cc61988bb1ae2))) (q (q (w 0x30cc45d8d731ade 0x30cc6a788ba8feb 0x35be4ea8c649a9f 0x216c2ef8d71882a) (w 0x22c40c9817d0fee 0x193431e88bf055a 0x353e6a78c331176 0x154c6bcc3db0bb1)) (q (w 0x19fc33d8447062a 0x193432886150c32 0x231c15688b10d22 0x22ec6a784b30996) (w 0x1fd406d883b1866 0x170c2a347f59ae6 0x191469e852a9a9f 0x2cb632a8b2c9ae7)))) (q (q (q (w 0x2a143f14d7b8a0e 0x132c17f89670caa 0x1fd63fa8d68950b 0x35ca6b4c59d0c89) (w 0x19326b9c59d081e 0x103c2954d7d8d22 0x30426c0c4811aff 0x278c22d4c1184c2)) (q (w 0x10ea6c1c9751316 0x1f443a6866d0512 0x18ec26186551b06 0x20ea144c46f083a) (w 0x272c5578d858312 0x414281845b0eb6 0x10742378d7510b6 0x22dc61988bb1172))) (q (q (w 0x35d615688b10fea 0x262c4bc817d10b5 0x18ec17f866d0fa2 0x231c32a88b70986) (w 0x35d46c2863f1afa 0xab415988b1118a 0x1fd661988bb0fea 0x13e428184671171)) (q (w 0x35d420a8cfe9aeb 0x2314327857f14c6 0x1fdc30d86250572 0x61c02987d510b6) (w 0x30cc45d812902ea 0x22bc0c488b101b2 0x33fe45b88bd0fea 0x152412285c90415))))) (q (q (q (q (w 0x1b7c4b782ab02d6 0x14ac3bd877115aa 0x2a4c303865d0e4a 0x10542838a63064e) (w 0x61c42d87f704c2 0x9bc327857f02ea 0xa7414b81af0c36 0x230443b88c7063a)) (q (w 0x62445880d90292 0x3c445b8637115e 0x98420a8aec8417 0x15fc26185c5048b) (w 0x141c6a48cee9b0b 0x130c31b8d850c9e 0x35240ba885a9a93 0x1c626a4c1891162))) (q (q (w 0xc643d382e515ce 0x171413084150bfe 0x193c42d857f064a 0x11bc45c863f0222) (w 0x22dc10584c31a92 0x22bc0c488b101b2 0x33fc0c387f71abe 0x22c461988bb117a)) (q (w 0x26ca105c7f50312 0x22e4590841d08de 0x178438b43198c7e 0x19b42fe86f50cae) (w 0x172c4bd87ab191e 0x2bb43b887750b9a 0x298c20782610a5a 0x18cc18c864f0afe)))) (q (q (q (w 0xc2c463823b0986 0x21dc46182e5063a 0x22dc43c88c11166 0x140c1bf8b1c8e33) (w 0x216c45c840f15cf 0x1da4087811314c6 0xa7414b81cb04f6 0x3c40c488b10e32)) (q (w 0x231406c8bcd117e 0x22c461988bb0572 0x82c3fa88af0312 0x22e4082871895db) (w 0x36430d863f052e 0x6244588bcd117e 0x11466087248e33 0x263c14b807305ca))) (q (q (w 0x11a41bc8a768e4b 0x14c39286251aea 0x22e40828ae68e4b 0x103c13083250e4a) (w 0x1c64327857f14c6 0x22c40488bcd117e 0x5d442d81290312 0x22ec5768d5f01b2)) (q (w 0x82c0c488b11866 0x1fda048c7f5115e 0x1c12048c091030e 0xcfc0ea81d704b6) (w 0xa7413782e50556 0x1da400d81cb131e 0x4bc096810d0226 0x21dc5b881671172))))))))) (q (q (q (q (q (q (q (q (w 0xc9407888c11166 0x2b5436f89750a0e 0x14b43bd876f0e4e 0x22dc2628a63081e) (w 0xe52105cbcd117e 0x11a4382c46707ee 0x35da38cc63f085e 0x141c38c88b9083a)) (q (w 0x19c0368a630ed2 0x22dc262820b0252 0x216a105cbcd117e 0x82e105872582f6) (w 0x140c573c1051365 0x2dc620e846f15db 0x131421d86011525 0x17841be85669983))) (q (q (w 0x33043068a7919ff 0x103c46088b310ee 0x131421c836906c6 0x1dc43b789cb1472) (w 0x15fc531840f0a5a 0x2dc445c863f0c9e 0x1da401a817b10b6 0x82c05980dd019a)) (q (w 0x22dc2628bcd117e 0x2dc62838d808417 0x10dc304840f1525 0xd9c5b887711396) (w 0x2dc645b863714c6 0x141c660c5df0d15 0x1dbc4c58d498652 0x22f42628b709aeb)))) (q (q (q (w 0x24441d87f70416 0x30cc45d87f5115e 0x82e3fb8725116e 0x2c84392c5df1a3d) (w 0x22fc30088b908de 0x35de31b88bd179a 0x36062fe8aeb0a59 0x298c13084150bbe)) (q (w 0x18fc327857f1b0b 0x22f45e688bf1aee 0x22ec45b84c50c6e 0x82c048883b1866) (w 0x298c1b384409aef 0x361e45b8bcd117a 0x10546c38d85117d 0x131431f864f0afe))) (q (q (w 0x2c626c2c0b3116e 0x11bc21d89cb0ee2 0x2cc6c288b9083a 0x4a258cc8b7098a) (w 0xde45794d8581e2 0x1f5431284691b0f 0x177c45f4d89917a 0x36246c6cbcd1b17)) (q (w 0x36126c4c1110252 0xdfc53a845d00a6 0x1dbc4ba8bcd117e 0x22f26c2c57f0a5a) (w 0x107421b8d8506ce 0x1dc44e58d891172 0x1dd43d5857f0bfa 0x362620a82610a5a))))) (q (q (q (q (w 0x17f46c4863d1b15 0x1dd43d582610afe 0x33026c4c4150a5a 0xc6445f8b210542) (w 0x3624327863f0c7a 0x298c296876f1316 0x22dc2628b19082a 0x24441d8c331176)) (q (w 0x35dc10587f5115e 0x2f345b888bc8633 0x298c6ba852c9633 0x216c20a8b19117e) (w 0x22dc262820b0632 0x24441d8c331176 0x41447e420b9abe 0x15741728d348633))) (q (q (w 0x263c0e58623053a 0x33450248fd81ba 0x216c2838d72940b 0x2c66316848302fa) (w 0x26ca5b8c641117d 0x2c6445b4d35883a 0x30cc45d820b1162 0x33d42f38d1e9633)) (q (w 0x19a418085cb0de2 0x1dc44bd8c910cda 0x21dc32a84c518ba 0x298c31988c11166) (w 0x15546254a63916e 0x1a4462ecd7d0626 0x1c3c53188c71aeb 0x231416787110e26)))) (q (q (q (w 0x20ec10588b11632 0x30cc45d811d0122 0x357a048c7f5115e 0x22c40e685570ca2) (w 0x8cc18986770066 0x2fa44d482970532 0x24407086190c36 0x3582105c7f5115e)) (q (w 0x82c32688c50626 0x3592388c7f5115e 0x19f45f482350ab2 0xa5c14e861f0c4a) (w 0x22bc04880e10e22 0x2c846c147118fea 0x44c30086051172 0x14c51981290c8a))) (q (q (w 0x14b453d876f0ee6 0x2314245840f0b3a 0x13b438d85570c9e 0x26a41b08cb50966) (w 0xa74312827b17d2 0x38461988bb052e 0x82c3fa88af0122 0xae432788c48e27)) (q (w 0xa6401981cd0aae 0x22c44d4844f0c4a 0x1c4c18986770636 0x244070820b0e22) (w 0x732105c7f5115e 0x33ba388c0330aae 0x18c445c84771642 0x231c45d88bd0e27)))))) (q (q (q (q (q (w 0x113c259842705ca 0x189414c82330e22 0x3612531c8af01c2 0x12cc5318477081e) (w 0x8cc45c8711089e 0x189420d84270532 0x298e45780e11176 0x22ec23b837f15e1)) (q (w 0x12cc5f483611866 0x1fd445780911352 0x11a402281289633 0x2c6445c8cef8226) (w 0x22fc13d840f0ed2 0xdcc2ab8bcd0532 0x15fc0708c331176 0x1fd44578be90c9e))) (q (q (w 0x105c04c4d5f8122 0x83411783bb011e 0x9e40cd831f09ee 0x4a414c811102c2) (w 0x1c0158033005a 0x4a220bc3d906ee 0x38420b4d658226 0x19c220bc9a917d2)) (q (w 0x105c3894d7796da 0x26a42598d5f117a 0x30cc45d82e514c6 0x82c46387f5115e) (w 0x22c415c88c50c9e 0xcc67244178122 0x18945f489a91abe 0x231420b8297053a)))) (q (q (q (w 0x22bc04880e10572 0xa5a20bc8b10fea 0x1c4e07086250692 0x8cc31385510399) (w 0x1eec45f45518532 0x22e442d85790a06 0x44c087804d0096 0x104458c4a6381e2)) (q (w 0x22e445f87f70b1e 0x4a42338be500ce 0x30cc45d871114c6 0x1fd44578be901c2) (w 0x82c46386290122 0x298e3fa88af0392 0x298c58cc3490539 0x188c13d876906ee))) (q (q (w 0x128c25080e10aa2 0x6245f483d909ee 0x1c4c4d48c330416 0x1fd44578091082e) (w 0x33960198b188aa3 0x15444628d5f06ed 0x2fa44d483d919ca 0x24407084170e26)) (q (w 0xe9220bc7f5115e 0xcc31f88b91642 0x186c0708be90532 0x18244d943a58c32) (w 0xd2434c4551950e 0x105c30d8297074a 0x2440708c331176 0xe9610587f5115e))))) (q (q (q (q (w 0x2a1c2c78b711641 0x122c31486550f16 0xb943888651118a 0xa5c14c82330966) (w 0x186430d8be91352 0x2440708c331176 0x82c46387f5115e 0xde42b94417874a)) (q (w 0x19542838a868d33 0x2dc6208852c8e27 0x1c4c42d817b0fee 0x195433687db0eee) (w 0x82c463862905ca 0x105c32688c50916 0x1c4e61988bb074a 0xf641bb8c9514c5))) (q (q (w 0xcc311820b1866 0xa743128be9196a 0xae4458818904f6 0x193446280e1052e) (w 0x22bc04883a5082e 0xa5c31289a90fea 0x1fd4457809101c2 0x20ec0c48d608123)) (q (w 0x231c61988bb0996 0x105c32688c50416 0x1c4c048420b874a 0x8cc0e640918416) (w 0xe962eb86808417 0xfa42f3865d1401 0x262c22c868b0d12 0x27fc322441792ea)))) (q (q (q (w 0x1fd60828b7a8e27 0xa2e21e828b0a99 0x15c62b985710ae9 0x257c2ef8aa71ab5) (w 0x272c4b7828a94c7 0x140c295428b8c6e 0x325631b8ac69867 0x2c3a6adc3790d41)) (q (w 0x25d422d4d5f86fe 0x169429f855a9ac3 0x349a6c4c5c31b0b 0x11a2693c4b30996) (w 0x3543b44d8b884e 0x2d842b44d8f81d2 0x1dbc3048d609b23 0x2be2549c52b1526))) (q (q (w 0x358604888190672 0x149a5eec36717b9 0xafc4624a919522 0x365604888191b27) (w 0x18f42d2853f0ae1 0x22f42ef88bf1b2f 0x347c2e28d998bba 0x366e6ca86551302)) (q (w 0x366c3188d991a3d 0x35126cccd950caa 0x18f445c88bf01fa 0x25d404888190c7e) (w 0x36644638d7d1316 0x358445885270ede 0xf3c39f4d999b2a 0x181430684970a8e))))))) (q (q (q (q (q (q (w 0x366e22d88cd06f6 0x231c6cec6911405 0xa1c4574d9f898e 0x17140408d270a9e) (w 0x1a4446386550c62 0x358445884311406 0x179434242879b2a 0x10f43048a791a4f)) (q (w 0x367c14388b70c6e 0x29c41d18d9b1172 0x25bc4bd89751316 0x48402b805b1396) (w 0x1dc43b78773023e 0x21dc207852b19a2 0x24440c88c11166 0x36646ca8d611162))) (q (q (w 0xa1e15888ae80af 0x1aa26cdc57f00ad 0xebc46680f501f6 0xfac39d4d9f8e7e) (w 0x262c4ba85e506f6 0x196c24b8d8287d7 0x1dbc4ba83eb1b3e 0x280c45c840f0a56)) (q (w 0x206446088b310ee 0x36641e48d950122 0x367a24bcd9b06d6 0x22e43b7897507d6) (w 0x12dc20784270a56 0x125c34888c7088e 0xf241b3836b116e 0x22cc43b8d9b06c2)))) (q (q (q (w 0x22c404888191182 0x36642598d951ac2 0xfac2638d9e892f 0x165402b84b706d6) (w 0x194434888c7081e 0x2304459887712ea 0x358445880911032 0x15e24b8d991b2a)) (q (w 0x117c39dc9c50acd 0x366e3b78d7e9b33 0x30fc45c405780ae 0x15e6ca849700ae) (w 0x125e3ba85c31ab1 0x16944c58b55117d 0x103c2958c3f0ede 0x280c34888c70caa))) (q (q (w 0x262c6c686849ab3 0x1954207852b0ede 0x22fa6cfc691118e 0x19442ef8da18b4a) (w 0x14ac3b7898b0d0a 0x15c45e8d9f081e 0x368e6b088b11b2a 0x25d44af8da10ca1)) (q (w 0x368c29586090ede 0x356445c8d9f081e 0x35844588057117a 0x18c464240579b2a) (w 0x123440c4d598a76 0x27dc2fc4d618122 0x36562ef8b5513ef 0x111a6cfc57f0c9d))))) (q (q (q (q (w 0x103c2914da1884e 0x15e6b080569b47 0x285a119c2330e21 0x2be440c4d6186ce) (w 0x29c2334da58122 0x1e2053c63f0146 0x48c09b80950412 0x1c5407c86bd0da2)) (q (w 0xf342108a790dde 0x54421c843b0a5a 0x1b644eb877702aa 0x1f743eb87db0d9e) (w 0x131432a86330cda 0xb94189883b118e 0x1da400d8b0301c6 0x23044598877014e))) (q (q (w 0x141c28284fd09f2 0x2cc6d280571642 0x20646c788b7090a 0x358c55940798122) (w 0x231c32a8633082a 0x6043fb864d0d22 0x141c42d863f1b4a 0x24440c848500ae)) (q (w 0x38c018883b098a 0x188c13d82910ed2 0x2c846c788b700f2 0x6046d2407980ae) (w 0x24455e8818812b 0x28041958686814f 0x22f42e685cb1b1a 0x25ec4c580810cde)))) (q (q (q (w 0x132c05387710ede 0xc44572883b0476 0x22cc43b88c305ca 0x141427e88791182) (w 0x3e632a8da500ae 0x22da053c97f014d 0x29c25984c31416 0x72c45e8adb0c62)) (q (w 0xa5c14e827b0ed2 0x1a44463865501f2 0x1e402b8b211b4a 0x13140bb883a80f3) (w 0x18fc03c864c81f3 0x2c8203cc0571642 0x4de6d280571b3a 0x19b4343832f1919))) (q (q (w 0x172c4bd898b1b1a 0x1dc43b78adb0b9a 0x21dc20a852d014e 0x141427e88c11166) (w 0x3e40488819090a 0x195402b850710b6 0x369409b88c70c66 0x29c04a87f6814f)) (q (w 0x25602b850710b6 0x45c04a8b2f116d 0x2c84283863f10b6 0xa1c02b84f900f2) (w 0x20646c980911032 0x17c5f840578122 0x25d451c8b4680f3 0x29e14f8686812b)))))) (q (q (q (q (q (w 0xeaa07cc6951b25 0x177c09bc0950e62 0x11fc1bf805f0826 0x194431e88bf0afe) (w 0x2314501864d1172 0x24440c82bf01ee 0x1394341428790b6 0x66414387f68523)) (q (w 0xa1e02b88bb030a 0xa1a1e6c14f02cd 0x22ec048881901f2 0x2d84343405780ae) (w 0xa1e5d9843c81f3 0x2c041d4811f08b9 0x10f43a6875312ea 0x12245ee411f883a))) (q (q (w 0x1af620e8c1c8cdf 0x2be2368ca990879 0x15e048881900ae 0x1bbe24083670871) (w 0x1fde29d85810a91 0x117241dc4231365 0x3574643485b81fa 0x1d224bfc9030b26)) (q (w 0xc42244a998caa 0xcc40b34ab3888e 0x25e428387eb0dbe 0x44448a886115b7) (w 0x23fc2338d7d01e2 0xaec23588e1103e 0x12ac256812b056a 0x2bfc0a84b2f8c7e)))) (q (q (q (w 0x1d340e186d90f66 0x121421d88cb0eae 0x210440f80bd0562 0x2b6c430813b0222) (w 0x4ac1ab83550986 0x19540788b2f1166 0xd3c55988f70c66 0x18fc25584670152)) (q (w 0x46256dc4ad094a 0x2b6c47f819702da 0x119c6be80a9122a 0x46631f84ab095a) (w 0x193c6a485a9120d 0x141c0b386dd0fd2 0x119c078811110c2 0x18fc25584ad0256))) (q (q (w 0x23841938b2f1166 0xadc40f4adb8232 0x4644708adb15ff 0x2b6e15b88e08233) (w 0xd3c32785a916e9 0x46447f84670152 0x12b41da83bb1216 0x2cbc459863f0956)) (q (w 0x2cbe2d483948233 0x2d1e26186331931 0x2b6a5bac2b11195 0x272c5a389151afa) (w 0xd5423f885b0eb6 0x32d25eec8fb06a6 0x323614e829704f6 0x358e004888506ed))))) (q (q (q (q (w 0x3636420813b10c1 0x19fc6c7c31316e9 0x12bc15b88e10d22 0x18d454c4d93894a) (w 0x216c3ad835704e2 0x11326d2c35306aa 0x39c1888da7991a 0x4842bf83a89b53)) (q (w 0x132c0158151040a 0x2104132834f196a 0x22cc6d48ae51ac6 0xb9415b82bb11c2) (w 0x232c636844d1b4e 0x23dc6c989151b4a 0xd44485888717ba 0x129425683b50256))) (q (q (w 0x1d7c58087630db2 0xd4c1aa847f10b6 0x31b4224412191f6 0x2e8c5a68d8c97bb) (w 0x1d6c4e58d53122a 0x11fc42d8aa70fd2 0x2f7447b835306aa 0x2dd447f84a5095a)) (q (w 0x10e2090c8fb0242 0xd3a5eec0bd098a 0x2acc2248d63814a 0x2b7a6c6c4a5095a) (w 0x2c041a883530afe 0xd4c35a8b469b27 0xab447046b586aa 0x218436b88409b4b)))) (q (q (q (w 0x2454319817f0316 0x1b5e0cb868f11c2 0x4ec430810502cd 0x180421b84c51082) (w 0x1b7c4e587e913d2 0xc9c3b1875b154e 0x1a444708a670a02 0x23fc23786b5122a)) (q (w 0xd541a9864d0dae 0x23dc47d812b06a2 0x464090881f1b1a 0x1ad62ee8d968243) (w 0x301236bc2ad1195 0xd4c0828c2f0a1e 0x5fc40f4c0586aa 0xd4c23a885a9b53))) (q (q (w 0x23fc6d48dab86aa 0x2c1a6d6c3530d42 0x2bfa583c46f0a02 0x1dbc58388ff02fe) (w 0x4ec4208dad12ea 0x118464087628277 0x2184082850f15ff 0x4ac1aa83530276)) (q (w 0x363447b413b864e 0xc4c4654c818276 0x24544d0863b0cfe 0x2f45ee8b57087a) (w 0x36b6470835106aa 0xac446580e312e5 0x36b4420813d069e 0x11d46d5875b1396)))))))) (q (q (q (q (q (q (q (w 0x4f647084a5095e 0x25ce31984d11931 0x21026d6c69113b9 0x36b418b88cb0d4a) (w 0x2d1c48a86910cfe 0x11bc533875b1396 0x4f440f819711fe 0x32044708d8d11ee)) (q (w 0x46447d81210c36 0x1294257835506a6 0x48606f8d628233 0x8d41a781cb0bb1) (w 0x4f614b829d04f6 0x334352c0dd069d 0x232c1898681027a 0x129425783b50566))) (q (q (w 0xacc465413d922a 0x18a4332897e895f 0x294442497f827a 0x19142bf88fd069e) (w 0xaf404887c10fb6 0x2d1c26189cb1442 0x26a447b48fd8c52 0x4f44bf88fd1903)) (q (w 0xacc46584ad094a 0x4f42418c80827b 0x129425682b31196 0x4f40cb88fe827b) (w 0x244209ec1191222 0x207c08c88fd857e 0x167456f413d827a 0x207a4bfc35106a6)))) (q (q (q (w 0xd4c4c94c81857e 0xae4470499386aa 0x464488813d1b1b 0x4f60e2829c8233) (w 0x36be0c5817f0281 0x2bfe1aa835315fd 0x36c616d83110289 0x22ca64fcc9f0a99)) (q (w 0x36c414e81c3057a 0x50a6d9c121069e 0x310416d8db582fa 0x4846d980ad052e) (w 0x6240be81409b67 0x36e62088a7a9b6f 0x2efa6ddc64108d1 0x1a925dfc35706a6))) (q (q (w 0x22146d846a5814a 0x166451a4dbd827a 0x121c188884112e6 0x19124b9cdbd1206) (w 0xa740d78599193e 0x121c1ab835112e6 0x36f44818db311ee 0x70c1a749738d4a)) (q (w 0x327e14b829d04f6 0x1a944b989150626 0xaf404882b31196 0x232a048cd8d0232) (w 0x18b431788f71b66 0x24608c8d8d0122 0xd3a352c4f10d01 0x32024b9c0a501ca))))) (q (q (q (q (w 0x140c57f40918122 0x5d44308325020a 0x36f60b681289b67 0xb6c1568b031195) (w 0x2c0a6dfc8e1028a 0x36fc47086d7063a 0x370636e81669b7f 0x36fe08c8dbf069d)) (q (w 0x207a506c68f1419 0x51c0a28adb02ea 0x36fe08c8dbf05be 0x51a6e1c6151af9) (w 0x56c33f866102ee 0x36fc08c83170d22 0x1762330c0911222 0x207a6e2c6510b56))) (q (q (w 0x2c0c46582b11b6e 0x19840a282df05b6 0xb7e08c834f1b7e 0x4a46e2809700e5) (w 0xa5c5ba4097869a 0x119c1fb84688cc3 0x1986330881e96eb 0xb741ee8691012e)) (q (w 0x2a405280090422 0x6246da4097815a 0xd4c22e42dd8cc2 0x18fc23343dd86aa) (w 0x19f404b82dc8cc3 0x2b405286910cfe 0x29414b86d6812f 0xb7647080ad815a)))) (q (q (q (w 0x36fe1aa8353161d 0x282a04bc09705b9 0x370c47042dd89da 0x36d204bc097015a) (w 0x36fa056c2db062e 0x36fa6dac46f098a 0x23dc22484b308ee 0x2940bf88ff1b6a)) (q (w 0x4e609c8841015e 0x4e40a1831d0dad 0x50a09cc8e105b6 0x2bc31f846702de) (w 0x4e447d81590152 0x2b604b82db015a 0x272c09cc48517b9 0xadc6c788e08daf))) (q (q (w 0xb7c04b80ad103e 0x25e04889110232 0x282a056c3d90895 0x112216fc4271996) (w 0x332c22440ad815a 0x327c6d880af17bb 0x238445988cb18da 0x31b615b82bb0562)) (q (w 0x1b43fe84771b71 0x193c2bf8dbd00a6 0x2bc1ae814106a2 0xb7c5ee88fb0c32) (w 0x132c636881f0242 0x23fc48a88871082 0x4866c9861280db 0x195423b82710c6a)))))) (q (q (q (q (q (w 0xd543278c411196 0x23ec312861906ae 0x36cc47042df884e 0x4ac21388fb05be) (w 0x2444888097122a 0x56e0ad844885bf 0x1d6a16fc97305be 0x9c431a8a999532)) (q (w 0x2c0c23d88cb10b6 0x1894213815f11f6 0xd541a9844b089e 0x364c3274c6d86ae) (w 0x109c47d885b0ebe 0x12341aa83530c32 0xac414e88ca9997 0x32d4665844902be))) (q (q (w 0xd3c4b9891518da 0x25c03682df103e 0x23fc08c80911222 0x57c057815a82bf) (w 0x244408c806d12e6 0x2efa036c0970122 0x2c0c6b140af8b22 0x19b446582e5052e)) (q (w 0x1ecc3ed826f04e2 0x12045a3874d1442 0x18cc261835706aa 0x1b447b88ff0caa) (w 0x232a036c097122a 0x19544f44119855e 0x18f42c5890682b7 0x159a0afc57f0c9e)))) (q (q (q (w 0x177c4c382df96c2 0x22ca4b9c35706a6 0x193c2d48b0388d6 0x31b6483863d168f) (w 0x57c32a832712e6 0x244404b891500da 0x18c464340978122 0xb7c5aa4ccb9206)) (q (w 0x19541ab83530bbe 0x23826c7c9071ac7 0x25e0368097032e 0x11fc2ef873b07b9) (w 0x18f447d890701fa 0xd5c1a9864d1406 0x36c434a8ada9b63 0x24440368097103e))) (q (q (w 0x15fc328406d8122 0x36ce271844e812f 0x244488815f00d9 0x118c026846680db) (w 0x57e6c987528123 0x18c46438a450f09 0x16ac2d48903120e 0x15fc1a982bb1166)) (q (w 0x57c64c4a45922a 0x57e31984c30902 0x10b40af8daf11fd 0x23dc31f800f0122) (w 0x358e27c8d629933 0x262c28b896910c1 0x321c0af878511fe 0x13e447b86330afe))))) (q (q (q (q (w 0x241a0afc9151932 0x32640af85a51ac6 0x363a0afc9150afe 0x24423484f90722) (w 0x207c089815f084e 0x18fc0368915148a 0x1504598415f8afe 0x36c223814506e2)) (q (w 0xe3400982dd09da 0x3c08984690722 0x18fc21380910956 0x1234329812085bb) (w 0x23fc13886390c4e 0x31c428b88cb0f72 0x15045988145028e 0x3c1ab83551206))) (q (q (w 0x109c31f80910956 0x1b40af82dd103e 0xaec45941219216 0xb7440f81210b56) (w 0x486485806d02be 0x13c43528d79088d 0x50410882db05c2 0x16942348173028e)) (q (w 0x24425581210722 0x18fc036800f084e 0xaec40f412182be 0x2e2c08c41738226) (w 0x1c007814705b6 0x16942d488b300da 0x5cc232411982de 0x1b41c881191166)))) (q (q (q (w 0x12ac04841198b52 0x18fc0368119095a 0xd4c2408ade8233 0xe34232414786a2) (w 0x4c0b9c11702df 0x3c27584e90282 0x34cc244881e85bb 0xb7429b83ff1b5e)) (q (w 0x244216800f1216 0x51e0a388ff0d1e 0x330216ec57f0c7e 0xb866be88e1064e) (w 0x1f9c16e84f90c7e 0x2efc3cc87971586 0xb8216ec57f1166 0x13e46a0863f0fce))) (q (q (w 0x16ac481857f06a6 0x1e64561814685c3 0x16ac48182e118ea 0x23dc08c890705ba) (w 0xd4c2bf815f0242 0x369208cc63f00da 0x109c04841218d22 0xc9c4b941478c7e)) (q (w 0x46608c8c3e82bf 0x157a16ec11708d9 0x11a2170ca8f06ea 0xc9447044ad8096) (w 0x1506082819115fe 0x1a962a389710bf1 0xd4c23b8d93176d 0x140432787b986aa))))))) (q (q (q (q (q (q (w 0x2d1c47f49738c7a 0x46447d863d12e6 0x18ec060843c92e7 0x57a522c35106aa) (w 0x245447086550b16 0x30b20afc68f0d2a 0x2bfe328864d0c2a 0xc4c0a2813b11c1)) (q (w 0x242c60382db063a 0x2bfc47b813b82be 0x36c440f414582be 0x4ec47b882101c2) (w 0x3c0a289030b0a 0x19ea09dc8ff02be 0x2d3c30a837707b6 0x241c0af84e50c9a))) (q (q (w 0x5142d58b02828b 0x3aa0a2c8ff000e 0xb6c0ae813f02fe 0x51432486150cfe) (w 0x4ec0af8007001e 0x51647f84e5120e 0x290c30c85530c91 0x308c410815782ae)) (q (w 0x1394483815f028a 0x5fc430414591fe 0x5766d58995103e 0x62c420482186a6) (w 0x291421e881f018a 0xd54410875b1396 0x18ec23888ff06a2 0x51409d88cb11ee)))) (q (q (q (w 0x25d40ae413b920e 0x11c43198d2b0e9a 0x51647f83530862 0x2b6a0aec00f1b5d) (w 0x162c1d14821830a 0x208440f484187fe 0x23dc273814102ba 0x3c25984a5028a)) (q (w 0x20846d4414591fe 0x65c60288e082bb 0x15040a0482190c2 0x218409584f90956) (w 0x50442085368283 0x11fc42d875f1602 0x5140ae8821103e 0xd4c0af813b122a))) (q (q (w 0x23fc007835106aa 0x4644b988fb120e 0xd4c533413b80da 0x2b7a0a0c47706aa) (w 0x2c042c5835106a6 0x23ec23b81410ebe 0x4ec4b989070232 0x245434888e08233)) (q (w 0x2d543458655064e 0x15ba09dc5010bbe 0x29ac3ca84610546 0xd4c2ef813b0fca) (w 0x4ee280835706aa 0x25fa0a0c06b0405 0x299c0a2c75f1602 0x57623c835506a6))))) (q (q (q (q (w 0x11b2151c50710c1 0x3204488438d871a 0x167439c45418232 0x1ce6316856f92fe) (w 0x109c4d484a51b6d 0x23da257c00f095e 0x363424584af0e72 0x1b608c891100da)) (q (w 0x12be15c817d11c1 0x12bc43081451325 0x244403688fb08f2 0xc4c09e406d8232) (w 0x18a431589151206 0x24440368c80828b 0x1874048406d8232 0x65c6c644af8c2a))) (q (q (w 0x46448885410e73 0x1d22036c06d11fe 0xf7447d411984e2 0x32022a0c0f10226) (w 0x10bc05847398e72 0x2c608680cd04f6 0x157a0b7c11302dd 0x144c52048218a7e)) (q (w 0x25ce34989dc9083 0x2b0228fc17f0a3d 0x2bc483497f85ee 0x1ce43268910815f) (w 0x18f45d689069327 0xd5c1a9857f1326 0x264e51c87391222 0x1942520c58118e9)))) (q (q (q (w 0x264e39c89111326 0x291639c86511221 0x2b0613084130bf9 0x6540cb87fd11c2) (w 0x24442ef8db1103e 0x15fc4c987a50e72 0x2ed448347fd948a 0x1ff639c89110ffa)) (q (w 0x2424c9c2370bb5 0x16a43274a45885a 0x2b7e665891495b7 0x24443fe815f18d9) (w 0x280c47d415f8e72 0x23fc2078d3308ee 0x1ce6580857f02be 0x280c47d847714cd))) (q (q (w 0xd541a987390ebe 0x1ce6328815f11fe 0x57c47f85010f71 0x18f409d89068f73) (w 0x57c47f87b90c9e 0x2bc459413b8e72 0x28e456f85ab0b4a 0x34cc399873112de)) (q (w 0x23ec31f864f0afe 0x23fc20786650276 0x2dfc2b340af82be 0xd4c2ef858b1a66) (w 0x18fc56d47b986ae 0x1ee4483813b11f6 0x1ff60af88ff081e 0x23843fe82b51165)))))) (q (q (q (q (q (w 0x1ce405789150d22 0x1ff64db868a815f 0x159a090c1210e71 0x177c30987971b3e) (w 0xd5c1aa83530caa 0x9c409d88fb0c7e 0x184e09089150c6a 0x193c5e6857f190d)) (q (w 0xd5432a87b30f0a 0x4ec47d863f06ae 0x18d43098907122a 0x4861388121122a) (w 0x2b7c2e286311aed 0x32341728677122a 0x12cc1ec8377000e 0x109c4d48be901c2))) (q (q (w 0x12342ca88f7103e 0x57c47f89030902 0x2bc09d88fb0e72 0xd3a309c1211196) (w 0x384058837319de 0x23dc40f842717d2 0x23fc0368481091a 0x4ec47d863f02be)) (q (w 0x184c09088cb015e 0x48606d8a0a815f 0x150209dc0af11f9 0x80c094857f17ce) (w 0x1ac10e826503b6 0xa7464f8279037e 0x3841898297028a 0xacc45988e11196)))) (q (q (q (w 0x242c44382bd0572 0x4ec40f80af1222 0x44c086834e828b 0x23fc24581448a83) (w 0x516057891102be 0xd3a309c42b0d55 0x232a39cc06b00de 0x2bc48882b313f6)) (q (w 0x23f6078813b103e 0x3c447e86130e71 0x38415e88b300da 0x2bc48882b31196) (w 0x149a309c13b103e 0x25d4430876f0a06 0x1aac23c83dd0216 0x1b4058842b11f6))) (q (q (w 0x2bc488815f11fe 0x1b609d881f01c2 0x11e41ee857f167d 0x9940ed88fb0406) (w 0x2b942a0834f1206 0xa5c0d781c3038a 0xd4448588870532 0x24440af88ff06ae)) (q (w 0x4ec40f8739015e 0x11e454c83dc8a83 0x57c47f835706aa 0x9bc05789110c52) (w 0x1aae1ca846287bb 0x2b427b83bb0942 0x2b940ee862510c3 0x32d4646834503fa))))) (q (q (w 0x23ec5fb81130312 0x221c2a0861b07ba 0x2454314815f1216 0x1b439c80e1028a) (w 0x238415988cb0c26 0xaf445984b30572 0x4ec40f80af1222 0x184c03687390252)) (w 0xacc45988cb01c2 0x207c0578911057a 0x36c4b30276 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(43,1376296),(54,14832803907),(60,12101532535097787621393),(62,38884340957047103400135936313234882695),(63,3189150858733221330172583010611119795462086660),(64,1711436586065633340),(68,102265185853589),(72,1108007568553951367),(74,1022571721747150195846537592854),(75,17181909097),(80,130869245464505973024653331),(83,210014909087783),(85,38884624925633510633441467725497163912),(86,117112082899092),(87,2039875),(88,968373436022988947),(90,1382790497486574173689316830798016512346079236),(121,14647012050794166018052),(124,197370525368382),(140,15385134060406556999733),(143,2353017032151343276110183269605396),(144,990910129816969369),(155,2231322579062941979622203533213704),(156,12544222866020157857817),(157,548889),(158,1031427680908943508),(160,8560081976655523029127),(163,1121518367436087431),(171,5192923331458787924176897119510676),(173,210015110283329),(174,66526963753027),(175,1843267),(178,309520072470535032055397605405),(183,999917328669024391),(185,999917328669073543),(221,10773132750418941878276),(222,10773348923201055662084),(230,1026915284316102788),(231,1026919682631049348),(236,10847144907794660253702),(241,74357498236005667501834374),(242,126455515504774),(261,68915450241121649538793604),(266,12886466718),(278,1153060604975915181),(280,12101532535097921773576),(281,70427197824966591354544276),(287,210013029539887),(290,32644834489262066599731217),(318,102266662445202),(323,19275996696640531701773557191911440404),(324,4612122919274128515125),(325,8458022326779910829354518493823029),(328,9445872506202488479932),(337,86867928932419),(363,1270082716897075218),(364,126035017979635242799349786),(366,74357129229057803179778183),(367,14130701413602044952646),(368,76473118411324070242320516),(385,117268165960611931365933084),(386,1585320401255989277),(389,8633927506343123763357),(396,12618117933655130808351),(409,563005484597239837),(410,4612181471567781806128),(423,80273342496835),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(442,116561924366468),(443,125358017388676),(452,12027736550504854511622),(454,74357129229057803783684231),(457,117661570228358),(458,126457663250566),(466,9335178527112722612397),(471,15053020595190753755202),(473,923326993851793540),(476,932334193106534532),(479,986377388634980484),(481,119860593524899),(486,708130115659372115451963482134),(489,128452353245149422426816524),(498,13208337187768711651407),(501,15237433991633413210191),(504,129661352860747545828704270),(514,15053020599039849799746),(517,1139540462862303411),(523,4605248178840402741876468527505210446503575586),(540,12544200349672429617172),(544,287231408959931151598462992404),(562,122060220711062),(565,1843241),(587,1589900967972503632),(590,210015110414430),(591,126941712488478997090025498),(598,9076766473646993891463),(599,138003609215111),(619,77380587498735597255950484),(655,8302039255747332259993),(658,12581116359116990382160),(664,1139548159779528892),(670,1819510331262394434),(677,107598714970261185723138084),(680,2535588431865492539137347958571030),(682,9445872513349582291125),(695,544999333096521795),(696,9187586565073144701154),(745,13429788191944442740780),(748,130307430383788),(749,138554371571884),(759,16040902862),(760,16040706222),(773,4612154449419322048543),(816,1121518367436062870),(817,138555311210682),(823,12544240884268098887705),(844,9076870068535266394183),(847,14351864145614343290884),(848,1540284404713824326),(849,14647012050793696116740),(850,287235338559212775893325447236),(851,14352044302795457003554),(852,15089733908562725355524),(853,74357424408490929508958342),(854,15385471817183799189524),(855,4612140932573193478180),(856,210013029818430),(857,3547445),(858,136904701681775),(860,3318025),(861,3350793),(862,3800425643785836609558),(863,124826092160020613624643610),(865,3252501),(867,3350807),(868,17282012686477014263275389263913598984),(869,12138353931013465473032),(870,563005484463259684),(871,3547417),(872,59157542118928731860879054290394054676),(873,3318043),(874,3350811),(875,15385021453371428806681),(876,3547421),(878,3514655),(879,3547423),(881,3252517),(883,3350821),(885,3252519),(886,3350823),(887,12544240887017348177940),(888,14610298719827390726178),(889,14499618272979467206722),(890,14905446625006743552034),(891,15089914065743839068194),(893,3350833),(895,3416373),(897,309515538445300146136183808029),(898,74357424376962982599639174),(901,2109625641027444646751467171266582),(902,3449189),(903,3252537),(904,1049447026616762533),(905,115466288269733251592683582),(906,14794766178158820032578),(907,14942340130748496445506),(908,9187514494829219438726),(909,125358017388709),(910,129202415255684),(914,4501469478079372689496),(915,3547457),(916,3187015),(917,1769970735361318978),(918,3252551),(919,15053002578593220976646),(922,486437142831374353),(923,99438428722307900170190916),(925,12654961887705280823366),(926,126035018123768025208995866),(927,14610298737421724516418),(928,129661795582611912733114394),(929,1787985133870800962),(930,1837524729771876418),(931,80273342496803),(932,15385134060406556999730),(933,15532708012996233412658),(935,114852565098911130903347229),(936,9298023808193663434908),(938,309521584107501461302619562044),(940,250092300902524068195958235158),(942,3800421128089903693855),(944,9076870067985174544455),(946,15790962430028167135282),(947,80273342496875),(948,756685010740740136),(950,1026900988382969956),(955,3514721),(956,954843394345042004),(958,864771401797632064),(959,1134987379439861884),(960,963850593599782998),(961,1035908187637710950),(963,197369719930942),(964,70428378560720089900269721),(965,4612231011163079114812),(968,136904768757953),(970,3449191),(971,3481959),(975,2515288693821595319438654726225964),(977,684627416702812184),(981,3481969),(982,1008886589873487968),(985,15237560107816880586802),(986,810728206269186100),(987,657604719426961424),(988,56630755065923),(989,4464634540025644245014),(990,623997044066210344282984095880),(993,4464634542774020341777),(994,2353014560200310521600772239818774),(998,1031448572636463213),(999,881448370804924729786653646889),(1001,56497382744171945496208457852261122116),(1002,8412530547011919970441),(1007,563006585048629286),(1008,1117012568181407864),(1018,287230502265566441726428831764),(1019,13134604257418516668452),(1022,4058720597062909034558),(1023,9445872513899271258316),(1040,1044962122512498852),(1053,29319919527921814285770774),(1056,76472860116370793573269658),(1057,287229897655078177119402115092),(1069,12617969311018801217561),(1072,343045504282685230112742037271485411917958),(1073,711649014467035166),(1090,1031423831812767891),(1092,13577366645385034473489),(1106,125358553636981),(1114,1035926876180766772),(1126,8052963392049588138165301995028484),(1137,126455917699124),(1148,815249400431542405),(1152,563016479713959967),(1154,810733703222796349),(1156,138553766912117),(1158,544757999263912821904232202372),(1159,125356406153333),(1161,1116972980930379896),(1163,633901773896644841369205645522),(1199,12618036870511575359570),(1200,103366958043227526810714191),(1201,1008923978503233625),(1202,846776247090651269),(1203,210015110283326),(1204,210015110283295),(1205,12617996333166656921622),(1206,7708157486397560813708492415868996),(1207,3416421),(1208,3023205),(1209,9335178524913699397813),(1210,3383639),(1211,2810185),(1212,210015110307871),(1213,3416445),(1214,1715924790651093072),(1215,14020088513050674995245),(1216,309521886338974382107604516952),(1217,37783433323428041827483725),(1218,1071984270166614182),(1219,210014909030462),(1220,12544308438262644121620),(1221,3383679),(1222,3137917),(1223,1031423832416747653),(1224,689133764974657566),(1225,138554371571901),(1226,1540278907021344799),(1227,37783211994028202860871728),(1228,309521886338983395354844299344),(1229,945894392933638166542572634174),(1230,99515734925349),(1231,1157564209166024768),(1232,1157562001754161216),(1233,1134975282261262366),(1234,13208364209916567396422),(1235,1724945185521860696),(1236,990909030104211609),(1237,2810197),(1238,1116958684728524830),(1239,1032479775975929111078129664060),(1240,106113140523038),(1241,29319919527920164951179286),(1242,3137889),(1243,1724931989905801296),(1244,103669669072943054303297556),(1245,16712007911),(1246,13577348634285194215472),(1247,1008890435613491230),(1248,1013415479542808606),(1249,84119082500126),(1250,2941271),(1251,10441334576763365851202),(1252,107598678058756989319151652),(1253,3416405),(1254,2892117),(1255,8597047495454515265576),(1256,29319919527920164951179334),(1257,1932097572764876880),(1258,1724931989905834064),(1259,3449173),(1260,9076811512392851906713),(1261,210014103650387),(1262,9445872513898734166197),(1263,1873550777474809936),(1264,1535780805422022736),(1265,210014908956695),(1266,210015110414398),(1267,6863004042621361627236),(1268,210014908956737),(1269,869281599769002012),(1270,35062649212482430412439572),(1271,689132662241525788),(1272,1585320401323090000),(1273,70729281728435107755532450),(1274,1139548159443697773),(1275,1724939137671037008),(1276,9150274193224595308596),(1277,959366236701114504),(1278,9297848145814540156980),(1279,210014573412414),(1280,2150158270771006118241827568320546),(1281,17181909207),(1282,103366240968851),(1283,117110606307475),(1284,7748722335223546645038959518269460),(1285,120960709206164),(1286,9335178538108174377117),(1287,1585320401054654544),(1288,4612122919274464018463),(1289,99135754527527676150095889),(1290,2924885),(1291,19275915559573569796066474858350149652),(1292,1026904286045216792),(1293,1008928925903208603),(1294,1139510223473713300),(1295,3088727),(1296,3514709),(1297,9297843613625530097688),(1298,810732052009189428),(1299,954847240085209152),(1300,963854439339966528),(1301,86321931223104),(1302,1693419988130259032),(1303,86321931223070),(1304,127554691555464),(1305,3449209),(1306,1535794001172299864),(1307,1013428126947205270),(1308,3383655),(1309,108505372441484010185310244),(1310,210013029883966),(1311,210013029646387),(1312,196819494412358),(1313,1139534415078654100),(1314,1108007568822427783),(1315,8560158544446727987336),(1316,115465033769530252841173014),(1317,15237433991633413062678),(1318,4464548962835691454486),(1319,85838345315539249942134796),(1320,1585388571379613776),(1321,114852565098911131708653597),(1322,1711436585662906428),(1323,1711436585663037500),(1324,14020520860264573075516),(1325,1135023662652203097),(1326,954862083559333940),(1327,37783433390988083551780924),(1328,954846690396545048),(1329,3800466180030908219454),(1330,9150539889658148102169),(1331,12618009843965539008582),(1332,12101951378660568727622),(1333,3449175),(1334,3137879),(1335,14130629347210840129606),(1336,3449161),(1337,257520848090887017343499141128),(1338,31435650392710207794364424),(1339,31435650401717407049105416),(1340,2150145892881844370974053398265860),(1341,31435650392710207794348040),(1342,76170960756909156876255428),(1343,9298226493818341236872),(1344,9335106447525834768546),(1345,2535603292888878138225496202870864),(1346,37783211944483107388170269),(1347,309521886338924840862301749308),(1348,309521886338924839762521620540),(1349,2793801),(1350,8633891476446593253538),(1351,9335097462319832735908),(1352,4501442454832206774334),(1353,240188780625143531241325453334),(1354,105563317248024),(1355,368941194134894876015593128004),(1357,8458052039456695282286245492465732),(1358,105563317149720),(1359,141304157438017),(1360,15827743316089871466576),(1361,14130642861308592717904),(1362,4612122918174683955231),(1363,3514711),(1364,103366241001619),(1365,1711436585663037532),(1366,5132058759699407531524040141357188),(1367,102762273731957281459183645),(1368,140754200363239),(1369,120960574963845),(1370,299616552193177004852564869142),(1371,14020088513050675290204),(1372,1026926273861558336),(1373,12617996333166656921670),(1374,193520556802073),(1375,1544788004811014232),(1376,1657385142991724561),(1377,3514697),(1378,1585320401457315857),(1379,102762974766782726271574098),(1380,810733700538114069),(1381,3121493),(1382,117658348167263),(1383,1026919676791791668),(1384,114852565098911131373248581),(1385,12544457057050414456900),(1386,3547447),(1387,70730683680981960566825122),(1388,1026919679476473908),(1389,136905708331177),(1390,12101501009900530376712),(1392,309521886043754414385807376404),(1393,107598936367221066481573956),(1394,8633945525140149616802),(1395,29319919527920164951179295),(1396,59157542297214160414181783057531052100),(1397,3023201),(1398,3579082729849721864223),(1399,13023869738784070877252),(1400,31435650392710207794364484),(1401,454916894853079110),(1402,12101519024300046811206),(1403,2924873),(1404,12886278169),(1405,12886376473),(1406,1139547611433074881),(1408,3481929),(1410,9335097462319832473764),(1411,1585320400987529245),(1412,138549740404761),(1413,102765963206876661629493330),(1414,117659019165721),(1415,3579082729849721864262),(1416,117112081981461),(1417,15772155929),(1418,8560320698775009263749),(1419,4612208486567536721951),(1420,1157531219254345876),(1421,1108003719926767639),(1422,29319919509905216216023062),(1423,1031445275242299525),(1424,963862685744357416),(1425,1711436585126035516),(1426,117660630450262),(1427,29319698144471632696623133),(1428,20771540451175390903205337789456744468),(1429,138551351017525),(1430,4612122919274195361821),(1431,9187528000683587739782),(1433,14020088513050674896941),(1434,1441187619047702545),(1435,117659019165761),(1436,4612172464368661545008),(1437,1044961022799618212),(1438,118211795779732),(1440,1720442133703827487),(1441,2535603292888140214412753074626580),(1442,4612235505416387600413),(1444,1657381844389855280),(1445,102763306875727298473205780),(1446,12544348967910376710169),(1447,1139547610023633092),(1448,37782178872765186920652825),(1449,37782178872765186920652820),(1450,210014909030494),(1451,102763306749625409193877524),(1452,17613853160286055090968586459025743899),(1453,3137893),(1454,1724939137402404912),(1455,4612181471567312191536),(1456,3137895),(1457,302090618514056439836755607574),(1458,4464580488033418338326),(1459,1121523316177813670),(1460,12581147881015041622024),(1461,136904298913985),(1462,3121509),(1463,13171538285660035973180),(1464,1585320401323098129),(1465,9076811512392852299974),(1466,1108003719927685270),(1467,881516070503235678486193799188),(1468,126035128867289459990429732),(1469,287230502265566441726428758036),(1470,869298644079460476),(1471,2941257),(1472,1062975421308764229),(1473,102762421305909871135719444),(1474,841868142569722708600786780180),(1475,136349643374633),(1476,2231322579062941979623303044972566),(1478,257518127491184936533677473800),(1479,2941269),(1480,16040648878),(1481,13171443691373076185096),(1482,274853821881965740856030101538),(1483,14020088509750059696157),(1484,12654934857309208739848),(1485,117658348609669),(1486,1013415479542808639),(1487,105565196386345),(1488,13208620918393929523298),(1489,210015110225951),(1490,59155838735741777242160202555335680068),(1491,1013416029231235096),(1492,13208364209916567281702),(1493,1607845547359404080),(1495,1657384043480408112),(1496,13208422760010325221446),(1497,103065206253218178899132484),(1498,17181909223),(1500,71335072983970160892616853),(1501,841868142127126952721036771348),(1502,210021687205919),(1504,125356405981225),(1505,1035951622306185240),(1506,1135024764445753439),(1507,3481957),(1508,14130629347210840154134),(1509,117111142907997),(1510,16711999717),(1511,846776246755106969),(1512,4612231011163213332542),(1513,103366240837765),(1514,103366240018453),(1515,16644923433),(1516,126458065182804),(1517,1612345848116297766),(1518,76170591758968490734878868),(1519,9335178524911887360157),(1520,562998337772101663),(1521,56497220306621171344277607955120693330),(1522,9076843046387410083975),(1524,959382182505652377),(1525,4464580491881843695638),(1526,138555109113897),(1527,124807187701924),(1528,12101532535097787555848),(1529,124806717800596),(1530,8781690634858913120422),(1531,968391031027835033),(1532,25942836127355921462632720756362311845709443399697),(1533,68725315903519),(1534,1873557925374263376),(1535,13208364209916567396390),(1536,1855549574715605080),(1537,37783396443445195127889940),(1539,77380587629362529391050933),(1540,4612077878328575647773),(1541,16644571177),(1542,1950094376940568624),(1543,4612077878328240087060),(1544,1441187618913247249),(1545,12101532540046932475912),(1546,1612345298226176038),(1547,7748791668936527646585113314836560),(1548,14130629347210840129558),(1549,684626311486185496),(1550,3800425643785635282966),(1551,1134986279256465449),(1552,102763306898245296610058260),(1553,1139534415078768788),(1554,9335106449725394895010),(1555,102763306749625409194074141),(1556,959382179284066437),(1557,16644472873),(1559,1720443782971269151),(1560,9298194926832661831741),(1561,12986944725439730024479),(1562,1134993975838171159),(1563,1035914782559625239),(1564,1135032458745126981),(1565,7896021713497137275014),(1566,1720443782971244575),(1567,16712007895),(1568,869294245831483545),(1569,135802303979668),(1570,287231408812343685460319772697),(1571,130307430383781),(1572,8458230324885248585012813404741700),(1573,9445872512250003554485),(1574,77380587534779238151790760),(1575,141303889002561),(1576,210013231210558),(1577,1130538760830238870),(1578,13208364209916567396393),(1579,7822306782151550607506),(1580,63477776840811989927764015166089986110),(1581,968373436358566035),(1582,1153060609539449013),(1583,4612122919274464084030),(1584,436899197540278334),(1585,102762974748767778006278212),(1586,210014103674911),(1587,1585320401255989333),(1588,130307430523052),(1589,287231409033736143941413617684),(1591,990909030104211613),(1593,990909030104211589),(1595,981897982156210240),(1596,1657454962383061072),(1597,1720442134173540383),(1598,13135108664975164244003),(1599,1116979577060335711),(1601,14130629332913430413334),(1602,107599010154195162095173700),(1604,208915598712892),(1605,1711436585663029340),(1606,887312492832915590),(1607,14020088509750529499195),(1608,14020088509750529450013),(1609,208915598712924),(1610,12544240884268300673106),(1611,210014908588079),(1613,13134604256868827963428),(1614,1139542110049312935),(1616,869298644079050780),(1617,107598678076773038438522948),(1618,25636462686),(1619,210013029646395),(1620,881448370657337264750505599044),(1621,990910129817288852),(1622,1153060609606778989),(1623,114852565098911131976998957),(1624,990910129817165981),(1625,7708197100478817945883887129886780),(1626,108312969494662),(1627,1585320401323098143),(1628,1697910392007360543),(1629,8634103167071704154212),(1630,76170185763930494244798588),(1631,8117535783463230546077),(1632,210013633888318),(1633,1108007568553697430),(1634,118207567093831),(1635,13134604256868827963460),(1636,210014103388219),(1638,3088743),(1639,981902380337037398),(1640,31435650401717407049089032),(1641,1711471770639171676),(1642,102762974726249779869425732),(1643,9335169515514481582200),(1644,74357719596934553157623974),(1645,99135754586078869486370821),(1646,115154464449364470646194244),(1647,7160156110251541677880189322436676),(1648,14905446627756327927842),(1649,210022760923230),(1650,9482513769128321515653),(1651,1026937827122905220),(1652,1026937827123175571),(1653,1134993975838253151),(1654,74357129229057800495366290),(1656,70730573144655249125523604),(1657,2941239),(1658,14942340134597927993410),(1659,14610298741271156064322),(1660,287231409033718127892092919833),(1661,15385107033861393260612),(1662,59543433975688665248694280),(1663,1612345848116297807),(1664,123159329734855),(1665,12987070831177568550941),(1666,31435650401717406243364872),(1667,12617949347),(1668,9076838533990616055943),(1669,8458212976799737115084156371116100),(1670,1032479775533247790653750550596),(1671,869294244891959444),(1672,126034796825896133218549828),(1673,106115020120092),(1674,14020088509751603462235),(1675,13023815695588877959188),(1676,106691983639995675218427924),(1677,287231409033736143941413781524),(1678,968389929234120836),(1679,4501501003276764282968),(1680,194072191680574),(1681,963857187447447575),(1682,4612140935321972547620),(1683,210014908956751),(1684,13134644787616005505101),(1686,130307430326404),(1687,107900909459610304393134148),(1688,12101960385859823468612),(1690,29319919527920164951203862),(1691,10773389459995748507652),(1692,1896081971361939544),(1693,1589837196700745816),(1694,3088737),(1695,959370086871089305),(1697,309521886338974382107604484125),(1698,115465033810065948089704470),(1699,846776247694631065),(1700,1720431689014452255),(1701,37783211994028203599167568),(1702,37783211976013255199653968),(1703,107603142224867673034735684),(1704,14130755463394307489842),(1705,139104933036257),(1706,1724947384947744828),(1707,633901773896644844117984641221),(1708,13134644787616139747396),(1709,1540340480477945941),(1710,1607851595210227800),(1711,3800466178931463741522),(1712,2353017036080758031746395856470036),(1714,968358042457407623),(1715,1693419988130267221),(1716,206716307144792),(1717,99135754586078870493511688),(1718,126457663250569),(1719,4058720597063177469983),(1720,4058720597063177068561),(1721,544999333096570968),(1722,139104932602037),(1724,130307430326444),(1725,4612122915973311488029),(1726,139104933036225),(1727,193520556818520),(1728,33249297399069381187207216),(1729,15237560095721581633618),(1730,1121526065091354820),(1731,896271857694244949),(1732,1121523316177797229),(1733,1108003720128938134),(1736,14130701413602044952614),(1738,4501491999926404235344),(1739,136905171460325),(1740,2231322579063310946033274303594518),(1741,226505905651800),(1742,139104932782273),(1744,120960709206212),(1745,1585320401457348696),(1747,66498779337639292866560134),(1750,9335178538107838931125),(1753,1013427027905642644),(1755,981890832041975954),(1757,1040449725517054102),(1760,15827729787694709162006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207c0be82a30a4d 0xae447087710276 0xd5425984371396 0x23dc241862d06a2) (w 0x24440af88ff00da 0x77c100406d815e 0xa8e2c98644828b 0x24440af815d11fd)) (q (w 0x384505415d815e 0x57c24588fe87bb 0x232a2a0c0af1222 0x18b431788f707ba) (w 0x4ec40f80af1222 0x15bc0ae88fb00da 0x23fc05789110a82 0x10b4233406d82be))) (q (q (w 0x4ee0668884815f 0x32b20aec62d1acd 0x1d220afc5470966 0x13942234541850a) (w 0x184e07082988adf 0x1ce601580310251 0xa6240fc3b50a39 0x249a459c1c5019a)) (q (w 0x1de247bc93508e2 0x248c009800d002e 0x33406e877891fb 0x119c1c88d1c9207) (w 0x1de2485c64108ca 0xa52065c0cb01ae 0x27ca06bc1c504f2 0x7ac1d449f384ca)))) (q (q (q (w 0x28020f5cc1506fe 0x20fa54cc32b065e 0x35742a34adf863a 0x347a57fc62b0b8a) (w 0x33fa581c4c30caa 0x31c3544b318b16 0x130c4d74b3f8176 0x4c00b87a2968f)) (q (w 0x21025c5c82f001a 0x1a02420c4db085a 0x2eb6310861d1772 0x2ede017802703f9) (w 0x294e32a82ff14a5 0x1d1a5dcc2ad10fd 0x2efe035806f110a 0x2f9e38f898b1681))) (q (q (w 0x117a3e2c41d0f89 0x30161bf8c15138a 0x2a1a616c7e50d11 0x226a543c4cb05f2) (w 0x31b60d085a9180a 0x15aa53ac40f14e9 0x31c60d281a106fe 0x16a463ac46b10ed)) (q (w 0x321e5f4888a9903 0x19a264cc36106ce 0x225c2e28c7d16da 0x67c64c854c96db) (w 0x3a447c4c99834a 0x327e1b3854c91f3 0x15a2656c1a5033e 0x3743a34ccb999a))))) (q (q (q (q (w 0x332c3224ccd819a 0x28e45ed4ccb8bbe 0x276e4ed845a99df 0x2f6a67fc4e507b9) (w 0x15fc68ec1a50342 0x16ac64c88969a57 0x261c15a860110ee 0x301c189887f064e)) (q (w 0x1e4c3cb896f0fce 0x18f42bf889b1a56 0x1a3c6a986510c32 0x189414c4c079142) (w 0x350615e88769a67 0x3576082817f10ad 0x229c15c819710fd 0xafc4534c07980e))) (q (q (w 0x301c40a868f1ac7 0x35de15f88149acf 0x359c3284d8d980e 0x15fc6c7cd8d114e) (w 0x301c15d88149b27 0x222c1b08b4e9b3f 0x216c302841d0a9a 0x1e4c3cc896f154e)) (q (w 0x223c60a837f08fe 0x16a450188971136 0x363c6cf88770b56 0x359c6c688a71b26) (w 0x67c0d08c07102a 0x14046024b4f834a 0x30160d0863d1136 0x3014325850118d9)))) (q (q (q (w 0x301e2d58650980b 0x123407e8c05112e 0x1e12636cb4f1126 0x280c4474cef99de) (w 0x27ea636cc6d1acf 0x2bd41d5888b00a6 0x103c07887991586 0x11dc6028c1506fe)) (q (w 0x16ac2d488971136 0x2d3c44981a10afe 0x31b440a8a03111e 0x34ac44d49fb8ca2) (w 0x31b615d8876980b 0xcc442b4d2b93f6 0x21dc15a887f02fa 0x3636695881513f6))) (q (q (w 0x1e5c6388bb51135 0x4146c682ab0e12 0xad443f817d10ae 0x68c0d08d2b102a) (w 0x19442bf89fb10ee 0x38409e49fb9ace 0x18b4315888b112e 0xaf443b82bf102a)) (q (w 0x359e24586449a57 0x27ec6c6c59d114d 0x364e2ef8c649b1f 0x229c5a7848b1125) (w 0x103c62c4d9f93f6 0x5f442b83310a0e 0x1f243bb87bf1316 0x2d3c4498d9f0c8a)))))) (q (q (q (q (q (w 0x34ac15f88151b1e 0x229c15c887f0626 0x6fc54649fb93f6 0x22840ce829d052e) (w 0x1a4466588a6951b 0xe8a62cc1a50342 0x10141bc85f90796 0x1b1436384650de6)) (q (w 0x1404282888f0212 0x31446a480f109f2 0x1e943f382ab0d16 0x28e43cb8ad51586) (w 0x177c2b4879b0f32 0x316443f8327056e 0xc00081a30342 0x644f8883034a))) (q (q (w 0x18f415a8adb10ed 0xe4fd869110fe 0x7740ef8ccd1519 0xe44350888e8213) (w 0xde40708ccd1116 0x224c4c2857b052e 0x12cc291457b969e 0x223c30f85010d02)) (q (w 0x222c0708bf7052e 0x153465685c306c2 0x169c44b8c7d081e 0x2d3c44981a5033e) (w 0x223c6ad888a8d8b 0x185c32080e10aee 0x1b144c2857b052e 0xaf440a88770212)))) (q (q (q (w 0x17745a78893057e 0x1efc4ba87c112de 0x21fc18987c90eee 0xc45386450572) (w 0x2d3c44980011136 0x5f46bb410993f6 0x21fc0848c6510ae 0x19143df898b0572)) (q (w 0x444d8003114e 0x64fd8b4f1126 0xc4c3488d2b114d 0x3642001c00113f6) (w 0x6940d089870bbe 0x15de6c1876e8213 0x21dc2bdc63d15b5 0xc9c08482b51136))) (q (q (w 0x2d3c001887f0d3a 0x6000860113f6 0x26ea001c0dd0539 0x162c44d41098afe) (w 0x229c084c1090d8b 0x3632363c0010572 0x21fa379c9fb0d22 0x600086f30d8e)) (q (w 0x1a44363c2b510fd 0x220e15e88a68de7 0x2379c9fb0de6 0x227e5a788930916) (w 0xdda3c3c7870ad1 0x19dc1ec8c8d000e 0x30fc1ee80e10b56 0x1204447888b17ee))))) (q (q (q (q (w 0x4379887708ee 0x227c4538b4f1126 0x123440a46f393f6 0x2d3c44980010de6) (w 0x1bce1ed83748003 0x18c42e28cef0a91 0x16ac2d488971136 0xad443b864f0afe)) (q (w 0x22ac0d2819f0342 0x225a44fc63f0002 0x130c0cf85ab0d5e 0x2a3651c856893f7) (w 0x445589fb18d9 0x20540be885693f7 0x130c24089fb154a 0x103c32780011156))) (q (q (w 0x27ee44f887f0c7e 0x2d3e44b863116d9 0x20da62cc5ab18d9 0x12cc2658a0b01ce) (w 0x2d52636c0011156 0x1f9c0a38ccb89f2 0x339413d87970e8e 0x3845f487890ad2)) (q (w 0x316444d88150bbe 0x109c6368b4f0b4a 0x6940d089fb1116 0x15fc00088ab0caa) (w 0x21fc31f864d0c9e 0x2dac4494789913e 0x1e2644f887f0f12 0x193431e8c050ca1)))) (q (q (q (w 0x2ac444d489f9472 0x1e142a487f70afe 0x67c31885c5113e 0x16ac63a489f834a) (w 0x227c44b49fb8f22 0x1a5400088ab13f6 0xc9c6ae82aa913f 0x1e2444781a30342)) (q (w 0x20524fdc89f10fe 0x227c43f89fb056e 0x30166408c0493f7 0x177c62cc9bb1135) (w 0x301432a83270d0e 0x1c2456a87970fd6 0x22ac44f887f13f6 0x10743a447098002))) (q (q (w 0x227e0d281a30c66 0xdfc3cc8ac315b9 0x1fca4fdc47718e2 0x1e9c2ff825f0326) (w 0x18c42e2854912de 0x22ac2bf81a5033e 0xaec40a840f0002 0x2d2256ec7091126)) (q (w 0x27ec51c81f30f4a 0x225c2d2889b18e2 0x1e24447840f15ba 0x1b1c2bf87091126) (w 0x18c451d8c708d8f 0x16a444b889b0b8a 0x15fc36388770b56 0x445581a5033e))))))) (q (q (q (q (q (q (w 0x2d52363c789111e 0x226c4fdc6550a02 0x186c3094a3b8c7a 0x1ad444d4add8c9e) (w 0x31625a4c68516aa 0x1b1c3f287951a3a 0x19542808684980b 0x301451d864e98b3)) (q (w 0x22ac3638789111e 0x1c2638488930002 0x1b12363c6c70c9d 0x1b1638486c70c7a) (w 0x1b1e36282b9114d 0x2b941a281dd03f9 0x1d1c03781c3053a 0x21fc450819d021a))) (q (q (w 0x1c261c88ccd0d8e 0x29dc4598599112d 0x1fcc3a3841104f6 0x13e40c9805300de) (w 0x65c44984670252 0x229c363887f199a 0x1f040ae47898d8a 0xd9c2cc8d0b0fe7)) (q (w 0x122c38487889167 0x1b1445381971126 0xde4363887f0c82 0x1b1444147098722) (w 0x229c3848d408f13 0x130c6d147098d8a 0x4455888b1107 0x4f2602c7c90eee)))) (q (q (q (w 0x128427b88970622 0x3841ee80ad1932 0x229c31484f9180a 0x21fc00088ab0d8a) (w 0x25bc3c488770d8e 0x1c2423185210f82 0x2ef442b4c058c82 0x445589d908c6)) (q (w 0x224c2458c0490af 0x190436288a710ae 0x1c263df898b0e12 0x122c4ecc1971125) (w 0x229c31487090c8a 0x21fc00088ab0d8a 0x33345df47098d8e 0x229c2ce8708977b))) (q (q (w 0x71443b47098d8a 0x2d5c05982990f12 0x225c0ae87c11396 0x20dc26884871166) (w 0x229c363887f1882 0x167400088ab0d8a 0x189420d84271116 0x1c2636288a70e12)) (q (w 0x35da3c4c6c51b19 0x1c2636288a70e12 0x3644458c21106d 0x445580b301c2) (w 0x227a602c6c5114e 0xf6c53f4c218caa 0x7142ae855f177e 0x2054000853f0b4e))))) (q (q (q (q (w 0x229c15e8877057e 0x171463e4bbf8d8a 0x30145df8c6d912e 0x19143e089cb12de) (w 0x205400088ab0c52 0x1c24447847d057e 0x1c263c486c5114e 0x34723c4c30701ad)) (q (w 0x30163df8bbf9472 0x301263ac6c51ac5 0x226c36288a70b12 0xdcc5f44c058e12) (w 0x1894602815d1116 0x333444282990e8e 0x229c2c481c503b6 0x1d1e384889b0d8a))) (q (q (w 0x7f25dec06b1779 0x27cc0e28bbd0e8e 0x674363887f0f12 0xe5c29147479142) (w 0x10e42b5889309f2 0x262c3bb885708da 0x1f2444789cb1472 0x121c26887c10f7e)) (q (w 0x222c41b815d1806 0x38406c861b0c4a 0xa54025804f0166 0x1d1c57281e5027a) (w 0x6940d08bbd03fa 0x21fc3c489f3038a 0x22ac450819d0d8e 0x1b1445385890002)))) (q (q (q (w 0x20520cec7091136 0x229c6a0819d18ea 0x18a46b3419d8d8a 0x225c2c180011156) (w 0x229c384889b033a 0x11f432247478d8a 0x21fc3a389d890af 0x1b1e63a88150d8e)) (q (w 0x20545fb83671115 0x25bc2a6836118ea 0x22ac314819f0f82 0x160c0d286c70002) (w 0x1c2444d819d112e 0x22aa3a3c6c5114e 0x321a450c0010caa 0x22843a4889f0836))) (q (q (w 0x15341b08747111e 0x205436387c112de 0x67444b858318ea 0x229c31487091136) (w 0x68c00088ab0d8a 0x20da000c1a5033e 0x2cc06d828f05fe 0x21ec31a819f0346)) (q (w 0xabc43b419d8002 0x1b1615988a68b07 0x6744bd8a590891 0x1bfc000887b0c6a) (w 0x18d43a4841b1116 0x68c0d2800110f6 0x15d41fc83928d8f 0x4159887a8dff)))))) (q (q (q (q (q (w 0x21fc0c488368e13 0x21ec36382f305fe 0x17742fc46c78002 0x15fc2d58c6c8e8f) (w 0x227e000887b0c6a 0x443d863518d9 0x276651d88929143 0x21ec36382b11029)) (q (w 0x226a363c6550002 0x112251dc63d1a3a 0x2d3c3d984b30836 0x1e14359819d0caa) (w 0x226c2d288a10f1e 0x68c51d864f18e2 0x443d8635034a 0x1c2445386c70f26))) (q (q (w 0xac443d478f9116 0x1e3e3c788150002 0xab443f879113b1 0x229c3c7857f0c9e) (w 0x21ec36387e30e12 0x17dc5a746c78002 0x140462c8b490a46 0x130c3f187710caa)) (q (w 0x1e4444986c708de 0x4156887a8bef 0x21fc61085f68f1f 0x1b1a2fbc6c70f1e) (w 0x16a42c146c79842 0x1b1c3c98c711136 0x17dc2bf800110f6 0x17de000887b0d8a)))) (q (q (q (w 0x229a363c2e5051d 0x32b444b47098e12 0x347444d85a5114f 0x1d243d987930f0a) (w 0x18ec0d281a30ca6 0x27662bf800110f6 0x31433f8317106d 0x288464a843d0966)) (q (w 0x18ec65683670f1a 0x160a41bc00110f6 0x20dc44b85838b56 0x443d89d90afe) (w 0x17dc455841d0e12 0x21fa41bc7090ca2 0x2ee23c7c8370f1e 0x443d878f0d22))) (q (q (w 0x11c42fb88ab0e12 0x20de34786508f1f 0x17dc45586910ca1 0x2766000887b1772) (w 0x112c33e80b30d8d 0x15342a483610b86 0x1e6c3c986b312de 0x185430c8a3b0c72)) (q (w 0x1a442d5864d112e 0xab4157887f10ee 0x21ec0d2819f0346 0x27640d1c57f0002) (w 0x1e3c44585f71156 0x1b1e32d87488bef 0x443d85f70d89 0x1b162598ab28bef))))) (q (q (q (q (w 0x1e3e2fb8c3f111d 0x15bc2598abd1125 0x15344558361088e 0x1e644b78777113e) (w 0x18e42ef85690f26 0x16ac2d488971136 0xaec43b81090f1e 0x21ec0d2819f0342)) (q (w 0x17dc44784270002 0x16945ed889a8213 0x1c0451c8bc71142 0x15fc0d281a10dfa) (w 0x12cc2c18b6c833f 0x19540cf819d0892 0x15fc0d188ab0c6a 0x223c213800110f6))) (q (q (w 0x193c08488150bee 0x4262fb888f0c7e 0x18ec2bf85ab114d 0x443d81091116) (w 0x67e27c8cc2833b 0x19542618583169d 0x1a4434a88ab1126 0x222c2bf800110f6)) (q (w 0x2efc44d41098212 0x21dc0ce85a90f0a 0x21ec084887f0582 0x223c501857f0002) (w 0xdd2000c78f0bee 0x2d845aa41098066 0x60008708833b 0x1d0a0d0c3570a79)))) (q (q (q (w 0xd5c3a241a386ae 0xd5e1ab872a834b 0x240a29ec4270cc1 0x18f42b8458381c2) (w 0x17de31c87ce8ae3 0x32ba330c5951111 0x3c38c47018c62 0x1c662468ac48e13)) (q (w 0x3492395c63514a5 0x11c43e247438902 0x1e3e070890c8e8b 0x1e7a3cdc633135d) (w 0x18dc54d479f8b66 0x1f3e3148a348f8b 0x34e23aac6050ea9 0xc467248158c56))) (q (q (w 0xa26280828890ef 0x2bfa35ec4710d79 0x18ec0b2487b8b26 0x21fe3188cb282cb) (w 0xfaa444c48b1ae5 0x140454943eb8a1a 0x223e24388b29117 0x315208fc47f023d)) (q (w 0x10ac67448938b0e 0x1d1631b8744912f 0x298a44dc4851889 0x18d4542489f8a02) (w 0xfae20183ea9143 0xeba453c48519f1 0x10f2455c4b50982 0x2e540d148b38a82)))))))) (q (q (q (q (q (q (q (w 0x8ac12482d30de2 0x322c33489670d0a 0x25ec3a4873d0fd2 0x27c4b5875b154e) (w 0x18cc03682770202 0x1bc204fc001083a 0x1a14115824905a6 0x1fa4645866912ce)) (q (w 0x11743ad8aa712f6 0x1b0c34f8381020e 0x9de000806d0d82 0x259c11582d319c1) (w 0x25ec3f48c8b0cd2 0x1b0e000875b154e 0x3294334822b0de1 0x1d243d987e30fa2))) (q (q (w 0x415382d3065e 0x3240a587408de3 0x1d246458283075e 0x1a243f187e912f6) (w 0xdec1bf81a50de2 0x1435486c308b2 0x1b408380fd0d46 0x4ca13bc00104ee)) (q (w 0x179438b849f0296 0x322c4b3868505a6 0x1b0c4bd87e90da6 0x25ac3ad8aa714d6) (w 0x18cc036809f04ee 0xd9c2388be1083a 0x1eca04fc36306d2 0x40415386a9034a)))) (q (q (q (w 0x116c4b3838106fe 0x1b44ba898b08b2 0x27c21d41338002 0x4cc3e8874d0cda) (w 0x11c4319836706d2 0x17140d2409f883a 0xcbc11587650dee 0x19b41bf82a705a6)) (q (w 0x116c4b38ca50cd2 0x25d44c587db08b2 0x27c21b874d1442 0x420e84710c66) (w 0x52e5b48436813f 0x20fa13bc61f1439 0x7ac2a6428389d6 0x1d4c51c8b01178e))) (q (q (w 0x11c420e8c950e9a 0x1a0a153c6370a76 0x8cc309449f87b6 0x193430c861b17d2) (w 0x2cfc455423381c2 0x431d8c95087a 0x1b4e07e89ec8d87 0x1bc6019855706ed)) (q (w 0x1d060708be9015a 0xa43ea806b06b9 0x159a3b2c1a70c4a 0x240e29d87d586fe) (w 0x32ea486c50108b5 0xfdc50d49af928e 0x14b24ecc46908ce 0x117250dc6451a7a))))) (q (q (q (q (w 0x171c2a34a1d86fe 0x18343028365146b 0x133456884369477 0x322529c97b1396) (w 0x326000869f0d82 0x82e070820b0c25 0x7f457281dd10c1 0x5f41a283c11736)) (q (w 0x2c559812917ba 0xc4c30d806f000e 0x3840e1829d0622 0x286a34fc8f90c4a) (w 0x1132360c4cb0822 0xecc1df835909ee 0x69c070876510c3 0x24ac573886a8ecb))) (q (q (w 0x28cc32286050c56 0x292252cc5270ee6 0x2926082850f0662 0x2a164ba8a639316) (w 0x225a549c1db03f9 0x1d040554a9b8276 0x24f414b829d0c4a 0x1ac094817d0226)) (q (w 0x1a7c54d87ad01c2 0x71419989368157 0xc4c1a2894103fa 0x21a40c488490156) (w 0x44c494804b02fa 0x1eb4070806b0252 0x1d02055c69f1536 0x80c0fe864d0c32)))) (q (q (q (w 0x339a54dc3450692 0x2b9e14b8ad18c4a 0x2a9257fc0e1027a 0x109c208893308ee) (w 0x257442984cb0e82 0x5f454d880d10e6 0xc4c0fb81fb0326 0x1a7c0558aff0622)) (q (w 0x80c0a0876483ef 0x71418883130d3e 0x1d061a281c5112e 0x12c32888971225) (w 0x1d040fa81290692 0x2bfc07081c503ee 0x2a4c10e41f78d3e 0x21841e0806b13e6))) (q (q (w 0x6ac312827b17ba 0xc440fb82990ecb 0x2bfc1878313060e 0x1d920fbc69f01c2) (w 0xc3c18983070622 0x1a7c070829d0532 0x21861ae88608ecb 0x69c34f8313112e)) (q (w 0x4a40258189038a 0x2a4e070876503ea 0xa5c6468bf71875 0x4a40be804b1526) (w 0x7d63b280e103ea 0x10542e28b7917f9 0x17145bc4a939006 0x2a4c23c86450f82)))))) (q (q (q (q (q (w 0x1a7c0708ae69527 0x94a54dc765038a 0x24d410e8a930bba 0x2a4e484892b1262) (w 0x286c28184150fe1 0x2424549847914b2 0x2a4e23c8ab494b3 0x2a4c42384cb1269)) (q (w 0x12cc4d4841b159a 0x44c023890914b2 0x6fc0d781a70156 0xc4c1a28311060e) (w 0x64c2bf81c503ee 0x4a4078834102fa 0x7d454d874103f6 0x2962023c0e10eca))) (q (q (w 0x4345ee83bb011a 0x1e3c43084b30856 0x64c0be8341008e 0x1d042bf81fb0252) (w 0xc4c1838311068a 0x7140df81f51536 0x7dc3b281a7035e 0x11e070869f0156)) (q (w 0x3f408081070191 0x8f412385fc811b 0x7d63048d268157 0x17e42fe82230f3d) (w 0xd064db8b5483ef 0x225a34fc69b0c99 0x11923a0c0d5110a 0x11923b2c04b009e)))) (q (q (q (w 0x1a2a3c7c041008a 0x1724500479f96ba 0x42a685490796 0x196c28486848797) (w 0x14242868a0090c3 0xf1429348858002 0x403f49098a56 0x26de0008b5880ff)) (q (w 0x2e5252cc00117f1 0x453c4a938002 0x1aa600086a894f3 0x12351c0010d45) (w 0x437a40058002 0x1bde00086f68deb 0x2332353c0010d4d 0x450048cd8002))) (q (q (w 0x2d600080b49403 0x105a079c00101e5 0x454c44178002 0x60008b3e9533) (w 0x2a6e2d485ab1285 0x1e1a55ac411101d 0x1e1e29d85df0b02 0x1e7a573c50d0d15)) (q (w 0x103c2fe4aff881e 0xd9c1458792967f 0x346a145c53b1206 0x35825a4c4fb096a) (w 0x4c3d64b4f8a76 0x2d6649e8017001a 0xeba581c5011605 0xf41f08b5d8d52))))) (q (q (q (q (w 0x148c011836d013a 0x10ec21b845912d6 0x1fa44e58a6b0eee 0x18dc20e87e30fca) (w 0x13845c540238a02 0xdec1d1403d89e6 0x9ec3d1409d8802 0x127a5b4c29517a6)) (q (w 0x187c33d449f87b2 0x1244244892496db 0x2b5e0d48ad6972b 0x25aa5c9cb930a8d) (w 0xf8c2fc4bb988ea 0x1efc4c585e50d0a 0x15e25dec7c70f56 0x13ec39f4bbf8722))) (q (q (w 0x121c48c4bdb89fe 0xd8c5ae4bf988fa 0x6c60d8874297fb 0x19f23a1c2b312ad) (w 0x1572601c5bb0b82 0x16ec1db855b0212 0x1141c941098b7e 0x156e5eb88c2876f)) (q (w 0x27a16ec39105b9 0x236a602c6550a02 0x12cc4f64c218566 0x311632a89869877) (w 0x177c19a4c6d9316 0x31c62628a1a866b 0x18fc0a384270d55 0x31f62e58a9898eb)))) (q (q (q (w 0x2902640c5cd1401 0x2df46014c8786f2 0x236a601c21712b6 0xdfc1d14c8b855e) (w 0x32b62d58c3e9933 0xa8a657c2bf12ad 0x40422d42a38c56 0x32ee23580569967)) (q (w 0x2df2661c17d10e1 0x4a25cbc2e5172e 0x23c2666c10d019e 0x133c39f4ce18572) (w 0x32635180c9097a 0x85c4a389e70ab9 0x85e2df85bb0436 0x279e27284271565))) (q (q (w 0x33340708d650e39 0x33961248a008e3b 0x236a674c2b7105d 0x160419a4cef8586) (w 0xa6406c831e866b 0xad44784cf9852a 0x347606c88509a17 0x349632b84bb0cd1)) (q (w 0x18dc238841d158d 0xa52563c4e51246 0x13c2564d278c36 0x34ae0278394895b) (w 0x34e6261846f0a4d 0x186430d8c4117b9 0x2c0a69ec64f01c2 0x15c44a785df08de))))))) (q (q (q (q (q (q (w 0x1a5449e85bf0b7a 0x2c0e328869112b6 0x21426a0c47b1afd 0x236c3958d498312) (w 0x1f8c491897b1a7a 0x30fc4988c591606 0x177c348895b0782 0x1a5449e8571129e)) (q (w 0x20bc32885bf0b7a 0x1fa43bb8d409607 0x34f628085df18b2 0x2c0c69e8c3f1261) (w 0x24f44ad8571129e 0x16fc2de86950d22 0x25dc57a4b038ca2 0x103c1bf895f128e))) (q (q (w 0x248c20e846f0212 0x16fc2de8571129e 0x24f461f89310a02 0xa5a084c6510d1e) (w 0x236c07089a90cee 0x193c30c861b055a 0x2c0c47886510212 0x181c51c87d48213)) (q (w 0x162c29583410ede 0x16f628085df081e 0x1a042598cdf1579 0xd9c2dd85c1063a) (w 0x23c40848ce899bf 0x148434d81099606 0xa5a674cb030ca2 0x186c17282f91a3a)))) (q (q (q (w 0x4244ad82ad11b6 0x32ea68ecb0311e2 0x236c68e8081042e 0x31143f1897b055a) (w 0x23c431e894f064e 0x33a449e86551606 0x426327810912b6 0x4244178b031625)) (q (w 0x103c55087988213 0x140423b837f1482 0x103c23b8aa09607 0x132c6a44aa18a02) (w 0x18c423b85011506 0x2c4e32a840f0b8a 0x12cc26183dd1245 0x64c405825f132e))) (q (q (w 0x34761bb844699d3 0x18c42e2840f1a95 0x1fdc0f485689a7b 0x248a0f4c96f0f2a) (w 0x365426184f918ea 0x15fc1de840f1a7a 0x171432a894f0212 0x14042078d949a7b)) (q (w 0x171432a81090afe 0x35261bf8a409a83 0x1e144c583211889 0x182c0c288708643) (w 0x257c30687d48c17 0x31643f28a6b0f2a 0xaec4174d5b8a02 0x24c46748c8a9abb))))) (q (q (q (q (w 0x103c461857f1626 0x18c42d48cbb127a 0x2ed4348895b0b8a 0x357408485a5128e) (w 0x33a608485a91186 0x24c2645cc031915 0x19ec50184b31606 0x33a44a785bb0b82)) (q (w 0x2c0e08485ab128e 0x2c4c6b0ca031261 0x16ac4a38b0312b6 0x16f44984b038212) (w 0x1234674894f1406 0x177c6ad8d609627 0x2c0c589882e9ac7 0x1074238828a9607))) (q (q (w 0x139449889230bbe 0x300c33d88db1406 0x15fc2dd85c112b6 0x16ac4a38ce9129e) (w 0xa2e581893d0212 0x177c32a8d550d0d 0x300e14f8c449627 0x240c3cb860b0fce)) (q (w 0x251c2bf8a031262 0x2c0c49e81090b56 0xa2c674894f0bbe 0xa2c64588c28517) (w 0x4242bf8d628c17 0x32ec49e8ce9129e 0x24c2145c60b0516 0x16ac4a38d3d1a82)))) (q (q (q (w 0x1a5449e8109129e 0x1472305c69112b6 0x1a541e083bd02fa 0x2a946614b038516) (w 0x31d449184c30902 0x103c6ad89311606 0x24f4084857f077a 0x177c348895b0d2a)) (q (w 0x3574674828b129e 0x33a4145860b1186 0x182e20789f08517 0x1ddc3058ac71279) (w 0x240c3c987991396 0x19ec6b085df0966 0x253c2bf85bb0b82 0x4242d589470b52))) (q (q (w 0x17ec19d89868b77 0x25ec3d287e70102 0x17143c98a390f2e 0x358219dc6550bbe) (w 0x256c2ef833b1206 0xa2c478857f0b76 0x16a44a785ab128e 0x2bdc1d145bb8212)) (q (w 0x11dc2de49f18a8e 0x262c193868a958f 0x33ba57bc52b0ede 0x103c44d885119be) (w 0x2bd2428c63706ce 0x11941bc8a4116fe 0x248c428882f0222 0x13e42838c7510e2)))))) (q (q (q (q (q (w 0x251c2bf83bd15ee 0x24c420785df0b56 0x24f414588f1158e 0x16a44a785bb0d1e) (w 0x9f2428c1091186 0x2cbc02280070e3a 0x147408884690e12 0x20bc2138c750c4e)) (q (w 0x2144240848d1246 0x1a3c49e8ac71262 0xf041de821b0b82 0x191c2d4894f0b7e) (w 0x86e08488c30b76 0x1eac2a383970bf1 0x31143f187e712de 0x171419d8a41064e))) (q (q (w 0x177c10d895b0c62 0x16ac4a789470a76 0x4242bf88c30b52 0x342a084c28b11e2) (w 0x2802084c1090516 0x9f62e4821b8b8e 0x19a4145cacb1929 0xf065378b54877b)) (q (w 0x1f9430687950fa9 0xdfc2ef8b550782 0x16fe1b08bca8b77 0x17064178109195d) (w 0x151a323c4c3111d 0x1a1238ec54d1a6e 0x3352417c5050bd2 0x1a9c3ce48518976)))) (q (q (q (w 0x6cc1b7854c8f3b 0xc8e1918cc88367 0x1aa21b7c5e50bf9 0x19aa07ac0f501f6) (w 0xe4a07dc65905da 0x19545aa42ed809a 0x17f411185f88727 0x19a41e285f890e3)) (q (w 0x1eac3e0897b0b96 0x2ec44c348f18f8e 0x294a4a3c5df1263 0x1ba40ec494f883a) (w 0x42467089568dd3 0x24f42e0819712b7 0x236c0848742927b 0x236e30385688e87))) (q (q (w 0x15a2529c5df16aa 0x4a2537c2430492 0xac1ba4af781be 0x2cbe562893c9607) (w 0x202a2adc1090ab5 0x1f243bb8b2f0326 0x248c31684830c8a 0x4244ab855b008e)) (q (w 0x17044ad893d0a42 0x202e0848bd68ab7 0x4244ab855b1841 0x248e11585fe8ab7) (w 0x2722597c3671891 0x1142364b7f86ce 0x24f42838cc29797 0x156e4ad85c10ab6))))) (q (q (q (q (w 0x4244ab8593042d 0x202c461855b0afe 0x5f408d41098e86 0xdb46548436842f) (w 0x11641f4849c8ab7 0x1dac26a45c18a1a 0xc4c56f44d58e2a 0x196632c866a8e2b)) (q (w 0x1d0e0bb819110d1 0x17fa3b5c3270d0d 0x9842ff480b8442 0x19544a783ae9187) (w 0x196249ec5090a1a 0xdec5ae495785d2 0x62442a495b86d2 0x12f42678b5c95bf))) (q (q (w 0x6543f84bd78186 0xfa42fc4c2182fe 0xd8c1d74c8b87c2 0x31ee32e8c7a9953) (w 0x1a241f4865b075d 0xcac6534caf8d16 0x2160428050994f 0xdec1bf87170341)) (q (w 0x133425d873e8343 0xa0e14188e89987 0xa72654cca9086d 0x13ac4274b7d96fa) (w 0xe044ad4cd59276 0x5fc41a4cdf86c6 0x33a60e9856c99c3 0x872677c0b917ad)))) (q (q (q (w 0x42403e421d8212 0x1ef608487bc80fb 0x29f2185c1090615 0x4245724a7d8212) (w 0x30960848c2495cb 0x32540c1091501 0x424009400d8212 0x5e08480168027)) (q (w 0x27ca678c10919e1 0x42456b49f38212 0x2b5e15287b28213 0x2e9e4d88ba7104d) (w 0x342e0c481971091 0x19c269bc00d0f69 0x21224cecb79133a 0x2de641388e90312))) (q (q (w 0x282181c6a70605 0x25ec4ce412d825a 0x26762e286450f82 0xe8a69ec9cb1929) (w 0x28721f1c3e707c6 0x61441a49ab9356 0x34da3a1c7431092 0x342a69bc0170026)) (q (w 0x1dc1e94d41818a 0x27ae0be89ea87a7 0x357612d85c90bfd 0x1172410c5a71041) (w 0x69c14c4d618702 0x14ec2a64d638356 0x2044062881a9acb 0x41c6b04ac99592))))))))) (q (q (q (q (q (q (q (q (w 0x28bc67088489ac3 0x5d40bd87ee99c3 0x20d40c387f09acf 0x17142a747f19ace) (w 0x20860e288209acf 0x35ce4f5817510bd 0x11cc3168d3b1a71 0x1f243bb85269a73)) (q (w 0x34ee239862d0c8a 0x20fa270c4e118ed 0x4c00c4d739ae6 0x1eda6bbc00d002e) (w 0x1c403788070276 0x9cc09647b780d6 0x9ce15e8056825b 0x242407a83e1075d))) (q (q (w 0x140405f852b18ce 0x140469c43e186a6 0x1a456287ec9213 0x1e8c04581db00a2) (w 0x9ec0df81c3043a 0xc4c14b829d04f2 0xc6440989091066 0xf8440b881b103a)) (q (w 0x2fac07882730166 0xde43e487770a02 0x19143df897514ce 0x22e239841d0c5a) (w 0x10ec25a810119bd 0x299c1a9808b087a 0x1f043df89cb12ea 0x10742808beb0c8a)))) (q (q (q (w 0x2072045c4730c5a 0xafc40d43e1857e 0x299e0828b649213 0xf8404582bf174e) (w 0x140428789b08117 0x33bc3548ca896cb 0x2d965b2808a98cf 0x140428789c111d1)) (q (w 0x30c05c8c669953 0x337e28789c098cf 0x32a269cc1011439 0xc625b2c08b16ca) (w 0x13143df89eb12ea 0x11cc3168d3b0c8a 0xc6453389b08633 0x299e0828bea8633))) (q (q (w 0xc665b283190115 0x32a60ed806b03f9 0x4146b94d7f93e6 0x23a469d8beb098a) (w 0x5fc533885e97d7 0xc645b2808b17d6 0x91e12381d88117 0x76218cc36917f9)) (q (w 0x2fc3544a678dda 0x2d9621e80b7816e 0x8025f5c5e70d0d 0x1b1a5fec1df0b4e) (w 0xae404541a5834a 0x1b1e0628ce08117 0x116269dc5e70bf5 0x6925ccc37f1732))))) (q (q (q (q (w 0xda41b383190d52 0x22e159808a834b 0xc9c49d818511dd 0x1a14343886f0a02) (w 0x1efc4ba898b1492 0x18b42da85b90c8a 0x151a045c08b08e6 0x1bfc2bc4d8386ce)) (q (w 0x2f441846ff8b52 0x271450e4d8d90a6 0x235c45a89a51b1f 0x367e57585fc9b23) (w 0x369642480bd104d 0x2ada6d4c9c51481 0x1a226d5cc951596 0xc0a6d7caa70fd2))) (q (q (w 0x131468c422b8456 0x2d0a68cc41d160e 0xf2a5a1c65505f2 0x181c32d85e70bca) (w 0x36d618c843c9b63 0x80a6dccd131101 0x272c6da43b7876e 0x36f62d48ab09b6b)) (q (w 0x177c3af87970fa9 0x1ad446b4dbf943a 0x2c1235acb550d0a 0xadc41841c18382) (w 0x13441458a549b87 0x13446d54dc585f2 0x26ca6e3c8531b57 0x372620e85010986)))) (q (q (q (w 0x22c5f0817910e5 0x3f40ba88309b97 0x21cc6e5893f1b92 0x214a6e5c08b17c2) (w 0x22c20e8dcb1b8a 0x372e0bb88729b8b 0x22c6e288f317c2 0x22c20e86551b8e)) (q (w 0xaac12386869b8b 0x3584633843c848f 0x1c844ba83eb1396 0xc9c19f841d0e3e) (w 0x22c0bf893e9b8f 0x20c26e6c08b1b86 0x179c10d4dcf82fe 0x17fc17a82e70a12))) (q (q (w 0x1eac19f896b1582 0x1d4c393897507d6 0x325420987570e9a 0x86e1938261083a) (w 0x32544f0c40f13c1 0x374e28089b29ba3 0x214c2628dd5883a 0x32ba6ebc08b02ea)) (q (w 0x1aa44e5896f0ab6 0x1a2406187710c0e 0x31842808023161e 0x10741938d19160e) (w 0x375c0808107098a 0x370c045817510a6 0x8e045806d1b9a 0x32be2878bc91681)))))) (q (q (q (q (q (w 0x1a2c12d83ef136d 0x1fa419f816b02ce 0x1d8c55387270dbe 0x133c1f7c50f12d6) (w 0xb94192810500da 0x214c4548a810476 0x1d6a4dbc873063a 0x25ac1b685c70f8a)) (q (w 0x32526e6c50f07de 0x30324d5c41d1356 0x26dc6e64c0d84c2 0x2a0418e823b10a6) (w 0x414454806d05ca 0x26de0458873064a 0x280426a82f507dd 0x12642f285e70ab6))) (q (q (w 0x2d0463d868b0c0e 0x2a9c4e5896f0fd2 0x1074287896b0eb6 0x1a2c0d78db085eb) (w 0x1fa414e8b4118f6 0x1d6c55380b312de 0xbd4287896b16f6 0x21cc192810500da)) (q (w 0x8c4ae89b70116 0x61c6e142f58116 0x214c6198415101a 0x26cc4ba84c50ede) (w 0x41417a850312d6 0x22c20e802310e6 0x143c5e486888047 0x4144b986530662)))) (q (q (q (w 0xbd4259884285eb 0x26b40cb8d8d020a 0xbd6479893f0322 0x179c1558a671155) (w 0x1a2c51f8cc10bca 0x13140bb88528933 0x5ac01d82aa89ab 0x21cc1988a3f0932)) (q (w 0x2b5436f87e909aa 0x14044b58763154e 0xbd44798dd503ce 0x5f4418403b92ba) (w 0x5ae08280fd10e6 0x371401188f30076 0xaaa011c08b00da 0x6840ec87490e0e))) (q (q (w 0x6866b0845d143a 0x1d243f48c450345 0x1bac0d0875b154e 0x29b40ad41a18caa) (w 0x684661850d12d6 0x12ec266841d064e 0x1edc13381fc8343 0x2cd44a481c5101a)) (q (w 0x2b5419282ab03a2 0x6820d1c7630e4e 0xa64185826f0476 0x22a40f380d9053a) (w 0x13444298949038a 0x686045806d1b86 0x358450e83570dd1 0x2b544ba87b30556))))) (q (q (q (q (w 0xc9c52a87dd0fa2 0xa6411d826f0caa 0x79c20e80d90616 0xb944a481c51152) (w 0x35842848c6685eb 0x25d41f5813313ae 0x295406187d10fae 0x214c20e86551686)) (q (w 0x4ce03682e505ea 0x1ac5fe89ed12a1 0x4f405980dd1226 0x25240e2813b0266) (w 0x4ce04581a11b86 0x41407e8dcf10e5 0x4ce045893f0266 0x15843b883610f35))) (q (q (w 0xc7c20a82370a5a 0x2fcc0bd8279101a 0x19940e2829d0532 0x13fc4e341a18986) (w 0x19b433883d105ae 0x1f6c52781511a06 0x272c51086d90ee2 0x2cc5f18b490eae)) (q (w 0x5d442982f90342 0x3f408088731062 0x4cc2618dc9020a 0x2524036841d0672) (w 0x24fa099c08b0046 0x6860cb81519b92 0xa542b0827b18ad 0x170c172829d17de)))) (q (q (q (w 0x19542188ae10cda 0x13445ab8a210fb6 0x10740c888531b1a 0x5440458949038a) (w 0x4cc47980230342 0x4cc479816b0116 0xadc47941338116 0x187c418897302a3)) (q (w 0xc7414e829501b2 0xfbc439416b89d6 0xb94540823b02fe 0x133c19388a9053a) (w 0x25240e2816b10a6 0x177c5d841a18116 0x1e5c3f4894685af 0x28741bf875f154e))) (q (q (w 0x244c0358bfd12a2 0x71420e81a101ba 0x22c4a4813b12ba 0x68c4b541a1864e) (w 0x9bc0bf88730a1e 0xa7414c82e51502 0x68e4a481c51152 0x25d45fe8a1d12a1)) (q (w 0x10ec489874d00d6 0x6840d180b301ba 0x4ec4ae81c5083a 0x686036808b1292) (w 0x6840d1c19711e5 0x93c10e41a18116 0x19f407685d7176e 0xa541a6861f04f6))))))) (q (q (q (q (q (q (w 0x1e2434989f3053a 0x6846e188f30626 0x714454843102d6 0x5ae045895d1292) (w 0x374a0d0c31d179d 0x10740d08853098a 0x22c6e1424f838a 0x7f4034880c85eb)) (q (w 0x87448981db0e32 0x1a0442985d712ca 0x25d425984c50ede 0x27cc418896b1a6a) (w 0x9ec30f87891152 0x14040e28313052a 0x24fc12782f511e6 0x22c4ae894902d6))) (q (q (w 0x15844e58b0a82d7 0x91429685c30ee2 0x2fcc0bd880d082a 0x7140d08853098a) (w 0x93e582821c848b 0x91405989e10875 0x5fc49f84c5083a 0x22c0e281a110a6)) (q (w 0x9140be88f2848b 0x41407e88731062 0x2524099895d02d6 0x8e238808b0046) (w 0x5fc4398105195d 0x93a099c19711e6 0x92c54080d717de 0x254206bc201040a)))) (q (q (q (w 0x244c0358bfd1abe 0x4a407889b282d7 0x14040b580dd00de 0xc620b5c13b038a) (w 0x10740b542458202 0x7140d08853098a 0x4ce4a48133127e 0x5ae418831302a1)) (q (w 0x9ec0768bdf02a1 0x5ac14e82950c3e 0x714319895d0862 0x93e41886371292) (w 0x157c2d38dbf12a1 0x5ac14e8bef0062 0x20c407e81c5083a 0x180c12782f58116))) (q (q (w 0x18dc4a4863312ba 0x634406424f8116 0xadc38c88f306af 0x25d413d876f01da) (w 0xbd45dc829d052a 0x714218850102d6 0x24fc045883101fa 0x180c3008133049e)) (q (w 0x18dc4a4863312ba 0x8e01184710116 0x3382099c28b0cd9 0x19545f08dab0a42) (w 0x5fc43a416b883a 0x1d344ba898b1492 0x93e20e80b3087a 0x10f46b08ae719dd))))) (q (q (q (q (w 0x272c55387e7192a 0x29043c987990f2e 0xa2e193837f0bbe 0x19342d489a112a6) (w 0x93c14c861b0c9e 0x62c0b58c3910aa 0x5ae2908543083a 0x148467084d10d5d)) (q (w 0xcc43ac424f97c2 0x5fc43a8c35178a 0x6bc0c5824f10aa 0x8c036845102d6) (w 0x93e2618c0482d7 0x212217acbe1145e 0x195420e824f1b56 0x1dfa1e8c16b05ea))) (q (q (w 0x254a1f7c06f00d6 0x1a6c325889f0b52 0xc4430d88f5064e 0x3644a0829d0532) (w 0x2e6400e808c89ab 0x156e20e8745169e 0x4244f983ef0405 0x1a6c620827904f6)) (q (w 0x156c4a985a91562 0x140426a81af037e 0x30e4456806d083a 0x13560a489410a86) (w 0xc2c10e82791a8d 0x272c3b88b068ab7 0x21542ebc4c5192a 0x5ac1e8894109aa)))) (q (q (q (w 0x176a0b5c023083a 0x157411bc23707b6 0x16ac09e8bf30abe 0x31b43e843d1838a) (w 0x1954475866d064e 0x193c3268a9b0d2a 0x19c6127893689ab 0x186c42584d109aa)) (q (w 0xa7414c83d105ca 0x2f845a189c289ab 0x1572374c41d1096 0x185c2af86eb8de6) (w 0x148437485ab0c9e 0x2d0c4df46e98862 0x10745f0824f1092 0x135405980dd0dd2))) (q (q (w 0xbd6011816b05ea 0x19c45f0817f10d5 0xbd60b582f5038a 0xc2e06c830b0539) (w 0x16ac32786170f79 0x13564a5813b07de 0x5ae011816b05ea 0x5ac319863709a9)) (q (w 0x2f84436416b8046 0x23a41b3828a85eb 0x18dc20e88491272 0x13562628dd08517) (w 0x36a44af46e9909a 0x140420e86e906fe 0x16a4145c06d0516 0x354c14e83130342)))))) (q (q (q (q (q (w 0x1bfa38cc2990c36 0x1d660ee820100d6 0x186c6a987190516 0x2fcc14c8a810626) (w 0x6842288d63053a 0xf5c28f85368e33 0x1ffc33d83b1076a 0x35240bf886c8a3f)) (q (w 0x25d451c898b1492 0x147c259843b0e9a 0x1a3c6a986150c7a 0x1e6e31b841d08a2) (w 0x6846be8adb0515 0x349c189828a8f6f 0xa2e0d087b70c7a 0xa2a374c6e91271))) (q (q (w 0xa2e38c80b30f36 0x28741d184fb0489 0x35841bf895f12c2 0x1d644a14245883a) (w 0x25d453882451536 0x103c296876f0ee6 0x186c6a98937098a 0xa745f982991502)) (q (w 0x684425889908a2 0x1d6639387b08e33 0x99c4038ac1067e 0xc9c2ef8ca904aa) (w 0x23ac1728a811536 0x354c0cb8c4b0ca2 0x250a3dbc8990d1e 0x9120a2ca9b028a)))) (q (q (q (w 0x1dbc3b9897514e2 0x24dc262840f0a5a 0x5140d0884b0f6e 0x33406e876d00d6) (w 0x516036828b0e32 0x1bfc122c24d0281 0x351c0ee86230aea 0x222a145c31d0ab6)) (q (w 0x156e0ba886d186e 0x18dc5d28a150fa5 0x1ba4207855a8e33 0x156e20e893911da) (w 0x32541f1801d0191 0x2b0c5108abb0752 0x41c3c2878d12ea 0x2d3c3a2854d0202))) (q (q (w 0x18dc20e853b06fe 0x1a4438c40c986ce 0xd9c064855b0626 0x474011806d083a) (w 0x15322adc1af02d6 0x156a374c6371a5e 0x8c0b581451aa6 0x6fc0d3828a8ab7)) (q (w 0x35845eb428b8b52 0x15343c2897507d6 0x1eb429c809b142e 0x18dc20e84510dfe) (w 0x9546e3409b86ce 0x12f404d806b0406 0x26e1b385a90c6e 0x15d634385dd0ae9))))) (q (q (q (q (w 0x1d3430385391316 0x42404d8c950dd2 0x6bc20e82e5061a 0x21241b381c3037e) (w 0x23a419384510516 0x354c2d4864b0d22 0x1eb412289848137 0x9e413d821d0212)) (q (w 0x6fc0d3809b052e 0x26e2d48d530386 0x3572122c9cd1929 0x1e144b784170f4e) (w 0x15e43988d308dd3 0x15342e48539082e 0x1c5419386e90a9e 0x107426284c1096a))) (q (q (w 0x103c28083670c6e 0x32544e6860a8e2b 0x42420e87150f6f 0x1c560df81af061a) (w 0x9342f683b70af1 0x9e42b8821d0212 0x26c38a82970c46 0x11442d481bf034e)) (q (w 0x5ac0a2806d0ab6 0x86c404409b8046 0x12cc09480f1032a 0x1a3c328851f03f6) (w 0x175c49c421b88a2 0x324476884d0436 0x6bc08e806d083a 0xc4c011863d0c2a)))) (q (q (q (w 0x26c0b58c43063a 0x26e011816b028a 0x86e4268b071271 0x1eb419381df0ae9) (w 0x140467143b791d2 0x192c34883b70ae2 0x262c3b8821b0b52 0x181c29c874d1396)) (q (w 0xd9c5a78a17087a 0x86e3cd8637083a 0x24e21dbc17d10d9 0x10745a7884d1a32) (w 0x1e6c10d863d0c6e 0x26c05980d9019a 0x5ac0a281c3035e 0x2b1c4a1409b8046))) (q (q (w 0x24dc228828b0437 0x27fc633455b9aa6 0x272c4c583190872 0x1dc43b78c610202) (w 0x140430583271366 0x2a6c325869111d6 0x2c3c1bd837f0702 0x212a2bac41d098a)) (q (w 0x354c49b85750ab6 0x15d63d28ac08ab7 0x3c40ca8095100e 0x19440fd85df0252) (w 0x24da2ebc37f0d1e 0x212c2eb8715964e 0x310c189831d11d6 0x18f44a1837f083a)))))))) (q (q (q (q (q (q (w 0x1c543478c4a8baf 0x175c06c82931096 0x156c31e894306fe 0x1b420e81450136) (w 0x35a04dc16b0046 0xdd206bc1c51462 0xd7c1704145951e 0x4ec06b806f00d6)) (q (w 0x10c404d85ab038a 0x311204dc16b0046 0x29020b5cbff054a 0x11c404d42e19472) (w 0x156e15b882a8137 0x216c41945d791da 0x1e643a48aa70caa 0x1c5629d8a410f26))) (q (q (w 0x9bc2eb879b86fe 0xb843a647d38532 0x10741b3837f087a 0x175e2eb82e18c6e) (w 0x1e6c17ac2f512a5 0xa6413787d3030a 0x2fc23cdc637083a 0x20243a9805f1602)) (q (w 0xbd41b38181087a 0xb8431b841d1056 0x26c3cd80b30bae 0x5e60bc884a85eb) (w 0x21ac3ad89cb169a 0x20a41bf8be110b6 0x107417a894b1286 0x76415542f58136)))) (q (q (q (w 0x23440e8207064e 0x1bb401080b70376 0x35841d7843d0dce 0x2b544ba83eb13ae) (w 0x1f5c26884cd0976 0x20409987dd0fa2 0x18dc20e86550d9a 0xadc4d0408d86ce)) (q (w 0x2340ecc8330267 0xa7414c82e504de 0x177434c83a8811b 0x2a640dd8687003e) (w 0x12ec37182250a72 0x330c0408547099a 0x19542e28d67156e 0xfac0ec83670c6e))) (q (q (w 0x262c5808bc70fb6 0x10f43a687531442 0x1b40f3841d06ce 0x8c2d48ab10136) (w 0x79c04680b30c6e 0x1594290809b00da 0xbd42d48ab10d2a 0xadc475408d8046)) (q (w 0x2342ebc82903b3 0xbd42d48ab10d2a 0xa1a046c09b0046 0x271448142878c6e) (w 0x24e407e85df143a 0x177c6cc42f5904e 0x254c07e853b06fe 0xbd412785011066))))) (q (q (q (q (w 0x19c44a542f5883a 0x193c2d482f50ce3 0x26c011808d05eb 0x2f1c2e2887e811b) (w 0x10f451087db0ea6 0x1a6631b841d06ce 0x18f434c82e112a5 0xa640598d2705ca)) (q (w 0xb86011808d0c36 0x10f418882b71571 0x1d6c26889cb1096 0x18cc07e8a1d0da6) (w 0x10744a588291286 0x349c14c82e10166 0x8c046861b0c7a 0x324415408d8136))) (q (q (w 0x35845b283ae85c3 0x12ec4ba83eb1442 0x1abc3c2878d099a 0x18dc20e82e11ace) (w 0x325c69d469986ce 0x22144c587a70dcf 0x25bc26684bb082e 0xc9c17482f70f0a)) (q (w 0x17143668d670d5e 0xd9c31b841d103a 0x2dc1d742e98caa 0x12ec4ba83eb1ac2) (w 0x359c3578785099a 0xba41b38637083a 0x16a455886951652 0x8c036841d0d32)))) (q (q (q (w 0xba61b386370136 0x254c2d481331561 0xba441980fd0e8a 0x2340d7809b0046) (w 0x2f40bc42e98a42 0x7620bccbe110d6 0x2a6c4a18ab10d2a 0xcac09a80a085ef)) (q (w 0x1f5462283190c1e 0x1e5c3f4843d0daa 0x14340eb89cb127a 0x1d7c55384d10976) (w 0x16ec35e87630eb6 0xbdc50e86d30bbe 0x107432a8be102f2 0x252c41480fd0c66))) (q (q (w 0x26c011806d05d2 0xc4415b88ec8143 0x2cc05e8c43109a 0x2a643768246826b) (w 0x14242e885cf075e 0x216c5dc854f06f6 0x25d44c58bc71ac2 0x1d343a9860f15aa)) (q (w 0x4d421e8a170eae 0xb8407e87450caa 0x18f40d7806d083a 0x1d1209ac3670c6e) (w 0x4d4419895301fa 0x79c17a863d035e 0x26c050808d0046 0x1c62046c0a10ce2)))))) (q (q (q (q (q (w 0x61447640a1863a 0x4d6524886d056e 0x2f438c831d1099 0x25d409a41798166) (w 0x5e421e874d1316 0xd9c31b841d1056 0x2f5a09ac68f1b7a 0x1f9c64a8d6115ce)) (q (w 0x1e643cb89cb154e 0xc9c2ef8a410f26 0x204405c837f083a 0x1c64189831d103a) (w 0x1a3c1b3841d0166 0xe8a0bcc06d026a 0x2c04123c9030bea 0xa1c3a687531472))) (q (q (w 0x18dc20e8179087a 0x4d41bf853b06ce 0xa620bcc0230136 0x151c05985c316da) (w 0x12cc4e5896f087a 0x1d144d5875b035e 0xdfc0bc80fd10b6 0x107434781350a76)) (q (w 0xd9c31b809b0046 0x2fc1c080b4826b 0x10f41d1809d0982 0x272c5808c9518c6) (w 0x103c4b5875b0ebe 0x24e441580fd0a02 0x2d61b38637083a 0x151a05fcac7104d)))) (q (q (q (w 0x25bc5808797048e 0x2fc42d875b0ebe 0x15ec05a853b06fe 0x1b420e8367026a) (w 0x234332809b0046 0x9dc50640b58c6e 0x5e610f85fa826b 0x2cc05e81351095)) (q (w 0x7666d681d8826b 0x194c60e85df014d 0x287455387e903b2 0x3f43478dbd1286) (w 0x36f44a186d30966 0x4d609a841d0d1e 0x1a3c6de85df1285 0x1e5c09a86030faa))) (q (q (w 0x36f44a18a1d0ebe 0x4d607e841d0d1e 0xdfc2dd86071b31 0x15ec4a185010bbe) (w 0x20a407e8135126e 0x26c011808d016a 0x157401886f2811b 0x186c14c809b8abe)) (q (w 0x71432780b58c2e 0x10c404685ab026b 0x1e143fb40238046 0xe1c0eb870a811b) (w 0x9d46a88cc883b3 0x9340ff42478cba 0xa742b88a81193a 0x6fc10e424d97e6))))) (w 0x9de14b829d04f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,846776246755074181),(2,1823994134176776196),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,448185375248364543968136568884),(29,22655293826120947760216877953973202816686918991894),(30,9335047910074916995096),(35,8265100717857529208985),(43,1376296),(54,67),(60,12101532535097787621393),(62,4422080338314117699579800034803847),(63,389300641935207681905832873525591345864708),(64,1711436586065633340),(66,59847953106111429574983815),(68,102265185853589),(69,66527433515093),(70,15200639593673986449444),(72,1108007568553951367),(74,1022571721747150195846537592854),(75,17181909097),(77,8560320698774942154901),(78,99135754568064472118321220),(79,4612235509265148338261),(80,348491184233912580718356840469740454035524),(83,210014909087783),(85,1657381842846081063),(86,117112082899092),(87,1108007568822427798),(88,968373436022988947),(90,9113736533434378395812),(91,15089819494548301324294),(95,1008889886327627800),(100,144297005627761392078454431357872877371416),(101,7822126636516986896468),(107,9335097462316812542088),(121,1787965337627713540),(122,15089828501747556081668),(124,197370525368382),(125,14020088509751603191861),(132,1040433780048076967),(140,15385134060406556999733),(143,287233524395634517416398233620),(144,990910129816969369),(150,1072080858955935917306779172883),(153,1157562001754161177),(154,9187523509729216602281),(155,2231322579062941979622203533213704),(156,12544222866020157857817),(157,1031423831812808851),(158,1031427680908943508),(160,8560081976655523029127),(162,626467786025566783427304521860),(163,1121518367436087431),(165,2353017033360305989219557738840072),(168,136352327729177),(171,5192923331458787924176897119510676),(173,210015110283329),(174,206716307046485),(175,59155838735760513194089333094957686852),(178,37782732284096246259638301),(181,945894393487067510901983453235),(183,999917328669024391),(185,999917328669073543),(188,13577299093589848334373),(206,197370525311070),(207,1108003717846843487),(208,1139510222534189209),(209,1117016412914647104),(210,4649863282526226200861544587843324673943289862),(216,4612140935321770958889),(217,881448370657337264749968433157),(221,10773132750418941878276),(222,10773348923201055662084),(224,9335097462319832473769),(230,1026915284316102788),(231,1026919682631049348),(236,257522661258232989104866508807),(241,74357498236005667501834374),(242,126455515504774),(244,573104794257172554689269018985086574796841),(245,59489605699247644798197262016091332645),(250,210013029818447),(251,61147003097275227364555517762478899266),(261,68916630846258663591714948),(266,12886466718),(267,7896075742398544756870),(269,1035953265332461655),(270,102266259734690),(277,269902967459890680502558244892),(278,1153060604975915181),(280,12101532535097921773576),(281,77380439983340797851664537),(283,138554371514557),(287,210013029539887),(290,13023856230184749015122),(291,4280140074941199925307),(294,5132066193989657485290552578818196),(295,68725987008597),(313,1376377),(315,6936791018916199809172),(318,269902968825080357342314709038),(321,9335047902374241239068),(323,2190757759251544668354817846444052),(324,563003285574426677),(325,42041886295825596437030009232193462425),(328,9445872506202488479932),(337,206716307021912),(339,257522661737870855769774653481),(363,1612356293543911494),(364,126035017979635242799349786),(366,74357461301979076927676551),(367,14130701413602044952646),(374,117661570228375),(385,262462633392378466706752110620),(386,1585320401255989277),(389,6678505071188846551193),(396,262470492295739758674184388614),(400,196275644375143),(401,210014103412795),(409,563005484597239837),(410,563006585048645680),(413,13245325252058397057089),(416,4501469478079372656720),(423,80273342496835),(427,1116998820997038096),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(439,1657381842846343216),(442,116561924366468),(443,125358017388676),(452,12027736550504854511622),(454,74357129229057803783684231),(457,210015110357086),(458,126457663250566),(466,9335178527112722612397),(471,15053020595190753755202),(473,923326993851793540),(475,1035934027435786270),(476,932334193106534532),(478,2535603292888878156238794932265042),(479,986377388634980484),(480,36876037950912123319763014),(481,119860593524899),(485,3969690553971082799482829887041415022196932644),(486,708130115659372115451963482134),(488,9298280535363058737300),(489,1052281677784264068520481103889),(494,990910129817165977),(496,105563317805120),(497,12101532538947420938308),(498,13208337187768711651407),(501,227055057428559),(503,9297920205609078169724),(504,129661352860747545828704270),(514,15053020599039849799746),(517,1139540462862303411),(523,562164084331103850326717349548975884582956),(540,12544200349672429617172),(544,287231408959931151598462992404),(562,122060220711062),(565,1843241),(587,1589900967972503632),(588,4259864300668569554370544349796914875236270086),(590,210015110414430),(591,1153060606586691772),(598,1108003719927357575),(599,138003609215111),(618,3726679200437400911901),(619,77380587498735597255950484),(624,76472712479359561232523328),(655,633901773896604307323291877529),(658,12581116359116990382160),(664,1139548159779528892),(670,1121518367436087446),(672,1032478869281591418403330236437),(677,107598714970261185723138084),(680,2535588431865492539137347958571030),(682,9445872513349582291125),(685,126454038577217),(695,1139534415078768836),(696,1121527164670107874),(698,1855543526596026385),(699,13023950806876435439698),(701,16711999657),(705,815235655193903188),(733,4501473984977534910551),(734,56631359111255),(735,117107921231941),(736,115465033909141841289822287),(745,13429788191944442740780),(747,125357211713636),(748,130307430383788),(749,138554371571884),(759,16040902862),(760,16040706222),(763,107598382910851808959569961),(773,193520556802135),(777,959366238378950809),(803,6678284371163511267413),(812,14020088509751603200059),(816,1657393389127606289),(817,138555311210682),(823,12544240884268098887705),(847,1135044011805638848),(848,1540284404713824326),(849,1787965337157812228),(850,287235338559212775893325447236),(851,1751958533056086060),(852,1842008532686258180),(853,74357424408490929508958342),(854,15385471817183799189524),(856,210013029818430),(857,3547445),(858,115461603283169072443539508),(860,3318025),(861,3350793),(862,463918596079534102),(863,124826092160020613624643610),(864,309521584107501464051398189073),(865,3791270980257251470388837298136545044487118854),(866,117112082309213),(867,5645136078852151558165),(868,17282012686477014263275389263913598984),(869,12138353931013465473032),(871,3547417),(872,59157542118928731860879054290394054676),(873,35062649212482430412464148),(875,15385021453371428806681),(876,3547421),(878,3514655),(879,3547423),(881,3252517),(883,14094969864054427680815),(884,267148798886015316252858475615160607746705049290022974),(885,70126147164364328347664516),(887,12544240887017348177940),(888,128106796458149),(890,1819512527466643500),(891,1842030525603495980),(893,3350833),(895,616568497025439369822693802118),(896,14020088513049668231213),(897,309515538445300146136183808029),(898,74357424376962982599639174),(900,1121522765482082451),(902,3449189),(903,3252537),(904,1049447026616762533),(905,115466288269733251592683582),(906,41873765080717827731076330349669171250),(907,14942340130748496445506),(909,125358017388709),(910,59156568563266547544185103954687098884),(914,4501469478079372689496),(915,3547457),(916,3187015),(917,1711436584387518493),(918,3252551),(919,15053002578593220976646),(922,486437142831374353),(923,99438428722307900170190916),(924,108312164221061),(925,12654961887705280823366),(926,126035018123768025208995866),(927,14610298737421724516418),(928,117110136447123),(929,106109314777116),(930,3800484190580992409622),(931,1657456061760471120),(932,15385134060406556999730),(933,15532708012996233412658),(935,114852565098911130903347229),(936,9298023808193663434908),(938,37783396443447944108728380),(940,3023169),(942,3800421128089903693855),(944,9076870067985174544455),(946,122060220457095),(947,80273342496875),(948,756685010740740136),(949,210014909087809),(950,1026900988382969956),(955,3514721),(956,954843394345042004),(958,864771401797632064),(959,1134987379439861884),(960,963850593599782998),(961,1035908187637710950),(963,463926293265104934),(964,1031430430090764457),(965,4612231011163079114812),(967,122060220211335),(968,136904768757953),(970,3449191),(971,3481959),(974,1643872141999194156),(975,4058752122259763609648),(977,684627416702812184),(981,3481969),(982,1008886589873487968),(985,15237560107816880586802),(986,810728206269186100),(987,30528956027999236383219794),(988,56630755065923),(989,4464634540025644245014),(990,76171514145718916993065096),(993,4464634542774020341777),(994,1032474637598514425730978979908),(998,1031448572636463213),(999,1535796200531099736),(1002,13208364209916567371863),(1007,563006585048629286),(1008,1117012568181407864),(1016,84114653020176),(1017,228706539602005),(1018,287230502265566441726428831764),(1019,13134604257418516668452),(1022,4058720597062909034558),(1029,13577290084189959856173),(1034,1896081970556608600),(1039,1008928925903593630),(1040,1040457421158785193),(1047,1720442134777831503),(1051,139104932921569),(1053,29319919527921814285770774),(1056,1139534415481462938),(1064,102763306875729497698246724),(1067,1693419988130267223),(1069,12617969311018801217561),(1072,210014103625815),(1073,711649014467035166),(1080,1657385142991847469),(1083,1157533419083047045),(1085,4612231009514214326340),(1087,940942028867007175288410374204),(1089,12987070831177568550997),(1090,262472003526792244406432153644),(1092,66528238903390),(1095,6678284371163511226453),(1097,1612349146651205673),(1099,125358621237395),(1101,35062427820024499074736153),(1103,463924093772251198),(1104,4612122919272450531357),(1106,125358553636981),(1107,35062427860559644097486873),(1109,123314344747336099095494722),(1113,567647482688687419338054847308033073520677),(1114,1035926876180766772),(1121,13577290084189959888913),(1126,983027757818553239522131492868),(1133,13208422760010325221414),(1137,126455917699124),(1144,113945870734200160700399693),(1147,1135024768069632089),(1148,959366238378991749),(1150,981901280825409620),(1152,563016479713959967),(1153,13208364209916567396439),(1154,810733703222796349),(1156,98966248038452),(1157,8523395679379461947524),(1158,12618009843965539008534),(1159,125356406153333),(1161,1116972980930379896),(1163,633901773896644841369205645522),(1169,13577272056596035665965),(1176,115465624137407002751582270),(1191,1032479776197398126353835532365),(1195,14020088509751603241019),(1197,17614096576441723279861470218716069894),(1199,12618036870511575359570),(1201,1008923978503233625),(1203,210015110283326),(1204,210015110283295),(1205,12617996333166656921622),(1206,7708157486397560813708492415868996),(1207,3416421),(1208,3023205),(1209,9335178524913699397813),(1210,3383639),(1211,2810185),(1212,210015110307871),(1213,3416445),(1214,1715924790651093072),(1215,14020088513050674995245),(1216,309521886338974382107604516952),(1217,37783433323428041827483725),(1218,1071984270166614182),(1219,210014909030462),(1220,12544308438262644121620),(1221,3383679),(1222,3137917),(1223,1031423832416747653),(1224,689133764974657566),(1225,138554371571901),(1226,1540278907021344799),(1227,37783211994028202860871728),(1228,309521886338983395354844299344),(1229,945894392933638166542572634174),(1230,3671482606295977316793560202969176),(1231,1157564209166024768),(1232,1157562001754161216),(1233,1134975282261262366),(1234,13208364209916567396422),(1235,1724945185521860696),(1236,990909030104211609),(1237,31133566511759140646985750),(1238,1116958684728524830),(1239,1026940575633997924),(1240,106113140523038),(1242,3137889),(1244,103669669072943054303297556),(1245,16712007911),(1246,13577348634285194215472),(1248,1013415479542808606),(1249,84119082500126),(1252,107598678058756989319151652),(1253,3416405),(1255,8597047495454515265576),(1256,29319919527920164951179334),(1257,1932097572764876880),(1258,1724931989905834064),(1259,3449173),(1260,74357203016034095333597334),(1261,115465033841591145481297942),(1262,9445872513898734166197),(1263,1873550777474809936),(1265,210014908956695),(1266,210015110414398),(1267,1139534415213011077),(1268,210014908956737),(1269,106113139982364),(1270,35062649212482430412439572),(1271,689132662241525788),(1272,2353026940507877405001654595010628),(1273,869296994543542434),(1274,1139548159443697773),(1275,1724939137671037008),(1276,9150274193224595308596),(1277,1720443784045273175),(1278,9297848145814540156980),(1280,262470492037476332793191841836),(1281,17181909207),(1282,103366240968851),(1283,117110606307475),(1284,7748722335223546645038959518269460),(1285,120960709206164),(1287,1585320401054654544),(1288,4612122919274464018463),(1289,99135754527527676150095889),(1290,2924885),(1292,1026904286045216792),(1293,36574286156395326886051920),(1294,12618036865563303231510),(1295,3088727),(1296,3514709),(1297,9297843613625530097688),(1298,810732052009189428),(1299,954847240085209152),(1300,963854439339966528),(1301,86321931223104),(1302,1693419988130259032),(1305,3449209),(1306,107598678058756990325858372),(1307,1013428126947205270),(1308,3383655),(1309,1603338648727216205),(1310,210013029883966),(1312,196819494412358),(1313,1139534415078654100),(1314,1108007568822427783),(1315,8560158544446727987336),(1316,1720563080050171935),(1317,15237433991633413062678),(1318,4464548962835691454486),(1320,1585388571379613776),(1321,14094924818162213699622),(1322,1711436585662906428),(1323,1711436585663037500),(1324,3166850113202627131669033295454382120826470417),(1325,1135023662652203097),(1326,954862083559333940),(1327,37783433390988083551780924),(1328,954846690396545048),(1329,1860174668498657311),(1330,9150539889658148102169),(1332,12101951378660568727622),(1333,3449175),(1335,13208337187768711503919),(1336,3449161),(1337,257520848090887017343499141128),(1338,3837359667078882705416),(1339,31435650401717407049105416),(1340,262468981064678267941168398340),(1341,31435650392710207794348040),(1342,9298203974172413624516),(1343,9298226493818341236872),(1344,1139514621721690274),(1345,2535603292888878138225496202870864),(1346,227055057428511),(1347,309521886338924840862033125405),(1348,309521886338924839762521620540),(1349,2793801),(1350,15237506058024618049574),(1351,9335097462319832735908),(1352,4501442454832206774334),(1353,33551491928950896100589612),(1354,105563317248024),(1355,368941194134894876015593128004),(1356,32039854985043497655459884),(1357,1121524411662123108),(1358,105563317149720),(1359,141304157438017),(1360,235851754471511),(1361,14130642861308592717904),(1362,4612122918174683955231),(1363,3514711),(1364,103366241001619),(1365,1711436585663037532),(1366,5132058759699407531524040141357188),(1367,102762273731957281459183645),(1369,120960574963845),(1370,1134986279256858705),(1371,14020088513050675290204),(1372,1026926273861558336),(1373,12617996333166656921670),(1374,193520556802073),(1375,1544788004811014232),(1376,1657385142991724561),(1377,3514697),(1378,1585320401457315857),(1379,6913007703),(1380,810733705034899477),(1381,3121493),(1382,117658348167263),(1383,1026919676791791668),(1384,1026937825042530436),(1385,12544457057050414456900),(1386,3547447),(1387,124826092403235885767188519),(1388,1026919679476473908),(1390,9187523500931043066009),(1391,1135013219238117404),(1392,309521886043754414385807376404),(1393,107598936367221066481573956),(1394,869298644079460514),(1396,59157542297214160414181783057531052100),(1397,3023201),(1398,3579082729849721864223),(1399,13023869738784070877252),(1400,31435650392710207794364484),(1401,454916894853079110),(1402,12101519024300046811206),(1403,959350843336884357),(1404,12886278169),(1405,12886376473),(1406,1139547611433074881),(1407,4058752123909970575408),(1408,3481929),(1409,116561924366473),(1411,1585320400987529245),(1412,138549740404761),(1414,117659019165721),(1415,3579082729849721864262),(1416,117112081981461),(1417,563006585048645692),(1418,8560320698775009263749),(1419,4612208486567536721951),(1420,1157531219254345876),(1421,1108003719926767639),(1422,29319919509905216216023062),(1423,1031445275242299525),(1424,963862685744357416),(1425,1711436585126035516),(1426,117660630450262),(1429,138551351017525),(1430,4612122919274195361821),(1431,1032498818955718821412696948821),(1432,196819494387791),(1433,14020088513050674896941),(1434,1441187619047702545),(1435,117659019165761),(1436,4612172464368661545008),(1437,1044961022799618212),(1438,118211795779732),(1439,1657385142991986736),(1442,4612235505416387600413),(1443,1032479775975951629076266516540),(1445,102763306875727298473205780),(1446,12544348967910376710169),(1448,37782178872765186920652825),(1449,37782178872765186920652820),(1450,210014909030494),(1452,1008926177124515936),(1453,3137893),(1454,262470492037476332790507159556),(1455,4612181471567312191536),(1456,3137895),(1457,302090618514056439836755607574),(1459,1121523316177813670),(1460,56826191981916165036359704),(1461,136904298913985),(1463,13171538285660035973180),(1464,1585320401323098129),(1465,9076811512392852299974),(1466,1108003719927685270),(1467,881516070503235678486193799188),(1468,1008859097384321048),(1469,287230502265566441726428758036),(1470,7121258459652959666300),(1471,107598678058756989453492260),(1472,1062975421308764229),(1473,102762421305909871135719444),(1474,841868142569722708600786780180),(1475,136349643374633),(1476,2231322579062941979623303044972566),(1477,981897982155882520),(1478,257518127491184936533677473800),(1479,2941269),(1480,16040648878),(1481,2353026940507877405001653923905544),(1482,136353669652505),(1483,940892767501369921841075494941),(1484,257522661479598424339130122248),(1485,117658348609669),(1486,1013415479542808639),(1487,105565196386345),(1488,13208620918393929523298),(1489,210015110225951),(1491,106109314777112),(1492,13208364209916567281702),(1493,1607845547359404080),(1494,626468994951359375908892221589),(1495,1657384043480408112),(1497,103065206253218178899132484),(1498,17181909223),(1500,12617996332616766398486),(1501,841868142127126952721036771348),(1502,1697924136976580687),(1503,74357498236005668642668679),(1504,125356405981225),(1505,1035951622306185240),(1507,3481957),(1509,74357129229057799958372487),(1510,16711999717),(1512,4612231011163213332542),(1513,103366240837765),(1514,103366240018453),(1516,126458065182804),(1517,119687567288493311217205314),(1518,76170591758968490734878868),(1520,562998337772101663),(1521,56497220306621171344277607955120693330),(1522,9076843046387410083975),(1523,1445722556434227231),(1524,959382182505652377),(1525,210014908694575),(1526,138555109113897),(1527,124807187701924),(1528,12101532535097787555848),(1529,124806717800596),(1530,8781690634858913120422),(1531,968391031027835033),(1532,117661972242521),(1533,68725315903519),(1535,13208364209916567396390),(1536,1855549574715605080),(1537,210015110357031),(1539,140754200338601),(1540,4612077878328575647773),(1541,16644571177),(1542,1950094376940568593),(1543,4612077878328240087060),(1544,1441187618913247249),(1545,12101532540046932475912),(1546,1612345298226176038),(1547,7748791668936527646585113314836560),(1548,14130629347210840129558),(1549,684626311486185496),(1551,1134986279256465449),(1552,123705326026768),(1553,1139534415078768788),(1554,1139516821281816738),(1555,102763306749625409194074141),(1556,959382179284066437),(1557,16644472873),(1558,230905629884478),(1559,1720443782971269151),(1560,9298194926832661831741),(1562,1134993975838171159),(1563,1035914782559625239),(1564,1135032458745126981),(1565,66797431642251958597894164),(1566,1720443782971244575),(1567,16712007895),(1568,869294245831483545),(1569,135802303979668),(1570,210015110357054),(1571,130307430383781),(1572,8458230324885248585012813404741700),(1573,9445872512250003554485),(1574,77380587534779238151790760),(1575,141303889002561),(1576,210013231210558),(1577,1130538760830238870),(1578,13208364209916567396393),(1580,1720443784515035223),(1581,968373436358566035),(1582,1153060609539449013),(1583,4612122919274464084030),(1584,436899197540278334),(1585,102762974748767778006278212),(1586,210014103674911),(1588,130307430523052),(1589,287231409033736143941413617684),(1591,990909030104211613),(1592,299616552193190515651312746525),(1593,990909030104211589),(1594,9187514498681872752846),(1595,981897982156210240),(1596,1657454962383061072),(1597,210013029621791),(1598,309517956961044677848063270956),(1599,1116979577060335711),(1600,2535571103424878000936832075251758),(1601,14130629332913430413334),(1602,107599010154195162095173700),(1603,196825936879717),(1604,208915598712892),(1605,1657384043480211527),(1606,887312492832915590),(1607,14020088509750529499195),(1608,14020088509750529450013),(1609,208915598712924),(1610,12544240884268300673106),(1611,210014908588079),(1612,99135754595086069882552388),(1613,13134604256868827963428),(1615,107598678058756990325923876),(1616,869298644079050780),(1617,107598678076773038438522948),(1618,25636462686),(1619,25636356155),(1620,6494042136800291659911),(1621,990910129817288852),(1622,136904567349417),(1624,990910129817165981),(1625,12617996333166656897043),(1626,108312969494662),(1627,1585320401323098143),(1628,1697910392007360543),(1629,1843368),(1630,76170185763930494244798588),(1631,8117535783463230546077),(1632,210013633888318),(1634,118207567093831),(1635,13134604256868827963460),(1636,210014103388219),(1637,210021687181415),(1638,968391028141875336),(1639,981902380337037398),(1640,31435650401717407049089032),(1641,1711471770639171676),(1642,1139532208941039644),(1643,9335169515514481582200),(1644,74357719596934553157623974),(1645,99135754586078869486370821),(1646,115154464449364470646194244),(1647,8301899608416768942144),(1648,84119082221596),(1650,2251609936497372893390938420232236),(1651,1026937827122905220),(1652,13208364209916567142441),(1653,1134993975838253151),(1654,74357129229057800495366290),(1655,262471398990104467994314973190),(1656,8412697199442405212308),(1657,2941239),(1658,14942340134597927993410),(1659,14610298741271156064322),(1660,623979815102177205570130706585),(1661,15385107033861393260612),(1662,59543433975688665248694280),(1663,9335065929424987136153),(1664,123159329734855),(1666,31435650401717406243364872),(1667,12617949347),(1668,9076838533990616055943),(1669,106113140523036),(1670,1032479775533247790653750550596),(1671,869294244891959444),(1672,126034796825896133218549828),(1673,106115020120092),(1674,14020088509751603462235),(1675,13023815695588877959188),(1677,287231409033736143941413781524),(1678,8412706206641659936900),(1679,4501501003276764282968),(1680,194072191680574),(1681,963857187447447575),(1682,14020088509751603454037),(1683,135802303979684),(1684,13134644787616005505101),(1685,126457663250599),(1686,130307430326404),(1689,116010624778388),(1691,981897982156111924),(1692,12618036865563303231507),(1694,15385039471619571621970),(1695,959370086871089305),(1696,7121132315977137430549),(1697,309521886338974382107604484125),(1698,115465033810065948089704470),(1700,196819494412375),(1701,37783211994028203599167568),(1702,37783211976013255199653968),(1703,107603142224867673034735684),(1705,139104933036257),(1706,1724947384947744828),(1707,633901773896644844117984641221),(1708,13134644787616139747396),(1709,4612181471567916310615),(1712,1540279456911474695),(1713,12148039828),(1714,107598678058758090038738980),(1715,107599010154195162094927908),(1716,206716307144792),(1717,99135754586078870493511688),(1718,126457663250569),(1719,4058720597063177469983),(1720,4058720597063177068561),(1721,864775245389873180),(1722,139104932602037),(1723,981897982155915292),(1724,130307430326444),(1725,4612122915973311488029),(1726,139104933036225),(1727,477901076671890490673880834183),(1728,33249297399069381187207216),(1729,107598678076773038304280661),(1730,1121526065091354820),(1731,896271857694244949),(1732,1121523316177797229),(1733,1108003720128938134),(1734,9150287705672744869909),(1735,13245226164069427986454),(1736,38218955984923233087393071815438270486),(1737,210013633912863),(1738,4501491999926404235344),(1739,136905171460325),(1740,2231322579063310946033274303594518),(1741,226505905651800),(1742,139104932782273),(1743,1589831148581290032),(1744,120960709206212),(1745,1585320401457348696),(1746,8264843990133075779605),(1747,66498779337639292866560134),(1748,188573157204038),(1751,188574432215102),(1753,1013427027905642644),(1754,4649863282525982819374847845489714912513114118),(1755,981890832041975954),(1756,99516741582876),(1757,1040449725517054102),(1758,140754200354985),(1760,15827729787694709162006),(1765,1116998820997038110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb862f181d50ad1 0x8a174c5cb1901 0x6543fc42f588e2 0x1ed21c3c41305ef) (w 0x5fc42e410b8216 0x234a2f1cbe10b9f 0x206c2f18671849e 0xadc2f1c2f511be)) (q (w 0x2d340bb883c8d33 0x235c50e875b1396 0x1a6446486951b7a 0x237c20e8be110ba) (w 0x178c07e808b11ba 0xbd446f867105ea 0x19c65d984368bc7 0x12cc31b8b8f086d))) (q (q (w 0x147c46a8acf1482 0x354c32886150b56 0x22d446b841d08a2 0x151a34cc68f1b7a) (w 0x14ec6c883a30bea 0x107446a8acf0c6e 0x29a357c8b511ae 0x1af42ef87d50c0e)) (q (w 0x238c3ea40a781fa 0x1e5c3f480a68d9b 0x206c42d875f154e 0x36f446b88b50d32) (w 0x23742f1841d0d1e 0x1262053c08b05ea 0x103c1938af50702 0x1abc6de86911192)))) (q (q (q (w 0x25bc58087e9192a 0x1d7c5538ad51396 0x10744b587630eb6 0x23742f1806d03ce) (w 0x234c28088d50116 0x22aa1c0c2f5014e 0x272c5808c95013a 0x7c3ad875f0d52)) (q (w 0x1074064895f1732 0x32600e8cd0803f 0x6dc24cc6070795 0x105c4f48209040e) (w 0x3245dd874d1316 0x2b3c31b88ab0d52 0x1ba41c081070202 0xc9c280840f096a))) (q (q (w 0x235405388d30982 0x32620e806d05ea 0x6de1f587310139 0x23240db80c90f6d) (w 0x7c46b8dbd0d22 0x14041c08101020e 0x23742f1806d083a 0x235405388d30116)) (q (w 0x7da00fc2f5159e 0x130425a8d970bba 0x1dbc1d1860b116a 0x1d7c4ba8b010f56) (w 0x103c2a1808b11ba 0x9843fc40c9836e 0x23241938aff02f6 0x36f442e85dd0d22))))) (q (q (q (q (w 0x25ac45a81051b2e 0x140404588dd0d42 0x82636688d6840f 0x365c6c285dd18f1) (w 0x1ad43038209082f 0x1e5c3d587e906c2 0x81c3af8aa70192 0x103c332806d0a02)) (q (w 0x206c00f808b11ba 0xbd405388d30bc6 0x7c07e8380803f 0x18dc0af84368193) (w 0x20f418b88c882bf 0x12cc262867f056e 0x2dec05b8404840f 0x18040eb82070a46))) (q (q (w 0x238c35a8a5310c2 0x1dbc3f488d70c2a 0x2a9c6de864b0f2e 0x2ee4348875f12ea) (w 0x3242d5850115f6 0x29c469801f01fa 0x22c46e806d0bc6 0x266a00fc47105ea)) (q (w 0x1d7c55387970fd2 0xe1428685e908b2 0x71405a864a814f 0x2e6c39c40c98b56) (w 0x28606c80a0840f 0x26a104c4a109e9 0x19c217ac13d17de 0x714693438186ce)))) (q (q (q (w 0x1d6c4e588b28bc7 0x18ec20e8a1d0e8a 0x19c629d836708e2 0x1d2421e82850a99) (w 0xa1631d89cb12de 0x36622a6c2ad003d 0x157a350c50d070a 0x1ccc57a46af8c2e)) (q (w 0x1b5607c8bfe8d9b 0x25aa374c1af0fed 0x22ac5ed809d12ee 0x2ec06380010d46) (w 0x92c0f2409d8982 0x31e10282010177 0x1fa45998a990d0d 0x143428487d1129e))) (q (q (w 0xdfc04a875b154e 0x10742ef8a1d0b76 0x1a1a0f2c6550c76 0x28e44c5856d0552) (w 0x40418c843d0e9a 0xdfc0f2850d0a12 0x18ec20e85df0b76 0x2d14670424b8caa)) (q (w 0x1bb600f8be10caa 0x79408386c70495 0x4da0f2cbe100da 0x20c209bc5df06fe) (w 0x22c00f824b8562 0x9fc57d46f38dda 0x280238cc81d0e17 0x20723a2c4cd0976)))))) (q (q (q (q (q (w 0x9fc379869515f6 0x1bce376854d003e 0x209a3cdc5ab0c9d 0x7c37987d38562) (w 0x26844ae46ed8dda 0x1bb62a6808b0dda 0x1a5e37685210d2d 0x2b82379c289003d)) (q (w 0x107432a8c590bea 0x262c3b885230986 0x1ffe21d874d1396 0xa2600f82890dd9) (w 0x1ffe261841d0ffd 0x210e2fc83611b11 0x304c1d180390d85 0x107461c894b036e))) (q (q (w 0x1d7c580875b1396 0x181c39d41b7881e 0x16ec1bf895f0d87 0x1e7239dc5df0a02) (w 0x88c11f85d30cba 0x130459f85f90d0a 0x150c6cb860b0bba 0x6dc3d5876f0fd2)) (q (w 0x14043af8975154e 0x107439d8953081e 0x272c3b8852a836f 0x22ac4ad8001087a) (w 0x18ec20e84c1096a 0x8fe1bd840f00da 0x1dc44e581a5086d 0x4041bd823f0a46)))) (q (q (q (w 0x6dc4b584591ac2 0x18ec20e840f0e76 0x696138850100da 0x1a5c376801f0512) (w 0xa2628087fe836f 0x151a0dbc471036d 0xd9c33889ab0cce 0x1d6c4b7863b0a76)) (q (w 0x23ca34bc41d143a 0x1492376c08b0a9a 0x214c4068aaf0822 0x24fa3cec1890326) (w 0x65c41847ff849e 0x10ea376c08b0dda 0x1bb43ff45258a4a 0x7c158808b12ba))) (q (q (w 0x1b1e36382868ddb 0x171434b853b020a 0x16ac4e788ed1572 0x153440e86510b52) (w 0x7c0f3808b083a 0x2cac29086ed036e 0x1ffe00f870b003e 0x23a242dc5ab0c95)) (q (w 0x1ffe3ff854d049e 0x1ffe3ff8b2b003d 0x1e42445cbc31271 0x2fec4d848b38b52) (w 0x222e44588b3104e 0x9c41bf841d0e29 0x1c56445863b032e 0x4142e283670d8d))))) (q (q (q (q (w 0x107434b8715104e 0x1ffc00f888b0a76 0x7c158824f0dda 0x1b1e31e86fe8d2f) (w 0x16ac54d81e51051 0x79449c46ff803e 0x5dc40841e58f22 0x2fec4098b450e2b)) (q (w 0x1a5c37f8dbd03ca 0x7c0db86ed0ffe 0x7c15886f30caa 0x65c0d28940836f) (w 0x1bb43ff801f1066 0x11c400f82b1036e 0x6de5b08cc0834b 0x79613582670439))) (q (q (w 0x23cc3498501127d 0x1a5e0d1883084d7 0x2741d680390745 0x600088aa813b) (w 0x68a376c3291981 0x22c418893f0a9a 0x21cc28187f48de7 0x214c06284c502fa)) (q (w 0x1bcc2a688f30312 0x22c00f863b1062 0x1bfe00f82c30de7 0x1bce00f82b10de5) (w 0x199400f82ad1341 0x14043fac1a50de6 0x182c219809c8fff 0x15ec415409d881e)))) (q (q (q (w 0x421b44338e76 0x2c04036809c8003 0x1fd44ba876f0ebe 0x27600f87ff12d6) (w 0x103c39d841711d9 0x27421e8361170a 0x1d7c4e587ab055a 0x18ec20e896b0eb6)) (q (w 0x1fd40d286f30d22 0x365a04ec01f0ffe 0x3146b944179722 0x4142a6881d003e) (w 0x1bcc0d28691013a 0x2aec11f860a9117 0x1d344e589750ee2 0x22ae3d285f8847f))) (q (q (w 0xc642ee85c307d6 0xd8425a8d971b0a 0x8fc21e843b170a 0x1074207873b11da) (w 0x1534445806d0c76 0x7c04e81070202 0x1fd40d286f30d22 0x27600f82b10ffe)) (q (w 0xdfc1e086c308b1 0x25bc0af41a58bbe 0x19c43ad86531396 0x14ec1b3841d143a) (w 0xa14329815e847f 0x26920afc9cb12de 0x1ccc3c98af50bea 0xd9c29d828702be))))))) (q (q (q (q (q (q (w 0x17e4575852a82bf 0x216c6a98936850b 0x138627984e08ce3 0x2132279c41d0e75) (w 0x272c55786c38312 0x21b4281845b0eb6 0x13cc476817d186e 0x2746de801f083a)) (q (w 0x13cc39d882a89e7 0x13ce04e8dbd083a 0x14040828c1918c9 0x12f40968db48feb) (w 0x76405387630eb6 0x414198899513da 0x2b240c28813014f 0x18ec13f841d1022))) (q (q (w 0x20ac1bf806d003e 0x209c0c8809d1b7a 0x21a2096c4f3103a 0x8fc08281d9832e) (w 0x41461d851e847f 0x212c4358615018a 0x114411f89370ce2 0x21a211fc17d0c76)) (q (w 0x21240be80c5014e 0x107411f85ab0f22 0x1b400f863b013a 0x57c4e740a786fe) (w 0x29c41f80c50ca2 0x4b432181e7083a 0x7c04e84f306fe 0x19442d5851e814f)))) (q (q (q (w 0x23a41418d530c2a 0x114405381490312 0x29e096809d09e6 0x23b40afc1971271) (w 0x2746de80a7047f 0x7c158812d09e6 0x4b61578056814f 0x11ac4134283814e)) (q (w 0x916122852289e7 0x284a338c06117e1 0x317440d47638822 0x1ede20e87b68fff) (w 0x234a445c1891079 0x22ce46b873b032e 0xa9c46b48b58626 0x312c46a8acf115e))) (q (q (w 0xa9c2aa88b2854f 0x185420e867f0966 0x22d4153cd7d0c7a 0x10743ff8d7d0c7a) (w 0x20fa3ffc283014e 0x2ae43db80a1098a 0x1cec47685a511d6 0x354c474864b083a)) (q (w 0x2e2408289c08143 0x1cec2ef81d311d2 0x28431e88ed06fe 0x1ffc40e88b11192) (w 0x286053841d0506 0x61c66880610ff5 0x2ae43db84c5107e 0x103c28088b111d6))))) (q (q (q (q (w 0xa0e4cf8691179a 0x1074141873b11d9 0x267c0538691103a 0xaec02b40a18142) (w 0x28605080a70507 0x2532053c3510631 0xd9c14343198e76 0x35f44774287928a)) (q (w 0xaa434643518142 0x1e4c3f1845b0ad2 0x18ec08c468d8eb6 0x25140e282a68233) (w 0x349c059843b0c6e 0xc4c4e5861b052e 0x46446c89dd0966 0x185420e85b90b6e))) (q (q (w 0x71446042a78d22 0x10ec31b89450576 0x310c693882d0166 0xc4c4ee84b3054e) (w 0x1a344e5811911b2 0x16d42dc841d0a02 0x253430a86910b6e 0xcc45b142a78c7a)) (q (w 0x3f40c2886f0a1e 0xa9c49d8197105a 0x16e42da88ef06a2 0x15fc57e40a18142) (w 0x168445842a78142 0x23b21a8c57b0142 0x2841a8868d8b16 0x1a4404b42a7854e)))) (q (q (q (w 0x162c05040978142 0xa9c04b863d11da 0x6242628852812f 0x24fa153c79d0143) (w 0x5f4439435188d6 0x214c2628aed0f3b 0x25c418841d0312 0x107415347b78116)) (q (w 0x1edc1a842a78a02 0x25c04586f3118a 0x179c2f2849886a3 0x126663d868b0d12) (w 0x24fa3dbccbb127d 0x25c41882a70d2e 0x1a5e2ca8948854f 0x26a3ffc04b0af1))) (q (q (w 0x252429f813d038a 0x15fc2d08595118a 0x254415388dd0626 0x21be1a880970862) (w 0x15a459c593126d 0x4240ff48b58b3e 0x1e240e281c113e6 0x1dc429141c18a7e)) (q (w 0xd442ce886e927b 0x70415988d886a3 0x167c4608593128a 0x22c2bf894d1146) (w 0xd461a8809712aa 0x21be51c898b14a5 0x23060aa807714b1 0x79c20e873b0f6d)))))) (q (q (q (q (q (w 0x162c00f45918b22 0xd441538591118a 0x22a153c09712aa 0xa9e1a882a70b1e) (w 0xaec15343518562 0x199407e803a8b23 0x1ede2ec86808077 0xafc04b835111b9)) (q (w 0x71417a4351854e 0xa9c488803a85eb 0x15fc17a89490c6e 0x1bcc21883510626) (w 0x25c4aa8591118a 0x22a01dc2a7057e 0xec47982a78b3a 0x15c15a803b812e))) (q (q (w 0xd465d587f6812f 0x32a2c8c38f0af1 0x18fc6a940cb81b6 0x253e2ca8a3a928f) (w 0x29e24adc6291555 0x16245d7495f86aa 0x25963148d6892c3 0x6ca19dc5810675)) (q (w 0x18d459941b38c6e 0x26563188d6692ef 0x26aa4cdc631156d 0x141c56249ab88e2) (w 0x9de68382769367 0xba24dbc633168d 0x16cc13e42e98b66 0x7062d381c084fb)))) (q (q (q (w 0x16ea04fc655013d 0x162c0d245bb8b16 0x91e1958246834b 0xd424dfc477161d) (w 0x16140f543518b02 0x2676315899c83d7 0x2aa21e5cc9b0795 0x189422449c1863a)) (q (w 0xc7407384f1052e 0xf6c6ab8650938b 0x139433d8619088e 0x271e347864d0c2a) (w 0x1cea481c5851205 0x16a4126473b88ee 0x26762c9899c849b 0x2d724e6c3671705))) (q (q (w 0xea4f0c40900ba 0xab401d49ed856e 0x16cc2db828693ff 0x331c2a642878a9a) (w 0x15fc2d58286941b 0x16545064287883a 0x18dc4e68753178e 0x283601d841d06ce)) (q (w 0x15ec509c58b1055 0x28be15688d4942f 0x1ddc5628b070fe1 0x17743fa868b0fd2) (w 0xab446b8a319b2e 0xc9c20e8501145e 0x28bc15688d2945f 0xec4f68a170b16))))) (q (q (q (q (w 0x32924f6c097141a 0x24ec08c85010fc6 0x15342dc85b711b2 0x25c01d841d13da) (w 0xec04b8287106e 0x27b62bd89428233 0x28344a2854d0b16 0xec1438431026a)) (q (w 0x283615b8828850f 0x46604b82870231 0x462143c50f0dd9 0x27fc46e411988e2) (w 0xbb2517c119142f 0x2a3c58142ed87f2 0x14fc0e2882101ae 0x15fc2ca89491477))) (q (q (w 0x254415a88c50dfe 0x1074218893f113e 0xec1938a2f12aa 0x27841d44a3f8232) (w 0x5121d4c5a10746 0x35c29f882100de 0x162c4a48951038a 0x20c437f857f0b2a)) (q (w 0x10c451f82b71976 0x28bc01d811912aa 0x252451d895081af 0x4662bf85950b16) (w 0x35a0a2c65b1401 0xad402b40d788e2 0x25e23880968dff 0xab44f0c2b71035)))) (q (q (q (w 0x2352517c4710076 0x162c2ca88d71462 0x236400f8501064e 0x28bc20e89ff11a6) (w 0x147a4ffc03b012e 0x1854062854d19aa 0x354c34c857f0b56 0x27fc290868f0ca2)) (q (w 0x28bc06b84510076 0x10ca28fc471012e 0xc742ca8da5056e 0x4d43278a0d1886) (w 0xec06b80b3083a 0x10ce04b851f0862 0x15fc01183191275 0x9fc20e857b0866))) (q (q (w 0x93218cc0970a3e 0x2534427863d0516 0x27b42ca84d50046 0x2cc6b1827f083a) (w 0x10c4228813501ae 0x227c04b851f0632 0x8e01d8327083a 0x24ec49b8595003d)) (q (w 0x9fc21881350046 0x27c2011c0970a3e 0x103c1bf863706ce 0x16dc49d894d128a) (w 0x16a42d5854d0b66 0xec04b80230afe 0x1e4a06bc8370047 0x240c31b836719f6)))))))) (q (q (q (q (q (q (q (w 0x15342da894d128a 0x3246de80d70afe 0x10c401d80230d1e 0x8e23880970a3e) (w 0x95c37b40d7942e 0x2a0413b413584b6 0x10c408c80d6849b 0x8c4aa80970de6)) (q (w 0xae401d402388e2 0x2262011c02308e6 0x43c085403b8b26 0x35e6cf852a812f) (w 0x3392085c02f089d 0xdc42b0410f87d2 0x87c2ff41198baa 0x13b43f042778452))) (q (q (w 0xb0c474428b89ba 0xc6620485f88587 0x2c521f4c6911b79 0xc62219c53f038e) (w 0xc6643083af0b8e 0x2334211894f0e7d 0x14041f5847388b6 0xf541bb451f92ea)) (q (w 0x23741f48afa87ab 0x22ba2dac2bf0562 0x16d62da82b10576 0x16d440d82b31061) (w 0x16d454a881a8b6f 0xfa415788188d33 0x16d42db881b0d32 0x16de2ce85f88b6b)))) (q (q (q (w 0xf0c009801706b1 0x217234cc37306e2 0xafc46e46f3830a 0x10962128cb2906f) (w 0x227e06780df0f59 0x65c0bf8a4910bd 0x68a4f6c98b12ea 0x24fa0d1c2b3055a)) (q (w 0x28920d1c1a30566 0x68c46e89ff8572 0xddc2b741a38b6a 0x28be15688e8942f) (w 0x18f46be89c711a6 0x170c5c041a38346 0x8ce11986509463 0x28ee26e8429088d))) (q (q (w 0x203251fc1bf0529 0xaec4624a4f80be 0x84419b4a599062 0xabc43c4211841a) (w 0x187c623867c866f 0x18742234a67853a 0x29e60e98c1494db 0xa52547c2b311a5)) (q (w 0x2a6e0d381ab0626 0x285a47cc8f906ed 0x2df250bc4e51566 0xc4c2f14aab81c2) (w 0x71430f82948bc7 0x3aa557c31313ba 0x187450b4ab18146 0x13940ab8c22942f))))) (q (q (q (q (w 0x101c264852c82af 0x2b260738810956f 0x116256dc2bd1175 0x69222cc35306aa) (w 0x19fa0d2c5bb0c12 0x74c43745bb94da 0x2b9e683887c94db 0x299e0708a671a7d)) (q (w 0x17602e836b1825 0x2bae2f083851349 0x1efa239c37b08e5 0x116c302864514c6) (w 0x15dc2954a63820a 0x222420786010c0a 0x366a2bbc50108f2 0x18ac3224afb92ea))) (q (q (w 0x183422a85669607 0x2c1e3008644960b 0x20aa2dac5b51055 0x16644754b0b8b12) (w 0x29605280ea961f 0x20644158a791051 0x32ec2bb8ada94f3 0x23a40238a8e95b7)) (q (w 0x2b6c2bb88270aee 0x103620685f8951f 0x1e8a54dca9b10f9 0x16c66d4b2781d2) (w 0x254154856c9653 0xdfc2ef82a99472 0x181c3ea4b2b88fa 0x28e44c585df0d0e)))) (q (q (q (w 0x15aa599c6450f7e 0x181414f82a11b1e 0x2cac3df86450c06 0x298a2b5c37f0b3a) (w 0x1f52531c50f1b5e 0x1804301868716c2 0x16742ef856b1666 0x1a4c557456b88fa)) (q (w 0x2cce15c881c9657 0x15ac4158577047d 0x78a11fc2bf0572 0x2a3a2b5c61b0c46) (w 0x11cc22f4a8f857e 0x2a3e15c8a8e88e7 0x68e11f85770345 0x18742ec849f0899))) (q (q (w 0x135c4b98683046a 0x135e27286930626 0x23ac31589ed1801 0x2a3c07084d708fa) (w 0xcc453144d78346 0x20744b98ba70ca6 0x13942bb84d708fa 0xae415f81a3151e)) (q (w 0x156414d44d78b3a 0x25ce03587ac8aef 0x16424f6c3730ac1 0xd7434c859183be) (w 0x290c30c842b0852 0x169c219853f1846 0xf82219c0e11ac6 0x68c21984e51656)))))) (q (q (q (q (q (w 0x8fc26b8a8f15b6 0x9ac0d241a38572 0x694476423f92a2 0x8fc4cf86910a02) (w 0x9ae23b893e847f 0x8fc1358477133d 0x15c3288c2a847f 0x6921f0c1a3047e)) (q (w 0x114445d88bf1642 0x16bc37f83e08867 0xaec096881a87c3 0x32ec1f044d780ae) (w 0x299c2768c4c87c3 0x2b1c49f499f8626 0x1ddc5074a438346 0x29e420784770f32))) (q (q (w 0x2be41f08233104e 0x283e1f08a4318ba 0x68c5078c4f047d 0x22ec23b84329487) (w 0x310c33b84488867 0x298e070864f0c32 0x10cc53182c9017d 0x283c11f85af1486)) (q (w 0x2be205fc3e10346 0xf84119882b18ba 0x10ce05f81a312a2 0x16bc53182c91055) (w 0x254445f8433047e 0x32ec1f081a3017e 0x8fe0d18a58817f 0x231411f899f1855)))) (q (q (q (w 0x68c4628c0b0346 0x262c4f1851e847f 0x1dc43b7860912de 0x12cc1bc860b137e) (w 0x1c00d8da70ad6 0xc62164c6250a02 0x1774212805d0d52 0x25d44c58a710f56)) (q (w 0x1dbc3b987750ae6 0xa2c30583df071e 0xd411a86810966 0x25544888913039a) (w 0x68c46289490b36 0x188c13d82c90a02 0x34fc621829d0c3e 0x2554488802313f2))) (q (q (w 0xc4c13f81a31292 0x25bc07e851e839b 0x14ac1b587710ede 0x20c411ac06319a2) (w 0x2444280869d039a 0x23144a4859b12aa 0x30ac0d1893f081e 0x231413580bf0b62)) (q (w 0x12620e6c23f0346 0x2b438d423f947a 0xa7414b862517d2 0x1c4430942c981c2) (w 0x19dc4d4844f0c4a 0x298c07082c90636 0x73434888b1173e 0x8d440e42c98dfe))))) (q (q (q (q (w 0x168423b840f0592 0x238447588ef0a02 0x1bfc0e686911162 0x2fc0e6863d0c9a) (w 0x8d46be88e8846b 0x2fc0e6863d0dfe 0x2fa0e6c9c7017f 0xd9c68640bf9976)) (q (w 0x109c23142358b2a 0xc6e1b38cc68593 0x119c234851b0729 0x240c0da8a92871f) (w 0x1d7c4b787970fee 0x182432b845d0eb6 0x1714318866b0cb2 0x1f443c28d2906fe))) (q (q (w 0xcbc0ea86d487c3 0x10ce2cb854e884b 0x2a416d8159027d 0x5b633f80a982da) (w 0x12661da83bb0831 0x60e26d81830a6e 0x19fa28fc2b31211 0x3c1ca415982b2)) (q (w 0xb6c054813f08ca 0x65420c40a98cfe 0x136c1dd8537027f 0x564420456b876a) (w 0x2ba0acc4db0cbe 0xeec054864102da 0x21040c184db0cbe 0xadc47340a982b2)))) (q (q (q (w 0x209420c819902b3 0x14dc1da83bb0152 0xeec09f802309b6 0x4fe26d8537076a) (w 0x5b647281a311cd 0x2344258830d0111 0x197c0d184291846 0xb2c411441989b6)) (q (w 0x5b432f867f0832 0x60c2b584990332 0x4fc05484db0a6e 0x16c616388228833) (w 0x308c55980a50961 0x106413f85b10852 0x197c2b58499031e 0x29609f84db0a6e))) (q (q (w 0x308c25882db0111 0x22626d865f0852 0x29ac3f486b108c1 0xdfc0b386db0dba) (w 0x4ac198850f020a 0x186431e84b1123e 0x219448c89251aa6 0x2a4052867f0112)) (q (w 0x4fc0c184db0cbe 0x6ac0d686268113 0x233c01188d0814b 0x4fe02f88008153) (w 0x59e0d180230ef1 0x2e520c1c96f1945 0xd9c65142db8862 0x1186011888c8833))))))) (q (q (q (q (q (q (w 0x8c47e44999122 0xabc3da44b1999e 0x4c1ca44db8ed2 0xacc3da43f387e6) (w 0x22628980888ad7 0x65c2d8c2bf0f45 0x18b431788ce8c4f 0x197e30a8c528cb3)) (q (w 0x119423484a70a39 0x14142f2868a894f 0x1b562c58c988d53 0x299236dc4810881) (w 0x7a43f246dd891e 0xe4c2ef8b390fc6 0x7a62e286310a76 0x1c4634c84e3088d))) (q (q (w 0x1c6e0e58bf31629 0x210630d862508c5 0x22fe1ad835d08c5 0x6247ec4871ad5) (w 0x130c2658779197e 0x22c47349098966 0x1e842e9499f82da 0x27bc14b45d38dee)) (q (w 0x1e8613f82e505f2 0x1cfa4dfc5a91975 0xfac22d88cd0846 0x2a0c3b785cb12ea) (w 0x278e20786550c16 0xf82507c41114ed 0x29fa1f0c5850a76 0x1bc4b94a3d8056)))) (q (q (q (w 0x8c0d1891a92e7 0x27cc3c485ac9487 0x15e252cc1fd0402 0x2a2531c1a9035a) (w 0x1262532c8d10346 0x2fd224cc9c7128e 0x21f2533c1ad0352 0x69c314862f1556)) (q (w 0x83c67c462f8426 0x29ae10c81a70356 0x29ac53bc2ad0f69 0x2c00a877d0cca) (w 0x1ab45d64a798022 0x135429688990ee2 0x1204262840f0836 0x160c00c8895014a))) (q (q (w 0x19cc33a86770166 0xa5414c81a1128e 0x2c0d580151406 0x19ce31f81a70022) (w 0x84c0d4841716cd 0x22b43398a76882f 0x2c00a877d14f2 0x8c2c146738022)) (q (w 0x440d5829914d6 0x19ce3398891034e 0x1ed4356c2ad0ef9 0x2c00888a90ce6) (w 0x11dc58e4673802a 0x205a535c37f081e 0x4436346738ce6 0xdda53bc1ad0352))))) (q (q (q (q (w 0xae43be4a798d32 0x29fe00a80110016 0x2a3e0d381ab0c25 0xe8a339ca7f0ce5) (w 0xdda1f2c3e506fa 0x10b41e14a7f815a 0x75c1c1856c8787 0x19cc0be881683af)) (q (w 0xacc4894a9390b2 0x2b6e17f80189557 0x22b40c481650031 0x4400580150046) (w 0x620b2c8170ce6 0x65c0c488951af6 0x205c3398d7d115a 0x2be600a80110016))) (q (q (w 0x2be2590c40f1549 0x2a4c0b287810c7e 0x59600880150016 0x12cc3c080cb1415) (w 0x35ec59085bd1072 0x1a543488895115a 0x2c3bc88170ce6 0x117a57cc0150022)) (q (w 0x143c1bf876d1b52 0x194444885ab020a 0x5940968af91406 0x2a4c008800b002a) (w 0x4400a800b1556 0x1f9c229839282cb 0x35243c987970e92 0x1e02229c53b0caa)))) (q (q (q (w 0x1db42298a939406 0x18d413883370b56 0x1a543c88499115a 0x54008800b0ce6) (w 0xeec2548c74866f 0x18fc0528d7d0cc6 0x11dc3bc8781084e 0x4400580150902)) (q (w 0x159419b88950432 0x59415988a90ce6 0xcde2c381e882cb 0x1da22c3c99b0ed9) (w 0xb945734aab857a 0x2be624384c30f16 0x163c57c81971129 0x6ac0d38613111a))) (q (q (w 0x163e40b867310fa 0x2cc21d82e50ea9 0x69c0d5829915ce 0x22b23aac62d10fa) (w 0x22422c7c1650b1e 0x344c34a8a03181e 0x2cc4568613111a 0xb940d381ab0532)) (q (w 0x2a6c2c788a915ce 0x205c339816510fa 0x176c1da866295f3 0x226431f8561014a) (w 0x1bbc3c083610836 0x275c4c484390876 0x541078b970fae 0x6b40d380110016)))))) (q (q (q (q (q (w 0x134431982190426 0x223424080b3115a 0xa643098d1315ce 0x19cc54d858f1152) (w 0x59443e81ab102e 0x59657c8895034e 0x2b9a2c7c9a70939 0x2cea4c4c2e505e6)) (q (w 0x19ca4d3c1ad034e 0x176a57cc339056e 0x2ab24d3c55d134e 0x542be838b0786) (w 0x6b40d480110016 0x15c45c88a628787 0x298e31e8213035a 0x18f43a3c7470af9))) (q (q (w 0x165420781ad0352 0x2ab43228912955b 0x1f0439f889d0b8e 0xde41bf837b0f4e) (w 0x23344b786050846 0x54239845b08be 0x228c44380110016 0x73423048cd8b2a)) (q (w 0x2fc36388a888c3 0x44005801502ce 0x1b1e22881ad0352 0x22a44b787a71559) (w 0x22b42e2887b0a8e 0xdfc1b5889d0d8e 0x1814306877906f2 0x116c4b5845f119a)))) (q (q (q (w 0x542a1859515f6 0x1e0a363c0110016 0x2c00a841714d6 0x21ee36388990022) (w 0x6b40d3820f134d 0x23342d38aaa919b 0x199431487bb113a 0x54005887b1226)) (q (w 0x1b1e36388990022 0x244c36381671159 0x44005801510f6 0xfa420b84608d8f) (w 0x2c00a81671152 0x184c26d43e98022 0x4400581a70356 0x8d449e4461802a))) (q (q (w 0x118444684db8986 0x5420b8a770eda 0x114420780110016 0x22741f488ad102e) (w 0x220436380fd02ca 0x31042b5446195f2 0x1ddc29184cb1072 0x118448989650f92)) (q (w 0x59444e83e9115a 0x5436380fd102e 0x103c008800b0356 0x15aa1f4caf91102) (w 0x1ddc29184b307ba 0x103c31786450f92 0x1de42ce8af91102 0x5400583e90f02))))) (q (q (q (q (w 0x5400585b10022 0x29a42b044618022 0x1b1e2ea862f86f2 0x227432083c314ce) (w 0xc5c60b85df0bba 0x130c26288ad1072 0x1ddc3d585230966 0x1f243e3898b1586)) (q (w 0x69c230815d0f7e 0x2be4440840f035a 0x5400583e90f02 0x2222230c59d0022) (w 0x2c230876d0c56 0x592230c011002a 0x1e0c3b48c1300c6 0x15fc2d285ab06c2))) (q (q (w 0x171444c88cd0ac2 0x25ec5388b230b86 0x132c29187710ee6 0x36e457388ad05ca) (w 0x2c00a887d1536 0x103c0d681a70022 0x11844548af91102 0x21ee42d88788f77)) (q (w 0x22723ddc2b10f75 0x22724d3c165179a 0x29a62bf858b14c6 0x118445487bb134d) (w 0x136e20784da8f77 0x127a535cd170a45 0x347218bc691062e 0x29433183b50946)))) (q (q (q (w 0x136c3bc84270947 0x1eec3b68d7d115a 0x1e0423088a90c7e 0x44005801507d2) (w 0xfa657c88810432 0x1e04213863f0945 0x4400580150a02 0x98a230c3e90432)) (q (w 0x5dc41c46fb8df6 0x141c4ad88590996 0x2c00a876d0b8a 0x25943e0897b0022) (w 0x2c00a84611226 0xfa457c88810022 0xaec0b24461915a 0xeec33147bb8ed2))) (q (q (w 0x86431f8c75014a 0xafc4894839884e 0x1e0c0b2883910b3 0x20e6008800b002a) (w 0x17c42ed862f0af9 0x1f241dd83b51586 0x244c05289650cc6 0x109c41c84170c82)) (q (w 0x23342bf85010f02 0x5410788ad08c2 0x6a40d380110016 0x103c10c8213035a) (w 0x3322109c3e909f2 0xacc54d44618656 0x18be1098af91102 0x1e043178d9d1151))))))))) (q (q (q (q (q (q (q (q (w 0x2c00a82130a02 0xfa457c88810022 0x1e046ce88808427 0x18be00880150016) (w 0x2bd42ee87611139 0x195439989991a96 0x22b426182350b8a 0x14043c0863f0c5e)) (q (w 0x2be420781ad0352 0x1db431b859507d2 0x2234008800b002a 0x745ae462f8426) (w 0x32543778421129e 0x318c4b788a3110e 0xf8c31b87c11396 0xeb457a803907d2))) (q (q (w 0x244c58187c91586 0x1db41b385950c5e 0x2234008800b002a 0x592331c40f0426) (w 0x1cb41c48761857e 0xe433184c10e7e 0x318c57a83e3075a 0x1f043e489cb1586)) (q (w 0x18bc489808b1606 0x1db42ca863706ce 0x221c008800b002a 0x22341f4840f1146) (w 0x1eac0fb43e38426 0x18fc031887a8c5f 0xf0a331c9a70d22 0x2274320857d0d8e)))) (q (q (q (w 0x1eac0fb85dd0bbe 0x5743e487c71586 0x141433189130b3a 0x130c45680230f02) (w 0x2c00a84950982 0x6b40d481a70022 0x2be4440840f110e 0x150c109888d07d2)) (q (w 0x18b42078a1b07c6 0x6a6109888d0b3a 0x25b21e1c32f05d1 0x244a24ac3630b96) (w 0x4400580150352 0x18c2d588788353 0x198e33189a7119a 0x5942d580630ed1))) (q (q (w 0x105c0118783119a 0x540d486631122 0x2be444080110016 0x18e1f18213111a) (w 0x23343c185ab0f75 0x440058015082e 0x6a415389128353 0x4400580150046)) (q (w 0x6a61f18213111a 0x69c26187cd12b5 0x1f044bd83e3035a 0x1f2456183ad06c2) (w 0x18c109888d02ba 0x5400589130b3a 0x2a6a20bc40f0022 0x299c3c181650562))))) (q (q (q (q (w 0x22b427e81f70bba 0xd8c1bc83e7082e 0x2b0c3d583ad0756 0x16740ae87c90f8e) (w 0x220420788871226 0x84c44683e915f2 0x1e0403183e30a86 0x4400a800b0352)) (q (w 0x7de15d87688353 0x69c2af83e78b56 0x6a41f189a7035a 0x6b600880150016) (w 0xc5c39986d70031 0x22341b083751826 0x22044d380630426 0xf8c0d48a6915f2))) (q (q (w 0x6b400880150016 0x18c1f388cc80c7 0x541f181a9134e 0x128a031c0110016) (w 0x18fc21389a71afa 0x19cc45487790f02 0x1234245848108ee 0x44005801500c6)) (q (w 0x1d843c140638432 0x6b654d88808353 0x3452109c2cb058e 0xb343b442c7896e) (w 0x18c23588948597 0x59423f8a92859b 0x5432885a90f06 0x2a6218bc0110016)))) (q (q (q (w 0x1fdc3358c45044a 0x25bc4bd87e71a52 0x1e4c3cb86a10a12 0x59429d80fd1b32) (w 0xdfc6a485df0caa 0x280c31e88910f06 0x4400580150c9a 0x17142ca88a3110e)) (q (w 0x225424c88ad0c62 0x225434a831700c6 0x1db4166887900c6 0xb36008800b002a) (w 0x225218bcc071975 0x32ea1bac0630932 0xdd41f1c8cd0b56 0xb361668063112a))) (q (q (w 0x18c44a89bf14c5 0xa64073831e86eb 0x69c0d5820f15ce 0x9fc166887d0432) (w 0x1f5c3868418841f 0x22344c486550102 0x1604166877d041e 0x2c00a83750f06)) (q (w 0x22b431885c50022 0x5416686ac841f 0x83c3da80110016 0x83e008800b002a) (w 0x225410783e31131 0x18c44a849900c6 0x18c109891280c7 0x5400883390ce6)))))) (q (q (q (q (q (w 0x6b613f81ad0016 0xee2bf88cd0075 0xec24387cf0ea9 0x1344031891304fe) (w 0x540088019111a 0x83e0d688ad0016 0x226446685a70595 0x19143e0897b0102)) (q (w 0x1e2c25983dd0f46 0xec17288ad0c52 0x2c0318913035a 0x2943298011002a) (w 0x29610784270c82 0x29430984910f45 0x244c10781a70356 0x4400a800b00c6))) (q (q (w 0x2c03189130352 0x16c2052c011002a 0x2c0318913151e 0x22c3bc8011002a) (w 0x18c48981ad0076 0xee00880150016 0xec3c080a51a0d 0xee00880150016)) (q (w 0x54005806310b1 0x36468740a58022 0x6a60d388170ce6 0x6a20d5c4e71961) (w 0x244c2b5803b014a 0x4400a800b00c6 0x5631f84628017 0x244a01dc111146d)))) (q (q (q (w 0x1e0a031c63f0572 0x19b2052cc450c82 0x120426d41a98976 0x83e1cb8546835b) (w 0x18c4520853b1b2a 0x15fc2d5876d0b8a 0x16a42b942138caa 0x1a2c66085dd0f06)) (q (w 0x866005835b06be 0x1e0a165c4cd0929 0x25bc3ca857b0426 0x1dfc3f187e50c9e) (w 0x1f8465d8d530432 0x11a4088851d0572 0xadc5c5835d06b6 0x2c1df83b90766))) (q (q (w 0x118a10cc06309f2 0x2c1ae835b00c6 0x2802031c3270432 0xb5411182199662) (w 0x2d542fc82430c0e 0x16742ef886f137a 0x2642166c98b1472 0xb3216ac4510662)) (q (w 0x12d43df87c70f56 0x111c3bc815d0982 0xd641a787670966 0x103c2c4800b06ba) (w 0x1dbc14f886e859b 0x103c24582cd0a46 0x218c01d8b590b12 0x190448987830662))))) (q (q (q (q (w 0xd741ad84690c7e 0x2c1d983bf0772 0xb5423284f905aa 0x98a166c00b06b6) (w 0x18fc42c426380be 0xe2216ac2cd0f46 0x9442f843758e52 0x7da128c5790ae6)) (q (w 0xd6c12888590b52 0xb343d182d506be 0x1f821c4c00b0772 0xb343d182bf0c9a) (w 0xefc1d983b905aa 0x84c0fb43e38016 0x1f8c3f2896f0f2a 0x118c32784f916aa))) (q (q (w 0x1e8c005835d06b6 0xe243c182d5059a 0x18dc6a642138caa 0x1dfa16ac40f0b16) (w 0x18c63b86910426 0x2c1df83b30772 0xb343d1885907c6 0xe262c68a6c8427)) (q (w 0xee40318b6b18ed 0xf8e00583b3077e 0xfa64b38d7d0efd 0x193c4cd83e7135d) (w 0x195415887b51212 0x1f8c4bd8d7d0efe 0x11a44c887a307d2 0x11441ae835b06b2)))) (q (q (q (w 0x18fc109806318ee 0xecc1dc83e316b2 0x14740b1800b077e 0x2c1df83b907c6) (w 0xf8e005863f117e 0x18fc1f184f9117d 0x190445f43e38016 0x259c62284f90f06)) (q (w 0x2c33687d11316 0x244c31486550426 0x111c3bc43e787c6 0x641f384b309a2) (w 0xb9418983110efe 0x18c63b835d06b2 0x2c1d983bf0772 0xf9e2438bd08033))) (q (q (w 0x15fc2c98a7d135d 0x210462085b087d3 0x35dc1f483e709f2 0x12cc223877909a2) (w 0xd741ad835906be 0xefc1dc806318ee 0x244c109800b0766 0x161a1f3c77f07c6)) (q (w 0x32ec4bd8d27038a 0x19043c18c450fc6 0x2c1ae835b08c6 0x1dfc32a80190426) (w 0x71465d441787ce 0x266c2e189af0ac2 0x259c3f1897b0cd2 0xd7c1f3841709f2))))))) (q (q (q (q (q (q (w 0xecc1dc8359077e 0x18a432a82130016 0xf9e1f189130efe 0x120c5c58bf70ef1) (w 0x262c0524417891e 0x191427c87bf08c6 0xf9c5ac841717a2 0x18a4109835d06b6)) (q (w 0xf8c48983e90efe 0xefc1ac83b90766 0x31da052c35f0016 0xefc1dc80630c4e) (w 0xf8c489800b0766 0x1db413e8d8287cf 0x1da45fb88210ef2 0xafc15e896f1716))) (q (q (w 0x15cc2bf86450f82 0x1e0c2ee85e70c82 0x1a2c30086070cba 0xd3c1af86891982) (w 0x1aa41ac841706b6 0xf8c489821318a2 0xecc1dc83e716b2 0x1eda109c00b077e)) (q (w 0x185430d84f5147e 0x22fc5fb81890bc6 0xafc15e8b8b0ed2 0x31dc1ac821309f2) (w 0x641f1891300c6 0xecc1dc83e7014a 0x160a031c00b077e 0x16245c586450c5a)))) (q (q (q (w 0x19046218783057e 0xf9c5ac84170032 0xee41d983e31226 0x28cc00583bf06b2) (w 0x1e0a00cc0630fca 0xd7c2bf858904a2 0x29600583b906b6 0x18b43bc8bf70b61)) (q (w 0x105c00c80a50c8a 0xf8c48983e716b2 0xefc1ac83b90766 0x18c3f28a330016) (w 0x661f189130ad6 0x277a031c4c30a45 0x29620784c3046a 0x139c2234213891a))) (q (q (w 0x26bc410876887cf 0x162c2ca85a10f06 0xecc1dc8359077e 0x16a412843e98016) (w 0xd7c24ac63d082f 0x126600583b906b6 0x26bc251c5ab14f9 0x1f4422384b31336)) (q (w 0x1dfc32a85df012a 0x12643c1837f06be 0x2fa43d180fd08fe 0x9fc3b3801f0ef2) (w 0x333c1ac835d07d2 0xefc1d983b90032 0x16f45ac40958016 0x12643c18095138e))))) (q (q (q (q (w 0x1de45f487a308fe 0xfa413f8767003e 0x64667835906ba 0x2c1df83b30772) (w 0x12662358768812b 0x2fa43d1809503ed 0x7de005835906ba 0x170c2e28d85135d)) (q (w 0xef631983bc896b 0xef4261846b16b1 0x78c2d2876d083a 0x1da41ad835f0c7a) (w 0x12c43bf84b5012a 0x7dc3bc847106b2 0xecc1dc8019199e 0x2d62260c00b077e))) (q (q (w 0x288421b84c30932 0x130430385470f1a 0x78c2d2876d06ce 0xd641af863d096a) (w 0x107404a83e906b6 0x1dfc3198ccf08e2 0xecc1df80190962 0x7dc3bc800b0772)) (q (w 0x2d640c58d7687d3 0x12c43bf84c309a2 0x2543b482bb1716 0xecc00c81f70ef2) (w 0x126600583bf0772 0x40405387370751 0x1424238841d020e 0x12640d286bd0a1a)))) (q (q (q (w 0xfa43c1837f03a6 0x12c4238877f0c66 0x2543b481f70ef2 0x64667834f0ece) (w 0x2c1df83b30772 0x2e2c0bf8862812b 0x6466780fd020a 0xefc1d983b916b2)) (q (w 0x162c39d41018016 0xee400c8ccf083a 0x40400583bf0766 0x103c11a86cc8203) (w 0x153c146887e83ef 0x272c4b7897b139a 0x2e2a11ac3670c76 0x1da2146c0c1032e))) (q (q (w 0x333c3b382c10a9a 0xefc1d983b90032 0x2732160c5950016 0x2d643c6828d1442) (w 0xd9c2ca81b10bee 0xea620b8768851b 0xd7c1608c77051a 0x107404a87b506b6)) (q (w 0x1e0c25a863d08e2 0x333c011877f0202 0xd641dc83b30032 0x29f2146c00b077e) (w 0x1e0c14689af0b4a 0x8c1ac835f0202 0xecc1dc8019199e 0x1ab2080c00b077e)))))) (q (q (q (q (q (w 0x35dc1628b8b0312 0x28743ad89cb184e 0x16942d587830ed2 0x10741ac835f14fa) (w 0x1dfc23880950f6a 0xee400c8ccf0046 0x40400583bf0766 0x2d640c88d76851b)) (q (w 0xb0463b81b10e06 0x8c3bf828d0eda 0x64667841d08e2 0x2c1df83b30772) (w 0x18f41d480950f6a 0x8d43ad8a1d0f06 0xa343b685950b8a 0x1074238877f0202))) (q (q (w 0x333c1ad835f0046 0xefc1d983b90032 0x40604a87b50016 0x19aa0d8c4950f05) (w 0x25ec3a487f70502 0x19546a4879312de 0x8d629d85c50c6a 0xee400c8ccf0f06)) (q (w 0x1db404a87b5077e 0xd641d986650946 0xd6c24a835f0016 0xa061af800b0772) (w 0x16f4146c56f16b1 0xa043bf857b0f06 0x64667835d06b2 0x2c1df83b30772)))) (q (q (q (w 0x1db2140c1010ef2 0x1dfc2518783046a 0x11dc5ac856f0af6 0xd741ac835f0502) (w 0xecc1dc8019199e 0x2543da800b077e 0x2b6a11ac1010ef2 0x2d6422b83e107ce)) (q (w 0x35246ad81a51472 0xd641a785df08a6 0xee400c8ccf06ba 0x1ed400583bf0766) (w 0x18440808779012a 0x1dfc11a85950c0a 0xd641d984a30eda 0xd7c0d8835f0016))) (q (q (w 0x6c600583b906b6 0x333c2bd8ac70f05 0xefc1d983b90032 0xefc0d8828d0016) (w 0xd741d983b906b2 0x6c608087790016 0x12cc22342359976 0x1dfc32a84b51506)) (q (w 0x16943b680bf0c72 0x14043c1863d04a2 0xd6c1ac835f0b7a 0x1de404a87b506ba) (w 0x333c23b81b10202 0x8d45ac840f0032 0x2c1df83b30772 0x4062ef87d4812b))))) (q (q (q (q (w 0x28020d8c09510b1 0x12fc17783010dce 0x6c43d1423589a6 0x259455087c88363) (w 0x333c23e81670efe 0xefc1d983b90032 0x94604a89130016 0x132c6bb80cb0899)) (q (w 0xd741ac82510966 0x1dfc2ce808b0ef2 0xee400c8ccf02ce 0x244c00583bf0766) (w 0x111a065c1b1012a 0x1674045877906ba 0x6466780951226 0xd641df83b30772))) (q (q (w 0x2b6c33642518016 0x1ed412884b309ce 0xd640658b5917d2 0x22c3bc862906ba) (w 0x25943e0897b0b3a 0x333c23e81670efe 0xefc1d983b90032 0x6c404a89130016)) (q (w 0x244c0b3877f0caa 0xecc00c8ccf012a 0x6600583bf0772 0x24204ac5150121) (w 0x182422e40cb8a26 0x10dc54586d482cf 0xe020d8c41d08e2 0x94630486070c02)))) (q (q (q (w 0x256c5de82350101 0x1f044bd85c50caa 0x1f1c3d587bf1316 0xa061288668846b) (w 0xa3606680dd0f01 0x1e02160c4d1111d 0x257a1a7c06b00de 0x25ec591435f8706)) (q (w 0x2b4378844a8703 0x10da1d9c29d0753 0x18dc4e5896f16fe 0xf8653f8be8877f) (w 0xc0425f84d31401 0xcc08543e785de 0x13fc2008b1c8217 0xcc017844a87d3))) (q (q (w 0xfec232402f884e 0x331429143f987f2 0x1ffc0f143fb8746 0x19041c58b7283c7) (w 0x113631486c0882f 0x252a229c3131325 0x27f43ca83d11a92 0xa1c15687e511be)) (q (w 0x15ec65d42879976 0x271c143895308af 0x14d443a8a0b126a 0xab44fe864d02fe) (w 0x2fa2143c431138e 0x186430d80ad11f2 0x27f446f83d1050e 0x32ec21889c7055a)))))))) (q (q (q (q (q (q (w 0xa1c0cb88f4850f 0xeec27b4287938e 0x2f3446b43bb8762 0x16542c588d507a3) (w 0x132c4f7844888bb 0x36ca24ac4310966 0xe043d3449986e2 0x280c14380a88703)) (q (w 0x2b0417b44a391be 0x31143f387ab0bbe 0x232434788df064e 0xf442c583170d2a) (w 0xbde13082f6862f 0x315207cc0f91125 0x16043c888c90676 0xd42258c31711aa))) (q (q (w 0x1bc17b8201035e 0x2ffc0e884b1115e 0x238c2e285810676 0x232418b88d50c62) (w 0xbde4dd88d70f22 0x18fc05484e51565 0x237c34786490c32 0x2fc05442f785ee)) (q (w 0x1a3c25144b191a2 0xe0433044b591be 0x6540c587f9120a 0x94612883bc8703) (w 0x19544b4898d1335 0x311226dc4f90983 0xc9c20c84f596b6 0x234431f82c9119e)))) (q (q (q (w 0xcec5208d4906f2 0x18c42bf81971192 0x12d418b88d50b8a 0x22bc17b85a911ae) (w 0xe1c6ca456b88d6 0x235c32a856b09f2 0x171423588af0b52 0xbdc2bf831711aa)) (q (w 0x24146aa42f7896a 0x1484512865502b6 0xe1e27c831711aa 0x17e22b5c5e50e89) (w 0x62c1c3456f8806 0x19942514387896a 0x19442bf85fe8947 0x134459187d90f56))) (q (q (w 0x128c46f85c5120a 0xffc3fc883d04c2 0x14dc46481950316 0xe1c18b88d5032e) (w 0xe0451243ff919e 0xc5c46a85c50a42 0x237c1ff84b30703 0xe0414343ff8946)) (q (w 0xf54223438187fe 0x18641c084b30a6e 0xbdc18b83ff0c9a 0x4343da4381870e) (w 0xcec52043d58226 0x242c1bc88d707ff 0x128e43e83d508ca 0x25ec040818b1209))))) (q (q (q (q (w 0x19541948c3d0fc6 0x1a3c46f84a311a2 0xe1c1c086951192 0x173c18b88d505ee) (w 0x12c3d5874685ef 0x17143da875f009a 0x106c310842b08b6 0x339c207847711be)) (q (w 0x23544dd857f039a 0x140c2bd863d01e2 0x25c42e83d511a2 0x78a026c2f711a6) (w 0x365c2d2853f05da 0x15ec31e83d5009a 0x11dc28089e2809b 0x237c0f1c631012f))) (q (q (w 0x232c59e88d1039a 0x6c2bd80f111b2 0x26ec2d288d5009a 0xbb625982f711a6) (w 0x26643d386071a21 0xc5e2e286310bf2 0x3c4026801b03c5 0x73446f88cb11b2)) (q (w 0x234c259857b11a2 0x26ec2d288d505ee 0x237c28384c0839b 0x23541c58cf109ba) (w 0xad446441e38966 0x130446f8d7d0703 0x21740f1846309f2 0xbb422181cd0222)))) (q (q (q (w 0x15ec457863d0966 0x234c4dd85a511aa 0x61c41e41cd85ee 0x236446580970996) (w 0x1cd43fc86310036 0xd8446f84770b8a 0x282c22784b111a2 0x26ec2d288d5039a)) (q (w 0x234c2bd88af009a 0x2322026c0f105ee 0xc9c3c3409782fa 0x78e088885c839b) (w 0x11dc2bd85bd11ad 0x11dc2de83d085db 0x114405482ed017e 0x78c29e438791be))) (q (q (w 0xf520f1c4f90a0e 0xde425984691566 0x1e543bb8a410a52 0x78c66087e50fd2) (w 0x206c32785ab11aa 0x23242078427056e 0xe1c468863f1afa 0x35f4464832711be)) (q (w 0xe1c468863f11be 0xadc0ba881a87a3 0xc9c3fe850710ba 0xf4452e840f0bbe) (w 0x28041b184368887 0x261c66486010c12 0x1dc43b789cb1316 0x3604296825b04ae)))))) (q (q (w 0x1ff42828c610b16 0x20f2251c40f0bbe 0x232c25184c50886 0xf4452e88cf11b2) (w 0x367446443d1864e 0xe1c46888df07a2 0xf442bd88d687a3 0x45c08a88be87a3)) (q (w 0x1c07544439216 0x12d63718cf68963 0x1a441c38a0311a1 0xf44457838111be) (w 0x234c4a388de870f 0x271c05443d1870e 0xe1c46988df07a2 0x153))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31058203380799044036959832094193432394881371906054),(1,846776246755074181),(2,1823994134176776196),(5,163),(6,119860593524869),(9,119860593524871),(10,1121518367436062918),(11,119860593524883),(12,9798992004),(15,6235476935654773530676),(17,16979255381),(23,118211795525765),(29,1013428126947205273),(30,9335047910074916995096),(35,8265100717857529208985),(38,616563962889325829190572998708),(43,1376296),(46,99135754586083818496925701),(49,106390084249006641569767504),(54,67),(60,12101532535097787621393),(62,4422080338314117699579800034803847),(63,389300641935207681905832873525591345864708),(64,1711436586065633340),(66,59847953106111429574983815),(68,1153060607929049303),(69,66527433515093),(70,15200639593673986449444),(72,1108007568553951367),(74,9076811512392852299911),(75,810735354369278004),(77,8560320698774942154901),(78,77679719387175579315527765),(79,563001636642545749),(80,74960521948436180914380885),(82,563005485268795477),(83,32039855016569794759639046),(84,136901278269492),(85,1657381842846081063),(86,117112082899092),(87,1108007568822427798),(88,968373436022988947),(90,9113736533434378395812),(91,15089819494548301324294),(93,126455716831366),(95,1139536064345866327),(99,8560325171035266678918),(100,9445854487954815623337),(101,9076811514592211124359),(107,33249297399070480698834992),(121,1787965337627713540),(122,15089828501747556081668),(124,4501501006575768682537),(125,14020088509751603191861),(128,1612345848116297815),(132,1040433780048076967),(133,120960574595205),(135,2251609936497299083896645445173292),(140,9335083949870810767524),(143,287233524395634517416398233620),(144,990910129816969369),(150,1376309),(153,1157562001754161177),(154,1842030526073356337),(155,31435871735624144043294728),(156,12544222866020157857817),(157,1031423831812808851),(158,1031427680908943508),(159,954842291477094409),(160,8560081976655523029127),(162,304565289076457720656460890156),(163,1121518367436087431),(165,2353017033360305989219557738840072),(168,136352327729177),(171,77380587629359780612186260),(172,117660629778457),(173,210015110283329),(174,206716307046485),(175,1035934027435786336),(178,10939588632),(179,12618126937555850543126),(181,945894393487067510901983453235),(182,9335016377178527531072),(183,999917328669024391),(185,999917328669073543),(188,13577299093589848334373),(193,126034796825896133352792132),(206,197370525311070),(207,1108003717846843487),(208,1139510222534189209),(209,139102516093015),(210,56631157784663),(212,114852565098911131306205244),(213,1013428127954018461),(214,563005485268844629),(216,35062649212482430412914756),(217,107598235323386772274356229),(219,197369250168894),(221,10773132750418941878276),(222,10773348923201055662084),(224,76473081517817778801025186),(230,463926293265129510),(231,1026919682631049348),(235,1612349146718330887),(236,869281599769542686),(241,616559127186047370670249861172),(242,837766848812695697),(244,4612154449420262031401),(245,7261914757906635714977640892145701),(250,210013029818447),(251,4612140935321972547654),(259,963878632757076101),(260,8265145769249046364316),(261,68916630846258663591714948),(263,881448370804924729788667142215),(264,12819210398),(265,563005485268770841),(266,12886466718),(267,7896075742398544756870),(268,59485103001838242485635442527357485100),(269,1035953265332461655),(270,102266259734690),(277,269902967459890680502558244892),(278,1153060604975915181),(280,12101532535097921773576),(281,9445854479156642119833),(282,933444573017629189015245176861),(283,138554371514557),(287,520010609654028389676100865023984955326495),(290,250093207855174735694440054864),(291,522478036491845691),(293,136349643374645),(294,9334867748498441519252),(295,68725987008597),(296,309517654655852345189890433106),(305,752686888506613150203798298633),(309,1117015860943986775),(313,1376377),(315,1657381842846064677),(318,32946955232168386186657838),(320,7707625169460289840142740357840981),(321,1376281),(322,33249445004549917437001808),(323,1121520016568819836),(324,37783211944479810531270676),(325,9335169515514951745656),(326,7896021699202881994838),(328,9445872506202488479932),(337,206716307021912),(339,8120885333),(340,1022571721747150195846537592895),(352,6678284371163511169053),(353,1008911876090142745),(355,14020088509751603503195),(356,1108007568553976006),(357,114860497212373625094185037),(358,7932789082711437377599),(362,4612149944720854581333),(363,1612356293543911494),(364,126035017979635242799349786),(365,136345415229465),(366,74357461301979076927676551),(367,14130701413602044952646),(368,1612345848116297775),(372,37782953658532082238308398),(374,9187289289555526213684),(378,8560320691076750287017),(379,1121520014354227252),(385,262462633392378466706752110620),(386,1585320401255989277),(389,6678505071188846551193),(395,37782990615083270569328708),(396,67798376576656422741453566071196467266),(397,13134604256868827963477),(400,196275644375143),(401,210014103412795),(409,563005484597239837),(410,563006585048645680),(411,563006585048907817),(413,1616860992615784513),(416,4501469478079372656720),(423,7895967656007152246870),(424,35062907538965853551067172),(427,1116998820997038096),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,262474421304676029165612883972),(439,1657381842846343216),(442,14352026303792258015238),(443,125358017388676),(448,105565196288041),(452,227056064118825),(454,74357129229057803783684231),(455,74357424376962979915284614),(457,210015110357086),(458,126457663250566),(466,9335178527112722612397),(468,1049455825259896980),(471,15053020595190753755202),(473,8597142120530619834516),(475,1035934027435786270),(476,932334193106534532),(477,1135030266232430748),(478,309521886043794948981678317650),(479,1032473428561973812063675908132),(480,36876037950912123319763014),(481,37782953658532082238349370),(485,484581366410975945541715262899996965847076),(486,708130115659372115451963482134),(489,1052281677784264068520481103889),(490,7932910683750807928884),(494,990910129817165977),(496,68916630976864701046227076),(497,1121514514514231428),(498,886464203882927368395280736324),(499,309517049787010571166800003101),(500,3579064714900919599126),(501,227055057428559),(503,9297920205609078169724),(504,129661352860747545828704270),(505,1035947775090065607),(508,131406069620886),(509,58492684977245851603975299230314659908),(511,563006585048711233),(514,15053020599039849799746),(517,1139540462862303411),(518,13577299093589848596497),(523,1040455223410835663),(524,107598678076773038438522965),(530,4501501007125659033647),(537,107598678076771386821779492),(540,12544200349672429617172),(544,287231408959931151598462992404),(545,74357461301979073706451076),(550,37783396443450692887355409),(553,1067465274826399925),(555,16711999713),(556,1540282755513507907),(558,136901278113844),(560,25636487227),(562,122060220711062),(565,1843241),(569,59157582658987022389334542265480298500),(586,64383048216109430539526196),(587,1589900967972503632),(588,1031448024021835924),(590,210015110414430),(591,1153060606586691772),(593,2150190462955015576202858782531646),(595,74357203016031898994720918),(598,1108003719927357575),(599,138003609215111),(600,6641530511650192507015),(602,10810269462086988431426),(608,563005485067501599),(618,3726679200437400911901),(619,12080971928),(621,1004371443159105567),(624,9335047910077265846336),(633,83569326497816),(634,196271215009854),(655,12080840825),(658,2352999702804366491168061698736148),(664,1139548159779528892),(670,1121518367436087446),(672,1032478869281591418403330236437),(677,107598714970261185723138084),(678,6235476935654773530689),(680,2535588431865492539137347958571030),(682,9445872513349582291125),(685,126454038577217),(693,2535576055185145854442073225543724),(695,1657385143260479567),(696,1121527164670107874),(698,1855543526596026385),(699,71637304308265030409142420),(701,16711999657),(705,815235655193903188),(711,37783396497501036315656280),(712,74357498236005668105822343),(730,1139509671972618264),(731,1657391190708682832),(733,9445872497405590012092),(734,56631359111255),(735,117107921231941),(736,115465033909141841289822287),(745,307042076882518952194490089516),(747,125357211713636),(748,130307430383788),(749,138554371571884),(753,9335165016312028504233),(759,16040902862),(763,107598382910851808959569961),(773,193520556802135),(791,70617752567242752958995143066976354370),(803,6678284371163511267413),(812,116560313131125),(815,138003139313814),(823,12544240884268098887705),(824,12101532535097787752465),(825,12886237208),(838,126456722956352),(843,136354743648361),(844,1031444175731146949),(847,1135044011805638848),(849,1787965337157812228),(850,287235338559212775893325447236),(851,1751958533056086060),(852,210013231112254),(853,74357424408490929508958342),(855,1112516666678870180),(856,210013029818430),(857,3547445),(858,115461603283169072443539508),(860,3318025),(861,3350793),(862,463918596079534102),(863,124826092160020613624643610),(865,1035934027435786268),(866,117112082309213),(868,17282012686477014263275389263913598984),(869,12138353931013465473032),(871,3547417),(872,59157542118928731860879054290394054676),(873,35062649212482430412464148),(875,15385021453371428806681),(876,3547421),(877,35062427851552446051024916),(878,1117009262330716185),(879,3547423),(884,13134824938198639894629),(885,70126147164364328347664516),(886,1720431688813125663),(887,12544240887017348177940),(889,1013416031110463518),(890,1819512527466643500),(891,1842030525603495980),(893,123615026459538941398024208),(895,1376321),(896,14020088513049668231213),(898,74357424376962982599639174),(900,1121522765482082451),(901,12885336089),(902,3449189),(903,3252537),(904,69219305189672520399831245),(905,115466288269733251592683582),(906,869282149457690648),(907,14942340130748496445506),(908,105563317338165),(909,8560320691626036068485),(910,59156568563266547544185103954687098884),(914,4501469478079372689496),(915,3547457),(917,1711436584387518493),(919,15053002578593220976646),(924,108312164221061),(926,126035018123768025208995866),(927,14610298737421724516418),(928,117110136447123),(929,106109314777116),(930,2535563671855448907461402672087084),(933,15532708012996233412658),(935,114852565098911130903347229),(936,9298023808193663434908),(940,3023169),(942,3800421128089903693855),(945,99135754568064470842941457),(946,122060220457095),(949,210014909087809),(955,3514721),(958,864771401797632064),(959,1134987379439861884),(964,1031430430090764457),(965,4612231011163079114812),(967,122060220211335),(968,136904768757953),(970,3449191),(971,3481959),(973,136905708314793),(974,1116998820728602654),(975,4058752122259763609648),(976,54710461067571678857928765),(977,684627416702812184),(981,3481969),(982,1008886589873487968),(985,15237560107816880586802),(986,810728206269186100),(988,56630755065923),(990,76171514145718916993065096),(993,4464634542774020341777),(994,1032474637598514425730978979908),(1001,123155503644725),(1007,563006585048629286),(1008,1117012568181407864),(1016,84114653020176),(1017,228706539602005),(1018,4058720593764307058719),(1019,13134604257418516668452),(1022,4058720597062909034558),(1029,13577290084189959856173),(1034,1896081970556608600),(1039,1008928925903593630),(1040,1040457421158785193),(1047,1720442134777831503),(1051,136351521865753),(1053,29319919527921814285770774),(1056,122060220711091),(1057,911199133069738039840481083461),(1064,102763306875729497698246724),(1067,1693419988130267223),(1069,1153058410315161769),(1072,210014103625815),(1079,1860043827621642278),(1080,1657385142991847469),(1083,1157533419083047045),(1087,940942028867007175288410374204),(1089,12987070831177568550997),(1090,262472003526792244406432153644),(1092,66528238903390),(1093,869293694397087772),(1099,125358621237395),(1101,35062427820024499074736153),(1103,8265100695865148883040),(1104,4612122919272450531357),(1106,125358553636981),(1107,35062427860559644097486873),(1109,1855543526864781392),(1113,1026943868463816800),(1114,11275280489),(1120,386578382959305066761281567924922548912145),(1121,13577290084189959888913),(1133,13208422760010325221414),(1137,126455917699124),(1144,113945870734200160700399693),(1147,1135024768069632089),(1150,99136381788895322325958664),(1152,563016479713959967),(1153,1612349146651205719),(1157,8523395679379461947524),(1158,12618009843965539008534),(1159,125356406153333),(1161,1116972980930379896),(1163,633901773896644841369205645522),(1169,13577272056596035665965),(1176,115465624137407002751582270),(1182,15348127970173423124560),(1187,139104932864215),(1195,14020088509751603241019),(1197,1711436585998581852),(1199,32039670540121858879045636),(1200,1657391190574424112),(1201,1008923978503233625),(1202,206716575621208),(1203,210015110283326),(1204,210015110283295),(1205,12617996333166656921622),(1207,3416421),(1208,3023205),(1209,8264902537481343279200),(1210,3383639),(1211,1711436586065240109),(1212,210015110307871),(1213,3416445),(1214,1715924790651093072),(1215,14020088513050674995245),(1216,309521886338974382107604516952),(1217,37783433323428041827483725),(1218,1071984270166614182),(1219,210014909030462),(1221,3383679),(1222,3137917),(1223,1031423832416747653),(1224,689133764974657566),(1225,138554371571901),(1226,13134644787616005259300),(1227,37783211994028202860871728),(1229,1711436586065633372),(1230,54709354136824268836274264),(1231,9335016377178527694912),(1232,1157562001754161216),(1233,1134975282261262366),(1234,13208364209916567396422),(1236,990909030104211609),(1237,3800484193329906098198),(1238,1116958684728524830),(1240,106113140523038),(1241,1585320401054195729),(1242,3137889),(1243,126035128817741066922393660),(1244,103669669072943054303297556),(1245,16712007911),(1248,139100368904339),(1249,84119082500126),(1250,139102516584605),(1251,139104932864213),(1252,107598678058756989319151652),(1253,3416405),(1254,12544240882069076066324),(1255,8597047495454515265576),(1256,29319919527920164951179334),(1257,1932097572764876880),(1258,1724931989905834064),(1259,3449173),(1260,74357203016034095333597334),(1261,115465033841591145481297942),(1262,9445872513898734166197),(1263,1873550777474809936),(1264,98966247579700),(1266,210015110414398),(1267,1139534415213011077),(1268,210014908956737),(1269,106113139982364),(1270,8707894651364685676677),(1271,689132662241525788),(1272,2353026940507877405001654595010628),(1273,869296994543542434),(1274,1139548159443697773),(1275,1724939137671037008),(1276,9150274193224595308596),(1277,1720443784045273175),(1279,810732053687173172),(1280,262470492037476332793191841836),(1281,17181909207),(1282,103366240968851),(1283,117110606307475),(1284,7748722335223546645038959518269460),(1285,120960709206164),(1286,125354526933057),(1287,31435650401717406377582600),(1288,4612122919274464018463),(1289,126454038601752),(1290,2924885),(1291,9335183030162929918156),(1292,1026904286045216792),(1293,36574286156395326886051920),(1294,12618036865563303231510),(1295,3088727),(1296,3514709),(1297,9297843613625530097688),(1298,810732052009189428),(1299,954847240085209152),(1300,963854439339966528),(1301,86321931223104),(1302,1693419988130259032),(1303,123158187999285),(1304,1031448570488528965),(1305,3449209),(1306,107598678058756990325858372),(1308,3383655),(1309,139102919499972),(1310,76171071437359853291774085),(1311,846776247694762153),(1312,196819494412358),(1313,1139533859148005463),(1314,1108007568822427783),(1315,8560158544446727987336),(1316,1720563080050171935),(1317,15237433991633413062678),(1318,4464548962835691454486),(1319,1116971880478351369),(1320,1585388571379613776),(1321,14094924818162213699622),(1322,1711436585662906428),(1323,1711436585663037500),(1324,5030607092461034819025519951233160),(1325,1135023662652203097),(1326,954862083559333940),(1327,37783433390988083551780924),(1328,954846690396545048),(1330,1139528365549494324),(1333,240188780772721990180415242260),(1335,13208337187768711503919),(1336,3449161),(1337,257520848090887017343499141128),(1338,3837359667078882705416),(1340,8043739796121383903364),(1341,31435650392710207794348040),(1344,1139514621721690274),(1345,2535603292888878138225496202870864),(1346,227055057428511),(1347,309521886338924840862033125405),(1348,309521886338924839762521620540),(1349,2793801),(1350,15237506058024618049574),(1351,117110136397977),(1352,4501442454832206774334),(1354,105563317248024),(1355,368941194134894876015593128004),(1356,32039854985043497655459884),(1358,105563317149720),(1359,141304157438017),(1361,14130642861308592717904),(1362,4612122918174683955231),(1363,3514711),(1364,103366241001619),(1367,77380587539282838114705577),(1368,6641530511650326749316),(1369,120960574963845),(1370,1134986279256858705),(1371,1585320401054572573),(1372,1026926273861558336),(1373,12617996333166656921670),(1374,193520556802073),(1375,1544788004811014232),(1376,1657385142991724561),(1377,3514697),(1378,1585320401457315857),(1379,6913007703),(1380,7859128210505706209304),(1381,3121493),(1382,117658348167263),(1383,1026919676791791668),(1384,1026937825042530436),(1385,12544457057050414456900),(1386,3547447),(1387,124826092403235885767188519),(1388,1026919679476473908),(1390,9187523500931043066009),(1391,1135013219238117404),(1392,309521886043754414385807376404),(1393,107598936367221066481573956),(1394,869298644079460514),(1396,59157542297214160414181783057531052100),(1397,13208337187768913027151),(1398,3579082729849721864223),(1399,13023869738784070877252),(1400,31435650392710207794364484),(1401,454916894853079110),(1402,12101519024300046811206),(1403,959350843336884357),(1406,1139547611433074881),(1407,4058752123909970575408),(1408,3481929),(1410,108202919607636519708975187),(1411,1693421087977439320),(1412,138549740404761),(1413,1035911485299957784),(1414,117659019165721),(1415,1026926276277772352),(1416,117112081981461),(1417,563006585048645692),(1418,8560320698775009263749),(1419,4612208486567536721951),(1420,1157531219254345876),(1421,1108003719926767639),(1422,29319919509905216216023062),(1423,1031445275242299525),(1426,117660630450262),(1427,64381978300462753186365464),(1428,99135754586078869486510085),(1430,4612122919274195361821),(1431,1032498818955718821412696948821),(1432,196819494387791),(1433,105563317805080),(1434,1441187619047702545),(1435,117659019165761),(1436,4612172464368661545008),(1438,118211795779732),(1439,1657385142991986736),(1445,102763306875727298473205780),(1446,12544348967910376710169),(1448,37782178872765186920652825),(1449,37782178872765186920652820),(1450,210014909030494),(1453,3137893),(1455,4612181471567312191536),(1456,3137895),(1460,56826191981916165036359704),(1461,136904298913985),(1463,13171538285660035973180),(1464,1585320401323098129),(1466,1108003719927685270),(1467,881516070503235678486193799188),(1468,1008859097384321048),(1474,841868142569722708600786780180),(1475,136349643374633),(1477,981897982155882520),(1478,257518127491184936533677473800),(1481,2353026940507877405001653923905544),(1482,136353669652505),(1485,117658348609669),(1486,1013415479542808639),(1488,13208620918393929523298),(1489,210015110225951),(1491,106109314777112),(1492,13208364209916567281702),(1498,17181909223),(1502,1697924136976580687),(1503,74357498236005668642668679),(1504,125356405981225),(1507,3481957),(1509,74357129229057799958372487),(1510,16711999717),(1512,4612231011163213332542),(1513,103366240837765),(1514,103366240018453),(1516,126458065182804),(1518,76170591758968490734878868),(1520,562998337772101663),(1521,56497220306621171344277607955120693330),(1522,9076843046387410083975),(1523,1445722556434227231),(1524,959382182505652377),(1525,210014908694575),(1526,138555109113897),(1527,124807187701924),(1529,124806717800596),(1531,968391031027835033),(1532,117661972242521),(1533,68725315903519),(1535,13208364209916567396390),(1537,210015110357031),(1539,140754200338601),(1540,4612077878328575647773),(1541,16644571177),(1542,1950094376940568593),(1544,1441187618913247249),(1545,12101532540046932475912),(1549,684626311486185496),(1551,1134986279256465449),(1552,123705326026768),(1553,1139534415078768788),(1554,1139516821281816738),(1556,959382179284066437),(1557,16644472873),(1558,230905629884478),(1559,1720443782971269151),(1560,9298194926832661831741),(1562,1134993975838171159),(1564,1135032458745126981),(1567,16712007895),(1569,135802303979668),(1570,210015110357054),(1572,8458230324885248585012813404741700),(1573,9445872512250003554485),(1576,210013231210558),(1580,1720443784515035223),(1581,968373436358566035),(1582,1153060609539449013),(1583,4612122919274464084030),(1584,436899197540278334),(1585,102762974748767778006278212),(1586,210014103674911),(1588,130307430523052),(1589,287231409033736143941413617684),(1591,990909030104211613),(1592,299616552193190515651312746525),(1593,990909030104211589),(1594,9187514498681872752846),(1595,981897982156210240),(1597,210013029621791),(1598,309517956961044677848063270956),(1599,1116979577060335711),(1601,14130629332913430413334),(1602,107599010154195162095173700),(1603,196825936879717),(1604,208915598712892),(1605,1657384043480211527),(1606,887312492832915590),(1607,14020088509750529499195),(1608,14020088509750529450013),(1609,208915598712924),(1610,12544240884268300673106),(1611,210014908588079),(1613,13134604256868827963428),(1615,107598678058756990325923876),(1616,869298644079050780),(1619,25636356155),(1620,6494042136800291659911),(1621,990910129817288852),(1622,136904567349417),(1624,990910129817165981),(1626,108312969494662),(1627,1585320401323098143),(1628,1697910392007360543),(1629,1843368),(1630,76170185763930494244798588),(1632,210013633888318),(1634,118207567093831),(1636,210014103388219),(1637,210021687181415),(1638,968391028141875336),(1640,31435650401717407049089032),(1641,1711471770639171676),(1643,9335169515514481582200),(1644,74357719596934553157623974),(1646,115154464449364470646194244),(1647,8301899608416768942144),(1651,1026937827122905220),(1652,13208364209916567142441),(1653,1134993975838253151),(1654,74357129229057800495366290),(1655,262471398990104467994314973190),(1656,8412697199442405212308),(1657,2941239),(1658,14942340134597927993410),(1659,14610298741271156064322),(1662,59543433975688665248694280),(1663,9335065929424987136153),(1664,123159329734855),(1666,31435650401717406243364872),(1668,9076838533990616055943),(1669,106113140523036),(1671,869294244891959444),(1677,287231409033736143941413781524),(1679,4501501003276764282968),(1680,194072191680574),(1681,963857187447447575),(1682,14020088509751603454037),(1683,135802303979684),(1684,13134644787616005505101),(1685,126457663250599),(1686,130307430326404),(1689,116010624778388),(1691,981897982156111924),(1692,12618036865563303231507),(1694,15385039471619571621970),(1695,959370086871089305),(1696,7121132315977137430549),(1697,309521886338974382107604484125),(1698,115465033810065948089704470),(1700,196819494412375),(1701,37783211994028203599167568),(1703,107603142224867673034735684),(1705,139104933036257),(1708,13134644787616139747396),(1714,107598678058758090038738980),(1716,206716307144792),(1718,126457663250569),(1719,4058720597063177469983),(1720,4058720597063177068561),(1722,139104932602037),(1724,130307430326444),(1726,139104933036225),(1727,477901076671890490673880834183),(1728,33249297399069381187207216),(1731,896271857694244949),(1733,1108003720128938134),(1734,9150287705672744869909),(1737,210013633912863),(1738,4501491999926404235344),(1739,136905171460325),(1740,2231322579063310946033274303594518),(1742,139104932782273),(1744,120960709206212),(1745,1585320401457348696),(1755,981890832041975954),(1757,1040449725517054102),(1758,140754200354985),(1760,15827729787694709162006),(1765,1116998820997038110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc34a885b1975 0x69428786f2870f 0xbdc40d88d708fe 0x1fda1e8cb6b11a2) (w 0x18ac2e48961043e 0x1c3410789a4843f 0x14ec3e887d71472 0x1a546de83d0841f)) (q (w 0x44423643d19976 0xef41bc881b0836 0x130c2e281f70426 0x157c1ed8a3c8427) (w 0x23521dec1c70aba 0x233c10985738f36 0x217427c80a90caa 0x1404468863f0a0e))) (q (q (w 0x84e46e83d111a6 0xf8c31886c51a95 0x45446b88d515b2 0x51c2bd857f0b56) (w 0x84c61f853d084e 0x140428388d110ba 0x234c20780a909f2 0x2342109c8dd07a2)) (q (w 0x23521f1c5bd187e 0x25ec4c5899b0d6a 0x195430587710ede 0x26ec46b45798152) (w 0x17146ca43e387c6 0x16ac46b88d50b0f 0x84c1f1857f0b52 0x234c20780a90caa)))) (q (q (q (w 0x2b62109c8dd07a2 0x78c2c58d950b56 0x234440d88d7187e 0x11dc52e848d0af6) (w 0x2a432a840f0426 0x78e46e83d111a6 0x132c41e818909ad 0xf4446980a90af2)) (q (w 0xf5468482cc8427 0x112c34480cf01be 0x262c386854f06c2 0x265c3e887d703de) (w 0x233c21384951336 0x235456c8631035a 0x16840548655179a 0x27b20f7c63f081e))) (q (q (w 0x109c23483d5005e 0x2974031402f8c7e 0xde429c802f119e 0x1e543bb856d0ad2) (w 0x1f943f485c303da 0x2d546ca8b5f11aa 0x7bc46b88e303d2 0x103c2d080a90caa)) (q (w 0x22bc10988d109ae 0x135a017c3d111a6 0xbc283885d02fa 0x23741e888d303c6) (w 0x18e1bc8ce8805f 0x78e2d082590bfd 0x266c0f4c60d19b9 0x2b3c2e28595192a))))) (q (q (q (q (w 0x11320f6c63311aa 0x1c4469b41ef8916 0xe441ea84688427 0x3ae32087b501d6) (w 0x284212cc1ef0ff1 0x44405742cd8a0e 0x18fc16440af8c7e 0x28e44c5893087a3)) (q (w 0x105429443e38bbe 0x1aa42f3827c8af3 0x141c29545b18a8e 0x118c1bc85668b7b) (w 0x1afa2e7c41b0c1a 0xec440f45f184ea 0x141420085228c23 0x189e28388888c27))) (q (q (w 0x11e4532844d11bd 0x347a226c02f08a2 0x132c32a89810be6 0x113453288df0c52) (w 0x1136017845108f2 0x177c198848b0ff9 0x3ac46b802f082a 0x1c0a480ef084e)) (q (w 0x23440898129001e 0x5f442e8507089a 0xce451281930ff2 0x10da075c06b1116) (w 0xe446dd40ef814e 0x10de06f8c288293 0xf54092802b1679 0x262c5198712824b)))) (q (q (q (w 0xcc4293876f0ee6 0x1136259859d0a0e 0x25e42e82b9012d 0x127624e85f50a45) (w 0x25e04b848b0899 0x11363da80cf1416 0x104404b8cfd088d 0x19c3c787f909f2)) (q (w 0x122c2ce8053084e 0x19c21b844c80cf 0x29e2033c9ff084e 0x282c59e80ad0942) (w 0x2dd402287b5019e 0x18fc29e843708d2 0x494213806711ba 0x25e0c187a680cf))) (q (q (w 0x1fe4092c4110599 0xe541dd8183830e 0x12cc02686650226 0x234c05484271566) (w 0x2374088885d05ee 0x13da026c3d501be 0x13423184a10306 0x199405688d30966)) (q (w 0x2a431f82f71566 0xf5406f842711ba 0x2322026c11110ba 0x60e02682b90312) (w 0x23240c982591449 0x167415c8183107a 0x32e43224183809a 0x12cc1b9848b121e)))))) (q (q (q (q (q (w 0x279c559844b11a6 0x37c213818311be 0x1674088885d07aa 0x3ac3da404d809a) (w 0x4a445788c901be 0x19c61582b9199a 0x280a026c643009a 0xbc17b86650d36)) (q (w 0x13602688dd0152 0x190c01784570d35 0x19e05486651406 0x15cc19d85811349) (w 0x109c00a8cbb06f2 0xbc34d88c90c7e 0x2a43328a030c86 0x5603388d711c6))) (q (q (w 0x23541b0896f1ab1 0x84c22387e308ba 0x144c28a852f0726 0x19c46b801509f2) (w 0x190c01784270d36 0x5650180a90cca 0x51c29e80a306b5 0x18441bb406787a2)) (q (w 0x206c00a88368147 0x3c2584015809a 0x1363148a56801f 0x109c55980671415) (w 0x25bc4bd887e80cf 0x160404b85fa81d7 0x165456040978bbe 0xd9c2e286d08307)))) (q (q (q (w 0x2902109c96f1396 0x208a12cc6ed16c2 0x35b4234433b972a 0xbbc500435b96ea) (w 0xb1e31882c687a3 0xf5647282f91089 0x11362af8b1506b1 0x113622681cb0031)) (q (w 0x117623f84911265 0x34606880e30031 0x38e41180231049 0x12c645a85a11189) (w 0x14be49280231265 0x15ce06780df0771 0x8aa2f9c0d5164d 0x9ec00c422b85a6))) (q (q (w 0x192614e81cb052e 0x198626c84e30fc1 0x2ba135c47d04d5 0x3842f940af8a32) (w 0x17ce13f801e8a33 0x28fa0e0c00b0381 0x1a3c0ab4663861e 0x1a86074871a82af)) (q (w 0x3ea18dc6370635 0x10b406540fb8c6a 0x10b63198d248197 0x1062354c59911f9) (w 0x16cc2e944198c6e 0x1ab631b8c9e8ba7 0x110a0fbc48103ed 0x162c08044438c82))))) (q (q (q (q (w 0x8ae2d9822a8203 0xf8202ec59b00b9 0xdec1f443e181c2 0xefe1b383be86f7) (w 0x83a09bc58b026d 0x164c11a420f8b0a 0xa0631b8280846b 0xc621f4c45908e5)) (q (w 0x326c11f43198b2a 0x1c5c5f586f4847f 0x20cc06088de88b3 0x3600680188183) (w 0x14fc41081c50dd5 0x121c2cc881488e7 0x1ad610687508b33 0x1afe28383310ff9))) (q (q (w 0x24ac360c0231239 0x11ec28087248d8b 0x239415388e68d8f 0x2f844a046cd91e6) (w 0x4745d381970046 0x43408987ac8da3 0x1b8e4c5876a8dab 0x18541d884af0d55)) (q (w 0x68c45b46ab8c3a 0x9242b646e7918e 0x5c410a42438486 0x856365807882e3) (w 0x92620e89b91439 0x1532365c0fd1065 0x23d449389530b16 0x25643c882870af6)))) (q (q (q (w 0x24d43658935118e 0x20cc060811e8d97 0x25642f9863706fe 0x153447a8197118e) (w 0x252c46389591872 0x3d428683188183 0x1e943f38b29034a 0x1e6451c87971586)) (q (w 0xa1c4198d490bbe 0x24544ac80c1124e 0x20ca060c37f1296 0x3d647b847f050e) (w 0x16a42d589530182 0x24d446386cb0afe 0x1e5c481894a8183 0x287404e875f180e))) (q (q (w 0x177c20e89590b16 0x24d4463857b12a6 0x268a08fc9270182 0x14ec6cc850f056e) (w 0xdfc32885ab1296 0x254c2ef89350b16 0xa1c41981330af6 0x3044638521023e)) (q (w 0x280a060c93501ea 0x3d606085210266 0x1dac376849b04f9 0xde401d887505c2) (w 0x262c5208b310646 0x9843d280971472 0x14ec2ef89151582 0x47c0ca880e823f))))))) (q (q (q (q (q (q (w 0xa1c4938c390c6e 0x254c4a580f51066 0x15ec4d0857f0b56 0x30431f8a030c9e) (w 0x30623588c70a42 0x3d64e5896f16ed 0x7143c489f303fd 0x4ce15c88f4823f)) (q (w 0xa9c4ae4319832e 0x25722a6c0c10937 0xaf446345a98572 0x1b2e15a88f48be7) (w 0x126a375c2bb1065 0x16344a58953179a 0x231a378c8c70b2e 0x131456f46f3856a))) (q (q (w 0x126c5da89528e07 0x1c4e20782448e23 0x14044a5846f083a 0x1baa38dc54d1282) (w 0x250447a871b0e06 0x153454f88c70a9a 0x5f443a47038e22 0x107437988f50fea)) (q (w 0x1c0c6cb85dd08de 0x15344a089530936 0x23d2375c8c70dd6 0x231c61a82b502fa) (w 0x294a381cb091066 0x1e5c46381d30de2 0x25ac55387e90ebe 0x250423786eb0e06)))) (q (q (q (w 0x15344a085010a9a 0x1bc656389528dd7 0x1c0e2a68ac71281 0x2743818dbd12a5) (w 0x15344a0846f12b2 0x10f204ec49b0dd6 0x41c1f5839b0002 0x272c4ba8abb12d6)) (q (w 0x140429587710ede 0x11bc20e891512b2 0x27431d854d1282 0x62a68941081e) (w 0x252c29f83bd08e5 0x15fc2c5859512a6 0x7c24d80a90862 0x64ac86eb0002))) (q (q (w 0x3044a0857b0de1 0x274099895c813b 0x41c0cb8046820f 0x17cc083c001124e) (w 0x18941d4864e8737 0xd2469f8c43053a 0x249c1cd895d0466 0x1dfa1cdc1070002)) (q (w 0x82a1dec113021a 0x82e5e683e10c4a 0x10f621484d91351 0x2504060831912b9) (w 0x1cc250878e8937 0x2fdc213802b17ba 0x6241cd893507ba 0x4a424d85210326))))) (q (q (q (q (w 0x1ce46386cb01c2 0x3843a083ef0251 0x340404c407380e6 0x23c250822f1082) (w 0x1ad41dd8bdd063e 0xa640b082790336 0xf64019802d191a 0x2fdc2138113077a)) (q (w 0x126c29080e107ba 0x231a016c073024e 0x8cc5f6408f8d96 0x24d45fb83bd10ee) (w 0x384463808f0736 0x11c099407380e6 0x23e24d852100e6 0x2574016809d1269))) (q (q (w 0x14840398047011e 0x41c379402d8936 0x10dc0148d3280e7 0x1cc47a408f81c2) (w 0x16a2039c02d02fa 0x24d42138bdd015e 0x5d40be88f500e6 0x126c29080e1005a)) (q (w 0x2ad46388854805b 0x121c31681930312 0xb4493859d0266 0x1cc18c894080e7) (w 0x5f435f887480e7 0x296c20785df0d36 0x15ec501894112a6 0x24d4039895d0182)))) (q (q (q (w 0x1ce01689270002 0x10ec20f8421014d 0x30e433840998872 0x177c4a98bcd14b6) (w 0x1dd453887ab0bfa 0x105426285790ee6 0x33ac4078c1f10aa 0x249c0be81930312)) (q (w 0x1b2c4ae80c11282 0x24d44ae8c3f0afe 0x231c01689270002 0x1cc2f9802d80e6) (w 0x276302890c80e7 0x24a2057c1b312bd 0x34a405741079976 0x1cba057c59b0c1a))) (q (q (w 0x262c11f4127816e 0x26cc3b8876f12de 0x1ddc25b85268267 0x6ce28084790f92) (w 0xc66321802f0701 0xb1c20243819856 0x106c23342c78b8a 0x7b45658c928737)) (q (w 0x27820f6c8d50caa 0x190c01788c905ee 0x7b434d885a85ef 0x130c3328643005e) (w 0xbe17b88d30152 0xba054c5071521 0x5452e88cf0c7e 0x2a2017c2f711a6)))))) (q (q (q (q (q (w 0xc6445740a98652 0xbb4457402f805e 0xbdc469802f11a2 0x18f434f402f8702) (w 0x10041be8af083db 0x13ec21189d085db 0x256c115866c85ef 0xba2115c6550c52)) (q (w 0x132c29643198bce 0x10042954381881e 0x28b450f8a1c877b 0xf1c33443ef88fa) (w 0x1fe21e3c4c70a46 0x5f40c9885d1366 0x108601788dd0916 0x10820f1c5cd03c5))) (q (q (w 0x122c32287c90eee 0x232428f80150cb2 0x234c01788dd0572 0x5601788dd0b3a) (w 0xba454c880b0099 0xfac3bb87ab078e 0x6cc195832f12f6 0x1f043df87c90f8e)) (q (w 0x1674207896517a2 0x140424588cb11b2 0xbc46e86550c52 0x544688a6511be) (w 0x5601788dd11a6 0x147a026c05b0759 0xbc46e82b9144a 0x2faa00ac0150a42)))) (q (q (q (w 0x17ea017ca011532 0x2a920d9c66b0442 0xcc454843c78986 0x1086572801487d7) (w 0x52211c7890029 0xafc41943138626 0x126e0d18073086f 0x4a28fc0d51979)) (q (w 0xb6204ac0cb012a 0x32e32e82750656 0x1b0213ac4c5124d 0xfb422c42d98346) (w 0x280222cc9670d0e 0x7d454c454d84ae 0x16b406341f58d62 0xee465a806f06e6))) (q (q (w 0x31dc28a841702de 0x10f45f4874109c6 0x2204159801507ba 0x31e65d84270c86) (w 0x6216bc2d716a9 0x44c0a4443d819e 0x239406388e68b53 0x121c23e881d11d2)) (q (w 0x249a063c4910916 0x622f9c9350002 0x297a069c0e501a6 0x323459e40e58caa) (w 0x211c15388448bf7 0x262c283849c8cbb 0x256c3e487770f7e 0x18b432287c112f6))))) (q (q (q (q (w 0x17ca338c4c30906 0x20ca24dc9350936 0x12744ad469f80e6 0x1f244bd898b0eee) (w 0x11e432287c10f7e 0x211224ec4cb0c52 0x208a35ac4c30996 0x24a2247c48f0906)) (q (w 0xb6449546c19486 0x1b2e545843885b3 0x103c2d088431825 0x169429f85710bba) (w 0x1f943f38a710f56 0x1bae06089408ae3 0x117a379c0231251 0x2b2c140445f957e))) (q (q (w 0x17142ca82508e07 0x13e420d846284a3 0x7dc0d6825106f2 0xca411f41f78986) (w 0x25bc38f898b00da 0x130c12843298e42 0x1c6e08b81488e23 0x134433784890e05)) (q (w 0x8c42347038b8a 0x12041224725908a 0x1ca63ec8c88848b 0x140c26587151025) (w 0x24f2396c52b0a5a 0xa22397c481077e 0x18c448e42898c66 0x16405747358c66)))) (q (q (q (w 0x166c5808bc7075a 0x35414d40af86ce 0x21dc00a473784f6 0x540738d0e8e77) (w 0x9f430085488e8f 0x1e444944749835e 0x1d562ca8b2e8ea3 0x10c426281870e49)) (q (w 0x181c37187a48ec3 0x25a2371c6a50bf2 0x1c1c3f182ab1636 0x2cc58c47078662) (w 0x6bc00a860d087e 0x1c3421985f70a8e 0x18cc64987d713ae 0x10ce5e689370b8a))) (q (q (w 0x280a21fc12d0029 0x24dc45d83670866 0x44c00c4433979a 0x15fc65d84328bef) (w 0x2de2219c57b187e 0x15ec21984d11976 0x13445bc44338672 0x107419c893704a2)) (q (w 0x11c45e684331252 0x15ec65d84331252 0x2cf40be8b9a8867 0x38404788770252) (w 0x193409680150416 0x10cc22b88271236 0x246a219c57b0c7a 0x35f437544578de6)))))))) (q (q (q (q (q (q (q (w 0x3aa219c63d0866 0x23a2379c5c506ce 0x22ec2198767856a 0x17dc48544338af6) (w 0x15ec65d84328bef 0x33c2d483588867 0x109c5058da11566 0x33c05f88e6819f)) (q (w 0x361a067c57b0ce6 0x7c45394769898a 0x7c623184f90e5e 0x2ae420784810ed2) (w 0x22c447585970c7a 0x131401188e70af6 0x4441fd472f8866 0x272c42f8b010ee2))) (q (q (w 0x1c4c64a85070ea6 0x106c55c840f0902 0x165c21984c50e5e 0x239c2bd88b111d6) (w 0x1843f843fb8046 0x165c389814b0a0e 0x52e240840f0c6e 0x319434486070b61)) (q (w 0x1cc44b7898b194e 0x16c6198806d0e66 0x165c3b181870ff5 0x120455c88b111d6) (w 0x318c2d8471391ca 0x120431b87331396 0x165c42f87130a0e 0x239455c88b111d6)))) (q (q (q (w 0x23941fd883f02ea 0x23d4219857b019e 0x16c62fd8014819f 0x2dd40898573025a) (w 0x2fc63b88e7084e 0xfec47284dd09da 0xfee339857b0c7a 0xe2c0a5841b03e1)) (q (w 0x8c55c848111ce 0x20fc27884e111ca 0x12cc33b840f07f6 0x23ac2cb8bb5019e) (w 0x15ec45884330c7a 0x7b2067cbcd11ea 0x10cc06786650a42 0x52e24081f6819f))) (q (q (w 0x7b62fb810d1215 0x24742078481078d 0x82c43b8bf683e3 0x2ba400a41f79406) (w 0xf1e0be886a8717 0x62435a41f183e2 0x5f40a5886487f7 0x324c3e8898b12f2)) (q (w 0xfae28383ea89c3 0x7dc1fd84e103e1 0x10cc31e812d002a 0x10fa0f8cbcd0af6) (w 0x36740f8802d805a 0xb20f8c57b0c86 0x15ec31e86431afa 0x2bc3ec402d819e))))) (q (q (q (q (w 0x1c4418b828107da 0x130c2e28367035a 0x24ac057c40f0b42 0x93c24088b9125e) (w 0x2f340f884330af6 0x14041fd8a82835b 0x11dc2e28655081e 0xb431880cf0866)) (q (w 0x82c43b844e83ef 0x1934096801513de 0x2a0c25984cb03ee 0x15ec31e84770a02) (w 0x10cc2078655035a 0x33c01685c50c62 0x23c10b812883ef 0x82c0708897000e))) (q (q (w 0x246421f808f979a 0x6b40f8857b03ee 0x2f020fbc0cf005a 0x7dc45e891d011e) (w 0x6b45e681f10af6 0x15c2016c02d019e 0x140462c8b5f03e6 0x103c6cb85dd08ee)) (q (w 0x15ec01688190b42 0x18f457e408f8866 0x33c0478832819f 0x23e016881d0b4a) (w 0x204c281810507d1 0x1742ff8c1b0302 0x25bc4ba8a710f56 0x1dc43b787730eea)))) (q (q (q (w 0x166c23b882d0e5a 0x2fc41985c5081e 0x2064411808f1052 0x10cc016881d0af6) (w 0x8c127883280bb 0x176016843300ba 0x1122047c481015d 0x109c25984cb1592)) (q (w 0xea458c40af904a 0x25e4409871b0a32 0x193464987d11316 0x207431e80af187e) (w 0x20640478823084e 0x2094219882d0af6 0xb426b802d00ba 0x2acc051408f8af6))) (q (q (w 0x2092051cda100ce 0x2074419805d1b3a 0x20a202ec08f005a 0xb6016805d179a) (w 0x26da02ec2970029 0x23e2618c4905ca 0xb62bd86ff0059 0x2be26880bd15c1)) (q (w 0x15da067c0fd1a45 0x34ca0d6c625088a 0x42e63980e90216 0x7c647382f9108d) (w 0x3600b80130019 0x18dc64981e904a1 0x322c1d140138b8a 0x5e3d387330806)))))) (q (q (q (q (q (w 0xb20f4c5e50ff9 0x239a016c57b0506 0x2f520f9c8e50046 0x1bcc109899505ca) (w 0x16541b3863712de 0x82e269888483ef 0x195404083e71925 0x84e2ca87028103)) (q (w 0x4e1b385950025 0x20ea10bc0a510e9 0x226a128c4fb0972 0xf0c34342818c6e) (w 0x1b43ed87e90cd2 0x262c51084610caa 0x13b400642838e9a 0x85c435429789ba))) (q (q (w 0x1094040421790ca 0x19542ef858115d6 0xe4c4c68c888103 0xf0e1588824862f) (w 0xf9e32a84c30d8d 0xfb60118b4b0001 0x111a188c3110029 0x2a8c1c943fb8d32)) (q (w 0x72418782948867 0x8ce1198014861f 0x1afa21fc5811ab1 0x182468f44458bbe) (w 0x17240bc854889af 0x137604586e682f3 0x520d5c1ab0029 0x12dc17b40e781ce)))) (q (q (q (w 0x36606c801485ef 0x52270c40f15dd 0x325c2fe427b84f6 0xaf426e44f18bce) (w 0x215c32c88a50382 0x219227dc1a30cca 0x11443608a49030a 0xacc00a45718346)) (q (w 0x70445288888aef 0x13742b885010aee 0x68c332847d057a 0x1efc4c589750116) (w 0x169c17a44dd89f6 0x6fe0df801489f7 0x5214ac2950029 0xc1c00a42998532))) (q (q (w 0x3860708014860f 0x5214dc29b0029 0x33400a429d853a 0x35606a8014819b) (w 0x5206ec0dd0029 0x70c00a40e981d2 0x9e613c80148387 0x52186c30d0029)) (q (w 0x72400a41c5838a 0x72e0e580148393 0x520e7c27f039d 0xc7400a42938526) (w 0x15c64d48014863b 0x522bbca470029 0x155400a457b8f7a 0x165e5e980148aab))))) (q (q (q (q (w 0x522d0cbe90029 0x8b400a45a597ee 0x17de5408014845b 0x522fdcbe30029) (w 0x2fbc00a463d931e 0x19ce5f980148cb3 0x5234ccc5b0029 0x312400a46c79896)) (q (w 0x1bce44b80148dcf 0x52381cca10029 0x4f400a47119962 0x1c4e6468014827b) (w 0x5238dc9dd0029 0x33fc00a40b18162 0x160e2c180148e5b 0x521eec3dd0029))) (q (q (w 0x310c00a413b8276 0x1d8e56e80148e5f 0x52023c0470029 0x2da400a47418e82) (w 0x1db669380148ed3 0x52323c6470029 0x2aa400a4779933a 0xc2e18580148eff)) (q (w 0x5205ac0b50029 0x32400a41a18342 0x1e064e280148193 0x520e0c1c10029) (w 0x270400a42f585ea 0x1e1e69f80148f07 0x522f1c5e30029 0x317400a4789955e)))) (q (q (q (w 0x93612680148f6b 0x16d2331c6630029 0x1e8400a45b584fe 0x1a8635080148f43) (w 0x523dbca590029 0x9fc55847bb951e 0xf861f080148f7b 0x521d9c3b30029)) (q (w 0x281c00a445388a6 0x113622680148f9b 0x52239c4730029 0x34400a45198a32) (w 0x3e13f800e81a3 0x5213fc6490029 0x1cc00a411f823e 0x1926699801480e7))) (q (q (w 0x52001c0030029 0x1a7c00a42c18582 0xa3614680148d3f 0x5224dc49b0029) (w 0x147c00a47378e6e 0x1f3e50280148a3f 0x523eacd750029 0x23c00a47558eaa)) (q (w 0x6b60d68014811f 0x52085c10b0029 0x31bc00a41f783ee 0xc3e18780148fe3) (w 0x247a00ac4fb0029 0x209227dc925005a 0x65c41247f5857e 0x13bc00647f9857e))))))) (q (q (q (q (q (q (w 0x180c2b444df89be 0x285433744ef9472 0x19fc2e184b30832 0x8c43245698cfa) (w 0x8c433466f8346 0x12940a147ff90ca 0xfee21383fa894b 0x1dba405c18b04d5)) (q (w 0x25f439543898712 0x18cc33648158996 0x37c58f481785f2 0x13d627a843e9033) (w 0x2cca40dc2b911d5 0xafc411481f857e 0x148451384fb1043 0x1f5449248378672))) (q (q (w 0x601180008fab 0x20e64758ab91909 0xa6241dc2bf11e5 0x11c40d2461b8c36) (w 0x18cc17f874e907b 0x197632e88528e9f 0x2222421c9010001 0x1fe449485070c5a)) (q (w 0x65c02348439086 0x216e1d9864e90b3 0xaf4070872f1266 0x22e4070805d0c4a) (w 0x41a42ec8e710b2 0x22e42d1878b0916 0x24cc1a48232820f 0x41c2658a2890c7)))) (q (q (q (w 0x211c172885910c6 0x217418989350622 0x186c326410791ce 0x261c664814490b3) (w 0x96c20184091316 0x25c352878504ae 0x14ec1b386370832 0x7c20a2c5df0b0a)) (q (w 0x354a0f8c2870316 0x24d434784098d8e 0x7c448c81450b8a 0x24b447d892f05ca) (w 0x7c619c892b005a 0x6bc0c189710d59 0x14ec0ca88591006 0xb449685df0b0a))) (q (q (w 0x60c3ac8c1090bb 0x5fc0f288671006 0xc34149828d1952 0x1b1c48c885d0bee) (w 0x24d4143868f1aa6 0x177c19381f11626 0x24b44488cbb055a 0x28a44958933005a)) (q (w 0xd3c2bd41e58a42 0x1a3c30b82ad0276 0x1d44328864f11ce 0x14840f28cbb0b56) (w 0x199434d813b9266 0x216430c83a883cb 0x7c6070864d0ca2 0x130c24080131255))))) (q (q (q (q (w 0xab40f889190192 0x24a4473893303ca 0x10ac67341e58276 0x120419384a2850f) (w 0xb449688fb125e 0xa36499813b1252 0x219c56684810265 0x5d431b8581064e)) (q (w 0x6840d781c51256 0x13143b088471006 0x4ec49488fb051a 0xab4499802d125a) (w 0x4ce0f2893511ce 0xfd421483b100f9 0x7141298ce70bde 0x2e6c65481db010e))) (q (q (w 0x8340bd82670236 0x3843a0834f0252 0x42c33b800280fb 0x66c0b189910386) (w 0xd3c094817100fa 0x3840f88741049a 0xb444882ad0f02 0x4cc48c88e70276)) (q (w 0x1f649981e5126a 0x352a043c4c305a9 0x36c423840f0996 0x1714318813b1252) (w 0x24cc016892d0b02 0x36c043891881b7 0x4ec494802d125a 0x24cc3cd892b1266)))) (q (q (q (w 0x46e3cd893281b7 0x103c6a585bf0d49 0x16042ef80871232 0x24ac29d86310b8a) (w 0xb449680db0236 0x36e499813b1252 0x46e29189b518c9 0x24cc06d8d7d1269)) (q (w 0x294433d40db80fa 0x1eac3bb85f90b86 0x103c66087e70fd2 0xb4496858b0bbe) (w 0x4ec4948acd0c2a 0x1a440be88670662 0x36e49980db00fa 0x24d2099c4cb0249))) (q (q (w 0x200c433813301b6 0x6240c9817d108e 0x36e09d892900fa 0x177c20a825f0f3d) (w 0x22e409d89290b1a 0x24cc016892d01b6 0x200c0c98b248267 0x141c06d83310266)) (q (w 0x2cda099c13b1252 0x219c0be88e701b6 0xae408340db8266 0xae406d410781b6) (w 0x41c42189188267 0x239c0be886701b6 0x24ca099c133020f 0x35414c413b857e)))))) (q (q (q (q (q (w 0x25d44c589da82c7 0x7964c9829c82e3 0x25d44c585011a89 0x836280849c83e3) (w 0x692126c9d50dd9 0x103c3fe428d88fe 0xc36268881685ab 0x177c27880ab11b5)) (q (w 0x1eac3df898b1472 0x101c1d140ab8f8e 0x1aac1f9434f86c6 0xec630e84630a6e) (w 0xfce2858511075d 0x8f664b823d11b5 0x8621facc090001 0x2b4c14d421994de))) (q (q (w 0x182466585ce8537 0x353c34044078bbe 0x1b6a24ec6530c0e 0x1fe2251c4c5081e) (w 0x8441a6457b8046 0x16fe4a388308423 0x20922e7c2b101c5 0x121c19d46ab961a)) (q (w 0xc6c4a2433b8c86 0x1b6e4e389328637 0x1bb615989c70495 0x173c15982b10b7d) (w 0x4da2dfc1970dda 0x200409f847f0826 0x246441b80fd0332 0x249209bc1971046)))) (q (q (q (w 0x4dc5b5813f857e 0x16ea09bc1971046 0xa443c486631af2 0x139438d861f0626) (w 0x32ec09b86930b7e 0x145420b83b0826f 0x20c2148c61d0c2a 0x8521d8c48705b6)) (q (w 0x36341b380f70d2e 0x20c4439880d149e 0x30b210ac3b11292 0x204c41483310b32) (w 0x14dc27c8215057e 0x61400685d507ae 0x65c09b81910332 0x1a4c341871b0ca6))) (q (q (w 0x1c6c14885bf0626 0x1a4c04485bf16d6 0xf5e189805c8523 0xde4420453784f6) (w 0x7142bf8295171a 0x85407b841305ea 0x21cc4068a4f1b1a 0x8561d884311062)) (q (w 0x20ac05984070875 0x20a400a813d0bc6 0x272c3aa8a391316 0xafc32287c10f7e) (w 0x32ec10a862d0b3a 0x3428a8199030a 0xa4425984eb09d2 0x10c418986930112))))) (q (q (q (q (w 0x4dc2df8b6b0762 0x32465d4089832e 0x16fc2bd852f0d26 0x32604481370862) (w 0x6bc401805f0d91 0x15a430f82950332 0x32436283670b0a 0x6140c880cf0e4a)) (q (w 0x14bc244802d125a 0x8c04480e30af6 0xc4c0cb81370862 0x14ba044c6930b7e) (w 0x1024064c1f30572 0x68c41840cf8112 0x19fc30e8571104a 0x33e20480cf09ca))) (q (q (w 0x24ca10ac1a302a1 0xbd647382918572 0x33c2048089042a 0x33e04484090192) (w 0x33c34780890191 0x1e1c31285708193 0xbd604482f4842b 0xbd40d181511061)) (q (w 0x1a3c06484e5042a 0x207a064c089019e 0x271c41840cf8112 0x33c15b80e381c6) (w 0x10264e388f285eb 0x8c06782f511ca 0xadc41240cf8112 0x22406788e705eb)))) (q (q (q (w 0x239c15c807c819f 0x2032274c089019e 0x271c40044eb832a 0x5fc439456989d6) (w 0x5fc3ff457b938e 0x2a1438f45998af6 0x14ba192c325067e 0x186c3248d531846)) (q (w 0x15a413083248b7f 0xb9415c8599032a 0x32406784e90046 0x23940b684088193) (w 0x22427480230192 0xab420481f28193 0x1aa2067c0c90112 0x33a01bc037007e))) (q (q (w 0x1b1a01fc0c90566 0x14bc3478d53055a 0xfc04481f317f2 0x19fc24f8a168193) (w 0x214a067c4e50b76 0x23cc41882f10316 0xbc40c58846864b 0xc9423e816d104a)) (q (w 0xb94067868f08ba 0x38c23e8824864b 0x1a3c22e8325042a 0x22406484e5019e) (w 0x2092064c2e5007e 0x8c244848700fa 0x1f436d891880fb 0x239c15c8089007e))))))))) (q (q (q (q (q (q (q (q (w 0xca460840cf8112 0x16fc27581af0a1e 0x856070857b138e 0x8543008be71821) (w 0x15ec15684eb0b2a 0x2524044807d0192 0xfc067847d138e 0x11f404489c711e6)) (q (w 0x962064c03f019e 0xdfc2cc82158a1e 0x3240f986c509f6 0xfc067847d00fa) (w 0x11f423f80e30112 0xfe65d803f019e 0x8c04482b902d9 0x326405885280fb))) (q (q (w 0x254437f85a70b21 0x23cc0bf88730eba 0xd7431086190112 0x11fc41888191152) (w 0x12643f0842b09ca 0x9ac6118429007e 0x322067c4510a5e 0xb9434081ad05e2)) (q (w 0x1874227808911e6 0x14bc1358c2309ca 0x98427540c988a2 0x22447980c9019e) (w 0x9ac23f8831007e 0xab44fc40c988a2 0x20c404488f30192 0x326011847f04d6)))) (q (q (q (w 0x19fa067c19d1481 0x2071c67d18d2 0x2634617416d849e 0x236c4c3419d9912) (w 0x6b62ef8a391316 0x6a2013c0271679 0x161420c41a98cae 0x108c084811e85e3)) (q (w 0x4262d385770b4e 0x47e35a827510a9 0x9d6493896910c9 0xbd632180db05e9) (w 0xc9632180db0d55 0x239a194c4d71a35 0xc4c0ac42f585ea 0x1b1c0e2876c82b3))) (q (q (w 0x36c412864d02b2 0x1a1a0acc3250c86 0x1a4417a432593ee 0x16ac2ae415982b2) (w 0x190c06d83c286bb 0x104c461415982b2 0x144404181688787 0x5a664186888107)) (q (w 0x1934204c2bd127d 0xcc39d81970c36 0x169421380e119ce 0x129405840338266) (w 0x1c4c1ac8311060e 0x5f42d283dd0f76 0xc4c27b435981c2 0x1e3c6c584a10e5e))))) (q (q (q (q (w 0x4a40c48197008a 0x16941ec80e10226 0x11c02b43d987ba 0xd641b981970066) (w 0xce09985a507b2 0x24fa20cc273127d 0xd240398a030582 0x374685829d0626)) (q (w 0x24e42ef80f88583 0x1954139893f005a 0x3e602b8331126e 0x3e40398d9d0811) (w 0x21a416081c300ae 0x3e648d893702fa 0x168c102c20500ad 0x24fc243878b0afe))) (q (q (w 0xd240398a0309a2 0xa741728313068a 0x37468580f90396 0x168c3c540f99236) (w 0x25ec38342c1890e 0xa640e9866d04de 0xb0449f802d1272 0x18cc30d86490caa)) (q (w 0xc44039884909a2 0x165c02b82e50626 0x21a407c89730052 0x246c06e800902fa) (w 0x260cb80330266 0x1dc03a85f11401 0x1b7c36c808302a6 0xcc433687dd0fa2)))) (q (q (q (w 0x50c11d84930caa 0x225417283070842 0x2762014c12b1276 0x1344014872f085e) (w 0x26c46858193100a 0x18b419c8a2b02fa 0x2c41eb80731236 0x33413d806d0daa)) (q (w 0xcc00481970f5a 0xd243e740298266 0x1eb4014893f1406 0x260998009032e) (w 0x15c209825f0bf9 0x1eac64989370b56 0x31143f187e712f6 0x26c40c988050662))) (q (q (w 0x6242ef884909a2 0x30fc37589390afe 0x2802014c02d1b3a 0xc0403ac5110a16) (w 0x163c47880ab05de 0x121c0ae84130f16 0x162432a84d10c5a 0x26c449d806d0bbe)) (q (w 0x24fc6858193100a 0x77c13940778052 0x129c31083f90afa 0x24e432081490722) (w 0xa449f811300ee 0x1eda03bc91b02fa 0x24dc0308057038a 0x1140278af50756)))))) (q (q (q (q (q (w 0x121c00883790722 0x4649f859d0826 0x2804267836307a5 0x17942f3825d0cb6) (w 0xcc42fc87c30d12 0x31ec10486810b86 0x119432f84f90c22 0x262c56187ab0022)) (q (w 0x5743df87c90f8e 0x24ec24384130b3a 0xc4c49f891b0c5a 0x44c036807700e6) (w 0xce4515891b0052 0x201468589b102fa 0xcc09980090326 0x46311805c8013))) (q (q (w 0x22014c1c500ad 0x189402e4009832e 0x1de0b2889c8067 0x20e066827b0531) (w 0xa058c0cd0a6d 0xf642d840038396 0x28cc6b440f981c2 0x122c207852d0ee6)) (q (w 0x50e0c4811e8257 0x1afc45281c117b1 0x54e432840f0c4e 0x21344e680151095) (w 0x272c4c58cc10d62 0x1f043df85070662 0x54c262815d106a 0x562ce848b0626)))) (q (q (q (w 0x10d4262862713d5 0x50c245801502a6 0x5f40c48521008e 0x4ac3168152802b) (w 0x5f429080470916 0x2f6459f412b802a 0x18a400a8a1a82a7 0x103c2ce812b00e6)) (q (w 0x5600482730916 0x17140a58d4b123d 0x5f410b412b881e 0x250c24084330a0e) (w 0x1cd4332812b123a 0xb42078521008e 0x4ae61f857f0c7e 0x24944a484810025))) (q (q (w 0x5429080470256 0x1e72095c1330012 0x2494240865507d6 0x1484023812b195a) (w 0x4ae0998009002a 0x25440be844510e5 0x11c49284810382 0x277a0b2c40f0a42)) (q (w 0x103c0b289490eaa 0xc4c6ce89250902 0x1484023812b00e6 0x4ae0998009002a) (w 0x11c6ce80a11249 0x4cc09581430a42 0x242908047002a 0x131424083ea8257))))) (q (q (q (q (w 0x272c05c80ee8287 0x18243b885e518d6 0x32dc35f8c610c02 0x141c4aa84c50286) (w 0x214c1988481081e 0x244c01a88730312 0x3e449280030162 0x4cc4a4800902fa)) (q (w 0x49440640b1802a 0x3be0be819310e6 0x3e449280730986 0x5400481330162) (w 0x4961ec83588163 0x1cc42984cb01dd 0x2405883130622 0x25e443940b1802a))) (q (q (w 0x19b43e8898b02fa 0xb9418888530996 0x1f8c4bc40ef8caa 0x166c2408367011e) (w 0x3e4492817d10e6 0x24099863101de 0x33cc155408f802a 0x20340308d0481df)) (q (w 0x166c24083670326 0x24940be88730a0e 0x23c039831301f2 0x5402b80090266) (w 0xd9c2088440802b 0x244a030c6370902 0x2c2047c10d0226 0xe2a00ac12b002a)))) (q (q (q (w 0x346a058c9d70e1a 0x262c13a86330902 0x103c08f85290ede 0x50e13c82e281f3) (w 0x50c10e81c90471 0x12ac254825300f6 0x12428e85ef0c22 0x11a45ba84670b86)) (q (w 0x182420d8669095a 0x4a4312835a80f7 0x59631f802d00ba 0x1dc4302897b00f5) (w 0x47c290852901f2 0xc3c10e407b881e 0x18940a1804904a6 0x12bc23285ef1b6e))) (q (q (w 0x5bc52280910eca 0x1dc31f807b09f2 0x3674039811d005a 0x5f409281930312) (w 0x59405983430696 0xd243e780190226 0xb461f85af1406 0x30fc00185ae8093)) (q (w 0x280c0248349005a 0x24099812b002a 0x2651c8b308007 0x4a4022803308d1) (w 0x7842be40158226 0x12630f805c8067 0x246c48e811f0ef1 0x2bb43bc886a80f7))))))) (q (q (q (q (q (q (w 0x107404588b3023e 0x1ee228896300f6 0x3e648d850310c9 0xcc4082840f1499) (w 0xc22886c10cde 0xde4019821c824b 0x2c740e4827f0bba 0x103c05f89510d7e)) (q (w 0x4439780c9158e 0x21cc0828501034e 0x1f540238d7d127e 0x4941eb82790e5e) (w 0x1cc0018001053a 0x1894397885a8067 0x25a443940bf8f0e 0xb45d1886c8193))) (q (q (w 0x2fc42940c98192 0x1ddc30584cb0d6a 0x140456380c90fd2 0x1e6c02b40bf8006) (w 0x2040e989370193 0x2b544bd87950556 0x9bc3f587e30fca 0x143c4b483311272)) (q (w 0x21a4016805d020a 0x2fc49f893b1092 0xcc397800300da 0x1ec02382728103) (w 0xc01986650102 0xcc09e82728067 0x5f40cb81890102 0x1ee56384fa8067)))) (q (q (q (w 0x21cc42984cb07d5 0x1eec44640818caa 0x2d5431484fa817f 0x1dbc4bd898b0cda) (w 0x195428085790ee2 0x286a092c8010d6a 0x4ae31484790b3e 0x4ac0be82cd10e5)) (q (w 0x1cc2658003082a 0xaf4406412b8626 0xaf4429412b8256 0x11c11980570256) (w 0xc441728003024a 0x1062092c31300e6 0x49448d80470466 0x134458b8ba6808f))) (q (q (w 0xb94001811d1092 0x65c02386330622 0x93c019831300e6 0xc4c0398003008e) (w 0xd240c98033032e 0xa841f740338066 0x262c5aa8c45160a 0x162432a86291472)) (q (w 0x1efc42b40478bbe 0x2b1c48d4047808e 0x65c01980e1024b 0x90c22c412b8006) (w 0x172c4428a391316 0xc04177874d0a12 0xdfc41e858b15c2 0x21242688b5307da))))) (q (q (q (q (w 0x107432a82891276 0x1b423880010c66 0x65c01980d90166 0x15a095c0030256) (w 0x11cc258413d80d6 0x4ac4a8857f0d2e 0xcc06e80e10b3a 0x142418c82828287)) (q (w 0x32442e08ae1013e 0x25d423884d1083a 0x28843ed874d1316 0x432a863307da) (w 0x214c04fc0b300da 0x50c045803301b2 0x5ec07c41438006 0x7bc08f85231002))) (q (q (w 0x1ddc2ce891b081e 0x11445fc89650f92 0x32ec035810881f3 0x259407c8235123a) (w 0x2fe42ce84dd00e6 0x27bc06c845100da 0xc27d8921017e 0x50c2c1812b123e)) (q (w 0x247a035c03301c2 0xb442680e1013e 0x4ac01980d900d6 0x93c36840038006) (w 0x21b40bb884c8067 0xce238803280d7 0x16341c98b6119d1 0x19543a7409f8bbe)))) (q (q (q (w 0x3e62838814817f 0x292084c12d0005 0x434384412b8902 0x13d449c4143805a) (w 0x4ac0ec8331032e 0x4ae0be8367005a 0x4240b2ccad078d 0x4ac321803301b6)) (q (w 0x1204261840f154a 0x24e41c38942834f 0x2fc68541c1805a 0xc1c987e312f6) (w 0x36c09581a70382 0x23020e2c6430066 0x1b644c587ab09e2 0x104c3ee87d10fb2))) (q (q (w 0x201417f84d1017e 0x64c6858d411276 0x1b40e28511032e 0x7042c586550006) (w 0xcc06d812b034e 0xce0d389b10c86 0x21d46758d71101d 0x6240be8193023e)) (q (w 0xb44a984310bbe 0x406d8d9d0dd6 0x28a019c0330c86 0x1ddc65685290966) (w 0x319415787e900ae 0x47403b8003081e 0x33ac4a985df0182 0x1bac213817d10ea)))))) (q (q (q (q (q (w 0xb46ce8033124e 0x2fe56380da8147 0x1bac01689530c86 0x245c33d412b8146) (w 0x7061038376834f 0x19e42ec82690421 0x30940e78d7e838b 0x71433e83150612)) (q (w 0x70422580df0ae6 0x301c0d3829709da 0xb403b800302fa 0x185434880a3023a) (w 0x4240958d7d0c32 0x13ec05180be80ef 0x4ac09b891b0c86 0x49203bc03300ee))) (q (q (w 0x32b42d580db0f22 0x4b4321803309f6 0x141c6ca40a38006 0x21942c0840f0caa) (w 0x247403b85c502fa 0xcc32184fb0146 0xce0198339144e 0x25ec39581891095)) (q (w 0x59428383930fc6 0xc56380db195a 0x28e03b85c50c86 0x2fe6568b6b126d) (w 0x1dc2e28197126d 0x21842868a9881bf 0x177c4c58c450726 0x19b4588828e824b)))) (q (q (q (w 0xbfc685412b8c6a 0x4943e886fd0256 0x18641ae8271035e 0x36c06f879b0c2e) (w 0x172c2e680a3017e 0x1b42d985c30b8a 0x195401986430006 0x103c68540a380ee)) (q (w 0x19ac17f858b0bf2 0x1dc31a87d10f4a 0x321c23140bf8006 0x36c31f8165084e) (w 0xcc32189b10a02 0x262c1c984f91472 0x19542ef80a3017e 0x262c622833100ee))) (q (q (w 0x1dc32a80a3017e 0xeda019c1090bbe 0x1cac3e8898b12f2 0xcc01680770006) (w 0x57c019802d0d86 0xa019c02d0066 0x205400140778566 0x24fc208818910a6)) (q (w 0x64c019880d032e 0x155c0a040a389f2 0x15c3cf825503fa 0xcc415785df0b16) (w 0x21cc00183b506ee 0x65c49f841102fa 0x13e40c98033101a 0xa2c223851d017f))))) (q (q (q (q (w 0xfdc02780a312ba 0x16a44a8819702fa 0x2fc51d404f8066 0x5f402883fd0a3a) (w 0x624429881512ba 0x20340cb893f0822 0x44c00184f90326 0xd2434040518066)) (q (w 0x21bc45540a38cf6 0x28c2e185df0b16 0x33044da8578817f 0x1440e880bf0966) (w 0x197c198881512ba 0x214c00184f9009e 0x21cc2d489510312 0x65c49f841102fa))) (q (q (w 0x44c0c98033101a 0x1461008056809f 0x2fc2a9855903a6 0xa2c22380a31a5a) (w 0xcc428388a112ba 0x13c257876502de 0x21cc406893f0822 0xcc001885312a2)) (q (w 0x64c0c485a902fa 0x13e00182b3032e 0x3112051c4cb1511 0x262c07d89770432) (w 0x1e9c3d2897b1472 0x352c2fc84c7096e 0x195431a85c50a76 0x2fe2c585df081e)))) (q (q (q (w 0x37e2e584c71a95 0x254207dc02d1259 0x2982084c58b0b3a 0x146c0b94125891a) (w 0x4b65a680008257 0x31d209bc02d0e11 0x18cc4284141805a 0x59631981a882bf)) (q (w 0x20b7cbe10001 0x11dc1bd417397f6 0x6a600581ec834f 0x13520e0c481069d) (w 0xbcc3d041c58902 0x72e2f584248393 0x9220e7c00b0899 0xd4c09341d388e2))) (q (q (w 0x7662408882824f 0x27e20f0c2410479 0x18cc16541ed8bf6 0x81e300849c8403) (w 0x7d2104c2230a99 0x199c2a041f586aa 0x7c29d89ab05e2 0x1e5c58081eb00ae)) (q (w 0x74c2a1831b0ebe 0x28743ad896f1aca 0x18cc2c2841d08e2 0x15a00fc3670002) (w 0x6fc02b41d384d2 0x7ae1328056837f 0x15a108c26d00ad 0x169c02b42178b56)))))))) (q (q (q (q (q (q (q (w 0x88e13380568433 0x15a0fcc1f900ad 0x1bc02b407180e2 0x1a6034805680df) (w 0x15a0e1c1c300ad 0x77402b41db83b6 0x77e0ef805683bb 0x15a0e3c1c700ad)) (q (w 0x7fc02b41fb83f6 0x7f60fe805683ff 0x16ba02bc20300ad 0xa42af41e783ce) (w 0x2554016894c8407 0x20ac01988ec8467 0x1e6416b4239805a 0x262c16b423d8fd2))) (q (q (w 0x24c59f87a51472 0x8f456183f1074e 0x24e2f0837d0822 0x8c64068a4f0461) (w 0x21ca120c5e10add 0x5be499892502de 0x90e41981a31045 0x92626c84e31715)) (q (w 0x30fa027c13d009d 0x1c40cd424f842e 0x1bc57b40718252 0x94e3828d8a8337) (w 0x86429f81c71629 0x97e51c8ba0838f 0x24a461f82bb042d 0xde404f426588fe)))) (q (q (q (w 0x51c08b84f908d2 0x2cf204fc4270c7e 0x83c6a5426786e6 0x42c2598c9304d3) (w 0x17142c086310bbe 0x33c1cf8d9484db 0x64494814709f2 0x160432a86f308fe)) (q (w 0x24dc13689370b8a 0x26843da426584ca 0x122448d82651282 0xafc49f426591d2) (w 0x9b2132c26504db 0xac41328939005a 0x262c20387b284cb 0xe842fc42739472))) (q (q (w 0x16143c287a5087e 0x109c02742758b8a 0x1dc49f404f800e 0x23a413288270066) (w 0x330466283e280ef 0xdcc2d242659316 0xb0615c80768517 0xea2165c0dd0c79)) (q (w 0x18e448d80e1084e 0x7f40d78d650d5a 0xe7c0e885fd04aa 0x177c4d28bff0732) (w 0x24dc29d863f0c9e 0x24fc0168939049e 0xe7c35242d78582 0x18c41ff85c50732))))) (q (q (q (q (w 0x194410b89370a76 0xb449c85df0d36 0xb8e03b83390cca 0x21a2179c0290ec5) (w 0xdfc10a430982f6 0xc3e1568076842b 0x1f9c14a819f0d15 0xb5c3568797035e)) (q (w 0x99407087851236 0x14ec2c585df0252 0xad4193802d1272 0x24fc31f8077061e) (w 0x70c14e419f8582 0x1b540cf42d781ba 0x5ec43482151252 0x201418782b505ae))) (q (q (w 0x162c03b85df1582 0xb0449f802d1272 0x7440778bfe833f 0x70c14c81fd04de) (w 0x3be07886d501ba 0xa4c00c81db03f9 0x50c077812901ba 0x3be49f802d1272)) (q (w 0x3bc49482150611 0x20140cf85f70446 0xc9c2ef88951582 0xc3c15a82e31282) (w 0xb449c858b00ee 0x1b8a077c2c1127e 0xe7c300865b04fa 0x2cc43b583230732)))) (q (q (q (w 0x28e44c583e305c2 0x14ec19380ef0f4a 0x162c2ef807711fe 0xb0449f802d1272) (w 0x2504179845681df 0xad41718217049e 0xc3c2c580ef126e 0x24fc016893900ee)) (q (w 0xadc03b40ef8582 0x6dc520419f904e 0x362c29e837909f2 0x3bc0cf41b78c7e) (w 0x85615a807681df 0x362a111c42704a5 0xac0134253808a 0xae0208252804f))) (q (q (w 0x1eb409b86d5033d 0x3bc31f80270056 0x9c160893e804f 0x9ec0148298804f) (w 0x1224413402b8de6 0x94e013891b026f 0x3bc12982150279 0x6415a806e84a7)) (q (w 0x1dc243893f0286 0x94c013891b01de 0x9e013891b026e 0x11c448d889f050d) (w 0x3bc09e806f0f5a 0x67c10a80271252 0xab417940ef8a86 0x9ac23882171236)))))) (q (q (q (q (q (w 0x24a40778937033e 0x9e03b8215004e 0x2a9c3f381670ed5 0x4042ef87990f2e) (w 0xcc474837f004e 0x3c401689390a76 0x4f4215801880ef 0x3be0cd812919ce)) (q (w 0x3ba080c033145d 0xbca03bc93700ee 0x38403b80ef842e 0x2d432740778202) (w 0x24da080c2170052 0xcc474810107fe 0x4016893906fe 0x23a415680771236))) (q (q (w 0x2ec02840778066 0xcc3b340bb840a 0xc474407780ee 0x1dc49f82b90566) (w 0x7ec0418018826f 0x1ca20b3c13d00de 0xadc41341fb978e 0x1522129c137042b)) (q (w 0x2dbc31a85d1036a 0x9be31a82fd0ba2 0x10c10e81bf0409 0x224472404383b6) (w 0xb5c3e7877c850f 0x10e02181fe8527 0xb0609e806f0031 0x24a2171c06903f9)))) (q (q (q (w 0x4d41d742f3826e 0xbf61108922826b 0x7f402b80290b59 0xc261b68a3480af) (w 0x15741b086230535 0xa6e17285c30ac6 0x20a2187c2f3104d 0xf6c0f2414b8296)) (q (w 0xa42ae855f0136 0xa520f2c53f0432 0x114c14e431584f2 0x15742af809b07b6) (w 0xc6629f82190052 0x77c03481170109 0x28c421640698722 0x2164bd89cb02be))) (q (q (w 0x9fa04dc6590135 0x20a20afc31101a2 0x16c213fc8eb0006 0xf740708677002a) (w 0xd0e08b838c8637 0x15a08ac1150031 0x1161ca8d2b008a 0x2b202bc1df177d)) (q (w 0x241a056c42701c2 0x14140f443458f72 0x10042f487fc83d3 0x138429543498a0a) (w 0x15721a5c40f091a 0x85c325434f8432 0xd562ba880486a7 0x2acc00787bd0445))))) (q (q (q (q (w 0x18fc01684271416 0x19c299864c801f 0x23d2111c00b0c7e 0xd6647288e90986) (w 0x18fc1568d7d0e31 0xc962ef832486b7 0x20b441980bf1051 0xb415880bf9056)) (q (w 0x1954067435d80da 0xd7449c86eb126e 0x184408b8d8b06f2 0x34c15780c906ee) (w 0x282c559800f09f2 0x12cc21380671b42 0x2c1ad863f005a 0x254c261891e801f))) (q (q (w 0xd76511882281a7 0xd6c00787d30562 0x293c507400f8496 0x190416e435b901a) (w 0x144c28a83fa85bb 0x1361b4804c86db 0x92a1bdc5e70ad5 0xab438c800f16d6)) (q (w 0x2acc027843c801f 0xe1e49284270892 0x23cc00784b30142 0x65c157893f055a) (w 0x28615688f3001e 0x1fec2e480931531 0x4440bd86a5036e 0x1a34308840f0bbe)))) (q (q (q (w 0x2acc27c836106ee 0x239421380671b42 0x12cc26284c90972 0x23a4477802d00da) (w 0x93c475853b0c72 0x47405082390066 0x24e00582ad001e 0x103c0ba844510bd)) (q (w 0x20fc09088e50902 0x47411c84b30126 0x28401982ad11d2 0x1e12049c2af001e) (w 0x195441c827104e6 0x160406086390a76 0x88c4a388eb11ca 0x47411c863f049e))) (q (q (w 0x24c23580330966 0x3e156800f0142 0x1361b486cb0099 0x1082049c00b0439) (w 0x2c2fb40a18016 0x87600583b88243 0x110a111c00b0615 0x2c2b9430b8016)) (q (w 0x19e0058066871b 0x364a005c00b0085 0x19043b789511316 0x23c2838b750a52) (w 0x8fa021c42704ce 0x25bc4c5807f036a 0x1dec3b8876f0dbe 0x18e428383310a52))))))) (q (w 0x66c0788193101a 0x252434b8ce70036 0xe340be88730086 0xe1c213804f052e) (w 0x24444aa800f124a 0x92c20788f310a6 0x87 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8322211925),(1,12953264180),(2,1823994134176776196),(4,227056064151631),(5,70124560519167615516966952),(6,14631420108),(7,118205553811509),(8,124807187431476),(9,563005484933251157),(10,74356870853012241870020660),(11,15348177515266613829700),(12,9798992004),(15,463926292795531286),(17,16979255381),(19,15033172057),(20,125905154768936),(21,959348094355800104),(22,2040039),(23,7748182558004378719778423032987692),(25,16711688345),(27,12101609103439419465735),(29,1013428126947205273),(30,9335047910074916995096),(31,139103523578070),(33,42041865936641039522181998982052880424),(34,74961887246231851682398248),(35,4612231017760954310743),(36,138001326964788),(38,257519336712220040573386653701),(40,1044926384022028328),(43,74357498236005668642414632),(46,103366039601204),(48,3726679202636423659537),(49,13208765033582005379113),(51,1121518367771648213),(52,8523364123394603802664),(53,1035934024012644380),(54,67),(55,84121834528808),(56,554655171869065638311988723752),(57,138548733771828),(58,262472003120918834389696479263),(59,1121519462786007127),(60,12101532535097787621393),(61,954829098210484308),(62,1139534415145148503),(64,74959230689864570450485336),(65,90170222338100),(66,1032511212105847067167311986773),(67,563006585048932437),(68,16980385985),(69,66527433515093),(70,15200639593673986449444),(71,9150553418602596302968),(72,1108007568553951367),(73,12483674284),(74,9076811512392852275335),(75,4280131070491999371312),(76,6896306499370610969426579408715782),(77,70126147101300737210228788),(78,12618099920905955893270),(79,616559127185952785184349544489),(80,106115557081140),(81,309521886338924837562961330205),(82,563005485268795477),(83,32039855016569794759639046),(84,4501442453732426522655),(85,1697914241036189743),(86,968391031631585332),(87,309521886043736398337828691993),(88,8539359940027922518127952668426292),(90,9113736533434378256436),(91,15089819494548301324294),(93,8560325168284608544808),(95,623991301446859397812363632664),(96,138555177050236),(99,105561237168192),(100,136905708314664),(101,229252201406490),(102,84122639949876),(103,549495786166796358),(104,86321663098932),(105,9298194957618987671645),(106,117107988783156),(107,33249297399070480698834992),(108,86321931657268),(109,117658012811350),(110,84122639835188),(111,37783211976013254931120205),(112,117108257234996),(113,9445872513899270996140),(114,4612208495364099522620),(115,117108525670452),(116,117107988668468),(117,126035128867289459990233148),(119,9187509990130280988712),(121,1787965337627713540),(122,126034354072504369630445588),(124,4612122911575264976925),(125,136903559790678),(128,1121522215524139048),(131,963854438668697652),(132,16644882537),(133,120960574332980),(135,2251609936497299083896645445173292),(138,968361341193601156),(140,9335083949870810767524),(141,33249039131141550371373087),(143,1135023664799686749),(144,139100905914420),(146,116558433886297),(147,252565763055637102942576877574),(149,118211392823431),(150,1531271707766267929),(153,117658012532788),(154,262470492037476332793661702193),(155,123155570753623),(156,12544222866020157857817),(157,136353803845657),(158,84121834545192),(159,136353669611545),(160,1121518367436087502),(161,136903627317395),(162,267427088820346116531546497086),(163,1121518367436087431),(164,1040449725516660871),(165,609135416032909696677781872664),(168,136352327729177),(169,111229661861640092584149040),(171,9335174023513430990996),(172,139104932773974),(173,210015110283329),(174,206716307046485),(175,1031430428077113396),(177,959364588171845684),(178,1711436583985127484),(179,1049422835011190824),(180,4501428926437044469782),(181,945894393487067510901983453235),(182,6510272597),(183,9150548947439031615576),(184,15237506052526053187606),(185,5839167519),(188,911231467592125662563314450477),(193,1657385142790397969),(206,4612140929822870700063),(207,123155503644761),(208,1139500876215558196),(209,139102516093015),(210,56631157784663),(211,53332153065494),(212,1040453574142926980),(213,1013428127953821748),(214,1860043827621380134),(216,35062649212482430412914756),(217,7708226811039982191971465247391789),(219,75263565330311552147693630),(221,10773132750418941878276),(222,10773348923201055662084),(223,95118829191208),(224,12101532540046731223110),(225,90718635196456),(226,454916894383292445),(227,1040457422299242536),(228,6567730009708702474301),(229,549496336056885295),(230,463926293265129510),(231,70126147164364874680680500),(233,106114751766568),(235,1612349146718330887),(236,1585335794821480533),(237,96218475716648),(238,127005338427432),(239,127004801294376),(240,14094924818162213330991),(241,1657393387718156329),(242,9298199470571845484584),(243,128108541542441),(244,436897547735916606),(245,106114751782952),(246,6896633329747963785767876806983732),(247,4612231011163414175761),(248,15237474528977929035798),(249,1139528367697559616),(250,115456326906328561176117292),(251,15385147562958430838836),(252,128104984256552),(253,196271214993468),(254,792724804889280552),(255,1044931881714614312),(256,14021056788617948209229),(257,8560320698773867495464),(258,1044931881580167208),(259,881489780646695517812570234948),(260,2211045117290069552543044051877937),(261,20771337604794015790745954374455230493),(262,4612231011163414650909),(263,115154464458373869058433105),(264,106114751537192),(265,563005484463005721),(266,123155503644737),(267,136904835899432),(268,128108608659496),(269,1035953265332461655),(270,113809252466820),(271,13578406986244940406829),(273,783716505653289012),(277,7707625170970856638685789620125724),(278,1153060604707446836),(280,812163624485228349706803396633),(281,8053940326),(282,113945870729691062910599197),(283,138554371514557),(284,136896043286552),(286,1927597822032199750),(287,63477857623782157838011594027330469919),(288,1657384043480408143),(289,5608368711287790272536),(290,30528956037008634526974032),(291,522478036491845691),(292,8302030245798761136152),(293,136349643374645),(294,31133418946815948778643487),(295,136904567349288),(296,3579078226250094059542),(297,123151745474625),(300,3800484194428276711455),(303,15237762766501980201058),(305,752686888506613150203798298633),(306,15237978961274326540350),(307,1031442526463230085),(308,7727907579064015315559030962561116),(309,136354474958935),(310,136354475016217),(311,37783433336941040000999469),(313,8377244297791732624500506713931826),(314,15200680127170144411737),(315,1657381842846064677),(316,12550823988),(317,12013690932),(318,32946955232168386186657838),(319,1026875694917255192),(320,30528955996469639669587993),(321,103065538330643600620863566),(322,33249445004549917437001808),(323,1139534415010627648),(324,4612122915975593631764),(325,8449577176787116400692),(326,56631157776409),(328,136353803845697),(329,58035376006398329739444264),(330,103366039732276),(331,139103053717710),(332,97867541938228),(333,56496895906913079759063109142791561268),(334,103365100077108),(337,206716307021912),(339,8120885333),(340,1022571721747150195846537592895),(352,84122438541352),(353,1008911876090142745),(355,1010273924621897149609019056194),(356,1108007568553976006),(357,1031422181471461428),(358,563003285909930015),(362,495449291633655870),(363,846760851511083048),(364,1139536064412590180),(365,136345415229465),(366,8523395679382683246727),(367,14130701413602044952646),(368,1612345848116297775),(369,6494001601653591040040),(372,37782953658532082238308398),(374,31435871776159290006036548),(376,1603340847884836949),(377,123159664861280),(378,136903560527958),(379,4612122917624928198726),(382,1657381842846195757),(385,262462633392378466706752110620),(386,1585320401255989277),(387,106115557187636),(388,107598678058756990325923917),(389,1040453574142976132),(390,14020088513048594620445),(391,123159664394264),(392,106115556941876),(393,139101174472756),(394,103366643712052),(395,563006585048907836),(396,8523427202929665671208),(397,77682819070744941636558900),(398,139100905775156),(400,196275644375143),(401,210014103412795),(402,4501491999926404120638),(404,287235338153339365326968234004),(409,563005484597239837),(410,563006585048645680),(411,563006585048907817),(413,116558434082905),(416,4501469478079372656720),(417,74357129229057803783757959),(418,126449743429699),(420,463924093839335486),(421,3837359668177186357273),(423,8707903660214080274472),(424,35062907538965853551067172),(425,1153058410315161640),(426,124527624210230653334847553),(427,1116998820997038096),(428,9298167936027263213632),(429,5030394144708540402765142902226969),(430,9298113859840010592280),(431,262474421304676029165612883972),(438,8449622218285445210325),(439,1657381842846343216),(442,14352026303792258015238),(443,125358017388676),(445,309518561423967999809823391788),(448,1585335794821431325),(452,194070715285545),(453,59157542297190888481433202407789592628),(455,74357424376962979915284614),(457,210015110357086),(461,1108007568553459795),(466,9335178527112722612397),(471,15053020595190753755202),(472,136349643120725),(473,8597142120530619564084),(477,1135030266232430748),(478,1585320401457315919),(479,126034354072506568855429156),(480,36876037950912123319763014),(481,1657384043480096785),(485,484581366410975945541715262899996965847076),(486,708130115659372115451963482134),(488,20771337592410081520240228793716146205),(490,7822284264151601283133),(494,990910129816936500),(496,8412674679791175106612),(498,886464203882927368395280736324),(499,4612149942521160179737),(500,7221384601927126756510564241031172),(501,549492487027884063),(505,15053020597939398524959),(506,391859901187743773),(514,15053020599039849799746),(517,1139540462862303411),(518,13577299093589848596497),(523,1040455223410835663),(537,37782732329137192953380944),(539,138548666663033),(540,12544200349672429617172),(543,1603350193733673028),(544,287231408959931151598462992404),(546,463924093839343647),(553,1067465274826399796),(558,136353803870233),(559,29319919527920164951080982),(560,25636487227),(562,122060220711062),(565,1843241),(583,954846692007223385),(586,64383048216109430539526196),(587,1589900967972503632),(588,1031448024021835924),(589,1135024762164027444),(593,4280081520998278733844),(602,10810269462086988431426),(608,563005485067501599),(621,1004371443159105567),(623,121510330744989),(629,1117016412914647056),(631,15237537586520611676198),(632,14094969864054159048751),(633,83569326497816),(634,563006585048694846),(637,116556286443604),(652,959348643239198744),(655,9298118361792853803060),(658,2352999702804366491168061698736148),(663,1139547059529613432),(664,1139548159779528892),(670,1121518367436087446),(677,107598714970261185723138084),(680,2535588431865492539137347958571030),(682,9445872513349582290996),(685,126454038577217),(696,990909030103982132),(698,1855543526596026385),(707,37783433336942139714289744),(720,959382182505422900),(722,968391031027605556),(724,1040449725516685447),(730,1139494275453984792),(731,1657391190708682832),(734,1585320401054597151),(745,37480722248663321169739820),(747,125357211713636),(749,138554371571884),(761,138552828133500),(776,123160269267102),(777,1585320401323098191),(781,135800693096500),(787,66528238903327),(791,70617752567242752958995143066976354370),(803,4612231009514147192884),(804,116009483796532),(812,124807187562548),(814,1117010369560412188),(816,9150598491986426708088),(824,4612231011163414634527),(825,124805576818740),(838,126456722956352),(843,136354743648361),(844,968361341596360756),(847,138546787024920),(848,1044961021926613044),(849,1787965337157812228),(850,287235338559212775893325447236),(851,1751958533056086060),(854,13134550210374361849892),(855,1112516666678870180),(857,3547445),(858,954848891298914397),(860,3318025),(861,3350793),(862,463918596079534102),(864,1139533865389334624),(867,9445872512250003554356),(870,1117010369560707136),(871,3547417),(873,35062649212482430412464148),(874,8265109703064537825376),(875,15385021453371428806681),(876,3547421),(878,1117009262330716185),(879,3547423),(883,8458230301613315836432163663282228),(884,13134824938198639894629),(885,138555176222816),(887,12544240887017348177940),(888,1135033558256853079),(889,125358620958772),(890,1819512527466643500),(891,1842030525603495980),(893,123615026459538941398024208),(896,14020088513049668231213),(897,869298640253255708),(901,12885336089),(903,3252537),(904,990910129816969268),(905,887312490618208308),(906,869282149457690648),(907,14942340130748496445506),(910,59156568563266547544185103954687098884),(915,3547457),(918,9335065929424986906676),(919,135802303709236),(922,125358553669749),(923,959370085729984564),(924,108312164221061),(926,126035018123768025208995866),(927,14610298737421724516418),(929,106109314777116),(930,2535563671855448907461402672087084),(931,959372834509135924),(932,484589508317823339168043815720832721174574),(933,15532708012996233412658),(945,9187523500929902125108),(946,122060220457095),(948,56825564738566216843952152),(950,135802303840308),(955,3514721),(956,44734867556750793275801652),(959,103364630306868),(960,139102516387892),(961,139098758209588),(967,122060220211335),(968,136904768757953),(970,3449191),(971,3481959),(974,1116998820728602654),(977,684627416702812184),(981,3481969),(994,1032474637598514425730978979908),(998,117110606028852),(999,103364361871412),(1007,563006585048629286),(1016,990909030104014900),(1017,228706539602005),(1018,117657945710678),(1019,13134604257418516668452),(1022,4058720597062909034558),(1037,125357211459684),(1039,12886147193),(1040,116558434082900),(1047,1720442134777831503),(1053,136352327270425),(1056,122060220711091),(1067,1693419988130267223),(1080,1657385142991847469),(1090,262472003526792244406432153644),(1101,35062427820024499074736153),(1107,35062427860559644097486873),(1161,1116972980930379896),(1187,139104932864215),(1195,14020088509751603241019),(1197,1711436585998581852),(1199,32039670540121858879045636),(1202,206716575621208),(1204,210015110283295),(1207,3416421),(1210,3383639),(1212,210015110307871),(1213,3416445),(1215,14020088513050674995245),(1217,37783433323428041827483725),(1218,1071984270166614182),(1219,210014909030462),(1221,3383679),(1222,3137917),(1225,138554371571901),(1226,13134644787616005259300),(1229,1711436586065633372),(1231,9335016377178527694912),(1232,1157562001754161216),(1238,1116958684728524830),(1241,1585320401054195729),(1242,3137889),(1249,84119082500126),(1251,139104932864213),(1252,107598678058756989319151652),(1253,3416405),(1254,12544240882069076066324),(1255,8597047495454515265576),(1256,29319919527920164951179334),(1257,1932097572764876880),(1266,210015110414398),(1268,210014908956737),(1272,2353026940507877405001654595010628),(1274,1139548159443697773),(1277,1720443784045273175),(1280,262470492037476332793191841836),(1281,17181909207),(1284,7748722335223546645038959518269460),(1285,120960709206164),(1286,125354526933057),(1289,126454038601752),(1292,1026904286045216792),(1296,3514709),(1303,123158187999285),(1304,1031448570488528965),(1308,3383655),(1312,196819494412358),(1313,1139533859148005463),(1314,1108007568822427783),(1316,1720563080050171935),(1317,15237433991633413062678),(1319,1116971880478351369),(1322,1711436585662906428),(1333,240188780772721990180415242260),(1336,3449161),(1338,3837359667078882705416),(1341,31435650392710207794348040),(1347,309521886338924840862033125405),(1348,309521886338924839762521620540),(1350,15237506058024618049574),(1352,4501442454832206774334),(1354,105563317248024),(1355,368941194134894876015593128004),(1356,32039854985043497655459884),(1358,105563317149720),(1369,120960574963845),(1371,1585320401054572573),(1372,1026926273861558336),(1374,193520556802073),(1376,1657385142991724561),(1377,3514697),(1378,1585320401457315857),(1379,6913007703),(1384,1026937825042530436),(1386,3547447),(1387,124826092403235885767188519),(1393,107598936367221066481573956),(1401,454916894853079110),(1402,12101519024300046811206),(1406,1139547611433074881),(1407,4058752123909970575408),(1408,3481929),(1410,108202919607636519708975187),(1411,1693421087977439320),(1413,1035911485299957784),(1415,1026926276277772352),(1417,563006585048645692),(1419,4612208486567536721951),(1430,4612122919274195361821),(1432,196819494387791),(1433,105563317805080),(1434,1441187619047702545),(1436,4612172464368661545008),(1439,1657385142991986736),(1448,37782178872765186920652825),(1453,3137893),(1461,136904298913985),(1464,1585320401323098129),(1466,1108003719927685270),(1474,841868142569722708600786780180),(1475,136349643374633),(1481,2353026940507877405001653923905544),(1486,1013415479542808639),(1489,210015110225951),(1491,106109314777112),(1492,13208364209916567281702),(1502,1697924136976580687),(1507,3481957),(1509,74357129229057799958372487),(1512,4612231011163213332542),(1516,126458065182804),(1518,76170591758968490734878868),(1522,9076843046387410083975),(1532,117661972242521),(1535,13208364209916567396390),(1537,210015110357031),(1541,16644571177),(1542,1950094376940568593),(1544,1441187618913247249),(1545,12101532540046932475912),(1552,123705326026768),(1560,9298194926832661831741),(1564,1135032458745126981),(1567,16712007895),(1570,210015110357054),(1576,210013231210558),(1583,4612122919274464084030),(1584,436899197540278334),(1586,210014103674911),(1598,309517956961044677848063270956),(1599,1116979577060335711),(1604,208915598712892),(1607,14020088509750529499195),(1609,208915598712924),(1619,25636356155),(1621,990910129817288852),(1626,108312969494662),(1632,210013633888318),(1636,210014103388219),(1640,31435650401717407049089032),(1641,1711471770639171676),(1643,9335169515514481582200),(1644,74357719596934553157623974),(1647,8301899608416768942144),(1651,1026937827122905220),(1654,74357129229057800495366290),(1655,262471398990104467994314973190),(1656,8412697199442405212308),(1658,14942340134597927993410),(1659,14610298741271156064322),(1679,4501501003276764282968),(1680,194072191680574),(1686,130307430326404),(1692,12618036865563303231507),(1694,15385039471619571621970),(1697,309521886338974382107604484125),(1701,37783211994028203599167568),(1705,139104933036257),(1719,4058720597063177469983),(1726,139104933036225),(1728,33249297399069381187207216),(1733,1108003720128938134),(1738,4501491999926404235344),(1744,120960709206212),(1745,1585320401457348696),(1760,15827729787694709162006),(1765,1116998820997038110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693879 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c0fa84b50379 0x13e138828f02aa 0xbac0fa8505005d 0x182420f804f05f6) (w 0x1b644e5898b0876 0x1dec3b8876f0d66 0x1104296836906c6 0x1204062863b081e)) (q (w 0x214c4888955001e 0x24fc0218543127e 0x1adc2b28374805f 0x6e410280650b5a) (w 0xe601c8053035e 0x181c17584f104f9 0xe4356828f0a9e 0x184c27e880d0422))) (q (q (w 0x2444228852316e2 0x9c431d824b023a 0x1d344c587570d66 0x272c3b887ab178e) (w 0x2c04609840f15ea 0x31400786ef0ea6 0x12044a483670d2e 0x23cc4298043005e)) (q (w 0xe24291402f927e 0xbe157802e8073 0x92c0be80f910e5 0x24fc4ae840f10a6) (w 0xbe156802f11e6 0xab447981970495 0xde401d402f805e 0x10e283811a8077)))) (q (q (q (w 0x184a027c5070499 0xba029c82f136a 0xab4479824b0312 0x40c07f86a2805f) (w 0x31669081d880ff 0x1dd428284fd0c5d 0x1104194836706c6 0x2fa07cc40f0a5a)) (q (w 0x35f406482b100da 0x2fe017863f005a 0x16e447783270649 0x2fc38540ff8b66) (w 0x40c05f8a948207 0x162c2ca8942817f 0x46e095821c8207 0xb0a05fc2af017d))) (q (q (w 0x209c31f8d7d128e 0x55601780bf128e 0x171464985df04d1 0x40c47588ed02fb) (w 0x247c24480128313 0x32441441939286 0xac44158a1302fa 0x18d431f802d001e)) (q (w 0xbc05f81550dd6 0xdb4271800c82ab 0xb140aa419b8a2a 0x2fe0aa80bf09e6) (w 0x55608e82ad0471 0x362c1bc89d30479 0x1e5c3f38c64836b 0xde40888a4110be))))) (q (q (q (q (w 0xcc31f82c90a7a 0x35bc42f41b98bbe 0x6e427c81b50222 0x177c019863f11d6) (w 0x3c0aa840f055a 0x2fc327857f049e 0x4a20dac02f0c7e 0x10c42f8111152e)) (q (w 0x239455c863b0902 0xcc0aa85df055a 0x103c0a182c1049e 0x6d401780bf001e) (w 0xbc05f8033145e 0x18d415681888087 0x1bac1278033005a 0x10c31f8d530a42))) (q (q (w 0x3e05f802f001e 0xbe10e811316e9 0x37a007c2af001d 0x10e27e8cf5080a) (w 0xde427c82df0725 0x2fe2ef846908ce 0xf020aaca4f0245 0x1a920dac3850a1a)) (q (w 0x33a0dcc3c9078a 0x6f632a83850a1a 0xd3a0dcc3cf0371 0x63c40641f58a7e) (w 0x29243ce418f84c2 0x14ac3b789751316 0x1484135824b0a02 0x23cc0078933081e)))) (q (q (q (w 0x89e0e98092843b 0x872053c0a70361 0x65c49f41b1855a 0xab4479824b0362) (w 0x257404488f2832f 0x15740e985da8363 0xbfc05141d3840a 0x2b1c426421d8c6a)) (q (w 0x936158830e8497 0x92a134cb2d108d 0x23b2125c269165a 0x3c1254269958e) (w 0x872125c197005a 0x24d432a8847081e 0x140412586f0843b 0x3c10e8197005a))) (q (q (w 0x11dc2468824843b 0x157210ec00f043a 0x16d2125c0c90c2e 0x3c0ac8ac70562) (w 0x3c126426b832e 0x3c126821d04d6 0xb41568268843b 0x3c06d81970066)) (q (w 0x3c10e80db026e 0x20b401988ee826f 0x20a401988ea843b 0x208c01988e4849b) (w 0xcc156883e84d7 0xb0615881971022 0x56401189c7050d 0x65c290800f0dd6)))))) (q (q (q (q (q (w 0xb0e06d88248047 0x1424269826f1531 0x5f429d81bd1626 0x85c32a824d019e) (w 0x18d410e806d0ca2 0x3c161837f05fe 0x1a5415781970472 0x65c019802d1426)) (q (w 0x33e09b82b10046 0x177c4c582a91889 0xaa666f81a484df 0x28e44c58c031751) (w 0x6bc12542af8bbe 0xa3c12689cf0b86 0x1f4437e82750cd6 0x18d400782c3055e))) (q (q (w 0x65c11c85df04e2 0x5346e0424b8caa 0xcc458b8105047a 0x92c0bf885f0a1e) (w 0xdfc17f86350552 0x207411c800f0586 0xb4346846b032e 0x33c09b81970562)) (q (w 0x8e15681370046 0xb02067c19d10d9 0x56449a40238046 0x4de13488e8820b) (w 0x1a3c3288217007d 0x6765638238829b 0xc3c1618197055a 0x2072007c00f0562)))) (q (q (q (w 0x3c0c882b10316 0x204a007c2ad0046 0xf02011c85f0066 0x13343a28885070a) (w 0x2e4a019c655083a 0x14ec1b3858500be 0x213442587ef06fe 0x11ec013419788ea)) (q (w 0x93601a80188497 0xe4a007c2b3001d 0x9460940438086 0x146c1a1402580b6) (w 0x9a604488e680b7 0x249a138c3791b15 0x9a449a4275850e 0x89e0f5822684d3))) (q (q (w 0x2502143c0891065 0xef438b428f9486 0xaa655b830519ea 0xab6500827d0819) (w 0x246a134c2691251 0x18341e542b184ea 0xa9c0d182748567 0x90a160c6c104d2)) (q (w 0x144c0cd42438002 0xae40b688e48337 0xac30d802e858b 0xa2c21380e10052) (w 0xc605402b801e 0xbe1ee82970056 0x3c501863f0635 0x1cc007802f0593))))) (q (q (q (q (w 0x68c099402f801e 0xb7e007802f00e6 0x2612077c00f01dd 0x25442ee821903ba) (w 0x140456383270ffa 0x3c090840f08ee 0x24fc272857085d7 0xa6414e80ef05d6)) (q (w 0x3c07080290c92 0x1da077c0db056a 0x23cc0ab8239158e 0xbc16f80db01de) (w 0x474070800300e6 0x2f9400c402f801e 0xf6c4c981d30f9a 0x8640fa81c70406))) (q (q (w 0x3c01486410a7e 0x1de017843680e7 0x118443882a90de9 0x1efc4c585df0156) (w 0x1f1c3d587c90eee 0x86402b40ef881e 0x55e0f5809280af 0xb7e0ef8be500a1)) (q (w 0x3a400c812b052d 0x112175c00f01aa 0x11b41a183a502ae 0x204c27c82eb022e) (w 0x1db421384450682 0x9e430f829d0a32 0xa42078313052a 0x2c1a0abc00f1056)))) (q (q (q (w 0x190c415815701de 0x1e04408882d00da 0x15c007859d0916 0xa7432c876d0a32) (w 0xaf400783130052 0xbc5998287104e 0x1045e5405780ee 0x76c14281fd09f2)) (q (w 0x102c04985c303d6 0x9e430f876d074a 0x3c0148313052a 0x1fd415f80568083) (w 0x15e01780770346 0x15c017824f1061 0x55e074826680ef 0x111402082eb10e5))) (q (q (w 0x109c4a881090bbe 0xa740748913081e 0xa41898737049e 0x2b1c1874041801e) (w 0xbee016882b138e 0xadc15d804111e5 0xbc418895d091a 0x22449f404180ae)) (q (w 0x20c415b804111e6 0x10602b895d005e 0x15940208ac71265 0x2240a8404180ae) (w 0x20c4020893f02a3 0x10602b895d005e 0x1f343b682df1225 0xadc08c88f308a6))))))) (q (q (q (q (q (q (w 0xa410c81f5038e 0xbc418853f170e 0x466007805712ba 0x15c08c804112a1) (w 0x93c56381048083 0x10401689530dd6 0x15e01788330576 0xbc03b82fb0209)) (q (w 0x155203bc0570082 0x10402b83130d22 0x1dc0178a9d001e 0xc4c3b68afc805f) (w 0xadc09b4077801e 0x41403b802d0233 0x271c014824f042e 0x3c017804100ae))) (q (q (w 0x10415d802e8083 0x642508a44805f 0xa2c30d8083001a 0x36070802b07ba) (w 0xae00781331049 0x2b400780290019 0x2ccc418400d801e 0x7f402581288083)) (q (w 0xdcc1178019027a 0x20c2d08279063e 0xa7432482990316 0xa4017866501c2) (w 0x2f943b4404b801e 0xf6c22981d30eda 0x14fc10c81f50406 0x20c4106871480af)))) (q (q (q (w 0x3c0018ba31026 0x7d411b855e815b 0xa401786650432 0x2b1c4a841c7801e) (w 0xbcc0e381370572 0x12c339829d0266 0xc6058029001a 0x2592006c00f01c2)) (q (w 0x12e036848b01de 0x126413d80950f45 0x109c30d829904ce 0x7ac0504095801e) (w 0x1e3c3b2876d03fa 0x66c099c00f0122 0x209c04a85190337 0x1cc2ce882b0096))) (q (q (w 0x20b40178665084e 0x3c01487471022 0xbc33280568097 0x1efa02bc00f0052) (w 0x2c2c0234073855e 0x12c41280571056 0x20c431482bd103e 0x58a006c02f001a)) (q (w 0x3c3a3404784f6 0x15e00781568097 0x31142fc84fd18f9 0x19542ef8341105e) (w 0xcc44d6409580da 0x11a0b1c52102af 0x2f940e94047801e 0x80c0e783db0eda))))) (q (q (q (q (w 0x14fc10c81f5038e 0xa4023802f0cca 0x132c55e41c7801e 0x15c0cd8912839f) (w 0x474246819f0337 0x11c15f82b711e6 0x109c00682bb0052 0x1eac04a419f801e)) (q (w 0x1dd4406825d1316 0x73c0c08d810ede 0x24fc2658081081e 0x73e2ef885312aa) (w 0xbc213819f0336 0x42401480470096 0xadc47981c712a2 0x3c00682bf0576))) (q (q (w 0x69428789ac8337 0x66c499845d158e 0xadc47981c712a2 0x3600682bf0576) (w 0x19143e487770701 0xe3a0cdc6290922 0x27e011809f022a 0x1fc434c811b09bd)) (q (w 0x21b208ac00f084e 0xdc44c940a98152 0x1db430b86af0aba 0x199401482170192) (w 0x326007800d005e 0x1db41a383070015 0x64007864f0ca2 0x85c02388e70d42)))) (q (q (q (w 0x3c0068029049e 0x3c27387f08017 0x46e15a80c8808f 0x3c07383110765) (w 0x27c26582cc833f 0x103c001819f1022 0x18fc5018c3f0d36 0xb0c11c8057084e)) (q (w 0x190c016802f0cca 0x46c0058521001a 0x46c00582bb001e 0x2c08d819c8017) (w 0xaec064400b801a 0xc413400b8016 0x32423588e90576 0x2e007800b0236))) (q (q (w 0x256a006c50f0519 0x1204492402f8536 0x1bc05d40578916 0xae4418409f8032) (w 0x15e00580568177 0x76c09083150125 0x4f41028051045a 0x7740904093801e)) (q (w 0x27c03782d700a2 0x3c04180930032 0x7f40e881ac80df 0x360429682550ede) (w 0x177c193840f098a 0xae44a8892510a6 0x1bc2bf821902ce 0x2c34f81a100ae)))))) (q (q (q (q (q (w 0x148419c869d0052 0xbc52a4093801e 0x1eac0a9800f0c52 0x1f043e389cb12f6) (w 0x1ad4314859d0c8a 0xbe4544402f8016 0x214c3198655081e 0x88c35a802f124a)) (q (w 0x814028825503b6 0xa4041809f027a 0x3c005866503ca 0x323c1048b3e805f) (w 0x1f9c27e897b0f56 0x177c4c380c50fc6 0x103c6a585cb00a6 0x18cc26183270caa))) (q (q (w 0xae4492895512a2 0x15c0f2802f0afe 0x1b400580930cca 0xce460580bb001e) (w 0x3341268098805f 0x15e00780b301ba 0x24e00781071049 0x13c4077822b1889)) (q (w 0xd640f2865511da 0x120c47785210d3e 0x262c3e0897b081e 0x5743e387ab0f7e) (w 0x3c00588e50b3a 0x20fc07788ec818b 0x31403781a10432 0x1b4014859d02ba)))) (q (q (q (w 0xc472848311de 0x1a7415e800f0016 0x3c01785210006 0x1460ed8050818b) (w 0x4ac34f803d0815 0xc440af8043052a 0x1bdc37a85c31026 0x319423088711022)) (q (w 0x2ac4c587ab0b6e 0x1efc3e385df01de 0xc64207815d1056 0x123c03680290b3a) (w 0xbc40e8093105a 0x2c06288230c5a 0x23ca021c2bd001e 0x10c055c8310006))) (q (q (w 0xb12021c00f005e 0x316007800b0006 0x2c062816d1045 0x3c01780ab0086) (w 0x2802021c2bf005f 0x2dc04c40ab84ee 0xde40c6835a8133 0x45c048846909f2)) (q (w 0x449986dd02be 0xc64084876d124a 0xc4c14a86250016 0x316007802912ba) (w 0xc455e84970ac1 0x31442980ed098a 0x9ec2ef844510e6 0x196414a89510212))))) (q (q (q (q (w 0x23cc1898319053a 0x1b7408e8029056e 0x24944ae840f005e 0x2e1c00780430016) (w 0xc6021802f023a 0xd8c306800912bd 0x76453585250ede 0x134499813309f2)) (q (w 0xd431280b30da6 0xc440af8295053a 0x130c319840f0dba 0x24944aa82b711e6) (w 0x73c00780290016 0x2e1c0f289510212 0xc433282b711e6 0xbc08e86dd0086))) (q (q (w 0xbe00785210016 0x93a018c09b0539 0x13ec5638919056a 0x2c13586430016) (w 0x2c0184043805e 0x93c1614031801e 0x10c15a86430002 0xad41a9404d805e)) (q (w 0x1a6c0b682c30c7e 0x199419c86430a42 0x1360178043009a 0x3c01482170061) (w 0x3160b682c28137 0x326007800b0201 0x2d432581f30d35 0x2c0148217049e)))) (q (q (q (w 0x13401785210006 0x18c23240cd801e 0xe43b784f91472 0x5d441f84c50a5a) (w 0x177c22280230222 0x1a3400780030472 0x103c240802d0006 0x25d469c4039801e)) (q (w 0x13fc02c876f014e 0x274417b8a750a5a 0x10741bf83590c66 0xe416181f30002) (w 0x874321800b019a 0xb4001868d0472 0x148420780430902 0xe6007804d005e))) (q (q (w 0x18fc40e8d7d0d3d 0x334c04d4059801e 0x1eac0f1809480c7 0x14b43b7898b0eea) (w 0x8e40168a130986 0x25ec031840f043a 0x18cc261852d0ee2 0x103c005812500b2)) (q (w 0x10c0268039018a 0xadc01cc02f0c86 0xd8436b87708087 0x97a026c563157a) (w 0x28c0ff876f0c06 0x28442281eb0702 0x103c2c582e50622 0x2f6432a848d0136)))))))) (q (q (q (q (q (q (q (w 0xa410b8077124e 0x190c00584fb005a 0x2c47282bb001e 0xc4418e869a80b3) (w 0x19d40264063801e 0x18c41f869b098a 0x13bc3b7404d8a42 0x2f42c58abd01f2)) (q (w 0x3c2ef84850e06 0x1f6c3bb8abc812b 0x25432a86330cda 0xd1c08f81ff03a2) (w 0x1484031804d00ee 0xd4c04d82e500b2 0x2c10b8029016a 0x1954051404d801e))) (q (q (w 0x103c4a9884d0c66 0x13447680770622 0xa410b809b05ca 0x10c02c8485005a) (w 0x3c01c806d005e 0x2492017c0390576 0x3c16740398572 0x13600782948087)) (q (w 0xa7202cc00f00b9 0x3c073405d801e 0x25600780d480ef 0x6ea050c00f01d1) (w 0x3c18940a7801e 0x316007831c817b 0x482066c00f0b49 0x3c0f640d5801e)))) (q (q (q (w 0x39e007865881bb 0x1b1a074c00f0ce5 0x3c1c540ed801e 0x41e00786e68203) (w 0x1c4208dc00f0de5 0x3c3894121801e 0x54e00783dc8267 0x1d8a0c6c00f0e5d)) (q (w 0x3c3b6419f801e 0x6ee0078646835b 0x1dfa0e3c00f0ef1 0x3c18141cf801e) (w 0x2d600780b483a7 0x1e0a0d0c00f0341 0x3c0d541d9801e 0x76e00787808357))) (q (q (w 0x12520f1c00f07c1 0x3c3e641eb801e 0x7ce007871c83db 0x19220fec00f0a31) (w 0x3c34f4203801e 0x826007849a840b 0x1fc2106c00f0a3d 0x3c396421d801e)) (q (w 0x36600780d88447 0x42a070c00f01c1 0x3c188410b801e 0x34600780d08457) (w 0x186a0fbc00f03ed 0x3c014422d801e 0xe00780028053 0x1f3a058c00f0161))))) (q (q (q (q (w 0x3c008422f801e 0x12600780488023 0x70a00ac00f0029 0x3c0df41c3801e) (w 0x20e0078082837f 0xb5a0b3c00f02cd 0x3c1494237801e 0x95600782ca849b)) (q (w 0x9fa0f2c00f03c9 0x3c022425d801e 0x3e007815e808b 0x27c06a813d00a1) (w 0x14601480830062 0x93c04fc2b9127d 0x19d4018413d91d2 0xa40fa821900de))) (q (q (w 0x21d4044885e8063 0x23b401686cc82bf 0x866115805883eb 0xad401780030279) (w 0xbc413800311d2 0x9b212fc2b7027b 0x97c47480bd0136 0x250415d813d005e)) (q (w 0x4f212fc13d005e 0x2a343e84267857e 0x7fc336860d03a2 0x21241a384d116a2) (w 0x18c34d85df0b16 0x85c325893905ca 0x24fc016863f0136 0x4f4013802904ce)))) (q (q (q (w 0xbc48d86330cca 0xaec12f86550016 0xafc1874063827a 0x4f601780630137) (w 0xbc09e80c9127d 0xbc031830f0576 0x2c127803880c7 0x326031800b04ea)) (q (w 0x210408982550031 0x181c2b3837908ca 0x177c660868709f2 0x15b401d815e827b) (w 0x262c09e829f0662 0x23b43df85df1472 0x31c018859d0c8a 0x18b415c8b330106))) (q (q (w 0x18c10280890052 0x262c09e403b8192 0x2b0427540c99472 0x20c2bf80c90f4a) (w 0x177c014824f00a2 0xc44a3883112a2 0x251c41888f3064e 0x18c10280890076)) (q (w 0x1efc5ce80c88063 0xae406388ed0c8a 0xa403180030106 0x2e9a01dc59d0c52) (w 0x262c62280518662 0xae40ae881d0f7e 0x167401d88231056 0xee018802f0016)))))) (q (q (q (q (q (w 0x214c09ec1871019 0x1f443d2830d1582 0xc9c2ef81090192 0x20c49288f312a2) (w 0xa40058003049e 0x93c01d88310caa 0xc433281e50062 0xee15f80318016)) (q (w 0x39a041c15112b9 0x25ec0b2808505ca 0xec0418030810b 0x28c2041c063049e) (w 0x2cc412083a30a72 0x1e54538840306fa 0x3263f387ab0fca 0x177c01781570d0d))) (q (q (w 0x254404182b70caa 0xbe01d824f0062 0x18cc3a282e90365 0x55e0c8885282a3) (w 0x75c1d7809909a2 0x25ec04287950402 0x1f8c3f280c91396 0x18cc15b88f3005e)) (q (w 0xec42ef81090106 0xec492895512a2 0x93c014806d0016 0xbe018811d00c6) (w 0xbc041866503c9 0x1bac4ae402f8016 0xee09780ca8063 0x28240d4408385ce)))) (q (q (q (w 0x6e00d80c306d2 0x12f420f81310e79 0xdba042c65b0a16 0x2dac49240c98806) (w 0x2dac4a840cb91ca 0x11ac017412f91da 0x3ec499402f80c6 0xae09d802a81f7)) (q (w 0x259203ec07d0a5d 0x249448f8bf900e6 0x63c19f40738212 0xc3402e865d05ca) (w 0x20c402180dd064e 0x1cfc387871f0052 0xabc3e8874d0402 0x1b40d285090212))) (q (q (w 0x11c432a841d036a 0x1cc153895512a2 0x2c03e85f303ca 0x18c017846b0056) (w 0x3c0e882e28087 0x1b3435e82110cba 0xadc07e8231025a 0xabc398874d0086)) (q (w 0xa9c238895106fe 0x17cc0f2810900e6 0xbc005802b00fa 0x3e031846b0052) (w 0x3c10b80b50c9d 0x2c031846b0052 0x3e24180268017 0xa647280031045))))) (q (q (q (q (w 0xb0a015c32d1991 0xe4472402f8572 0x18e15b883a8087 0x334088873919cd) (w 0x1ce005842701c2 0x6203ec54b0a9d 0x63204ac0950142 0x4ca05acb7502c2)) (q (w 0x137c05a811302c2 0x3340a980e1084e 0x7742f68cd8816b 0x3a406a82970b5a) (w 0x4cc102806f045a 0x44c08684c1196a 0x1cc43980710a0e 0x3844a4869d016a))) (q (q (w 0x20c40a984b3019a 0xae415b82b50016 0xe604f82910072 0x1a2429485f515c5) (w 0x217c2838c650662 0x1ddc039800b11d6 0x1efc3e4896f1316 0xd840a984b30f82)) (q (w 0xa8a037c81d019a 0x2c3c474806f018e 0x2c47988eb0c56 0xe447288e71076) (w 0x12cc4fa807c8073 0x6840838049035e 0x1be4b780d9018a 0x34f2038c6e503e5)))) (q (q (q (w 0x2a4429387710c12 0x6fc07140738902 0x31406c81a10092 0x81434e82b50016) (w 0x1f649f88310986 0x1cc283817510e5 0xc9c4a4803900fa 0x2c15c8831127e)) (q (w 0x142a2807080fb 0x1544b783bf0f8a 0x29ec3b880c30172 0x18dc2088b7100c2) (w 0x161b38481098a 0x1654002817b1019 0x1314039850710e6 0x20c4605807d10a6))) (q (q (w 0xe44a4832700da 0x15600582b9127e 0x18629589b5194d 0x81202ac2b700a9) (w 0x5740dd87c100de 0x23ac4748b0f1572 0x23cc005881d001e 0x1b92037c0550072)) (q (w 0x8411480a70552 0xefc3e287770dde 0x5743e087c91396 0x23bc4758b0f1572) (w 0x23a441f84c5001e 0x1b40378c0b0016 0x20ec01c805511e6 0x136c409402180aa))))))) (q (q (q (q (q (q (w 0x87408a80910966 0x640ed8205084e 0x8ac0e181ed031a 0x97400180770096) (w 0x204a01cc00b0672 0xc12e862b0c4e 0x1fb202ac00b0672 0xc562806f8302)) (q (w 0x18ac32287c90eee 0x1c6005833904ba 0x6402ec1c300b9 0x1f60f681fd00e7) (w 0x3bc27c82dd1055 0x15450c864500e2 0x81405e807d0916 0x18ac213882d00da))) (q (q (w 0xe4408833904ba 0x1ba02ac00b0006 0xfac4098a1903de 0x15432a84cb0916) (w 0xc41180391022 0x28402e40398016 0xafc01c40558032 0x34403940398042)) (q (w 0x1be03b821880bb 0x209a02ac1ed00a9 0xc01c8071857e 0x81a01cc2bd0042) (w 0x2f434481070966 0x1efc102896f1316 0x57433883670f82 0xc28383311432)))) (q (q (q (w 0x1ce005833904ba 0x2f408084c50e29 0x1f0410289cb12de 0x28640ae83670376) (w 0xce412e80731026 0x8401c800f0006 0x49c4e6400f8016 0x1c415f800e8073)) (q (w 0x24a007c0210006 0xce40078071857e 0x1234418400f8042 0x3c49f80210006) (w 0x130c090892480e7 0x141c1988c5f0966 0xc0417786f680fb 0x1f603e8dca8123))) (q (q (w 0x20343ed877716e1 0x20426581811336 0x19544a4807d10a6 0x1cc005893f12ba) (w 0x1f6010800f1266 0x288400b85df0071 0x1e344b786a513e2 0x18dc34082070b86)) (q (w 0xd9c30486070ca6 0x9140958c7e8073 0x103c01c84b319ae 0x24fc4a486090d2e) (w 0x76c49280031062 0x24cc039805d006a 0x1f405e81d9001e 0xd5a040c00b0042))))) (q (q (q (q (w 0x1a243f487771366 0x24e49f8dcb0662 0x20404985071b95 0x84039800f127e) (w 0x1a2462887488103 0x25bc4c5853901ce 0x19041c881df0afa 0x179c4a887710ede)) (q (w 0x16f40f480610bba 0x1a5c20782d5088a 0x252448880550662 0x24fc4398507017a) (w 0xcc445340938016 0x141c04989250c6e 0x20c449f894910e6 0x24e00588530006))) (q (q (w 0xbac14b818d00b5 0x1794055409f884e 0x170c14285490bce 0x196c103868106ca) (w 0x25bc32986010c0e 0x14ac3ba87ab0ee2 0x2cc0aa40a1881e 0x77c2be80110542)) (q (w 0x1774320839100d2 0x1a241a0868512a2 0x1dbc367898b0142 0x244429580610ef6) (w 0x27c207894912aa 0x48a008c00b00aa 0x28e40798a41073a 0x1e940598cf70d9e)))) (q (q (q (w 0x32ac1b2836b0f62 0x170c69686a50bf2 0x103c32986010d02 0x1a600585df0a76) (w 0x89c02d804508d9 0x9f434082d10c2a 0xb7408b80bd0b86 0x28e414f8bfe808b)) (q (w 0x1142fc83250f4a 0x25442ef80690396 0x13e427e850505ba 0x1a5c207809f0022) (w 0x24442138055000e 0x20c405e894912aa 0x226a008c00b0006 0x249431b840f06ce))) (q (q (w 0x24fc4a480930022 0x1f400188311266 0x204429802100e6 0x20c415d800b001e) (w 0x3e0108003001e 0x3c34d8a0305e9 0xddc08b86108023 0x368403381fd0043)) (q (w 0x2c2138a0b1566 0x1540958812808b 0x12cc33b8297009e 0x20ac0db840f008a) (w 0xadc1648a03005a 0x19dc02a4045864e 0x156501814700ce 0x56202dc00b0bad)))))) (q (q (q (q (q (w 0x9f2022c00f008a 0x196c3b7832f0012 0x14ac3fe828500c2 0x12342ef840f0682) (w 0x114476881d0a76 0x15fc02a84f900b6 0xb461f82c900da 0x26007801102b2)) (q (w 0x11631f80d90029 0x764062805d141a 0x7403240558016 0xeb421c8383003b) (w 0xd8c0e086b90272 0xc8c2fc85d30dea 0x272c4c58a710f56 0x1dc43b787730eea))) (q (q (w 0x14b4130825704b6 0x15442584c51b02 0x177c240858b081e 0x2514475891d1286) (w 0x1560058665005a 0x16e0d780f50fc5 0x12402689870166 0x1654340840b0ca6)) (q (w 0xc8c62881348093 0xf7c3d487e5167e 0x124259803d0162 0xc9c35285c30b8e) (w 0x16541b3840f0bbe 0x314411882d0c6e 0xadc29d812500da 0x3140ec805d008a)))) (q (q (q (w 0x440ac800900aa 0x114016855b001e 0x56406281d900ba 0x13201ec00f0022) (w 0xe4205868700b6 0xebc05b80f90966 0x18dc332834918c2 0x334201cc5df081e)) (q (w 0x1be467a80d704c6 0xcac19786a70dea 0x17242e385c30072 0x18dc20785df0d4a) (w 0x20743468ab90a76 0xf447788ed11ca 0x17401a8045024a 0xb40ec80c500da))) (q (q (w 0x440ac800900aa 0x219201cc00b001e 0x2cc40bd8a010106 0x98412d87951002) (w 0x2bfc0ea87e30fca 0x160429d81cd1982 0x132425c83270bbe 0x9942ba8800807b)) (q (w 0x1362ef811102f6 0x2194283803d009d 0x103c2c08845009a 0xe6c123403d864e) (w 0x20d450084f90222 0x14ec22283490ffa 0x352026c40f0bbe 0x1314024804d0476))))) (q (q (q (q (w 0x171c2e186370966 0xc9c63081450b92 0x98400e404d8902 0x360453d80f90706) (w 0xebc35d804d15e6 0x5142e3834918c2 0xf431b83670902 0x16040368665064e)) (q (w 0x7631f840f0bbe 0xbb406185c706bd 0x131425186a515e6 0x204431b8367038a) (w 0x3fc00e81251046 0x14ec2c085df081e 0x440ac800900aa 0x2a200ec039001e))) (q (q (w 0x1204404860902f6 0x165400281c5098a 0x74415884d123e 0x2402a802d00da) (w 0xe4007801102b2 0x4440944005856e 0x3e422280b310be 0x226c40e8c3f02ce)) (q (w 0x18dc240840f098a 0x1a3455c883f0bbe 0x1447088ed11ca 0xb400480550072) (w 0x3c00881590cca 0x11402e40058016 0x2802004c143018a 0x9643f1837d0076)))) (q (q (q (w 0xaa00ec3271982 0xfcc37b803b0fc6 0xd5200ec5df003a 0x1654088817b04ca) (w 0xae00585df126e 0xb9406a823b0039 0x170c25984bd0092 0xc9c0a285c90b8e)) (q (w 0xf943a680568073 0x1ccc3c9801504ca 0x8dc08380190daa 0x14ec2ca893b004e) (w 0x2c49b83670c6e 0x2143f18986802b 0x35411d801d0cb6 0x21a401c801505ca))) (q (q (w 0x5142e385c90056 0x23fc0138937064e 0x24424800b1276 0x24e416481431236) (w 0x23a410a863f005a 0x3c0088159000a 0x19c1dd8140800b 0x109c03b8ce68013)) (q (w 0x5dc43240118016 0x81200ac4fb088a 0x76005863f0296 0x13f41d782830131) (w 0x130c06f843300a6 0x25144a586550e6a 0xae00585df081e 0x2a641708cc90559))))))))) (q (q (q (q (q (q (q (w 0x141451c898b0f5e 0x33443988ac309fa 0x1724407805f00f2 0x21d435281810b8e) (w 0x18dc052836712b2 0x103c222802b0a76 0x1b42ef8003024a 0x250c00989528057)) (q (w 0x5400e802b01a6 0x40c2078011024a 0x73c02e8007006a 0xc321802d0456) (w 0x1e005800f000a 0x97410286550b0d 0xde41a540118016 0xddc30881171b16))) (q (q (w 0x2acc6d0809506c2 0x13e4213863f1416 0x8f200ac00b0012 0x8343bb811704e2) (w 0x10cc6d1851d17ba 0x5425983bb0942 0x109c31f8011091a 0x46207800909f2)) (q (w 0x19542e286311a85 0x250c4a9884d091a 0x15fc27c80110472 0xce40168c3f0012) (w 0x2c003800f000a 0x8140a5826a8013 0x2c31f80030672 0x252c14088548023)))) (q (q (q (w 0x5600589271872 0x24451c898b03c1 0xe04051876f1b02 0x13f42d983af1096) (w 0x352c029817d01be 0x195420785df0866 0x5439a81930016 0x40c20783450022)) (q (w 0x1c0048125023e 0x3c0028003005a 0x8404a40078016 0x2acc6d08067017e) (w 0x2c31f84271416 0x83c3808a988013 0x5c3528097188a 0x7dc1b384bb0fc6))) (q (q (w 0x6e425980091236 0x177c32a863102fa 0x1bac2c2853b0b8a 0x9c47f893b1272) (w 0x3c0168007126e 0x3c31f8d7d0016 0x1ba40254007800a 0x132c3d3884712de)) (q (w 0x2464207817d0bf2 0x16042ef85c5010e 0x3ec49589290c62 0x190c0028007020a) (w 0x30fa002c00b001e 0x14005802d03ce 0xaec4124007801e 0x190c002800701b6))))) (q (q (q (q (w 0x206c4a44005801e 0x70c0f140078016 0x2c327819f0c32 0x23cc0d188f48013) (w 0x461218830801f 0x43a00ac20912b9 0x347c22f82d30602 0x9442a8898318be)) (q (w 0x18c432a85010996 0x1bc0e18ad0803b 0x86005804b00ee 0x17fc2a383650269) (w 0x3144300860704fa 0x25bc4c587ab13d2 0x179c3b8876f0eea 0xb540f4852b00c2))) (q (q (w 0x255423b840f0b2a 0x140410280070346 0x14007832700da 0x10c002800f056e) (w 0x252a007c0050002 0xae005894905b2 0x724649862503d5 0xc9c3f180e512f6)) (q (w 0x140423c88f302b6 0xd62e286310862 0x2a64644840f05f9 0x12dc263897b0f56) (w 0x23bc3e087c7177a 0xa8c2c98bd1038e 0x1b432a85010572 0x4f201cc5c501c2)))) (q (q (q (w 0x1fa44298777158a 0xe4479815b150e 0x1040038631006a 0x1403186550a02) (w 0x5b40214007801e 0x12003c005000e 0xad409b400f88ee 0x2c016821a806b)) (q (w 0xf656380048073 0x4a43b780f11495 0x2420781670a56 0xc9c01e882b01c2) (w 0x4dc01680050a02 0x3c003802d000a 0x1c01680050232 0xb401a80048013))) (q (q (w 0x1ea004c009000e 0x1c321800502da 0xdac4e440078012 0xfa422d809d004a) (w 0x1dcc4b7897514e2 0x1a5c29587710ede 0x255428080fd081e 0x54125800b0346)) (q (w 0x1422880110056 0x672004c0070006 0x94159400f8672 0xfa422d809d065e) (w 0x25bc4ba8a4b14e2 0x1843b8876f0ee6 0x15fc20781a70a56 0x3b44268afd04a2)))))) (q (q (q (q (q (w 0x253405e869103b6 0x3f456389531286 0x3c016850100da 0x24007824b0016) (w 0x2b2004c007000a 0xa8c2c987bf1316 0xce4418825d08f2 0x66a007c00b0006)) (q (w 0x2c4a4884b0b3a 0x255400e88528023 0x92c0108011057e 0x1c004800f01fa) (w 0x3c15d806d000a 0x3e00280070012 0x105416382210df5 0x7c46ca8b390fa2))) (q (q (w 0x4618b85810396 0x1954280884f109a 0x23200ec5c500da 0x26d42de402183e2) (w 0x84436840f12f2 0x7402581af02ee 0xe431885c51a86 0x3f401686550a02)) (q (w 0x67415d8339033a 0x3c0ce824b0672 0x1c19c80050012 0xc00088208013) (w 0x1c002800100f6 0x27ec11c400f8012 0x1f440e3898b1062 0x11bc1448c930166)))) (q (q (q (w 0xce412e882306ba 0x7600586650006 0x3c00e816d027d 0x8600280070012) (w 0x2c48e83e71285 0x247c19b8010804b 0x3f4036816d1242 0x942e286550a02)) (q (w 0x741258021005a 0x1c19c8009001e 0x94c0024007800a 0x3b43264009800e) (w 0x2447489a1017a 0x141478941127e 0x26a007c00b000e 0x46003800508a2))) (q (q (w 0x2ffc622845515ad 0x28e44c5826f02e2 0x3c3188655004e 0x24e42c085df0a76) (w 0x24dc008893f005a 0x1144003830f01fa 0xf4200ec00b000a 0x6bc0258849097e)) (q (w 0x32243fb81790372 0x1f443c287a51926 0x72c00488e9003a 0x18c432a893b11fe) (w 0x3c00281bd0b8a 0x24e42c085df0a76 0x24dc008893f005a 0x22a004c00b000e))))) (q (q (q (q (w 0x5e4019400f8b26 0x1f443c287a51926 0x9c12381cb003a 0x18dc20e893b11fe) (w 0x177c29d80010caa 0x24fc01689390b02 0x14004891b001e 0x160058007126e)) (q (w 0x1e0d5818b1049 0x25455984d919e1 0x145c16e830b082e 0x20c2004c00b084e) (w 0x3e0c58b330316 0x217a008c53502a5 0x267c102817f1746 0x7622880050006))) (q (q (w 0x114429082c10029 0x204c001885e802b 0x2044001883e8043 0x20b400188ee804b) (w 0x219400f886c804f 0x23cc0018830803f 0x30c442781448057 0x171419c82f907aa)) (q (w 0x9943d281828067 0x187429840358bbe 0x254401cc1a90b52 0x640ca880d006a) (w 0x11ac1178237011e 0x2c34b8949000a 0xf0c064827c806b 0x1c8c04280830f56)))) (q (q (q (w 0x20341308b350e42 0xb9406a823b032a 0x24941938697006a 0xae44a4885310e6) (w 0x3c03682050446 0x2c002817f0672 0x203460687dc806b 0x214c17c81951912)) (q (w 0xd415c83271292 0x2c0028339001e 0xc3201ac02f0176 0x24741938c45131a) (w 0x2c32a884b1286 0x2cd40ca8808807b 0x322458987dd0e4e 0xf419380050066))) (q (q (w 0x1934016818b0022 0x1431f89470182 0xcd419e8b128067 0x10e4158041864e) (w 0xb406080331052 0x1b40178035128e 0xdea017c00b000a 0x27944bf8c9312ae)) (q (w 0x1c7c390898b12f6 0xce2e286310caa 0xba01acb5b087d 0x8dc01c402f856e) (w 0x23aa01cc005049a 0x116005894b0112 0x12635386e1014d 0x4401284d10195))))))) (q (q (q (q (q (q (w 0x280c40e817d0316 0x8e4318858116d6 0xbc002825d0056 0x2dac47540118016) (w 0xe4a025c00b1292 0x368427c8361006a 0x5ac139403580ce 0xbc43c28a391316)) (q (w 0x5f425980350196 0x4bc34685df0a76 0x1954479802d0c7e 0xbc02585c50c62) (w 0x58c27a4035800a 0x5f42598da106c2 0x1402585810c62 0x1f642308150809b))) (q (q (w 0x2f1c00b87a70fc6 0xbc41b381f70976 0x13406582db02fa 0x19542ef85810396) (w 0xbc02585c50c62 0x145b589550022 0x1f8c0a780ea802f 0x13044b4816906c2)) (q (w 0x13e419880f71b42 0x33b442988730cc2 0x6ac08d8009082e 0x171432a8005084e) (w 0x2c34b8641023a 0x104c1988324809b 0x33042308074809f 0x9d418483310bbe)))) (q (q (q (w 0x5fc11182e102be 0x23843158593103e 0x28e429d88f511de 0x1eac10f87bf1316) (w 0xa8c3e0896f0f8e 0x140178045018e 0x1fc01b82aa80a7 0x2ef45c2873f19de)) (q (w 0x183c303860d099e 0x238431585470f8a 0xd9c19880c711de 0x25bc4e587cb15aa) (w 0x1f2456187c1010a 0xde005859302ba 0x9f40248511047d 0x262c00d80370b92))) (q (q (w 0x272c4b780850076 0x57411d87c10f7e 0x31c17280d50662 0xe4012815f04ea) (w 0x207c007817f0446 0x164c321846b057e 0x238400280450c56 0x14c47688f511de)) (q (w 0xafc143401b805e 0x6e00d80050006 0x6c01889470361 0x6e002802f0a42) (w 0x9411a80c70c89 0x190c00282bf001e 0x2384475801b0c52 0x2c0178b0f11de))))) (q (q (q (q (w 0x2c15f825c801f 0x142908050806f 0x10fc1cb8a408073 0x1f8c3f2896f0f2a) (w 0xafc01c8325188a 0x6c2e2800f0caa 0xe601780370b12 0x1b7c07580f10799)) (q (w 0x643f587e30292 0x42c260896906c2 0x92427c83311b42 0x9420b8ced0042) (w 0x1c213811b0012 0x6c2e28005005e 0x1fca003c00b0c82 0x1c014833b03ee))) (q (q (w 0xc00d82bf1056 0xdc2c98039001e 0x84c0ab4003805e 0x5c097804d0196) (w 0x44036803516d6 0xbc00d80030096 0xbc0388003800a 0x6640278802800f)) (q (w 0x3ec2c0818510ce 0x239c2e28655000e 0xbc001892b04d2 0xe00580050a42) (w 0xc00282b90029 0x1d0c40e40078c86 0x9c00e82351746 0x1c00180050a42)))) (q (q (q (w 0x1efc4c5859300da 0x1bc31280468013 0x461998002801f 0xc15f800910ad) (w 0xdc2c980070c52 0x65440340078572 0x212c43582f91822 0x1fac393818b02fe)) (q (w 0x144e380c1188a 0x1c4a4802d1286 0x2c506800b064e 0xc228803e8013) (w 0x2200ac00b000a 0x148400a80310082 0x33a00bc007000a 0x20ac0c5817f1862))) (q (q (w 0x14840188003005a 0x214a00cc007000a 0x5fc0c588730666 0xc400480031062) (w 0x1c0028521002a 0x6c00b80188037 0x2615b80150012 0x15fc17281fb1329)) (q (w 0xd843278059035e 0x113c30c86250406 0x142738077008e 0xc40a68924802b) (w 0x114400285210002 0x1200bc0070006 0x1c41880198316 0x134423880128037)))))) (q (q (q (q (q (w 0x2524492801b0cba 0x5c003800308a2 0x20a2009c00b0012 0x6e00580050316) (w 0x5c00d80190085 0x660098009005a 0xfd459a8c211055 0x247c4268c310066)) (q (w 0x1419380410466 0x5c33280070006 0xb400c803d005a 0x2403680170026) (w 0x26002846b056e 0xc40d889c70561 0xc00285210002 0x444d64001800e))) (q (q (w 0x2c143a540138a42 0x1f443eb82a51472 0x322458983170fbe 0x25240098000802f) (w 0x24479800f10a6 0x3e0058007000a 0x5bc05781770cb9 0x3c492841d08ea)) (q (w 0xac47989490b8a 0x1954003800308a2 0x1e00580090002 0x8c0bf8ba71039) (w 0x97400a80250022 0x2c00080050a42 0x195400b8002801f 0x14ec2c086310bbe)))) (q (q (q (w 0x624105828c8027 0x72c00982ef0602 0x18c400a8581107e 0x1b400188eb11de) (w 0x3c01680010caa 0x5e0058009000e 0x14006818510d5 0xd32006c00b0006)) (q (w 0x6bc0fc87f70642 0x171400982e5035a 0x1e44326800d0c62 0x1400080170d2a) (w 0x3e0048007001e 0x2134008818510d9 0x3c4a188ed002a 0x1c01680090002))) (q (q (w 0x270a007c00b000a 0x20740c580250022 0x412e80050a42 0x5cc5d340158016) (w 0x142908029002a 0x8941a840158006 0x91c05781d30442 0x107423a85df0396)) (q (w 0x17142c0853b0026 0x23ac47788e503ea 0x1cd432a800308a2 0x65c42240138016) (w 0x4400f40178016 0x6440cc8185002e 0x1cd4002800d0b8a 0x36005800301fa))))) (q (w 0x247c109817300d5 0x54009800d1286 0x2c01680010006 0x11ac0048007001e) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h36 h56 h63 h64 h80 h91 h100 h108 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3907,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1039 u92 92),(R u36 Z2016 36),(R u57 Z2915 57)⟩,⟨⟨Z308,Z3988,Z308,Z308⟩,Z1293,(R u36 Z2234 36),(R Z3209 u122 122)⟩,⟨⟨(R u27 Z528 27),Z4086,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1520,(R u63 Z2388 63),Z3568⟩,⟨(R u80 Z811 80),(R u36 Z1774 36),(R u56 Z2648 56),Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3927,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨Z429,Z4006,Z429,Z429⟩,(R u28 (R u27 Z1347 27) 28),(R u101 Z2304 101),Z3318⟩,⟨⟨(R u28 Z579 28),Z4118,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1553,Z2435,Z3615⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1829 36),(R u56 (R u36 Z2666 36) 56),Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3947,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),Z2143,(R u121 Z3039 121)⟩,⟨⟨Z475,Z4028,Z475,Z475⟩,(R u28 Z1405 28),Z2340,Z3412⟩,⟨⟨(R Z666 u69 69),Z4139,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u80 Z1635 80),Z2537,Z3666⟩,⟨Z922,(R u101 Z1901 101),(R u101 (R u85 Z2746 85) 101),Z3859⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3967,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u56 Z1202 56),(R Z2196 u59 59),(R u121 Z3138 121)⟩,⟨⟨Z501,Z4065,Z501,Z501⟩,(R u85 Z1493 85),Z2365,Z3488⟩,⟨(R u80 Z713 80),Z1712,(R Z2592 u122 122),Z3722⟩,⟨Z981,(R u37 Z1959 37),(R u56 Z2812 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1046 21),(R u56 (R u36 Z2023 36) 56),(R u57 Z2924 57)⟩,⟨⟨Z333,Z3992,Z333,Z333⟩,(R u28 Z1300 28),(R u36 Z2238 36),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z534,Z4090,Z534,Z534⟩,Z1530,(R u63 Z2394 63),Z3577⟩,⟨(R u80 Z815 80),Z1791,(R u56 Z2652 56),Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3932,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u121 Z2096 121),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z443 65),Z4012,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1358 27),(R u101 Z2316 101),Z3327⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4124,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u63 Z1563 63),(R (R Z2459 u16 16) u64 64),Z3620⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1842 36),Z2682,Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R (R Z2166 u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z480,Z4035,Z480,Z480⟩,(R u28 Z1411 28),Z2344,Z3433⟩,⟨⟨Z671,Z4145,Z671,Z671⟩,(R u80 Z1648 80),Z2563,Z3680⟩,⟨Z927,(R u37 Z1910 37),(R u56 Z2766 56),Z3863⟩⟩,⟨⟨⟨Z173,Z3972,Z173,Z173⟩,Z1219,(R Z2220 u108 108),(R Z3179 u64 64)⟩,⟨⟨Z505,Z4070,Z505,Z505⟩,Z1504,Z2369,Z3500⟩,⟨(R Z748 u16 16),(R u36 Z1727 36),(R Z2616 u59 59),Z3739⟩,⟨Z990,(R u37 Z1970 37),(R u63 Z2823 63),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u36 Z2029 36),(R u57 Z2928 57)⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,Z1322,(R u36 Z2243 36),Z3303⟩,⟨⟨Z545,Z4097,Z545,Z545⟩,Z1538,(R u63 Z2402 63),Z3586⟩,⟨(R u80 Z819 80),Z1811,(R u36 Z2657 36),Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3937,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),Z2117,(R u57 Z2951 57)⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,(R u28 (R u27 Z1397 27) 28),Z2325,Z3335⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,(R u63 (R u27 Z1572 27) 63),(R u80 Z2465 80),Z3652⟩,⟨Z898,(R u101 Z1889 101),(R (R Z2699 u100 100) u120 120),Z3832⟩⟩,⟨⟨⟨Z139,Z3956,Z139,Z139⟩,(R u85 Z1168 85),Z2170,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,Z1447,Z2348,Z3446⟩,⟨⟨(R Z694 u16 16),Z4151,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u37 (R u1 Z1666 1) 37),Z2577,Z3710⟩,⟨Z936,(R u37 Z1915 37),Z2771,Z3873⟩⟩,⟨⟨⟨Z184,Z3976,Z184,Z184⟩,(R u57 (R u27 Z1239 27) 57),(R u36 Z2225 36),(R Z3184 u64 64)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,Z1512,Z2374,Z3521⟩,⟨(R u80 Z756 80),Z1755,Z2630,Z3759⟩,⟨(R u28 Z1003 28),Z1983,(R (R Z2856 u120 120) u127 127),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3922,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R (R Z2060 u100 100) u120 120),(R u121 Z2937 121)⟩,⟨⟨Z402,Z4002,Z402,Z402⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2284 37),(R Z3313 u127 127)⟩,⟨⟨(R Z559 u91 91),Z4114,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1543,Z2421,Z3598⟩,⟨(R u80 Z823 80),(R u36 Z1820 36),(R u36 Z2661 36),Z3791⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3942,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,Z2139,(R u57 Z2955 57)⟩,⟨⟨Z466,Z4024,Z466,Z466⟩,(R u28 (R u27 Z1401 27) 28),Z2333,Z3357⟩,⟨⟨Z645,Z4134,Z645,Z645⟩,Z1606,Z2488,Z3658⟩,⟨Z903,(R u101 Z1894 101),(R u37 (R u21 Z2720 21) 37),Z3839⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3962,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u56 Z1195 56),(R Z2191 u59 59),(R u57 Z3112 57)⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,Z1470,Z2356,Z3458⟩,⟨⟨(R u80 Z700 80),Z4158,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2586,Z3716⟩,⟨Z959,(R u101 Z1936 101),(R Z2802 u120 120),Z3877⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3982,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1268 121),Z2229,Z3204⟩,⟨⟨(R u27 Z520 27),Z4082,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1516,Z2382,Z3545⟩,⟨(R u80 Z807 80),Z1765,Z2644,Z3763⟩,⟨Z1028,(R u101 Z1996 101),(R (R u56 Z2880 56) u64 64),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3908,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1040 u92 92),(R u56 (R u36 Z2017 36) 56),(R u57 Z2916 57)⟩,⟨⟨Z309,Z3989,Z309,Z309⟩,Z1294,Z2235,(R Z3210 u122 122)⟩,⟨⟨(R u27 Z529 27),Z4087,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1521,Z2389,Z3569⟩,⟨(R u80 Z812 80),(R u36 Z1775 36),Z2649,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3929,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z434 65),Z4007,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 (R u27 Z1349 27) 28),(R u101 Z2310 101),Z3321⟩,⟨⟨(R Z587 u16 16),Z4119,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u63 Z1557 63),(R Z2456 u64 64),Z3617⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1839 36),(R u36 Z2667 36),Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),Z2148,Z3052⟩,⟨⟨Z477,Z4029,Z477,Z477⟩,(R u28 Z1406 28),Z2341,Z3415⟩,⟨⟨(R Z668 u69 69),Z4141,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u80 Z1642 80),Z2541,Z3668⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),Z2753,Z3860⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3968,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1203,(R Z2217 u108 108),(R Z3155 u127 127)⟩,⟨⟨Z502,Z4066,Z502,Z502⟩,Z1496,Z2366,Z3491⟩,⟨Z724,(R u36 Z1723 36),(R Z2593 u122 122),Z3724⟩,⟨(R Z983 u91 91),(R u37 Z1960 37),(R u56 Z2813 56),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2025 56),(R u57 Z2925 57)⟩,⟨⟨Z343,Z3995,Z343,Z343⟩,(R u28 Z1302 28),(R u36 Z2240 36),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z539,Z4092,Z539,Z539⟩,Z1532,(R u63 Z2398 63),Z3578⟩,⟨(R u80 Z816 80),Z1808,(R u56 (R u36 Z2653 36) 56),Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3933,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u121 Z2100 121),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z446 65),Z4013,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2317 101),Z3328⟩,⟨⟨Z618,Z4125,Z618,Z618⟩,(R u63 (R u27 Z1566 27) 63),(R (R Z2460 u16 16) u64 64),Z3642⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1843 36),Z2688,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R (R Z2167 u108 108) u122 122),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z486,Z4036,Z486,Z486⟩,(R u28 Z1413 28),Z2345,Z3436⟩,⟨⟨Z677,Z4146,Z677,Z677⟩,(R u80 Z1652 80),Z2564,Z3686⟩,⟨Z929,(R u37 Z1911 37),(R u56 Z2767 56),Z3864⟩⟩,⟨⟨⟨Z175,Z3973,Z175,Z175⟩,Z1220,(R Z2221 u108 108),(R Z3180 u64 64)⟩,⟨⟨Z506,Z4071,Z506,Z506⟩,Z1506,Z2371,Z3501⟩,⟨(R Z749 u16 16),(R u36 Z1728 36),(R Z2618 u59 59),Z3746⟩,⟨Z992,(R u37 Z1971 37),(R u63 Z2824 63),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3919,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u56 (R u36 Z2030 36) 56),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z359,Z3999,Z359,Z359⟩,Z1331,Z2276,Z3306⟩,⟨⟨Z547,Z4098,Z547,Z547⟩,Z1539,Z2409,Z3587⟩,⟨(R u80 Z820 80),(R Z1813 u100 100),(R u56 Z2658 56),Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),Z2135,(R u57 Z2952 57)⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,(R u28 (R u27 Z1398 27) 28),Z2329,Z3339⟩,⟨⟨(R Z639 u5 5),Z4130,(R Z639 u5 5),(R Z639 u5 5)⟩,(R (R Z1602 u91 91) u127 127),(R u80 Z2471 80),Z3653⟩,⟨Z899,(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z3833⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,Z1180,Z2171,Z3105⟩,⟨⟨Z492,Z4041,Z492,Z492⟩,(R u21 Z1449 21),Z2349,Z3447⟩,⟨⟨(R Z695 u16 16),Z4152,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u37 (R u1 Z1672 1) 37),Z2579,Z3712⟩,⟨(R u27 Z945 27),Z1931,Z2778,Z3874⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3978,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 Z1245 57),Z2226,Z3188⟩,⟨⟨(R u27 Z515 27),Z4076,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1513,Z2375,Z3522⟩,⟨Z763,Z1758,Z2641,Z3760⟩,⟨(R u28 Z1006 28),(R u101 Z1985 101),(R u56 Z2860 56),Z3898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3923,Z35,Z35⟩,(R u85 Z1073 85),Z2064,(R u121 Z2938 121)⟩,⟨⟨Z406,Z4003,Z406,Z406⟩,(R Z1339 u122 122),(R u37 Z2290 37),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R Z564 u91 91),Z4115,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1544,Z2426,Z3602⟩,⟨(R u80 Z827 80),(R u36 Z1821 36),(R u36 Z2663 36),Z3792⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3943,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,Z2140,(R u57 Z2956 57)⟩,⟨⟨Z469,Z4025,Z469,Z469⟩,(R u28 (R u27 Z1402 27) 28),Z2335,Z3359⟩,⟨⟨Z648,Z4135,Z648,Z648⟩,Z1608,(R u57 Z2490 57),Z3661⟩,⟨Z904,(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101),Z3840⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3963,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u56 Z1197 56),(R Z2193 u59 59),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z498,Z4045,Z498,Z498⟩,(R u85 Z1481 85),Z2358,Z3463⟩,⟨⟨(R u80 Z701 80),Z4159,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3718⟩,⟨Z968,(R u101 Z1937 101),(R Z2803 u120 120),Z3878⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3983,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1271 121),Z2230,(R Z3205 u122 122)⟩,⟨⟨Z521,Z4083,Z521,Z521⟩,Z1517,Z2383,Z3551⟩,⟨(R u80 Z808 80),(R u36 Z1770 36),Z2645,Z3764⟩,⟨Z1031,(R u101 Z1998 101),(R (R u56 Z2881 56) u64 64),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1041 u92 92),(R u56 Z2019 56),(R u57 Z2917 57)⟩,⟨⟨Z331,Z3990,Z331,Z331⟩,Z1296,Z2236,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u27 Z531 27),Z4088,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1525,(R u63 Z2390 63),Z3570⟩,⟨(R u80 Z813 80),Z1782,(R u36 Z2650 36),Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z437 65),Z4008,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1352 27),(R u101 Z2311 101),Z3322⟩,⟨⟨Z593,Z4121,Z593,Z593⟩,(R u27 Z1559 27),(R Z2457 u16 16),Z3618⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1840 36),Z2675,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3950,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),Z2152,(R (R Z3073 u59 59) u64 64)⟩,⟨⟨Z478,Z4031,Z478,Z478⟩,(R u28 Z1408 28),Z2342,Z3424⟩,⟨⟨(R Z669 u69 69),Z4142,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u80 Z1646 80),Z2548,Z3670⟩,⟨Z924,(R u37 Z1907 37),(R u56 Z2764 56),Z3861⟩⟩,⟨⟨⟨Z162,Z3970,Z162,Z162⟩,Z1213,(R Z2218 u108 108),Z3158⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,Z1500,Z2367,Z3495⟩,⟨Z737,(R u36 Z1724 36),Z2594,Z3735⟩,⟨(R Z988 u91 91),(R u37 Z1961 37),(R u63 (R u56 Z2814 56) 63),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R u56 Z2027 56),(R u57 Z2926 57)⟩,⟨⟨(R Z348 u69 69),Z3996,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1305,(R u36 Z2241 36),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z542,Z4093,Z542,Z542⟩,Z1533,(R u63 Z2399 63),Z3579⟩,⟨(R u80 Z817 80),Z1809,(R u56 Z2654 56),Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3934,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u121 Z2102 121),(R u57 Z2949 57)⟩,⟨⟨(R u65 Z449 65),Z4014,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 (R u27 Z1395 27) 28),(R u101 Z2320 101),Z3331⟩,⟨⟨Z619,Z4126,Z619,Z619⟩,(R u63 Z1569 63),(R (R Z2461 u16 16) u64 64),Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1844 36),(R (R Z2694 u100 100) u120 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1159 85),(R Z2168 u122 122),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z488,Z4037,Z488,Z488⟩,(R u28 Z1414 28),Z2346,Z3437⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,(R Z1654 u92 92),Z2565,Z3707⟩,⟨Z932,(R u37 Z1912 37),(R u56 Z2768 56),Z3866⟩⟩,⟨⟨⟨Z178,Z3974,Z178,Z178⟩,Z1225,Z2222,(R Z3181 u64 64)⟩,⟨⟨Z507,Z4072,Z507,Z507⟩,Z1507,Z2372,Z3506⟩,⟨(R u80 Z751 80),Z1729,(R Z2619 u59 59),Z3756⟩,⟨(R u28 Z994 28),(R u37 Z1972 37),Z2851,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u56 Z2031 56),(R u121 Z2935 121)⟩,⟨⟨Z366,Z4000,Z366,Z366⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2278 37),Z3309⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,Z1541,Z2413,Z3589⟩,⟨(R u80 Z821 80),(R Z1814 u100 100),(R u56 (R u36 Z2659 36) 56),Z3787⟩⟩,⟨⟨⟨Z88,Z3940,Z88,Z88⟩,(R u85 Z1109 85),Z2136,(R u57 Z2953 57)⟩,⟨⟨Z460,Z4021,Z460,Z460⟩,(R u28 (R u27 Z1399 27) 28),Z2330,Z3341⟩,⟨⟨(R Z642 u5 5),Z4131,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1604 u91 91) u127 127),(R u80 Z2477 80),Z3654⟩,⟨Z901,(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37),Z3835⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3959,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1182,Z2181,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z495,Z4042,Z495,Z495⟩,(R u21 Z1462 21),Z2353,Z3449⟩,⟨⟨(R Z697 u16 16),Z4156,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u37 (R u1 Z1677 1) 37),Z2580,Z3713⟩,⟨(R u27 Z954 27),(R u101 Z1932 101),Z2796,Z3875⟩⟩,⟨⟨⟨Z261,Z3979,Z261,Z261⟩,(R u57 (R u27 Z1248 27) 57),Z2227,Z3199⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,Z1514,Z2377,Z3524⟩,⟨(R u80 Z804 80),(R Z1760 u100 100),Z2642,Z3761⟩,⟨Z1018,(R u101 Z1987 101),(R u56 Z2862 56),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3925,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),Z4004,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2296 37),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,Z1545,(R Z2432 u127 127),Z3613⟩,⟨Z830,(R u36 Z1822 36),(R u56 (R u36 Z2664 36) 56),Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3944,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),Z2141,(R u121 Z3027 121)⟩,⟨⟨Z472,Z4026,Z472,Z472⟩,(R u28 (R u27 Z1403 27) 28),Z2336,Z3372⟩,⟨⟨Z651,Z4136,Z651,Z651⟩,(R u28 Z1617 28),Z2511,Z3663⟩,⟨Z906,(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3964,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u56 Z1198 56),(R Z2194 u59 59),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z499,Z4047,Z499,Z499⟩,(R u85 Z1487 85),Z2361,Z3465⟩,⟨⟨Z703,Z4165,Z703,Z703⟩,(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122),Z3719⟩,⟨Z969,(R u101 Z1939 101),Z2806,Z3879⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3984,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1282 u91 91),(R u36 Z2231 36),(R Z3206 u122 122)⟩,⟨⟨(R u27 Z522 27),Z4084,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1518,(R u63 Z2385 63),Z3563⟩,⟨(R u80 Z809 80),(R u36 Z1771 36),Z2646,Z3767⟩,⟨(R Z1036 u92 92),(R u101 Z1999 101),(R (R u56 Z2884 56) u64 64),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u36 Z2022 36),(R u57 Z2923 57)⟩,⟨⟨Z332,Z3991,Z332,Z332⟩,(R u28 Z1299 28),(R u36 Z2237 36),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u27 Z532 27),Z4089,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1527,(R u63 Z2392 63),Z3574⟩,⟨(R u80 Z814 80),Z1785,Z2651,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3931,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1082 21),(R u121 Z2093 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z441 65),Z4011,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1353 27),(R u101 Z2313 101),Z3325⟩,⟨⟨(R u80 Z596 80),Z4122,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u63 (R u27 Z1560 27) 63),(R (R Z2458 u16 16) u64 64),Z3619⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1841 36),Z2677,Z3827⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3951,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1142 21),(R (R Z2164 u108 108) u122 122),Z3083⟩,⟨⟨Z479,Z4032,Z479,Z479⟩,(R u28 Z1410 28),Z2343,Z3430⟩,⟨⟨(R Z670 u69 69),Z4143,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1647,Z2562,Z3675⟩,⟨Z925,(R u37 Z1908 37),(R u56 Z2765 56),Z3862⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,Z1214,(R Z2219 u108 108),Z3166⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,Z1503,Z2368,Z3496⟩,⟨(R Z747 u16 16),(R u36 Z1726 36),(R Z2615 u59 59),Z3737⟩,⟨Z989,(R u37 Z1969 37),(R u63 (R u56 Z2815 56) 63),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R u56 (R u36 Z2028 36) 56),(R u57 Z2927 57)⟩,⟨⟨(R Z352 u69 69),Z3997,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1313,Z2242,Z3302⟩,⟨⟨Z543,Z4094,Z543,Z543⟩,Z1537,(R u63 Z2401 63),Z3583⟩,⟨(R u80 Z818 80),Z1810,(R u36 Z2655 36),Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),(R u121 Z2106 121),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 (R u27 Z1396 27) 28),(R u101 Z2322 101),Z3333⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,(R u63 (R u27 Z1571 27) 63),Z2464,Z3651⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R (R Z2696 u100 100) u120 120),Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),(R (R Z2169 u108 108) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z489,Z4039,Z489,Z489⟩,(R u28 Z1420 28),Z2347,Z3439⟩,⟨⟨Z681,Z4149,Z681,Z681⟩,Z1659,Z2567,Z3708⟩,⟨Z934,(R u37 Z1913 37),Z2770,Z3868⟩⟩,⟨⟨⟨Z181,Z3975,Z181,Z181⟩,Z1235,Z2224,(R Z3182 u64 64)⟩,⟨⟨Z510,Z4073,Z510,Z510⟩,Z1510,Z2373,Z3517⟩,⟨(R u80 Z754 80),Z1732,(R Z2620 u59 59),Z3758⟩,⟨(R u28 Z1000 28),(R u37 Z1974 37),(R (R Z2853 u120 120) u127 127),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3921,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R (R Z2058 u100 100) u120 120),(R u121 Z2936 121)⟩,⟨⟨(R u80 Z396 80),Z4001,(R u80 Z396 80),(R u80 Z396 80)⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2281 37),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,Z1542,Z2415,Z3591⟩,⟨(R u80 Z822 80),(R u36 Z1819 36),(R u56 Z2660 56),Z3789⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3941,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1111 85),Z2138,(R u57 Z2954 57)⟩,⟨⟨Z463,Z4023,Z463,Z463⟩,(R u28 (R u27 Z1400 27) 28),Z2332,Z3351⟩,⟨⟨(R Z644 u5 5),Z4133,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1605 u91 91) u127 127),(R Z2482 u108 108),Z3656⟩,⟨Z902,(R u101 Z1892 101),(R u37 (R u21 Z2719 21) 37),Z3837⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3961,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u56 Z1191 56),Z2183,(R u57 Z3111 57)⟩,⟨⟨Z496,Z4043,Z496,Z496⟩,(R u21 Z1467 21),Z2354,Z3454⟩,⟨⟨(R u80 Z698 80),Z4157,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2583,Z3715⟩,⟨(R u27 Z956 27),(R u101 Z1934 101),Z2797,Z3876⟩⟩,⟨⟨⟨Z262,Z3981,Z262,Z262⟩,(R u57 (R u27 Z1251 27) 57),(R u36 Z2228 36),Z3200⟩,⟨⟨(R u27 Z518 27),Z4081,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1515,Z2379,Z3525⟩,⟨(R u80 Z806 80),(R Z1761 u100 100),Z2643,Z3762⟩,⟨Z1019,(R u101 Z1995 101),(R u56 Z2865 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z411 1),Z4005,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 (R u27 Z1346 27) 28),Z2299,Z3317⟩,⟨⟨(R u28 Z573 28),Z4117,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1550,(R Z2434 u127 127),Z3614⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1823 36),(R u56 Z2665 56),Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3946,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),Z2142,(R u121 Z3028 121)⟩,⟨⟨Z474,Z4027,Z474,Z474⟩,(R u28 (R u27 Z1404 27) 28),Z2339,Z3410⟩,⟨⟨(R Z665 u69 69),Z4138,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1630 u16 16) u64 64),(R u121 Z2516 121),Z3665⟩,⟨Z920,(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101),Z3858⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3966,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u56 Z1201 56),(R Z2195 u59 59),(R u121 Z3137 121)⟩,⟨⟨Z500,Z4048,Z500,Z500⟩,(R u85 Z1490 85),Z2362,Z3467⟩,⟨Z707,(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122),Z3721⟩,⟨Z972,Z1958,(R u63 (R u56 Z2811 56) 63),Z3880⟩⟩,⟨⟨⟨Z305,Z3987,Z305,Z305⟩,Z1288,(R u36 Z2232 36),(R Z3207 u122 122)⟩,⟨⟨(R u27 Z524 27),Z4085,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1519,Z2387,Z3564⟩,⟨(R u80 Z810 80),(R u36 Z1773 36),Z2647,Z3769⟩,⟨(R Z1037 u92 92),Z2011,(R (R u56 Z2885 56) u64 64),Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
