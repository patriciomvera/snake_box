import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2600543 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929636) (lf 132505178595473) (lf 2072827)) (node (node (lf 112711552966797) (lf 16643981398) (lf 112711552966797) (lf 112711552966797)) (lf 132503030800529) (lf 139103053766869) (lf 3424537)) (node (lf 30238247673863) (lf 16845889723) (lf 1062977070777794724) (lf 3539301)) (node (lf 2080612377) (lf 1630279) (lf 139104127590605) (lf 10469269532))) (node (node (node (lf 11074084997) (lf 12080472116) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 186923151433748) (lf 141304224653501)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 169328347742228) (lf 9298154428528259072156) (lf 3391797)) (node (lf 119307280507029) (lf 139100906021021) (lf 57731273498665) (lf 3539321)) (node (lf 794649) (lf 12175328519692063703106) (lf 16040911055) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 1540282755446259734) (lf 140754267521246)) (node (lf 29139004497941) (lf 105015777091763) (lf 1585320401457348688) (lf 3424585)) (node (lf 120407194837147) (lf 12819325087) (lf 136904835916005) (lf 98965710602256)) (node (lf 95119098552453) (lf 15906513101) (lf 141303419347121) (lf 11274616867))) (node (node (node (lf 92919001325703) (lf 16912449603) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 14698569883) (lf 3162371)) (node (lf 117108525703317) (lf 101717107875993) (lf 15504023779) (lf 3539285)) (node (lf 8117414155484147122316) (lf 1859779) (lf 1941739) (lf 92369177608216)) (node (lf 56627600613383) (lf 14966972615) (lf 991319) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 15771959336) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 132506252353681) (lf 2056379)) (node (node (lf 113809185431687) (lf 15033262176) (lf 113809185431687) (lf 113809185431687)) (lf 1080961228892078224) (lf 139103322218709) (lf 3244315)) (node (lf 100615582834835) (lf 1548349) (lf 131407277777063) (lf 3408241)) (node (lf 253977) (lf 5839052807) (lf 9298240007368016167084) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 1433763) (lf 119311307530437) (lf 1153060609606779068)) (node (node (lf 10134659219) (lf 16643981419) (lf 10134659219) (lf 10134659219)) (lf 103916265447589) (lf 53332690001951) (lf 3522869)) (node (lf 119307280490633) (lf 139100905906333) (lf 7047274537) (lf 3391869)) (node (lf 1351843) (lf 1925325) (lf 8855513644349823500462) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 1597526) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 136904298930329) (lf 137454927200446)) (node (lf 46732801155093) (lf 105015777091735) (lf 141302345490649) (lf 3162443)) (node (lf 981886983952629915) (lf 12819226783) (lf 136904835915945) (lf 9664380944)) (node (lf 125905424130181) (lf 13758931085) (lf 8892402629997261095088) (lf 12214255651))) (node (node (node (lf 92919001391241) (lf 125358553464916) (lf 92919001391241) (lf 92919001391241)) (lf 3288719401) (lf 53332555817045) (lf 3252619)) (node (lf 99516339626117) (lf 136901614280873) (lf 1603340847951945764) (lf 3490139)) (node (lf 4228112407) (lf 6778691653) (lf 1941613) (lf 13087473688)) (node (lf 127005338443943) (lf 14966972559) (lf 712759) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (lf 128104447385737) (lf 1080987069898653840) (lf 208915598770268)) (node (node (lf 113810124955783) (lf 138553498501216) (lf 113810124955783) (lf 113810124955783)) (lf 12550856883) (lf 139103322218653) (lf 3424553)) (node (lf 100615985488019) (lf 4094074925) (lf 1071984270166999238) (lf 3506545)) (node (lf 794655) (lf 126457193447558) (lf 1957999) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 12214517814) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 121510599237781) (lf 17249034431)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 846777897163571364) (lf 123710025097375) (lf 3440961)) (node (lf 972861642219094152) (lf 1564735) (lf 8121032805) (lf 3506557)) (node (lf 1351717) (lf 1794243) (lf 13577312605488242360368) (lf 123155906297886))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 136354476007576) (lf 17249018097)) (node (lf 86321931657363) (lf 855785096552530086) (lf 141302345474257) (lf 3342667)) (node (lf 86322065875085) (lf 499761) (lf 136905372803241) (lf 15771762704)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 2056419) (lf 14227767331))) (node (node (node (lf 756688309946753158) (lf 136353669906516) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695639569) (lf 68725987057749) (lf 3416479)) (node (lf 6641530511650192507012) (lf 1116994424628641944) (lf 130307766132933) (lf 3473761)) (node (lf 122608365592731) (lf 125908377247941) (lf 68726792429645) (lf 125354526933016)) (node (lf 127005875364007) (lf 6510223439) (lf 141303956185273) (lf 16912449571)))) (node (node (node (node (lf 4630683653) (lf 12080300084) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 981901281160872082) (lf 1711436585126035516)) (node (node (lf 927837191354310790) (lf 131956697071716) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482805) (lf 139103053652125) (lf 3162411)) (node (lf 1253401) (lf 8389107741) (lf 1071983720075411622) (lf 3424633)) (node (lf 237585) (lf 1477237857751449608) (lf 132507192058031) (lf 131951865233436))) (node (node (node (lf 4765048839) (lf 12214689846) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 990910679573217428) (lf 16846282975)) (node (lf 1220629) (lf 846777897163456660) (lf 1008928926708908190) (lf 3178821)) (node (lf 972878684850651272) (lf 4228309023) (lf 66528037642281) (lf 85771570872336)) (node (lf 55528894308389) (lf 7315529805) (lf 132507192107185) (lf 15771877406))) (node (node (node (lf 2751602697) (lf 16107044931) (lf 2751602697) (lf 2751602697)) (lf 12819226791) (lf 16846135515) (lf 141304224751841)) (node (lf 117108525670547) (lf 855784546461073558) (lf 1153045214564942040) (lf 3391829)) (node (lf 846763051944411276) (lf 581699) (lf 1117024664621465768) (lf 85772107743256)) (node (lf 1368103) (lf 14027448519) (lf 1859763) (lf 15033172003))) (node (node (node (lf 112709673787525) (lf 15435874390) (lf 112709673787525) (lf 112709673787525)) (lf 132503030849681) (lf 68725718556701) (lf 3547567)) (node (lf 1237015) (lf 12685107379) (lf 1062977070778040516) (lf 3391845)) (node (lf 999886538786652302) (lf 1026937276964839618) (lf 132507057823917) (lf 131951596797976)) (node (lf 8486285992611741450374) (lf 7583965201) (lf 140754200363192) (lf 11274838056))))) (node (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 89464347790445215167578120) (lf 132506252353741) (lf 16980599003)) (node (node (lf 918828891648401540) (lf 16912449622) (lf 918828891648401540) (lf 918828891648401540)) (lf 797232803100295312) (lf 121510733455517) (lf 3473689)) (node (lf 47830433718279) (lf 12550824091) (lf 1892455) (lf 3178861)) (node (lf 253981) (lf 5839118407) (lf 139104127590573) (lf 10940022812))) (node (node (node (lf 13221568645) (lf 15772057652) (lf 13221568645) (lf 13221568645)) (lf 1417379) (lf 186922681532436) (lf 139104127525053)) (node (node (lf 936845489248256140) (lf 136354877866086) (lf 936845489248256140) (lf 936845489248256140)) (lf 1387141674136010772) (lf 1826911) (lf 3424565)) (node (lf 101715094462601) (lf 103915996946589) (lf 7584161895) (lf 3187075)) (node (lf 794641) (lf 1695949) (lf 16040911023) (lf 92369580261406))) (node (node (node (lf 10134610055) (lf 14227767363) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 136904298930389) (lf 140754267521214)) (node (lf 46731190542357) (lf 101717107957927) (lf 123710025212121) (lf 3457353)) (node (lf 102814874558611) (lf 105015642808479) (lf 128108608659625) (lf 100065222246416)) (node (lf 125905692598437) (lf 14027432077) (lf 132507057660081) (lf 11275624488))) (node (node (node (lf 84122371432581) (lf 16913031292) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 16846119067) (lf 3187075)) (node (lf 99516071190661) (lf 136901614297257) (lf 8634112179769926238370) (lf 3359063)) (node (lf 990895282651824268) (lf 1613893) (lf 1958123) (lf 98966247473176)) (node (lf 88859811120685952352403462) (lf 16040714439) (lf 991287) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 101716168335525) (lf 1080987069898670284) (lf 16846119099)) (node (node (lf 96217938927759) (lf 15772418144) (lf 96217938927759) (lf 96217938927759)) (lf 12282405043) (lf 123709890928797) (lf 3211559)) (node (lf 87421443301511) (lf 4094124085) (lf 128108608413863) (lf 3441009)) (node (lf 6509813785) (lf 98531217821735768159698950) (lf 8855504637150434525356) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 121510330785989) (lf 1139548160517701820)) (node (node (lf 14161191059) (lf 16644923512) (lf 14161191059) (lf 14161191059)) (lf 103916265447573) (lf 15101321435) (lf 3522871)) (node (lf 119309428007061) (lf 851282596235411612) (lf 66528037642341) (lf 3416479)) (node (lf 1368227) (lf 1695939) (lf 1974385) (lf 13087522846))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 136354476007636) (lf 17249050873)) (node (lf 46732801187861) (lf 101717107859607) (lf 141302345490641) (lf 3195211)) (node (lf 981886983818403986) (lf 860289795624386718) (lf 136905372803301) (lf 123154966773776)) (node (lf 99517413499013) (lf 15906611405) (lf 9445818464107209818288) (lf 12215148598))) (node (node (node (lf 684626317392527492) (lf 126458065109076) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288703017) (lf 68725718605909) (lf 3293443)) (node (lf 117108525670533) (lf 136901614280857) (lf 1603338648727093284) (lf 3318163)) (node (lf 6375858207) (lf 5704818693) (lf 68727060930661) (lf 116558433779736)) (node (lf 100616656707719) (lf 16040714383) (lf 2039929) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 14698586323) (lf 208915598770236)) (node (node (lf 113811198828687) (lf 126459138850916) (lf 113811198828687) (lf 113811198828687)) (lf 12282388627) (lf 139103053717709) (lf 3457321)) (node (lf 100615985488007) (lf 4094074909) (lf 1071984270166999206) (lf 3539313)) (node (lf 1946361873) (lf 5436399625) (lf 13503516619794991923246) (lf 125354795368476))) (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 119311307415701) (lf 17248936159)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 846777897163571348) (lf 15101321375) (lf 3473729)) (node (lf 972878684850667668) (lf 4228341815) (lf 66527500738601) (lf 3539325)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 13577312604388730732592) (lf 125354929586206))) (node (node (node (lf 22541666164743) (lf 15435874371) (lf 22541666164743) (lf 22541666164743)) (lf 12819243183) (lf 1558297154291458074) (lf 17249018081)) (node (lf 99516071190675) (lf 855785096552530070) (lf 141302345441489) (lf 3178833)) (node (lf 103914386186389) (lf 175926021685296) (lf 1117024664621465828) (lf 131951059927056)) (node (lf 6641602578041397330052) (lf 1695823) (lf 2056403) (lf 14228414548))) (node (node (node (lf 756688309946753156) (lf 138552693194836) (lf 756688309946753156) (lf 756688309946753156)) (lf 7583703057) (lf 53332555767837) (lf 3449251)) (node (lf 7822122132367603810436) (lf 1116994424494424216) (lf 130307766132901) (lf 3490145)) (node (lf 122606218043535) (lf 117111747289221) (lf 110016382146554406048989228) (lf 126454038577176)) (node (lf 127005338427527) (lf 7583965263) (lf 141303956054201) (lf 16912769148)))) (node (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 1744981) (lf 139105067180253)) (node (node (lf 97316510998665) (lf 136354743648356) (lf 97316510998665) (lf 97316510998665)) (lf 33538661720085) (lf 9298167940976811344076) (lf 3244331)) (node (lf 1677893641) (lf 68723570810909) (lf 1908841) (lf 3449251)) (node (lf 6509797393) (lf 1477237857751433224) (lf 16175194319) (lf 136349911810076))) (node (node (node (lf 9597689991) (lf 15772074038) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 972894631594852500) (lf 16846282943)) (node (lf 29138736029715) (lf 1499191) (lf 1843297) (lf 3211591)) (node (lf 10404368998033204142098) (lf 4228243487) (lf 7584161833) (lf 86871082516496)) (node (lf 55528088969221) (lf 7315497029) (lf 141303419363537) (lf 131951999451166))) (node (node (node (lf 2751668233) (lf 16107724912) (lf 2751668233) (lf 2751668233)) (lf 11745419407) (lf 14832853147) (lf 141304224686305)) (node (lf 117110136283283) (lf 101717107974313) (lf 1153045214564942032) (lf 3424597)) (node (lf 990878240020267148) (lf 1614019) (lf 1117024664621449384) (lf 86871619387416)) (node (lf 30239724216359) (lf 14966989007) (lf 1728691) (lf 15033720928))) (node (node (node (lf 95118293082253) (lf 876630) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 123709890978005) (lf 3195149)) (node (lf 30238247673875) (lf 12685107355) (lf 1062977070778040484) (lf 3424613)) (node (lf 999903581552459926) (lf 954875284410613892) (lf 139104396091597) (lf 136349643374616)) (node (lf 1384489) (lf 101553901350691461298487312) (lf 140754200232120) (lf 13087604776))))) (node (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 123709085556881) (lf 16980598971)) (node (node (lf 918828892453707908) (lf 125359358771296) (lf 918828892453707908) (lf 918828892453707908)) (lf 1080961229026328744) (lf 139103053766813) (lf 3490073)) (node (lf 47832447000599) (lf 16845856923) (lf 61029808136231) (lf 3162479)) (node (lf 6509813789) (lf 5302181895) (lf 130307497500845) (lf 92369446043676))) (node (node (node (lf 11074117765) (lf 131953475846196) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 1531274456545656852) (lf 1153060609606910172)) (node (node (lf 936845489248256136) (lf 138553901154406) (lf 936845489248256136) (lf 936845489248256136)) (lf 1387141674136010772) (lf 53332690034775) (lf 3473717)) (node (lf 119307280507017) (lf 139100905971885) (lf 62129454243881) (lf 3219847)) (node (lf 303139) (lf 1679555) (lf 131407143362735) (lf 98966650126366))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 123709622493337) (lf 140754267390142)) (node (lf 29138736029701) (lf 101717107957911) (lf 141302345490653) (lf 3490121)) (node (lf 120407060603027) (lf 12819292335) (lf 136905372803303) (lf 13087408144)) (node (lf 99517145063557) (lf 14832738501) (lf 9445818464107210014928) (lf 12080021539))) (node (node (node (lf 92918464454789) (lf 14227783764) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 9224371956933029675162) (lf 3195139)) (node (lf 117108257235077) (lf 136901614297241) (lf 1876069) (lf 3408215)) (node (lf 1302559) (lf 5704884293) (lf 1925347) (lf 100065759117336)) (node (lf 100617059377319) (lf 13893165199) (lf 843863) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 136350717116456) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 1080978823360118928) (lf 2072701)) (node (node (lf 113810124972175) (lf 131956428636256) (lf 113810124972175) (lf 113810124972175)) (lf 12550840499) (lf 139103322218701) (lf 3227943)) (node (lf 100615985504407) (lf 8389107771) (lf 127008828350631) (lf 3457393)) (node (lf 253969) (lf 127007486173319) (lf 9298240007368015970476) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 117112149942421) (lf 1153060608667254972)) (node (node (lf 10403111059) (lf 16912449643) (lf 10403111059) (lf 10403111059)) (lf 101716973625493) (lf 123710025195679) (lf 3522875)) (node (lf 119309428007049) (lf 1135011022429913260) (lf 7584161893) (lf 3441021)) (node (lf 1466531) (lf 1794255) (lf 13577312605488510992464) (lf 116558836432926))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 123159866671256) (lf 17249050865)) (node (lf 46732801122309) (lf 105015642841255) (lf 123709890961617) (lf 3244363)) (node (lf 981886983952621714) (lf 516157) (lf 132506789388457) (lf 125353990062096)) (node (lf 125906229502117) (lf 14832738445) (lf 9445818464106941382832) (lf 1335363))) (node (node (node (lf 756683911430455428) (lf 15772319828) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288670225) (lf 68725718605853) (lf 3326211)) (node (lf 117110136348821) (lf 136901614182553) (lf 13134568226422339960868) (lf 3408225)) (node (lf 87421577519247) (lf 6778560517) (lf 68727060930637) (lf 10201251864)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 25233924200) (lf 16643981347)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 14295916691) (lf 208915598639164)) (node (node (lf 927837190414786694) (lf 15301697636) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550824083) (lf 121510330736797) (lf 3506473)) (node (lf 711652314142883974) (lf 8389107765) (lf 1044962122311188646) (lf 3252619)) (node (lf 237593) (lf 1477237857751449668) (lf 16175194343) (lf 126454307012636))) (node (node (node (lf 2617434119) (lf 125356540198966) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 121510330671253) (lf 17248936127)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 828761849185206420) (lf 14967070879) (lf 3522881)) (node (lf 7969822186296669536392) (lf 4228341791) (lf 7047258153) (lf 3383707)) (node (lf 55528357437477) (lf 5436448837) (lf 132507192107241) (lf 126454441230366))) (node (node (node (lf 2751537159) (lf 15436636262) (lf 2751537159) (lf 2751537159)) (lf 11879702671) (lf 14967087323) (lf 17248952545)) (node (lf 117108257235091) (lf 828762948696850582) (lf 9445746397716005191888) (lf 3211601)) (node (lf 103914386137229) (lf 1597507) (lf 1080992019110461608) (lf 136349106503696)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 2056371) (lf 704547))) (node (node (node (lf 9887797121271134814221) (lf 15033172054) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 97318524493969) (lf 68725987057693) (lf 3514795)) (node (lf 7822230218758660702340) (lf 1414164371881811994) (lf 128108474179749) (lf 3514795)) (node (lf 122608365592719) (lf 125907840311429) (lf 139104396091621) (lf 10201423896)) (node (lf 127005875298439) (lf 7583965261) (lf 136904835801273) (lf 98967321215016)))) (node (node (node (node (lf 78582687194285503361908741) (lf 125356405981236) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8560118009301034107016) (lf 51132995510293) (lf 139105067180221)) (node (node (lf 792713258540826760) (lf 138553766936676) (lf 792713258540826760) (lf 792713258540826760)) (lf 169328817643556) (lf 8265136760400524181660) (lf 3309867)) (node (lf 1261021641035644936) (lf 103916399665309) (lf 62129454243941) (lf 3473785)) (node (lf 794653) (lf 745549) (lf 16175194287) (lf 138548935098396))) (node (node (node (lf 10134560903) (lf 131953610063926) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 990909030104334484) (lf 16846151871)) (node (lf 46730922074131) (lf 34638307581975) (lf 53332690051153) (lf 3375433)) (node (lf 87421711769747) (lf 105015911309471) (lf 8121032745) (lf 10939924496)) (node (lf 55528894341157) (lf 14027432133) (lf 141303419347177) (lf 136350046027806))) (node (node (node (lf 84122371432583) (lf 16643981379) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 14967070931) (lf 141303956250849)) (node (lf 86321931657349) (lf 101717107974297) (lf 1153045214564909264) (lf 3473749)) (node (lf 990895282651873428) (lf 1630403) (lf 893035) (lf 10200834072)) (node (lf 30239321546759) (lf 16040730831) (lf 137454121795762) (lf 15301640227))) (node (node (node (lf 112710479126669) (lf 1925206) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833321) (lf 139103322218715) (lf 3178773)) (node (lf 47830433718291) (lf 16845873339) (lf 1044961022799544484) (lf 3457381)) (node (lf 999903581552459918) (lf 1026932878448541828) (lf 139104396091565) (lf 138548666662936)) (node (lf 26940786647049) (lf 132506252353743) (lf 136904768684216) (lf 116559507521576))))) (node (node (node (node (node (lf 1335429) (lf 11275165736) (lf 1335429) (lf 1335429)) (lf 10920940892388331929608) (lf 132505178579089) (lf 2056411)) (node (node (lf 87420906365063) (lf 126458870415456) (lf 87420906365063) (lf 87420906365063)) (lf 1080961229026295952) (lf 123709890928845) (lf 3522841)) (node (lf 87421443301523) (lf 9224227824150620029082) (lf 131407277777095) (lf 3211631)) (node (lf 2080579601) (lf 6912925767) (lf 139104127393965) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 136351522422836) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 121510599237843) (lf 1153060609606910140)) (node (node (lf 936845489248239752) (lf 16108052592) (lf 936845489248239752) (lf 936845489248239752)) (lf 101716973740197) (lf 53332690001999) (lf 3506485)) (node (lf 101715094446217) (lf 139100905971869) (lf 66527500754985) (lf 3375485)) (node (lf 319523) (lf 1794253) (lf 16040714415) (lf 100066161770526))) (node (node (node (lf 13355835527) (lf 704579) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 136903762026649) (lf 140753462083774)) (node (lf 46730922074117) (lf 105015777091751) (lf 123710025179345) (lf 3539273)) (node (lf 981871590655615122) (lf 12819292319) (lf 132506789404841) (lf 116557896908816)) (node (lf 125906229469349) (lf 15906480325) (lf 9445818464107210014896) (lf 12080930868))) (node (node (node (lf 92919001325701) (lf 123159530176596) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 1810525) (lf 3227907)) (node (lf 117110136316053) (lf 101716973658265) (lf 1603340847951945796) (lf 3473751)) (node (lf 4228112411) (lf 6778626117) (lf 2056427) (lf 10201096216)) (node (lf 96218610196615) (lf 16040845519) (lf 843831) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 138549740404776) (lf 1597575) (lf 1597575)) (lf 101716168335497) (lf 1080987069898670224) (lf 68726792364093)) (node (node (lf 96217938911367) (lf 136354475212896) (lf 96217938911367) (lf 96217938911367)) (lf 12148170899) (lf 123709890863261) (lf 3408169)) (node (lf 100615582834823) (lf 68723570860085) (lf 131407143297191) (lf 3482023)) (node (lf 6509813777) (lf 113263053914246) (lf 9298226494919463764140) (lf 10469687324))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532067) (lf 121510599237829) (lf 17249034479)) (node (node (lf 12013723795) (lf 16913358972) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 15101321423) (lf 3408193)) (node (lf 828746454143238280) (lf 1135011022429847708) (lf 62129454227497) (lf 3473789)) (node (lf 1859747) (lf 1925327) (lf 13577312605488510992432) (lf 10603905054))) (node (node (node (lf 7305658333200028598407) (lf 15301640259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 136354006204568) (lf 17249050849)) (node (lf 83418980732527781374738436) (lf 105015642742935) (lf 141302345474265) (lf 3293515)) (node (lf 1286173) (lf 516145) (lf 136904835899561) (lf 126453501706256)) (node (lf 125905692565637) (lf 15906480269) (lf 9445818463007429755056) (lf 1597603))) (node (node (node (lf 756688309476966532) (lf 131955623329876) (lf 756688309476966532) (lf 756688309476966532)) (lf 7583703081) (lf 53332555767885) (lf 3350935)) (node (lf 117110136283269) (lf 833265998702641304) (lf 130307766132963) (lf 3440993)) (node (lf 122606218076303) (lf 97926681115943859833552900) (lf 68727060930605) (lf 123155503644696)) (node (lf 127004935774343) (lf 1712209) (lf 141303956185305) (lf 16644333688)))) (node (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 14698569875) (lf 1711436585126035516)) (node (node (lf 927837191354318991) (lf 15772450916) (lf 927837191354318991) (lf 927837191354318991)) (lf 6863008549520194945170) (lf 139103053717661) (lf 3522857)) (node (lf 819742003734659206) (lf 8389107757) (lf 1071984270166769830) (lf 3408249)) (node (lf 6509797401) (lf 1477237857080344584) (lf 132507192058063) (lf 15771861020))) (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 990910679573217476) (lf 17248805055)) (node (lf 7748434236364146507923) (lf 846776247694688404) (lf 14966972575) (lf 3547567)) (node (lf 972878684850667656) (lf 4228309039) (lf 8121098345) (lf 83572547584016)) (node (lf 29139809902597) (lf 6241787981) (lf 141303419363565) (lf 10604077086))) (node (node (node (lf 1677860873) (lf 1925187) (lf 1677860873) (lf 1677860873)) (lf 16040468655) (lf 14832853203) (lf 141304224751857)) (node (lf 99516339626131) (lf 855785096552431766) (lf 1013431976714764496) (lf 3342673)) (node (lf 121508719730829) (lf 565315) (lf 1117020816129425576) (lf 138548129792016)) (node (lf 8412526040113556504708) (lf 7449747535) (lf 1859795) (lf 1335382))) (node (node (node (lf 86321394720901) (lf 15301640278) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849705) (lf 68725718556749) (lf 3522821)) (node (lf 7822230220957683957892) (lf 12819341499) (lf 130307497435301) (lf 3539297)) (node (lf 855771350710796430) (lf 125908377182341) (lf 132507057823949) (lf 15771828248)) (node (lf 6715398561535624495238) (lf 7584096337) (lf 140754200363224) (lf 100066832859176)))) (node (node (node (node (lf 10000343173) (lf 126455917625396) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 186923151433796) (lf 139105067049149)) (node (node (lf 936828446616682632) (lf 15772467302) (lf 936828446616682632) (lf 936828446616682632)) (lf 169328817643540) (lf 9298167940976811278492) (lf 3326251)) (node (lf 84122774184073) (lf 139100906021045) (lf 7047274597) (lf 3506553)) (node (lf 204817) (lf 745551) (lf 132507191861423) (lf 10603487262))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 990910679573102740) (lf 16040845503)) (node (lf 46732801122323) (lf 1396149973036613654) (lf 6510338141) (lf 3408201)) (node (lf 102815008792731) (lf 12819325111) (lf 132506789404901) (lf 92368640737296)) (node (lf 99517413531813) (lf 14832771277) (lf 132507057856721) (lf 138549069316126))) (node (node (node (lf 92918464454791) (lf 16644595832) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 14967070875) (lf 1157563659344281824)) (node (lf 99516339658901) (lf 136901614297269) (lf 1153045214430691536) (lf 3490133)) (node (lf 990895282651873420) (lf 1728707) (lf 909419) (lf 10939990040)) (node (lf 56628540153895) (lf 14027448463) (lf 991335) (lf 15302156388))) (node (node (node (lf 112710479093893) (lf 16107044950) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833297) (lf 123709890977949) (lf 3408153)) (node (lf 47830836387863) (lf 12819325083) (lf 1062975421309026468) (lf 3506533)) (node (lf 999903581552427150) (lf 1026937276495052932) (lf 132507057627309) (lf 86871887822876)) (node (lf 10920688686960707141640) (lf 123709085573265) (lf 1153058409375531192) (lf 11274993704))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3a40e583230571 0x22e614582d2916f 0x22ee07481c50571 0x22f611e823f02b1) (w 0x22fe339872d0c21 0xda429684ed0df6 0x1cac37c48c18ad6 0x20e1e480829187)) (q (w 0x1b8a462c0c9053d 0x110435e86e38e6a 0x1cd639587288d7b 0xf140b048c78dda) (w 0x98c04a41618792 0x232e2ec85129193 0xdf2466c5d30c81 0x10dc21c85750056))) (q (q (w 0x233e20986030c4a 0x56c0b182fb0299 0xac06c801491a3 0x10e2469c4370872) (w 0x235e31288d58ba6 0x5246cc6010c49 0x56246dc0d301c6 0x5246ec13d01ae)) (q (w 0x1c2246fc1070216 0x16b430888e18e6a 0xa4c148814a91c7 0x20a432588d891cb) (w 0x1cac35748e7904e 0x23ae300862891d3 0x23b617382eb1019 0x17da477c3490461)))) (q (q (q (w 0x1c6c35148f18c96 0x23ce1a382d68d47 0xd1c0bb48f583da 0x23e61a382d291ef) (w 0x145247dc72b0db1 0x1bd437948fd83da 0x23a647486a08de7 0x23fe33886a10541)) (q (w 0x209a480c71b0db5 0x240e47687f505da 0x23aa482c6010c4d 0x6fc11849078c9e) (w 0x1e1c073878c9213 0x2044073882e9217 0x243e2ba862c921b 0x1b3a488c5d50c4d))) (q (q (w 0x87c1d0869d0dd6 0x244e0f582d48d9f 0x36c48ac28f0565 0x246606d8014922f) (w 0x1a7a48dc1bf0571 0xb5a34fc21f0cde 0xa4c169491d83d6 0x24861938628923f)) (q (w 0x242c06f80e1102d 0x248e24b84389217 0x8c2492c28b0565 0x1cac3504927846a) (w 0x1fbc42f80149253 0xb84176883e90bf 0x12642bd862c9257 0x24be37a86a6925b))))) (q (q (q (q (w 0x108c15089318dbe 0x1bf438786dc9267 0x24de2758423126b 0xaca49cc1ed0a2d) (w 0xcfc118493b864e 0x24fe2ed843c927b 0x17e24a0c6f50dbd 0xba42fc49438c96)) (q (w 0x6a40d58218928b 0x25262b4862c928f 0x252e358871b0e31 0x18a24a6c5db05a9) (w 0x1a7410f494f88ce 0x254624889208d3b 0xf8422a83c50765 0x11924a9c4dd09be))) (q (q (w 0x173a0a2c417028a 0x5220bc57d04fa 0x1eba3d5c7a10f56 0x25563eb884911be) (w 0x6ac0d682d50f95 0x24ee145893a92af 0xa7c4acc6a30e59 0xc6c4aec61512b7)) (q (w 0x258638d872c92bf 0xa944b1c9590c29 0x2466077891892cb 0xa7a4b3c4750c29) (w 0x258c14e496991d2 0x1c242d94963862a 0x294091817e92d7 0x68c0c887490f5e)))) (q (q (q (w 0x1d8c16f876492db 0xb94175881092df 0x34400a496f92de 0x13ec3b8497181ba) (w 0x1d624b9c5690ad6 0x1cac3474975833a 0x14bc14e82010d42 0x4d24bbc1b904de)) (q (w 0x256414e49798172 0x25ee06e813892b3 0x1d924bec3c70b19 0xb1c324497f8bd2) (w 0x256a4c0c5fd12fe 0x11d421c86150172 0x174c478877d093e 0xe3c1d683e11302))) (q (q (w 0x53c02684bb06ba 0x142c287876d0626 0xe8c1c749818ec6 0x1341ae89811307) (w 0x16cc0d889729303 0xfdc137853b0402 0x261e0c8875a930b 0x1c244c286510ef1)) (q (w 0x185439486710d1e 0x25fc1718761062a 0x119c24b876d0efa 0x6ac1ae85d311a6) (w 0x17f4286804d03b2 0x1d643b1850b0bee 0xf8432448d39302 0xd7417782c7071e)))))) (q (q (q (q (q (w 0x5340ae4981809a 0x262e1ae838e9313 0x7ec4c0498d809a 0x234c28585fd0a1e) (w 0x1d840f6897e91a7 0x10da469c76d11a6 0xe541b1861108ce 0x19cc4b987290d82)) (q (w 0x1c2438581b10ce2 0x9bc1fb89850402 0xab421d49818a76 0x16cc1ca897306c6) (w 0x19cc33a870b0d8a 0x174c4c086910d2a 0x1df41c083e10c92 0x1de429d826f07ee))) (q (q (w 0x7643258651131a 0x7dc12c87610bee 0x6ac2fe82e905be 0x143c28588d3009a) (w 0x1c6c36048d38a1a 0x191c163897e92e7 0x261630086409303 0x1cda4c0c5f31301)) (q (w 0x9042c6498f80b2 0x8724c8c4f909fa 0x264e2c6823b0482 0x1a424cac3250461) (w 0x266638589978e36 0x19224cac31f1329 0x18c4169499b8baa 0x18524cec2930bba)))) (q (q (q (w 0x2686338899f8e52 0xad2463c8c70c29 0xddc4c849099212 0x12a435e83949347) (w 0x1d8407c875b0a76 0xfdc0f6899d0222 0x269618a829c8d7b 0x1ca633887290c25)) (q (w 0x10a400a86bd12fd 0xd744c889a306c6 0x142c02681ab0702 0x10a63bc87770a1a) (w 0x246435ec28b0569 0x8040d881b90ec6 0x16cc38586730d22 0x25fc0f6876104de))) (q (q (w 0x10a43b8856b0a5a 0x19443be877907ee 0xf844c085f90c96 0x234c3b6838f0746) (w 0x1340ec81ab06ba 0x1cda214c50f0a16 0x8ec05086918346 0x8c01684fb0b1a)) (q (w 0x1ddc4c8837b004e 0x1b6439586be91a7 0x14b420f83951233 0x234c3b8898186d2) (w 0x11c4328877907ee 0xe043b5835d0efa 0xe8c1f283d90c96 0x142c026835d071e))))) (q (q (q (q (w 0x13ea469c4290a1a 0xca411849a78b02 0x6e427549a98642 0x19b6337866c9357) (w 0x25f2337c28f016d 0x87427e823b0b82 0x170617481c709f6 0x107a4bec6090bb9)) (q (w 0x524d6c6710db2 0xa442ee49af81ae 0x26ce37984c09363 0x5448ac0d71229) (w 0x6e410048bb9176 0x8c24dbc52f136b 0x6e446049b98522 0x26f61f0898a9377))) (q (q (w 0x10824dfc4fd0ee1 0x26fa4e0c4730196 0x26fe20f836306d2 0x1cb433986db083d) (w 0x13aa4e2c6151387 0x26fa4e3c1b90a6a 0x185439686730db6 0x26fe2f4876c8ce7)) (q (w 0x82c3b183150ce5 0x1dac238850d05d2 0x234c28585f90852 0x19ce1f0838e8853) (w 0x272e16389c98c8e 0xa64026835d05de 0x26fe4df8764939b 0x26fc15d89cd12dd)))) (q (q (q (w 0x142c2fc850f0852 0xb1c4df442991a6 0x26fe30085f90c86 0x234c4df84290ef9) (w 0x2062214c50f0a16 0xc5446248d38bd2 0x1b7c33a86a7137f 0x3242388421139b)) (q (w 0x274618a829e939f 0x274e36f86750d4e 0x20f24eac0c90842 0x20424ebc8350ad6) (w 0x68421449d98bd2 0x173411d85c48853 0x2776339864093b7 0x277e128820d03ed))) (q (q (w 0xa124f0c6090461 0x9bc103420d841a 0x1b1433a869513c7 0x19d629d83f70732) (w 0x1b124f2c56f0c25 0x27a634a89e78dea 0x107a343c6790d0d 0x30c3c349eb86d2)) (q (w 0x27be480872c93db 0x27c639889410841 0x199c00049f38c2a 0x2572334c6690ccf) (w 0x14d41cb49f5862a 0x27e609f817a93ef 0x27da4fdc02d03a5 0xda440e49f780b6))))))) (q (q (q (q (q (q (w 0x27fe1b4883493fb 0x6ac0f889b905a5 0x280e016837e9403 0x1a5a502c28b0561) (w 0x19e435546978cf2 0x281e14780148d57 0xa82504c1e90461 0x19e43544a0b8192)) (q (w 0x1aa60e68a048cf3 0x107a506c2df0d79 0xfdc1ca4a0f86c6 0x1a6e34d821e9423) (w 0x184245fc8bf0db5 0x16c1cb49f193e2 0x285629a88989427 0x8c250bc6cd0741))) (q (q (w 0x281a50cc323063a 0x281e15c82b3038a 0x159c2ea82fd1211 0x1c36387870c9213) (w 0x286e1b4852d0729 0x287632586511165 0x119250fc5d5056d 0x119630384b50282)) (q (w 0x13ea510c3690845 0xb41bd4a238b0a 0x289e46186be944b 0x1a3a514c26f136d) (w 0xa41594a2b9186 0x28be010806e945b 0x13aa518c23d0565 0x1afc37cc6710df2)))) (q (q (q (w 0x1c3c3614a339436 0x27b606489ec8d87 0x272059c0b3052d 0x1dc0b1416f82de) (w 0x28de16f8a04946b 0x28e602d80570e7d 0x13ea51dc2df1171 0x23fc3474a3d8b06)) (q (w 0x23ec33f48ff8372 0x198c3308000947f 0x198e17488ba8cc3 0x26ba45dc5e91081) (w 0x286451b82b30052 0x26724d7c28b05be 0xa400a80ab0152 0x17724ceca370566))) (q (q (w 0x1c3c3494a418162 0xa2c16f899c9487 0x27862b389e0933b 0x282a522c9a10d5d) (w 0x7c44d74a0b834a 0x283c27c49af8356 0x1a0638d8680941f 0x277a523c6010c85)) (q (w 0x3fc3d349df8356 0x292e2f4883c9493 0xa7a526c3e11309 0x1fda338c6710d42) (w 0x17a43ff46a18bd2 0x29461bb84fc949f 0xcba529c99b0565 0x198a52ac24505fa))))) (q (q (q (q (w 0x198e0d581e91432 0x192252bc5e910c9 0x1ec0514a59868e 0x24be497829e94b7) (w 0x10fa52ec5e91105 0xa4c2ee4a5f86ee 0x4f405b4a61882a 0x1922532c0d914c7)) (q (w 0x27841188a678682 0x29ae45d888294d3 0x20a2536c1970f0d 0x29c61758a6f8c96) (w 0x142c22385fd0bee 0x1f42054a738852 0x10a253ac09d014a 0x2943ab4a7194e2))) (q (q (w 0x94433a805100b2 0x6ac0ec81f7101e 0x29e60ce879c94ef 0xd741c08a770cc6) (w 0x1062331ca1d009a 0xbf445c85dd0212 0xacc11e823105ee 0x198c14581f1141a)) (q (w 0xf9453788db0c96 0xe3c1d783ad07b2 0x1341ae81ab14e2 0x198e53984290a1a) (w 0xbac1c78a4d1051 0x1341ae86630bf2 0x198e214850f0a16 0x293637a86ff09d9)))) (q (q (q (w 0xe54537c3f71439 0x28a450e4a718d7e 0xe5436286f50d2a 0x199a539c3690a6a) (w 0x1b3433a871500aa 0x2fc06683a1143a 0x107c211846908de 0x199e538872b0db2)) (q (w 0x1fc4333853b1439 0x25f2333c8ad10c2 0x74c14880050832 0x13e427e85790462) (w 0x227433383631322 0xe040d581d914e6 0x198c14c850d06ba 0x7b4407850b03e2))) (q (q (w 0x199e031809e8cc7 0xeb41d18a6f0cc5 0x1341ae838f07a6 0x198e02c867487a7) (w 0x21ca1e9c64b07a5 0x142c2fc83d30c96 0x17f21e9c42905ca 0x6443df46cd888e)) (q (w 0xf4c1d7838e8db3 0x1341ae82e50d9a 0x102a1e9c4290a16 0xf0e052809d0786) (w 0x26124bec6570b99 0xe3c1f08a1d8c96 0x29ac287804d06ba 0x32c4ae43d387a6)))))) (q (q (q (q (q (w 0xbb43664a6f8636 0xc1418185dc94e3 0x24be49786de94e7 0x199a53bc25b0139) (w 0x26441bd8a7b80ee 0xe8c1ec83e510ee 0x1d241fb838f1436 0x1afc0ce81a30f1e)) (q (w 0x21fc18a899f0e56 0x1341ae838110fa 0x1cae238841b0c1a 0x8dc4cfc2fb0659) (w 0x29f6051816302b6 0x278409782951481 0x94404d820d0462 0x192204dc6510356))) (q (q (w 0x8ac30481f7067e 0x26ec3d1420d8356 0xcb40ae813d0f66 0x26c0528069041a) (w 0x29f403d858d09f2 0x25c453d801506f6 0x194414c860d0356 0x19d43c2409b8836)) (q (w 0x29a24b8c05100d2 0x29404f82510472 0x76404d877f12e2 0x26e0ce84710356) (w 0x5211cc60914cd 0x17a43a1497180ce 0x26ea520c3471377 0x1cec520817f021a)))) (q (q (q (w 0xf641f2849b0136 0xebc1d183ad07c2 0x1341ae8381071e 0x1cac20d860d0976) (w 0x25204dc1a30ca2 0x4f40bc472b84b6 0xf9453d801511be 0x26a46fc3e107b2)) (q (w 0x143421481910a1e 0x237a04dc3d30a16 0x1d4c46fc38f06ba 0x68c04d87990f76) (w 0x1341ae81ab033a 0x26e0c886510852 0x4341a3899b11f1 0x1b3441781910f5a))) (q (q (w 0x26ee214850f0a16 0x1d0c520c0510149 0xe3c1ec86630cea 0x20f40fb87f704b6) (w 0x26ec17282ed13be 0xe040d581d90bd2 0x1944214804d06ba 0xf644b649bb8136)) (q (w 0x7dc12d8259071e 0x1b3417282ed13be 0xd740d589bb10ca 0x26c214850b009a) (w 0x25b618a89768137 0x1341ae86730135 0x26ee0c887ac8137 0x17f2533c2e50bf9))))) (q (q (q (q (w 0x6443d24a6985d6 0x25bc17588d294fb 0x26c2148a7f8232 0x1e1c46f87409503) (w 0x6440ce81a30f4a 0x10a4026835d0356 0x8f4197409b8136 0x28344ce820d11bf)) (q (w 0xd740d589af03da 0x2676287850d009a 0xad410e828f12e1 0x19d4520874692e3) (w 0x1ff4328886f0cc6 0x198e0ec825103d2 0x198c50c819d0f19 0xebc1c083d907ca))) (q (q (w 0x26c026835d071e 0x10a454086cd0356 0x96452946638a16 0x281c159828b03ee) (w 0x230443b46758356 0x17a44ff49af90fe 0x1c6c36d89af083e 0x74432886150e5a)) (q (w 0xad40d88471002a 0x19444c846db91b6 0x1b6c002837b03aa 0x7a40f8899b056a) (w 0x1b34286822104b2 0xf8433a86630612 0x236c1c783af0746 0x2a0404d84290356)))) (q (q (q (w 0x134285850f0c1a 0x10621e9c3d306ba 0xbdc2ee8a010162 0x283411e823105fa) (w 0x14341ae81ab0516 0x8f411b89708cc7 0x242432482f70462 0x19d41e9866303ee)) (q (w 0xe3c1d783ad07c2 0x2a04366809b11b6 0x142c026835d0356 0x17e204dc4290a1e) (w 0x1340d581f705da 0xf4e04d84290a16 0x10a428582e50bf1 0x111c2fb44298136))) (q (q (w 0x19d651284fa8cc7 0x96436dc35d1391 0x13404d842907a6 0x11242fb409b8a1e) (w 0xb9417681f687a7 0x6ac36d82590bf2 0x17a443a4429809a 0x9644e446db9066)) (q (w 0x1341ae81ab03ee 0x266e2f4883492e3 0x27543a049af90ee 0x136c05284670e8e) (w 0x119c26d49c9833e 0x219440c89d5140f 0x1d92512c5e90eda 0xf641f28a251392)))))))) (q (q (q (q (q (q (q (w 0x1b6c221838f07c2 0x180453585f706ba 0x273421146db809a 0x83c36d89dc9393) (w 0x26c4ef8971128a 0x1341ae850f0a16 0x1b6e0c487b0841f 0x32418a895b0c25)) (q (w 0x272c10749718ad6 0x83e287804d06ba 0x17e24e5c5e91065 0x2722107c50b041e) (w 0xb7c2fc49c98192 0x142c214820e939b 0xf1c27d420f8a1e 0x13ea4eec4fd0853))) (q (q (w 0x277e2c6899113f6 0xda44fdc9c30c31 0x236c339899c944b 0x192c026835d0356) (w 0x26c10786531116 0x16cc4cc82068ce7 0x2843a583f900b2 0xb427d85690476)) (q (w 0xdec01180270462 0xf641f28991041a 0xe3c29d83a307c2 0x19cc40d896d110a) (w 0x76417281f10d9a 0x142c026835d0356 0x2244445850f0a1a 0x223413781fb0c96)))) (q (q (q (w 0x83c329809b0ca2 0x26442c68674841b 0xd74223838f0746 0x22144c189de8ce7) (w 0x6ac0ec881b12da 0x2244445804d06ba 0x80233ac88d03f6 0x184c0d887330d2e)) (q (w 0x192418485d5056a 0x22141f0856b14a6 0xbac339838f0a76 0x96433a88db14d2) (w 0x76410681f70442 0x142c026835d0356 0x2244445850f0a1a 0x223413781fb0c96))) (q (q (w 0x83c329809b0ca2 0x25b44c88884841b 0x47405c899d1036 0x2244445850d0a16) (w 0x1a0c1f083a30c96 0xe5c1b186930e1e 0x20cc34a86f50d8a 0x9bc02d82070bd2)) (q (w 0x21d4328888d0a76 0x7641c0820d0ede 0xe3e10786530136 0x3fc3d8834702fd) (w 0x17a4419838f01f2 0x1dbc1f083e510ea 0x26c1078653041a 0x16c08e40ff931a))))) (q (q (q (q (w 0x20040f689ca841b 0x11e453740ff81fe 0x143645f841e871f 0x11e4339c56b06d2) (w 0x194c07f88748ceb 0x184a07fc09b041e 0x6543c8420f8ad6 0x1c6c37d84e68d27)) (q (w 0x184c362c72d0d2b 0xb9408682d2917f 0x260e23c89f291b7 0x26662e683c10b8d) (w 0x81a4cec25b0131 0x27ce29d89df80b6 0x2906008800d0229 0x1082529c0c30f11))) (q (q (w 0x22c0524a6f88f2 0x2a0e22185fa9503 0x2a162a2865d0bf1 0x1504543c4e10a29) (w 0x1400181149513 0x2a3603d81629517 0xe6a547c5a30461 0x258437d4a919232)) (q (w 0xa2c5168a3692c3 0x2a4e2598644945b 0xac254ac36309fd 0x2a5e112828d03aa) (w 0x2a66025804d05a9 0xe5a54dc1b10571 0x8fc0b14a9d944e 0x2a862708512953f)))) (q (q (q (w 0x7e2551c71b0e15 0x176c4a682d304b2 0x2a9e01f8136954b 0x38c09c80210569) (w 0x1bee38d86fa9553 0x108a38dc93509cd 0x123c26f493593fa 0x94408781f89557)) (q (w 0x2ab616882d30356 0x1902557c3810a31 0x293436f4ab18b22 0x25864b086168dbf) (w 0x10fa526c70f0df9 0x15042fe4ab388ce 0x19742a285fe956b 0xacc17b88de956f))) (q (q (w 0x37c15c48df856a 0x1b0655186c09573 0x1641fc839b0b66 0x1c3c37e89c69577) (w 0x1c3e0f882d08dfb 0x2a6a55ec13f060d 0x1240fb4a9b8172 0x189a55fc259059e)) (q (w 0x94c4934ac18aea 0x2b0e0208514924f 0x16ca562c0e70875 0x190a470c61111c2) (w 0x2b2628c8ac78ba2 0xe6a565c5d90561 0x176415a4acd87f2 0x2b461e084de959f)))))) (q (q (q (q (q (w 0x13fa336c66d0001 0x1641cd4ad38476 0x2b5e0fa82d495ab 0x24f256cc08b02fd) (w 0x8ac197493d868a 0x2b760e882b495b7 0x190c56fc25d05a1 0xb52570c601068a)) (q (w 0x2b8e14588b904b2 0x1c62518ca310569 0x9b43a947199546 0xbf42ee4aa384de) (w 0x1ad635b86b495cb 0xd0c16b825b02fd 0x2ba61fc85b295cf 0x29a575c93d1171))) (q (q (w 0x8d41424aed8812 0xa2c570899495df 0x2bce02482d095e3 0x144257ac0cb14dd) (w 0x8c21d4af789c2 0x2bee11d84fa95f3 0x107a57ec10d0265 0x13c431246df8dbe)) (q (w 0x19142ce89e095ff 0x43447c4b018c8e 0x23bc5804b038516 0x13fa11cc5950472) (w 0xd0432248ef8ba2 0x2272582c9e10462 0xa3c08b4b0786d2 0x8fc0ea4b098516)))) (q (q (q (w 0xfac4644b0b804a 0x20e01380829193 0x1caa4cec0451339 0x6ac55f472b808a) (w 0x2c2e0d48b0a957f 0x16a214bc1ad052d 0xd8427145a98ac6 0xde61ad837889c7)) (q (w 0xdea20cc35f0831 0xd6c1be437b86b6 0xdfe1ad837e86fb 0x7e20fbc1ab03ed) (w 0xd741c841f98356 0x162e2b0858a8723 0x16222c6c5610b19 0x15842c745898ac2))) (q (q (w 0x7560d481d48b1f 0x75a0e9c1a903a5 0xd6c50141d78352 0x2ce18180b29407) (w 0x2c0a181c61d14a9 0x6a4493461d85ba 0x15ce2ae8572924f 0xdba0f1c1a703c5)) (q (w 0xd641c5436f86ae 0x164e2af85928717 0x254a516c2df1459 0x15844c9495386b6) (w 0x29561178a969327 0x2aea467c3b1119d 0x19ac0004a9784e2 0x633280008cd7))))) (q (q (q (q (w 0x87a00ec6770039 0x1ab417a421f8d32 0x199636483a085eb 0xe8233bc6cb0741) (w 0x1ba422943a18da2 0x1a1637a868488a7 0x72229c6f508a5 0x1adc17a401d8d6e)) (q (w 0x1a66391870485eb 0x199210fc723043d 0x1c9433d46658e46 0x639280008cf7) (w 0x1a3233bc7250ced 0x1bac335468d8e2a 0xeae1d580148cd7 0x521afc35f0029))) (q (q (w 0xd5400a435b86b6 0xd761ae801486ab 0x521b0c3610029 0xec400a43a5874a) (w 0x1ab63fd80148763 0x5235bc8510029 0x218c00a46c9908a 0x1b4642d80148d97)) (q (w 0x52374c8490029 0x215400a46eb905a 0x1c163b480148deb 0x5238ac84d0029) (w 0x1d1400a4723902a 0x563c580148e4b 0xeca009c0130765 0x241d947458f9e)))) (q (q (q (w 0x3e00783b28013 0x138a1d9c7e70e89 0x6b405944e3835e 0xd563e683548167) (w 0x1ab21b0c1af06c1 0x1f7c35b46ad8f86 0x1b263e986c88d6f 0x1b42365c7f30d95)) (q (w 0x1f5c37446d18fd6 0x1bae3e586ea8dd3 0x1c1237ac7e30de9 0x1f6c38a47058ebe) (w 0x1c8e3e387228e2b 0x52392c73d0e49 0x280416b40158f06 0x1d161d388ce8e7b))) (q (q (w 0x17023b4c53b152d 0x6e415045c18a9e 0x18642b484fe8f17 0x1f9e0dc84ec8f9f) (w 0x1e723fdc1b90539 0x75240ac313062a 0x20b615a8a310042 0x217a422c9290ff5)) (q (w 0x22ac004800f0026 0x213646184e89093 0x2146087810906b5 0x2156087810910bd) (w 0x6e42b589590c25 0x12ac257800e90b7 0x233e122862890c7 0xf1c2e989598b16))))))) (q (q (q (q (q (q (w 0x235c21c843f1403 0xaca55dc489152f 0x17543048a31065e 0x2c3649e82d29607) (w 0x2ba6139856b15d1 0x261432282610695 0x71415a4b0f8c02 0xc643c34b118516)) (q (w 0x25643124b13862a 0x12bc1fe84d492b3 0x10dc1e38958962b 0x2c5e24488d90c02) (w 0x864168833f124d 0x16542a388cb0436 0x1cd41074b1983da 0x2c7657487091637))) (q (q (w 0x2c7e08781090d59 0x2c8608781090e45 0x1654591c1ed0a25 0x94c12f809c964b) (w 0x2ca601482b0964f 0x58a52aca55051a 0x2cb615c8b2b9616 0xe6a597c0c30849)) (q (w 0x18043224b3187ee 0xa412081d49667 0x18a42ea82b10566 0x29541594b358c5a) (w 0xa3455e4a55851a 0x15742af85ae966f 0x69c0d282008abf 0x2cee34387129673)))) (q (q (q (w 0x108a38cc7190bd9 0x226a59ec8fb0172 0x162a59fc5390a5e 0x6c415b4b418796) (w 0x2d1630286289687 0xdf25a3c08702fd 0x18a25a4c3c7005a 0x1b041cd4b4b8796)) (q (w 0x2d3e0778438969b 0xe6a5a8c077014d 0x1f725a9c05b06d2 0x139a5aac1a509d2) (w 0xd5c42788610ad6 0xf24013837c96af 0x2d660768163087a 0xbc25adc357083d))) (q (q (w 0x2d7615c82b70516 0x26b25afc3471665 0x642764b6186d2 0x199633286d28033) (w 0x13a2369c5951309 0x18043244b638362 0x69c0d2820496cb 0x2da6186861496cf)) (q (w 0x18425b5c05b16cd 0x16542e64b6d8ae2 0x660dd801896df 0x2dc615b85d50c51) (w 0x18925b9c3470f7d 0xe625bac6010ad2 0xb41ad4b7780b6 0x4c00786b696f3))))) (q (q (q (q (w 0x165432f4b7b8012 0x8225bec6450c92 0x1c742f64b7f80b6 0x2e0e4f3871e9703) (w 0x1a3a5c2c5950a2d 0x6a45bc46f98df2 0x252e4a585ec96f3 0x26125c3c1b109d5)) (q (w 0x15f44824b898b36 0x10040514b8b864a 0x19344754b8d811a 0xee61dc8610971f) (w 0x144a5c8c5df10f1 0x9ac34e4b938b2a 0x7c42894b9584d2 0x178c4184b978b32))) (q (q (w 0x2e2e3268b8a9733 0x4c004800f0dd1 0x2640504b9b90fa 0x2e7e2e88648973b) (w 0x2e8624c84851091 0x28ae2758a2b0409 0x1454288825d0461 0x18a42be85d10c0a)) (q (w 0x19444e64ba38c5a 0xf141be4ba58a8a 0x36c5d3c4390876 0x100404f4ba9800a) (w 0x18143134bab811a 0x2ebe30085dc975b 0xb7c5028a2d03a9 0x2ece2cc85169763)))) (q (q (q (w 0x2ed60d88309146d 0x8c44ca857d0c4d 0x2ee61b18396976f 0xf145ddc00906f9) (w 0x144a5dec4390876 0x19442ca86410ba2 0x17442884bbf8a8a 0x2efc2ca809b0c82)) (q (w 0x2d9a5dfc6510a8a 0x241237cc1a50df2 0x14ec50a4b678c96 0x2f060ec82d4942b) (w 0x26b25e1c64b1665 0x2f16300862908ce 0x102a5e3c3e30c91 0x6a41584bc987b2))) (q (q (w 0x11c44204bcb835a 0x2f3e23889ac979b 0x2f4607680ef0029 0x5625e9c8c309cd) (w 0x1b425eac2b71616 0x2f5e4538013001e 0x2f425ecc28d056d 0x9740fb4bd181b6)) (q (w 0x138a5edc5150a22 0x2ca415944e38aca 0x2f7613085a89653 0x2d9a5efcb4b16cd) (w 0x1f40b14be18b16 0x2f962f3883097c7 0x2f9e2bd849311b1 0x2fa613c808b0145)))))) (q (q (q (q (q (w 0x2fae2ce83490c85 0x2ec25f6c5e710f1 0x1c3a5d8c2df15e2 0x28641594bef8686) (w 0x90451b4bf181da 0x18045788bb10c4e 0xada5d8c2df0c96 0x17da5f9cb0b0bb6)) (q (w 0x115c2ee4bf58ca2 0x230623888c097ef 0xd9e1b3857109cd 0x107a2b8c3c706f9) (w 0x2db25fcc6ff1282 0xd5c1ca4bfb8e6a 0x151c5924bfd86b2 0x3fe07f8512964b))) (q (q (w 0x12c4de4bff8a22 0x3006056814c937b 0xaca601c0b10831 0x16a43214c0581be) (w 0x302632c85fa980f 0x1892605c6530bf5 0x10642ee4c0d8cb6 0x30262248c08981f)) (q (w 0x1892608c489087d 0x13c44ac4c138aea 0x305e1b489c4982b 0x2d361fc8b4d15d1) (w 0x2b0a60cc369072d 0x11246054ac3807e 0xb5401f81349837 0x307e18a820e983b)))) (q (q (q (w 0x7e257ac8fb15e9 0x3086026825d0a1e 0x2c7a611c0630271 0x195c2fd4c2580c6) (w 0x30a632885fe984f 0x30ae02e810b026d 0x30b6099803d0271 0xad4617ca3103a9)) (q (w 0x30ce03d80a69863 0x30d62bc81cd09f5 0x17e261bc5371015 0xda436f4c398a8a) (w 0x144404d85128dbf 0x30ee27084fa8137 0x194461ec54b0bf1 0x374031812e987f))) (q (q (w 0x150427084f89883 0x272622c5691887 0x7dc623c08b04a2 0x2b7e1308ade9893) (w 0x2a22625c1130f45 0x2bcc51d4c4d83ea 0x195c61e4af38516 0x192c5788628987b)) (q (w 0xda45974c4f8c02 0x314602481f8965f 0x314e2a084e10135 0x278262ac5410bf1) (w 0x24f4323864515be 0x3166244862c98af 0x1aa262dc71b0845 0x3a456e46a98646))))) (q (q (q (q (w 0x10961b4842498bb 0x1772274c51d09d1 0xc5442d4c5f89c2 0x10dc015843898c3) (w 0x3196122832e98c7 0x212a633c64b0bf5 0x19c4bd4c698322 0x2d6e2388b5a92f7)) (q (w 0x191a635c5e9108d 0x98c0bf4c6d8b3a 0x17844234c6f8c8e 0xd6429b8a1098e3) (w 0x14dc5fe4c7386ae 0x102426d4c7587de 0x31e629984ea98ef 0x31ee17381c70571))) (q (q (w 0x234263ec5950c81 0x2e0c1cb4c7f80fe 0x320e25786469903 0xf7c0bf4c858b36) (w 0x3226065829e990f 0xd5c1ac853d072d 0xd5c0dc8c789917 0x323612081d298f3)) (q (w 0x17b2647c5a10a31 0x14f46458b839706 0x13de27b843c9917 0x191a648c5df10a5) (w 0x12dc3234c938966 0x125c3154c958b36 0x32663008950992f 0x26aa64dc679053d)))) (q (q (q (w 0x12444834c9d86ae 0x328632c8950993f 0xaca651c6790e01 0x1a40974ca585d6) (w 0x10e41e2843a994f 0x32ae651829c9953 0x1912656cb5710b1 0x17da182c30505fe)) (q (w 0x15142fb4caf8ca6 0x32ce2a085f69963 0x284265ac487087d 0x26fa508c35706b2) (w 0x24b41bd49bf8cf2 0x269c1bd84fc996f 0x119c3258b749973 0x230c4f58b5709ce))) (q (q (w 0x2dd650886bf11f6 0x230c13783f712d5 0x146c2a484e70ff2 0x204a4b5c56b06ae) (w 0x74a65dc7f918c2 0xaa427d4cbd8b0a 0x304427885f6997f 0x2f743224c1191ae)) (q (w 0x2e414f4bdd8c82 0x20ae635882a9983 0x2e0e63985371705 0x10e2635c0e11245) (w 0x2342639c46108b6 0x2b443164cc380fa 0x331e20a8438998b 0x172a5d6c5751759))))))))) (q (q (q (q (q (q (q (q (w 0x91c2c64cc984a6 0x333627084fc9997 0x1892497c92f0845 0xf0421b8ccf8ba6) (w 0xbac2fd4cd1877a 0x279618b89e499a7 0x16c266ac48f09ad 0x163266bc27307f2)) (q (w 0x3541aa4cd9848a 0x336e2a8885886ab 0x1ac266ec5490bf9 0x9bc2d84cdf92e6) (w 0x338e18a861899c3 0xd52672c5e510a5 0x1f4053435581ca 0x28fc08e4ce7880e))) (q (q (w 0x173c1ee85c6947f 0x167e2cf85c699d3 0x13e2675c1fb0aad 0x322c3fc4ced8aee) (w 0x13e2645c82b05c2 0x33be2eb84fd191a 0xb94678c5e110b9 0x33d6423882b19e7)) (q (w 0x307267bc1ed0431 0x17944234c1d821e 0x217267ccab510a6 0x33e667c8cfb98e2) (w 0x33ea67ec33106a5 0x20ac67c8cff85ca 0x34060e484fc99f3 0x178442e844918d1)))) (q (q (q (w 0x20ac08688470f52 0x90439e47a999f2 0x314c2fc84fd0c6a 0x214c2a084e11886) (w 0x112442588470bca 0x33e4415885705ca 0x18923d4ccfb0f52 0x31a630085750c9a)) (q (w 0x148c67ccc3f10b1 0xd5c2968b749a07 0x146c2fe4b75909e 0x21844b58ce49a0b) (w 0x111c366884f18ce 0x1ea63d48b751086 0x33c2683c1ed1921 0x111c2fd47a98f52))) (q (q (w 0x342632b85f899e3 0x1514685c6510bf1 0x21742f288531a1b 0x33cc3d488590bc2) (w 0x1c5c2f647a99056 0x14cc63c88c319e7 0x204c42e87f90a67 0x343e16e82e505c2)) (q (w 0x211a688c041026d 0x306c42547a98f52 0x1ea641582e50f52 0x32745ab8cdb0ff1) (w 0x33ea5abc51b109e 0x6e465547a98f52 0x31e63fc831518f2 0x236266dc489086d))))) (q (q (q (q (w 0x34562448d138c9e 0xad268bc1ed05a9 0xac09a4d1981ce 0xb9436641358046) (w 0x146c29b885d1a37 0x33f416b4d1d9056 0xd54070803f1626 0x20ac099813701ce)) (q (w 0x9bc5fe86c70d6a 0x153c42587f907ee 0x347422386cd1836 0x218c26b4d1f99f6) (w 0x31d40988355086a 0x212c38f844513ce 0x322c5c185ed00a2 0x215c68f82e510ba))) (q (q (w 0x1ea468e83711056 0x2e0e2238cfa886b 0x214c605896b1095 0x217436688470bca) (w 0x10d44278b8318e2 0xb741708cba92d7 0x20ac21a884f12d6 0x204c63c885c886b)) (q (w 0x20ac16e82e505c2 0x1444bc82a492d7 0x1c0435f83970cf2 0x1b3428d8b57108a) (w 0x6e4299885d088e 0x1394306835706b2 0x1544366453392d6 0x2d5e2a38c9092f3)))) (q (q (q (w 0xd4a5c1cd071055 0xb5c10a833104ce 0x230c27581b11706 0x17b439087170d6a) (w 0x2d5c298882b06ae 0x14cc3fc897910ba 0x14ce4b5843510b2 0xa2c0738a3115d5)) (q (w 0x215c3e685331026 0x2492299c96b1056 0xc5418c88131216 0x14cc184841b1056) (w 0x152c366453392d6 0x2164299884f19f6 0x10d64158cff086a 0x2174172844718cd))) (q (q (w 0x10d4430882b18e2 0xddc687884e886b 0x1f34415843510a2 0x111c09c45338f52) (w 0x8c2998c7110ba 0x10d4087885106aa 0xd563d4882b0f9a 0x212c329844909a9)) (q (w 0x128c20f8467097a 0x210c1ab83590882 0x33921abc3ef06aa 0x1ea409a837f156a) (w 0x1514672413586aa 0x284443088591a12 0x4d4224884b16b6 0x25045fe835701f2)))))) (q (q (q (q (q (w 0x4d61aa884313ce 0x32744298b190ff1 0x283442c88130bca 0x280c5ba80230056) (w 0x20ac42b884f06fe 0xd5e1aa88430f52 0x192c2fc854119c9 0x1afc47d8b5b10c2)) (q (w 0xd5c61f88591422 0x4d437f83551086 0x2ad455b8cac86af 0x11242f28853086b) (w 0x1bfc1ab884b1812 0x112421a4135826a 0x151468443579812 0x28444308859086b))) (q (q (w 0x210c1ab884b16b6 0x1b9446188fb06aa 0x4d467286e70d86 0xd5e6828135908e) (w 0x12f628f8d03109d 0x8c299ccf70ff1 0x213c1bf8a030a6a 0x214c28d87a91056)) (q (w 0xdfe1aa8135097a 0x16dc42c853b0a65 0x20ac011802d09f6 0x8c2299c4e10a36) (w 0xb5416b829104c2 0x215c3e681ed0386 0x14ec67c46e79056 0xf1c27d86e70ff2)))) (q (q (q (w 0x17e4299885106f6 0x214c1bf8c5309c2 0xd5c224884b097a 0x20ac3e681350a36) (w 0x4d667d83550f52 0xd560e380d30569 0x4d21abc4af1711 0x8fc0e9413599ea)) (q (w 0x12f61a382d886ff 0x1af2299c2db0565 0x12f2373c2db038e 0x179444947a98bb6) (w 0x1b22421c8770f9b 0x21b400780090026 0x214e1a08b36909f 0x9e411889e11432))) (q (q (w 0x38c364485784fe 0x374364485981a6 0x1f40ad492581a2 0xa34158496b891e) (w 0x9dc2e34979838e 0x280e31689a90b32 0x74a508c4430bed 0x13e411e8b37805a)) (q (w 0x243c31285d109f6 0x23f25abc6570aea 0x3b415a4b5b89c2 0x261a5bac28b05be) (w 0x33433649878342 0x14dc2f64b83817e 0x3c00987049713 0x19ba5fec7770012))))) (q (q (q (q (w 0x52a337c41501b6 0x24f452342ff85fe 0x31d617b823098e3 0x31e63148625048a) (w 0x2f5e453800917ad 0x322e014801f0425 0x5e2648c10b0261 0xc6c4b34c9d85fe)) (q (w 0x32b60718a3092cf 0x2d6a65dc58509fd 0xfac2d44b5b8a86 0x8ac1964ce584c6) (w 0x17a43ea4cf58442 0x26960d289a499f3 0x1f8259cc53b1671 0x23ec5104cfb8bca))) (q (q (w 0x322e11b8c8a99ff 0x1f7402d83690df1 0x146c2a485410f82 0x2a0c3ea87d119f6) (w 0x1be616f8653139a 0x1be637c81a10fb1 0x1d7430e81910f3d 0x306c3ec4cfb8df2)) (q (w 0x1be43ae82df19f6 0x33ee2238ac48df3 0x1be637c85e10fd9 0x1e7a681c36909d5) (w 0x15a45aa479f8312 0x7c10c4b559186 0x1be43ea4d05838a 0x2a860f88aa08df3)))) (q (q (q (w 0x1f22683c4090149 0xad237cc6f919f2 0x7441bd4cf98bb6 0x34760e68a3c9a1f) (w 0x291a178c1fb05e1 0x290c4f94d1f8b2a 0x348e2a88d0a9a43 0x8c692c3c706f5)) (q (w 0x34a632985f89a4f 0x33c2695c84d0d1d 0x11c42104d2d85d6 0x2ece0f48bb29a5f) (w 0x13ec27e83c71325 0x34ce1f1898a9a63 0x1840974d358a26 0x26943e24d37821e))) (q (q (w 0x14d43ee4d398df2 0x14a43f0859518a6 0x1fa43288a110fb2 0x2dae5b5851b0a76) (w 0x34e269dc59517fd 0xa441684d3d8cf2 0x350622485fe9a7f 0x162a6a1c2e30bf9)) (q (w 0x4ca6a2c3cf048e 0xb946044d478896 0x352e24886289a93 0xc4c31484970f01) (w 0x174c21e47818612 0x1be43c087c49a9b 0x353e1ed84de8f03 0x1cca6a8c2911579))))))) (q (q (q (q (q (q (w 0x2d9a69ec20f1a7a 0xc243f8868f16aa 0x1f044bb896d1452 0x146c2a085490fba) (w 0x1fa437c87c5034e 0x1f842f087ed1a1a 0x34f43ee4b558bca 0x17943f08d0d0fd2)) (q (w 0x17e432587f1062a 0x1f142f087ed16aa 0x12c4c54d3d8df2 0x7b45ad82d71aa7) (w 0x18d42d085e90f92 0x17943f08d3d18a6 0x2d542fc8d290fb2 0x2ce23ecc5e10fda))) (q (q (w 0x9bc69c86a51486 0x192c3f887d90f82 0x34343f48b550bf2 0x17843f685e50fc2) (w 0x108c1b18c428fb3 0x184c3e8811b0ad2 0x250439981ff16d6 0x1a9c33c87dd1486)) (q (w 0xc544d2896d0d4a 0x1be43e281a5034e 0xb943ae85e50fc2 0x1f6417187c104de) (w 0x17843f685e90f92 0xa7469086a48237 0x1be43e281a5034e 0x1f0413782e50eba)))) (q (q (q (w 0x17a43e487d905c6 0x10820d2c5e10fda 0x32450581a79262 0x1e0431487d108ce) (w 0x180432581a50612 0x1be43e2811b0fe2 0x1fb43ec82e50eba 0x46e2f487c90bc2)) (q (w 0x174432183470f3d 0x19442a2859517fe 0x17943f0811b0fd2 0x1fb43ec82e50eba) (w 0x46e2f487c90bc2 0xa720d2c5451a75 0x1f520ffca430d4a 0xb41bd411b8236))) (q (q (w 0x1d762d18aa08df3 0xa843c0c92919e5 0x1f062468cc48f3f 0x332a09ac1350ecd) (w 0xb7c5794767879e 0x1f263268d1e8f8b 0x2c423e8c0e710b1 0x195458a47d585b6)) (q (w 0x1f761df8cd08fb3 0x1b321aac2e706a9 0x151c5d947e185d6 0x1fb61708d368fd3) (w 0x2ba23a2c4810e89 0x180458147f18a5a 0x25b623b8bfa90b3 0x2c5a4d2c60117bd))))) (q (q (q (q (w 0x14d45a94a0b8c9e 0x2bce16f8c4e95d3 0x280a581c52d1699 0x192c5e24a038a8e) (w 0x1c400180729623 0xa1c110828880e3 0x10441d1840e80e7 0xa261478354850f)) (q (w 0x2692147c4151751 0x152c5ab43558c96 0xede1db8b6c881f 0x57a1dcc4770771) (w 0xe82208c3c50792 0x13da234c46908de 0x18a43168b710ba6 0x11be0768327092e))) (q (q (w 0x18b42e98b490879 0x3b4193892116e2 0x16c4c744f7892e 0x26961e7858a931f) (w 0x18b458acd4502c5 0x2a46548841e962f 0x31da59cc64f1309 0xb8c2fc4b498caa)) (q (w 0x108449882a4969b 0x189431384670612 0x2d562a88d0896a7 0x17ea5abc3c70c59) (w 0xf1437c4b6b85be 0x11a25d4c4fb16db 0x46c4f584231706 0x2f162a88b4c9767)))) (q (q (q (w 0xa845efcca309d5 0xb427a837c8543 0x313e2f288a297f7 0x41408e4c778bc2) (w 0x2dee44b8b7a9947 0x33162be83250c59 0x332e23e848d16f5 0x16741228c791601)) (q (w 0x15ec5bd84ab130a 0xd5c66589070c4a 0x332e30087df112e 0x1efa668c491162d) (w 0x20a43be88410c3a 0x30161738c0499e7 0x347e03081eb0431 0x164a690c46b083d))) (q (q (w 0x38c6114d37849e 0x39c6178d189847 0x34e62d18516985f 0x2e6269dc62f0bb9) (w 0x168c3244b998bc2 0x35562f488809a7b 0x13a26abcb99107e 0x66c3bf44e992c2)) (q (w 0x63c39c419b8e76 0x2a3a0c7c19b030a 0x258628c819b8ac6 0x1082547cd4f09b1) (w 0x1244315460f8c1e 0x100c24784da9a9f 0x92c12785b09ab3 0x14ce14585329ab7)))))) (q (q (q (q (q (w 0x57412f824318e9 0x97e0bd817902b6 0x31d620283ff0011 0x10f26aec64f16bd) (w 0x46c3304d5f8bae 0x608d80008cc3 0x19a2336c11b0cd9 0x46c33546698236)) (q (w 0x1a7608d869c8cd7 0x1a6a34fc11b0d3d 0x46c10f469b8236 0x1b3e08d86ce843f) (w 0x2e0a5cac11b1729 0x115425c411b8236 0x35862a78d429707 0x358e44084470ed9))) (q (q (w 0x359603081eb0435 0x359e2a4854f1125 0x35a63bc844710dd 0x217a6b5c6571789) (w 0xb526b6c0d101ba 0x33dc465806710aa 0x358c4324d6f83da 0x232c16a4d638bd6)) (q (w 0x7b42a185129ae3 0x6e43ff4d7389c2 0x7941184d7590ee 0x35de2ea860505aa) (w 0x21026bcc069026d 0xfdc2d84d7b943a 0x217c03081369afb 0x1c526bfc97b10aa)))) (q (q (q (w 0x222c0098009001e 0x360e33683a09b03 0x361624c848517f9 0xfc61f883830729) (w 0x12725abc3c516ad 0x1276313862d0c06 0xda436e8a4d1355 0x86c01082149b0f)) (q (w 0x362e2ea86249b13 0x3636123824502c5 0x139a504c1ab1411 0xb745714a9d953a) (w 0x2d4230814a9b1f 0x364e0e785009b23 0x3656110822b0655 0x26e26cbc2db1409))) (q (q (w 0x26e616b82d303ca 0x366607182dd15b9 0x32226cdc93d0c91 0xd946c14c898626) (w 0x367e077843c9b3b 0x2aba6d0c1b91181 0x1be427d4aaf83b2 0x15942b083a909f2)) (q (w 0x36960ec85189b47 0x144a6d3c0411315 0x6e41044da98a7e 0x36b606f87769b57) (w 0x36be09b80a90271 0x17726d8c0c90239 0x15bc3674db3852e 0xb4462882d28adf))))) (q (q (q (q (w 0x36d6072813898a3 0x8226dbc3870729 0xdea0ffc1b903fe 0x178443e4db98056) (w 0x13ec59b84f89b77 0x36f606e812e966f 0x1712553c049154d 0x26c445865d0812)) (q (w 0x36fe2b285610ac6 0x36fc6e0c5e11155 0x89c142828310fa 0xb746174dbf845a) (w 0x36ec4554dc38516 0xa146df85451b77 0x2c8a113c22d044e 0x1e5a591c5650ac6))) (q (q (w 0x68441182b91b5a 0x15245ff4823833a 0x15942b185e31156 0x15246dd48ab844e) (w 0x89c455883b1646 0x22ae0d0888a844f 0x2c8e170810d05ad 0x20ea6d6c28b05a1)) (q (w 0x179443e4dbb8bce 0x89e1138dbf913e 0xcba474c8e906a5 0x371615882b501be) (w 0x329a4d5c3691355 0x5e26e3c0d1020e 0x4bc0a881770c6e 0x546043810b013e)))) (q (q (q (w 0x2a4a31bc46b0c21 0x17a443e4dc9868e 0x37361728cf09b97 0x190c1a381890f71) (w 0x158c17287770ace 0x20ee6e5883a9b9f 0x12cc3204dcb9b9e 0x17e26e7c5630ace)) (q (w 0x23ec5074dcb9b96 0x37463258dca941f 0xfdc1c38981112d 0x26c44f887d1b46) (w 0x194445385650ac6 0x1b3443684711b96 0x36ea4c0cdd1115e 0x26c44f898105ca))) (q (q (w 0x222a2b2c5650ac6 0x15966e585650ca6 0x1ddc6e586531155 0xdf421b45658aca) (w 0x15942a48dbe913f 0x260606486709157 0x289e2738a270729 0x10dc21d80e1093d)) (q (w 0x202645588089b47 0x159445385451b7d 0x5d40ab80a2914f 0x291c50e89050c4a) (w 0x15842b185670c96 0x18c1be4175844e 0x111c070843f0272 0xea4233847110da)))))))) (q (q (q (q (q (q (q (w 0x208a113c1a10eee 0x213418483150362 0x1c2439a82270c32 0x5d4457856b0b66) (w 0x6743a887b90f2e 0x159428d81a30322 0xea4205880904de 0xfdc1d784bb0b56)) (q (w 0x7e20bac4e5114e 0x190c47985ef154e 0x158c2b38347021a 0x20240fd8565045a) (w 0x1ddc0c887b91076 0x5d444b85410342 0x194c6e741758aca 0x8b61b48694844f))) (q (q (w 0x1ee21d4c9ef13d5 0x89e4458189044e 0x306c3bb43af82ea 0x5d60ba888b075e) (w 0x20ea113c1a1044d 0x5d4113877705ca 0x89e01481d282eb 0x34821d7c309053d)) (q (w 0x87c381456186d2 0x15963358b948ac7 0x6d60da826b0411 0x29922b3c66507f5) (w 0x199620a82930222 0x1a5634d81dd0cd1 0xd4a3a8c26f0b65 0x5d46e0477784de)))) (q (q (q (w 0x1e5e32f864282eb 0x4e23dcc2db1171 0x3ac52f48098046 0x20ee4a583529047) (w 0xdea436c0671b79 0x11c45b0488b8046 0x229e1498a62912f 0x19a20bac17510f9)) (q (w 0x40c08e487d819a 0x12cc6ae405380a6 0x11412d81f88207 0x22ae25e834702fe) (w 0x221c3ca8c991149 0x1e2425e877e915f 0x22ae25988aa9297 0x191a4f7c4b31691))) (q (q (w 0x12cc531c3470caa 0x92c0f14a658b2a 0x12f2125c2050412 0x348642087bf0516) (w 0x206a6aec2730b65 0x36ee3d288290206 0x36f60dc83130549 0x6f618881bd0549)) (q (w 0x1df464cc64f1931 0x36fe3b1876f0eb2 0x2baa6e0c61d0f61 0xb7414582d50356) (w 0x34c38a4dcb82ea 0xb546568a3103ea 0x221c16e828b1b96 0x37461918b2c9b9f))))) (q (q (q (q (w 0x374e06f82dd1275 0xb526e0cdc11065 0x18046094dd585ba 0x376618686129baf) (w 0x360e1b583831b05 0x92a6edc28b1ba9 0xc441524ddd8d16 0x21c02741b38366)) (q (w 0x14fc2ca8af69bbf 0x221408187b295ef 0x11ac50b4de1906a 0xc3c14e4de388ee) (w 0xcd419d869a861f 0x379e31184fe9bcb 0x37a63df84910efd 0x360a6f5c04503f1))) (q (q (w 0x19221b2c3650712 0x33f26c1c17f07d6 0x941bf4cfd8612 0xb426f6c4ff06ff) (w 0x36a26f7c1ad0356 0xe5a6d4c4e10b2a 0x1b2a6f8c38900aa 0x37043b74df3821e)) (q (w 0x37d62e884f89b83 0x13e26fbc5a31671 0x160c0e94df98a7e 0x37e62708df89bf7) (w 0x254a118c1750461 0x5d44d1495382ea 0x1cf60ba873c9347 0x26a22e0c1750b81)))) (q (q (q (w 0x5d450c49a982ea 0x26460ba89909433 0x249a11cc1750471 0x5d449e492782ea) (w 0x26560ba8994927b 0x2bc2582c1751609 0x5d45754af182ea 0x2c360ba8b0c95d7)) (q (w 0x2258cc1751631 0x5d4007400982ea 0x4e0ba8012801f 0x2e8a431c17510c5) (w 0x5d45db4ba382ea 0x2ef60ba8bbc976f 0x2fc25ddc1751775 0x5d45d84bf182ea))) (q (q (w 0x2bce0ba8af29763 0x31e262bc17518ad 0x5d46384c7982ea 0x280e0ba8a0298e3) (w 0x31d242bc17510ad 0x5d412f4c7582ea 0x366e0ba8d9a84bf 0x26e2504c1751411)) (q (w 0x5d46bb49b982ea 0x1fac6d487e282eb 0x206a6bbc1ab0fbe 0x243914dc19b82) (w 0x1e2430e877e9bfb 0xcde19b869c9bff 0x18ac1e78d8d0b15 0x22ca700c163171e)))))) (q (q (q (q (q (w 0x4c3754e0384de 0x4c3654e058012 0xc9c3008e009c0f 0x4c00786f49c03) (w 0x17443204e098012 0x38362a38b849c17 0x37f6009800f1bf9 0x383e0d681a90569)) (q (w 0x26e23e7c3630f9d 0x1912708c10d068e 0x4341a388f90baa 0x2400986ac9c27) (w 0x385e5f58b049c2b 0x2654636c34918d9 0x386e1a482309c33 0x5fa70ecaf10a65))) (q (q (w 0x2460858091193a 0x327640880c90ec9 0x333270fc077005d 0x3c7034e218a86) (w 0xc4434e4e078012 0x32440d430b8616 0x12345fe43118ede 0x2ccc2d185a118f2)) (q (w 0x16744ca469d9672 0x18043af869c9c47 0x15d4280469d8c9e 0x33940bf4e258a9a) (w 0x31be1a48c6e9c4f 0x27b43ac80cb0ec5 0x207406487709c53 0x1ec03e858a9c57)))) (q (q (q (w 0x34f2716c1630c56 0x31bc5824d3d8692 0x193470c8b8e98df 0x38be2b584ec9c33) (w 0x289a718c1c71c41 0x1aa46e84e33870e 0x6ac52082d48d53 0x24f450c891a9ba3)) (q (w 0x63439b491b868a 0x37560f58dd49c6b 0x38de32789a911d5 0x1804322834518f1) (w 0x43c48e4e398c9e 0x34406e8714923b 0x9dc13e82309c77 0x1ec09f82309c7b))) (q (q (w 0x38fe4d4816302ba 0x203c3fb81030f45 0x390e0e38d969c83 0x39161a1833d0461) (w 0x2ccc52383e70971 0x26e649e89b89c8f 0x13a724c1bf1b2d 0x520f3c1e7011e)) (q (w 0x392e0048013001e 0x17540f684b7180d 0xd1c47c88f31c26 0x294e5298764980f) (w 0x97a726c5d51525 0x2654314425f827a 0x35c07487049c9f 0xa2c6ea4e518eb2))))) (q (q (q (q (w 0x12d425b8d809ca7 0x395e4f587b29cab 0x210272cc4b30f4d 0x2d6c4424df39be6) (w 0x161c3154e5b910e 0x397e01e82129cbb 0x38da730c2931a2d 0x7a44d44e639bee)) (q (w 0x150c27089070a2a 0x363446c4e658922 0x398a733c64f0922 0x3c70a4e638922) (w 0x38160078e049c2b 0x23f2734c28b1a2d 0x8c2735cd170bb2 0x42c0974e6d860e))) (q (q (w 0x41c12f4e6f80c2 0xdae1b58d9c84bf 0x367605e80c70cd9 0x2c8a12fc01104bd) (w 0x150c10c4b239c8a 0x71c66641ef83de 0x12b42588dfc999b 0x39ce1fe84da9ce3)) (q (w 0x27e672289f90461 0x39d60d68d170fc5 0x37d2735c5471cd5 0x37d6609854d0aea) (w 0x347c6b2833d124d 0x904118433d923a 0x38e62488e389cef 0x226a733ce671371)))) (q (q (q (w 0x1fba1d4c6150752 0x39e60d487c7141a 0x39ee089811110bd 0x145273ec5e5103d) (w 0x39fe2a48d359a6a 0x1dea740c1ed1cf9 0x1bd2741c79b0186 0x152473e4e858bca)) (q (w 0x28642994e879a52 0xa2c48d82d103ca 0x7941a282d08a67 0x3a1c4134e899432) (w 0x11240994e878bc2 0x3a362a78d289d17 0x24f2747c1a10ec5 0x3a461688213046e))) (q (q (w 0x3a44749c1ed18ed 0x3a5e0d187409d2b 0x7b46274ca7994e 0x3a6e7348c769d33) (w 0x3a0c74ec85515d5 0x2e41458a310faa 0x1774058835e9d3f 0xb440f68ea189c6)) (q (w 0x2164575893d0f8a 0x3a7c5068a31038a 0x178414586e70a66 0x34344124e9f8172) (w 0x43453e4ea3903e 0x206c05c8ca71d4b 0x3a1c40d8e8f1d0e 0x178405c8e791d3e))))))) (q (q (q (q (q (q (w 0x391450c8e48994f 0xc644c14e498686 0xda402b8b029d0f 0x28640df82b080af) (w 0x7ac1688345127a 0x14cc06b80e910be 0x3a7e2f087ef0516 0x215403381c51d29)) (q (w 0x3a6c2f087ef0516 0x6fc0e28e9c9d2b 0x3a5415c4e9b8fde 0x217a74ac5e11d36) (w 0x38c06988551baa 0x375614585e11d2a 0x178474ac1950f35 0x178474f8dd50ef6))) (q (q (w 0x301473c8e889bab 0x452744c28b01be 0xb4472482531cbe 0x39261458a1903ca) (w 0x14ca72fc5e50fc5 0x3922299c5e11cf2 0x2782724c0d7055e 0xd7c16885dd03ca)) (q (w 0x3a6e0898e4506c2 0x45474fc93d0f89 0x392451b81bf1d36 0x392607480d70516) (w 0x392452083471bdd 0x28dc0df8aea9c93 0xb540d58a191d37 0x3a242998e4915c6)))) (q (q (q (w 0x14ce6ea828b0bc2 0x7940f689091d41 0xb3c6458e449213 0x28c449e82d09917) (w 0xacc37389090516 0x3a7c50681c50516 0xa2c2f08e791462 0xa2c08f8e909213)) (q (w 0x322c08a411f855e 0x47e054811f01e6 0x47c51b81bf1279 0x1e5208fc28b05a2) (w 0xabe18485e51306 0xabc4c1c5e51149 0x7b40f282af932a 0x14cc6538909023e))) (q (q (w 0x3a12645c41b1baa 0x47c0f68c8b145a 0x14cc48480a90836 0x43c079411f9baa) (w 0x319a645c0a90006 0x2f2c079832f0242 0x47c1118007045e 0x106c48480a91916)) (q (w 0x237a08fc5331baa 0xaba484c2b3132a 0x2b8c16a81ab1cd2 0xb540d58e9b0516) (w 0x329c6ea8533023e 0x33940be411f8516 0x206c7528e8e855f 0x179440f85491a52))))) (q (q (q (q (w 0x14ce2f0811f104e 0x86a571c6591a95 0x18d45a64ca79b4e 0xb5c73e85491196) (w 0x178408f882705aa 0x47e08f8e810a66 0x28f2299c5490bf1 0xb6c4134ce58386)) (q (w 0x47e2f0811f05c6 0x352e18c8479182d 0x3756083810b10bd 0x2122724c5990a25) (w 0x28fc2114e6988fe 0xffc20288489d03 0x8c44f088529d13 0x50e0a1823090a7))) (q (q (w 0x196c74dc40909bd 0x3a8625888489d3f 0x2122752ce950ef5 0x196c6094ea7896a) (w 0x15d42a684fa9d53 0x2ae61938ab89d57 0x8c2756c5830461 0x47c6ab4eaf947a)) (q (w 0x3ace3278a469d63 0x26544bc8acb1d5d 0x25e610c821d04a2 0x39bc757c1070dd5) (w 0x11244bd80df1d16 0xad46168b089cdf 0x112406f8e6f1d16 0x352e6a587889613)))) (q (q (q (w 0x8442fe4e6f9612 0x352c22480df0272 0x17fa108c8411cde 0x3ad62a88e6f8cba) (w 0x3ac408f85e90421 0xae41848c168423 0x1b745268b8701be 0x20cc6a5847113d6)) (q (w 0x139408f884113fe 0x168c5ff42118422 0x17a41084b878a92 0x19c03086ca8423) (w 0x17942a488a49a97 0x8c41468c049d6f 0x15a44fd4eb99432 0x13f427d847106c6))) (q (q (w 0x2c2456783091066 0x20d42a781c718f6 0x41c3d949fb81be 0xf1c2c64b098d6e) (w 0x3af627e84fb1d77 0x3ac408f85e913f5 0xa3463249fb8422 0x31ec56782b509f6)) (q (w 0x20da632c1c70a9e 0x1840f78c7b8bca 0xa2463280e30dd6 0x13ea0f7c835038e) (w 0x17a40f74c659a4a 0x47c758821113f6 0x37c50c82b883df 0x47c0f788ba8423)))))) (q (q (q (q (q (w 0x1e240ce883283df 0x2ae475fc5e913f7 0xe1c5194ec19812 0x95c030821a9467) (w 0x7a42ec85131cfe 0x27ec1938eb9180a 0xfdc51988370a92 0x30244ff8833107a)) (q (w 0xd545f049fb96aa 0x2f865fc84ea9467 0x27ea5fcc5910a25 0x6fc0d881a90bd2) (w 0x47c75881ef1d82 0x25e24fdc11f1336 0x32e24a3c1c7128e 0x251c033806106c2))) (q (q (w 0x27ec2a781c70512 0x7be0f78eb10836 0xa260f482750429 0x17a4694854918f5) (w 0x38ca4bcceb1023e 0x275c41e883707ee 0x275e42089ff1066 0x275a4fdc5e51141)) (q (w 0x17946b349d78bd2 0x17f42a8854913ae 0x47c20d8979089a 0x31ea4bcc1ef1d62) (w 0x319a4ebc6590a66 0x17a420d89d7089a 0x25e40f78eb1023e 0x170469384fa92f3)))) (q (q (q (w 0x153c2708ccd0a66 0xac69245c1838e 0x20da4ebc4fd09f6 0x31ee2f28c058bd2) (w 0x113432c841b0b82 0x25e42a785fd128a 0x7bc758811f0836 0x1706325894483df)) (q (w 0x4a2b6c56d0add 0x107a2b7c47f091e 0x276238dc56b0e36 0x3ac20f7c11f03de) (w 0x16ba0f7c1ef05d2 0x19224bcc5b307ae 0xdec4c84cb98b4e 0x47c0f789d8999b))) (q (q (w 0x7be2248eb4823f 0x2ce2692c94113d5 0x123c7344d278b42 0x12ac25788489c67) (w 0x3a9e25b8ea69cd3 0x692758cc1b1119 0x12346fe4eb589c2 0x362442f4eb988fa)) (q (w 0x345c13e82931aca 0x7b43f7810d1646 0xf8c71e8ca69647 0x345c73582911196) (w 0x17a441f4ca783da 0x3b061b484e69cd7 0x8b6107822d0e59 0x22c408f856b062a))))) (q (q (q (q (w 0x226c32a8ec38bc2 0x1b42762c5e1116a 0x42435b4107820e 0x11244bd8e8b185a) (w 0x2e40658e2b0f26 0x194c762497b8532 0x3b160cf87549c57 0x1a4763c18d0ea9)) (q (w 0x12c2d0898a9d93 0x3b2e63b8b5b1ae6 0x7b46b9863505ad 0x85a766cecb18ee) (w 0xa4411881c315f6 0x16842d182d91b4e 0x150c0f68d730c6a 0x3b2c63b8b5b09c2))) (q (q (w 0x85e2f087ef1c56 0x1c2a57dc13d10bd 0x85c6ab46a38d46 0x38ae0f68e7e842f) (w 0x2d6c0258ecb89c2 0x85e32982169d9f 0x31da757c10b1d5d 0x21540338b199632)) (q (w 0x273c3bd8d5705c2 0x3b4e0c887bc9da3 0x3b561708e9911e6 0x1dec32f8ed11aae) (w 0x223c08f88b5139e 0x2d8a768c5e1042e 0x1cb42a48cf70df6 0x15ac2f2820f110e)))) (q (q (q (w 0x221438a888d00ce 0x3b5e176811f062a 0x11c40c88c170f65 0x43408781091dae) (w 0x3b5e328811f062a 0x11c42f48c171069 0x85c76b8ed99396 0x3b5e08f83151da2)) (q (w 0xe1c3a583f9144d 0x15242f788871af2 0x18d44654d7985da 0x3b6e0f68d1705ae) (w 0x3b6c76ec5e5110d 0x22342b583691af2 0x35e632882ed110a 0xda472b88f51085))) (q (q (w 0x1cb4480841f0322 0xc546bc84710c2a 0x3b5c76c82ed023e 0x47c18a8ed1042e) (w 0x1ccc107888c91eb 0x221414f86790ca2 0x3b4410b82990622 0x35e647a811f062a)) (q (w 0x11c44e78c170ee1 0x47c18a88f51af2 0x35e654c835c91eb 0x322272bc5491db5) (w 0x39fa498c9c11262 0x70449e82d10bb2 0x4246a58df319ee 0x15240f68edb021e)))))))))) (q (q (q (q (q (q (w 0x17942f488a51082 0x23d43f98ed105da 0x37ce0d0877c9a97 0x85c47a88911a96) (w 0x3b6c0258e7e91eb 0x221c72d84e103da 0xb8c27282170bca 0x352e76888f50a9e)) (q (w 0x4340878ecb0f69 0x138468087049cb7 0x1d6c3b981110226 0x240420f83631cb6) (w 0x6442f286150e5a 0x273c23883150a9e 0x1bd443687949a03 0x1ed447c8293033a))) (q (q (w 0x70c3b98d1f0322 0x179473a89b91cae 0xb8c6a589cf1a02 0x47c76888f50a9e) (w 0x340410b89ca9a03 0x19c0e48d309a97 0x3abc32882ed09c2 0x17a43b287a7106e)) (q (w 0x23d42a781910bca 0x352c4e78d011da2 0x106462f4d31823e 0x2cc0a0813d1cb7) (w 0x1e240c887a702f6 0xe3c319862f0c6a 0x17942f4883718a6 0x34c408f82990836)))) (q (q (q (w 0x23d47688d011a96 0x43c76589829a03 0x179476d88a49a63 0x340447a854f1a62) (w 0x22446f98ed105c6 0x340445d82171a02 0x23d60e48212842f 0x316a680c54319ed)) (q (w 0x11ac3674d318ad6 0xda438d4d4b88ee 0x37ce149885e8e37 0x313a2b1c5630ae5) (w 0x226c0e48e759a02 0x19c1708b191d86 0x1dec45a85e110aa 0x12cc7094eaf8bc2))) (q (q (w 0x2c661708b189c27 0x217c1498e9305a9 0xb8458c806700c2 0xb8473a4b198bc2) (w 0x3b0c44d8ec90386 0x1ef417087ef1372 0x384c45a8b190bc2 0x85c2f0888f05c2)) (q (w 0x355c2f0877b1d5e 0x384e0868d569633 0x39d62f081910f7a 0x39d46ab85e11da9) (w 0x301a73ac5e10ef6 0x301e17089b90442 0x3b1258cce751631 0x2a3c2568849080a))))) (q (q (q (q (w 0x46422784df09b2 0xd0e1a182d89ceb 0x1ef2749c347107d 0x275423381891cea) (w 0x22d410b841b111e 0x273c08f85e11632 0x178445a811f1632 0x39d625588489633)) (q (w 0x3abe10b8bc51631 0x25fa0f7c2ed03dd 0x85c58c81ef178a 0x3244ff892e83df) (w 0x179475a88369d87 0x2c642f48bc51d86 0x47c18a811f042e 0x17943b941ef83de))) (q (q (w 0x3b261b4892e9d87 0x17a4765c1890f4d 0x38a474387589da3 0x24a46444e878532) (w 0x7bc5e288ba9dab 0x2d320f7cb19042e 0x42416a4bc58a9e 0x3b661718c1a9daf)) (q (w 0x8b2362c6c5041d 0x3b643bc822d8ad6 0xc545e282e312f6 0x34c61b48d3092f7) (w 0x359e2a48d671142 0x11243bc8d310ee1 0x17944bd8d670bfe 0x2c645e282e3023e)))) (q (q (q (w 0x31ea4bdc1ef042e 0xbb422485ff0a92 0x25ec4bf8b19042e 0x112475b85fe92f7) (w 0x85c4bd877d05da 0x359c5a6497b9632 0x25ec06481ef0bca 0x34c610b8b19023e)) (q (w 0x56a6b3c4b309b1 0x311441a4eb78282 0x19e4399820f0c26 0x24bc14f883d06c6) (w 0x2c6418a85e918f6 0x7bc698811f0192 0xb8c29941ef92f6 0x22ec622c98312f7))) (q (q (w 0x7be58c821703de 0x1c6a698c34711b5 0x179444388a108e2 0x3abc58c821712f6) (w 0x3abc4bd87cc9d5f 0x7bc10b8b19178a 0x3abe19f8926978b 0x14ca76cc54f0bf1)) (q (w 0x17a43b28edf85da 0x3b8658c821718f6 0x47c77089cf1395 0x2c620f7cbc503de) (w 0x22ec0f78217188a 0x22820f7c1ef042f 0x20da58cc5510a92 0x37cc68b4bc59a1a)))))) (q (q (q (w 0x193c4474c4590da 0x154a6f9c5e103de 0x43432688f303da 0xe245d9455389ca) (w 0x3b4a1c4c3f11436 0x37cc2f081ef0aa6 0x3b6c0848d7e8aa7 0x154c0ce879b18ee)) (q (w 0x106c6f984bb0896 0x154e6ab85e10ef6 0x154c44d8ecd1aad 0xcf442f45538bc2) (w 0x4346a3886d01a2 0x9ec13a8230867b 0x154c1708d5690db 0x37cc0d085e10ef6))) (q (w 0x11f424688488aa7 0x1fbc71c8d569437 0x47c065879b03de 0x14626f9c5e1111e) (w 0x16e428b4ecd9316 0x280c42a89bd1b12 0x16e63f78c450a8e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,107598382910851807147368453),(14,130868728892618215167950853),(41,10330568516986596392967),(43,4612194980716322430993),(56,92369178460297),(57,131953274978448),(65,108313439240333),(72,549711271537546043973914738823),(77,9187550532977523703905),(89,100067639189659),(127,9187550532977523704007),(129,139103321907359),(131,72541415930626955229036656),(141,15089819494550180372486),(143,761165517469425716),(154,548888),(161,6420241645857810899091),(162,9224371956933029240979),(168,5213094306811276491186447158673543),(176,7564052382712138514580),(183,67404108413587084887031944),(186,626473526762809309505936179350),(199,86871888756833),(205,1076487317018214562),(210,136905372786914),(211,169880721203220),(217,1387137825308483604),(218,10920940921525658525704),(222,1387164214124453908),(233,810742502202318980),(234,1026915284316102788),(235,1026919682631049348),(241,10847144912193109417990),(243,59848285192545700758487175),(247,1135000021809946709),(251,819750800968704134),(252,1035923583082487942),(255,31435797822528365793714184),(262,1261030437330010132),(263,1711436585461653564),(264,55617266207344130883035289),(267,9297920189663340585045),(271,1751958533056086060),(275,810742502202318997),(278,4612194982366664106044),(280,102266259734690),(284,77380144826433366442393759),(293,6004321182859828938078344638955526),(303,67103500272163014082461843),(323,131956429430928),(324,70126220762169095992148113),(327,1026939476591943827),(331,837769598330101906),(336,3837377668280903565332),(343,72544367756494956485927066),(376,1116994424628510761),(378,1950092727538901018),(383,981889732597473426),(385,138004615635100),(386,140752388055195),(389,1819512527668027438),(391,1387177408666705956),(392,8264952076524132671509),(411,14905446627756328017964),(414,337598660141233411727952968977482182238328),(417,6752310067929776644246),(426,139104932700348),(427,1153060609002840271),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(434,262470492369558261266127536146),(435,1603350193800781901),(437,262470492295739758674184388614),(439,11953940565911115702276),(444,125358554316997),(445,116561924366468),(446,125358017388676),(447,98967322140813),(452,31060567269319490262852542161149639381263554461749),(453,12027736550504854511622),(455,68725181423645),(456,15436669062),(464,15053020595190753755202),(466,923326993851793540),(468,74961813094420550681010236),(469,932334193106534532),(471,169337474686996),(472,986377388634980484),(473,119860593524899),(475,1711436584656183373),(476,1711436583582441549),(481,72543814246061062355009672),(489,1153058409375604889),(504,12101532540046865457220),(519,76473745654667421699965096),(520,923346238124040346),(523,77380587593332631719485609),(524,119860996235410),(530,1531279404817883156),(532,8560320698774472663204),(538,1139547611097522360),(553,1932095923363209242),(562,990912328638914717),(564,123314344747336099095494722),(567,9445872502353392214173),(590,633901773380077451713015414940),(606,824256599485046934),(625,15436906723),(628,309519165960709828213360525348),(635,9445872501803636400285),(646,563009333223923780),(665,1153058409308160169),(681,9482743439510009995349),(687,1657386792460812336),(688,1531292599561445461),(689,277331515939669825596911108140),(690,262463237744567271133242507268),(691,2271892347914856037619194541916176),(694,2535581007852476998544656895000622),(695,1013431426018943123),(696,130307430326404),(697,13429734148748914294828),(708,1135039063399366828),(709,1080994217999302828),(710,1135039063399170220),(711,1135037413527748780),(713,1648378493358686254),(719,77380144848956864486310063),(724,1080995317645164718),(732,1569464773578726419682741688481452124148902592598269542520),(736,1139547610493132969),(775,12544348980005004877844),(782,100617461948569),(795,1711436585126027349),(816,1751936540138848260),(817,1153058409375506585),(818,959367336615452819),(819,7674534665130284777605),(820,1787965337157812228),(821,1823994134176776196),(822,1842008532686258180),(823,959366236768223379),(824,229252201357332),(825,563012082607030357),(826,563012082606972957),(827,14499618272979467206722),(828,3547445),(829,3219725),(832,3449113),(834,3514649),(835,3547417),(838,3252519),(840,83572548182040),(841,123155772080153),(842,17613609726801645310645872814238875652),(843,3547433),(844,3187055),(845,1783483730447679532),(846,76473081499819325693034520),(847,1842030525603495980),(848,100066833129512),(849,3023157),(852,544749234625593171526932471956),(853,3547447),(854,756685010740740136),(858,3547457),(859,1026900988382969956),(862,828762948898160788),(864,3023177),(865,3481929),(866,37783101313563761207443516),(868,954843394345042004),(869,1134987379439861884),(870,1121523864859771033),(871,262470492037476332793191841836),(872,1080944183911415920),(873,1153060609002889438),(876,138549069316193),(877,123155906297881),(879,3984965149814021595172),(881,3383639),(883,1031424932129874068),(884,80273342496854),(885,819735405523927094),(889,3514721),(890,1035908187637710950),(892,116561924366501),(893,3449189),(894,1914085371533500457),(898,684627416702812184),(902,3481969),(903,8523251547150365376687),(906,1008886589873487968),(908,24764162152),(909,4612194982366664163413),(913,810728206269186100),(914,657604719426961424),(916,229256563884092),(917,113260906021007),(922,3416445),(926,8523251547150365327510),(930,9445872508950864920789),(936,13577312604388730732585),(942,1044962122512392367),(947,138554573168781),(948,508966136084504593),(955,1441214007326769193),(960,20737630312),(965,1387164214124421140),(971,76171551124783157739258046),(975,544992733073539092),(980,950360137830490262),(981,711649014467035166),(988,855784546662424726),(992,9445872500154570481852),(994,1121500773102297223),(996,139104396042430),(998,126459138834519),(999,940903649198728926824843747388),(1000,815235655193903188),(1002,824258248953725061),(1004,1085491220020134095),(1006,9445872495206566863053),(1008,1121523864859746457),(1011,107598382910851808959569961),(1012,1085494517078286505),(1014,824251650810216583),(1016,1657393389933207569),(1021,1387164214594281513),(1028,7969880750134456909957),(1034,138548934582325),(1041,8449599696438547423365),(1045,1491011),(1046,68915560935102388437680265),(1053,544992733677715504),(1057,15436906596),(1058,1878056573977665577),(1060,1117012568181407864),(1062,1878060425221546020),(1063,981901280825409620),(1064,7268841412844082880644),(1065,56826192026963158104268957),(1066,9150409303414520447096),(1067,72844459150362295791755409),(1068,1130504673687732372),(1069,4612194980714644938793),(1071,1116972980930379896),(1073,123710025072775),(1078,837766848812695697),(1086,119989023840511190087385094),(1093,116561924366473),(1099,1878069770869022805),(1103,68916889258320926755881092),(1107,63475357754257671850197139),(1109,69521536486930946463096982),(1111,77379738772829882695811100),(1115,828761848849604741),(1116,855785096552554646),(1117,138550679928919),(1118,779213455781740692),(1119,4612172464368527114300),(1120,4612194980717128228900),(1121,3416421),(1122,1387155418501259289),(1123,194072191664188),(1124,131401304367238),(1125,1071984270166614182),(1126,140753462083795),(1127,9445872513899875238061),(1128,66498963570875804693971084),(1129,12080046132),(1130,1130524467246309524),(1131,77380587570808037050065044),(1132,140754468831452),(1133,9187334333253817720985),(1134,6936791010669057171596),(1135,76169374120719644240347284),(1136,37783101313563760603562032),(1137,37783101322573159686963280),(1138,981885336094474395),(1139,8707854093673298853940),(1140,169878707732528),(1141,140754468700348),(1142,833265447134494760),(1143,1130533264211607716),(1144,139104932921560),(1145,828762947891486870),(1146,69217792367483099657863301),(1147,824246153319202958),(1148,828762948696793238),(1149,3416405),(1150,8560329705973257527465),(1151,1337624618223345684),(1152,3449173),(1153,833250051756556328),(1154,140754468831420),(1155,139103322210492),(1156,472948712273240629038416101524),(1157,689132662241525788),(1158,6715303975492518330420),(1159,9445872508951536042172),(1160,1153060608666992819),(1161,6789226075724801294471),(1162,846777897163399315),(1163,959370087072440467),(1164,2793801),(1165,472948712347041113383357358228),(1166,7010591510957722378375),(1167,855785096552300691),(1168,9445872513898734067869),(1169,9335025395928627650708),(1170,7822126636516986896468),(1171,105015844151461),(1172,3416373),(1173,833258850064728118),(1174,9445872508949925167261),(1175,382843355748802580),(1176,53332018634781),(1177,382843355278901268),(1178,12544812889799286751252),(1179,3837377677627759034388),(1180,8781695141206178586793),(1181,9334881264245931221140),(1182,105015642783906),(1183,990909029164671124),(1184,3514709),(1185,139104932921528),(1186,1153058409375244457),(1187,76473118411300978417803400),(1188,1153060607593250925),(1189,53803323994527478711566364),(1190,950360688727212182),(1191,1153060609606516829),(1192,9445872513899069612189),(1193,9445746394416664862917),(1194,689133764974657566),(1195,101166009729078),(1196,77380587633869427754893516),(1197,209460992057364),(1198,563000534983155732),(1199,563000534513197076),(1200,69823804902881143901438114),(1201,68725651185700),(1202,4612100382582011887636),(1203,1711436584387518493),(1204,176475643224084),(1205,8301958157414907936913),(1206,1878069770868924493),(1207,1121498015665127448),(1208,4612194980716322660377),(1209,3449161),(1210,85772108308504),(1211,4169419057209629024294),(1212,13577312604388730724400),(1213,1153058409308151977),(1214,76473745654672370307825840),(1215,100065759387672),(1216,1878047777884643353),(1217,138553901154391),(1218,140754468847838),(1219,10604445793),(1220,544759510679549846363074363538),(1221,13826056326),(1222,13826056359),(1223,83572547723273),(1224,76171182117838041390874820),(1225,623994324093810174514053849224),(1226,1139514621721690274),(1227,3449129),(1228,9445818464106941358256),(1229,125356540198999),(1230,113260906135695),(1231,1135011022027194523),(1232,229256563753020),(1233,623994323909329235074650570885),(1234,1080994217999040653),(1235,9335097462319832735908),(1236,1139514621251829917),(1237,13134550210373489172521),(1238,229254349103172),(1239,15302312036),(1240,1126024165750956215),(1241,1932097572764876880),(1242,89464348029142593159110694),(1243,89464680070535919931039782),(1244,6789226072426266509462),(1245,116558836539476),(1246,14966907031),(1247,1950127363832848409),(1248,1531277205324603421),(1249,209463139803204),(1250,563000536661000252),(1251,1603336997244936233),(1252,562996687229329433),(1253,123157516910679),(1254,1153058409375260853),(1255,563003285439946777),(1256,169333179719700),(1257,187475121578004),(1258,563000536660877337),(1259,8560320698774942154901),(1260,100067638435892),(1261,9445818464106941382829),(1262,1044961022799618212),(1263,10920940892388331929625),(1264,138000387637410),(1265,10920981455571303841800),(1266,208915598811181),(1267,3514697),(1268,2695465),(1269,186923755470933),(1270,810733700538114069),(1271,1085491220019667089),(1272,563009333223923732),(1273,10920981424784978264089),(1274,68725651185684),(1275,12101519014403300991001),(1276,549700692219197857197899096214),(1277,131956831289431),(1278,1026919676791791668),(1279,1026920776303419446),(1280,633901773527709959895014596805),(1281,5192923329041194566386265514852509),(1282,846777897297813668),(1283,1153045214564843613),(1284,1040433780048076967),(1285,76473413554725100480798930),(1286,1121496924677243028),(1287,126039224602988905170174037),(1288,1153058409375604949),(1289,12101532525202183102489),(1290,131956697014313),(1291,14610298737421724516418),(1292,851279847053607069),(1293,9335169517714511872120),(1294,139104932970718),(1295,1130506872711053460),(1296,186923755413524),(1297,8560320698774472466596),(1298,4612172462718655832124),(1299,3984965149813216165956),(1300,10920981453922841731110),(1301,31435797858550565071781896),(1302,1121499673590669445),(1303,756695457309204614),(1304,828761849185280148),(1305,9335174029560946065580),(1306,8117414155483744444549),(1307,1121499673590669476),(1308,92368640614409),(1309,1121500773102297238),(1310,9335097462319832473764),(1311,1535741218305245192),(1312,89620802109591),(1313,3481897),(1314,176480005619772),(1315,140754468847806),(1316,6715326459403781218327),(1317,131953610063959),(1318,3481957),(1319,11274739752),(1320,8560320698775009263749),(1321,6715317487940734992405),(1322,8412562077158187901096),(1323,14227767351),(1324,1126030763625996447),(1325,7674638263315883761806),(1326,16912449591),(1327,8449599696438547349637),(1328,1126024165952250003),(1329,8892402623949275848863),(1330,1085494518890291359),(1331,1121523865061089433),(1332,1121523865061073049),(1333,16912924796),(1334,810733701343641625),(1335,1531292598487195668),(1336,1121523864859648153),(1337,124258908332187),(1338,594278926303732229409510375560),(1339,6494042135699504857224),(1340,138548935098465),(1341,7674552683927042113669),(1342,98966650495028),(1343,136901614051380),(1344,7674638264415529607304),(1345,1153058408905744568),(1346,1121528813870391480),(1347,1044962122512515238),(1348,1121523316177813670),(1349,86871620378757),(1350,8117414164280441471121),(1351,1153045214430691535),(1352,3837337145231918268424),(1353,1153058958661370015),(1354,1062975421308764229),(1355,633901773527669423100053332116),(1356,896317493198864519),(1357,846777897162416149),(1358,3984965149812545060872),(1359,8117414164280978415764),(1360,8781695141208258961583),(1361,131951059410985),(1362,569516195697485668369336287366),(1363,972878685790216327),(1364,7969822201691711414405),(1365,9445746394416664912029),(1366,569509848836932697064733999257),(1367,1071983720074371111),(1368,140754267390063),(1369,972894630654935133),(1370,1121523316177961144),(1371,9187564043226247266488),(1372,9334881263145278742681),(1373,633901773527669425848832401556),(1374,75564874335441879278280861),(1375,105014636109975),(1376,9445872513900143747260),(1377,1044962122310688903),(1378,7969952822025031950489),(1379,140753462124734),(1380,9445804949457486725286),(1381,1022420481855627428),(1382,12101573076290526912520),(1383,1022418282630906004),(1384,9445800442560801079501),(1385,8449626707038779580580),(1386,12101532530699741241361),(1387,8523224525002509566087),(1388,8191210148874180280465),(1389,1135011021691650204),(1390,8449437547608159715461),(1391,1076461478293684399),(1392,9445872477612367298735),(1393,9335178538108174434461),(1394,1017928977191755954),(1395,8191183131675536384150),(1396,12101519022650443505689),(1397,6789226077374270161046),(1398,8892344050210917417096),(1399,1080961229026295973),(1400,77380587359119061139497122),(1401,9335174018562809831586),(1402,1878069769794920477),(1403,132506655170758),(1404,7969952822021810364549),(1405,74959267587872811111186552),(1406,7969822202789947973780),(1407,77380587633865579531305157),(1408,9445818455308029493410),(1409,4612194980715181514760),(1410,9445732860525622345887),(1411,1135032458745126981),(1412,68914417101837637952241694),(1413,125355601207437),(1414,6789226075725002719382),(1415,9445872498503289585822),(1416,15385724105081305604164),(1417,98966516506685),(1418,72544293960510362747117716),(1419,633901773527669423098173825172),(1420,1121524411662205030),(1421,1878069771674361916),(1422,4612194982366663901201),(1423,6752265019837868179496),(1424,6752319063033396625460),(1425,41210956504520872596315453320611438712),(1426,1085494518957400233),(1427,860283745827127432),(1428,846777897163571333),(1429,68916889132195395157598356),(1430,564567155771016743521914953876),(1431,12544240884268098887705),(1432,12101573076292473487368),(1433,140754468716734),(1434,633901773084911518939671339176),(1435,71335183677961894102401192),(1436,139104194666718),(1437,3023129),(1438,229258174308420),(1439,1117018059497611305),(1440,1080994217999442092),(1441,846776247694557221),(1442,1153060607593251003),(1443,8191210140077483237511),(1444,1085491220154384529),(1445,9445872513899875115196),(1446,1153058409375260841),(1447,8117540287063797440645),(1448,7674638254518985359493),(1449,633901773896640259143288258580),(1450,1139547611097137321),(1451,1153060606586691772),(1452,68916889244808477129744541),(1453,1040457421293019305),(1454,74960337607122626161082516),(1455,1153060607727427743),(1456,229254953140309),(1457,1603372184301797477),(1458,139104194642110),(1459,139104932954300),(1460,208915598639163),(1461,1153058408301519029),(1462,121510263562405),(1463,9445818460808339390640),(1464,77380587498732848476881044),(1465,1135012121739755550),(1466,9187437916045448609949),(1467,12101532530699875459097),(1468,108312969494662),(1469,1026940575633997924),(1470,76171551124778208997392574),(1471,10920940892388331913241),(1472,28455149672),(1473,1008928926910234782),(1474,1085495069048881318),(1475,1121523315976298665),(1476,25233924209),(1477,139104395632813),(1478,8892262985418564313228),(1479,139104395952316),(1480,15436030038),(1481,1085495069049110694),(1482,1819512527466668073),(1483,8892375605650314944687),(1484,1491065),(1485,119860593524822),(1486,4219251282054889266484086431613062),(1487,130857119236286),(1488,9335169515514481582200),(1489,5192923329041046992433677784809634),(1490,1121528813870047413),(1491,8412688192243149996164),(1492,71335183677961896854192325),(1493,8892262976071775912072),(1494,9445872508951535780027),(1495,139103389237426),(1496,76473745596095335159365794),(1497,56494340006370119198547019447044317190),(1498,1121496924676399141),(1499,633901773896662832675353378978),(1500,1477288986652753928),(1501,1026940575633998021),(1502,68916815471344631917691028),(1503,1121528813870366817),(1504,828762948696719399),(1505,139104932839614),(1506,9187564017384837398582),(1507,1126021966526472382),(1508,1080987069898653895),(1509,103366442524835),(1510,9297978721614351212598),(1511,1878069770600489028),(1512,959366236432547868),(1513,1878060425221546052),(1514,564557484106178380711255556244),(1515,1080983771162443888),(1516,846779546430898324),(1517,70126220951332925597876358),(1518,9445858997602965242062),(1519,1391669466240679972),(1520,3837377681477190844452),(1521,8117490733720443977873),(1522,12214657110),(1523,1153060609002741965),(1524,8892267488468435869836),(1525,1153058959734988959),(1526,15435743287),(1527,8523224525002509770911),(1528,64382089111547529435299997),(1529,68916557090809215412502669),(1530,136905372795096),(1531,1126024166489415858),(1532,1044962122310926447),(1533,128106796458149),(1534,981897982155882520),(1535,1121527164670107874),(1536,981886983952621719),(1537,119860996235415),(1538,126456051843159),(1539,633897842415561106884668891286),(1540,1139547610023395481),(1541,136904298922168),(1542,9335178533710866424028),(1543,9224389970231557505170),(1544,5192923331458787924176897320853652),(1545,9445872513900143747292),(1546,5192923331761425261500518847054021),(1547,563005484933226556),(1548,12101532542245754421256),(1549,136904298659993),(1550,65288783485265699161669767),(1551,1711436585461653557),(1552,131404995559591),(1553,7969822201690033627269),(1554,55314555042511816999641128),(1555,1139547611097399480),(1556,1121528813937426616),(1557,7969822189595405721735),(1558,972878684850651271),(1559,564565040003244952883033219204),(1560,68915560935102388437680260),(1561,7674638263315883761800),(1562,8892375604550803300525),(1563,1080956277666684968),(1564,1153058409979633848),(1565,1062977070912282788),(1566,1139547611097505976),(1567,136905372770488),(1568,6789108968389319204997),(1569,1121526065091354820),(1571,6457112614357020278920),(1572,450660955346230907172350394502),(1573,6752265018737282056222),(1574,9187519006128649724039),(1575,136354877866071),(1576,69520245219352135872135336),(1577,1121527164602982497),(1578,1153058409308528824),(1579,77379443638467942919012514),(1580,9445872506202488479932),(1581,3984965149813551693844),(1582,8449437547608159789189),(1583,1126026915805282482),(1584,563012082606710825),(1585,990910679573217413),(1586,70126147164364328347664516),(1587,139104932790456),(1588,139104396026076),(1589,9335025395928627650713),(1590,1153054010657595551),(1591,9445732859425439604886),(1592,9445872507299181199522),(1593,986407079945396372),(1594,1013429776952729733),(1595,16644882519),(1596,77380587633858430155210914),(1597,15436529751),(1598,1153058959735447774),(1599,544759511306613043529272934533),(1600,1697914238821498888),(1601,1153052361591742654),(1602,1153054010859184318),(1603,8191295734861366812822),(1604,169330495365149),(1605,7822243731756700311687),(1606,1067452079008948356),(1607,1040455772629680294),(1608,7969709596305850957959),(1609,1153052361591603359),(1610,1153054009651085471),(1611,9335178530960543547549),(1612,139103321890973),(1613,238048294379540),(1614,6715425574331791884309),(1615,139103321948317),(1616,9335178538108174377117),(1617,10330568524683177787400),(1618,9187325324955051303060),(1619,596757225156315465995416518806),(1620,972894631594926228),(1621,196266852524068),(1622,6789217068525815013509),(1623,136904768757976),(1624,1153058409979633880),(1625,1153058409308528856),(1626,8302007727800557535380),(1627,633901773564490841007171281028),(1628,1126021966526398639),(1629,8449626711987856973988),(1630,71637304344289428509073540),(1631,71335183677961894706487477),(1632,169334790389813),(1633,544759511306613043529272934545),(1634,9445872508950931742893),(1635,990910679572709523),(1636,77380144857966262831538351),(1637,9445872508951468974180),(1638,623994323909329235074583462020),(1639,1153060608667254995),(1640,633901773527669425846952894612),(1641,1153058408301502617),(1642,8302034751047790600349),(1643,1657386792662138897),(1644,1135039063399170237),(1645,9335065929974743187652),(1646,1121523315305283753),(1647,2695489),(1648,13577312605488242360361),(1649,1711436585126035509),(1650,9335097462319832473769),(1651,8892253978219175354504),(1652,9445818463007429746864),(1653,1117020816129425449),(1654,8892375604550803497156),(1655,70126147096801536703266948),(1656,1153058408100200601),(1657,9297717489193711812632),(1658,138551150149807),(1659,70126220762173494038659208),(1660,950360688592978068),(1661,9187437930889862357145),(1662,175934679785520),(1663,229254953082900),(1664,69823915520293541906776200),(1665,1603338648727232548),(1666,70124486754712069675851909),(1667,8892344050210917433480),(1668,1139547611097530552),(1669,136905372795064),(1670,136905372786872),(1671,8449563661043385147557),(1672,7969889757333711667335),(1673,139104060448988),(1674,139104060448981),(1675,8523224525002509721750),(1676,7859141737249454194841),(1677,1121523864859762841),(1678,9335097462319832539309),(1679,70124486763719268796407943),(1680,76169005104756330701701150),(1681,136905372401833),(1682,235852022906965),(1683,1139537714419056847),(1684,136904768757944),(1685,1337628469937086500),(1686,1153058408100176025),(1687,1531292599292960788),(1688,1121496924475875481),(1689,16040648838),(1690,1044962122310926470),(1691,1648378493358686247),(1692,1044962120431952038),(1693,1157556511042060466),(1694,1126026915335233695),(1695,855786745887121574),(1696,9445854489604955504793),(1697,1121523865061089449),(1698,131957302001805),(1699,74961665912316317052092564),(1700,1139547610023387289),(1701,2535563671855448907461402672087084),(1702,1130524467044843668),(1703,9335178530961348853917),(1704,75564874335441879613825181),(1705,13826056343),(1706,16643981367),(1707,2031798),(1708,9445818456959444689053),(1709,13577312602188096593959),(1710,13577312604388730732561),(1711,1022438075987951764),(1712,1121522215793647785),(1713,1121515609998917656),(1714,70124486763723117422649479),(1715,1153045214430691487),(1716,9187559531922454118424),(1717,1139547611097129129),(1718,9150292209824074612856),(1719,41210895657292061641304181479193124984),(1720,71939646596753318401589398),(1721,1071983720276615337),(1722,1026913079789002789),(1723,89617714692196),(1724,60150848751903525773131908),(1725,9187550527476676395062),(1726,13577312605488242499632),(1727,5030572427419925521216253430218872),(1728,1008926177124515936),(1729,9224371949784257519766),(1730,9335047910074916995096),(1731,12581147888162202624041),(1732,8560118009301034123397),(1733,1153060608667254963),(1734,1067474069576982676),(1735,824258249356419222),(1736,116010960257179),(1737,8707908163811694452869),(1738,103915929854108),(1739,846777347407683748),(1740,8449433044008532385925),(1741,9224444015624163000482),(1742,15089819494548301324294),(1743,8117526774614708363397),(1744,37783101282034714451288105),(1745,5111721883152247919017177722159257),(1746,1071983720075411495),(1747,13826056329),(1748,132506655170726),(1749,89464348029142593159110664),(1750,855785096552554662),(1751,972878684850643080),(1752,10330559516384411435016),(1753,75566202600093828680941714),(1754,7969952807728494739589),(1755,12101532543345400348740),(1756,116561924366485),(1757,6752319047086786379806),(1758,11363649242107258052628),(1759,5608368697541545656344),(1760,8264573720276410548248),(1761,68916630855267512113897604),(1762,623978001639660807331530440857),(1763,55616823417928518548480145),(1764,1153058958661312671),(1765,824258249155092630),(1766,1153058408100192409),(1767,67706598221985866740187232),(1768,6789226075724398706840),(1769,1139511323186667673),(1770,9150301217023463555192),(1771,1153060609002873052),(1772,208915598770235),(1773,824258248752439446),(1774,7951437456570546440298380358909958),(1775,59847953106111429574983815),(1776,9335079376994097872926),(1777,119688268305299409180672066),(1778,1783483730783207455),(1779,76473007717346079250292900),(1780,8302030215556687446044),(1781,1035923583082487951),(1782,71335072983970160288530573),(1783,104465954168995),(1784,12101532534548031938567),(1785,614085361104005152326634086421),(1786,77380587593330983257538729),(1787,1139537714419056815),(1788,1085497268072390852),(1789,76473302878739515617616004),(1790,981897982156111924),(1791,6678424000340991131676),(1792,9335079442970500636820),(1793,1135039055814598697),(1794,981897982156128310),(1795,1135026966690889852),(1796,1035947774888738918),(1797,140753462124766),(1798,1085494517078237350),(1799,101167217795220),(1800,55617339985315975245586585),(1801,136350113407127),(1802,981897982156013608),(1803,77380476912862689488027807),(1804,76473450421188899007381663),(1805,860289794953199775),(1806,633901771461431403417720602772),(1807,59243416400319521383055493),(1808,1040457421158686884),(1809,9335138000211553984674),(1810,9335137994714465509540),(1811,72544367756494956485927062),(1812,810733705034899477),(1813,9187519004478375534726),(1814,5132068672287477190466748827205777),(1815,107599010140684363212816420),(1816,1040457421158785193),(1817,9150598491985956544632),(1818,83572547641368),(1819,9335065932171148804253),(1820,9335065933271264411805),(1821,8264848494286016135264),(1822,1085469776657326242),(1823,626464157218677831915835392145),(1824,8301791506080041599006),(1825,1031427681043259561),(1826,860288145685758111),(1827,9445872499604948762782),(1828,8892375605650314879142),(1829,981897982155915292),(1830,1153045212417122463),(1831,77380587633858429484122274),(1832,6678405983748827086872),(1833,6752323575429251383431),(1834,1008928925768999008),(1835,77682671429221313106223254),(1836,1013432523919114270),(1837,75566387153120552895791250),(1838,9335178522163913654445),(1839,15436374103),(1840,8523224525001905586323),(1841,9335092956520913322141),(1842,626467483794107368471923015837),(1843,5132006758358891010183686918422676),(1844,1117016417612955768),(1845,136351656640599),(1846,619027450555899340452879679642),(1847,9187564043776003080376),(1848,8302039248048468779060),(1849,9445818456959444811983),(1850,9150598493085468557432),(1851,1067455377946484898),(1852,824248351939559476),(1853,9150409306713055330424),(1854,126455917502516),(1855,9187519004477435986054),(1856,3136252751050656874504),(1857,9150287705672744869909),(1858,1035908187637710935),(1859,5756068766865921843224),(1860,9150598490336890331256),(1861,9187491959788853706900),(1862,1121522216397635753),(1863,98966247841844),(1864,3833831032339546779526326211854472),(1865,1116997721619628086),(1866,136349911810073),(1867,98965710970932),(1868,9150409312211687112791),(1869,9445818456959310561425),(1870,5030493198955106028512255415451768),(1871,9335137992517053251729),(1872,74961702855362755492569208),(1873,9187307310002356404276),(1874,136349912072312),(1875,1117015316825890936),(1876,9335178533710396661980),(1877,9335137994716478775460),(1878,9335119980315284979874),(1879,105015642824869),(1880,9187559513783263952992),(1881,139104194666686),(1882,136905372786917),(1883,8117553768172308562060),(1884,9335065932723052249140),(1885,1135039063399112876),(1886,76171182117838041390612644),(1887,123157517402199),(1888,1603340847951945813),(1889,126454038454296),(1890,136349106503705),(1891,136349106503711),(1892,454910295635566612),(1893,100066161770521),(1894,8781690634858308878470),(1895,9187519006127642976407),(1896,100066162040857),(1897,136350046027873),(1898,229253879078941),(1899,6789226075724599992467),(1900,1153058409173942441),(1902,126458870366295),(1903,1153058409308037273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2600543,get4 s2600543 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2600543 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x399c0848c7f10a9 0x355c24887ef05c2 0x12cc25784ab1092 0x2e4065879b1be6) (w 0x223c3bd81ef023e 0xc4c7644c458bc2 0x7bc71c879b023e 0x17843f7888f188a)) (q (w 0x3a4403388549be7 0x15a43168d8b1a2e 0x31dc49b8c5b0362 0x17843f783691d32) (w 0x12ac424848d05c2 0x154c0f78df3095e 0x17843bd888f188a 0x112c6bf49379aae))) (q (q (w 0x11a262dc109188b 0x106c62d4d7f8236 0x311262dc2e10976 0x106c62d8d4701a2) (w 0x311617084bb0bc2 0x31146a3c19d0f35 0x17843bd8d570bc2 0xccc19b4937926e)) (q (w 0x168c1a48a468667 0x31162488e36866f 0x171472283eb02fd 0x15342ba83fd082e) (w 0x3aa42e88eaa882f 0x7246808c769be7 0x24ac41f885500ce 0x35ca680c5e10ef6)))) (q (q (q (w 0x12344248c770b42 0x26e42c1862508fa 0x223c3f78d010c02 0x17843bd892b107e) (w 0x37cc0e181749a03 0x58a606c575181a 0x17a46804e378612 0x7bc2a989371136)) (q (w 0x69c6444d018bc2 0x119c248879b0196 0x70c2ec8eaa834f 0x4347088c0711f2) (w 0x95c03388f49c73 0x26e463881e510aa 0x95e3f783291352 0x23d6242893d1c8d))) (q (q (w 0x95c48286290b06 0x95e3f78e390c02 0x1ef412b81850f35 0x7bc41f892b1c72) (w 0x226c3bd85530fde 0x340425d85e1126e 0x26a471e859e830b 0x38f467442578642)) (q (w 0x15342ba8257175a 0x6162f4818484af 0x1784447810303dd 0x154e0c487bc8a9b) (w 0x6842f081850a9a 0x17a42f0883f030a 0x15360f7864b030b 0x167e3f489a91745))))) (q (q (q (q (w 0x1fa641b8d49110d 0x1dca49bc2ed0a66 0x2d3441b4ba392f6 0x2e8c3b24bad9632) (w 0xb8c2fd4937926e 0x24de2f289369747 0x2eb45a686d31079 0x6243da46d39632)) (q (w 0x3812674c103175b 0x31e4680c47d091a 0x180459985a11bee 0x1f2c4198d7b106e) (w 0x12cc7684d7b8c1a 0x2c643698b4d1066 0x221c08187b48da7 0x39646bd4b1992f6))) (q (q (w 0x179458ccb191066 0x7bc0c289370312 0x4346034e398a9a 0x38f60c887b4980f) (w 0x25ec3b987e3180e 0x3b7c41b4c079ad6 0x20da603cc070eca 0x17ec2fb82e30a92)) (q (w 0x106c6038119089a 0x38e4603c5e50976 0x7be2a681ef030a 0x153625a84b71c09) (w 0x311271cc9a90c51 0xc461888e290ebe 0x1a746fb847d18f1 0x1a763af86011666)))) (q (q (q (w 0x15f472cc4b71609 0x26a431486271b0a 0x2fae3af860117d6 0x189c6c285831cb1) (w 0x1d7c30089a90c52 0x7be2f481ee9b0b 0x39660dc83691265 0x2b32733c0471315)) (q (w 0x152c4494e9980b2 0x6b46074eab8a8a 0xf9c5994c0f8022 0x24421f3c6010c86) (w 0x244615c8ca509e6 0x2a22768cd3317b5 0x24d276dc38103b2 0x2044082805b147e))) (q (q (w 0x11547024a3f89ca 0x3b86300862906aa 0x287a771c5810c49 0x9742d44a1f9616) (w 0x3b9e55e82309dcb 0x8c2774c23d03a5 0x11544244eeb811e 0x13e46fd84fc9ddb)) (q (w 0x226c29688b09bf7 0x3bc602485149ddf 0x173a779c5a30a25 0x15d4487849d077e) (w 0x1e2e494878a893b 0x5fc0bb84ad11c9 0xb640f88ee69deb 0x8c45048ef29dcf)))))) (q (q (q (q (q (w 0x174467281749de7 0x3bde242862882eb 0x16642cb83b30461 0x174430186050136) (w 0x3b9a77cc57b0afa 0x15f41184ee79c8a 0x18145cb862d1df7 0x171a77ec6290ba2)) (q (w 0x2a0277fc57d046e 0x35441184a8184f2 0x1d7c19488f49aa3 0x2d4c0648e2917d6) (w 0x167463846238c46 0x188e311862491eb 0x23d64d4832911e9 0x250a5f5cccb1109))) (q (q (w 0x3bb43224f0185de 0x15ec638893d0b36 0x1fbc48286290afa 0x2d7a776c64d0c02) (w 0x16d46384f039d4e 0x13845d48c429e0b 0xc0e94ba98a96 0x375c1ab8a1a9e0f)) (q (w 0x2cdc11a84fa9437 0x3c2e2f288049e13 0x17e42fb82e50899 0x3c162be8f049e1b) (w 0x210e2a28e591085 0x15145b38e5f1e09 0x106c32b84bb1e1a 0x177422e84189cbf)))) (q (q (q (w 0x3c1450e8011035a 0x117630086570b6a 0x303a2dac5e50f29 0x18942da88f5090a) (w 0x32c3008e5f08ba 0x3c342a284e31086 0x117620d86570976 0x39f236fc1b90dbd)) (q (w 0x106c786854508ba 0x266a22ec4bb0cae 0x14d436f48439cb2 0x15a477c894f181f) (w 0x195c4cd89050cae 0x303c23388ea9cbf 0x386e1a08e1a91d7 0x195c2b488eb0f99))) (q (q (w 0x195c72f890511d7 0xda465584ec9cbf 0x2f82655c5350372 0xfc46f8866d08d2) (w 0x32ac422855d0d7e 0x20ac29a81b906d2 0x266c336c0bf019a 0x2d9a421c8430612)) (q (w 0x210c72f854511d6 0x19b63368e589087 0x15a4475c381144d 0x171c5c28a2787de) (w 0x8c4129825912fa 0x16543e48eff05ee 0x27625c2c6570a8a 0x38a222ec45d1086))))) (q (q (q (q (w 0x2d9a421cd49193e 0x1f6c7868be19e0a 0x39646654cab8cae 0x195c20d8cab1086) (w 0x1fa63f487729087 0x32ae3af88f51c51 0x35243ed88f50f21 0x32406586571956)) (q (w 0x195c4218beb1cb2 0x15a42338c0e9087 0x2fae3008b670c52 0x3c02607c4910b69) (w 0x137a1e9c65707a6 0x112430086250b7e 0xf4c2a28c0f12fe 0x32c06486571396))) (q (q (w 0x266c72c845d1086 0x241a1e9c45d1086 0xd5c75c8e7d170a 0x27f440d87c70cae) (w 0x11741e9881d0a6a 0x13ec5ab86f887a7 0x195c56085d109f2 0x27a22ec54b0aea)) (q (w 0x9c011800907d6 0xa0c0d8850106f6 0x17142e78b53046e 0x12442668e291b2a) (w 0x3c34172848d08fa 0x152c2fc85f70aea 0x106c22e861f0cae 0x103c5d48c7b081e)))) (q (q (q (w 0x2ea473e841b0aea 0x106c1e98575081e 0x3c342a28f0a8507 0xf4e32b841b0976) (w 0xaec30681891c81 0xf4c4008d490ec2 0x2eca141c2830d42 0x279c4a083f11be2)) (q (w 0x271a1e9c3690a6a 0x217445483d30dfe 0x1fbc47a43d386d2 0x1fbc77e845d8cb6) (w 0x223a2dfc4910cb6 0x32c3cd83d308ba 0x3c14316445d9cb2 0x196c3f785bf08ba))) (q (q (w 0x1e6c1e9888f0922 0x31dc6ab8e590196 0xb465b849c87a7 0x13e427d8f09047a) (w 0x15d429f84e1166e 0x1276086813088bb 0xf4c44d845d18ed 0xa0c20d8827101a)) (q (w 0x14fc61d445d8c9a 0x196c0d38dd68b7f 0x20341e9889b08ba 0x17ea141c283104e) (w 0x91c0ac43d385ca 0x31c42d189a888bb 0x12e40b8815a8b8b 0x31c20b8ca47143a))))))) (q (q (q (q (q (q (w 0x171441e45cf8b46 0x31ea2e2c3290fd6 0x16a4523461f87a6 0x189456889588b53) (w 0x27c12a82848df3 0x391439e4255814e 0x210e1728afc8e7b 0x217642286af06a5)) (q (w 0x291a4e3c6051d59 0x23cc2a084b71dca 0x4347868b5f068e 0x39545af4ad185ca) (w 0x160c7228d5096a7 0x12643124ba98c56 0x4641774bb38b02 0x15047868a4a981f))) (q (q (w 0x27ec61dc4bb0836 0x3b0a655ce591132 0x12ec22687711966 0xebc4a78420996f) (w 0x1c4c384867911f6 0x119c4d986a6929f 0x15a45b38625075e 0x14ec300894f0b66)) (q (w 0x3b421d7c3f704de 0xebc655494f8006 0x171415d866c875f 0x30ec44c8beb0612) (w 0x1716065879913f6 0xfc4260855f1afd 0x1afc37687091be2 0xda45f58309108a)))) (q (q (q (w 0xfdc29d80c9026a 0xcdc4d4455f84de 0x119c3d98b170cdb 0x26ce3ef84c10322) (w 0x16445b38cfd148d 0x16cc2d88b178ad2 0x1bdc37886b50e1a 0x2e42af87931366)) (q (w 0x9bc1fb853b0196 0x11a42f488388de3 0x10746f883f10236 0x1c444b986f30982) (w 0x3c342c88ce10e16 0x106c378854118a6 0x14ec06481350976 0x157c3e6411b87ee))) (q (q (w 0x2b4471e44698236 0x32dc2f28c050976 0x171408d846909ca 0x46e20d83af0192) (w 0x2fac5b385831131 0x24c458287990652 0x1fac3dd8bc30692 0x10821d7c4a90946)) (q (w 0x338438488fb097e 0x14ec2518a1d0b22 0x160c582446987ee 0xdac3f288950f6e) (w 0x107c5b3820900aa 0x12fc184829b13d6 0x1ad434b88fb06a6 0x98467087130e12))))) (q (q (q (q (w 0x28745e185910662 0x11a406480bf026a 0xebc29d83f704de 0x128c25384a50952) (w 0x19b4314411b8236 0x64423387a30537 0xdae30087c30982 0xfdc29683690711)) (q (w 0x1bbc4b986ed11f6 0x38544d48ef68713 0x314c5d985a10b46 0x201c1b583891006) (w 0x1e1430087f90f86 0xdae78583f7033a 0x12a43d18b5f0d41 0x46c405836b0946))) (q (q (w 0xdae0c487ba8237 0x266a1c4c3c112b1 0x311411085a318e2 0x60c6f043af8fbe) (w 0x1e4c4cd8e590576 0xebe72c8885075e 0x1c62f837b19dd 0x3602234c541035a)) (q (w 0x11a462289a91dee 0x168c2d086011766 0x11a62a084e117fe 0x150420d8f0d1395) (w 0x1dfc0c48758894b 0x130c7718bfc894f 0x129c0ca869d0956 0x129422482ef0206)))) (q (q (q (w 0x17e45ff85a108d2 0xebc659854109c2 0x272a1d7c6010836 0x26a419485a318e2) (w 0x129644287db17d6 0x35243af85cf0621 0x129e22484de8623 0x129c25fc5e91939)) (q (w 0x256419483c10622 0x12942488ae30c4a 0x1e22188c0c90c02 0x1e446a484a58bd2) (w 0xc4606583111c52 0x11a471484490f21 0xebc06583111966 0x18b2188c11b0836))) (q (q (w 0xebe4d48629138e 0x12ac00984191b65 0x359c5478b0f09de 0x18942248d49195e) (w 0x2ecc57183210922 0x33a441b44a78c02 0x16a2277c7730bd2 0x1794277455f87ce)) (q (w 0x13bc6a48c7a89df 0xbdc19544ef9dba 0x17162aa8cae8b53 0xc4608d831109dd) (w 0x8842d18c710d41 0x1e12277c7c3188a 0x2004277866d832a 0x32cc76488028d3b)))))) (q (q (q (q (q (w 0xc4c34e87610892 0x3c2c40084ef0f0a 0x189234ec3110236 0x129c37c43898712) (w 0x1d843c284490922 0x180434e80c90196 0x106c08d83111002 0xc460f883428237)) (q (w 0x13fa1a1c37b1bf5 0xa4446d44a7847a 0x46a34ece450462 0x2c5c3a8411b8c96) (w 0x1b7435a870d19c2 0x1bb6325826f0dc2 0x464377c5e912dd 0x32cc2a0844d0bf2))) (q (q (w 0x24d4378c4bb0c96 0xfdc29d841b0dda 0x6246dd46f39cfa 0x306a37bc60d147e) (w 0x1bdc3b187a38dde 0x218c4c546f79036 0x11240ca87628f6f 0x20742348cb30f0e)) (q (w 0x1bcc40d8e7d0dee 0x192c3fa88250836 0x5c2234c2830236 0xe9c1e789a90b46) (w 0x18a44ac87870746 0x27ac233847311ce 0x106c37686f1103a 0x180429d87c70c1a)))) (q (q (q (w 0x39f41fb84bb0c96 0x14244794171904a 0x11ce1a3810d148e 0x8842d18c7113b1) (w 0x192c3e38e29188a 0x1bce08c87a28de3 0x5c440d8e7d0de2 0x46c3fa84690172)) (q (w 0x27a4598411b8506 0x3a9c2d08a5882e3 0x180424284991092 0x4347138a5888d3) (w 0x1f41e846f1868e 0x180458a862a8def 0x37451a47a388d2 0x1f9647482a48f9b))) (q (q (w 0x34f23fcc4691da5 0x6443de8ba91d4e 0x18043f7862b0b02 0x355c3fcc7f9100f) (w 0xc244068e591136 0x46c41383130f36 0x225464f888e912b 0x209c18483130f36)) (q (w 0x74c54a48958236 0xf844c58003125e 0x192452385190c42 0x26a449e85a303e2) (w 0x18043f787f90652 0x1e6c72c889b09c2 0x46c413880d033a 0x188644a811b1aae))))) (q (q (q (q (w 0x12ac63885e91c09 0x8846fb85a3095e 0x18043f78c451766 0xf9c73a47f98c9e) (w 0x36542c08c790c8a 0x18043f789070c4a 0x168446648958c9e 0x1fe40d38894919b)) (q (w 0x396444d8621111e 0x31dc08d8827101a 0x117c0a641a78236 0x2d4230841888bf) (w 0xa444d88307016b 0x223c3278cd088c3 0x13943d187bd0322 0x1886065879b0172))) (q (q (w 0x40c2348807111d 0x1fe60c8888e8f47 0x1e8e3d187bd193e 0x217a403c11b1cd5) (w 0x26f416c489580ba 0x7c469c86491196 0xca44d4893d0b46 0x1fbc2ad889b0c42)) (q (w 0x188630080cb0f36 0x4c2473c7f90f79 0x193c4de8da70896 0x1924523896107c2) (w 0x26a449e85a303e2 0x1e8c30083290642 0x1fbc20d862109c2 0x1e6c064877b0172)))) (q (q (q (w 0x209c0d388070196 0x46c627811b0506 0x23c1318ecc8507 0x384492408f8126) (w 0x1e8e1458d988c43 0x347a403c2e11239 0x193c1ab48e985c2 0x24761708d6486af)) (q (w 0x3842492c1ad1ba1 0x2864429492f85c2 0x24c61718e5690a7 0x23d249ac53b1d31) (w 0x16f478248f58c9a 0x26ce0818b528b7b 0x2421acc35906c9 0xb6c48d40918016))) (q (q (w 0x246e16d8e1c86cb 0x23a2b6c55d0ad9 0xb846b7408f84b6 0x24267078908938f) (w 0x167a51ac547194d 0x1964541459f8a8e 0x11be23784f6947f 0x97a048c3ad0121)) (q (w 0x1740a8425f81a2 0x13de4d48ba882a3 0xb7c1938bcb1761 0x2b462a08942952b) (w 0x3ca54ac2df152a 0x1c73c89570242 0x106c6338bb10022 0x2a5416f82bb0532)))))))) (q (q (q (q (q (q (q (w 0x2b4608d82df15a2 0x1e62571c44d17e9 0x25d258bc88d032e 0x6543b74b538342) (w 0x28ca5afcb530f22 0xc9c55c8b670482 0x2ccc6fb8c789753 0xa345fb8e049787)) (q (w 0x265411883550c52 0x2fae32586010f96 0x22325fbc05b1945 0x30ee3bc8c058342) (w 0x328422685f70a8a 0x2c5c3bc4c9f8836 0x106c22685f70a8a 0xd5c5c28ee0962f))) (q (q (w 0x27fc41e8d7b0a6a 0x192c28187cb106a 0x327c58b85e90976 0x292a58bc64b0c02) (w 0x292e58b82eb086a 0x25bc58bc1a11065 0x22145b0867e970b 0x1bb25fbc1a117ee)) (q (w 0x1dc46df842507ee 0x119c2fd8b8517ee 0x53c6508921089a 0x180414c841b0c1a) (w 0x1096525853b0c96 0x16c2598a491d01 0x192c4ff87651af6 0x10945af85e90976)))) (q (q (q (w 0x2ea475f44258a06 0x10941758c1b0ddb 0x2faa212ca4b0b56 0x2ffc2d085a30bd2) (w 0x10942a084e11a3a 0x24860ce8784884b 0x46c56884250d41 0x255c0908924884b)) (q (w 0x2d9a350c2bb1cf2 0x2ec4578893d0b06 0x2b8462883470d42 0xb7c14c864b18ce) (w 0x109408d86a18516 0x15362a68e16924b 0x31ea4abc341176d 0x17ea212c425124a))) (q (q (w 0x3bea492c2df089a 0x26a4314862d0c0a 0x181467282309493 0x1b4a302c4f70ba2) (w 0x1b4e0f7851f0a5a 0x292e1ab8d0118d1 0x20f429181891631 0x12ec36988351496)) (q (w 0x7bc28d85f7089a 0x1b4e08c841b0c96 0x7ba525c2e318cd 0x19642fc8ad18a36) (w 0x1b4c1718a4b089a 0x1b4e2f481190836 0x292e17682e30ec9 0x250a58cc52d03dd))))) (q (q (q (q (w 0x7ba5c2ca4b15a2 0x17a45c24ba98a3e 0x109621286d3170b 0x1892369c2ed1a81) (w 0x175416c4bb7878a 0x2fde2568ea097d7 0x1d743cd84690c09 0x22c4296889b033a)) (q (w 0xd1c28d87ef0f92 0x6c41e28e2488d3 0x193477686231e06 0x226c458857518d2) (w 0x11a4451851f0a46 0x223c0c288270c02 0x154c0818425034e 0x10943bd85e9107e))) (q (q (w 0x87413e88b088d3 0x6c444d80670a3a 0xa8c672885f1146 0x201c2ec829303da) (w 0x24bc47c88f30cf2 0x270418986e1068e 0x106c447833d0f36 0x61428d88270fde)) (q (w 0x4340d382e1084a 0x2c8c45842a388d2 0x146c28f852d1146 0x339439e433d85c2) (w 0x105c424460589c2 0x196c23e848d17ee 0x228c29188b11d52 0xcf444d81750c0a)))) (q (q (q (w 0x1fbc170810d0546 0x69c0c2851b08d2 0x31b45244175884a 0x10940ba8d568547) (w 0x193412b8ba082eb 0x239a12bc7ef18d2 0x26e20bac42502ea 0x3abc4e3433d8096)) (q (w 0x16543e488551b12 0x147c4518a3503da 0x146c3f78a1b1136 0x105e495883f0c9e) (w 0x33942d0833d1315 0x226c2708d7316b6 0x22c4291852d1146 0x1fbc41f892b082e))) (q (q (w 0x6140ba85e90a36 0x5d621281a708d2 0x69e7228ad913f1 0x38c44a389a71115) (w 0x31c219ec4e1038e 0x19343f78eed1c46 0x22c4234cd571716 0x1f22302c42502ea)) (q (w 0x1934300833712ae 0x201e5a589048c47 0x18044a884251d49 0x39da445c1750c9e) (w 0x2bc4158890514aa 0x222c482c2dd15c2 0xa2c21287ef09ca 0x2baa4a3c64f02ea)))))) (q (q (q (q (q (w 0x2bc442a82b1039a 0x226c44582dd0f46 0xa2c21287ef128e 0xac6447864f02ea) (w 0x351a445c5250401 0x6843bd49479ba6 0x20fc0ba894712a3 0x109441f82b1084a)) (q (w 0xc7c5ec42b18bd2 0x138451e89d71de6 0x148c44d88a3038e 0xac40c2851b0a5a) (w 0x10943f7841b0c0a 0xcf4451417582ea 0x146c29685231136 0xcf60a0817a8563))) (q (q (w 0x1a3a212c28b1209 0x10d463d4605908a 0x1d7c0618782920b 0x251e0d087648f07) (w 0x255e4a38a950d41 0x294a492c64b1249 0x17a4141817512ae 0x2496141841b124a)) (q (w 0x24124abc31f14a9 0x192c05c8e0f084a 0x192c21286ed05d6 0x1bb617580b91c1e) (w 0x24442a08af118f5 0xbac2fc8e0f0dda 0xa0c0ba80b9124a 0x11a414146ed8c96)))) (q (q (q (w 0x5c60b8820888d3 0x9bc59f805b06d2 0x1dec44d84691162 0xc9c5ae81b1101a) (w 0x5d405c82831d06 0x26f46cd44698dda 0x7c42d182d90a32 0x24f427084610462)) (q (w 0x106c1458c77120b 0x39ac19387ef0c02 0xc9c5ae8469039a 0xa0c0ba80b91d06) (w 0x7c463b44698dda 0x28c4118893d05a2 0x2e416e828b12ae 0x24463f7828302ea))) (q (q (w 0x249625b83491971 0x11a437689111aad 0x1e8c5188e9c9223 0x255e3f782dd0516) (w 0x355a4e0c0630261 0x11a4488895792ae 0x5d405c82830dda 0x1f6c5d889ca88d3)) (q (w 0xa0c234888f0ddb 0x1a842a089cc9223 0x16845ff49c78c96 0x272a50dc4e10a82) (w 0x223c1418911138e 0x2cac5b8446988d2 0x28f61758c089223 0x2a563b080c30f09))))) (q (q (q (q (w 0x1e0c5d885e914a5 0x28f63008ca1147a 0x11f42ee80130831 0x8c44838355051a) (w 0x2ffc68e85a3132a 0x180427085411436 0x22bc061877294a7 0x18343c185e514a6)) (q (w 0x180465084bb0836 0x306a3c1c659147a 0x5d408d878305d6 0x1244488411b88d2) (w 0x287c6a74783864e 0xc9c2488b1502c6 0x11a23c1c7830cb6 0x355a457c2831932))) (q (q (w 0x3a0c14187ef084a 0x193c0ba811b115e 0x3264413442588d2 0x5d43bd8e830192) (w 0x255a234c11b08d2 0x11a421281750172 0x12fa08dc11b0506 0x195c6584283969a)) (q (w 0x11a6148886c884b 0x47c28d864b0505 0xa0e0ba80c90236 0x46a25fca4b1285) (w 0x24da141c283170a 0x17a43258119180e 0x46c2e0811b0506 0x24aa141c11b15a2)))) (q (q (q (w 0x3243bd811b0bd2 0x20fa2e0c28302ea 0x28d2457c5e91276 0x1dec44787ef18b6) (w 0x226c28f88a30192 0x32c3cd85c104ae 0xa0c08d818502ea 0x355a12bc2831cd6)) (q (w 0x95c413864d1236 0x46c3f781750172 0xa4448242578506 0x180477983211cd6) (w 0x106c41380cb0f36 0x138467287ef02ea 0x14b444d85231146 0x61428d82571162))) (q (q (w 0x39aa482c2830236 0x14b444d89050dce 0x5d405c82571162 0x95e141811b030a) (w 0x16e46c485c309b5 0x280c51a81ed10aa 0x16e632d84910fde 0x37d46f9802d10a9)) (q (w 0x228c28f889b181a 0x146c3f787ed0b72 0x614735865b0922 0x95c065879b0b82) (w 0x3243bd80b90236 0x1eda2dcc28302ea 0x398c7328bb3095e 0x226c45186010c9e))))))) (q (q (q (q (q (q (w 0x16e4458852d0a46 0x5d441380cb0f36 0xa0c08d81850fde 0x326412b45b984ae) (w 0x7ec2dc88ed1d06 0x170614181750236 0xa0c0ba80b9115d 0x105a2e1c5c10b72)) (q (w 0x95c08d81850bd2 0x5d414185c31d06 0x5d415888b082eb 0x106c0c285b90b82) (w 0x1f2208dc2830236 0x30da0bacb8b127a 0x3bfc31341858a7a 0x1f242ca893d0afa))) (q (q (w 0xdea12bc6010c9a 0x12b426c4283877a 0x178408d42b188fa 0x105e2ec82d28237) (w 0x1e9a2dcc2e11371 0x8c22e0c7cb0c46 0x2e4a2e1c995168a 0x3bca311c1ab035e)) (q (w 0x24f416885d90522 0x88452447b783da 0x1ef407c879b0e7a 0x19fc0c4811d032a) (w 0x223c32d84890f16 0x203444d805b0342 0x15141798871104e 0x1f6a3f6c11b04ae)))) (q (q (q (w 0x151432b8a110342 0x1c00687ef0d92 0x1fb608d87ed0022 0x1dec3af854504ad) (w 0xbbc21a42578fda 0x82212bc257107e 0x196450847ed91fe 0x22c4437888d115f)) (q (w 0x6e402d87ec91db 0x21a445788848fdb 0x14bc3f648ff9136 0x46c47f88ed04de) (w 0x1ff4457880091db 0x22bc40d48ff901a 0x23fc4768827102e 0x23b612b811b0342))) (q (q (w 0x137c54787dd17ad 0x12240c487bb0562 0x21bc44684430cb2 0x26a41aa48ff8236) (w 0x1ec43c883371366 0x1fb2482c64b0fb6 0x2dea3f6c8ff04de 0x2a3c3d987dd0562)) (q (w 0x1964244818909be 0x1fb443488850886 0x6842ad851b0236 0x7c5ce873e8fdb) (w 0x1f741e782850006 0x914078819f0746 0x13bc4ac84151b2a 0x40c68a8a0b120e))))) (q (q (q (q (w 0x19642448abb0c02 0x20343fe88010886 0x7e0d0811b0fda 0x13643d287dd1ce1) (w 0x1964244818909be 0x209c40b881b0886 0x46c47681a1003e 0xcc0f1401f84ae)) (q (w 0x1804325829a8067 0x261c0ce8759092e 0x78e08d876b0ebe 0x1f745fe860312b1) (w 0x196424484df151e 0x1dac0f1876f0886 0x95c08d801f0ef6 0xbbc51f8b16803f))) (q (q (w 0x7c41f8765105e 0xe045dc401f8236 0x219c08187ac83c7 0x24144194257905e) (w 0x6240ca8257115e 0x7c2a0811b0342 0xa6e1ff84d684af 0x13be0c481030f79)) (q (w 0x95c41f81a1111e 0x1fb60d0881a84af 0x1d643ae864b1b09 0x1dbc0c8875b033a) (w 0x1d943b58541115e 0x46c00f82570ef6 0x36420a8922803f 0x23b6014843e84af)))) (q (q (q (w 0x236247fc37714a2 0xb52467c601119e 0x7a482c1ad0356 0x7c4118401f8bc2) (w 0x1cf6482873c920f 0x5040b68c75013d 0x2446046817e82db 0xdc427f491b8962)) (q (w 0xb8c4a1492b8b02 0x12c47e49378a92 0x212249dc5491c56 0x8c24abc4810926) (w 0x24dc447425384a6 0x24de58b801f0342 0x13be277865912f5 0x20fc4178549115d))) (q (q (w 0x7c08d893709de 0x12042498e4a89df 0x1224248878c926f 0x17440d78c789373) (w 0xd841ae88fc9417 0x287e0e08cf691fb 0x28d662288cf0b9d 0x5b2277c5e109dd)) (q (w 0xef41be416d80ee 0x193c2598bc2947b 0xa4416c4a538c02 0x152425f4ad1927a) (w 0x7c27785e10ef6 0x294c3de401f8bd2 0xfdc3a844bf8fde 0x2b662a482ee89df)))))) (q (q (q (q (q (w 0x235a591c4971c71 0x125c491843f1402 0x3c009835a9247 0x28061bb83710766) (w 0x10f2595c1f505ad 0x245dd801306be 0xb5a5a2c3b3001e 0x46ee4b4b8096)) (q (w 0x1dc09e86c896e3 0x1e925c2c15d02c6 0x24c45a64b938316 0xc4c549318a92) (w 0x357c1ec837d173b 0x39242bd857512fa 0x32cc55d497d84ee 0x25f25d0c6590886))) (q (q (w 0x1514501859f03d2 0x195c24b8a490b32 0x3bdc427459f85de 0x110c2128ba092fb) (w 0x1e44081877e9407 0x2e862f0888e9493 0x125c25fc5e1097d 0x1ec419b83ae9773)) (q (w 0x2ee624b8bb90fb6 0x2ee449184bf08a1 0x292424b801f0172 0x12fc3278ba0897f) (w 0x12fe00f80c10312 0x20cc24b8a531d95 0x30425f87cb0f12 0x1eb225fc5e9003e)))) (q (q (q (w 0x26e46b389238312 0x12fc433844f0c9e 0x12fe00f80c10236 0x26e630083371645) (w 0x125c46785cf1645 0x178443845cf8c02 0x15ec2558e4a9493 0x180468a8c7d06ae)) (q (w 0x2d125dcc64d0f22 0xd5c634857b0956 0x2e843008d1518fa 0x30405c8bb9092e) (w 0x12fe25f864d003e 0x29225a2c8f51259 0x12fe0d0811b097e 0x10d2524c5a11401))) (q (q (w 0x1f6c2e7459f8b3e 0x280c06081a10f22 0x26e25dcc64b0172 0x28725e1c7910fb6) (w 0x2f0a50ec5a1096e 0x2e4501864b0342 0xe9c25c4bc38182 0x3473f4bd78746)) (q (w 0xbbc5918a0917b3 0x150462985f90b46 0x18a419088cf09c2 0x2826300864b092e) (w 0x25642a286230b3d 0x2c3c4e58bd71412 0x129424b86290642 0x18043258bb91786))))) (q (q (q (q (w 0x7c06080b91406 0xd544be4321897e 0x1f4c19b8a1d1352 0x1e34491864b0c02) (w 0x46c25f801f0182 0x122452943218642 0xc842f08826894b 0x1f1c4dc8a6c897f)) (q (w 0x280c40d8b930c96 0x2e408d8817097e 0x27a25fc321003e 0x188e013859f8046) (w 0x4d4330867d019d 0x198618487fa819f 0x12fc33ec5e10ef5 0x1d7c2e7897492fb))) (q (q (w 0x280c3b7897f0c96 0x1dac4be801f0172 0x3bd200fc4bf0236 0x127446844bf810e) (w 0x1cfa24ec0270046 0x3982139c26f04e6 0x27a2e7c2e10212 0xd6c66d4975810e)) (q (w 0x2400983b306be 0x2a3c3a28403001e 0x196c222848909be 0x25f61be8cda8e8b) (w 0x24d24bfc2ed19b9 0x104c21b4a0386c6 0x4344794a098902 0x2c3e06a86d094db)))) (q (q (q (w 0x138c19582f9175d 0x12042098c69119e 0x51e0a3830685f3 0x255c11883411929) (w 0x2e2c7538e1918da 0x1772183c7ef17ce 0xbe472344e38826 0x67449b42f98f92)) (q (w 0x255e2f486ea926f 0x2e4e2be82370b95 0x16743148b2305f1 0x18047238a470902) (w 0x2c8e1ed8b9285f3 0x2e4e11082250695 0xa5a2d4c5a91465 0x10f21a0c341068e))) (q (q (w 0x24007835f01e2 0x160450083b30026 0x2ee61768cf09467 0x18946318571086d) (w 0x2fde0c587a69787 0x10bc50086031825 0x15d46298c430b2e 0x271c5d84c07884a)) (q (w 0x34b43af85e90eca 0x10bc28049c78bd6 0x152c5608bf50552 0x10be3008c690aea) (w 0x2fd60d781a50fc5 0x2fda217c42f187d 0x140c35087cb0a9a 0x15365c586010bd6))))))))) (q (q (q (q (q (q (q (q (w 0x2ec441b818b0b81 0x10bc2f4854d17ea 0x1f9a0c5c9c717ce 0x174c2b4843d06c6) (w 0x21141848c590c52 0x230c244878b0172 0x13fc113843c885f 0x26cc49e82f8844f)) (q (w 0x233c4e58be70fb6 0x31c4591898485f3 0x12ac63e454d8b36 0x12042498d808b83) (w 0x1224631897c8d43 0x7cc1c685188fcf 0x150c779497d8b4a 0x1f6c57982f89367))) (q (q (w 0x206c02d81fe85f3 0x20cc6e68af30ede 0x1f6c400826f0bd2 0xd54184888d110a) (w 0x155450e8b9283ff 0x37345dc86630b52 0x32fa1f3c3e71a5a 0x30f4487840f0ba2)) (q (w 0x103e2a585751826 0x243e24486010df1 0x174c3f349c78886 0x28762e98cda8fcf) (w 0x3bc62c86290ae2 0x3a7c3a745718556 0x10bc347820904da 0x1794402805b0372)))) (q (q (q (w 0x10be22184250912 0x263e551898f0411 0x1f9a2b8c4890ae1 0x1f9e24483890fba) (w 0x2a8e22184891821 0x28263018aff1411 0x316431484f11439 0x333c66d44f18912)) (q (w 0x28762448a011466 0x3c519c3b306bd 0x95c41185d31766 0x12245008a1d19b6) (w 0x110c27888ae84af 0x28762578d2689e3 0x86a579ccc50b85 0x128c2204aff8502))) (q (q (w 0x2e2e4ed893c9647 0xa125c9c2790461 0x2f2c3e34bb3846e 0x125c0768e009773) (w 0x2d645f981629797 0x2fce02e812e96b3 0x2c5624b8b15192d 0x13fc28084e10ab1)) (q (w 0x8241b185690362 0x9c402c8ad50b66 0x2b560728b0e84e3 0x13e2151c64d0545) (w 0x102c587c3c1077a 0xe1e1c38a1297ef 0x1ed2253c4a7044d 0x1192509c4db0966))))) (q (q (q (q (w 0x44c16c4c098826 0x30460c18790981b 0x2636288898d0a25 0x28ba195c22f0655) (w 0x28be05380a30076 0x303200ec1bb0039 0xb6c6d641bb83ea 0xb843db4c0d83da)) (q (w 0x7441bb84fe8f6f 0x31dc68d8c7a9827 0x195c223861e986f 0x187e61b85570aaa) (w 0x187c2f281a10ee5 0x7fe0ff8958986f 0x6543c8849705f2 0x223c419876f0a42))) (q (q (w 0x30dc44388851002 0x17a430f85e10c02 0x179432588a285f3 0x1fa217cc2f90bc2) (w 0x22bc2aa85e9085e 0x224c40286590a6a 0x12ec2f085e51146 0x20da17cce7d05f2)) (q (w 0x228c3f185e91762 0xbe62f282f90bc2 0x6443cd89b90f79 0xbe42f087ef033a) (w 0x351a217c5e1111e 0x14862f0888f1796 0x168c0f888cb0621 0x18040868b151352)))) (q (q (q (w 0x1e6c6ab8ed301c2 0x156c290801f033a 0x17843f7888f05f2 0x272a217c42f0c9a) (w 0x195c2a2801f139a 0x1514331801f0316 0x62e17c842f0cae 0xbe400f846f16a5)) (q (w 0xbe4217801f0dda 0x125c1f386a08a43 0x198c28d818b03fe 0x1ce20ffc601085e) (w 0x391c4ba819d0346 0x384093835f0b52 0x26941d380d501ca 0x25641c48a971786))) (q (q (w 0x34b40c588d9119e 0x18042178cf1088e 0xf9c49b412783fe 0x3841954389892e) (w 0x233c3148a97024e 0x62c30081ff0712 0x148421784471a5a 0x41a093c42f0c96)) (q (w 0x2b5409c813300c6 0x32c44e341079856 0x49c17c86590886 0x7fe2b88aba8317) (w 0xbe400f846f1d49 0x137a195c18b0bc2 0x122419584450fce 0x1784183432b824e)))))) (q (q (q (q (q (w 0x6243de8745003e 0x62c17c87450ef6 0x193c19581270bc2 0x29dc1094127824e) (w 0x1dc0e2821104ea 0xbe61738069000e 0xefc266845b0935 0xc1e053816302b2)) (q (w 0x232c16b86350bf1 0xe2613785ae8657 0x13cc12085bd0b15 0x2bc451b8b6706aa) (w 0x193c63c43e7939a 0x11be32b8c06885f 0x1e1c0ce86531035 0x76c34a452185d6))) (q (q (w 0x378c23680ce83b7 0x33e09a8669142e 0x135a14dc4b10535 0x1dfa236c4b1190e) (w 0x35f22b8c19d0322 0x1cd430c458b8a76 0xeee1dd85728b53 0x21ca2b9c5e510c9)) (q (w 0x30a22dec86712ce 0x4344dd461f8aa2 0x1a862f2886a8d2b 0x1bb62b5852f0b5d) (w 0x144c288804d03ed 0x1fa623e84d88fcf 0x1d1a402c5e110c9 0x26404e4187830e)))) (q (q (q (w 0x1f5c7318b90919f 0x6543b648d98bc2 0x236449bc5e10f1e 0x2364222880491b3) (w 0x6bc2ee48d98fd2 0x62439d4959835a 0x46c40c4967833e 0x17843eb49a5902e)) (q (w 0x13ec11f8b369373 0x272e3958bea938f 0x138428c81ab120d 0x285e08d87d2920f) (w 0x46c4274a978fae 0x179c37a484f9736 0xf742dd840a95ab 0x30221eec6490c8a))) (q (q (w 0x148c6db440b8906 0xa2c73d82d88b77 0x13842a08510962b 0x2bdc0268da89787) (w 0x28042438436809b 0x301e2ed8ca89797 0x3026418811b105d 0x3b7a138c3f904e1)) (q (w 0xb9460d4c298c96 0x30de518893c9857 0x219c3e9869515d5 0xa2c1728a311856) (w 0xb540fa86a08d2b 0x1a5406f87d11916 0x1a56432828b05ca 0x1a86224819d10cd))))) (q (q (q (q (w 0x21bc6138ab70b79 0x19e452187331452 0x1a5440b8dbd0d4a 0x345c3fe82d503b2) (w 0xb943508ab510d2 0x1a86630886e8b7b 0x205c6338d0d10e6 0xb9455a88690d2a)) (q (w 0x18842de878c9453 0x2e417282d503ea 0x18862a084fc8b7b 0x275a55bcc6110e5) (w 0x318436488690052 0x250c195887303ea 0xa4c2ec8695102e 0xb94686886f0b7a))) (q (q (w 0x190a613c9310ffa 0xb362ea82cd0a12 0x17bc16688f31375 0x219c3fe8a29184e) (w 0xb942de8c1b1262 0x205c6338ab6859b 0xb9455a88690d2a 0x15243fe854510de)) (q (w 0x17f416681210b7b 0xb3617282cd0242 0x16f617285bd0bf9 0x43c0928a1f0d91) (w 0x152449885cf0f6e 0x1ede2de82e50fa6 0x4bc14980630d91 0x1d1c08688db02a2)))) (q (q (q (w 0x6740d187ad0f1a 0x314c5fb86350322 0x318443484e11436 0xb3434a88170bf2) (w 0x250c43987b70ffa 0x21bc2de844910ce 0x26ea166c2e51a1a 0x1ff4630887308e6)) (q (w 0xb342a085ef10d2 0x16f422488670f6e 0x205c1728d0d10de 0x15cc43542cd8d2a) (w 0xc541a942cd859a 0x191c2ca86a088e7 0x15ce32983470966 0x1eb416681890ed5))) (q (q (w 0xa6400f88730ae6 0x2a408a4573859a 0x191c4f084b31462 0xb440f885090c86) (w 0xb7c1458a3b0f8a 0x248a2dec653139a 0x15cc40b85bd068e 0x1ff4166876b0fa6)) (q (w 0x194c2f2886b12f6 0x6843b5457390d2 0x15ce2b98867059a 0x17be171854919ed) (w 0x23f22fcc0231325 0x7b410c88e900ce 0x206234ac5cf05c2 0x197465846a18bc2))))))) (q (q (q (q (q (q (w 0xece23f83b28f6f 0x3712491ca3f152d 0x8bc0d481ad0446 0x1f7c2a08ebc9327) (w 0x6a4111860d18c2 0x1f424ddc7eb035e 0xbac15a89930236 0x1f5c0d4800d035a)) (q (w 0x264e2f386ea8fa3 0x2fd450fc5e50fad 0x23c475d4a298fde 0x6a411184fd09f6) (w 0x192c2af4a97835e 0x6bc0d58bd88abf 0x62c2a088f0956f 0x1fcc08d86c9088e))) (q (q (w 0x1f8c55b86ad1376 0x1f443918a29143e 0x443af87ef0fae 0x16fa3afc00d000e) (w 0x123c1d947d18aea 0x6ac0068d348767 0x1c6437647e3835e 0x26ee654837c8e33)) (q (w 0x1d7a43ec0bf10f9 0x6a44ee475f9372 0x277627d858d035e 0x287e3238b650cbd) (w 0x27aa55bc1a10ebd 0xb7c4ab4b6588ce 0x285e0c58a1697b3 0x6bc0d4822313b9)))) (q (q (q (w 0x2fd60648e5893bb 0x10fa3e7c7cf1359 0x15046574c278916 0x1f4c1b48a9c98b3) (w 0xc2418c82b717a2 0x16c00681a9035a 0x194c3ed4a9d8ebe 0x2f643e34bd1956e)) (q (w 0x1f5c3568c610bf6 0x1f6c62c86b717a2 0x340038011156e 0x340d581af1cfe) (w 0x1fcc73f8a1697a3 0x6ac0068c5917a2 0x1f5c55b87db035e 0x1c2459e82b497a3))) (q (q (w 0x15ac63085af0f8e 0x9bc35b87f306d2 0x146c2a085f50236 0x39fc3f187d30d5a) (w 0x6b42c88bd10886 0x1f6c0d781ab0352 0x340038011156e 0x2943924b3d8fae)) (q (w 0x1f6c22187d300ae 0x262c1ec83e5156e 0x1d7c08c806f0a32 0x16ac1118229050a) (w 0x1adc3eb8a170fe6 0x2cf428985490a82 0x3400381ab035e 0xb7c16840578022))))) (q (q (q (q (w 0x256437584d50c62 0x289420c85e908ce 0x1c0d680110836 0x1f5c3f981ab001a) (w 0xad4076832e92b3 0x6a40d682231772 0x13720d6c7c7045e 0x256436481ad0be2)) (q (w 0x31843e38a9d00ae 0xeb41f087f30ad6 0xf6435b8a170d5a 0x15042a483811316) (w 0x2cf428985190a36 0x1f6c0d781ab0fae 0x340038011156e 0x6b417485c480af))) (q (q (w 0x2adc3ed85ab0886 0x6b614c84e500ae 0x15c37a82df1325 0x8be00680070022) (w 0x34a43eb811f0aa9 0x1f4c11782990fb6 0x139455b85ab035a 0x4402b86f50a3a)) (q (w 0x1f4a0d6c00d000e 0x194c54187d703de 0x1c0088ad4845f 0x8bc17186eb001a) (w 0x1f6c02b86f50a3a 0x1c63087c3156e 0x6b43918011001a 0x3400380110fe6)))) (q (q (q (w 0xf241de80a6835b 0xf04053422f86f6 0x8bc27f858d0ece 0xcbc0cf8724865f) (w 0x8a414281af0352 0x1d7c08c806f0446 0x1f7c2d589dd0a9e 0x340038011035a)) (q (w 0x6b60c487aa8353 0x44221848b1ace 0x6a43af800d000e 0x6a655b87db0ca6) (w 0x1d7c0d481950029 0x6a600680070022 0x15545048a8f04ad 0x110c32c82df115e))) (q (q (w 0xaac27842238912 0x110c32c81ff1546 0x110c2a78a9683ff 0x8a62d58ab70fb6) (w 0x243c114822305dd 0x1d7c08c85ab03fe 0x6a432c892300ae 0x15e55b87db0886)) (q (w 0x15c3e9811b0dd1 0x3400380110352 0x6a62f0885e80af 0x1c02b89b910bd) (w 0x1852006c00d0022 0x152447e405788d6 0x2f4063866a83ff 0x8a602d8db08447)))))) (q (q (q (q (q (w 0x2e6a142c07b02b1 0xe941d5832f8bc2 0x10da1e0c00d0762 0xf0442f44f18916) (w 0xec42f28b9a8783 0x147600683a50756 0x1bd45bd8e310d59 0xec4291852d0a76)) (q (w 0x341d283ab06b6 0x2e6c0ff89568b8b 0x341d883a50756 0xe941d58b9b1d0a) (w 0x302a0ffc00d0762 0x17a437587db85be 0xe941d58b9b0886 0x1c12375c00d0762))) (q (q (w 0xd7c67d88fd8342 0xeac3758d8106b6 0x1bae00683b1074a 0x2bac62b84b30229) (w 0x147437a49238516 0x16f41a381ac92b3 0xb7c0068c1b0e0a 0x310c5bd41ad92b2)) (q (w 0x7522dec5690ad6 0x16445068a3118a6 0xfdc4f888e30172 0x75614582df08e2) (w 0x16f40ea81ad1b01 0x7fc2e2835b12b2 0x1bac42786cb0d92 0x341d583a50762)))) (q (q (q (w 0xe941d58b9b12ae 0x1ab20d6c00d0762 0x8f454f41d583de 0xf4a2decd8d09fe) (w 0x31840ea43d38892 0xeac5cd811b0d96 0x14b400683b1074a 0x26420eac1ad0e46)) (q (w 0x1bd40ea8b7b0a82 0xd6c1b085ab0a3a 0xe941d58b9b0236 0x2b4a0eac00d0762) (w 0x1524538451d846a 0x257c36545c5803e 0x336c00a84670172 0x110c27884370876))) (q (q (w 0x1c8c006835f06b6 0x13c60ea86c9035a 0x183447e84471b45 0x13c46c0835f06b6) (w 0xeac1d281d50d92 0x23f2356c00d0762 0x157c11582971b9a 0x15045ee84b90682)) (q (w 0x18043258dfb0bba 0x360435686cb024e 0x75436481ff09e2 0xd6c1b085ab035a) (w 0xe941d58b9b06be 0x6b61e0800d0762 0x146428881ed0ab5 0x7fe2228c2683ab))))) (q (q (q (q (w 0x3362048c4b10121 0x304c5ae84fd0a7e 0x1384373837703a2 0xc0e18184fe86c3) (w 0x105453943b18552 0x391458a43c18cde 0x24f416c44f18fde 0x7d427885528d5b)) (q (w 0x138a373c1d110be 0x14ec45846eb8c0e 0x1fbe48c85ba8deb 0x1ba23f4c64f0fd1) (w 0x394a47ec0d301c6 0x43c3744919821e 0x17437449578212 0x2ec000495980c6))) (q (q (w 0x264e3298d6692bf 0x27766548bfb0875 0x285e2218aa31575 0x174c1e38c150bed) (w 0x235e21c843f11ae 0x26ee22389bb19f5 0x272476c02d11d9 0x33b2512c0a707be)) (q (w 0x9bc4454a738a96 0x39401081389117 0x2a5e13784729507 0x2254ecef117b5) (w 0x56254fc4950906 0x532551c0a9015a 0x14f45bf4ab788b6 0x56c4cf81629577)))) (q (q (q (w 0xfd40678614933f 0xed41b740cf87e6 0xed6270862086df 0x1886390867913a1) (w 0x7fa569c4830871 0x111c09941ff81c2 0x36c21c4ad585ca 0x3fc5e14b15882a)) (q (w 0x202421d40ff89c2 0x2bc4ee8d189013 0x2b140998c2d06b6 0x1054616835e815f) (w 0x33e440440af815e 0x2be0578a839506 0xf4417d85850659 0x1f44b5840502c6))) (q (q (w 0x19545b742fb891e 0xe8c1d6849e865b 0xf6c1df8dfc893f 0x242c21d4ac588aa) (w 0x230c273819d06c6 0x15ac20d87510e12 0x206259ec3f70bae 0xdc465a46f38de6)) (q (w 0x2ee60cc874096df 0x16a658985a90e11 0x2f0e20283ff1bf9 0x2f461d3848f18fd) (w 0x25ba131c2630131 0x49c4d24bd98bce 0x179440c4bfb9032 0x233632988cc982b)))))))) (q (q (q (q (q (q (q (w 0x39f2613c11f102d 0x120c2904c578a8a 0x206459089d88a43 0x199e3338e969643) (w 0x145a62dc3e507b2 0x45c74b8c490b42 0x9c6fe8c5b1036 0x318c21d8ca90a42)) (q (w 0x144bf86f31036 0x17dc5338b210006 0x48e3668123088e 0x175c54e8d330135) (w 0x1bcc40d8a670246 0x2c84001844712fe 0x148653d8e968247 0x262c1f283d9093e))) (q (q (w 0x2a76379881b0006 0x2afc32483e90a41 0xfa6379881b0a32 0xfa455f8ac507b9) (w 0xe8c24f85a10a32 0x5cc33343dd8de6 0x146455f864917ae 0x16b20b9c6f31036)) (q (w 0xefc0b985910b52 0xf746fe8495079a 0x62c414856b153a 0x20642e985d70826) (w 0x2c84223897f0876 0xfdc2a0881d0a36 0x206c0918545104a 0x238a0b9c4670de6)))) (q (q (q (w 0x2cf428c43cd8ad6 0x116422a8649157e 0x16443fa842b177a 0x25fc0c58829079a) (w 0xfdc2338173088e 0x151441286f31036 0x48c28d8541103a 0xfa6705851887bb)) (q (w 0x17c408b8c49096e 0x141ee813905ca 0x2c8401380230006 0x1fd42b587690e82) (w 0x62c41483cd0b22 0xd8c223897f1032 0x206c1fb846702e6 0x20742a288250de6))) (q (q (w 0x45e091851b0a82 0x2f241f28a7b093d 0x1da43a081171316 0x20640c588290ad6) (w 0x111c4bf87f50de6 0x20942a0881d0006 0xdcc1b181230a8a 0x29f208bcb2102e6)) (q (w 0x14620b9c649096e 0x16840b98abf11d6 0xdcc4148dfd0ad6 0x174c2eb841306c6) (w 0x45c21c843f17f6 0x151440e882507ee 0x2c84091851b0a82 0x111c379881b12fe))))) (q (q (q (q (w 0x207c2e28126822f 0x48e41484e50bca 0x39f400f84471965 0x20a43258123103a) (w 0x2e8c4ec41239032 0x20a409189a482e7 0x3c600180f08247 0x37f20c5c3f719c1)) (q (w 0x1d421e6c3fd0806 0x309c40c43dd8d82 0x14cc40f442b8886 0xf1c2fc44598a46) (w 0x14860e484fb09fa 0x130623888c70981 0x3a8a2d4cac70135 0x47c40e84590a3e))) (q (q (w 0x343473e45c59db2 0x199e0a08dfc8bf3 0x2804360c5771bf1 0x98e1f58262918f) (w 0xfae57b804d1315 0x1d02157c2af0c91 0x234c4b748e3833e 0x26962fc881891d7)) (q (w 0x2d4253dc05d12e9 0x39457c4a7d80ca 0x2afe0708130953b 0x3c2562c90b0261) (w 0x120c75b40f18016 0x5ec0468666958f 0x181c5ee466782fe 0x2c8614383d095f3)))) (q (q (q (w 0x261259ec64d17cd 0x18043228c7904c2 0x16b4394870896a3 0x2f42394c56b0a5a) (w 0x1af25d1c00501ba 0xb746e580d3039a 0x13842a18ce4977b 0x9c1e4837a97a3)) (q (w 0x203c176877c804f 0x316062895e97bb 0x1b2608781090d91 0x94e17b823704a5) (w 0x257e38b873513c9 0x2fe24f2c53d0bd9 0x2f9e10385af03b2 0x338410385911b49))) (q (q (w 0x37b41e84bf984de 0x28e651c811c97f7 0x309e3b680c10f1d 0x110c33ec67d0ed9) (w 0xbb457f4c5b888a 0x12b47034aff80d2 0x262c1f08bc698db 0xdcc03c83d087c3)) (q (w 0x2f1e2f0888280f3 0xb6263cc93d08c1 0x7c45508c7d84c2 0xb6417b8c7898ff) (w 0x894008828b09c2 0x31e605884150ba6 0xa2c17b82c70565 0xaa463284fc990f)))))) (q (q (q (q (q (w 0x1427084611172 0x2c605884150ba6 0x2ac0588c8718f1 0x2c44f085dc8163) (w 0x8ac00884e10516 0x36c4eb40b1844a 0x73427d8245056e 0xa2c27081f10462)) (q (w 0x1772230c0b10022 0x2ac45cc2d90c76 0x1184289828b0152 0x91415b446189c2) (w 0x8c263cc1cd09f6 0x2c42308c790eba 0x2c614584e10022 0x1db43c7819710e9))) (q (q (w 0x8c420c8ae4832f 0x275c2bc83ad056e 0xc0e884fb1316 0x2b962f087bc88c3) (w 0x8c20d4c1a90dd1 0x31e415b858d063e 0x13f427d89d706ea 0x7d41ae81d108c2)) (q (w 0x144c2888aa10356 0x1186058828b09c2 0x24f405a89951cd9 0x34745d786010b46) (w 0x2a86230828b09c2 0x2644643cd0f09f5 0x177420c83a70b1a 0x2c414584e113c2)))) (q (q (q (w 0x2a8623085951542 0x13840e689d718f1 0x1452550caa10516 0x7c42d28c7f1aa6) (w 0x118414584e11542 0x11840068d7688c3 0x3a230c50309ca 0x17742098a0119da)) (q (w 0x262c02582d90602 0x30d4118828b0a1e 0x11843f184e1172e 0x7440d4450f8b2e) (w 0x29441ad41a983ea 0x27340d44a5189fa 0x14540fa8a510b6e 0x1f8c27080b10a1e))) (q (q (w 0x29445bc84f908c2 0x1384287851503ea 0x6a623087e30162 0x7d41ae81d114a1) (w 0x2c427085130a22 0x1b42287c4610fc6 0x2a860e886d1835a 0x10b427e4a5194a2)) (q (w 0x24f42ee81cd18f2 0x145402582d90c76 0xa2c2708a5103ea 0x143c23087e30162) (w 0x2792058c50f0352 0x6a602d853d1902 0x1cda006c00d0fd5 0x13fa216c76104e2))))) (q (q (q (q (w 0x3b5c6bc446199b2 0x143e14587a305ba 0x18ee006828b186d 0x3a4594802b0605) (w 0x18ec054835d03a2 0x262c1d68c030bba 0x13841688a9905aa 0x14fc006850b0516)) (q (w 0x6543c743038162 0x1fae49b8ea48c77 0x9c2cf493781d2 0x336413284ff00e6) (w 0xadc3f583271432 0x341ae81d1126e 0x262c1ec83e50746 0xc9c230459f8096))) (q (q (w 0x1a5c5bf44618552 0x17b43ff876d0e42 0x154c3bd49378bc2 0x24da594c54113cb) (w 0x2ca42f087ff04de 0xec25cbc5430a36 0x2e5c0d882b708c2 0x1408880a906f6)) (q (w 0xeb460185dd0b3e 0xb24025898b0746 0x150c2a0828b09c2 0x34285850f0a0e) (w 0x167e18180b10a7e 0x1fac06b8461056d 0x2c4c583a306f6 0x2743aa4c03800a)))) (q (q (q (w 0x13c40cf823b048e 0x15043bd81890f7a 0x14fc006850b0a1e 0x12b40bc44f18162) (w 0x91c0504c358282 0x2ddc72283ef0476 0x1d240c489e70f5e 0x1db45c4819f0e3e)) (q (w 0xe0427885e10ffe 0x11c020859f05b2 0x300c3f580e906ba 0x150c285850f0606) (w 0x1384145851b0a82 0xc0e058853f001a 0x1ffc3b681a91101 0x62425e87bc89e3))) (q (q (w 0xd8c27885e10ef6 0x167c1c0830309fe 0x150c006850b0a1e 0xa2c058853f0a82) (w 0xc8c49e430389c2 0x15043f58303056e 0xb6429f800d0a1e 0xa2c058850b0b3e)) (q (w 0x7347228b968607 0x167c16c83030362 0x34285850f0516 0x22c2181c0b10a7e) (w 0x300e43f859f8bc2 0x2c42a0853f0606 0x12c088835c8607 0x7440e68e4505b2))))))) (q (q (w 0x15042cf4c378516 0x14fc43f80b10a7e 0x88449e4c798162 0x15042f089e498ff) (w 0x142c29f800d0a1e 0x52c0be4c818162 0x4441ae837708c2 0xe8c1d683e51902)) (w 0xb644de804b1316 0x13841158c7f05a2 0x3428583030516 0x115c0b10a7e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(6,1966243),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,107598382910851807147368453),(14,1072086601907026440054445768709),(15,1139537711398584407),(19,14228693133),(25,10847144912193109417993),(38,132506655170695),(41,10330568516986596392967),(43,1711436583985127484),(56,92369178460297),(57,131953274978448),(60,71334740884036637108084869),(65,108313439240333),(71,1040455770481877135),(72,8301967165713808564359),(77,9187550532977523703905),(87,576945348160388135326806384788),(88,1044962122512392373),(89,100067639189659),(90,14228807835),(98,14499438108649850052614),(103,517249969199435356758772348388945642438660),(120,810733705035423879),(127,1121527164670107877),(129,139103321907359),(131,594276508710383447080162173040),(139,616563962889325829190572998708),(141,16979255381),(143,761165517469425716),(145,136901278269492),(147,1139536064345866327),(154,548888),(161,6420241645857810899091),(162,9224371956933029240979),(163,5071142200200959281524266887250066),(168,636364051124423399803033100423),(176,7564052382712138514580),(182,557121078272726585324201902213),(183,67404108413587084887031944),(184,279805884528780543951089467400),(185,77380439906761461438537780),(186,9335137995813104820386),(194,131952670613609),(195,954842291477143577),(197,13577312605488242499625),(199,86871888756833),(203,123155772538966),(205,1076487317018214562),(210,136905372786914),(211,549700692145365843257385468049),(212,544974042382540825),(214,80273342496881),(217,1387137825308483604),(218,10920940921525658525704),(221,8523251546600273862791),(222,1387164214124453908),(233,810742502202318980),(234,614090803816416130059610931383),(235,1026919682631049348),(237,2150098843603716459575852614696964),(241,1477290092405784584),(243,59848285192545700758487175),(247,92915712581717),(251,819750800968704134),(252,1035923583082487942),(255,1013427027301343385),(262,1261030437330010132),(263,1711436585461653564),(264,55617266207344130883035289),(267,9297920189663340585045),(271,1751958533056086060),(273,14942245541958624911366),(275,39216871107069651019518920144064970920),(276,10330559516385485201430),(277,571997516495674046807083966551),(278,4612194982366664106044),(279,7822306793146197016708),(280,102266259734690),(284,77380144826433366442393759),(293,6004321182859828938078344638955526),(297,105016045478050),(298,72543223797123918272233608),(299,42540427881791579919349884147113296024),(303,8191345248066774179987),(305,131402243891334),(312,500950148459655933253255014664146889547793),(313,92368641335345),(321,116562259910788),(322,6936754980772325261457),(323,131956429430928),(324,70126220762169095992148113),(327,1026939476591943827),(331,837769598330101906),(333,8302025743848468373649),(336,3837377668280903565332),(337,76473450421188897732288669),(343,75566719199019676841795738),(344,9445872500154771898527),(358,1121512867729973332),(376,1116994424628510761),(378,1950092727538901018),(380,6678482549341814923397),(381,5111734264667855052198216664776849),(383,981889732597473426),(385,8523427202930069397685),(386,140752388055195),(387,41875083675052245073436103541651505288),(389,1819512527668027438),(391,1387177408666705956),(392,8523220018653901873302),(400,76473081297118850762317849),(405,616564265784881550394473627798),(406,8892375605650248040624),(407,119860593524857),(409,1819512527802261548),(411,1153060608331341983),(414,8191340761509711290518),(416,860286496888053906),(417,5132024103121443089840328007811204),(426,139104932700348),(427,139104395993295),(428,32039855025580842439712786),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,343045836609978962927497184727134756831365),(434,57732960210173972947640468),(435,1603350193800781901),(437,131951999451161),(439,11953940565911451246596),(444,125358554316997),(445,116561924366468),(446,125358017388676),(447,98967322140813),(451,99135754595085518851350553),(452,13577312605488510992425),(453,12027736550504854511622),(455,68725181423645),(456,15436669062),(464,15053020595190753755202),(466,923326993851793540),(468,74961813094420550681010236),(469,932334193106534532),(471,77380587539282836839481501),(472,621515119063244966279559684252),(473,1013431426018992285),(474,1121523316177797284),(475,1711436584656183373),(476,1711436583582441549),(477,13429734148748914237484),(480,8338887690853832376467),(481,72543814246061062355009672),(486,8892344073304956895284),(489,1153058408905498777),(494,12138466566639385706537),(496,137452309692550),(499,77380587629335038781726882),(500,9445804949459097403558),(501,132506655170766),(504,12101532540046865457220),(517,120410818732189),(519,77380587629366377950445736),(520,923346238124040346),(523,1022421581367271574),(524,119860996235410),(530,1139547611097522392),(532,8560320698774472663204),(533,75263934283223921951834164),(534,4103783616181501405210665080304353699708076056),(535,76473782476093025332609186),(538,1139547611097522360),(553,1932095923363209242),(556,633900562535598271388835455028),(558,8744603462786566275220),(559,1004404982089474194),(562,990912328638914717),(564,6752314572629116993681),(566,68010194893606654997422230),(567,76473745654668521815842913),(569,1441220604396478512),(590,36558191984228425889122894143531663493),(591,1135030266232430748),(594,9335092956520309342367),(595,39216871107069651019518920144669016232),(606,824256599485046934),(607,4564012633351515187798378695237767),(608,4612122919273994256444),(625,1126024166355148978),(628,309519165960709828213360525348),(631,13577312604388730871849),(632,9150341748865991491652),(635,5132068668962635871980456785469597),(646,563009333223923780),(647,69218345801337105405984921),(654,1031448572636569773),(656,623994323909329235072704127109),(665,1153058409308160169),(678,77380587593318886549151906),(681,136350046027801),(687,9335174029561080299694),(688,1531292599561445461),(689,277331515939669825596911108140),(690,262463237744567271133242507268),(691,2271892347914856037619194541916176),(694,309519165997544756919495245870),(695,1013431426018943123),(696,10604478561),(697,9187505485982911357012),(708,1135039063399366828),(709,13577312605487772336169),(710,1135039063399170220),(711,1135037413527748780),(713,1648378493358686254),(719,136355548889175),(724,77380440005869244704604257),(730,126454306889756),(732,6752283043033209053334),(733,12101573075742046683204),(734,69219342092158518741409940),(735,1085497268072390820),(736,9445858998152788189403),(737,77380587498728999716487330),(738,633900562535598271387090460724),(743,1040432130579177619),(759,9187518980837935972488),(764,9187564017384703057972),(770,1337624618693206057),(775,12544348980005004877844),(782,100617461948569),(783,1121528812863422633),(784,207266330877972),(785,936857034120347781),(795,1711436585126027349),(797,10469687321),(816,1387212595857367081),(817,1153058409375506585),(818,959367336615452819),(819,4503200068977317244988532347510836),(820,1787965337157812228),(821,1823994134176776196),(822,92369446043673),(823,959366236768223379),(824,229252201357332),(825,563012082607030357),(826,563012082606972957),(827,14499618272979467206722),(828,3547445),(829,3219725),(830,16644243480),(832,3449113),(834,3514649),(835,3547417),(838,3252519),(840,83572548182040),(841,123155772080153),(842,70126220757662197494333593),(843,3547433),(844,3187055),(845,1783483730447679532),(846,75262384563062547856744601),(847,1842030525603495980),(848,12080586804),(849,3023157),(852,544749234625593171526932471956),(853,3547447),(854,6752310066280509227158),(858,3547457),(859,1026900988382969956),(862,828762948898160788),(864,1085494519158907076),(865,3481929),(866,37783101313563761207443516),(868,7822243730107432730708),(869,1134987379439861884),(870,1121523864859771033),(871,262470492037476332793191841836),(872,131951194325124),(873,9445854489604955381913),(876,138549069316193),(877,123155906297881),(879,32644834507276464907788329),(881,3383639),(883,41210753672982688623333550410553032729),(884,80273342496854),(885,124259512524978),(886,111225787599531549271654441),(887,1121498017879719960),(888,75566719199019676372033689),(889,1121520014354227252),(890,1117024657037140009),(891,71334740861516989099909265),(892,633901773896658352168423358680),(893,3449189),(894,1914085371533500457),(898,684627416702812184),(902,3481969),(903,8523251547150365376687),(906,1008886589873487968),(908,309521583996848025056068370473),(909,4612194982366664163413),(913,810728206269186100),(914,657604719426961424),(916,4612194985665198948412),(917,113260906021007),(922,3416445),(926,8523224525002106986646),(930,1139543211977121945),(936,13577312604388730732585),(942,1044962122512392367),(943,1335320),(947,138554573168781),(948,508966136084504593),(955,1441214007326769193),(960,20737630312),(961,76472970819332340091953300),(965,1878056573507805204),(971,76171551124783157739258046),(975,544992733073539092),(977,1031424932129742981),(980,950360137830490262),(981,711649014467035166),(987,1121528813870391512),(988,855784546662424726),(992,9445872500154570481852),(994,1121500773102297223),(996,139104396042430),(998,8117414155484079988869),(999,8458705708371945295712828630147132),(1000,1139543212379906212),(1002,824258248953725061),(1004,1085491220020134095),(1005,1121520016770392245),(1006,9445872495206566863053),(1008,1121523864859746457),(1009,15571148963),(1010,2287666510257906286612),(1011,71939646596776408078729384),(1012,1139534415682822360),(1013,16644276376),(1014,123157382332441),(1015,12581188421658495025220),(1016,1657393389933207569),(1020,136354475212831),(1021,1387164214594281513),(1026,14228070484),(1027,1153060609606656188),(1028,65289853518022462789550213),(1034,138548934582325),(1041,8449599696438547423365),(1045,1491011),(1046,68915560935102388437680265),(1053,544992733677715504),(1057,9187451426842854236308),(1058,1878056573977665577),(1060,1117012568181407864),(1062,1878060425221546020),(1063,1139530566720929996),(1064,7268841412844082880644),(1065,6678505075586893078685),(1066,9150409303414520447096),(1067,72844459150362295791755409),(1068,1130504673687732372),(1069,4612194980714644938793),(1070,3726521559055132393513),(1071,1116972980930379896),(1073,123710025072775),(1078,837766848812695697),(1086,14647097636781151133702),(1093,10920981455021548027940),(1098,74959046177398833338679416),(1099,1878069770869022805),(1103,68916889258320926755881092),(1107,63475357754257671850197139),(1109,69521536486930946463096982),(1111,1139547610493493461),(1115,828761848849604741),(1116,72241656596151948914507926),(1117,138550679928919),(1118,779213455781740692),(1119,4612172464368527114300),(1120,4612194980717128228900),(1121,3416421),(1122,1387155418501259289),(1123,72846304058987637320040653),(1124,131401304367238),(1125,1071984270166614182),(1126,9187519003931237310671),(1127,510084495341818303058164121734),(1128,66498963570875804693971084),(1129,12080046132),(1130,1130524467246309524),(1131,633901773859764859622353707156),(1132,77380587521269540861190228),(1133,9187334333253817720985),(1134,6936791010669057171596),(1135,76169374120719644240347284),(1136,37783101313563760603562032),(1137,98965710602265),(1138,981885336094474395),(1139,136354475524216),(1140,8560113501852780404871),(1141,1121498024120844312),(1142,990910679572848773),(1143,1130533264211607716),(1144,139104932921560),(1145,828762947891486870),(1146,9335137972723360481437),(1147,824246153319202958),(1148,828762948696793238),(1149,3416405),(1150,815235655193903190),(1151,70126147164368727669645445),(1152,3449173),(1153,833250051756556328),(1154,101167352012950),(1155,71939609694265668510605484),(1156,57732997103667068974366868),(1157,689132662241525788),(1158,6715303975492518330420),(1159,77380587588826834210062549),(1160,8191286718314182787217),(1161,6789226075724801294471),(1162,846777897163399315),(1163,959370087072440467),(1164,824258248953766023),(1165,8301967182756440096913),(1166,8560113505701406646407),(1167,855785096552300691),(1168,92369446510632),(1169,42539859862895379050530587397539905670),(1170,137452846440607),(1171,105015844151461),(1172,3416373),(1173,9335083949870810767524),(1174,9445872508949925167261),(1175,6752283043033209102489),(1176,1121523313090568342),(1177,382843355278901268),(1178,1477242804748230673),(1179,6198790622437202853924),(1180,8781695141206178586793),(1181,9187519004478375534743),(1182,105015642783906),(1183,990909029164671124),(1184,3514709),(1185,139104932921528),(1186,1153058409375244457),(1187,100065759469622),(1188,1153060607593250925),(1189,53803323994527478711566364),(1190,950360688727212182),(1191,72241878051680065372356741),(1192,136349643374689),(1193,9445746394416664862917),(1194,689133764974657566),(1195,824242854582845526),(1196,689131017068421206),(1197,209460992057364),(1198,563000534983155732),(1199,207266331369517),(1200,69823804902881143901438114),(1201,68725651185700),(1202,4612100382582011887636),(1203,10604380185),(1204,176475643224084),(1205,8301958157414907936913),(1206,1878069770868924493),(1207,1121498015665127448),(1208,4612194980716322660377),(1209,3449161),(1210,7674561686727914750087),(1211,4169419057209629024294),(1212,13577312604388730724400),(1213,1153058409308151977),(1214,1040455772629491847),(1215,1121523315305160857),(1216,1878047777884643353),(1217,138553901154391),(1218,140754468847838),(1219,10604445793),(1220,544759510679549846363074363538),(1221,13826056326),(1222,1071984270166999246),(1223,89469365773264254690205732),(1224,76171182117838041390874820),(1225,1121520017039098015),(1226,1139514621721690274),(1227,3449129),(1228,9445818464106941358256),(1229,125356540198999),(1230,113260906135695),(1231,76170444013856571673182348),(1232,229256563753020),(1233,623994323909329235074650570885),(1234,1121528810715906100),(1235,9335097462319832735908),(1236,1139514621251829917),(1237,13134550210373489172521),(1238,229254349103172),(1239,15302312036),(1240,1126024165750956215),(1241,69823915709446375725146274),(1242,89464348029142593159110694),(1243,89464680070535919931039782),(1244,1335417),(1245,616563056195096241600810090628),(1246,14966907031),(1247,1950127363832848409),(1248,7969682573058819367045),(1249,209463139803204),(1250,563000536661000252),(1251,71335183677961894102368397),(1252,562996687229329433),(1253,75867696095160893629923471),(1254,1153058409375260853),(1255,563003285439946777),(1256,169333179719700),(1257,187475121578004),(1258,563000536660877337),(1259,8560320698774942154901),(1260,100067638435892),(1261,9445818464106941382829),(1262,8597155632980245651604),(1263,10920940892388331929625),(1264,138000387637410),(1265,10920981455571303841800),(1266,136350046290040),(1267,3514697),(1268,2695465),(1269,186923755470933),(1270,810733700538114069),(1271,1085491220019667089),(1272,563009333223923732),(1273,10920981424784978264089),(1274,68725651185684),(1275,12101519014403300991001),(1276,549700692219197857197899096214),(1277,131956831289431),(1278,1026919676791791668),(1279,1026920776303419446),(1280,1031444175731146949),(1281,1477288987256496145),(1282,846777897297813668),(1283,1153045214564843613),(1284,633901773269419509667948331221),(1285,9445872501254350430382),(1286,1121496924677243028),(1287,126039224602988905170174037),(1288,1153058409375604949),(1289,77379738971041049971834910),(1290,131956697014313),(1291,77380587629365827926139028),(1292,851279847053607069),(1293,136904701681871),(1294,139103724904655),(1295,9150666055327424430270),(1296,186923755413524),(1297,8560320698774472466596),(1298,932341889620869256),(1299,8744698052668835012676),(1300,16174571640),(1301,31435797858550565071781896),(1302,1121499673590669445),(1303,62870636630570120156160140),(1304,828761849185280148),(1305,65894242622850078675615876),(1306,633901773195614518972184281245),(1307,1121499673590669476),(1308,10330933365181262250004),(1309,1121500773102297238),(1310,125358352932996),(1311,1139547610023633080),(1312,89620802109591),(1313,3481897),(1314,176480005619772),(1315,140754468847806),(1316,8818584124655801114821),(1317,1121498023382663192),(1318,3481957),(1319,11274739752),(1320,4868352778273971378819967776604294),(1321,9335092956520779104415),(1322,8412562077158187901096),(1323,14227767351),(1324,1126030763625996447),(1325,7674638263315883761806),(1326,16912449591),(1327,8449599696438547349637),(1328,1126024165952250003),(1329,8892402623949275848863),(1330,1085494518890291359),(1331,1121523865061089433),(1332,1121523865061073049),(1333,16912924796),(1334,828762947891486873),(1335,1531292598487195668),(1336,1121523864859648153),(1337,9187564042126802657476),(1338,594278926303732229409510375560),(1339,6494042135699504857224),(1340,138548935098465),(1341,7674561691126296838279),(1342,7674638261116860506245),(1343,136901614051380),(1344,8892267488468435869832),(1345,65289853400927223210475653),(1346,1121528813870391480),(1347,1044962122512515238),(1348,1121523316177813670),(1349,86871620378757),(1350,8117414164280441471121),(1351,1153045214430691535),(1352,3837337145231918268424),(1353,1153058958661370015),(1354,6198808653876867432469),(1355,11806479219254102499369),(1356,896317493198864519),(1357,846777897162416149),(1358,7969952822022145908869),(1359,995412629462950021),(1360,8855468579212129091718),(1361,846763051743076492),(1362,569516195697485668369336287366),(1363,972878685790216327),(1364,7969822201691711414405),(1365,9445746394416664912029),(1366,569509848836932697064733999257),(1367,1071983720074371111),(1368,140754267390063),(1369,972894630654935133),(1370,1121523316177961144),(1371,995397782834733202),(1372,9334881263145278742681),(1373,10921017453581997211673),(1374,75564874335441879278280861),(1375,7969952792885087879304),(1376,9445872513900143747260),(1377,1044962122310688903),(1378,65287639638491247090761756),(1379,8080633258427125235852),(1380,9445804949457486725286),(1381,1022420481855627428),(1382,12101573076290526912520),(1383,1022418282630906004),(1384,6899906536868322492566),(1385,8080646798916378140820),(1386,9187437916043569447060),(1387,8523224525002509566087),(1388,75264229494182245739954328),(1389,1135011021691650204),(1390,8449437547608159715461),(1391,1076461478293684399),(1392,9445872477612367298735),(1393,9187564043775935938712),(1394,136350045757470),(1395,8191183131675536384150),(1396,12101519022650443505689),(1397,6789226077374270161046),(1398,8892344050210917417096),(1399,1080961229026295973),(1400,77380587359119061139497122),(1401,77380587593326032837787810),(1402,1878069769794920477),(1403,132506655170758),(1404,9445813956108596502734),(1405,74959267587872811111186552),(1406,7969822202789947973780),(1407,75264524646582227553165457),(1408,9445818455308029493410),(1409,4612194980715181514760),(1410,9445732860525622345887),(1411,1135032458745126981),(1412,68914417101837637952241694),(1413,125355601207437),(1414,6789226075725002719382),(1415,1044961022799651021),(1416,15385724105081305604164),(1417,98966516506685),(1418,990910679572979859),(1419,123157516566553),(1420,761170466211291221),(1421,1878069771674361916),(1422,4612194982366663901201),(1423,6752265019837868179496),(1424,594282553745472044725884289164),(1425,1540353673946251286),(1426,1085494518957400233),(1427,860283745827127432),(1428,8597223195767259463800),(1429,8523251547150365147271),(1430,564567155771016743521914953876),(1431,12544240884268098887705),(1432,12101573076292473487368),(1433,140754468716734),(1434,633901773084911518939671339176),(1435,71335183677961894102401192),(1436,139104194666718),(1437,3023129),(1438,139104395894989),(1439,1117018059497611305),(1440,1080994217999442092),(1441,846776247694557221),(1442,77380587593317786634698909),(1443,8191210140077483237511),(1444,1085491220154384529),(1445,7342659926432953974919),(1446,1153058409375260841),(1447,8117540287063797440645),(1448,1153060607727730850),(1449,10470228065),(1450,1139547611097137321),(1451,1153060606586691772),(1452,564567156693371961605902016660),(1453,1040457421293019305),(1454,74960337607122626161082516),(1455,15033663640),(1456,229254953140309),(1457,1603372184301797477),(1458,186931808608341),(1459,139104932954300),(1460,208915598639163),(1461,1153058408301519029),(1462,121510263562405),(1463,8449622214436684669076),(1464,402911604467305548626650698080924291088388),(1465,1135012121739755550),(1466,9187437916045448609949),(1467,12101532530699875459097),(1468,108312969494662),(1469,1026940575633997924),(1470,76171551124778208997392574),(1471,10920940892388331913241),(1472,28455149672),(1473,1008928926910234782),(1474,4462655056205404788154478449705044),(1475,1121523315976298665),(1476,25233924209),(1477,633898146676441610717452755106),(1478,8892262985418564313228),(1479,139104395952316),(1480,15436030038),(1481,8892168410377017901201),(1482,1819512527466668073),(1483,70428452419725389527392292),(1484,1491065),(1485,119860593524822),(1486,13826056325),(1487,130857119236286),(1488,136354475016279),(1489,8301958157964865118341),(1490,1121528813870047413),(1491,8412688192243149996164),(1492,761164968653152341),(1493,8892262976071775912072),(1494,126454441230361),(1495,139103389237426),(1496,76473745596095335159365794),(1497,1080967826297438376),(1498,1121496924676399141),(1499,9445872513899808006341),(1500,98965710602269),(1501,1026940575633998021),(1502,8449433044006854639763),(1503,1121528813870366817),(1504,828762948696719399),(1505,8302016732799110881332),(1506,9187564017384837398582),(1507,16912449657),(1508,1080987069898653895),(1509,567044548113810799563835556045),(1510,9297978721614351212598),(1511,1878069770600489028),(1512,1139537714687090857),(1513,1878060425221546052),(1514,564557484106178380711255556244),(1515,123160269267102),(1516,1121498018953461784),(1517,70126220951332925597876358),(1518,9298280511169976664088),(1519,1391669466240679972),(1520,633901773859769370366927364258),(1521,8117490733720443977873),(1522,12214657110),(1523,500944830249556484759200505876703185543176),(1524,8892267488468435869836),(1525,1130507972356915350),(1526,15435743287),(1527,8523224525002509770911),(1528,64382089111547529435299997),(1529,6789090952341408063623),(1530,454910295165706265),(1531,72544109497576526230200526),(1532,61150491971345420812094143837891797000),(1533,4787215711312213236697871265726632),(1534,981897982155882520),(1535,1121527164670107874),(1536,981886983952621719),(1537,16644964464),(1538,131956428636185),(1539,972894631259168916),(1540,139102449483830),(1541,136904298922168),(1542,1040435979809628329),(1543,833265998702641177),(1544,123155772080159),(1545,8707894651364685815941),(1546,12080439348),(1547,563005484933226556),(1548,12101532542245754421256),(1549,136904298659993),(1550,65288783485265699161669767),(1551,1711436585461653557),(1552,131404995559591),(1553,7969822201690033627269),(1554,55314555042511816999641128),(1555,702645110525304853),(1556,1139547610425925785),(1557,136904298651801),(1558,972878684850651271),(1559,564565040003244952883033219204),(1560,68915560935102388437680260),(1561,7674638263315883761800),(1562,8302021208909404094606),(1563,567036688804553567486029873311),(1564,1153058409979633848),(1565,131956428963952),(1566,1139547611097505976),(1567,136905372770488),(1568,6789108968389319204997),(1569,1121526065091354820),(1570,1139534412461129885),(1571,6457112614357020278920),(1572,450660955346230907172350394502),(1573,6752265018737282056222),(1574,9187519006128649724039),(1575,136354877866071),(1576,69520245219352135872135336),(1577,1121527164602982497),(1578,1153058409308528824),(1579,9187564044322737938484),(1580,1121523316178034904),(1581,123709622493208),(1582,8449437547608159789189),(1583,1126026915805282482),(1584,563012082606710825),(1585,990910679573217413),(1586,70126147164364328347664516),(1587,139104932790456),(1588,139104396026076),(1589,9335025395928627650713),(1590,76170628674970787597508732),(1591,9445732859425439604886),(1592,9445872507299181199522),(1593,986407079945396372),(1594,1013429776952729733),(1595,16644882519),(1596,1040457420286369904),(1597,15436529751),(1598,8818367923833254756502),(1600,69823915587847537122590807),(1601,1153052361591742654),(1602,1153054010859184318),(1603,584377824689863854081204330677),(1604,169330495365149),(1606,1067452079008948356),(1607,1040455772629680294),(1608,7969709596305850957959),(1609,1153052361591603359),(1611,9335178530960543547549),(1612,139103321890973),(1613,238048294379540),(1614,6715425574331791884309),(1618,9187325324955051303060),(1622,6789217068525815013509),(1623,136904768757976),(1624,1153058409979633880),(1625,1153058409308528856),(1629,8449626711987856973988),(1630,71637304344289428509073540),(1632,169334790389813),(1633,544759511306613043529272934545),(1635,990910679572709523),(1636,77380144857966262831538351),(1638,623994323909329235074583462020),(1641,1153058408301502617),(1642,8302034751047790600349),(1643,1657386792662138897),(1646,1121523315305283753),(1647,2695489),(1648,13577312605488242360361),(1649,1711436585126035509),(1651,8892253978219175354504),(1653,1117020816129425449),(1656,1153058408100200601),(1657,9297717489193711812632),(1658,138551150149807),(1660,950360688592978068),(1663,229254953082900),(1665,1603338648727232548),(1666,70124486754712069675851909),(1667,8892344050210917433480),(1668,1139547611097530552),(1669,136905372795064),(1670,136905372786872),(1672,7969889757333711667335),(1673,139104060448988),(1674,139104060448981),(1676,7859141737249454194841),(1677,1121523864859762841),(1678,9335097462319832539309),(1680,76169005104756330701701150),(1681,136905372401833),(1682,235852022906965),(1684,136904768757944),(1685,1337628469937086500),(1686,1153058408100176025),(1687,1531292599292960788),(1688,1121496924475875481),(1689,16040648838),(1690,1044962122310926470),(1691,1648378493358686247),(1693,1157556511042060466),(1694,1126026915335233695),(1695,855786745887121574),(1697,1121523865061089449),(1698,131957302001805),(1700,1139547610023387289),(1701,2535563671855448907461402672087084),(1702,1130524467044843668),(1705,13826056343),(1706,16643981367),(1707,2031798),(1708,9445818456959444689053),(1709,13577312602188096593959),(1710,13577312604388730732561),(1711,1022438075987951764),(1712,1121522215793647785),(1713,1121515609998917656),(1716,9187559531922454118424),(1717,1139547611097129129),(1718,9150292209824074612856),(1720,71939646596753318401589398),(1721,1071983720276615337),(1722,1026913079789002789),(1724,60150848751903525773131908),(1726,13577312605488242499632),(1727,2150175606465360032561456377667590),(1729,9224371949784257519766),(1731,12581147888162202624041),(1733,1153060608667254963),(1734,1067474069576982676),(1735,824258249356419222),(1736,116010960257179),(1737,8707908163811694452869),(1739,846777347407683748),(1741,9224444015624163000482),(1742,15089819494548301324294),(1743,8117526774614708363397),(1744,37783101282034714451288105),(1748,132506655170726),(1749,89464348029142593159110664),(1751,972878684850643080),(1754,7969952807728494739589),(1756,116561924366485),(1760,8264573720276410548248),(1761,68916630855267512113897604),(1763,55616823417928518548480145),(1764,1153058958661312671),(1766,1153058408100192409),(1767,67706598221985866740187232),(1769,1139511323186667673),(1770,9150301217023463555192),(1772,208915598770235),(1773,824258248752439446),(1775,59847953106111429574983815),(1777,119688268305299409180672066),(1778,1783483730783207455),(1779,76473007717346079250292900),(1780,8302030215556687446044),(1781,1035923583082487951),(1783,104465954168995),(1784,12101532534548031938567),(1788,1085497268072390852),(1789,626467786025566774630070681732),(1790,981897982156111924),(1791,6678424000340991131676),(1793,1135039055814598697),(1794,981897982156128310),(1795,1135026966690889852),(1796,1035947774888738918),(1798,1085494517078237350),(1799,101167217795220),(1801,136350113407127),(1805,105014904504479),(1807,59243416400319521383055493),(1808,1040457421158686884),(1812,810733705034899477),(1814,5132068672287477190466748827205777),(1815,107599010140684363212816420),(1816,1040457421158785193),(1817,9150598491985956544632),(1818,83572547641368),(1819,990878239617548349),(1821,8264848494286016135264),(1823,626464157218677831915835392145),(1825,1031427681043259561),(1826,860288145685758111),(1830,1153045212417122463),(1831,77380587633858429484122274),(1832,6678405983748827086872),(1836,454910295165706260),(1837,75566387153120552895791250),(1838,9335178522163913654445),(1843,13826056335),(1844,1117016417612955768),(1845,136351656640599),(1847,9187564043776003080376),(1849,9445818456959444811983),(1853,9150409306713055330424),(1854,126455917502516),(1855,9187519004477435986054),(1858,1035908187637710935),(1859,5756068766865921843224),(1860,9150598490336890331256),(1861,9187491959788853706900),(1862,1121522216397635753),(1863,98966247841844),(1864,3833831032339546779526326211854472),(1865,1116997721619628086),(1866,136349911810073),(1869,9445818456959310561425),(1871,9335137992517053251729),(1874,136349912072312),(1875,1117015316825890936),(1876,9335178533710396661980),(1877,1121528814003601508),(1880,9187559513783263952992),(1881,139104194666686),(1882,136905372786917),(1888,1603340847951945813),(1889,126454038454296),(1890,136349106503705),(1891,136349106503711),(1893,100066161770521),(1895,9187519006127642976407),(1896,72241878051680065372356742),(1898,229253879078941),(1901,1121523316176773159),(1902,126458870366295),(1907,41543060570417834259477853543242899606),(1908,851279296895164548),(1909,6862963503626974257287),(1911,1117024664285020265),(1913,70126220951326327857029282),(1923,810742502202318983),(1924,71335183677961894102442152),(1925,126455112196136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2600543 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd841ae81111901 0xaac025898b0746 0x150414582d105b2 0x2654285850f0606) (w 0x2c429f800d0456 0xd4c66f839687cb 0x20ec3bd880d00b6 0x9bc336876088c3)) (q (w 0x91427f836308c2 0xcc417b8231039a 0xc241158a1907ca 0x150c2a0851b09c2) (w 0x34285850f0702 0x8ae63c80b10a7e 0x2ca2042c08504a9 0x34285850f186e))) (q (q (w 0x3a5217bc0b10a7e 0x1dec17b82b701da 0x1504145822b0bc2 0x34285850f0606) (w 0x16ba115c0b10a7e 0x1ae42b486991a6e 0x6c1f9836f09fe 0x27cc5bf8b770362)) (q (w 0x1c7434b89e70e1a 0xd8c2f687210e3e 0x1db444084f104de 0x140c272822b0ffe) (w 0x150c2a0851b09c2 0x143c181841b0702 0x2c429f800d0a16 0xc9415b401b98f2)))) (q (q (q (w 0x7c463e422b839a 0x341458231120e 0xbde00d80b10a7e 0xc0e0cf81950e71) (w 0x290c361870d085a 0x300c1b7cea51702 0xf9632f84d1014e 0x316c1b7819f0ea5)) (q (w 0xf9458a84d3014e 0x168425b86470cbe 0x13fc0a48a01068e 0xc8c11b824300de) (w 0x8ac15b82dd048a 0x118c17b81cd1462 0x146c145866f0782 0x2c42a185410a7e))) (q (q (w 0x298406d800b000a 0x17843b6422b89c2 0xf064b3867c86df 0xbf41188adf120d) (w 0xa2c48b8a3107cb 0x6c058853f001a 0x10b62708a6101b6 0x6c165800d12c1)) (q (w 0xbf4058853f0456 0x118621684e114c2 0x118411b82430139 0x1464131800500de) (w 0x6c270842d0596 0x42408883c10016 0x2c42a085430456 0x122c266808484c7))))) (q (q (q (q (w 0x277421e8451090e 0x98c15b84f5039a 0x150429f828b0782 0x4240378111082a) (w 0x2c400585430456 0x2582042c0db000a 0x181c52440db8c12 0x304c1ad81f50a32)) (q (w 0xadc19182450762 0x3414584e1039a 0x21400d80b10a7e 0x14fc00680da8457) (w 0xa2c2ee801b0162 0x2a8415b40db89c2 0x14240fa890705fa 0x2c429f822b01b6))) (q (q (w 0xa2c2ee80850036 0x66c48340db89c2 0x2c429f801b001a 0x28c41f282b28337) (w 0xa2c27085dd01b6 0x6c058853f001a 0x8ae249862a81b7 0xdba131c5e10f5d)) (q (w 0x2c459482630312 0xadc18e8e9485fb 0x2c42a0828b0dce 0x21405885410ef6) (w 0x278c43f435b8336 0x7642f083b18ffe 0xf3c017805105b2 0x1c8434b854303a2)))) (q (q (q (w 0x6ec1af8c130bda 0x3406d80850516 0x146c1b884e10a7e 0x73465d43c18162) (w 0x6ec08782fc87cb 0xa2c0fa893d05b2 0xf94058853f001a 0x1de2216c4e106e2)) (q (w 0x18ea1c4c7610712 0x164438683890bc2 0xb2c2f685190e3a 0xd6c722831d0782) (w 0x2b7417e82b70ad2 0xd7c3d181d11826 0xa2c06d819b085a 0x14fc00685430a36))) (q (q (w 0xf94042801b0162 0x51a06dc4e106e2 0x24f416881bb0556 0x7d4006828b0c12) (w 0x3b41d281f512c2 0x14fc00680db01de 0xe9c042801b0162 0x36e270837107ca)) (q (w 0x51e2d086eb001d 0x36c00d81f50a32 0x2b5a155c4e10516 0xc7c0cd42fd821e) (w 0x304c1b082b70b06 0x1b4407787a303a2 0xa2c27080db0556 0x21405885410a7e)))))) (q (q (q (q (q (w 0x36e0fa84bc810b 0x14fc0cdc5e110fd 0x98450c42ab8162 0x1e3c15b851905b2) (w 0x27cc0ca81b103b2 0x1784145876d126e 0x2e24390869704de 0xc7e0c487ae84c3)) (q (w 0x984088835b8eda 0x4245de42618bc2 0x150c28d84e104c2 0x6c058853f001a) (w 0xbf436842618556 0x14fc14587a305ba 0x6c449b43618162 0xd6a1e0c28b056a))) (q (q (w 0xc8c12a435b8376 0x9c01187490fd6 0x1b440e882b709fe 0x16bc1f7856906b6) (w 0xb2428c859119c2 0xa2c27083c10596 0x9bc2f080850036 0x1504390869704e2)) (q (w 0x1c3438f89e70a36 0xaac29f8b890e3a 0x9841b080b10a86 0x1d6423c87ce84ab) (w 0x7c44f98a190efa 0xd4c19882d903b2 0xa2c27082b70612 0x9bc058853f001a)))) (q (q (q (w 0x764356435b8e6a 0xa2c0d881cd0402 0x2c429f800d0a36 0xc7419182f68783) (w 0x9541e0835a85ef 0x1ad434b826106c2 0x9bc5c487210e2e 0x28c458642558556)) (q (w 0x9543ff42618516 0x95605885430bc2 0x95612a80851009 0x27cc18ec1d90979) (w 0x62434b835b8f5a 0x9bc3b58b890e42 0xd4c3078d208783 0xb642c883310b5e))) (q (q (w 0x27cc0ec81890a32 0x1ad4137828b0576 0x1c5c47d87210d2e 0xf962f6871d0e1a) (w 0xcc42d7860f06a5 0x7d428c82d90b22 0xf943be8a6f1ca2 0x1ad413780b90516)) (q (w 0x1c3438b88fb0e42 0xa2c1e085ed0e3a 0xf9606983608783 0xf04216c5e10ffd) (w 0x21400d851b09c2 0xf9405885430556 0x3e410642ab84aa 0x8362f687210d0e))))) (q (q (q (q (w 0x10b405c85e10eda 0x146c12a83e50556 0x1b4212ac0b10a86 0xd82155c0d701d2) (w 0x1e8c42a83c1977a 0x3b9a1f2c0b10a82 0xadc05b81cd0ba6 0x3414582f7027a)) (q (w 0x1fac59480b10a7e 0x2c42a0825507ca 0x1b440fa86ac885b 0x3414581d1039a) (w 0x3a92230c0b10a7e 0x10b423082b705ee 0x150412a83e50516 0x168c50c42f78162))) (q (q (w 0xadc16585191d4a 0x3414584e10d7a 0x9541f2853f0036 0x10b617b80b10a82) (w 0x10b40e88e7b0aa5 0x9541f2877b05ee 0x13fa17bc0b10a82 0x16bc04f8569004e)) (q (w 0xaac2c8803d0086 0xfbc0d8879b0a32 0x2dfc0ca875503b2 0x1c3413889df17f2) (w 0x4743418a430d86 0x22c413784e101f2 0x10b605c880d00b6 0x1ef43cd80db0555)))) (q (q (q (w 0xbdc2168189032a 0xa2c12a83e50ef6 0x150c2a0853f0a36 0x6e042801b0162) (w 0x36e438811b1101 0x6c04280b10a82 0x1dac08d876c84ab 0x2aec1938b4285ef)) (q (w 0x30c43f878f04de 0x2e121f2c0b90236 0x219c08983270922 0x6843a387ad0f1a) (w 0x21bc1388189032a 0xa2c10680b907ca 0x1c7c4f387210d2e 0xbdc2f6871d0e1a))) (q (q (w 0x1ff408d87fe841b 0xd84106c20d07cb 0x150c2a0853f0a36 0x95400d80850162) (w 0xd84084820c86c3 0x150c2a0853f0a36 0x95400d80850162 0x9bc0c4835a841b)) (q (w 0xc743d7435b90de 0x21fc137818913e6 0xa2c17b835b0236 0xf942f687210d2e) (w 0xd6e10683c0863b 0xd8631384cf0c55 0x954106835b0639 0x14fc2a180850036))))))) (q (q (q (q (q (q (w 0x379a00dc0b10a36 0x2d4431383c51dd2 0x1604300863f0c6a 0x24ac774822a810b) (w 0xb6449e8bd10832 0x7d400d84e1175e 0x112a058c5810c02 0x10ba106c3610456)) (q (w 0x24ac27f844b078a 0x144c2a0820d1dd2 0xd1449e8bd1010a 0x1604300801b09c2) (w 0x141c759844a84ab 0x138427d892b0a82 0xd54106431d8b02 0x8f44d9435b8c02))) (q (q (w 0x95418e835b1dd2 0x16040fa801b09c2 0x836300820c847b 0x189404b863302f5) (w 0x13fc0a583c5045e 0x3ba419482371256 0xbcc096804f041a 0x25842d1808505ae)) (q (w 0x8f45ad8a890a32 0x6c27080b10522 0x3c2c0860103ea 0x113c68a8450810b) (w 0x214025810f1512 0x21600781f50b02 0xf44202896718b5 0x280424384ff06fe)))) (q (q (q (w 0x43c089844f08a2 0x2a245ad800f0036 0x3932106c1f509c2 0x13c04b84bd068e) (w 0xf4420284d300e2 0x168c5448451090e 0x13fc1bf81f50a32 0x13e5ad801b09c2)) (q (w 0x1ec204bc8150539 0x63e0c7874b031a 0xd04160812f00ba 0x25c5dc8786845f) (w 0x377c2f687210cf2 0x2df416b84b9025a 0x8be2ea81f5045e 0x8bc3cd819d111d))) (q (q (w 0x10c421384951172 0x146428a851b001e 0x1fd2117c44503ea 0x1c3404b882519c2) (w 0x17b4390871d0cf2 0x9560c187bc847b 0x5340af823d0f36 0xfbc143805d1bbe)) (q (w 0x13c222822f07a2 0x3ba41bf81d3044a 0x6c50084ff0362 0x146c5448b5b001e) (w 0x138428c85910a2a 0x34042820d03ea 0x2fc067404f8da2 0xa7467080170192))))) (q (q (q (q (w 0x24a439a870d053e 0x5e18a86af0d66 0x1f40958e3311a1 0x6443aa877b111e) (w 0x8be3de818d0312 0x38cc4b98a030b79 0x68c66b888f0e16 0x4ac4b08ddf0eaa)) (q (w 0xa4411782f3025a 0x11cc19882d905ae 0x9bc1c7879b002e 0x146c0078031001a) (w 0x203445485190b22 0x22c4270851516b6 0x7d45448827116a 0x7d454488710036))) (q (q (w 0x9bc00b8472845f 0x206443f87ff1106 0x164401882d70662 0x330a00bc87b03ea) (w 0x1e3c3a4848f1bbe 0x21fc4418af519ae 0x1c3438b85e10d42 0x1c5a11ec5ed0e3a)) (q (w 0xa1e18a85ed1342 0x1d2c6ef8cc30f21 0x335c143846708e2 0x1c5c57a871d0e1a) (w 0x11c44d042878bda 0x1c5c18a8287111a 0x62c44842878bda 0x206a18ec8b3101e)))) (q (q (q (w 0xa1c41287f50316 0x17b438e870d063a 0x5c096812b047a 0x14642c8851b0bc2) (w 0x2a242708515089e 0x6c36881f516b6 0x834027822f100a 0x1b440068085001e)) (q (w 0xb4408782f2802f 0x8c449e829105b2 0x14642d180170b0a 0x6c2708b5b1512) (w 0x34368800f03ea 0x13e50084f8802f 0x70c0c5cad10461 0x8362a18e210eba))) (q (q (w 0x3c4253808102bd 0x24f421e814d0b0a 0xb5c4a688f30522 0x121c10682f31532) (w 0x6c270844f1402 0x8be0fa800f0096 0x2064441838f0f1d 0x61c3d6423d90ca)) (q (w 0x238c3b141878ed6 0x61e0c38e291266 0x27446883630362 0x13e427d89c71e12) (w 0x8c432285850986 0x175414882c11526 0x3d462a875d1172 0x25ec2a08bff0832)))))) (q (q (q (q (q (w 0x138411784430ca6 0x3400781f50036 0x5c023804b0082 0x3234621422f8da2) (w 0x24c45008287876a 0x6c1178451089a 0x8be36880170096 0x52c04e88f7031d)) (q (w 0x29d4590414b888a 0x8942c2814b092a 0x6c1bf81d3046a 0x11c0258041001e) (w 0x111450086d1002e 0x2fac3cb414b845e 0x13f42c28507127a 0x111c222814b09fe))) (q (q (w 0x3c0fa84e11402 0x5c025800d010a 0x2a620a5c22f0da2 0x7d417285410656) (w 0xf1426d418f8096 0x18d42c284f90506 0x3416b893d0c7e 0x144c0c7844b0096)) (q (w 0x203218ec4e103ea 0x1e6a0c2c1850dea 0x21c441388b5071e 0x1c8433c80968657) (w 0x58c19585ed0d42 0x271c1e281b11dd2 0x8c42c284f909f6 0x25e00d84e10522)))) (q (q (q (w 0x21fc3ff8a971105 0xd0639086b50bc2 0x23421adc5ed0d42 0xe3c3cd8e330102) (w 0xd6c4388827116a 0xb6425e8331127a 0x1d7418e812b012e 0x21400781f50036)) (q (w 0x52c225804b001a 0x5c117818f030a 0x1a8441340978da2 0x16417d8754863b) (w 0x33c1ca839906c6 0xa7c0db80b9017e 0x24a439a8973053a 0xc5445486af0d62))) (q (q (w 0x132432140cf916a 0x1ef20dbcbeb0c92 0xd042f642fb9d8e 0x11cc067879a8683) (w 0x22c445a826f071e 0x4641a08871101a 0x6c2258185063a 0x25c28381b70662)) (q (w 0x7d4018814b0896 0xe040068085001e 0x5c117818f0096 0x70c47440858da2) (w 0x21404bc5430b72 0x3400b804b045e 0x12cc0bf40178da2 0x57c07b4085868e))))) (q (q (q (q (w 0x138427c83c50262 0x3ba4368804b0082 0x2140a6801b06fe 0x1b440258097008e) (w 0xb0409b40cf801a 0x6de2ea86450297 0xb64198834111cd 0x12c0208bd7036e)) (q (w 0x197c0c2831d0da2 0x223c0d18754836f 0x28464880b90f3e 0x11c02081b717ee) (w 0x63c0c2831d03ea 0x25c00d837f0362 0x8d4067800d0096 0x8942c284e1009e))) (q (q (w 0x33e368800f002e 0x18046fd83c50c55 0x6c2708ee9019e 0x1614025800d012e) (w 0x161427d86d1001e 0x62c27086d1001e 0x12c0fa800d0eba 0x89c07b40cf8da2)) (q (w 0x27c03e83cf0792 0x62e26584c50262 0x13fc0138283013d 0x62c32f85811256) (w 0xa44118826500e6 0xb6432486430bb6 0x13840e9893d17d6 0x10400b800f0036)))) (q (q (q (w 0x3404b818f008e 0x141c36881f50096 0x3dc098418b819e 0xdc41e284f7036f) (w 0x6da113c221001a 0x3ba4115862b0932 0x193c25c822709fe 0x10400b801b09c2)) (q (w 0x62c2c2800d012e 0x2fac3218649001e 0x141c368804b03ea 0x1e0414f41b7819e) (w 0x27c208830905f6 0xdc41e4831d01ee 0x53409880b917f6 0x197c04284cb098a))) (q (q (w 0x2fac3248643036e 0x10400b801b09c2 0x3404b8185008e 0x141c0fa804b031e) (w 0x62c2c28225019e 0x3442042c6d1001e 0x1302067c6d10096 0xc5444783f70952)) (q (w 0x22d444087bd09aa 0x18c431e88711162 0xb045d785dd0682 0xf1420c831d019e) (w 0x6c2708371077a 0x63c0068097030a 0xd1c19886d10096 0xe6402c8754819f)))))))) (q (q (q (q (q (q (q (w 0x123c1e883ef080a 0x1ac404089730ff2 0x9bc1c784730f36 0x203445888b50f7a) (w 0x61418e834110e2 0x2e455989a081ef 0xc5423987e50d5e 0x22c445a826f036f)) (q (w 0x2f1a113c827101a 0x1e62115c26f036e 0x8ac3dd8183157e 0x203c13981b68457) (w 0x274350822b1016 0x14740d8837f044e 0x138405880f709fe 0x11c02083810036))) (q (q (w 0x12c0c7800d012e 0x33c0a585850da2 0x62c0428331068e 0x12c0208017001e) (w 0x2e5c43f40858da2 0x13e427f801f0362 0xcc449e858501ee 0x138416b88f3156a)) (q (w 0xe040fa800d0036 0xa1c17940978096 0x61a04bc01b012e 0x2c61b1814d02c2) (w 0x6c477480a102fe 0x13ec78486351362 0x15045ff862f0c66 0x106427082f31966)))) (q (q (q (w 0xf1c1de801b01ea 0x28405840cf8792 0x13ec78481b11dd2 0xf1c1de80f509c2) (w 0x7c0cb40b18792 0x12e432088d10cbe 0x52e1a082fa81ef 0x61e0c2831d0c9e)) (q (w 0x3dc0c38d8b0295 0x3de0c2831d0baa 0x18ac0b083410655 0x141c07b80a11766) (w 0x5340c2831d0162 0x17541488331068a 0x2a6416b88f3156a 0xf1c1e283c9019e))) (q (q (w 0x3c0fa8097077a 0x11c0258041002e 0x21400d80f50da2 0x10dc24a80f0812f) (w 0x310a050c5db180e 0x35e449e82f30b0a 0x25c50080a105b2 0x3c0fa800d0036)) (q (w 0x214368804b002e 0x216500820c802f 0xa4427d81c31de5 0x138410688b9078e) (w 0x21420c8d730a86 0x7d4006804b002e 0x323a00bc6d1001e 0x3c2042c1f5071a))))) (q (q (q (q (w 0x104c21d84370906 0x13c65e83b4812f 0x2862a084e11402 0x2c61e783c91885) (w 0x1f42067c291124d 0x3c62ba8df916da 0x2fca07bc54101fd 0x178437440ff8216)) (q (w 0x11ec24388488297 0x26e4514800c82c3 0x61e0258390830b 0x1fa20c5c6511961) (w 0x196450b41978956 0x83625788cc836f 0x2bfa113c445157d 0x19342a6422b8aa2))) (q (q (w 0x9ce2408a08846b 0xf9a143c5311831 0x14a41c342c18c96 0xcae0068c6e85f7) (w 0x26ea116c52b0459 0x383c130434181ce 0xd6e08984be84c3 0x2d621b0c02b0939)) (q (w 0x7ec138438781da 0xc5420e89a084e3 0x1d9c6c6899e8723 0x20e041899e8783) (w 0x172428982510fcd 0x195430385c0878f 0x11fc25684da87cf 0x109e49e8b00883b)))) (q (q (q (w 0x24f2216c93d1a7d 0x24368442f9372 0x10de0a0813d0863 0x138471881c718c9) (w 0x11861108ada88a3 0x3a6a231c5e11169 0x10145bd44818cba 0x12762bf83d08927)) (q (w 0x129e002800b00dd 0x12e624584431325 0xf1a25fc0d9198d 0x13840e881c70506) (w 0xa0e29f8df90b7e 0x325a1e3c2e919b9 0x20544bb44c59352 0xac01484fd113a))) (q (q (w 0x18c459812f01ba 0x1b2c28485951192 0x175414981f914b2 0x23e457381d9008a) (w 0xd1c0bf841711e6 0x118c172880f021a 0x132625a833c882f 0x2882268c4671c6d)) (q (w 0xefc26e44f19282 0x1794441450789b2 0x203c299850b914a 0xb8c535450f8ca6) (w 0x36aa287c80f0a1e 0x10143ab452b8a6a 0x2ba2299c19f09b6 0x168c4f043dd87ba)))))) (q (q (q (q (q (w 0x220c17288ba8a9b 0x39622a9c4491816 0x396444e45b98196 0x17945f788a48b7f) (w 0xc50c8261022a 0x30c4159879d000a 0x1df43f980b90186 0x48c14582df1106)) (q (w 0x76470189de8b83 0x3e445282d5150a 0x1a5c361811d05f6 0x288437086dd0d0e) (w 0x227458385350b82 0x1df4287805b03f6 0x110c43988830aa6 0x2104091828b05be))) (q (q (w 0x6c4c142fb94ba 0x2974420812305f6 0x175447c42fb9106 0x381c24785328b83) (w 0x1efc2598dc90c0e 0x21042a9877d0312 0x6543ce865314ba 0x142c2a9877d1436)) (q (w 0x21cc17d80c90b7e 0x154c3be850f0886 0x2fd43ed812285f7 0x1df42878a5d1082) (w 0x142e44e82fb0aa6 0x2a3c3df840518d9 0x1d5c24584df09b2 0x6540cf879d0312)))) (q (q (q (w 0x142c43985530efa 0x14aa285c65305f6 0x32cc4c1450f8d2e 0x220c17d850b0ca6) (w 0x142e3298dc885f7 0x118a299c29311b5 0x14ec459455385f6 0x154c4488c530b2a)) (q (w 0x22722dfc463101e 0x260c40785bf0a6a 0x17264c58bda8b7f 0x183e4f58d7f1cb1) (w 0x84231ec4671659 0xaba336c853039a 0x260a157c6070282 0x16542d4466f8a8a))) (q (q (w 0x12d432245a98ca2 0x34344c146838c0e 0x118c2f4884105ca 0x118c2a9841b15c6) (w 0x1b1a337c4630cde 0x143e6f880550a1e 0x1a662a981911121 0x1df42a981a11121)) (q (w 0x1a6634c8cf28d5b 0x17a435681190532 0x26dc6ad830a8d73 0x279c34b88450e22) (w 0x19ac1f886c70d7e 0xda46c3850f0c1e 0x1b62185c3f704de 0x31546298633082e))))) (q (q (q (q (w 0x22b418583f1913a 0x224440785bf10c2 0xb9433788b30aa6 0x1ab423185e91082) (w 0x1ae441480bf019a 0x361c510430b9306 0x224440785bf07e2 0x210435682e50aa6)) (q (w 0x229418584630bd2 0x1ab408c86990bca 0x85e10b830b8bd2 0x14b44528c551139) (w 0xfc60fd8bdd0a46 0x13ec01381c3133d 0x105e27083c11886 0x2292287c1b11265))) (q (q (w 0x30fc686889d1752 0x118c18581fb17ba 0x2c1c1fb85ba8b7f 0x15242a788b3114a) (w 0x118c2a988910aa2 0x67444845bb8616 0x2fdc0a8460f8aa6 0x286c27085210d96)) (q (w 0x1efc452889d1b8e 0xfc4291852d0eae 0x22cc0f781a30322 0xc2c3be81fb17ba) (w 0x16fc2a9889108c6 0x85a1f8c60f0f3a 0x1afa10bc3f10a36 0x153c2dd889d19fe)))) (q (q (q (w 0x22ea1f8c30b08c6 0x154c20d844d1a86 0xfc408c830b08c6 0x114210bc2170192) (w 0x229444e84e10a42 0x22cc28d85230a5a 0x48c174841b023e 0x348c231830b042e)) (q (w 0xc2c10b812305d2 0x176c617421788c6 0x18f2185cab50682 0x85c44143418612) (w 0x6c427443f190e6 0x15ac15982b50612 0x13a627886fe88c7 0x35c1a287c50dd1))) (q (q (w 0x6543c78a1901d2 0x179c4188a0d146e 0x6e440c81b10fae 0x7ec27285030aae) (w 0x19dc398863689e3 0xe2c51086bb1282 0xfd41f980350a0a 0x277c2d7811d13ee)) (q (w 0x1a3c35f87090b66 0x33fc2b5826f0cfe 0xd602d83690a6a 0x14d427584f11a51) (w 0x106c08c844f089a 0x2a1443c84e906d2 0x211c43d803510fe 0x106c08c844f089a))))))) (q (q (q (q (q (q (w 0xc9c32c8b348717 0x13941c588830922 0x11345fa8819089e 0xe2e0fd841b0232) (w 0x654274cc990f1d 0x11345fa88191106 0x72278c41b0232 0x1b5433d800100ea)) (q (w 0x3ec000c3b707f6 0x1e3c1c582df1062 0x27dc0ca803707aa 0x4740cf81b515d2) (w 0x1a1c34b86c30e62 0x14d437086dd1282 0x2064227805b06d2 0x12ec278803517ea))) (q (q (w 0x21ec20d8119089a 0x28aa00eca21108e 0x2a2c72282d103b2 0x9846188a310362) (w 0x1f5c16f828b141a 0x83a01bc4e503f6 0x159a03aca4d0e5e 0x158457483d5033e)) (q (w 0x1c7c47d896d13ce 0x14d42f681a90e2e 0x76c4ef40fb86d2 0xfec54841db972a) (w 0x4ec1cf839d08d6 0x16c1b485350312 0x1a246ce86d70186 0x9bc06380bd0cd2)))) (q (q (q (w 0x76c17a835304da 0x1ad40d0887b0666 0x14d402d8697036a 0x211c11180c7017a) (w 0x220411680fa8277 0x211c09d8831006e 0x4641b4853510f6 0x2fd440c81a100b6)) (q (w 0x1c6407d413b8172 0x93c41880371102 0x2e5434d81db13be 0x88c334813b061a) (w 0x4641b4887b108e 0x6d45fa88190342 0x2e429a805b0d2e 0xec2063c0c7017a))) (q (q (w 0x3ec0d485ab0072 0x14d40fd887b108e 0x1a5c0d0805b06d2 0xafc1a789de8277) (w 0xdc418810103ba 0x2e4063813b1102 0x16c08c83690a6a 0x1a5c3558bf51032)) (q (w 0x13742588b9a806f 0x120432e848f08fe 0x1e3c3d784091102 0x6243a4887f01f6) (w 0x740cf8035032a 0x21d443d8847006e 0x1f045cd40358342 0x33fc38b4037951e))))) (q (q (q (q (w 0xdc32c88811712 0xaac43f8087186a 0x124419387831d3e 0x3e43a4878f0f5e) (w 0x4740cf81950312 0x21d402d81fb003a 0x13945fa88190342 0x7601a88830d0e)) (q (w 0x220c00e80c309d1 0x20640d08875006a 0x1e0c43a401d97ea 0x30c40c878f0342) (w 0x13940fd80b90192 0x743708a20806b 0xfea01ac883006a 0x1b54273856b033e))) (q (q (w 0x15841ea83670cee 0x1b843808ae913ee 0xd400e81a10d8e 0xda429a887b108e) (w 0x91c1e7858e803b 0xde091831c806b 0xd8c56280511661 0x242c08b8447087e)) (q (w 0x16cc3858e8f12e6 0x15ac297847507ee 0x205c233826f006e 0x1e1c25c87a48187) (w 0x1d8c063c1950312 0x30c40d80fb8de6 0x205c3508827103e 0x205c07d88268187)))) (q (q (q (w 0x206c1fb88e081f7 0x15ac29780c301f6 0x30e350826f006e 0x206c57486f30ec5) (w 0x1c24385889712e6 0xdc2b5852f0b66 0x9240a1872281f7 0x1a7c018807700f6)) (q (w 0xc5c334815d02c6 0x378c1d08309061a 0x2e400c80bd08ce 0x33fc4d685610c26) (w 0x1f1c47d88c30e6a 0x15ac29788131042 0x352c20f4019806e 0x1bfc03a8941061a))) (q (q (w 0x6d4376824f09ce 0x14bc347870913be 0x1d602d826f0ad6 0x1d467f801913d9) (w 0x206c3a086f30ec6 0xfdc1fa83f307f2 0x204c41089fd01f6 0x30c137803709ca)) (q (w 0x177c00cc6a1104e 0xdc2b584ee817b 0x209c379881b0a5e 0x1b3440b40c3817a) (w 0x7ec27283690aaa 0x2f441385030b56 0x30c38488c309ce 0x14bc01b856b0032)))))) (q (q (q (q (q (w 0x46405e882717b2 0x305400c40378032 0xf345c586428033 0x6942ca83e70ba2) (w 0x10fa05ec65d0f8e 0x90c4c440c386e6 0x10fc4688083044a 0x20746598e7c81f7)) (q (w 0x47a080c7f50032 0x194c08082e308b2 0x78c1da410193b2 0x2dfc0ec81b11512) (w 0x16c4b98997040e 0x17d43118d92822f 0x4446288b050e46 0x286c04685a70226))) (q (q (w 0x123c2b48dfd0cce 0x2f0c2c884db0b5e 0xd1c2ea86070c8e 0x1d043d284b30a16) (w 0xd4c0cf81891626 0x1d8c3e386b10e16 0x9bc0fd81230de6 0x4ee3298019103a)) (q (w 0x40409d81171cf9 0x31c40b89d90a76 0x207413786f30ec6 0x14b440e41018032) (w 0x50e4988ecf0277 0x47c0a18523103d 0x31c40b81010fea 0x31e379876313b2)))) (q (q (q (w 0x5ca080c5230855 0x40640f81010ca6 0x4040aec549195d 0x37f40e18a2282e7) (w 0x194c50d8b050d06 0x13843d28b870966 0x14b4408881d0672 0x15240b9842b0286)) (q (w 0x31c19887c70202 0x3c244e38a2e818f 0x15a43a083ef09f6 0x9bc2d78cd70b62) (w 0x1fd429d8019103a 0x4042c880f68203 0x13842a081170e16 0x14ec00c881d04de))) (q (q (w 0x31c3fa86f30ec6 0x2b7c62840199cfa 0x40613f8b92818f 0x6441285450179) (w 0x6640c89d91cfa 0xf2404f40bd8fda 0xe8c1d6849a8287 0x6a662b882482e7)) (q (w 0x206408f8d610275 0x76e55a8e7c8277 0x4ec3fa8037103a 0x20444b789a5104a) (w 0x17a440c80bd0ec6 0x25fc73e413b9032 0x242c09c41dd8fea 0x206c09d8051033a))))) (q (q (q (q (w 0x1bbc05e87630032 0x23aa09dc0bd1032 0xdc0ee41e3817a 0x205c6788651104a) (w 0x20640f180bd0ec6 0x146c59881a8817b 0x27ac36e86c30bfa 0x48c05e847113fa)) (q (w 0x206c40c81e30276 0x78c0ed881d0032 0xf845ed40bd9032 0x14cc62087228247) (w 0x1e943c38151021a 0x68c0c8819d0e82 0x13846298bf70c6a 0x206c2a08c551436))) (q (q (w 0xdc40e8e7d0032 0x20444b785f9104a 0xde40c811911a6 0x204409dc93b1261) (w 0x2d405985dc82a3 0x13842f481508167 0x14b4291881d103e 0x171408f8651104a)) (q (w 0x205c01b87f51206 0x2f42f584471032 0x338408b870a806f 0x9bc1fb8c530b22) (w 0x19444bd40bd8a76 0x206c01b8e8e82a3 0x26c200cc31d0032 0x13a01bc23113c2)))) (q (q (q (w 0x3744e041a98b0a 0x7761d68af883b7 0xff432382530b95 0x12345cd84af0b36) (w 0x3aa42ba8ac108fa 0x39ca0f1c6010fae 0x1f2443c4223895e 0x11f42468b9a845b)) (q (w 0x91e25588d88487 0x93e25584af1735 0x191215fc01d10c9 0x165453142f58c0e) (w 0xc5e16e8260861b 0x42e0b2810b1611 0x5fc0a084b716f5 0x42e03e810b02ee))) (q (q (w 0x59625684b116f5 0x1f40b281a11109 0x21dc2f0889a82cb 0x1a74045810a863b) (w 0x1ec3ef8e45063a 0x266c03b81650ee2 0x55c55e410b90ee 0x1adc3058145052a)) (q (w 0x22c0438b7b0462 0x1f403d87df011a 0x21da0abc10b00ee 0x44c4d741658bd2) (w 0x5f40bf813d0d6e 0x386c085807702ae 0x2272085c7df00f6 0x620abc885139e))))))))) (q (q (q (q (q (q (q (q (w 0xd1c4d74295939e 0xd9e08889ae8667 0x59441a85330639 0x125443489cf0ee2) (w 0x11542b78b7b110a 0x286400c808d02f6 0x5dc04589a9113a 0x221218ec7df027a)) (q (w 0x21a43b889cf0966 0xc740ad80d901a2 0x28644d48019113a 0xd9c0bd81770116) (w 0xccc09e810b0fbe 0x15bc24c8156863b 0x2345bd88690ee2 0x115400c80d901a2))) (q (q (w 0x23740ac817b02ee 0xccc18e8aa302be 0x30a085c10b027a 0xb7468c40c3890e) (w 0x34c36841578516 0x364368431d9862 0x17845c840d981d6 0xd9e2f0878e8667)) (q (w 0xe2e01f803d05ad 0x21d21cec5e110f1 0x178443b439f8bc2 0xed421989d68743) (w 0xf2655a84e10a92 0x20ca1e6c5031789 0x20bc4b284711d1a 0x1d921e7c0190172)))) (q (q (q (w 0x111c1f0c443162e 0x2ad44208315079e 0xf240e380190362 0x3024223801e879f) (w 0x2ad41e481c7079e 0x4ac1f043c99062 0x3d40058e7e879f 0x13844eb80290416)) (q (w 0x82e1e7812b0a82 0x8840058ed10fcd 0x138401481d301ea 0x138410589d70a82) (w 0x82e1e7812b0a82 0x138410582ad13ad 0x2c5a105c3cf0a82 0x2ad45258541195e))) (q (q (w 0x13ec1b8858c855b 0x74c2a084e1076a 0x16341e5899e879f 0x11721f0cb370ece) (w 0xfd645e84fb048a 0x25743c480b907c2 0x20bc0598471071e 0x2ce4208019062a)) (q (w 0x48a0d4c1a91c09 0x104c69d82970016 0x18bc27082250352 0xf2c47f41238c6a) (w 0x48c59b83cf0b1a 0x32cc50d862f0166 0x1504270809b055a 0x194c65986511066))))) (q (q (q (q (w 0xaa40b141239966 0x316405e883287c3 0xa644b782ad0fee 0x194441e8ab50246) (w 0x268438441239966 0x15044788122855b 0xba405e87f68247 0x11bc41e87651286)) (q (w 0x48c2238831003e 0x20f2215cc090a82 0x3c42074433817a 0x20cc2218c08881f) (w 0x2cda215c1230856 0x16341bd84fb03a2 0x7cc4c583a31322 0x1f9c28985110442))) (q (q (w 0x9c1f041f389c2 0x1e242b484f909f6 0x45c38581950b5e 0x11243b284e104de) (w 0x16443fb883d0a76 0x20cc2218eb503e6 0x48c62a820b0a82 0xd8c28743e18856)) (q (w 0xbba22cc4f909f6 0x3154419844907c2 0x29c3a143e18246 0xd8c11d8023159a) (w 0x26442c6837b0d86 0x10843b383cb0dba 0x20bc00c8c9d08b2 0x20f429d876500b6)))) (q (q (q (w 0x321c27c442188ce 0x16bc3c48569091e 0x9bc08b870b032a 0x13841f084cd0842) (w 0x20f429d84490eca 0x3ad40f985910fee 0x10ac09188330886 0xf8641986530a82)) (q (w 0x6420b838f0f11 0x133c29083c908a2 0x21042a084e10be6 0x20cc221882f0856) (w 0x1e22210c3e10246 0x25741c78467082e 0x82c00c8c9d062a 0x15042108c55128a))) (q (q (w 0x110c417842b1082 0xf8409188330892 0x292a105c4e1034a 0x150462a8945052a) (w 0xa56105842b1082 0x11441bd83c5082d 0xf2c20b43e18a82 0xf861f08c431322)) (q (w 0xf24228819d0f12 0xa542f985210416 0x1504270842b0246 0x114214ac82f1d6a) (w 0x111c4a343c98a82 0xa561058123052a 0x20bc2c584710559 0x9bc18a82ef0cc6)))))) (q (q (q (q (q (w 0x1504270809b0b22 0x20f400c82950fee 0x17cc21588410416 0x181c0d442ad8246) (w 0x138a210c7cb13c2 0xf3c11281a9052e 0x10842e4800b0006 0x286c75a82950856)) (q (w 0x1384105809b0b46 0x3ad415641a98a82 0x18bc0d480b2855b 0x10ac75a82ad18aa) (w 0x1504270820b0136 0x283c38440b3852a 0x14ec470858b0ad2 0xf3441e826f07ee))) (q (q (w 0x12ec091844d05d6 0x1384105809b0b22 0x2cc14a87f70a82 0x2ce417842b1082) (w 0x111c3b281a50865 0x138410581230166 0x10ca059c2950fee 0xa543fb820b1d6a)) (q (w 0x20bc09184470eca 0x10ac42080b308e2 0x11bc20740b38416 0x6a668d83f08247) (w 0x82e0fa8b4b1899 0x1ffa14ac2cd0ed5 0xf2c62142ad817a 0x138447f89a306ee)))) (q (q (q (w 0x298436883cd8a82 0xe444d6440f89c2 0xc542c5895d0e12 0x10863b5847104de) (w 0x6c00c8591081e 0x32cc270809b0c5e 0x1d843be8eb50ef2 0x35842a08a670342)) (q (w 0xd8c4b98394881f 0x162c04b83958e16 0xe0400b83f70a76 0x2c0018c4d0842) (w 0x1df43b0826f081e 0x299c50d81a10ef2 0x164400d80191ac2 0x3ad42a084e10136))) (q (q (w 0x33841ca8990812f 0x8bc1fb853b074e 0x106c2238d690ec2 0x1504270809b0b22) (w 0xe3400580971d6a 0x1132117cc4d0702 0x12ec626822f031e 0x18d4169418f812e)) (q (w 0x26c172810918aa 0x8be149854109c2 0x181c50d80a117f9 0x1b44117844d14c2) (w 0x138425d801b031e 0x1df20c7c0971d6a 0x4ec0c7422f8352 0x284009418f89c2))))) (q (q (q (q (w 0x138453086071436 0x17cc17a40a18036 0xe361a388f3096a 0x2cda0c7c1a1031d) (w 0x273c43743958b1a 0x684348440f9166 0x161401b8419088e 0x14540f883751886)) (q (w 0x150400183a31316 0xe9c75a800d09c2 0x29c04b818f000a 0x262c28a81f115de) (w 0x2fdc1da81c90042 0x13841d180b106ea 0xc75a84bb0a82 0x103c3bc4097831e))) (q (q (w 0x8bc2108760881f 0x26c2c8840f0342 0x2de401185ef1346 0x150427080971322) (w 0x63c00180051d6a 0x338a117c01b0032 0x6a416684711386 0x2de427d8569045e)) (q (w 0x25c4c889a306c6 0x1504270801b0032 0x63c00180051d6a 0x63e3ae8036812f) (w 0xbda0d4c4e10275 0x25c0d483e5017a 0x25c00d801f10fe 0xb944a140bd8166)))) (q (q (q (w 0x2cc04b8541017a 0x21fc0d482ac817b 0x6c04b801f0eda 0x2cc2a080bd1a36) (w 0x195c6b58122817b 0x25e0598097017a 0x1ec205ec6db0edd 0x6540c487910992)) (q (w 0x1dbc4e488671402 0x286c32986351122 0x642a08a6711e2 0x354a091ccb30036) (w 0x48c1658a8907c6 0x10640c74123956a 0x13844c883cd074e 0x74c002800d0a82))) (q (q (w 0xed400d8c430482 0x7c32c8874831f 0xd8c0918bfe845f 0x299c659822f031e) (w 0x48e00d854109c2 0x1b420c7c2fb1121 0x219c1b889a30142 0x150427083631392)) (q (w 0x2860c7801b0032 0x14ec08b870b0b5d 0x31340508c430ad2 0x2234400826f0b22) (w 0x9045ce81d2822f 0x286c00d8c43076a 0x28041c686da855b 0xab4050844d0096))))))) (q (q (q (q (q (q (w 0x48c3b781171842 0x15042708bff1436 0x33341d380168143 0x286c699800b0006) (w 0x110c2a084e117fe 0xab625582f4822f 0x136a17ac0091999 0x161427c83c5077a)) (q (w 0x194c006864513c2 0x259c7438294871b 0x129c055809f02b6 0x177404c80b50832) (w 0x131c26186390966 0xab417a80b1071a 0x145462682c3058e 0x110c6948653022e))) (q (q (w 0x286c5ff875d0142 0x63c091854109c2 0x2cc00d8019012e 0xec476d83968143) (w 0x16c4c0868f0d7e 0x2ae43f87ff0a76 0x310c4c883cb0781 0x2c62a084e10036)) (q (w 0x34428891f0da1 0xc1c3b4874a822f 0x13ec11d82450ad2 0xdd40168023072a) (w 0x2c41b18027022e 0x1e4431a820b1c76 0x2004446838f17fe 0x112468d82cd18aa)))) (q (q (q (w 0x13840c780a105ca 0x48c00d80190a82 0x21d2016c0b3012e 0x346c16680a18236) (w 0x12440b140b18892 0xc4c5ab878f1b72 0xd8c01380ab0612 0x38dc15240ab90ca)) (q (w 0x1a3c3c789290922 0xdfc0148209032a 0x2ac1da8dfb0362 0x2194064805b0a76) (w 0x1db443a826f0886 0x7c117887f0ffe 0x1384091802d0162 0x25c00d80190a82))) (q (q (w 0x115c62f40298166 0x3ad4014402d8c16 0x4ea014c0b30352 0x18d404bc2d10bb2) (w 0x15245a681ed05c6 0x7b417180968157 0x85413d806a812f 0x7b417185490bde)) (q (w 0x113421e849f117a 0x341ae837d0b9e 0x262c1d185491a86 0x2a2c0e0869480d7) (w 0xd74054806a8163 0xcfc1a38c010162 0xeb46cd89431a52 0x12c2e885d71316))))) (q (q (q (q (w 0x24e42898d71137a 0xb8c0f680970156 0x1ae2a4800d0052 0x29c441781ef1061) (w 0x20d42a4852d128e 0x1ac419883d0052 0x20bc58c8830812f 0xa441a80970886)) (q (w 0x19ca035c06b107a 0x27fc21140ab88e2 0x1ac0ae40b1993a 0xd8c362406b812e) (w 0x3b41c3843f0612 0x15ac29781950f12 0x1e2204bc7f7106a 0x110c04b848b032a))) (q (q (w 0x303c0d08833012f 0x2ce014883d00d6 0xa403581271061 0x2102059c0b31082) (w 0x1fdc41e8c61024e 0x20c4014883500d6 0x137a059c0b312de 0x12443164117880a)) (q (w 0x4ee2028aaa8247 0x6a608c8c6112dd 0x20d20f7c29905dd 0x46c10b80290ce6) (w 0x85629783dc8417 0xfbc26d84b31d95 0x82c2338653042a 0x6a43b289471066)))) (q (q (q (w 0x20c408d82170ad6 0xa441a80b3105e 0x2ce03587f7107a 0x26b430980b90681) (w 0x1d43c4873519fe 0x20e4415856b032a 0x20d45fa801906d2 0x210203ac3f30fee)) (q (w 0x106c01480751812 0x6a620d8c0880eb 0x6a4420856b0429 0x1fdc014883500ea) (w 0x1d6059883d00d6 0x85a0d4cc610031 0xa441a811b0156 0x82c60d88328417))) (q (q (w 0x1d43b280b3107a 0x20245d340759062 0x856630890c8417 0x318400c8aa90615) (w 0x210410a820b0bb6 0x20d42238831024e 0x20f403587f70052 0x251c0598075105e)) (q (w 0x25c00c420b9066 0x1ac3fb883d18c2 0x20bc1058a3f1082 0xa441a80b300ea) (w 0x1d9448680ae812f 0x21046308019012e 0x82c2218a3f0bfa 0x1fdc0598075105e)))))) (q (q (q (q (q (w 0x340148835107a 0x25e3ed807580d6 0xb9456a8c250271 0x1c343f8873f1982) (w 0x83c399872f0cf2 0x6463083150ec2 0x25e0358075012e 0x184a057c95b041d)) (q (w 0x2ce51089410e62 0x2c0a057c315015d 0x144031873f06d2 0x2e47458139163e) (w 0x31843b082e5015e 0x1d404b829500d6 0x255c56b81ac812f 0x82e14580e301a6))) (q (q (w 0x25c10ac7db0031 0xb94605409780ea 0x1d401480970ee2 0xa433a8770812f) (w 0x25c22182950892 0x286451b422f80ea 0x164c10082490362 0xf5c33b87071a6e)) (q (w 0x1a3c38483890b66 0x9bc3ba8135001a 0x6c450642458ec2 0x230c67f8e2f0172) (w 0x11ac122824986d2 0x1d84297867308ee 0x1d643b081a90ad6 0x112414a8771045e)))) (q (q (q (w 0xa428180970886 0x2ca04bc07500d6 0xef426f40b38ad6 0x110c329820d1776) (w 0x10e421f84130916 0x110c24580af0172 0x2be63089710ffa 0x8be0c484b90f65)) (q (w 0x136c34183ff0925 0x1ecc32983470966 0x119c0cf81890e9a 0x2bc117886913aa) (w 0x25c03a806b0052 0x3b44768c30815f 0xb7c2218b750916 0x312c56b422f8516))) (q (q (w 0x91614582ab0312 0xc49184670d51 0x19cc1228c31000a 0x46440187fd0ca6) (w 0x8bc16f800d0516 0x265c593898e845f 0x1c3c19887770d62 0x6c458583091432)) (q (w 0xa2c50682b3105a 0x91616f8a15001a 0x55450c8b271471 0x2744c741558172) (w 0x29540d88b0b124e 0x265c3408155140a 0x46400687770d62 0x259a0aac331142a))))) (q (q (q (q (w 0x29545858927013a 0xb7c0aa8309140a 0x3e401e82ab0f8a 0xaac56b81130086) (w 0xb7c145822f048a 0x1d401480af0032 0xf604b811900d6 0x38ba021c4430fb5)) (q (w 0x6543c9878d06d2 0x764100868f1186 0x283446f81b105a2 0x9bc14582df0c1a) (w 0x1e3c0598572815f 0x28b418481950f26 0x10c50a80af0172 0xa404b803d00ea))) (q (q (w 0x1e4c510878c82ab 0x277c347819511f6 0x3cc05482d503b2 0x10c05780b902aa) (w 0x4640148a1504de 0xb7c145803d012e 0x2ed430b40af80ea 0x2504526873109da)) (q (w 0xda423c8b2f0dba 0x15ac29680430ffa 0xa405788030f0a 0xf404b806b00ea) (w 0xc6c0608c9a8087 0x2bc3998c1e815f 0x1e4a057c8030f0a 0x2bc00c819518c2)))) (q (q (q (w 0xf404b806b0052 0x1e3a01ec0430032 0x2192021c78d0236 0xf9443b82f717ea) (w 0xa45d88019003e 0x1d46a4806b001a 0x2dfa04bc03d05f6 0x35d43c5826f0d1e)) (q (w 0x643ff88770eda 0x49c5b5851b0172 0x25c22188af036e 0xf417d8d490cb2) (w 0xf603580750052 0x25e6a4801f10fd 0xc54057c6050a55 0x1b44031875304da))) (q (q (w 0x30b409c810900a2 0x112449980b91d16 0x2fd41b4877905ca 0xbec44c80190372) (w 0x25e437880b012e 0x30625d82e51d61 0x6243cc84b90f75 0x25c0608779032a)) (q (w 0x1b440898ad6812f 0x2fbc50c8a2d122a 0x30614582df001a 0x25c0ca879906d6) (w 0x3cc60d877881e7 0xa401e809705be 0x1e6201ec07500d6 0x24f43878a19033a)))))))) (q (q (q (q (w 0xbf418e8a2d195a 0xb7c446800d0ef2 0xd1438740978516 0x55650c82b281e7) (w 0x21ba04bcc05012d 0x41a100c11b024e 0x6843bc4107888e 0x1d4c0c887bb020e)) (q (w 0x349435341078346 0x21bc23883150ff6 0x226410088b3020e 0x25c00c880b111a) (w 0xa40358075007a 0x250423889ea812f 0x25c43f41078d4e 0x80618a8844812f))) (q (q (w 0x1d404b82e51875 0x7c3be4097807a 0x6843b8876d18c2 0x6417280970052) (w 0x1d82117c07505be 0x1ac11782458342 0x2d9a117c07505ca 0x2ec400c42a58ad2)) (q (w 0x49c6b18c668587 0x318444142c7852a 0xc1e028813885eb 0x10ec3df85db1a61) (w 0xc1c0b883630322 0x29e4223826f01c2 0xb1c0dc8c610efa 0xa4035822f142a)))) (q (q (w 0x1d40d08295012e 0x42403181ac858f 0x2b54183c139185a 0x1d3218dc0e1088e) (w 0x6743c9831b0346 0x68414a82c70ee2 0x25c0148075045e 0xb1e1838132852b)) (q (w 0x3fc620810b0359 0x1d340c887b3021a 0x11c44ae81a30172 0x67444e8793062a) (w 0x42e3b888770236 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1459363442570262262435288178467611483588867924353658248165083813314566),(4,119860593524869),(6,1966243),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,4868350302393597628638938247872644),(12,1474612),(13,127008962437301),(14,454910847069003801),(15,1139537711398584407),(19,14228693133),(20,136904701681718),(22,8523427207879213932722),(25,10847144912193109417993),(26,138554371768461),(27,8338874177855457427618),(30,1121528264114577462),(33,139102449270812),(38,132506655170695),(39,71335183677961896652873934),(41,10330568516986596392967),(43,1711436583985127484),(53,1121528264114118710),(56,92369178460297),(57,131953274978448),(58,1121528264114225206),(60,71334740884036637108084869),(65,623988277988738370696794767504),(66,1040455772629557383),(71,1040455770481877135),(72,8301967165713808564359),(75,1121528264113651766),(77,9187550532977523703905),(80,139103254085717),(85,563012082607071317),(87,3726512548007251353608),(88,102767107202295189834735670),(89,4612194980716322717716),(90,14228807835),(94,123155906756704),(96,75264487748598178094768285),(97,8302007727800557142149),(98,14499438108649850052614),(99,72241804080033096134967464),(103,860288146155643045),(108,1080981019094589574),(109,139104865648760),(120,9335137995816192155860),(121,1040432681274720431),(123,136905171460325),(125,343041184048290204432563329685238980952208),(127,6789117975588439728263),(128,1085469776657268881),(129,139103321907359),(131,1391681011113009237),(133,4624845006879563538544374028083224),(139,9445746396616225038481),(141,16979255381),(143,761165517469425716),(145,9445872506202488275101),(147,1139536064345866327),(154,548888),(157,9445746394416463192209),(161,7674768880898411708552),(162,9224371956933029240979),(163,72241841135666774467297415),(165,80273342496889),(168,1121528813870047401),(170,55617266225364026950656148),(171,959367338091905177),(174,1121523315909525673),(176,9150598491986426708088),(178,15301640247),(182,557121078272726585324201902213),(183,67404108413587084887031944),(184,279805884528780543951089467400),(185,1135030266232471759),(186,9335137995813104820386),(194,163),(195,15436669079),(197,136905372786904),(199,138555176222816),(203,139103322202328),(205,16107118704),(210,136905372786914),(211,549700692145365843257385468049),(212,810716659987554345),(214,80273342496881),(217,1387137825308483604),(218,10920940921525658525704),(219,9335174029560744943764),(221,8523251546600273862791),(222,1387164214124453908),(233,810742502202318980),(234,614090803816416130059610931383),(235,1026919682631049348),(237,7969700589106730508421),(238,1153053461439037659),(241,9445872508951536083030),(243,59848285192545700758487175),(247,833265997897203765),(249,5111761503278724526144718263206056),(251,819750800968704134),(252,1035923583082487942),(255,1013427027301343385),(256,1878069770868662313),(261,571983915489871526578321498198),(262,1121523315909484751),(263,1711436585461653564),(264,55617266207344130883035289),(266,1121520016770392116),(267,138546787311701),(271,1751958533056086060),(273,1153054010859290831),(275,8301994186211859808392),(276,10330559516385485201430),(277,9187564009137426866321),(278,1139543209627402326),(279,9187559539623934566454),(280,102266259734690),(282,9335137982619367956642),(284,77380144826433366442393759),(286,1135023666410782806),(289,1139534415615606870),(290,92369178075176),(291,9445872500154771120212),(292,8458381354177345217898953959055445),(293,6004321182859828938078344638955526),(295,123710025072726),(297,105016045478050),(298,136350046027805),(299,42540427881791579919349884147113296024),(303,8191345248066774179987),(304,828762948898046100),(305,10604191774),(312,61151141169391593414703951045070233617),(313,77380587557302186171629781),(321,596759038729724023150413791413),(322,6936754980772325261457),(323,12101609103439419719688),(324,70126220762169095992148113),(327,1026939476591943827),(330,616566683636128912051026698281),(331,837769598330101906),(333,8302025743848468373649),(336,3837377668280903565332),(337,76473450421188897732288669),(338,139104932561005),(341,1080963426908545158),(342,140752589643966),(343,72544035679071183427592349),(344,9445872500154771898527),(351,954818652111446041),(352,9335173998771600531618),(353,76473745596095334286901300),(355,65288783485251954930753649),(358,1121512867729973332),(376,1116994424628510761),(378,9297667975438615879721),(379,139102449238040),(380,6678482549341814923397),(381,138555177050236),(382,8523224525002509590663),(383,981889732597473426),(385,10470162457),(386,140752388055195),(389,5050891984897269182177093182759044),(390,8892371098751884255391),(391,1387177408666705956),(392,8523220018653901873302),(395,824258247879999636),(397,616558521653239920082172387441),(398,4868342861151581260513422120894596),(399,10603905049),(400,76473081297118850762317849),(405,9445813951707194056854),(406,8892375605650248040624),(407,119860593524857),(409,1884281),(411,1153060608331341983),(414,8191340761509711290518),(417,5132024103121443089840328007811204),(426,139104932700348),(427,139104395993295),(428,32039855025580842439712786),(429,557130448407167381323044233351),(431,950348591616016516),(432,4462669919949759019668322038988933),(434,57732960210173972947640468),(435,10469974044),(439,10201538584),(444,125358554316997),(445,116561924366468),(453,855785096552194183),(455,68725181423645),(456,15385147554161062486037),(462,15436030054),(463,15033376864),(464,15301812324),(466,923326993851793540),(468,74961813094420550681010236),(469,932334193106534532),(471,77380587539282836839481501),(473,1013431426018992285),(474,1121523316177797284),(475,1711436584656183373),(476,1711436583582441549),(477,13429734148748914237484),(480,76171182140351088638009492),(481,72543814246061062355009672),(483,1121523315305259177),(484,75264155698213594986782852),(486,623997044287580282018370068613),(487,41875732781497202035038913498015137924),(489,1153058408905498777),(496,23021427557448562566071508091019846372206308393092),(498,139102449369128),(499,132506655138011),(500,9445804949459097403558),(501,132506655170766),(504,16913170556),(506,70126147164342885186486420),(517,120410818732189),(520,923346238124040346),(523,2810232856133857735116150668656142205842595988),(524,119860996235410),(526,9445746396065931976861),(530,1139547611097522392),(531,9445818455307559731362),(532,8560320698774472663204),(534,6899911046515666501794),(535,105015642783865),(536,8855419053362740609158),(538,1139547611097522360),(539,72543150154257864512987270),(553,1932095923363209242),(559,1004404982089474194),(560,138551150108828),(561,3732411555168788437774706762621020),(562,990912328638914717),(564,6752314572629116993681),(566,68010194893606654997422230),(569,1441220604396478512),(590,72845898136035275568423052),(591,1135030266232430748),(594,9335092956520309342367),(606,824256599485046934),(607,990910679572783251),(608,4612122919273994256444),(610,76473782525628771802038429),(612,986392782670373014),(616,707146514753626173),(631,13577312604388730871849),(635,5132068668962635871980456785469597),(643,1153045214564909261),(646,563009333223923780),(654,1031448572636569773),(656,623994323909329235072704127109),(678,1130534913613070498),(687,9335174029561080299694),(689,277331515939669825596911108140),(690,262463237744567271133242507268),(694,309519165997544756919495245870),(695,1013431426018943123),(696,10604478561),(697,9187505485982911357012),(708,1135039063399366828),(709,13577312605487772336169),(719,136355548889175),(724,9187564043776405520481),(730,126454306889756),(732,454910295165706269),(734,69219342092158518741409940),(736,1130504673821974678),(737,77380587498728999716487330),(740,70126220951337323644387462),(782,100617461948569),(783,1121528812863422633),(784,207266330877972),(785,936857034120347781),(795,1711436585126027349),(797,10469687321),(816,1387212595857367081),(817,1153058409375506585),(818,959367336615452819),(822,567032155258911508934968975513),(823,1135039605570723925),(824,229252201357332),(825,563012082607030357),(828,3547445),(830,16644243480),(833,140752186753183),(834,3514649),(835,3547417),(838,3252519),(841,123155772080153),(843,3547433),(849,3023157),(858,3547457),(864,1085494519158907076),(865,3481929),(868,7822243730107432730708),(871,262470492037476332793191841836),(872,131951194325124),(873,9445854489604955381913),(879,32644834507276464907788329),(881,3383639),(884,80273342496854),(886,111225787599531549271654441),(888,75566719199019676372033689),(891,71334740861516989099909265),(892,633901773896658352168423358680),(893,3449189),(894,1914085371533500457),(898,684627416702812184),(902,3481969),(906,1008886589873487968),(909,4612194982366664163413),(914,657604719426961424),(916,4612194985665198948412),(917,113260906021007),(922,3416445),(926,8523224525002106986646),(930,1139543211977121945),(936,13577312604388730732585),(943,1335320),(947,138554573168781),(955,1441214007326769193),(977,1031424932129742981),(980,950360137830490262),(981,711649014467035166),(987,1121528813870391512),(988,855784546662424726),(994,1121500773102297223),(996,139104396042430),(998,8117414155484079988869),(1002,824258248953725061),(1004,1085491220020134095),(1006,9445872495206566863053),(1008,1121523864859746457),(1009,15571148963),(1015,12581188421658495025220),(1016,1657393389933207569),(1021,1387164214594281513),(1026,14228070484),(1027,1153060609606656188),(1041,8449599696438547423365),(1045,1491011),(1046,68915560935102388437680265),(1053,544992733677715504),(1057,9187451426842854236308),(1058,1878056573977665577),(1060,1117012568181407864),(1062,1878060425221546020),(1063,1139530566720929996),(1064,7268841412844082880644),(1065,6678505075586893078685),(1066,9150409303414520447096),(1067,72844459150362295791755409),(1068,1130504673687732372),(1069,4612194980714644938793),(1070,3726521559055132393513),(1071,1116972980930379896),(1073,123710025072775),(1078,837766848812695697),(1086,14647097636781151133702),(1093,10920981455021548027940),(1098,74959046177398833338679416),(1099,1878069770869022805),(1103,68916889258320926755881092),(1107,63475357754257671850197139),(1109,69521536486930946463096982),(1111,1139547610493493461),(1115,828761848849604741),(1118,779213455781740692),(1119,4612172464368527114300),(1120,4612194980717128228900),(1121,3416421),(1122,1387155418501259289),(1123,72846304058987637320040653),(1125,1071984270166614182),(1127,510084495341818303058164121734),(1128,66498963570875804693971084),(1130,1130524467246309524),(1131,633901773859764859622353707156),(1134,6936791010669057171596),(1138,981885336094474395),(1140,8560113501852780404871),(1142,990910679572848773),(1143,1130533264211607716),(1144,139104932921560),(1145,828762947891486870),(1146,9335137972723360481437),(1148,828762948696793238),(1150,815235655193903190),(1152,3449173),(1154,101167352012950),(1156,57732997103667068974366868),(1157,689132662241525788),(1159,77380587588826834210062549),(1160,8191286718314182787217),(1161,6789226075724801294471),(1164,824258248953766023),(1165,8301967182756440096913),(1166,8560113505701406646407),(1168,92369446510632),(1170,137452846440607),(1171,105015844151461),(1172,3416373),(1174,9445872508949925167261),(1175,6752283043033209102489),(1178,1477242804748230673),(1182,105015642783906),(1183,990909029164671124),(1184,3514709),(1185,139104932921528),(1186,1153058409375244457),(1187,100065759469622),(1188,1153060607593250925),(1189,53803323994527478711566364),(1191,72241878051680065372356741),(1192,136349643374689),(1193,9445746394416664862917),(1194,689133764974657566),(1195,824242854582845526),(1196,689131017068421206),(1198,563000534983155732),(1199,207266331369517),(1201,68725651185700),(1202,4612100382582011887636),(1203,10604380185),(1204,176475643224084),(1205,8301958157414907936913),(1206,1878069770868924493),(1207,1121498015665127448),(1208,4612194980716322660377),(1209,3449161),(1210,7674561686727914750087),(1212,13577312604388730724400),(1214,1040455772629491847),(1217,138553901154391),(1218,140754468847838),(1219,10604445793),(1221,13826056326),(1222,1071984270166999246),(1224,76171182117838041390874820),(1226,1139514621721690274),(1227,3449129),(1228,9445818464106941358256),(1230,113260906135695),(1231,76170444013856571673182348),(1235,9335097462319832735908),(1236,1139514621251829917),(1237,13134550210373489172521),(1242,89464348029142593159110694),(1247,1950127363832848409),(1250,563000536661000252),(1253,75867696095160893629923471),(1254,1153058409375260853),(1255,563003285439946777),(1256,169333179719700),(1257,187475121578004),(1258,563000536660877337),(1259,8560320698774942154901),(1261,9445818464106941382829),(1262,8597155632980245651604),(1263,10920940892388331929625),(1264,138000387637410),(1266,136350046290040),(1267,3514697),(1268,2695465),(1269,186923755470933),(1271,1085491220019667089),(1272,563009333223923732),(1274,68725651185684),(1275,12101519014403300991001),(1276,549700692219197857197899096214),(1277,131956831289431),(1279,1026920776303419446),(1280,1031444175731146949),(1282,846777897297813668),(1283,1153045214564843613),(1285,9445872501254350430382),(1286,1121496924677243028),(1288,1153058409375604949),(1289,77379738971041049971834910),(1290,131956697014313),(1292,851279847053607069),(1293,136904701681871),(1294,139103724904655),(1295,9150666055327424430270),(1296,186923755413524),(1298,932341889620869256),(1299,8744698052668835012676),(1302,1121499673590669445),(1304,828761849185280148),(1305,65894242622850078675615876),(1306,633901773195614518972184281245),(1307,1121499673590669476),(1309,1121500773102297238),(1310,125358352932996),(1312,89620802109591),(1313,3481897),(1314,176480005619772),(1315,140754468847806),(1317,1121498023382663192),(1318,3481957),(1319,11274739752),(1320,4868352778273971378819967776604294),(1321,9335092956520779104415),(1323,14227767351),(1324,1126030763625996447),(1325,7674638263315883761806),(1326,16912449591),(1327,8449599696438547349637),(1330,1085494518890291359),(1331,1121523865061089433),(1332,1121523865061073049),(1334,828762947891486873),(1337,9187564042126802657476),(1338,594278926303732229409510375560),(1339,6494042135699504857224),(1341,7674561691126296838279),(1342,7674638261116860506245),(1343,136901614051380),(1344,8892267488468435869832),(1345,65289853400927223210475653),(1347,1044962122512515238),(1350,8117414164280441471121),(1351,1153045214430691535),(1353,1153058958661370015),(1354,6198808653876867432469),(1355,11806479219254102499369),(1357,846777897162416149),(1358,7969952822022145908869),(1359,995412629462950021),(1361,846763051743076492),(1362,569516195697485668369336287366),(1363,972878685790216327),(1364,7969822201691711414405),(1366,569509848836932697064733999257),(1367,1071983720074371111),(1368,140754267390063),(1371,995397782834733202),(1372,9334881263145278742681),(1373,10921017453581997211673),(1377,1044962122310688903),(1379,8080633258427125235852),(1380,9445804949457486725286),(1381,1022420481855627428),(1383,1022418282630906004),(1385,8080646798916378140820),(1388,75264229494182245739954328),(1392,9445872477612367298735),(1394,136350045757470),(1396,12101519022650443505689),(1397,6789226077374270161046),(1398,8892344050210917417096),(1400,77380587359119061139497122),(1401,77380587593326032837787810),(1403,132506655170758),(1405,74959267587872811111186552),(1406,7969822202789947973780),(1413,125355601207437),(1414,6789226075725002719382),(1415,1044961022799651021),(1416,15385724105081305604164),(1421,1878069771674361916),(1422,4612194982366663901201),(1425,1540353673946251286),(1426,1085494518957400233),(1427,860283745827127432),(1429,8523251547150365147271),(1430,564567155771016743521914953876),(1433,140754468716734),(1436,139104194666718),(1437,3023129),(1438,139104395894989),(1439,1117018059497611305),(1440,1080994217999442092),(1442,77380587593317786634698909),(1443,8191210140077483237511),(1444,1085491220154384529),(1447,8117540287063797440645),(1448,1153060607727730850),(1449,10470228065),(1450,1139547611097137321),(1454,74960337607122626161082516),(1455,15033663640),(1456,229254953140309),(1457,1603372184301797477),(1458,186931808608341),(1459,139104932954300),(1460,208915598639163),(1463,8449622214436684669076),(1464,402911604467305548626650698080924291088388),(1465,1135012121739755550),(1470,76171551124778208997392574),(1471,10920940892388331913241),(1473,1008928926910234782),(1476,25233924209),(1477,633898146676441610717452755106),(1478,8892262985418564313228),(1479,139104395952316),(1484,1491065),(1485,119860593524822),(1487,130857119236286),(1488,136354475016279),(1489,8301958157964865118341),(1490,1121528813870047413),(1493,8892262976071775912072),(1494,126454441230361),(1496,76473745596095335159365794),(1497,1080967826297438376),(1499,9445872513899808006341),(1501,1026940575633998021),(1503,1121528813870366817),(1504,828762948696719399),(1506,9187564017384837398582),(1508,1080987069898653895),(1509,567044548113810799563835556045),(1510,9297978721614351212598),(1511,1878069770600489028),(1513,1878060425221546052),(1514,564557484106178380711255556244),(1519,1391669466240679972),(1520,633901773859769370366927364258),(1521,8117490733720443977873),(1522,12214657110),(1523,500944830249556484759200505876703185543176),(1524,8892267488468435869836),(1525,1130507972356915350),(1526,15435743287),(1528,64382089111547529435299997),(1530,454910295165706265),(1531,72544109497576526230200526),(1534,981897982155882520),(1535,1121527164670107874),(1536,981886983952621719),(1540,139102449483830),(1541,136904298922168),(1542,1040435979809628329),(1544,123155772080159),(1547,563005484933226556),(1550,65288783485265699161669767),(1553,7969822201690033627269),(1555,702645110525304853),(1556,1139547610425925785),(1557,136904298651801),(1558,972878684850651271),(1560,68915560935102388437680260),(1561,7674638263315883761800),(1562,8302021208909404094606),(1564,1153058409979633848),(1566,1139547611097505976),(1567,136905372770488),(1568,6789108968389319204997),(1569,1121526065091354820),(1570,1139534412461129885),(1571,6457112614357020278920),(1572,450660955346230907172350394502),(1575,136354877866071),(1576,69520245219352135872135336),(1577,1121527164602982497),(1580,1121523316178034904),(1582,8449437547608159789189),(1583,1126026915805282482),(1584,563012082606710825),(1585,990910679573217413),(1587,139104932790456),(1588,139104396026076),(1589,9335025395928627650713),(1592,9445872507299181199522),(1593,986407079945396372),(1594,1013429776952729733),(1595,16644882519),(1597,15436529751),(1601,1153052361591742654),(1602,1153054010859184318),(1604,169330495365149),(1609,1153052361591603359),(1614,6715425574331791884309),(1618,9187325324955051303060),(1622,6789217068525815013509),(1623,136904768757976),(1625,1153058409308528856),(1632,169334790389813),(1636,77380144857966262831538351),(1638,623994323909329235074583462020),(1641,1153058408301502617),(1642,8302034751047790600349),(1643,1657386792662138897),(1646,1121523315305283753),(1648,13577312605488242360361),(1651,8892253978219175354504),(1653,1117020816129425449),(1658,138551150149807),(1660,950360688592978068),(1663,229254953082900),(1665,1603338648727232548),(1666,70124486754712069675851909),(1667,8892344050210917433480),(1668,1139547611097530552),(1669,136905372795064),(1670,136905372786872),(1673,139104060448988),(1676,7859141737249454194841),(1677,1121523864859762841),(1678,9335097462319832539309),(1684,136904768757944),(1685,1337628469937086500),(1686,1153058408100176025),(1687,1531292599292960788),(1688,1121496924475875481),(1690,1044962122310926470),(1693,1157556511042060466),(1694,1126026915335233695),(1698,131957302001805),(1702,1130524467044843668),(1706,16643981367),(1707,2031798),(1708,9445818456959444689053),(1710,13577312604388730732561),(1711,1022438075987951764),(1712,1121522215793647785),(1713,1121515609998917656),(1718,9150292209824074612856),(1720,71939646596753318401589398),(1722,1026913079789002789),(1724,60150848751903525773131908),(1726,13577312605488242499632),(1729,9224371949784257519766),(1733,1153060608667254963),(1735,824258249356419222),(1736,116010960257179),(1739,846777347407683748),(1741,9224444015624163000482),(1742,15089819494548301324294),(1743,8117526774614708363397),(1744,37783101282034714451288105),(1748,132506655170726),(1751,972878684850643080),(1754,7969952807728494739589),(1760,8264573720276410548248),(1761,68916630855267512113897604),(1764,1153058958661312671),(1766,1153058408100192409),(1767,67706598221985866740187232),(1769,1139511323186667673),(1770,9150301217023463555192),(1772,208915598770235),(1773,824258248752439446),(1778,1783483730783207455),(1780,8302030215556687446044),(1781,1035923583082487951),(1783,104465954168995),(1784,12101532534548031938567),(1789,626467786025566774630070681732),(1791,6678424000340991131676),(1794,981897982156128310),(1796,1035947774888738918),(1798,1085494517078237350),(1801,136350113407127),(1805,105014904504479),(1807,59243416400319521383055493),(1812,810733705034899477),(1814,5132068672287477190466748827205777),(1815,107599010140684363212816420),(1817,9150598491985956544632),(1818,83572547641368),(1823,626464157218677831915835392145),(1825,1031427681043259561),(1826,860288145685758111),(1831,77380587633858429484122274),(1832,6678405983748827086872),(1836,454910295165706260),(1837,75566387153120552895791250),(1838,9335178522163913654445),(1843,13826056335),(1844,1117016417612955768),(1845,136351656640599),(1847,9187564043776003080376),(1853,9150409306713055330424),(1858,1035908187637710935),(1860,9150598490336890331256),(1864,3833831032339546779526326211854472),(1865,1116997721619628086),(1869,9445818456959310561425),(1874,136349912072312),(1875,1117015316825890936),(1877,1121528814003601508),(1882,136905372786917),(1888,1603340847951945813),(1889,126454038454296),(1890,136349106503705),(1891,136349106503711),(1896,72241878051680065372356742),(1898,229253879078941),(1902,126458870366295),(1909,6862963503626974257287),(1911,1117024664285020265),(1923,810742502202318983),(1925,126455112196136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2600543 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x434183c1910f5d 0x14472c80b9025e 0x46c17b826f02e2 0x6e46d0836907e2) (w 0x285414a841b0216 0x1d404b822f0342 0x49c1f2410b8052 0x68c39f41718ffe)) (q (w 0x9140ce87850636 0x42c04b822f00ea 0x2ac3fe424580d6 0x200c0b8880f048a) (w 0x25c03580290216 0x1e140798a188217 0xbf418e8a2d033a 0x2a520b8c28b001a))) (q (q (w 0x11c44f880b902aa 0x2fc449041558516 0x203c2b581550ffa 0x200c1458bb101e6) (w 0x27c20aac00d02e2 0x5c614582b30172 0x34bc05c8b631419 0x186439689010df6)) (q (w 0x14bc2b581710612 0x6543b8417188e2 0x1ecc060861d0f26 0x30610b81710322) (w 0x127c5c185090c91 0x242442c88ed05a2 0x370c30e84471a36 0x2fc45a9815701ce)))) (q (q (q (w 0x30414580f30ae6 0x3060aa800d1762 0xfdc3a8884d0e11 0x1db41058a0d0362) (w 0x220c0d0852f0ad6 0x5545d880c110ee 0xa4117810b0032 0xf403a806b001a)) (q (w 0x2c8c32440c1812e 0x1bb43a885910726 0x1a3c37287090406 0xb440d881d91636) (w 0xc2449e89e1141a 0x3e45168cad01c6 0x140c17e8dcf063a 0x22142b5852f001a))) (q (q (w 0x2004137828b01e6 0x219c5f887908217 0x1a3c58d82490632 0x9bc145852f16fe) (w 0x281450c869282ab 0x42c3b781550362 0xa2c0798885001a 0x219a085c8751002)) (q (w 0x42c448811b024e 0x22140d4810b90ea 0x28444841559002 0x31840c740a182aa) (w 0x644008875024e 0x28443388850216 0xa40358075012e 0x562050c0c1007a))))) (q (q (q (q (w 0x7c43a410b956e 0x318444882e505be 0x200405082df0032 0xf404b80c1110a) (w 0xf6014806b00ea 0x1ae68d819f0edd 0x15cc08d82010cdd 0x164104868f00d6)) (q (w 0x221429a81b904da 0x1dbc1728d0c80d7 0x314150407597ea 0x140c6f8824b0d16) (w 0x25e29a81b900b6 0x47402980fd16e1 0x2a7c6af85148143 0x1c5403b8b8d1316))) (q (q (w 0x2e405d8b710062 0x25c1b1836d0142 0x1ec413381d90cca 0x1afc0c48b7f040a) (w 0x20cc281867f0d1e 0x21d429a81b91096 0x1ac3a5884500b6 0xc542a28d1b0ede)) (q (w 0x1d44338127031e 0x21d401e8833110a 0x6543c881fb0052 0x1d44338d1b0ede) (w 0x2214419803d0a8a 0x54401e40318052 0xc601888011066 0x20cc0188ba50031)))) (q (q (q (w 0x15cc4324031807a 0x123c23f800880d7 0x32744e980b080eb 0x11243db40978032) (w 0x2c6686803c8143 0x190432184c71715 0x62c0d285950ba2 0xf4018865d0a8a)) (q (w 0x1f7c5fa87d28177 0xb8c05d875f0f86 0xa44e680190162 0xf42a2865d1422) (w 0x25c17d40b18062 0x284408c882f1812 0xc401e85450cba 0x204bc0b10052))) (q (q (w 0x27dc57480fd0706 0x14c0cf811d036a 0x1a1c34b86c30e62 0x288437086dd1282) (w 0x602d81950a6a 0x367436b83b707f5 0x27dc5748df10706 0x1b744a086c30e62)) (q (w 0x58a029c19f0a6a 0x1f45f480bb9432 0x119c26d84b11c0a 0x102420e805313d6) (w 0x20ac2d5819f0e86 0x6243d380b90f96 0x20d400081950f12 0x302417d85ab1056)))))) (q (q (q (q (q (w 0x25c4a287f71062 0x2c4417802913fe 0xf42a2865d1422 0x2843b240018062) (w 0xf401880b10002 0x1b7437e896e8003 0x62c226841f0232 0x20bc2388369178a)) (q (w 0x425d803d0a06 0xbba018c029106a 0x140c5e2818b088e 0xc414c81fb007a) (w 0xc4696894680a7 0x194400080530032 0x292c5e24031807a 0xc43fb803d0a06))) (q (q (w 0x7a018c0010342 0x3024093844705d2 0x10942a28d090052 0x20c40188841007a) (w 0xc618785648053 0x16a2029c1a10001 0x401e8545068e 0xb940c8875b0052)) (q (w 0xf40148c390002 0x41c14e400180a6 0xf432880008053 0x1bb201ec5e90003) (w 0xee4367405384de 0x76c02e835e812f 0x14841e4405d8262 0x1db2050c54909c2)))) (q (q (q (w 0xbb43b640b1807a 0x17a46b140c1807a 0x3060608cdd0002 0x1b4a062c03d10e9) (w 0x17a42a4876d0ca6 0x148207ec001018a 0x16ac339887709c2 0xbb468641078c1a)) (q (w 0x21dc27083e0823b 0x8f42a48673020e 0x257405c860d0836 0x21fc2388019062a) (w 0x842083c2ed023a 0x6c43c787490512 0x21dc460819d0346 0xbb420d887f0142))) (q (q (w 0x41c68685490c1a 0x3f43af80c1007a 0x30a41f840a185da 0x2c4060841b0142) (w 0x3062d08c828143 0x3f62468489109d 0x196465984250df2 0x11240cb8601143a)) (q (w 0x16841ec83e8820f 0x62c2f4887e823b 0x2c406284490002 0x556527800082a3) (w 0xc540aa885b02c9 0x194c6598cd30032 0x4083818f02a2 0x2c406284490142))))) (q (q (q (q (w 0x5461128296820f 0x172453485851e0d 0x286c62183b51322 0x415d84e10a82) (w 0x55e2098ad282ab 0xf3c0a3c151028d 0xdec3f086630b6e 0x415d83b509f6)) (q (w 0x314c2a084e10142 0xed20a8c00b020e 0x3b445ff41718852 0x620c5c0010576) (w 0x12d45df418f994a 0x6d60c881068353 0x168c0ce866d0f1d 0x1d7c17581b50f5e))) (q (q (w 0xf443b8c530162 0x2fdc0a14203820e 0x168404383b502a2 0x68c14e87490362) (w 0xc56187130cf2 0x12ec15d8ed10b16 0x138400080b10c1a 0x21dc62985910a82)) (q (w 0x80c00c8315020e 0xf43ff887f04de 0x64401e87af0142 0xf443b84e1034a) (w 0xf6c5cd4143820e 0x6a42ca89990b9a 0x21741338651177e 0x2843ff8143020e)))) (q (q (q (w 0xc542a281b50f5e 0x41c19885a882a3 0x3b4404d41a98a8a 0x41c05080010576) (w 0x22c59382648137 0x312450c859904f2 0x2b3c4168ca51616 0x37c07f809b0bb2)) (q (w 0x68c3a4819d0f1e 0x6a40a8801905d6 0x41c3af82bb0a8a 0x2840a184e50162) (w 0x26e0da87af0002 0x358c18580e71505 0x6417580ab10ca 0x1ffc04d887f18c2))) (q (q (w 0x50c05881070142 0x51a04dc0010bd2 0x62c1e783710016 0x23c41f883cd02aa) (w 0x28400082bb14d2 0x314c2a084e10136 0x2eda055ceb5020e 0xbac1a18dfb0b02)) (q (w 0xc300864b1286 0x2ac223818b07e2 0x26c05084e10a82 0x46c09388688157) (w 0x284055889d10ee 0xb45fe40ab8136 0x393c1188355051a 0x168c1778d1d132a))))))) (q (q (q (q (q (q (w 0x286c300864b1286 0x1df4270854118a6 0x415d80ab0ee2 0x26c3af81070142) (w 0x404d8a5c805b 0x2c63258b508157 0x39e38982a50ea1 0x3840a1c19d0f1d)) (q (w 0x41a0a3c4e5024e 0x39644324151833a 0x10c06f80190bd2 0x51c1f280b902a2) (w 0xb40508001020e 0x1c243a841478156 0x5565b38b110ad2 0x26a40c883370f5d))) (q (q (w 0x10c325818b82aa 0x21941fb815106d2 0xf9450a803d10fe 0x1394050875f020e) (w 0x5460558425005a 0x235c0ce84970f1d 0x49c3258425020e 0x284055814702a2)) (q (w 0x2e3a055c02d09ca 0x25043fd830916ca 0x340c38086ff0cf2 0x51e01681b90a6a) (w 0x51c43f83f70315 0x1d7c08385b90086 0xfc41f285350c96 0xda4050809b088e)))) (q (q (q (w 0x2ac01e802d1ac6 0x5541938042828f 0x10d443f83f7033a 0xda40a3801905d6) (w 0xf9401e8d630a6a 0x284055844707e2 0x2ae016809b020e 0x2ac04d82f70ef9)) (q (w 0x41c093876c820f 0x26c05080ab0efa 0xa12016c02d09ca 0x50469e88531432) (w 0x24519409b8c0e 0xb40d080c48143 0x227a083cc590157 0x2ac1d1820d18c6))) (q (q (w 0x12cc18f4127820e 0x18ea0a8c02d028f 0x135451e843f01da 0x194c083802d02a2) (w 0x54600085e90156 0x104c21f80c31775 0x49c0a88b4f01de 0x30e00c81070156)) (q (w 0x2d3c07788ed19f1 0x49e18c878e820f 0x25f402481790695 0xbfc2e8811d07be) (w 0x30432084dd0602 0x168400082bb10c6 0x4744a9851882a3 0x175415b846103ee))))) (q (q (q (q (w 0x190421d89dd0ba2 0x17dc00082bb041a 0x1b4407783c70b42 0x12bc3db8cb3051e) (w 0x122c243847b02a2 0x194c659828f0912 0x476007843081df 0x194c659828f01de)) (q (w 0x3be243847b0f6e 0x2aa0a8c1a110e9 0x30e00c80c301de 0x123c2b7847f0239) (w 0x21da0aac4d901df 0x4c08e4179857e 0x15040bc802c823b 0xf1c52780c3007a))) (q (q (w 0x3332061c0010032 0x62e27081f3129e 0x2ae0618caf0155 0x30e2a084e102e1) (w 0x734153854d18bd 0x62c1d384190186 0xba4768800b0fc6 0x415d854109c2)) (q (w 0x1234154862c8187 0x213a0b8c9a70b02 0x170c31485a50c06 0x11f430d8e5a8317) (w 0x310c15382a90316 0x34740b8837b076a 0x3b4400580030186 0x1f8c27080010576)))) (q (q (q (w 0x17cc07b82e90a82 0x2ac0168119089a 0x113475a8d290032 0x1504055802d0232) (w 0x38bc1848a9a8187 0xda44618b1b19fe 0xba469440f78a5a 0xf400e87ff0a92)) (q (w 0x3140b28019005a 0x452b80c30002 0x7422180c4803b 0x7601681a10156) (w 0x54201ec00f0141 0x7414c83210886 0xc7a050c02d0232 0x113450e824314a6))) (q (q (w 0xa6419087d70142 0x2860168119003a 0x2ae24284990239 0xaec2fb8ad90bf5) (w 0xa6401681190002 0x28632580a1003a 0x30e43a89cf10c9 0x275a062c1950059)) (q (w 0x7414c84170392 0x5962a084e10142 0x8a429d82bd13bd 0x1a945218a9704de) (w 0x24a435786a70d0a 0x69443f8315118a 0x220c00e802d0002 0x70c19541718142)))))) (q (q (q (q (q (w 0x3d405486530966 0x1ebc0b2841713ae 0x4644ea818908ce 0x7405088830532) (w 0x1504062878f005a 0x219427081710ffe 0x288443b40c59d6a 0x23143538941018a)) (q (w 0xc5401688650192 0x3160508883003a 0x7417a815d0ffd 0x31422187b710fe) (w 0x316443b401d8142 0x5440628443003a 0x600085e9005a 0x136454784ab0239))) (q (q (w 0x31ec418401d822e 0x28624584be805b 0x3c2a062c1df1115 0x43462040f58002) (w 0x2ecc077816282bb 0x188c053808b011a 0x8e03b802b0046 0xae00084ab03b9)) (q (w 0x24420b2c4b71b05 0x3b400c4171896e 0x167466486428317 0x6a62318018834b) (w 0x6206fc0df0031 0x194469641b59476 0x13d461841c98032 0x10fc0838cf90bfa)))) (q (q (q (w 0x3072083c4390bb6 0x3b405d41cd85ca 0x3b61a386828177 0x620efc3230031) (w 0x6fc00c41cb8396 0x7ce15a8018837f 0x62101c8b70031 0xb7c00c420b8566)) (q (w 0x8be15b8018841b 0x6211ec2b90031 0x3a400c424591ba 0x35e06b801881d3) (w 0x62069c0d30031 0xb9c00c40e381c6 0x7160e280188493 0x62125c2db0031))) (q (q (w 0xa2c00c427985ba 0x71e0e38018850b 0xbca0e8c1d10031 0xa640e942898532) (w 0x75e14c81d683a7 0x62145c2a90031 0xc9400c428d864e 0xa565028018851f)) (q (w 0x6214bca370031 0x283400c42a19432 0xa9e30e8018854b 0x62154ca310031) (w 0x2bc400c42b3932a 0xade5758018856b 0x6215ccaa90031 0x1f5400c42bd9596))))) (q (q (q (q (w 0xb6e4168018857f 0x6216ecb5d0031 0x1f1400c42df97e2 0xba6596801885cf) (w 0x62175cbd50031 0x341400c42ef98ba 0xbfe68c801885e7 0x62180c29919e9)) (q (w 0x308c00c430b90ae 0xc666cf8018861f 0x6218ecd970031 0x1e8c00c43239b1e) (w 0xc9e3dc8018864b 0x62195cdd30031 0xa6471443379bb6 0xd0e72880188683))) (q (q (w 0x621a5c8530031 0xd9400c43559c86 0xd7e6ff801886bb 0x62108c2110031) (w 0x5d400c43659572 0xc8614c832082eb 0x95a1b5cc0d0031 0x2bcc00c42578532)) (q (w 0xbe617c801886db 0x7a160c2c10031 0xa644cf401f8532 0xdfe48c801886fb) (w 0x62130c2610031 0xa64041438394a2 0xaae15580188107 0xf0200dc01b0031)))) (q (q (q (w 0xa0c00c43878532 0xe2667c80188507 0x6207dc29901f5 0xc5c00c429991fa) (w 0x26e04d8018862f 0x6207bc0f70031 0x2ec00c4107820e 0xb844ab812e8033)) (q (w 0x21c4000886a8177 0x1c5c0668670871b 0x81c55783988727 0xec606e8e1e872b) (w 0xed608981110dd1 0xede24184950239 0x21e21dcc00117d9 0x22021c6c38d0236))) (q (q (w 0x2a341a543c198ee 0xd741b543c78542 0x52622d81488793 0xb740d88d2b16fd) (w 0x1dec18a830904de 0x226c2b5880d167e 0x11fc5a443cd9162 0x39452f43cf8956)) (q (w 0xf6649489d087af 0x92607182490479 0x6a210bc11b042d 0xd9c3cd41a988e2) (w 0x42e085816287bb 0xe9606e80d10749 0x1a5c2f5827110fd 0x1c3438f89e70e42)))))))) (q (q (q (q (q (q (q (w 0x5da138c53d0e3a 0x5de3eb83b51c8a 0x30ac1efc3b91061 0x1e3c091888287c3) (w 0x48e1848313062a 0x1c6a189c3e11101 0xee444043e18a46 0x2204176861e87cb)) (q (w 0xfee23883e087d3 0x1fc43a4831b0285 0xbb430c872f0e1a 0xfec432856b062a) (w 0x358443b83e910fe 0xc4c43a83e51062 0x103e440800110f2 0x1e3c18d8b1d0e91))) (q (q (w 0xfec432840f08ea 0x21d418a83e910fe 0x21dc28f82ed0626 0x21e41f288311ac2) (w 0x319a1f4c8810002 0x22041f4888305da 0x274200899c87d3 0x2ec0128a7d02ba)) (q (w 0x11c40d889650172 0x8ac441821d062a 0x1e3c5aa85510502 0x4646b18069033a) (w 0xbb41f2883107d2 0x8ae440831310ea 0x2ec207c15d060d 0x6c4474441780d2)))) (q (q (q (w 0x37406889650dd2 0x21dc2a784170172 0x21e418a847107f6 0x358c0ce878f0002) (w 0xf9441883e90232 0x8ac43f888105da 0x84a115c31310ea 0x1ba40f582d508d2)) (q (w 0x1f5c4ab80bb01a2 0x2d9a1f4c40f00d2 0x153c0eb83290482 0xb54148886d123a) (w 0x2ec06886e903d6 0x1f5c1f4840f12ae 0x20c4034819d0f1e 0xc4c43a82ed07ca))) (q (q (w 0x2ee11588831102 0x21d405d81a30e91 0x255c48940bb8626 0x75e14280e30532) (w 0x75c15f895704c1 0xbb41f288310176 0xa145f240bb9102 0x2a9445386e883af)) (q (w 0x2ec00087d701fe 0x2204172815d021a 0x1e3c47a8be081ff 0x30f443b8e590196) (w 0x32e4a1864b0fae 0x291c0c883470f5d 0x9742af415d8c96 0x4086834711e6))))) (q (q (q (q (w 0x32c0ae830705ca 0x4641728c671ac6 0x1ffc18988751102 0x32e44083df0176) (w 0x21d46e6802910c9 0x2f9444086510626 0x21dc6ba82f510fe 0x1ffc440800110f2)) (q (w 0x2ec0658883062a 0x27d41c88bce8053 0x12fc07d415d88e2 0xc6c07081571086) (w 0x119c23888651ac6 0x220c18988750232 0x1eba07dc88105ca 0x27d40c880b901fe))) (q (q (w 0x1e3c07d81a30e92 0xb9461f887f033a 0x220c01483e51062 0xc4c43a88810196) (w 0x30f41618be48053 0x443c87d71106 0x22040148a7f0176 0x358c08340cb90fe)) (q (w 0x11d4238890b10ca 0xc4c43a811908ce 0x3ee4408a7f0176 0x3fe44081c910c9) (w 0x2934083c72f0c29 0x63c0d8830909d6 0x21dc1b481d703e6 0x14a407d8a7f187e)))) (q (q (q (w 0x443c80bb0ffe 0x32c43f80ff1102 0x21d40a1802901be 0xf9441840cb8626) (w 0x358c0d4887681f7 0x46415c80e3064a 0x220453f800110f2 0xa1418988750196)) (q (w 0x50a07fc02901f6 0x3fc4ab826101be 0x22040148a7f01f6 0xb0207dc31310ea) (w 0x22040148a7f0fae 0x21d207fc0fb1106 0x39a0d4c313033a 0xd940d880c50d2e))) (q (q (w 0x14940148a7f051a 0xc4c43a80cb07ee 0x21e43ff80fb1106 0x3fc41888810002) (w 0x6a43c740298176 0x12241cf40298052 0x3162ef88368177 0xf620a84130079)) (q (w 0x2202065c5e11061 0x24f432140e78bca 0x3fe32a8c8481f7 0x20320d4c1cb045d) (w 0x1c8207ac5e101ea 0xe3c10b41c9937e 0xe6c1ea828683af 0x3d607a87fe83e7)))))) (q (q (q (q (q (w 0x382207ec47d01f9 0x36a115c8490002 0xee46ab425d8e8a 0xe72143c2bb0bd2) (w 0x2d04314428d8bce 0x35140af42998c4e 0xeb41d3840c8573 0xb0e18a8b1a8583)) (q (w 0x1c5a183c35501e9 0x2f34417415d82ba 0xc4e2c88d7c8613 0xc963a3811b0e91) (w 0x17ac01481a10ed9 0x62408187ae8653 0xa43b6832910ea 0x472194c3df0bd6))) (q (q (w 0x1ebc54782b1022e 0x624227839f0e92 0x220408c81a1033e 0x16ac00e41178652) (w 0xe9421b82b88563 0x21c4d483af1c7e 0x6b215cca750116 0x25541d7825f03ce)) (q (w 0x1dc6a283db1792 0xe8c046809d014a 0x3d413380690572 0x64427785b30f5e) (w 0x1f5c158887507ee 0x1c7438685370ad2 0xbdc19488811712 0x6b620d85ab022e)))) (q (q (q (w 0x20c20f3c3f91ab9 0x1f5c2c3828718e2 0xfbc26d8591049e 0x6b422585af0b66) (w 0x1c7438681e70e92 0x22042b485371712 0x93a158c3290836 0x1a426d80a700fa)) (q (w 0x164459c42b981ea 0xae41f784c70b5a 0x9bc38e870d0ad2 0x6b422582b104ce) (w 0x106c2d5811705ee 0x1c7438681e70e92 0x22042b485371712 0x3b543c741178652))) (q (q (w 0x22045c48717022e 0x2f4c38b41178652 0x21dc29883690bda 0x220408b887f0aea) (w 0x21fa08bc5690652 0x3b0443b41ad8c9a 0xe41cb42b19186 0x178c49788308073)) (q (w 0x13bc17b87af01ea 0x193c43a81a10322 0xac42c1841b0fae 0x2e2438b871d0e1a) (w 0xca444081ad0a6e 0x2e6a08bc569022e 0x91c5c78b3d046a 0x196c244841b0fae))))) (q (q (q (q (w 0x78e32d81e2835b 0x1c5c11ac5310bd9 0x91e01481e310ee 0xa1c41881ad0051) (w 0xb540338956835b 0x35d417081e51d22 0x362c14e89a90362 0x12443eb81230c5a)) (q (w 0x15f41278426853b 0x1e3c47a829d125a 0x24a432d87d71daa 0x21941438831048e) (w 0xdb20d6c1e3035a 0x6b4142827915c2 0xa1c41883570486 0x3d20d6c65b0fae))) (q (q (w 0xc3c3aa41c7838e 0xc2c619834a8487 0x37545a342479502 0x1754105429d90be) (w 0x4e401086d08417 0x178c41942b1985a 0x18603080f48573 0x172a115cbcb0455)) (q (w 0x86407a430b8af2 0xc760df831c8433 0x21d21aac08715f5 0x6240d087af1b92) (w 0x11541e58b9a86cb 0x148c29b88a286db 0xb440f282a08737 0xe9612582851bde)))) (q (q (q (w 0xebe3b982a70f69 0x1eac03b80630139 0xb44087810904b6 0xa8449e83a5155a) (w 0x1ef40c782a904c2 0xd7c39d80df0bbe 0xa1415d82a704f2 0x311a04ec3af0ebe)) (q (w 0x1c141a580770042 0xd0c08882a50552 0x83417381b505a2 0x2d4c33e8347050a) (w 0x68c04e89870e6e 0x2763af819d0322 0x63e3b985e50ed9 0x77c03d8aa30215))) (q (q (w 0x47c3c7410b844a 0x47c3d742a98f1a 0x146c15481830f5a 0x6fc10e82ff0422) (w 0x9e4142822104f6 0x17943d7411f80d2 0x60c154c3af043b 0xf72173c18f054e)) (q (w 0xbe617c81c5054a 0xeac140899d1a0d 0xbfe03486d10e2a 0xb9c17f80e305f1) (w 0x24f415b82d10212 0x2743af8285023e 0x63c1bf8279054e 0xb3c1d283dc823f))))))) (q (q (q (q (q (q (w 0x92409782a51d22 0xa1407181c500ce 0x6343d540e384f2 0x34c18b41c58e4a) (w 0xa9c07181c50212 0x60c39d40d386fe 0x1d7c08f80d30332 0x1eba069c18f054e)) (q (w 0xa9c15440e395ca 0x716121885e823f 0x5442881ff0d91 0x1ba200ac109021e) (w 0x7142f08749061e 0x4240878279042a 0x21e42ef8028838b 0x7142248c77031e))) (q (q (w 0x7160c7811f031a 0x2ab41688a7718a1 0x1dc0858063127a 0x1e443a5871501be) (w 0xa140878109038a 0x63413c82a70ebe 0x63c06982e7023e 0x11241ee410b813a)) (q (w 0x2a9c09780df0f22 0xc8c19b81f9007e 0x9e406982e70216 0x37aa04ec09d031e) (w 0xd1c0bf83270116 0xc0c3bf894b0966 0x6540c482850576 0x177c3de40d3813a)))) (q (q (q (w 0x1ed40fc8345036a 0x38a085c2851156 0x22ac08582d5041a 0x42e04e8189050a) (w 0x15641f085010f65 0x9fc1bd82970f76 0x22405189270476 0x122c00787ad07fe)) (q (w 0x119c6f4847f091e 0x1ec0ef80030f6a 0x77432980e2823f 0x57c22f814d1692) (w 0xcfc0ef807b023e 0xa1445587a1127a 0x6d4071411f8016 0x22ac4b3810b023e))) (q (q (w 0x2740ca8189050a 0x35c3d5410b81a6 0xadc1ae81eb0406 0xc9c47c890505aa) (w 0xa14069810b0496 0x223a069c09d0312 0xd1c0da80d7873e 0x6240d080d30f62)) (q (w 0x3b7443a40d3813a 0xd2c15081a88217 0x79418e834a823f 0x92c1d28def05a2) (w 0x91a0afc347050a 0x27bc20483b300de 0xd1c39286d101fe 0x1a0c004406f82be))))) (q (q (q (q (w 0x12cc32a80ff1ab2 0xef418c844e831f 0x2403a850709b6 0x6d42d3811e836b) (w 0x12cc5498c930ba6 0x1ca08fc0e9000e 0xbac049826502da 0x72c01081d10696)) (q (w 0x860748007045e 0x1cc63a818707d9 0x84150809304ca 0x8600384b30c5e) (w 0xd2c15081cb05b9 0x3a40038021124a 0x12cc0c782af023e 0xe0c2c440218232))) (q (q (w 0x113c1b98d5f07a2 0x1fc074800719aa 0xef4038802e800f 0x3a42ac8007080a) (w 0x17843aa400780fe 0xa2c003402f8e92 0x1d403f816303be 0x83416580210012)) (q (w 0x3a40af8103050a 0x444037818f055e 0x34c08584b30226 0x27408c819f0342) (w 0x5b40174007868e 0x96c329817d05b6 0x31c62882ef1926 0x1bc074800705a2)))) (q (q (q (w 0xd1c089811102be 0x34c08582850966 0x27408c819f0342 0x1c10e87b4800f) (w 0x1e3a003c09d0312 0x1c010c7950bca 0xf72003c09d032a 0x19f40038001032a)) (q (w 0xf1a037c0070002 0x16445cf40719a7a 0x1a5c386805317ce 0x16c10787330e5e) (w 0xf3444d856b0ab6 0x400d826f0bc2 0xc34155836b01ea 0xa141a381bb0966))) (q (q (w 0x646a68d3c80a7 0x42cf40198916 0x12cc186805300e7 0x8c6a6807080a7) (w 0x1d5c245840b18ea 0x1c600684b307e2 0x40398b3f00a5 0xaac03880f50036)) (q (w 0xd1c1b582850376 0x14e08184b3061a 0x31d4011801902f1 0x14c3a4809b00ee) (w 0x1bc155867d033e 0xdac00686d101ea 0xd1c0dd8111061a 0x4142810d0966)))))) (q (q (q (q (q (w 0x38a00cc0070036 0x1c011c0010312 0x1c000867d0032 0x130c267830480a7) (w 0x9417481590462 0x84415082030562 0xbf406f80f30da2 0xa14006805304f2)) (q (w 0x3ea029c0070036 0x5641058c01044a 0x3cc10882a11616 0xa1413c818501be) (w 0x100c24e40718036 0x218c208848f0102 0xcfc32081df1802 0x146456485d1127a))) (q (q (w 0x290408a80490096 0x16541f3865500e2 0x12600c800700a6 0x6bc6bc82f3057d) (w 0xa145928e0d0a8e 0x552029c1ed0496 0x113c042863f0c6a 0x6fc6bc82bd03aa)) (q (w 0xb7c07482ab01be 0x341ae893d0542 0x92c1b580f300a6 0x6c00082850092) (w 0x22f411e4049800e 0xb241a2893d0542 0x2a8c585823c80a7 0x6c14280f30542)))) (q (q (q (w 0x1c600880a90792 0x191c28986550ab5 0x1d6a039c001173e 0x4c4b589671c6a) (w 0x168c03984ab095e 0x1c416582eb0542 0x42405683c900a6 0xa1402480110152)) (q (w 0x4600c80070036 0x1c000818307b9 0x1c00080e30022 0x261c05e40118032) (w 0x40d080d68033 0x433e80070022 0xcfc55b4049800e 0x2c2c5c1815916fa))) (q (q (w 0x84410582e902e6 0x3cc1e482a105be 0x614084832b01be 0xa1402482a704f2) (w 0x44003801b0002 0x15c46088dc08093 0x4415d8119054e 0x440248b5f0092)) (q (w 0x4f40d486d08023 0x5ec4fc82a10556 0x12f425981ab061a 0xa141a381bb0622) (w 0x19f400380110046 0x8e03780070002 0x1ec12281a90e09 0x1dbc1a181a30e6e))))) (q (q (q (q (w 0xa8400c834b029e 0x1c5407481a88093 0x6843a5807b048a 0xd2c1508049033e) (w 0x6ec18884bd0356 0x1bc0118019068e 0x660038011050a 0x8e13c80df04c1)) (q (w 0x41ee818301c5 0x4400c8023054e 0x18044034007800e 0x1ba40008e848023) (w 0x8e08c83208033 0xe32015c6530055 0x19541114049873a 0x1be1d188c680a7))) (q (q (w 0xc6a038c0630761 0x15742b1407385ca 0x1fe0008a1e80eb 0xaba002c00506c1) (w 0x14c40f94093896a 0x27617680f48137 0x3d2054c55101e9 0x9f407a40ad84f6)) (q (w 0x31e0e080f4817b 0x3d2069c1bf01e9 0x150c07a40d78a9e 0x38e2a380f481bf) (w 0x3d2074c2e301e9 0x9dc07a40f38502 0x45613a80f48223 0x3d2034c06901e9)))) (q (q (q (w 0x19407a406780ce 0x17e02f80f480cb 0x3d208fc2e101e9 0x79407a41558496) (w 0x57e0f480f482b3 0x3d20b6c1ed01e9 0x7ac07a41738386 0x61e10980f482fb)) (q (w 0x7da07ac21b01e9 0x7ec0fc418f83f6 0x6ae0fd81d28353 0x15520d7c1fb0ab1) (w 0x7ec03641b583f6 0x6fe0fd828880db 0x17b20e0c1fb03dd 0x9040d541c382ba))) (q (q (w 0x14520e2c4f909fa 0x9640c741cb82da 0x74e44b8716831f 0x27405484491cdd) (w 0x6600c885e813b 0x168c03f414b8296 0x444118407f8692 0x134442241d5817a)) (q (w 0xe410241dd96c2 0xe635f868f00aa 0xf020efc64d1689 0xec05141e58886) (w 0x27c76240a3814e 0x72c4c58041008e 0x16043b38d55107e 0xe8c06f804f161e))))))))) (q (q (q (q (q (q (q (q (w 0x11e27083a700de 0xe1c39e80eb1cf5 0x101403e83d10b0a 0x3a944f2819f0eaa) (w 0x11c1d3806f037e 0x2204222877b0046 0x794221848706e2 0x8e22188811cd6)) (q (w 0xe22027c18b1d49 0x1ef2075c43d05e2 0x64c0c0875512ea 0x23444ba8ec48303) (w 0x52c56181810f36 0x3ac20a81d109e6 0x16043b3804f087a 0x1dec02383a700de))) (q (q (w 0x8c00d84e1088a 0x121c1b8844303ca 0x1dec03e8ec48047 0x8c1e88443088a) (w 0x11147528371090e 0x3a2476240238886 0x11141d3877b0046 0x43c0a540238886)) (q (w 0x1462023cdaf026e 0x476e404f8c7e 0x12541b8843e80df 0xe1c2eb84fa81d7) (w 0x73400c41818872 0x1b20c5c5db082a 0x11a036ca9d1222 0x1a8c67040479b6a)))) (q (q (q (w 0xb5406780f48327 0x56411840cf85ae 0x2c3449e829105ae 0x4fc775801882b3) (w 0x4fe0bd817f027a 0x3d2037c06f1741 0x2a1a07ac16d01c6 0x8620dfc16d01be)) (q (w 0x2a468540cf819e 0xacc1df81a48153 0x18042bd80110c4a 0x3c009814a8023) (w 0x289c2e640098012 0x166408885170b8e 0x23ba007c0e302be 0x4e2c281cf06ea))) (q (q (w 0x44606082ad0239 0x166c2e6830b19d5 0x15fc2e541a587fa 0x12bc00441cb8806) (w 0x184033814a839b 0xa52033c29300c3 0x34e0aa828f01a6 0xa62037c06f10e9)) (q (w 0x180415a80d3060e 0x22006c155001a 0x4342e040118022 0x3120e7c4b30de2) (w 0x22408e40c58bc6 0x22605180a500fa 0x22420283ff0239 0x3fc34180088113))))) (q (q (q (q (w 0x234004411d8caa 0x13240b8800883a3 0x1f4046832e83cb 0x16ca046c0a7014a) (w 0x25e31b8979012e 0x1eba006c64f0019 0x7a60c8811f14da 0x5b403785e10eda)) (q (w 0x7b60d0839e83d7 0x7ae1998b9903d6 0x1db40cb81c907e1 0x5c067811f089e) (w 0x2c0018ac30096 0x2a1c2898d350b42 0x5b42f584e101be 0x178443f8b890666))) (q (q (w 0x287407e8a348007 0xfc476a864f06ce 0x1c5c00188770586 0x17845cc887f1712) (w 0xe199818503d6 0x2712005c0f118d1 0x183441989ff0612 0xdb4505898c81e3)) (q (w 0x3cc2e685c70802 0x14c400781a30e92 0x2614005887706d2 0xfc443a864d0f92) (w 0xccc0718595042e 0x36a40b68d56801f 0x75407a41c98bd6 0xb44084833f00c2)))) (q (q (q (w 0x5b4465811f1ae2 0xdbc07ac59501c6 0x6144e781c901e2 0x178c00783150666) (w 0x72a007c00300de 0x190407d824f017a 0x16540b685130ba2 0x2e6405ec65501c6)) (q (w 0xccc001800f0bc2 0xd8c2864003830a 0x71c27d84fd0ad2 0x2b4053400f89c2) (w 0x37c00740f180f6 0x34c21782d0801f 0x355c142815502da 0xc19985eb07e2))) (q (q (w 0x21dc0e9823481a7 0xc238800f0bc2 0x3e03780d30666 0x2e62069c0f70e2d) (w 0x360078003001a 0x6c43b80d30469 0x1784001833302aa 0x21fc00683f11732)) (q (w 0xd5c00840038bc2 0x2f46ab400d8caa 0xccc0c285eb0006 0x33a001c00f0bc2) (w 0x2a1c69a80410096 0x3e0b684e101be 0xd24045811504c9 0x2012008c5a302be)))))) (q (q (q (q (q (w 0x21f414f40038006 0x48a025cde50083 0xcc42d787770ad2 0x9bc59c8b330b22) (w 0x96c0d440d38c9e 0x16bc4d4894881ef 0x3ee2c885a30c66 0xfcc02a83850731)) (q (w 0x77405c8e58822b 0x10408a856c8247 0xcec19a8de5012e 0x14f4001404180ae) (w 0x27e44d48e5c80af 0xd1c0b280ab00fe 0x54c098407f8c02 0x884045805102ee))) (q (q (w 0x138427b83950c56 0x76c03e812310ee 0xfdc0d18117064a 0x1a5c0c285eb0896) (w 0x10c137871f13ce 0x1c8433c87171912 0x1ebc08685390bda 0x3ec2f088750322)) (q (w 0x594055800900fe 0x61408683470992 0x180438e870d0666 0x10c0c887af04de) (w 0x17b439086791912 0xc2f088750a72 0x5741f840439732 0x17b42f088750086)))) (q (q (q (w 0x1db2021c0030a72 0x10e2f0804302a2 0x21da03fc5811a25 0x93c03f80979356) (w 0x1ad4461870d01a6 0x17b439087170e3a 0xc07e85e10a72 0x10423940ab943a)) (q (w 0x19e439a89e70e1a 0x1c7c38e895f0d6a 0x14e42f687210e2e 0xc54137887b108e) (w 0x10c19980ab07e2 0x232020c0030bc2 0x335c1f7802f12b2 0x23629c85eb19c2))) (q (q (w 0x175400981bb0295 0x8dc046859114b2 0x20431080b902c6 0x1c7438680ef065e) (w 0x4f419e85390bda 0x138404789f902f6 0xd1c0bf82f510ee 0x2ac1f8838f06ce)) (q (w 0x12cc0c2810d0666 0x178402087af0086 0x9c401740138006 0x21dc2f580131236) (w 0x10c19980ab05ea 0x1043d78347021a 0xc29c85ed0bc2 0xfc2009c5eb1aae))))) (q (q (q (q (w 0x1c3425980d307b2 0x1c5c38e87af0d6a 0x3242f681890e42 0x178402180130eda) (w 0x4e0cd80030a72 0x4c020c0071061 0x102009c5e30bc2 0x4c40240418bc2)) (q (w 0x2fac02280f68027 0x10e086817f0de2 0x11644887c9110d 0x112046c22d07e1) (w 0xcc400985df0322 0x5940768008808b 0x180432681df021a 0xfc43b6878f0f5e))) (q (q (w 0xe7a055c1851062 0x68405540c9833a 0x4c1cf80c901a7 0x11602282170662) (w 0x114001853d0385 0x15a414140c980de 0x165444b8611106a 0x1c5c39a8013018a)) (q (w 0x32400384710bda 0x116001853d008a 0x32402280071065 0x8241268032808b) (w 0x1862019c1b9136a 0x11c439a8bcf0776 0x1162f18044818b 0x1854309847700e9)))) (q (q (q (w 0x4c2ef808c80eb 0x1852046c5e10662 0x32638b8735140e 0x1cd400985ab00e9) (w 0xcec19a85ed0e2e 0x49c0644075869a 0x12cc08e8d590806 0x17b403a80c98f5e)) (q (w 0x4c32a85e10662 0x7840254075808a 0xd3400389b50066 0x20c443d8de50d1a) (w 0x1a5c33c80c9108e 0x195419885ed0e42 0x23403a80030026 0xce2f180450bc2))) (q (q (w 0x77c43b83410379 0x12ac0f181ad001a 0x8cc32a8427049e 0x1f405c837c801b) (w 0xbc1b381b3091e 0x340c68183000e 0x93c00185eb0cf2 0x195421384b30f5e)) (q (w 0x178402b80330466 0x360c28013008a 0x1ebc25982390519 0x1c8400680cb0672) (w 0x15c01982330bda 0x61402285e10caa 0x644055400d8026 0x4c1cf81a1033a))))))) (q (q (q (q (q (q (w 0x1165b988408067 0x12e6d4804d031d 0xd1c00383150065 0x6443d783531062) (w 0x1c8435a85e310ea 0xce2f0800d0bda 0x18040d683650ed9 0x19542f083f10196)) (q (w 0xce019804d8026 0xcc02083151075 0xc29e85e3001a 0xfc40ba8830801b) (w 0x34a019c185042e 0xd4406240418322 0x11c45b4821f0e06 0x178443d88970e6a))) (q (q (w 0x17b438b826b04d2 0x644022804080af 0x2c420801b1912 0x19e42f083330026) (w 0xca005c5ed0e42 0x1c5c461800b012e 0x4c19980030bda 0x2e2f1839f0bc2)) (q (w 0x4c2d580570005 0xc2019c00b001a 0xe441cb81fd00aa 0xc541c983d9017e) (w 0x212c57b801b0702 0x1c8433c87171112 0x1a00dc71f13ce 0x3400d88850402)))) (q (q (q (w 0xc00585ed0e2e 0xae401983330026 0x2e001853d0066 0x93a00dc5e3009a) (w 0x26a018c4dd0276 0x25b41b486cf00a2 0x21dc31b8dd915da 0x172c29f8569006a)) (q (w 0x279c1998595065a 0x17b438b871f0e6a 0x6c306865504ce 0x211c43d826b04d2) (w 0x17ac01784090bc2 0x2c006800304da 0xcb41ce401b8026 0x102400d851b0a4e))) (q (q (w 0xc2f5826d005e 0x2c00682670026 0x2e08681e48007 0x191a001c0031009) (w 0x36198834f0626 0x6e02f80650da1 0x52a017c0e117c5 0x2f7c3fd403381ca)) (q (w 0x74405240358372 0x1004004404199ce 0x1060798ce70082 0x4fa022c16d11e5) (w 0x61403b807b1c36 0x156394889a809b 0x15e3ca80e10ee5 0x17e1ff84050011))))) (q (q (q (q (w 0x289404480770031 0x1f400440198036 0x6c7448019014e 0x15dc20386f68033) (w 0x290c361839480cb 0x1254241800880eb 0x2365c688488113 0x25e3bd81a1111d)) (q (w 0x24f204dc18513c1 0x6146cd40a5830a 0x3160c28e448157 0x27e2064c1851889) (w 0x6140d340d3830a 0x3ce0c288f481cb 0x38fa07bc1850949 0x61412940fb830a))) (q (q (w 0x4560c2842681fb 0x40201bc185006d 0x6142624101830a 0x1760c2805c822f) (w 0xa8a058c1850161 0x61400a4123830a 0x3d60c280f4802b 0x2f2093c18503bd)) (q (w 0x6140ac40bd830a 0x4fe0c2842c8277 0x1820a9c0d500c1 0x4ce09b813301a2) (w 0x21aa06bc0d70bed 0xb34417413793aa 0x21ac4e788a482ab 0x16f4012837c82b3)))) (q (q (q (w 0x1b441c3837709fe 0x8c5b7402581b2 0x2042c283d08047 0x220400f83c08103) (w 0x940428848803f 0x8e24584e10046 0x13840128113168d 0x122c2598347003e)) (q (w 0x355c3328951111e 0x1dec0cf87551d4a 0x39ec03c884881b3 0x26c05580e50b42) (w 0x4400c80ad0b12 0x17c06c889b18c2 0x122c332840b0eaa 0x22c43bd8ea5033e))) (q (q (w 0x12cc00f88b51aae 0x144a008c951111e 0x66270816d01be 0x39c451801113c9) (w 0x8a459d8ce08023 0x16444c581bf0a76 0x355c1a38a590376 0x220410b89711136)) (q (w 0x414749817a803f 0xd1c049407981f2 0x176c03c8d57003e 0xffc30384650282) (w 0x135c3aa83ef1d12 0x119c458844f033e 0x275423c879b0966 0x4443882170ef6)))))) (q (q (q (q (q (w 0x27944a8888f1102 0x2cf475381228023 0x1e60798b8e803f 0x19541a38d590239) (w 0x442598d570127 0x464f28ea5012e 0x23a04bc6650295 0x1bc2047cd3d0ba2)) (q (w 0x1f3414e409b8baa 0x76c1aa40ab84be 0xba06cc17f02f6 0x19c067402f876e) (w 0x47c071816d05aa 0xce06a803280cf 0x222067c0631129 0x339c04640df9756))) (q (q (w 0x384563837d04fe 0x125c07d408d8022 0x23606f808c81c7 0x22c41cd800f1ddd) (w 0x39e07a8c7681bf 0x212421e837100a9 0x15620580e10112 0x56c1be823702dd)) (q (w 0x1f40708495005e 0x12f41de893e805f 0x29d403e8251013e 0x59404580cf0016) (w 0x384c0718665068e 0x68c0c887550f7a 0x125c30080e11aae 0x1e6c25d801101b6)))) (q (q (q (w 0x15422540db833a 0x191406c85910ba6 0xba02ac1710c8e 0x38e0088665019e) (w 0x128c07184c110e1 0x434005817100aa 0x6443aa87bd068e 0x197c18a8d570346)) (q (w 0x22c41fb80db116a 0x6743cd84bb0022 0x106034804080ab 0x23200fc497003d) (w 0x1d54008806300ee 0x6443de801f0346 0x7e0ce879b00aa 0x42031c49700f1))) (q (q (w 0x7c04b407981ce 0x2c203807d14f6 0x355c0c887bd068e 0x1d5402a819d0f36) (w 0xea200fc0110346 0x12f41e281a90d82 0x33c09e829302b6 0x21c422584710262)) (q (w 0x2fa418a8d6d003e 0x1f420388b514f6 0x13240058041024e 0x1d543de8347021a) (w 0x1546ab81a30322 0x12ec008819d0f36 0x10603c8d56803f 0x2a3c3ee8e890819))))) (q (q (q (q (w 0x11a02ac48909be 0x111408f8afd02a6 0x111408f804680f3 0x223c6ab801110e2) (w 0x52421c408d803e 0xa4c05b813b044a 0x18406a84150212 0x1e4222811f011a)) (q (w 0x7c4478d5710e2 0x42403040798022 0x111403c8133008e 0x47c00f888f10e2) (w 0x75c030c0111aae 0x1140e740799102 0x108a022c11f021a 0x1d541b183f90fde))) (q (q (w 0x228c0c380ad0a3a 0x236440800f02e6 0x176404680b31135 0x2e46b6817d05aa) (w 0x4ec4408217025e 0x1a4763408d823e 0x220410b8315011a 0x313a046cd570022)) (q (w 0xdf204bc881001e 0x1d540388077018e 0x19cc38481e708ce 0x226c1bc8b1b0ad6) (w 0x21545d180dd012e 0x37c02287bd011a 0x85c18a80790f36 0x2204030841b0236)))) (q (q (q (w 0x355c08f801f111e 0x220402088b10022 0x364403688488083 0x116098817b18e6) (w 0xee01d808f0129 0x146c29f86df1135 0x165c2e585cd0ad2 0x2392030c1a50082)) (q (w 0x1b604381bb0582 0xcc04a8c731d11 0x111426b846d00da 0x1b6086817b02fe) (w 0x59401986090089 0x1b40b084870122 0xd1c021817f011e 0x1114020810d0966))) (q (q (w 0x355c00f888f0022 0x65c02a404590e2 0x11412a40558c9e 0x8fc0c040458f36) (w 0x1bc40d7808311a2 0x54734802300ba 0x3ac050843902ae 0x22d4630889b1046)) (q (w 0x7fc070805511aa 0x1114022814f0916 0x7c447801110e2 0x564588d570082) (w 0xd1c6e480c11395 0x4ac0fa88f28047 0x24d2022c10d1ada 0x7641b1820713d2)))))))) (q (q (q (q (q (q (w 0x16429d8beb0b7a 0xd8c4b9893480ab 0x212467080810e16 0x15452c81650b22) (w 0x1d5401183f909a6 0x12cc0bf826f0a76 0x8e27083470992 0x1340558237014d)) (q (w 0x13240118e89019e 0xd1c259817b027a 0x302011c045021a 0x22c401180ef099e) (w 0x8e1a384b30086 0x1162c88193053d 0x1cac09885190172 0xd1c0bf803b1cce))) (q (q (w 0x1d4083403b821a 0xec23685a108ce 0x3643aa805907f2 0x138404780d30046) (w 0x12cc1a3804302fe 0xc54137853b021a 0x75c3cd8c611136 0x446ab801f111e)) (q (w 0x220400a82171162 0x4ac59540238082 0x8dc512403b9ada 0x4b401b807b02c6) (w 0x17545f582d303e2 0xde2d086490ba6 0x9c03b81ab09fd 0x6343aa841b06fa)))) (q (q (q (w 0x1ef4630889b09c2 0xe1c45882170046 0x1040eb879b0236 0x296a013c881002a) (w 0x19242698beb133a 0x3a2426d40438c8e 0x156303862f009b 0x1b652d80a30131)) (q (w 0x10c02a864509a6 0x88403d8163046e 0x1d5401d8037004e 0x318444d84e1031a) (w 0x85c01187bd0782 0x355c00881d70f36 0x223c4588881002a 0x81a013c041003e))) (q (q (w 0x14409682931782 0xde1d68a2511a2 0x10e30386310099 0x3382026c07b00d9) (w 0x1341f784d31562 0x58c07e80370086 0x24a44cb870d1982 0x1ec35786b10d66)) (q (w 0xcc405283450eee 0x1d54137853b004e 0xc5401187bd031a 0x440eb879b042e) (w 0x22c444080151aae 0x9e020801f111e 0xdf418082370099 0x5c027403782c6))))) (q (q (q (q (w 0x35b4068803b03ea 0x131c5d1807d006e 0x9c73484af0956 0xf04270818d0eaa) (w 0x1e6c630889b0236 0x355c00f888f03ae 0x5410b88b10022 0x8c3de80411102)) (q (w 0xeb411b88ce804f 0x1dc18088d106fa 0x4940c687550f9a 0x2154084810f0242) (w 0x75c3cd811b004e 0x220400a80111aae 0x1dda013c0230f7a 0xf040888331148a))) (q (q (w 0x9c233848f099e 0x75c3cd83151162 0x85c00f888f0082 0x1922013c881002a) (w 0x25a43bb403b808a 0x4c405c803b0662 0x17c3038145019e 0x9c29d84d707de)) (q (w 0x8c3de818d0eaa 0x75c3cd8217062a 0x22c444080150022 0xee020801f111e) (w 0x3440fa80170a31 0x18cc03e80371ada 0x39a425784ab0996 0x7408d81db0076)))) (q (q (q (w 0x13840c68755004e 0x1ef41e08c611136 0x355c00882170046 0x1040eb879b1162) (w 0x7c4478881002a 0x181c69d8648802f 0x234416482c5016a 0x1dc73482c702b6)) (q (w 0x21540848ba301ba 0x9c20d801d002e 0x226c270818d0eaa 0x8c3de83c118c2) (w 0x440eb879b042e 0x22c444080151aae 0x5e020801f111e 0x5ac22983590881))) (q (q (w 0x1ddc20f816902ce 0x1cc435a86e31202 0x185439987270e5a 0x5c23389f5017e) (w 0x85c18a80230f7a 0x220445488b1002a 0xd6c0dd40158082 0xf045328254802f)) (q (w 0x7c44780151aae 0x12cc04940238f36 0x226c1f58c4e804f 0x220402c826d015e) (w 0x97445a83150082 0x7c447801500a6 0x267409f403b8022 0x28c04f827f0202)))))) (q (q (q (q (w 0xdc6b6812b0252 0xf3c74d884900fa 0x14c01d87550812 0x9c32a801104ba) (w 0x223c6ab80150046 0x6343de4011803e 0x540118d57004e 0x18201bc01f111e)) (q (w 0x45401b875504fe 0x38cc4388e6907fa 0x44233848b091e 0x355c00a80230caa) (w 0x46020801f111e 0x16d200ac00118f5 0x3734166401f8002 0x44fd402398f6))) (q (q (w 0x7c3c740378022 0x674010401f8022 0x8603780110002 0x42014c0290ed9) (w 0x179443f4015802a 0x54014403b9142 0x1a40234015832a 0x461587728083)) (q (w 0x5400880290bca 0x5600f81950042 0x260a00fc3291105 0x68476e40218002) (w 0x10e008801f0002 0x15c223864b11ad 0x53c00880010ee6 0x7c2f28015092e)))) (w 0x7c01080430022 0x218022 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1736825),(2,544759511712617067830605717637),(3,1499188),(4,14631420108),(5,61662227387340251060183185),(6,111230621137372870026731583),(7,1040457420353495080),(8,16643981365),(9,16107864185),(10,10469965877),(11,571996307237786004057555607687),(12,1071983720276615208),(13,1080944184649654312),(14,9445813953359683190929),(15,16711123030),(16,8855446078803426607157),(17,9445854488500611244116),(18,41875550212574576816410807665603690549),(19,1085491217536639133),(20,8053768216),(21,136905305628891),(22,15436529718),(23,2810220603143653662601792605574438324223934517),(24,77379554463061315738017878),(25,117108257235078),(26,3837377668281373466665),(27,1080929888783491125),(28,15348159481073740578823),(29,16108011632),(30,117112150016204),(32,65289853400928322722078760),(36,139103657689190),(37,8892371100948827127849),(43,8486461622547485261848),(46,534853873601235722806479700113),(47,123709689569425),(49,1139543211171569821),(50,72846230231471797868667025),(51,8892371075657509290024),(53,1121521665769398356),(55,1835104),(57,75263491408231120134873201),(63,1139536614907412685),(64,69219120677191388044304541),(65,623988277988702333652834582581),(66,1040455772629557383),(68,121510330744989),(77,72544035679051391480094873),(78,1121528813467148328),(80,1013428677709635731),(82,12819292332),(84,136905372401704),(87,3726512548007251353608),(88,139104932839644),(93,1139532216054784096),(94,8892371098749266214952),(96,1153048513301045438),(97,8265096176868130201625),(98,105015642783903),(100,139103321833629),(101,12214804534),(107,1153058409174204456),(114,67102135271649454511538321),(116,136901614297128),(118,140752186695839),(120,7674624743720103247912),(123,1139537714418983071),(127,132506252337342),(129,139103321907359),(133,15436873824),(139,9335178530960543432861),(143,101717107744808),(154,548888),(155,69521056610334465084268569),(161,10469777494),(163,123710024106009),(165,9798992004),(168,15033090073),(170,1121512865716142134),(171,986407079945412756),(172,76170813092814747005788185),(182,127005875298344),(184,932349587141869713),(188,1026937269044715545),(197,5050854845789322464562585357287544),(205,16107118704),(215,1117024664621465641),(218,1080992019110461481),(219,9335174029560744943764),(223,1040457421293019176),(224,833265996822650921),(226,70126147164355527891656745),(230,123710025187532),(244,6752256012634989183016),(246,15033376793),(255,1013427027301343385),(267,8322211925),(275,8301994186211859808392),(277,4645228938148338070026940874424422),(299,42540427881791579919349884147113066549),(305,10604191774),(312,113950113967225021193854993),(313,77380587557302186171629781),(323,55),(333,8302025743848468373649),(378,9297667975438615879721),(379,139102449238040),(381,138555177050236),(399,10603905049),(404,16980582486),(409,1884281),(435,10469974044),(439,10201538584),(446,76170443977819527712964661),(451,76171182140351087094431797),(453,855785096552194183),(464,15301812324),(474,824246153117728854),(476,16710811703),(481,72543814246061062355009672),(489,1153058408905498777),(491,8449599696438547390597),(501,132506655170766),(506,70126147164342885186486420),(517,120410818732189),(606,824256599485046934),(608,4612122919273994256444),(784,207266330877972),(797,10469687321),(816,1387212595857367081),(818,959367336615452819),(828,3547445),(843,3547433),(858,3547457),(884,80273342496854),(892,633901773896658352168423358680),(902,3481969),(936,13577312604388730732585),(980,950360137830490262),(1004,1085491220020134095),(1041,8449599696438547423365),(1058,1878056573977665577),(1111,1139547610493493461),(1119,4612172464368527114300),(1159,77380587588826834210062549),(1165,8301967182756440096913),(1195,824242854582845526),(1196,689131017068421206),(1201,68725651185700),(1210,7674561686727914750087),(1221,13826056326),(1258,563000536660877337),(1261,9445818464106941382829),(1271,1085491220019667089),(1277,131956831289431),(1280,1031444175731146949),(1288,1153058409375604949),(1289,77379738971041049971834910),(1330,1085494518890291359),(1331,1121523865061089433),(1337,9187564042126802657476),(1351,1153045214430691535),(1355,11806479219254102499369),(1373,10921017453581997211673),(1463,8449622214436684669076),(1464,402911604467305548626650698080924291088388),(1476,25233924209),(1484,1491065),(1485,119860593524822),(1494,126454441230361),(1540,139102449483830),(1541,136904298922168),(1547,563005484933226556),(1555,702645110525304853),(1562,8302021208909404094606),(1567,136905372770488),(1584,563012082606710825),(1589,9335025395928627650713),(1593,986407079945396372),(1597,15436529751),(1688,1121496924475875481),(1707,2031798),(1764,1153058958661312671),(1814,5132068672287477190466748827205777),(1836,454910295165706260),(1869,9445818456959310561425),(1877,1121528814003601508),(1889,126454038454296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2600543 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x21cc00085e50091 0x84008801f042e 0x62c1eb81b48043 0x10e070800114ce) (w 0x110c32c80d7121d 0x9cc5478256808b 0x6d422186590922 0x4640008047915e)) (q (w 0x5401082fb008a 0x1fc0e640498022 0x3024035802b0162 0xbec00a84910bd2) (w 0x7c10b80490042 0x38402340498022 0xbec00081b7008a 0xbdc1438154808b))) (q (q (w 0x8417d8049008a 0x54008801f042e 0x40d0810a8043 0xdc43f40458022) (w 0xa40008ec2806f 0x1d3c0398c7a808f 0x12600087730346 0x124026c5e50051)) (q (w 0x44022806f0052 0x10c21c4049802a 0xa402489fa8087 0x1160088001008a) (w 0x302a024c3b90021 0x44418804f81d2 0x4027883680a7 0xa1c02985e50886)))) (q (q (q (w 0x13e00880450886 0x194c00e819f0e91 0x11400a84430916 0x17c41c5401d8022) (w 0x2040e28975018a 0x28042eb84df00fa 0x30d4115805f0012 0x67c3a7829b010e)) (q (w 0x6240a587b50226 0x122c41b88931046 0x11400a84430142 0x318414380110002) (w 0x742f2804f0042 0x15c02188368013 0x17940a780010ee6 0x13c00480290bd2))) (q (q (w 0x11424580110886 0x44000803b002a 0x5604d8d308013 0x18342f28159110d) (w 0x2406180110002 0x543da401d8042 0x130400084a30952 0x1dcc1fb85e9106e)) (q (w 0x24008800110d6 0xa40378021062a 0x740264015803a 0x136a00ac037002a) (w 0x119c3a4805f028e 0x27540cf86530056 0x84004801110ca 0x17c509401d802a))))) (q (q (q (q (w 0x194c01581890e9e 0x409b819f08ce 0x54004801d0bca 0x31ea004c0110042) (w 0x43b9865307a6 0x2401480150022 0x2600480290bca 0x2a407480491061)) (q (w 0xc200ac0110012 0x2bc13687490812 0x2432e801f062a 0x16c31d80110886) (w 0x1974508854b10ee 0x4443281a110ea 0x29ca00ec0150012 0x27bc2e884a1078a))) (q (q (w 0x19746e480ed004e 0x7040cf8749063e 0x4640048179187e 0x106c06180150652) (w 0x56008801f003a 0x76008800118f6 0x6543ca80271759 0x740048001110e)) (q (w 0x542f281a10022 0x166c4ed80a4802b 0x8c3b9401d81fe 0x194400a80290002) (w 0xa42f280110012 0x54023401f802a 0xb9461f40218022 0x43b988371126)))) (q (q (q (w 0x305c14380090022 0xa410b8471062a 0xa42f2801f002a 0x2747614023802a) (w 0x8c03780290002 0x9e0048011002a 0x1a3c09c805116e1 0x2fc06688450072)) (q (w 0x39641b481b90172 0xb942ff851b1d56 0x197409a8001106e 0x85c18a80270012) (w 0x11241438029003e 0x8c03780110042 0x5401485e5002a 0x22008c5e30013))) (q (q (w 0x178400440159732 0xdbc0f68008803f 0x18845c440218012 0x220c07b831e8047) (w 0x240098023004f 0x1dc1da40238042 0x6c07880e506fa 0x17c00888310cca)) (q (w 0x12cc306819f0e92 0x4c205848b0172 0x214500401b8012 0x13840d884ff004a) (w 0xe1c13788771576 0x44418866505ea 0x309c245840b0036 0x1c8434b80230172)))))) (q (q (q (q (q (w 0x4c013860d1712 0x21e418f80210012 0x242f080090bbe 0x4c0cd80088027) (w 0xa009c01f0eda 0x29940a8401b8836 0x4441888790f5e 0x242f081890026)) (q (w 0x17843b680090bbe 0x7402540118012 0xfac29f83fd0182 0x14c443b40138caa) (w 0x43c4c5401d8012 0x6fc1f1887f00ce 0x7443c80110032 0x6600a80090a6e))) (q (q (w 0x355c43f80bd10f1 0x7603780090bd6 0x1043c781990e91 0xd8c6ab81ff023e) (w 0x17ac2b58315117e 0x7e00884450012 0x193c30080bb0df1 0x21dc2d5801f1106)) (q (w 0x1bc0048003088a 0x6600e80190022 0x21e46ab811f001d 0x6400880090bd6) (w 0x42007c0090bc2 0x3c418816d03d2 0x178c00485e10a06 0x3e00483330012)))) (q (q (q (w 0x50a00cc2630011 0x220c00a887f00c6 0x1ea200ec06f10ca 0xdc41e1843d04a2) (w 0x2c0b8808b12b2 0x64400c810d0cca 0x1d442b48117068a 0x125c07085ab07ee)) (q (w 0x1c7438681a30e92 0x220c00a85ed0c02 0x440378009001e 0xe843308e2c803f) (w 0x19e40d18749003e 0x38424b85ed0e42 0x16ac008806f06ce 0x2444188650c02))) (q (q (w 0x1bc0ce801d001e 0xb641a280c8803b 0x255c0a58227007e 0x31ac0ab80050bb6) (w 0x5407081ff0142 0x220c2448011088a 0x62002c01d10ca 0x143c781030306)) (q (w 0x6c4418015003a 0x280403240058012 0x5c4205800b0112 0x6443d7810d068e) (w 0x1e3c43f81a30e92 0x21da00cc011002a 0x17b438b8019108a 0x1418a8009001e))))) (q (q (q (q (w 0x6603780090006 0x5c4006802f0015 0x1c344ac8a97068e 0x1d2408686650d6a) (w 0x9c43d787210e3a 0x197c43b81910bda 0x2400785eb18c2 0x1e3c002860d002a)) (q (w 0x642d5801100de 0xf2005c0090006 0x3845b784390fb2 0x3600884450916) (w 0x6618a8035001d 0x2140a681af07e9 0x20c01f8225097a 0xf4374805d044e))) (q (q (w 0x55c4ab85db0bae 0xddc00684390142 0xd8c00c887716de 0x3840ff848b088a) (w 0x183400780090bd6 0x54005878f000a 0x2e00480030022 0x4c199400d833a)) (q (w 0x2e6a009c00f0012 0x4c037401996de 0x1d22009c87f001a 0x19540cc84671d36) (w 0x4c43b81b912c6 0x14005800f10fe 0x44006806f088a 0x6e0cc800a8027)))) (q (q (w 0x5ec0198c730031 0xd1c259891b002e 0xccc0c187af021a 0xbd443b801b0e92) (w 0x3403784450026 0x5400780110012 0x14005814f0c1a 0x242f080090006)) (w 0x1c00780090a7a 0x20fc000802c8007 0x182870196 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h64 h100 h107 h122 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2600543 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1011 u28 28),Z2047,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z293,(R Z4130 u107 107),Z293,Z293⟩,Z1227,Z2361,Z3434⟩,⟨Z520,(R u85 Z1488 85),(R Z2593 u122 122),Z3783⟩,⟨(R u16 Z778 16),Z1765,Z2796,Z3941⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3199⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2380,Z3564⟩,⟨Z595,Z1536,Z2651,Z3864⟩,⟨(R u32 (R u16 Z796 16) 32),(R u37 (R Z1888 u5 5) 37),(R u127 Z2849 127),Z3962⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R (R Z2192 u41 41) u44 44),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z471,Z1368,(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨Z648,(R u127 Z1595 127),Z2675,Z3901⟩,⟨Z921,(R u101 Z1934 101),Z2900,Z3981⟩⟩,⟨⟨⟨Z175,Z4099,Z175,Z175⟩,(R u85 Z1170 85),(R u101 Z2320 101),Z3317⟩,⟨Z498,Z1428,(R u121 Z2516 121),Z3715⟩,⟨Z722,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3922⟩,⟨Z946,(R u101 Z1995 101),(R u59 (R u57 Z3002 57) 59),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1015 u28 28),Z2057,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z333,Z4135,Z333,Z333⟩,(R Z1234 u96 96),Z2367,Z3445⟩,⟨Z541,Z1500,Z2627,Z3827⟩,⟨(R u32 (R u16 Z783 16) 32),(R u36 Z1774 36),Z2801,Z3945⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1065 85),Z2145,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1325,Z2389,Z3570⟩,⟨Z606,Z1546,(R u36 Z2657 36),Z3874⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),Z2855,Z3967⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4084 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2268,(R u127 (R Z3263 u123 123) 127)⟩,⟨Z475,Z1373,Z2467,Z3661⟩,⟨(R Z668 u69 69),(R u127 Z1599 127),Z2682,(R Z3908 u107 107)⟩,⟨Z925,(R u101 Z1938 101),Z2908,Z3985⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,(R u32 Z1187 32),Z2330,Z3322⟩,⟨Z502,Z1435,(R (R Z2563 u49 49) u58 58),Z3739⟩,⟨(R u16 Z730 16),(R u36 Z1726 36),Z2753,Z3927⟩,⟨Z969,(R u101 Z1999 101),(R u59 (R u57 Z3015 57) 59),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1031,(R Z2063 u100 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z344,Z4139,Z344,Z344⟩,(R u121 Z1274 121),Z2371,Z3510⟩,⟨Z550,(R u32 Z1511 32),(R Z2641 u123 123),Z3831⟩,⟨(R u32 (R u16 Z787 16) 32),(R (R Z1815 u100 100) u107 107),Z2806,Z3952⟩⟩,⟨⟨⟨Z88,(R Z4055 u107 107),Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),Z2156,(R u127 Z3241 127)⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1336 u122 122),Z2417,Z3616⟩,⟨(R Z613 u80 80),Z1553,(R u36 Z2661 36),Z3878⟩,⟨Z883,(R u101 Z1898 101),(R Z2884 u64 64),Z3972⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u85 Z1156 85),(R (R Z2274 u100 100) u107 107),(R u127 Z3295 127)⟩,⟨Z486,(R Z1389 u123 123),Z2475,Z3670⟩,⟨Z702,(R u32 (R u16 Z1620 16) 32),Z2691,Z3913⟩,⟨Z929,Z1957,(R u121 Z2939 121),Z3995⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4121,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1201,Z2341,Z3331⟩,⟨Z506,(R Z1445 u96 96),Z2579,Z3761⟩,⟨Z766,Z1755,Z2770,Z3932⟩,⟨Z980,(R u36 Z2016 36),Z3096,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4040 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1039,(R Z2112 u107 107),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4144,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1288,Z2375,Z3517⟩,⟨Z565,(R u32 Z1516 32),(R Z2646 u123 123),Z3860⟩,⟨(R u32 (R u16 Z791 16) 32),(R (R u36 Z1843 36) u44 44),Z2839,Z3957⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),(R Z2166 u122 122),(R u127 Z3251 127)⟩,⟨Z459,(R Z1340 u122 122),(R Z2430 u107 107),Z3632⟩,⟨(R Z617 u80 80),(R u32 Z1559 32),Z2665,Z3896⟩,⟨Z898,(R u37 Z1908 37),Z2889,Z3976⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4095,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1166 85),(R u101 Z2310 101),Z3302⟩,⟨Z492,(R Z1393 u123 123),(R Z2484 u80 80),Z3708⟩,⟨(R Z718 u80 80),(R u37 (R u1 Z1672 1) 37),(R Z2698 u100 100),Z3918⟩,⟨Z936,(R u101 Z1985 101),(R u121 Z2943 121),Z3999⟩⟩,⟨⟨⟨Z286,(R Z4126 u107 107),Z286,Z286⟩,Z1218,Z2348,Z3339⟩,⟨Z512,(R u85 Z1478 85),(R Z2588 u122 122),Z3776⟩,⟨(R Z772 u80 80),(R Z1759 u100 100),Z2792,Z3936⟩,⟨Z985,(R u36 Z2030 36),(R (R Z3100 u122 122) u123 123),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1012,Z2051,(R u121 Z3137 121)⟩,⟨⟨(R Z296 u69 69),(R Z4131 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1229 u96 96),Z2362,Z3436⟩,⟨Z521,(R u85 Z1490 85),Z2594,Z3810⟩,⟨(R u32 (R u16 Z780 16) 32),(R u36 Z1770 36),Z2797,Z3942⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1061 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3204⟩,⟨⟨(R Z403 u80 80),Z4151,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1313 u25 25) u58 58),Z2382,Z3566⟩,⟨Z599,Z1543,(R u36 Z2653 36),Z3866⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z1889 101),(R u127 Z2850 127),Z3963⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1110 85),Z2261,(R u127 (R Z3259 u123 123) 127)⟩,⟨Z472,Z1369,Z2462,Z3656⟩,⟨Z650,Z1596,Z2677,Z3902⟩,⟨Z922,(R u101 Z1935 101),Z2901,Z3982⟩⟩,⟨⟨⟨Z178,Z4100,Z178,Z178⟩,(R u85 Z1171 85),(R u101 Z2322 101),Z3318⟩,⟨Z499,Z1429,Z2537,Z3716⟩,⟨(R Z723 u80 80),Z1712,(R u101 (R u85 Z2742 85) 101),Z3923⟩,⟨Z962,(R u101 Z1996 101),(R u59 (R u57 Z3003 57) 59),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1017,(R Z2058 u100 100),(R u121 Z3150 121)⟩,⟨⟨Z334,Z4136,Z334,Z334⟩,(R u121 Z1265 121),Z2368,Z3500⟩,⟨Z543,(R u32 Z1501 32),Z2630,Z3828⟩,⟨(R u16 Z784 16),Z1791,Z2802,Z3948⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4051,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),Z2148,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z441 65),Z4157,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1326,(R u127 Z2411 127),Z3579⟩,⟨Z607,(R Z1547 u96 96),Z2658,Z3875⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),Z2859,Z3968⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R (R Z2270 u100 100) u107 107),(R u127 Z3291 127)⟩,⟨Z478,Z1375,Z2469,Z3663⟩,⟨(R Z669 u69 69),(R Z1600 u96 96),Z2684,Z3909⟩,⟨Z926,(R u101 Z1939 101),Z2909,Z3986⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4117,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u32 Z1193 32),Z2335,Z3325⟩,⟨Z503,Z1436,(R (R Z2565 u49 49) u58 58),Z3756⟩,⟨(R u16 Z734 16),(R u36 Z1727 36),Z2764,Z3929⟩,⟨Z970,(R u101 Z2000 101),Z3052,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1036,(R u121 Z2096 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z346,Z4141,Z346,Z346⟩,(R u121 Z1277 121),Z2372,Z3512⟩,⟨Z555,(R u32 Z1512 32),(R Z2642 u123 123),Z3832⟩,⟨(R u16 Z788 16),(R u36 Z1825 36),(R Z2832 u63 63),Z3953⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,Z2158,(R u127 Z3245 127)⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1337 u122 122),(R u127 Z2418 127),Z3617⟩,⟨(R Z614 u80 80),(R u32 Z1554 32),Z2662,Z3879⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64),Z3973⟩⟩,⟨⟨⟨Z149,Z4089,Z149,Z149⟩,(R u85 Z1157 85),(R (R Z2299 u41 41) u61 61),(R u127 Z3296 127)⟩,⟨Z488,(R Z1390 u123 123),Z2478,Z3689⟩,⟨Z703,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2694 u100 100),Z3914⟩,⟨Z930,Z1958,(R u121 Z2940 121),Z3996⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4122,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u32 Z1202 32),Z2342,Z3333⟩,⟨Z507,(R Z1446 u96 96),Z2580,Z3762⟩,⟨Z768,Z1756,Z2776,Z3933⟩,⟨Z981,(R u36 Z2017 36),Z3097,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1040,Z2117,Z3192⟩,⟨⟨Z391,Z4145,Z391,Z391⟩,Z1305,Z2376,Z3521⟩,⟨(R u16 Z576 16),Z1519,Z2647,Z3861⟩,⟨(R u16 Z792 16),(R (R u36 Z1844 36) u44 44),(R u127 Z2840 127),Z3958⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4060,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R Z2167 u122 122),(R u127 Z3252 127)⟩,⟨Z462,Z1341,Z2435,Z3644⟩,⟨(R Z640 u5 5),(R u32 Z1561 32),(R u36 Z2666 36),Z3897⟩,⟨Z899,(R u37 Z1911 37),Z2893,Z3977⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4096,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1167 85),(R u101 Z2311 101),Z3304⟩,⟨Z495,Z1422,(R Z2485 u80 80),Z3710⟩,⟨(R Z719 u80 80),(R u101 (R u65 Z1692 65) 101),(R Z2699 u100 100),Z3919⟩,⟨Z941,(R u101 Z1986 101),(R u121 Z2944 121),Z4000⟩⟩,⟨⟨⟨Z287,(R Z4127 u107 107),Z287,Z287⟩,Z1220,Z2356,Z3373⟩,⟨Z515,(R u85 Z1481 85),(R Z2589 u122 122),Z3778⟩,⟨(R Z773 u80 80),(R Z1760 u100 100),Z2793,Z3937⟩,⟨Z989,Z2035,(R (R Z3101 u122 122) u123 123),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u28 28),Z2052,(R u121 Z3138 121)⟩,⟨⟨(R Z298 u69 69),Z4133,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1230 u96 96),Z2365,Z3437⟩,⟨Z522,(R u85 Z1493 85),Z2613,Z3818⟩,⟨(R u16 Z781 16),(R u36 Z1772 36),Z2798,Z3943⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨(R Z404 u80 80),Z4152,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1314 u28 28) u58 58),Z2383,Z3568⟩,⟨Z600,Z1544,Z2654,Z3868⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2851,Z3964⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),Z2262,(R u127 (R Z3260 u123 123) 127)⟩,⟨Z473,Z1370,Z2464,Z3658⟩,⟨Z651,(R u127 Z1597 127),Z2678,Z3905⟩,⟨Z923,(R u101 Z1936 101),Z2906,Z3983⟩⟩,⟨⟨⟨Z179,(R Z4114 u107 107),Z179,Z179⟩,Z1180,Z2325,Z3319⟩,⟨Z500,Z1430,Z2541,Z3718⟩,⟨Z724,(R u36 Z1723 36),(R u101 (R u85 Z2745 85) 101),Z3924⟩,⟨Z967,(R u101 Z1997 101),(R u59 (R u57 Z3013 57) 59),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,(R Z2060 u100 100),Z3158⟩,⟨⟨Z335,Z4137,Z335,Z335⟩,(R u121 Z1268 121),Z2369,Z3501⟩,⟨Z544,(R u32 Z1504 32),Z2636,Z3829⟩,⟨(R u32 (R u16 Z785 16) 32),Z1810,Z2803,Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),Z2152,(R Z3210 u122 122)⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1328,Z2412,Z3596⟩,⟨Z611,(R Z1548 u96 96),(R u36 Z2659 36),Z3876⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R Z2880 u64 64),Z3970⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R (R Z2271 u100 100) u107 107),(R u127 Z3292 127)⟩,⟨Z479,Z1378,Z2472,Z3665⟩,⟨(R Z670 u69 69),(R u32 (R u16 Z1609 16) 32),Z2686,Z3910⟩,⟨Z927,(R u101 Z1940 101),Z2910,Z3991⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4119,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1199 32),Z2339,Z3327⟩,⟨Z504,Z1440,(R Z2567 u58 58),Z3759⟩,⟨Z761,(R u36 Z1728 36),Z2767,(R Z3930 u107 107)⟩,⟨Z971,Z2009,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R u121 Z2100 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4142,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1280 121),Z2373,Z3514⟩,⟨(R Z560 u107 107),(R u32 Z1513 32),(R Z2644 u123 123),Z3854⟩,⟨(R u32 (R u16 Z789 16) 32),(R (R u36 Z1839 36) u44 44),(R u127 Z2837 127),Z3954⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),Z2161,(R u127 Z3246 127)⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1338 u122 122),(R u127 Z2424 127),Z3619⟩,⟨Z615,(R u32 Z1556 32),(R u36 Z2663 36),Z3881⟩,⟨Z896,(R u37 Z1906 37),Z2886,Z3974⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4090,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1158 85),(R u101 Z2304 101),(R u127 Z3298 127)⟩,⟨Z489,(R Z1391 u123 123),Z2482,Z3690⟩,⟨Z714,Z1659,(R Z2696 u100 100),Z3915⟩,⟨Z932,(R u37 Z1959 37),(R u121 Z2941 121),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4124 u107 107),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1214,Z2345,Z3337⟩,⟨Z509,(R (R Z1470 u25 25) u61 61),Z2583,Z3763⟩,⟨Z770,Z1757,Z2790,Z3934⟩,⟨Z982,(R u36 Z2023 36),Z3098,Z4017⟩⟩⟩,⟨⟨⟨⟨Z61,Z4042,Z61,Z61⟩,Z1041,Z2135,Z3193⟩,⟨⟨(R Z400 u80 80),Z4146,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2377,Z3524⟩,⟨(R (R Z589 u28 28) u44 44),Z1532,Z2648,Z3862⟩,⟨(R u32 (R u16 Z793 16) 32),(R u37 Z1875 37),(R u127 Z2841 127),Z3959⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R Z2168 u122 122),(R u127 Z3253 127)⟩,⟨Z463,Z1358,Z2437,Z3652⟩,⟨Z645,Z1591,(R u36 Z2667 36),Z3899⟩,⟨Z901,(R u101 Z1932 101),Z2896,Z3978⟩⟩,⟨⟨⟨Z172,Z4097,Z172,Z172⟩,(R u85 Z1168 85),(R u101 Z2313 101),Z3307⟩,⟨Z496,Z1423,(R Z2486 u80 80),Z3712⟩,⟨(R Z720 u80 80),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3920⟩,⟨Z944,(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4001⟩⟩,⟨⟨⟨Z288,(R Z4128 u107 107),Z288,Z288⟩,Z1221,Z2358,Z3412⟩,⟨Z516,(R u85 Z1482 85),(R Z2591 u122 122),Z3780⟩,⟨(R Z774 u80 80),(R Z1761 u100 100),Z2794,Z3938⟩,⟨Z1001,Z2045,(R (R Z3102 u122 122) u123 123),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1014 u28 28),Z2053,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z331,Z4134,Z331,Z331⟩,(R Z1233 u96 96),Z2366,Z3439⟩,⟨Z539,Z1496,Z2626,Z3820⟩,⟨(R u16 Z782 16),(R u36 Z1773 36),Z2799,Z3944⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4047,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),Z2144,(R Z3206 u122 122)⟩,⟨⟨(R Z405 u80 80),Z4155,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1316,Z2387,Z3569⟩,⟨Z605,Z1545,Z2656,Z3873⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),(R u127 Z2852 127),Z3965⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4083 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),Z2265,(R u127 (R Z3262 u123 123) 127)⟩,⟨Z474,Z1372,Z2466,Z3660⟩,⟨(R Z666 u69 69),(R u127 Z1598 127),Z2680,Z3907⟩,⟨Z924,(R u101 Z1937 101),Z2907,Z3984⟩⟩,⟨⟨⟨Z181,Z4115,Z181,Z181⟩,Z1182,Z2329,Z3321⟩,⟨Z501,Z1434,(R (R Z2562 u49 49) u58 58),Z3721⟩,⟨(R u16 Z727 16),(R u36 Z1724 36),(R u101 (R u85 Z2746 85) 101),Z3926⟩,⟨Z968,(R u101 Z1998 101),(R u59 (R u57 Z3014 57) 59),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,(R Z2062 u100 100),Z3178⟩,⟨⟨Z343,Z4138,Z343,Z343⟩,(R u121 Z1271 121),Z2370,Z3509⟩,⟨Z546,Z1507,Z2639,Z3830⟩,⟨(R u16 Z786 16),(R (R Z1813 u100 100) u107 107),Z2804,(R Z3951 u107 107)⟩⟩,⟨⟨⟨Z87,Z4054,Z87,Z87⟩,(R u85 Z1069 85),Z2154,(R u127 Z3239 127)⟩,⟨⟨(R u65 Z446 65),Z4159,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1331,(R u127 Z2416 127),Z3615⟩,⟨(R Z612 u80 80),(R Z1550 u96 96),Z2660,Z3877⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),(R Z2881 u64 64),(R Z3971 u107 107)⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,(R u21 Z1142 21),(R (R Z2273 u100 100) u107 107),(R u127 Z3293 127)⟩,⟨Z481,Z1384,Z2473,Z3668⟩,⟨Z671,(R u32 (R u16 Z1614 16) 32),Z2688,Z3911⟩,⟨Z928,(R u101 Z1941 101),Z2911,Z3992⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4120,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u32 Z1200 32),Z2340,Z3328⟩,⟨Z505,(R Z1441 u96 96),Z2568,Z3760⟩,⟨Z765,Z1737,Z2768,Z3931⟩,⟨Z972,Z2011,Z3095,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4039,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1038,(R u121 Z2109 121),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z350 u69 69),Z4143,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1282,Z2374,Z3515⟩,⟨(R Z564 u107 107),(R u32 Z1515 32),(R Z2645 u123 123),Z3859⟩,⟨(R u16 Z790 16),(R (R u36 Z1842 36) u44 44),Z2838,Z3956⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R Z2164 u122 122),(R u127 Z3247 127)⟩,⟨Z455,(R Z1339 u122 122),(R u127 Z2428 127),Z3620⟩,⟨(R Z616 u80 80),(R u32 Z1558 32),(R u36 Z2664 36),Z3895⟩,⟨Z897,(R u37 Z1907 37),Z2887,Z3975⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4092,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1159 85),(R u101 Z2307 101),Z3301⟩,⟨Z491,(R Z1392 u123 123),(R Z2483 u80 80),Z3696⟩,⟨Z717,(R u37 (R u1 Z1666 1) 37),(R Z2697 u100 100),Z3916⟩,⟨Z934,(R u37 Z1961 37),(R u121 Z2942 121),(R Z3998 u107 107)⟩⟩,⟨⟨⟨Z284,(R Z4125 u107 107),Z284,Z284⟩,Z1215,Z2346,Z3338⟩,⟨Z510,(R u85 Z1475 85),Z2586,Z3764⟩,⟨(R Z771 u80 80),Z1758,Z2791,Z3935⟩,⟨Z983,(R u36 Z2028 36),(R (R Z3099 u122 122) u123 123),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4043,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3194⟩,⟨⟨(R Z401 u80 80),Z4149,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2379,Z3525⟩,⟨Z593,Z1533,(R u36 Z2650 36),Z3863⟩,⟨(R u32 (R u16 Z794 16) 32),(R u37 Z1879 37),Z2842,Z3961⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R Z2169 u122 122),(R u127 Z3257 127)⟩,⟨Z469,(R (R Z1362 u25 25) u28 28),(R u16 Z2439 16),Z3653⟩,⟨Z647,(R u127 Z1592 127),Z2674,Z3900⟩,⟨Z920,(R u101 Z1933 101),Z2897,Z3979⟩⟩,⟨⟨⟨Z173,Z4098,Z173,Z173⟩,(R u85 Z1169 85),(R u101 Z2317 101),(R Z3316 u96 96)⟩,⟨Z497,Z1424,(R Z2487 u80 80),Z3713⟩,⟨(R Z721 u80 80),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3921⟩,⟨Z945,(R u101 Z1988 101),(R u59 (R u57 Z3001 57) 59),Z4002⟩⟩,⟨⟨⟨Z291,(R Z4129 u107 107),Z291,Z291⟩,Z1224,Z2359,Z3433⟩,⟨Z519,(R u85 Z1487 85),(R Z2592 u122 122),Z3782⟩,⟨(R Z775 u80 80),(R Z1762 u100 100),Z2795,Z3940⟩,⟨(R Z1010 u28 28),Z2046,(R Z3103 u123 123),(R Z4024 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
